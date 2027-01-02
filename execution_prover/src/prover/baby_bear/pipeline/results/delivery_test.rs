//! Exercise the real snapshot wait, request builder, dispatch and result
//! accumulator without allocating the other circuits or a simulator.
use super::*;
use crate::messages::{PendingTracingData, TraceDisposition};

impl<B: ExecutionBackend> ExecutionProver<B> {
    pub(crate) fn test_commitment(
        configuration: ExecutionProverConfiguration<B::Configuration>,
        backend: B,
        worker: Arc<Worker>,
        state: &riscv_transpiler::vm::State<riscv_transpiler::vm::DelegationsAndFamiliesCounters>,
        input: WorkRequest<B::Allocator, B::Precomputations>,
    ) -> Vec<u32> {
        let WorkRequest::MemoryCommitment(input) = input else {
            panic!("expected memory input")
        };
        let circuit_type = CircuitType::Delegation(DelegationCircuitType::Blake2WithCompression);
        let batch_id = input.batch_id;
        let seq = input.sequence_id;
        assert_eq!(input.circuit_type, circuit_type);
        assert_eq!(input.profile, ProofProfile::Standard);
        assert!(input.inits_and_teardowns.is_none() && input.partial_tree_allocator.is_none());
        let (memory_holders_sender, memory_holders_receiver) = unbounded();
        let (trace_chunk_sets_sender, trace_chunk_sets_receiver) = unbounded();
        let (free_allocators_sender, free_allocators_receiver) = unbounded();
        let prover = Self {
            configuration,
            host_pool_allocation: None,
            backend: Arc::new(backend),
            pending_setup_initializations: Vec::new(),
            worker,
            memory_holders_sender,
            memory_holders_receiver,
            trace_chunk_sets_sender,
            trace_chunk_sets_receiver,
            binary_holders: BTreeMap::new(),
            next_binary_id: 0,
            common_precomputations: BTreeMap::from([(circuit_type, input.precomputations)]),
            free_allocators_sender,
            free_allocators_receiver,
        };
        // The delegation branch reads the common setup. No machine
        // precomputation or executable is present in this fixture.
        let holder = BinaryHolder {
            execution_kind: ExecutionKind::Unrolled,
            profiles: vec![ProofProfile::Standard],
            machine_type: MachineType::FullUnsigned,
            binary_image: Arc::new(Box::new([])),
            #[cfg(target_arch = "x86_64")]
            text_section: Arc::new(Box::new([])),
            cycles_bound: None,
            #[cfg(target_arch = "x86_64")]
            jit_cache: Arc::new(Mutex::new(TypeMap::new())),
            instruction_tape: Arc::new(SimpleTape::new(&[])),
            precomputations: HashMap::new(),
            l1_wrap_precomputations: None,
        };
        let context = RequestContext {
            proving: false,
            commitment_mode: crate::execution_commitment_mode(
                holder.execution_kind,
                input.profile,
                prover.soundness_mode(),
                |_| unreachable!(),
            ),
            profile: input.profile,
            batch_id,
            binary_holder: &holder,
            external_challenges: None,
            proof_caps: &BTreeMap::new(),
        };
        let producer =
            ownership::Producer::begin(batch_id, holder.execution_kind, prover.soundness_mode())
                .unwrap();
        let owner = producer.deliveries(0).unwrap();
        let (tx, receiver) = unbounded();
        let (sender, rx) = unbounded();
        prover.backend.submit_recorded(
            WorkBatch {
                batch_id,
                receiver,
                sender,
            },
            owner.clone(),
        );
        let mut acc = ResultAccumulator::new();
        acc.deliveries = Some(owner);
        let mut cache = None;
        let data = WorkerResult::TracingData(TracingData {
            circuit_type,
            sequence_id: seq,
            tracing_data: PendingTracingData::new(move |disposition| {
                assert!(matches!(disposition, TraceDisposition::Publish));
                input.tracing_data.unwrap()
            }),
            participating_snapshot_indexes: BTreeSet::from([0, 1]),
        });
        for pending in [data, WorkerResult::SnapshotReplayed(1)] {
            assert!(acc
                .handle_work_result(&prover, &mut cache, pending, &context)
                .is_empty());
            assert!(acc
                .uninitialized_tracing_data
                .contains_key(&(circuit_type, seq)));
            assert!(acc.delegation_circuits_memory_caps.is_empty());
        }
        let requests = acc.handle_work_result(
            &prover,
            &mut cache,
            WorkerResult::SnapshotReplayed(0),
            &context,
        );
        assert!(acc.uninitialized_tracing_data.is_empty());
        assert_eq!(requests.len(), 1);
        let mut sent = 0;
        dispatch_backend_requests(
            &prover,
            &BTreeSet::new(),
            requests,
            &Some(tx),
            &mut acc.pending_requests_count,
            &mut sent,
            acc.deliveries.as_ref(),
        );
        assert_eq!((sent, acc.pending_requests_count), (1, 1));
        let endpoint = SimulationResult {
            final_register_values: state.registers.map(|r| FinalRegisterValue {
                value: r.value,
                last_access_timestamp: r.timestamp,
            }),
            final_pc: state.pc,
            final_timestamp: state.timestamp,
        };
        assert!(acc
            .handle_work_result(
                &prover,
                &mut cache,
                WorkerResult::SimulationResult(endpoint.clone()),
                &context
            )
            .is_empty());
        let returned = rx.recv().unwrap();
        assert!(acc
            .handle_work_result(&prover, &mut cache, returned, &context)
            .is_empty());
        assert!(rx.recv().is_err());
        assert_eq!(acc.pending_requests_count, 0);
        assert!(acc.inits_and_teardowns_memory_caps.is_empty());
        assert!(acc.circuit_families_memory_caps.is_empty());
        assert_eq!(acc.delegation_circuits_memory_caps.len(), 1);
        let family = &acc.delegation_circuits_memory_caps[&1991];
        assert_eq!(family.len(), 1);
        let caps = &family[&seq];
        assert_eq!(caps.len(), 8);
        assert!(caps.iter().all(|x| x.cap.len() == 2));
        let stored: Vec<_> = caps
            .iter()
            .flat_map(|x| x.cap.iter().flatten().copied())
            .collect();
        assert!(ownership::dense(family));
        let dense = ownership::dense(&acc.inits_and_teardowns_memory_caps)
            && acc
                .circuit_families_memory_caps
                .values()
                .all(ownership::dense)
            && acc
                .delegation_circuits_memory_caps
                .values()
                .all(ownership::dense);
        let mut result =
            assemble_result(acc, false, 0, 0, input.profile).into_memory_commitment_result();
        assert_eq!(result.final_register_values, endpoint.final_register_values);
        assert_eq!(result.final_pc, endpoint.final_pc);
        assert_eq!(result.final_timestamp, endpoint.final_timestamp);
        producer.finish(&mut result, dense);
        assert!(result
            .checked_owner(
                Some(batch_id),
                0,
                holder.execution_kind,
                prover.soundness_mode()
            )
            .is_some());
        assert!(result
            .checked_owner(
                Some(batch_id),
                0,
                ExecutionKind::Unified,
                prover.soundness_mode()
            )
            .is_none());
        stored
    }
}
