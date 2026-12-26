//! Replace inner proof streams with natively verified challenges and outputs.
use super::StatementOutput;
use full_statement_verifier::{
    delegation_circuits_setups::ethproofs_soundcalc::DELEGATION_CIRCUITS_SETUP_PARAMS,
    delegation_params::ethproofs_soundcalc::reduced_machine_delegation_circuit_verifiers,
    imports::{ethproofs_soundcalc as circuits, DelegationCircuitOutput, UnifiedCircuitOutput},
    statement_common::read_setup_cap,
    unified_circuit_statement::verify_full_statement_for_unified_circuit,
    verifier_common::{
        errors::{DebugErrorCreator, VerificationError},
        field::{baby_bear::base::BabyBearField, baby_bear::ext6::BabyBearExt6},
        prover::definitions::{GKRExternalChallenges, DEFAULT_CAP_SIZE},
        InitsAndTeardownsProduct, VerifierOutput, USE_REDUCED_BLAKE2_ROUNDS,
    },
};

type Challenges = GKRExternalChallenges<BabyBearField, BabyBearExt6>;
type CircuitFn<I, O> = fn(&Challenges, &mut I) -> Result<O, VerificationError>;

// Explicit words avoid serializing Rust layout, padding, or uninitialized bytes.
trait Words: Sized {
    fn write(&self, dst: &mut Vec<u32>);
    fn read(src: &mut impl Iterator<Item = u32>) -> Self;
}

impl Words for u32 {
    fn write(&self, dst: &mut Vec<u32>) {
        dst.push(*self);
    }
    fn read(src: &mut impl Iterator<Item = u32>) -> Self {
        src.next().expect("missing mock word")
    }
}

impl<T: Words, const N: usize> Words for [T; N] {
    fn write(&self, dst: &mut Vec<u32>) {
        for value in self {
            value.write(dst);
        }
    }
    fn read(src: &mut impl Iterator<Item = u32>) -> Self {
        core::array::from_fn(|_| T::read(src))
    }
}

impl Words for BabyBearExt6 {
    fn write(&self, dst: &mut Vec<u32>) {
        [
            self.c0.c0, self.c0.c1, self.c1.c0, self.c1.c1, self.c2.c0, self.c2.c1,
        ]
        .map(|v| v.to_u32())
        .write(dst);
    }
    fn read(src: &mut impl Iterator<Item = u32>) -> Self {
        Self::from_array_of_base(core::array::from_fn(|_| {
            let word = u32::read(src);
            assert!(
                word < BabyBearField::ORDER,
                "noncanonical mock field element"
            );
            BabyBearField::new(word)
        }))
    }
}

impl Words for Challenges {
    fn write(&self, dst: &mut Vec<u32>) {
        self.permutation_argument_linearization_challenges
            .write(dst);
        self.permutation_argument_additive_part.write(dst);
    }
    fn read(src: &mut impl Iterator<Item = u32>) -> Self {
        Self {
            permutation_argument_linearization_challenges: Words::read(src),
            permutation_argument_additive_part: Words::read(src),
            _marker: core::marker::PhantomData,
        }
    }
}

impl<const IT: usize, const CAP: usize, const MEM: usize, const SETUP: usize> Words
    for VerifierOutput<BabyBearExt6, IT, CAP, MEM, SETUP>
{
    fn write(&self, dst: &mut Vec<u32>) {
        self.inits_and_teardowns_top_bits.write(dst);
        self.memory_caps.write(dst);
        self.setup_caps.write(dst);
        self.grand_product_read_set_accumulator.write(dst);
        self.grand_product_write_set_accumulator.write(dst);
        match self.inits_and_teardowns {
            None => 0u32.write(dst),
            Some(product) => {
                1u32.write(dst);
                product.read_product.write(dst);
                product.write_product.write(dst);
            }
        }
    }
    fn read(src: &mut impl Iterator<Item = u32>) -> Self {
        Self {
            inits_and_teardowns_top_bits: Words::read(src),
            memory_caps: Words::read(src),
            setup_caps: Words::read(src),
            grand_product_read_set_accumulator: Words::read(src),
            grand_product_write_set_accumulator: Words::read(src),
            inits_and_teardowns: match u32::read(src) {
                0 => None,
                1 => Some(InitsAndTeardownsProduct {
                    read_product: Words::read(src),
                    write_product: Words::read(src),
                }),
                _ => panic!("invalid mock i/t product tag"),
            },
        }
    }
}

struct Stream<I, const RECORD: bool> {
    source: I,
    statement: Vec<u32>,
    inside_verifier: bool,
}

impl<I: Iterator<Item = u32>, const RECORD: bool> Iterator for Stream<I, RECORD> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        let word = self.source.next()?;
        if RECORD && !self.inside_verifier {
            self.statement.push(word);
        }
        Some(word)
    }
}

fn inner<I: Iterator<Item = u32> + Send + Sync, O: Words, const RECORD: bool>(
    challenges: &Challenges,
    nds: &mut Stream<I, RECORD>,
    real: CircuitFn<Stream<I, RECORD>, O>,
) -> Result<O, VerificationError> {
    if RECORD {
        assert!(!nds.inside_verifier);
        nds.inside_verifier = true;
        let output = real(challenges, nds)?;
        nds.inside_verifier = false;
        challenges.write(&mut nds.statement);
        output.write(&mut nds.statement);
        Ok(output)
    } else {
        assert_eq!(
            Challenges::read(nds),
            *challenges,
            "mock challenge mismatch"
        );
        Ok(O::read(nds))
    }
}

macro_rules! inner_verifier {
    ($name:ident, $output:ty) => {
        fn $name<I: Iterator<Item = u32> + Send + Sync, const RECORD: bool>(
            challenges: &Challenges,
            nds: &mut Stream<I, RECORD>,
        ) -> Result<$output, VerificationError> {
            inner(
                challenges,
                nds,
                circuits::$name::verify::<_, DebugErrorCreator>,
            )
        }
    };
}

inner_verifier!(unified_reduced_machine, UnifiedCircuitOutput);
inner_verifier!(blake2_with_extended_control, DelegationCircuitOutput);

fn statement<I: Iterator<Item = u32> + Send + Sync, const RECORD: bool>(
    nds: &mut Stream<I, RECORD>,
) -> StatementOutput {
    let mut table = reduced_machine_delegation_circuit_verifiers::<_, DebugErrorCreator>();
    // Leave unsupported recursion delegations on their production rejection paths.
    let blake = full_statement_verifier::definitions::DELEGATION_TYPES
        .iter()
        .position(|&csr| csr == common_constants::BLAKE2S_DELEGATION_CSR_REGISTER)
        .unwrap();
    table[blake] = blake2_with_extended_control::<I, RECORD>;
    // SAFETY: the production reader initializes the entire cap and the statement
    // uses the same setup and delegation order as the native recursion verifier.
    let output = unsafe {
        let setup = read_setup_cap::<_, DEFAULT_CAP_SIZE>(nds);
        verify_full_statement_for_unified_circuit::<
            _,
            DebugErrorCreator,
            false,
            USE_REDUCED_BLAKE2_ROUNDS,
            _,
            _,
        >(
            &setup,
            unified_reduced_machine::<I, RECORD>,
            &DELEGATION_CIRCUITS_SETUP_PARAMS,
            &table,
            nds,
        )
    }
    .expect("statement verifier rejected input");
    assert!(nds.next().is_none(), "statement verifier left NDS words");
    output
}

pub fn record(source: impl Iterator<Item = u32> + Send + Sync) -> (StatementOutput, Vec<u32>) {
    let mut nds = Stream::<_, true> {
        source,
        statement: Vec::new(),
        inside_verifier: false,
    };
    let output = statement(&mut nds);
    (output, nds.statement)
}

pub fn verify_mocked(source: impl Iterator<Item = u32> + Send + Sync) -> StatementOutput {
    statement(&mut Stream::<_, false> {
        source,
        statement: Vec::new(),
        inside_verifier: false,
    })
}
