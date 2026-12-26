use riscv_transpiler::jit::JitRunnerRam;

use crate::upstream::SecurityLevel;
use execution_prover::config::{BackendConfiguration, ExecutionProverConfiguration};
use gpu_circuit_prover::config::GPU_SUPPORTED_SECURITY_LEVELS;
use gpu_prover_context::ProverContextConfig;

#[derive(Clone, Copy, Debug)]
pub struct GpuBackendConfiguration {
    pub memory_preset: MemoryPreset,
    pub prover_context_config: ProverContextConfig,
    pub host_allocators_per_device_count: usize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum MemoryPreset {
    /// Use the Ext6 arena after reserving context memory and slack.
    #[default]
    Auto,
    GiB30,
}

const EXT6_ARENA_BYTES: usize = 30 << 30;

pub(super) fn ext6_arena_bytes(available: usize) -> usize {
    assert!(
        available >= EXT6_ARENA_BYTES,
        "Ext6 requires at least a 30 GiB GPU arena"
    );
    EXT6_ARENA_BYTES
}

impl GpuBackendConfiguration {
    pub(super) fn context_config(self) -> ProverContextConfig {
        let mut config = self.prover_context_config;
        config.inputs_reserve_bytes = crate::memory_policy::INPUTS_RESERVE_BYTES;
        let block_size = 1usize
            .checked_shl(config.allocator_block_log_size)
            .expect("allocator_block_log_size must be less than usize::BITS");
        if let Some(blocks) = config.device_allocation_blocks_count {
            assert_eq!(
                self.memory_preset,
                MemoryPreset::Auto,
                "select a memory preset or an explicit arena block count, not both"
            );
            ext6_arena_bytes(blocks.checked_mul(block_size).expect("arena size overflow"));
        } else if self.memory_preset == MemoryPreset::GiB30 {
            assert!(
                EXT6_ARENA_BYTES.is_multiple_of(block_size),
                "memory preset arena must be aligned to the allocator block size"
            );
            config.device_allocation_blocks_count = Some(EXT6_ARENA_BYTES / block_size);
        }
        config
    }

    pub const fn supported_security_levels() -> &'static [SecurityLevel] {
        &GPU_SUPPORTED_SECURITY_LEVELS
    }
}

impl Default for GpuBackendConfiguration {
    fn default() -> Self {
        Self {
            memory_preset: MemoryPreset::Auto,
            prover_context_config: ProverContextConfig::default(),
            host_allocators_per_device_count: 128, // 8 GB
        }
    }
}

impl BackendConfiguration for GpuBackendConfiguration {
    fn execution_defaults(
        soundness_mode: execution_prover::config::SoundnessMode,
    ) -> ExecutionProverConfiguration<Self> {
        ExecutionProverConfiguration {
            max_thread_pool_threads: None,
            expected_concurrent_jobs: 1,
            replay_worker_threads_count: 8,
            host_allocator_backing_allocation_size: 1 << 26, // 64 MB
            host_allocators_per_job_count: 256,              // 16 GB
            min_free_host_allocators_per_job: 32,            // 2 GB
            soundness_mode,
            ram_config: JitRunnerRam::Medium, // 1Gb
            assume_canonical_mop_inputs: true,
            backend: Self::default(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cpu_ext6_requires_a_full_arena_before_allocation() {
        assert_eq!(ext6_arena_bytes(32 << 30), 30 << 30);
        assert_eq!(ext6_arena_bytes(30 << 30), 30 << 30);
        assert!(std::panic::catch_unwind(|| ext6_arena_bytes((30 << 30) - 1)).is_err());
        let mut config = GpuBackendConfiguration::default();
        config.prover_context_config.device_allocation_blocks_count = Some(21 << 10);
        assert!(std::panic::catch_unwind(|| config.context_config()).is_err());
    }

    #[test]
    fn cpu_memory_preset_configures_exact_arena() {
        for (preset, bytes) in [
            (MemoryPreset::Auto, None),
            (MemoryPreset::GiB30, Some(30usize << 30)),
        ] {
            let config = GpuBackendConfiguration {
                memory_preset: preset,
                ..Default::default()
            }
            .context_config();
            assert_eq!(
                config
                    .device_allocation_blocks_count
                    .map(|blocks| blocks << config.allocator_block_log_size),
                bytes
            );
        }
        let mut config = GpuBackendConfiguration::default();
        config.prover_context_config.device_allocation_blocks_count = Some(31 << 10);
        assert_eq!(
            config.context_config().device_allocation_blocks_count,
            Some(31 << 10)
        );
        config.memory_preset = MemoryPreset::GiB30;
        assert!(std::panic::catch_unwind(|| config.context_config()).is_err());
    }
}
