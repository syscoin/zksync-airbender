use verifier_common::errors::DebugErrorCreator;

macro_rules! catalogue {
    ($($name:ident => $path:literal,)*) => {
        $(#[path = $path] mod $name;)*

        #[test]
        fn link_all_verifiers() {
            type Stream = core::iter::Copied<core::slice::Iter<'static, u32>>;
            assert!(!verifier_common::USE_REDUCED_BLAKE2_ROUNDS);
            $(
                assert_eq!($name::common::EXT_DEGREE, 6);
                let merged = stringify!($name) == "compression";
                assert_eq!($name::constants::CAP_SIZE, if merged { 8 } else { 16 });
                let expected = match stringify!($name) {
                    "compression" => 107,
                    "unified_reduced_machine" => 201,
                    "blake2_with_extended_control" => 164,
                    _ => 328,
                };
                assert_eq!($name::constants::WHIR_QUERIES[0], expected, stringify!($name));
                let _ = std::hint::black_box($name::verify::<Stream, DebugErrorCreator> as *const ());
            )*
            assert_eq!(compression::constants::TRACE_LEN_LOG2, 23);
            assert_eq!(compression::constants::NUM_MEMORY_COMMITS, 1);
            assert_eq!(compression::constants::NUM_WITNESS_COMMITS, 0);
        }
    };
}

catalogue! {
    add_sub_lui_auipc_mop => "../../verifier/src/generated/add_sub_lui_auipc_mop/native140/mod.rs",
    bigint_with_extended_control => "../../verifier/src/generated/bigint_with_extended_control/native140/mod.rs",
    blake2_g_function => "../../verifier/src/generated/blake2_g_function/native140/mod.rs",
    blake2_with_extended_control => "../../verifier/src/generated/blake2_with_extended_control/native140/mod.rs",
    compression => "../../verifier/src/generated/unified_reduced_machine/native140_compression/mod.rs",
    inits_and_teardowns => "../../verifier/src/generated/inits_and_teardowns/native140/mod.rs",
    jump_branch_slt => "../../verifier/src/generated/jump_branch_slt/native140/mod.rs",
    keccak_chi5 => "../../verifier/src/generated/keccak_chi5/native140/mod.rs",
    keccak_column_parity => "../../verifier/src/generated/keccak_column_parity/native140/mod.rs",
    keccak_special5 => "../../verifier/src/generated/keccak_special5/native140/mod.rs",
    keccak_theta_rho => "../../verifier/src/generated/keccak_theta_rho/native140/mod.rs",
    mem_subword_only => "../../verifier/src/generated/mem_subword_only/native140/mod.rs",
    mem_word_only => "../../verifier/src/generated/mem_word_only/native140/mod.rs",
    sha256_group4 => "../../verifier/src/generated/sha256_group4/native140/mod.rs",
    shift_binop => "../../verifier/src/generated/shift_binop/native140/mod.rs",
    unified_reduced_machine => "../../verifier/src/generated/unified_reduced_machine/native140/mod.rs",
    unsigned_mul_div => "../../verifier/src/generated/unsigned_mul_div/native140/mod.rs",
}
