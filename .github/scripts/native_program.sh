#!/usr/bin/env bash
# From the repository root: bash .github/scripts/native_program.sh CLI cpu|gpu basic_fibonacci|hashed_fibonacci
# The counted pipeline supports a plain exit and exactly one unrolled pass.
set -euo pipefail

check_native_params() {
  local cli=$1 backend=$2 guest=$3 recursion=$4 digest=$5 out=$6 target
  [[ $backend == cpu || $backend == gpu ]]
  local program=(--bin "$guest/app.bin" --text "$guest/app.text")
  mkdir -p "$out"
  for target in cpu gpu; do
    "$cli" trusted-params "${program[@]}" --backend "$target" --target recursion-unified \
      --soundness-mode ethproofs-soundcalc --nevm-recursion-hash --output "$out/$target.json"
    "$cli" check-native-profile --backend "$target" --trusted-params "$out/$target.json" --expected-recursion "$recursion"
    if [[ $target == cpu ]]; then
      if command -v sha256sum >/dev/null; then
        printf '%s  %s\n' "$digest" "$out/cpu.json" | sha256sum -c -
      else
        printf '%s  %s\n' "$digest" "$out/cpu.json" | shasum -a 256 -c -
      fi
    else
      cmp "$out/cpu.json" "$out/gpu.json"
    fi
    if [[ $backend == "$target" ]]; then return 0; fi
  done
  return 1
}

verify_native_program() {
  local cli=$1 guest=$2 out=$3
  local args=(--bin "$guest/app.bin" --text "$guest/app.text" --trusted-params "$out/cpu.json")
  "$cli" verify "${args[@]}" --proof "$out/proof.json" --soundness-mode ethproofs-soundcalc

  # A wrong requested profile and a mislabeled artifact must both be rejected.
  if "$cli" verify "${args[@]}" --proof "$out/proof.json" --soundness-mode pessimistic-conjecture >"$out/wrong-mode.log" 2>&1; then
    echo 'Unexpected acceptance of a legacy mode' >&2
    return 1
  fi
  grep -Fq 'counted Ext6 requires recursion-unified, ethproofs-soundcalc and a plain exit' "$out/wrong-mode.log"
  sed -E 's/("soundness_mode":[[:space:]]*)"EthproofsSoundnessCalc"/\1"PessimisticConjecture"/' "$out/proof.json" >"$out/relabeled.json"
  if "$cli" verify "${args[@]}" --proof "$out/relabeled.json" --soundness-mode ethproofs-soundcalc >"$out/relabeled.log" 2>&1; then
    echo 'Unexpected acceptance of a mislabeled artifact' >&2
    return 1
  fi
  grep -Fq 'SoundnessModeMismatch' "$out/relabeled.log"
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  cli=$1 backend=$2 name=$3
  [[ $backend == cpu || $backend == gpu ]]
  out="output/native-$backend-$name"
  input=()
  case "$name" in
    basic_fibonacci)
      recursion=0x56b72124435cae5d6d08b600836c41fd8faf1a9a7a2987b56e7cd8f4697844fb
      digest=bb9b9468a5f3c22a8c6f4f5df01236002b02e54814923a9059a8e58e978f75ba
      ;;
    hashed_fibonacci)
      recursion=0x814d1378915170d761f1b090fdd3e44853b6138d8b2245ab1f81ad5d710ef0cd
      digest=3ec89c85603427ce0acd6c06f3bde1a362875b38b377a78131780fd4a991bc1d
      mkdir -p "$out"
      printf '0000000f00124f80' >"$out/input.txt"
      input=(--input-file "$out/input.txt")
      ;;
    *) echo 'Unknown native program' >&2; exit 1 ;;
  esac
  guest="examples/$name"
  check_native_params "$cli" "$backend" "$guest" "$recursion" "$digest" "$out"
  "$cli" prove --bin "$guest/app.bin" --text "$guest/app.text" --backend "$backend" \
    --target recursion-unified --soundness-mode ethproofs-soundcalc "${input[@]+"${input[@]}"}" \
    --output-dir "$out" --output-file proof.json
  verify_native_program "$cli" "$guest" "$out"
fi
