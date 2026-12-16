#!/usr/bin/env python3
"""Export each imported native setup and compare its complete canonical bytes.

The exporter uses the current Rust tables. Each run uses a scratch directory.
The imported setup inventory comes from the Lake input declarations.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import struct
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_circuit_json import setup_paths


# SYSCOIN: The kernel imports the 2^23 compression layout. Independently
# pin both 2^24 native exports for the same four instruction program.
NATIVE_UNIFIED = {
    False: '2016cbca46bbaba62429d9244f43d8e98b38b006e35e7ff233ba42e4c5db5ca6',
    True: '88a09454fab20d4d6408ea1f94326cf9f3263ade02eaf29853f29e65780b5f9c',
}


def canonical_bytes(fresh):
    # The exporter can add whitespace. The retained format is compact JSON with no newline.
    return json.dumps(json.loads(fresh.read_bytes()), separators=(',', ':'), allow_nan=False).encode()


def compare_artifact(fresh, expected):
    if canonical_bytes(fresh) != expected.read_bytes():
        raise ValueError(f'Native setup differs from imported bytes: {expected.name}')


# SYSCOIN: A workspace may contain layouts from multiple builds or profiles.
def sha_layout(messages):
    with messages.open() as stream:
        outputs = {Path(row['out_dir']) / 'layout.json' for row in map(json.loads, stream)
                   if row['reason'] == 'build-script-executed'
                   and row['package_id'].partition('#')[0].endswith('/circuit_defs/sha256_group4')}
    if len(outputs) != 1:
        raise ValueError(f'Expected one SHA group4 layout from the exporter build, got {len(outputs)}')
    return outputs.pop()


def compare_lookup_inputs(layout, canonical, directory):
    model = Path(__file__).resolve().parents[2] / 'syscoin'
    uncached = Path(directory) / 'unified-uncached.json'
    uncached.write_bytes(canonical)
    table = subprocess.check_output([sys.executable, '-IB', str(model / 'lookup_inputs.py'),
                                     '--sha-layout', str(layout), '--unified-setup', str(uncached)])
    if table != (model / 'proofs/LookupInputs.lean').read_bytes():
        raise ValueError('Native lookup counts differ from the Lean table')
    # SYSCOIN: identical term counts can hide a changed RAM port or gate.
    subprocess.run([sys.executable, '-IB', str(model / 'sha4_layout.py'), str(layout)], check=True)
    print('PASS native lookup counts for SHA group4 and uncached unified 2^24', flush=True)


def check(exporter, messages=None):
    paths = setup_paths()
    if not paths:
        raise ValueError('No imported setups found')
    environment = dict(os.environ, RAYON_NUM_THREADS='1')
    repository = Path(__file__).resolve().parents[3]
    with tempfile.TemporaryDirectory(prefix='airbender-setup-') as directory:
        program = Path(directory) / 'program.bin'
        program.write_bytes(struct.pack('<4I', 0x13, 0x00408093, 0x6f, 0x007181b3))
        workers = {'bigint', 'blake-g', 'blake-round', 'keccak', 'keccak-column-parity',
                   'keccak-theta-rho', 'keccak-chi5', 'inits-and-teardowns'}
        for expected in paths:
            fresh = Path(directory) / expected.name
            log = Path(directory) / (expected.stem + '.log')
            if expected.stem == 'decoder-smoke':
                command = ['cargo', 'test', '--locked', '-p', 'prover', '--lib',
                           'setup_json_roundtrip_preserves_materialized_columns_and_program']
                export_environment = dict(environment, AIRBENDER_SETUP_JSON_FIXTURE=str(fresh),
                                          CARGO_PROFILE_DEV_DEBUG='0', CARGO_PROFILE_TEST_DEBUG='0',
                                          CARGO_BUILD_JOBS='2')
            else:
                inputs = ['-', '-'] if expected.stem in workers else [str(program), str(program)]
                family = 'unified23' if expected.stem == 'unified' else expected.stem
                command = [str(exporter.resolve()), family, *inputs, str(fresh)]
                export_environment = environment
            with log.open('w') as stream:
                result = subprocess.run(command, cwd=repository, env=export_environment,
                                        stdout=stream, stderr=subprocess.STDOUT)
            if result.returncode:
                raise ValueError(f'Native setup export failed: {expected.stem}; {log.read_text()[-1200:]}')
            compare_artifact(fresh, expected)
            print(f'PASS native setup bytes: {expected.name}', flush=True)
        native = Path(directory) / 'unified-native.json'
        for cached, expected_hash in NATIVE_UNIFIED.items():
            command = [str(exporter.resolve()), 'unified', str(program), str(program), str(native)]
            if cached:
                command.append('--cached')
            subprocess.run(command, cwd=repository, env=environment, check=True)
            canonical = canonical_bytes(native)
            actual = hashlib.sha256(canonical).hexdigest()
            if actual != expected_hash:
                raise ValueError(f'Native 2^24 unified setup changed (cached={cached}): {actual}')
            print(f'PASS native 2^24 unified setup (cached={cached})', flush=True)
            if not cached and messages is not None:
                compare_lookup_inputs(sha_layout(messages), canonical, directory)
    print(f'PASS {len(paths)} imported native setups')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exporter', type=Path, required=True)
    parser.add_argument('--exporter-messages', type=Path, help='Cargo JSON from the exporter build')
    args = parser.parse_args()
    check(args.exporter, args.exporter_messages)
