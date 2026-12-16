"""A changed native setup row must fail freshness."""
import json
from pathlib import Path
import tempfile
import unittest
from check_setup_freshness import compare_artifact, sha_layout


class SetupFreshnessTest(unittest.TestCase):
    def test_only_use_the_exporter_build_layout(self):
        with tempfile.TemporaryDirectory() as directory:
            messages = Path(directory) / 'build.jsonl'
            package = 'path+file:///checkout/circuit_defs/sha256_group4#0.1.0'
            target = dict(reason='build-script-executed', package_id=package, out_dir='release/out')
            rows = [dict(target, reason='compiler-artifact'),
                    dict(target, package_id=package.replace('/circuit_defs/', '/other/'))]
            messages.write_text(''.join(json.dumps(row) + '\n' for row in rows))
            with self.assertRaisesRegex(ValueError, 'got 0'):
                sha_layout(messages)
            rows += [target, target]
            messages.write_text(''.join(json.dumps(row) + '\n' for row in rows))
            self.assertEqual(sha_layout(messages), Path('release/out/layout.json'))
            rows.append(dict(target, out_dir='another/out'))
            messages.write_text(''.join(json.dumps(row) + '\n' for row in rows))
            with self.assertRaisesRegex(ValueError, 'got 2'):
                sha_layout(messages)

    def test_complete_payload_is_compared(self):
        with tempfile.TemporaryDirectory() as directory:
            expected, fresh = [Path(directory) / name for name in ['expected.json', 'fresh.json']]
            expected.write_text('{"columns":[{"values":[0,1,2]}]}')
            fresh.write_text(json.dumps(json.loads(expected.read_text()), indent=2))
            compare_artifact(fresh, expected)
            fresh.write_text('{"columns":[{"values":[0,9,2]}]}')
            with self.assertRaisesRegex(ValueError, 'Native setup differs'):
                compare_artifact(fresh, expected)


if __name__ == '__main__':
    unittest.main()
