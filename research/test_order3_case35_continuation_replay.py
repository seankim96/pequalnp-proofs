"""Overlapping shards must agree on the entire completed job."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from order3_case35_continuation_frontier import assemble


class ContinuationReplay(unittest.TestCase):
    def test_repeated_job_must_match(self):
        results = Path(__file__).with_name("results")
        parent = results/"case35-first5-final-207.json"
        stage = results/"case35-first5-r209-fourth-208.json"
        self.assertEqual(assemble(parent, [stage]), assemble(parent, [stage, stage]))
        data = json.loads(stage.read_bytes())
        data["jobs"][0]["choices_sha256"] = "0"*64
        with TemporaryDirectory() as tmp:
            changed = Path(tmp)/"changed.json"
            changed.write_text(json.dumps(data))
            with self.assertRaises(AssertionError):
                assemble(parent, [stage, changed])
