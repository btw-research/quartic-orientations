"""Finite checks for the counterexample and two graphs without cut vertices."""

import tempfile
import unittest
from itertools import combinations
from pathlib import Path
from unittest.mock import patch

from src import witness


class OrientationTests(unittest.TestCase):
    def test_supplied_graph(self):
        edges = witness.read_graph()
        self.assertEqual(witness.cut_vertices(16, edges), (5, 10))
        self.assertEqual(witness.full_count(16, edges), 9216)
        flipped = [(b, a) for a, b in reversed(edges)]
        self.assertEqual(witness.full_count(16, iter(flipped)), 9216)
        self.assertEqual([witness.count_block(part) for part in witness.build_blocks()],
                         [24, 16, 24])

    def test_ends_only(self):
        edges = witness.end(0, 5) + witness.end(6, 5)
        self.assertEqual(witness.cut_vertices(11, edges), (5,))
        count = witness.full_count(11, edges)
        self.assertEqual(count, 576)
        self.assertEqual((4 * count) ** 7, 48 ** 14)

    def test_small_graphs_without_cut_vertices(self):
        # K5 and the octahedral graph. Compare the whole-graph recurrence
        # with a direct visit to every possible assignment of arrowheads.
        complete = list(combinations(range(5), 2))
        octahedron = [(a, b) for a, b in combinations(range(6), 2)
                      if a // 2 != b // 2]
        for n, edges in [(5, complete), (6, octahedron)]:
            with self.subTest(n=n):
                self.assertEqual(witness.cut_vertices(n, edges), ())
                self.assertEqual(witness.full_count(n, edges), witness.count_block(edges))
                for cut in range(n):
                    start = (cut + 1) % n
                    self.assertEqual(witness.component(n, edges, start, cut),
                                     set(range(n)) - {cut})

    def test_disconnected_graph(self):
        graph = list(combinations(range(5), 2)) + list(combinations(range(5, 10), 2))
        self.assertEqual(witness.full_count(10, graph), 24 ** 2)
        with self.assertRaisesRegex(ValueError, "connected"):
            witness.cut_vertices(10, graph)

    def test_bad_inputs(self):
        k5 = list(combinations(range(5), 2))
        for n, edges in [
            (4, k5), (6, k5), (5.0, k5), (5, k5[1:]),
            *[(5, [bad] + k5[1:]) for bad in [
                (0, 0), (2, 0), (0, 5), (-1, 1), (False, 1),
                (0, 1.0), "01", (0, 1, 2), None,
            ]],
        ]:
            with self.subTest(n=n, edges=edges):
                for check in (witness.full_count, witness.cut_vertices):
                    with self.assertRaises(ValueError):
                        check(n, edges)

    def test_dropped_edge_invalidates_witness(self):
        name = "counterexample.edges"
        lines = (witness.EXAMPLES / name).read_text(encoding="ascii").splitlines()
        lines.remove("6 7")
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / name).write_text("\n".join(lines) + "\n", encoding="ascii")
            with patch.object(witness, "EXAMPLES", Path(folder)):
                with self.assertRaisesRegex(ValueError, "32 distinct edges"):
                    witness.read_graph()


if __name__ == "__main__":
    unittest.main()
