# Check a proposed limit on balanced orientations

A graph search can lose valid results if it treats a proposed upper bound as proven. Check the graph and the counting convention first. Use the supplied counterexample to test a pruning rule, or compare your counter with an independent computation on a small input.

## Trace the example

Use Python 3.10 or newer and the standard library. The commands need no installation or network access and leave no files behind. Start in the checkout root.

```sh
python3 -BS src/witness.py
python3 -BS -m unittest discover -s tests -v
```

[read_graph](src/witness.py) reads the 32 pairs in [the edge list](examples/counterexample.edges), each with the smaller endpoint first. The script checks the sorted list against the construction, the [graph6 record](examples/counterexample.g6), degrees, connectivity, simplicity and cut vertices. The construction needs **both** the direct edge 6–7 and the path 6–5–7. Removing the first leaves two degree-three vertices. The [tests](tests/test_witness.py) try that deletion in a temporary directory.

At a vertex the recurrence chooses which unprocessed edges must point towards it to reach two incoming arrows. It adds one incoming arrow to the far endpoint of each remaining edge and sums multiplicities for identical states. Expect 9,216 for all 32 edges, matching the product of three separate exhaustive counts, 24 × 16 × 24. The 11-vertex control gives 576. Check the [hand count](README.md#count-by-hand) if these answers disagree.

## Check a graph from another project

Save as `caller.py` outside the checkout. Give the functions a list of undirected edges, one pair per edge, using integers from zero through `n-1`. Either endpoint can come first. Each vertex must have four distinct neighbours. Keep a reusable list when passing the same edges to several functions.

```python
from itertools import combinations
from witness import count_block, cut_vertices, full_count

n = 5
edges = list(combinations(range(n), 2))
cuts = cut_vertices(n, edges)
count = full_count(n, edges)
assert count == count_block(edges)
print(n, count, cuts)
if cuts:
    print("exceeds", (4 * count) ** 7 > 48 ** (n + 3))
else:
    print("no cut vertex")
```

In the caller directory, set `QUARTIC_ROOT` to the absolute checkout path. Run

```sh
PYTHONPATH="$QUARTIC_ROOT/src" python3 -BS caller.py
```

Expect `5 24 ()` and `no cut vertex`. For a different input set `n = 6` and use `edges = [(a, b) for a, b in combinations(range(n), 2) if a // 2 != b // 2]`. This is the octahedral graph. Expect `6 38 ()` with the same refusal. Compare by exhaustive enumeration as in the caller. Use `count_block` only as a small independent check. It tries $2^m$ assignments for $m$ edges. For the 32-edge example enumerate each block separately.

`full_count` counts labelled orientations of simple 4-regular graphs, including disconnected graphs. Its state space can grow exponentially. `cut_vertices` also requires connectivity. Treat a `ValueError` as an input problem. An empty tuple means the connected graph lies outside the conjecture. See [when to compare counts](APPLICATIONS.md#check-if-a-graph-qualifies). Never use a result for orientations up to symmetry in this comparison.

## Audit the proof

Lean is the primary proof package. Keep [lakefile.toml](lakefile.toml), [the lock](lake-manifest.json), [Quartic](Quartic.lean) and [Audit.lean](Audit.lean) together at the root so that Lake resolves modules and the audit reads the same example. With Elan, Git and network access for toolchain, dependency and cache downloads, run from the checkout root.

```sh
lake exe cache get
lake build
lake env lean ./Audit.lean
```

Allow disk space for mathlib and build products under `.lake/` and the local cache. The audit checks the serialized edge list and prints the dependencies of five theorems. Only `propext`, `Classical.choice` and `Quot.sound` should occur. Inspect the [graph predicates](Quartic/Graph.lean), [gluing argument](Quartic/Factor.lean), [counts](Quartic/Count16.lean) and [conclusion](Quartic/Counterexample.lean). This proves a counterexample. Python, the control and other graphs need independent checks.

After changing a counter, rerun the Python commands and the external caller. After changing the graph, preserve both encodings, the construction and the proof together. Repeat the entire audit and recalculate the expected counts. A new input does not inherit the theorem.

Cite [Nick Oak and the revision used](CITATION.cff). See [NOTICE](NOTICE) and [LICENSE](LICENSE) before adapting or redistributing files. Software, examples, proofs and code snippets use PolyForm Noncommercial 1.0.0. Original writing uses CC BY 4.0.
