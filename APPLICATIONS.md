# Can a search discard this graph?

## Check an upper bound

You are checking a proposed ceiling on the number of ways to direct edges. The graph must be simple, connected and 4-regular, with a vertex whose removal disconnects it. Count each direction assignment separately, including global reversals.

Use the supplied [edge list](examples/counterexample.edges) or [graph6 record](examples/counterexample.g6) as a regression case. Run `python3 -BS src/witness.py` from the repository root. The [whole-graph count](src/witness.py) gives 9,216. An implementation using [Conjecture 1](https://arxiv.org/pdf/2609.06701v1#page=20) as a hard cutoff would exclude this valid example. Remove that cutoff. Keep the 11-vertex control, where a count of 576 meets the proposed bound exactly.

The [Lean theorem](Quartic/Counterexample.lean) establishes the violation on 16 vertices. The control is a [finite check](tests/test_witness.py) with a [hand count](README.md#count-by-hand). If edge 6–7 is missing, two vertices have degree three and the comparison no longer applies. This example cannot certify an upper bound for other graphs.
## Test an orientation counter

If your program reads graph6, use [this single record](examples/counterexample.g6). Otherwise import the [32 edge pairs](examples/counterexample.edges). Count orientations of the labelled edges. Compare your answer with `python3 -BS src/witness.py`. You should get 9,216 by both the block count and the [whole-graph recurrence](src/witness.py).

If you obtain 4,608, check for an edge whose direction is fixed. Reversing every arrow pairs all solutions with one direction of that edge with all solutions having the other direction. The same factor of two appears if you identify reversals. Check the convention before changing the algorithm. The two totals alone cannot tell you which convention the program used. A count up to relabelling is a different problem.

## Check if a graph qualifies

You have a small graph on vertices `0` through `n-1` and wonder whether a high count also contradicts the conjecture. Use [the caller](AGENTS.md#check-a-graph-from-another-project) with your own undirected edges. `cut_vertices` rejects loops, repeated edges, invalid degrees and disconnected graphs. An empty result rules out this comparison.

For example, the complete graph on five vertices has 24 Eulerian orientations. Delete any one vertex and the other four remain connected. Its count cannot refute this conjecture. The [tests](tests/test_witness.py) also distinguish two disjoint copies from the connected 11-vertex graph. Each has 576 orientations, yet only the connected example has the required cut vertex.

When there is a cut vertex, compare `(4 * count) ** 7` with `48 ** (n + 3)` using integers. A larger left side refutes the proposed ceiling on your graph. Equality or a smaller value settles only this instance. For large inputs the recurrence can exhaust memory. Start with the included examples.
