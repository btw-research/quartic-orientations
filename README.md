# Quartic Orientations

Use this 16-vertex graph to test a proposed upper bound on Eulerian orientations or check your own graph counter.

## When a search discards a valid graph

Give every edge an arrow. At each vertex two arrows must point in and two out. Count every assignment of arrows separately, including its complete reversal. An assignment that balances at every vertex is an **Eulerian orientation**.

An 11-vertex graph meets the proposed bound exactly. Add five vertices and the graph has **9,216 orientations**, more than the bound allows. The extra vertices multiply the count by 16. The bound grows by a little less. [Drop this cutoff](APPLICATIONS.md#check-an-upper-bound) if you use it to prune a search.

## What's inside

- A labelled graph in [edge list](examples/counterexample.edges) and [graph6](examples/counterexample.g6) formats.
- [Python counter](src/witness.py) and [tests](tests/test_witness.py) comparing counts by blocks and on the whole graph.
- [Lean 4 proof](Quartic/Counterexample.lean) of the 16-vertex counterexample and an [edge list check](Audit.lean). The proof excludes the Python code and the 11-vertex control.

## How five vertices change the answer

Picture two clusters joined at a single vertex. Each cluster has 24 ways to balance its arrows. At the join, one arrow has to point each way within each cluster, so any two choices fit together. That gives 24 × 24 = 576. Insert a middle block with 16 choices and the same reasoning gives 24 × 16 × 24 = 9,216.

## Quick start

Run from the repository root with Python 3.10 or newer. The standard library is enough.

```sh
python3 -BS src/witness.py
```

```text
16 vertices, 32 edges, simple, connected, 4-regular, cut vertices 5 and 10
Block counts [24, 16, 24], whole graph 9216
(4 * 9216)^7 / 48^19 = 256/243 > 1
11-vertex control: 576 orientations, equality
```

[src/witness.py](src/witness.py) checks the edge list against the construction below and the [graph6 record](examples/counterexample.g6). It tries every orientation of each block. Independently, it counts on the whole graph by visiting vertices in order, choosing enough incoming edges to bring each indegree to two and combining partial orientations with the same remaining indegrees.

## When can I use the bound?

- [Check the proposed ceiling](APPLICATIONS.md#check-an-upper-bound) on the 16-vertex example and the equality control together.
- [Test another counter](APPLICATIONS.md#test-an-orientation-counter) on the edge list and graph6 record. A count of 4,608 would suggest checking whether you counted each orientation and its reverse separately.
- [Check a different graph](APPLICATIONS.md#check-if-a-graph-qualifies) for an articulation point, also called a cut vertex. Deleting that vertex and its incident edges disconnects the graph.

## Compare the counts

[Bartzos and Samaris, arXiv:2609.06701v1, 6 September 2026, p. 20, Conjecture 1](https://arxiv.org/pdf/2609.06701v1#page=20) propose that a simple, connected, 4-regular graph $G$ with a cut vertex has at most $2^{-2} \cdot 48^{(n+3)/7}$ Eulerian orientations, where $n$ is its number of vertices.

The authors describe computations through 15 vertices just before the conjecture. This example has 16. It meets all four conditions and exceeds the proposed bound. Multiplying by four and taking seventh powers preserves the inequality. The proposed upper bound would require $(4 \cdot \mathrm{EO}(G))^7 \le 48^{n+3}$. The ratio after taking seventh powers is

$$
\frac{(4 \cdot 9216)^7}{48^{19}} = \frac{256}{243} > 1.
$$

## Build the graph

- **Left end.** Join every pair of vertices from 0 through 4. Replace edge 0–1 by the path 0–5–1.
- **Middle.** Join every pair from 6 through 9. Add paths 6–5–7 and 8–10–9. **Keep edges 6–7 and 8–9.** Dropping 6–7, for example, would leave vertices 6 and 7 with degree three.
- **Right end.** Join every pair from 11 through 15. Replace edge 11–12 by the path 11–10–12.

Vertices 5 and 10 each have two edges from each adjoining block. Every vertex has degree four. There are no loops or repeated edges. The blocks connect in a chain, and deleting 5 separates vertices 0 through 4 from the rest.

## Count by hand

**Why the counts multiply.** Sum indegree minus outdegree over vertices 0 through 4. Internal edges cancel. Of the two edges to vertex 5, one must point each way. The same argument applies at the other end. Thus every balanced orientation balances each block separately, and any three balanced block orientations fit together.

**Each end has 24 choices.** The two arrows on the subdivided edge must form a directed path. Replace the path by one arrow and count on the complete graph on five vertices. Pick one vertex and choose which two neighbours receive its arrows, in six ways. Orient the edge within each of the two pairs independently. Name the receiving pair $x \to y$ and the other pair $u \to v$. Now $y$ has both incoming arrows, so it must send arrows to $u$ and $v$. This forces $v \to x$ and $x \to u$. The count is $6 \cdot 2 \cdot 2 = 24$.

**The middle has 16 choices.** Within this block, shorten each two-edge path to one edge. Call vertices 6 and 7 pair $A$ and vertices 8 and 9 pair $B$. Each pair now has two distinguishable edges, the original edge and the shortened path. Balance across the cut between $A$ and $B$ forces exactly two of the four crossing edges to point from $A$ to $B$.

- If those two edges are disjoint, there are two choices for them. Each vertex gets one incoming crossing edge, so each doubled pair must split directions. This gives $2 \cdot 2 \cdot 2 = 8$ orientations.
- If they share an endpoint, there are four choices for that endpoint. Its two crossing arrows point the same way relative to it, forcing both arrows within its pair. The other pair splits directions in two ways, giving $4 \cdot 2 = 8$ orientations.

The three blocks give **24 × 16 × 24 = 9,216**.

**What does the middle change?** Remove it and identify the two junctions 5 and 10. The resulting graph has 11 vertices and one cut vertex. Each end still contributes two edges at the join, so every vertex still has degree four. Its $24^2 = 576$ orientations meet the proposed bound exactly, since $4 \cdot 576 = 48^2$. Restoring the middle adds five vertices and multiplies the count by 16. That extra factor is just large enough to violate the bound. The Python check includes both graphs. The Lean proof below concerns the 16-vertex graph.

## What Lean proves

With Elan, Git and network access for the first download, run from the repository root. [lean-toolchain](lean-toolchain) selects Lean 4.19.0 and [lake-manifest.json](lake-manifest.json) pins mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean ./Audit.lean
```

[Graph.lean](Quartic/Graph.lean) defines the hypotheses and the integer inequality. [Count16.lean](Quartic/Count16.lean) computes the block counts by kernel reduction and uses the [product rule](Quartic/Factor.lean). [Counterexample.lean](Quartic/Counterexample.lean) proves the graph satisfies the hypotheses and refutes the proposed inequality.

[Audit.lean](Audit.lean) compares the edges in the proof with the supplied edge list, restates the result and prints the axioms used by five theorems, ending with `Quartic.Witness.counterexample`. Expect no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The proof uses its own edge list and does not depend on the Python computation.

## Limits

The counterexample concerns Conjecture 1 in the cited version. It gives no replacement bound. The script checks two particular graphs. The Python recurrence requires simple graphs of degree four. Its memory use can grow exponentially with the number of vertices. A valid count for a graph with no cut vertex says nothing about this conjecture. Counting labelled orientations gives a different answer from counting up to symmetry.

## Reproduce and change an input

Run `python3 -BS -m unittest discover -s tests -v`. The [agent guide](AGENTS.md) shows how to check a smaller graph, reject a missing edge and audit the proof.

## Credit and terms

By Nick Oak with OpenAI Codex assistance in mathematics, proofs, software and writing. This work has not been peer reviewed.

The software, including the Lean files, is source-available under [PolyForm Noncommercial 1.0.0](LICENSE). Original writing is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) for scope and [CITATION.cff](CITATION.cff) for citation details. For separate commercial software terms, [open a non-confidential request](https://github.com/btw-research/quartic-orientations/issues). Issues are public.
