"""Check the 16-vertex graph and count its Eulerian orientations."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path

N = 16
EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def end(first, join):
    """Subdivide the edge between the first two vertices of a K5."""
    edges = list(combinations(range(first, first + 5), 2))
    edges.remove((first, first + 1))
    return edges + [(first, join), (first + 1, join)]


def build_blocks():
    middle = list(combinations(range(6, 10), 2))
    middle.extend([(5, 6), (5, 7), (8, 10), (9, 10)])
    return end(0, 5), middle, end(11, 10)


def count_block(edges):
    """One bit per edge chooses its head. Visit every choice, no shortcuts."""
    degree = Counter(v for e in edges for v in e)
    count = 0
    for bits in product((0, 1), repeat=len(edges)):
        heads = Counter(e[b] for e, b in zip(edges, bits, strict=True))
        count += all(2 * heads[v] == d for v, d in degree.items())
    return count


def component(n, edges, vertex, cut=None):
    seen = {vertex}
    frontier = [vertex]
    while frontier:
        v = frontier.pop()
        for a, b in edges:
            if v in (a, b):
                w = a + b - v
                if w != cut and w not in seen:
                    if not 0 <= w < n:
                        raise ValueError("invalid vertex")
                    seen.add(w)
                    frontier.append(w)
    return seen


def graph6(n, edges):
    if not 1 <= n <= 62:
        raise ValueError("small graph6 records only")
    pairs = {tuple(sorted(e)) for e in edges}
    bits = "".join("1" if (i, j) in pairs else "0" for j in range(n) for i in range(j))
    bits += "0" * ((-len(bits)) % 6)
    return chr(n + 63) + "".join(
        chr(63 + int(bits[i : i + 6], 2)) for i in range(0, len(bits), 6)
    )


def checked_edges(n, edges):
    """Materialize an undirected, simple, 4-regular graph on 0 through n-1."""
    if type(n) is not int or n < 5:
        raise ValueError("a simple 4-regular graph needs at least five vertices")
    pairs = []
    degree = Counter()
    seen = set()
    for edge in edges:
        if not isinstance(edge, (tuple, list)) or len(edge) != 2:
            raise ValueError("expected two endpoints per edge")
        a, b = edge
        if any(type(v) is not int or not 0 <= v < n for v in edge):
            raise ValueError("expected integer vertex labels from 0 to n-1")
        key = (min(a, b), max(a, b))
        if a == b or key in seen:
            raise ValueError("loop or repeated undirected edge")
        seen.add(key)
        pairs.append(key)
        degree.update(key)
    if len(degree) != n or any(d != 4 for d in degree.values()):
        raise ValueError("expected degree four at every vertex")
    return pairs


def cut_vertices(n, edges):
    """Find all cut vertices of a small connected simple quartic graph."""
    pairs = checked_edges(n, edges)
    if len(component(n, pairs, 0)) != n:
        raise ValueError("expected a connected graph")
    return tuple(v for v in range(n)
                 if len(component(n, pairs, 1 if v == 0 else 0, cut=v)) < n - 1)


def full_count(n, edges):
    """Count a simple quartic graph without assuming the block product formula.

    At v, choose which remaining incident edges are directed *into* v.
    Each other endpoint gets one more incoming edge on unchosen edges.
    Entries of a state record incoming degrees of vertices still to visit.
    """
    edges = checked_edges(n, edges)
    neighbors = [[] for _ in range(n)]
    for a, b in edges:
        neighbors[a].append(b)
    states = {(0,) * n: 1}
    for v, others in enumerate(neighbors):
        following = Counter()
        for state, weight in states.items():
            for inward in combinations(others, 2 - state[0]):
                next_state = list(state[1:])
                for w in others:
                    if w not in inward:
                        next_state[w - v - 1] += 1
                if all(t <= 2 for t in next_state):
                    following[tuple(next_state)] += weight
        states = following
    return states.get((), 0)


def read_graph():
    lines = (EXAMPLES / "counterexample.edges").read_text(encoding="ascii").splitlines()
    edges = [tuple(map(int, line.split())) for line in lines]
    if len(edges) != 2 * N or len(set(edges)) != len(edges):
        raise ValueError("expected 32 distinct edges")
    if not all(0 <= a < b < N for a, b in edges):
        raise ValueError("expected ordered endpoints 0 <= a < b < 16")
    if cut_vertices(N, edges) != (5, 10):
        raise ValueError("expected cut vertices 5 and 10")
    if component(N, edges, 0, cut=5) != set(range(5)):
        raise ValueError("deleting 5 should isolate the left end")
    record = (EXAMPLES / "counterexample.g6").read_text(encoding="ascii").strip()
    if graph6(N, edges) != record:
        raise ValueError("graph6 record differs from the edge list")
    return edges


def main():
    edges = read_graph()
    blocks = build_blocks()
    if sorted(tuple(sorted(e)) for block in blocks for e in block) != edges:
        raise ValueError("edge list differs from the three blocks in sorted order")
    pieces = [count_block(block) for block in blocks]
    total = full_count(N, edges)
    if pieces != [24, 16, 24] or total != prod(pieces):
        raise ArithmeticError("orientation counts disagree")
    lhs, rhs = (4 * total) ** 7, 48 ** (N + 3)
    if lhs <= rhs:
        raise ArithmeticError("the graph does not exceed the proposed bound")
    # Remove the middle and identify the two degree-two junctions.
    control = full_count(11, end(0, 5) + end(6, 5))
    if control != 24 * 24 or (4 * control) ** 7 != 48 ** 14:
        raise ArithmeticError("the 11-vertex control should meet the bound exactly")
    print("16 vertices, 32 edges, simple, connected, 4-regular, cut vertices 5 and 10")
    print(f"Block counts {pieces}, whole graph {total}")
    print(f"(4 * {total})^7 / 48^{N + 3} = {Fraction(lhs, rhs)} > 1")
    print(f"11-vertex control: {control} orientations, equality")


if __name__ == "__main__":
    main()
