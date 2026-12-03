# Proof of Erdős Problem 944

Standalone Palomar verification project proving `Erdos944.erdos_944` from `google-deepmind/formal-conjectures`: for every $k \ge 4$ and $r \ge 1$, there exists a $k$-vertex-critical graph $G$ such that every critical set of edges has cardinality strictly greater than $r$.

## Structure
- `Challenge.lean`: Target statement `Erdos944.erdos_944`.
- `Erdos944/Ws42Common.lean`: Shared chromatic-number isomorphism, punctured-coloring, and `ULift` transport lemmas.
- `Erdos944/Ws42K4Graph.lean`: $k = 4$ cyclic graph construction and punctured coloring / bad-edge lower bound.
- `Erdos944/Ws42K4Arith.lean`: $k = 4$ CRT and character-deficit arithmetic data construction.
- `Erdos944/Ws42KGe5.lean`: $k \ge 5$ circulant graph construction and punctured coloring / bad-edge lower bound.
- `Solution.lean`: Combines `k = 4` and `k ≥ 5` to prove `Erdos944.erdos_944`.
