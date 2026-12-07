# Proof of Erdős Problem 944

Standalone Palomar verification project proving `Erdos944.erdos_944` from `google-deepmind/formal-conjectures`: for every $k \ge 4$ and $r \ge 1$, there exists a $k$-vertex-critical graph $G$ such that every critical set of edges has cardinality strictly greater than $r$.

## Structure
- `Challenge.lean`: Target statement `Erdos944.erdos_944`.
- `Erdos944/Defs.lean`: Standalone definitions matching `Challenge.lean`.
- `Erdos944/Ws42Common.lean`: Shared chromatic-number isomorphism, punctured-coloring, and `ULift` transport lemmas.
- `Erdos944/Ws42K4Graph.lean`: $k = 4$ `ZMod n` Cayley-plus-chord graph construction and punctured coloring / bad-edge lower bound.
- `Erdos944/Ws42K4Arith.lean`: $k = 4$ CRT and character-deficit arithmetic data construction.
- `Erdos944/Ws42KGe5.lean`: $k \ge 5$ circulant graph construction and punctured coloring / bad-edge lower bound.
- `Erdos944.lean` & `Solution.lean`: Combine `k = 4` and `k ≥ 5` to prove `Erdos944.erdos_944`.

## References
- Liam Kruer and Jensen Kohlmeyer, *Vertex-critical four-chromatic graphs with no small critical edge set*, [hexagon:2611.00772v1](https://hexagonmath.org/2611.00772).
- Ema Skottová and Raphael Steiner, *Critical edge sets in vertex-critical graphs*, [arXiv:2508.08703](https://arxiv.org/abs/2508.08703).
- Paul Erdős, *On some aspects of my work with Gabriel Dirac*, Annals of Discrete Mathematics 41 (1989) ([erdosproblems.com/944](https://www.erdosproblems.com/944)).

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-944/comparator.json`.
