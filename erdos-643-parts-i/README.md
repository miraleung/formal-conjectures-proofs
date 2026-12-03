# Erdős Problem 643 (Part i) — Distinct Unions of Disjoint Edges

Lean 4 formalization proving `Erdos643.erdos_643.parts.i` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/643.lean`).

## Theorem

Let $f(n; t)$ (`Erdos643.forcingThreshold n t`) be the least integer such that every $t$-uniform
hypergraph on $n$ vertices with at least $f(n; t)$ edges contains four distinct edges $A, B, C, D$
satisfying $A \cup B = C \cup D$ and $A \cap B = C \cap D = \emptyset$. Then for every $t \ge 1$,

$$f(n; t) \sim \begin{cases}
n & (t = 1), \\
\tfrac{1}{2} n^{3/2} & (t = 2), \\
\binom{n}{t - 1} & (t \ge 3)
\end{cases}
\qquad (n \to \infty).$$

## Proof Idea

- **$t = 1$**: Direct counting on singleton edges gives $f(n; 1) \sim n$.
- **$t = 2$**: Lower bound via the Erdős–Rényi polarity graph on $\mathrm{PG}(2, p)$ combined with
  a self-contained short-interval prime gap theorem (proved via Newman's analytic Tauberian theorem);
  upper bound via Kővári–Sós–Turán ($C_4$-free graphs).
- **$t = 3$**: Discharging on the $3$-partite auxiliary `TriGraph` associated with each hyperedge
  yields the sharp upper bound $\binom{n}{2} + 1$, matching the full star lower bound.
- **$t \ge 4$**: Local star potential inequalities, matrix rounding and Baranyai-type partitioning,
  and a bipartite hypergraph deletion lemma yield $f(n; t) \sim \binom{n}{t - 1}$.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring
  `Finset.IsUniform`, `Finset.HasRepeatedDisjointUnion`, `Hypergraph.extremalNumber`,
  `Erdos643.forcingThreshold`, `Erdos643.erdos_643.parts.i.answer`, and `Erdos643.erdos_643.parts.i`.
- `Solution.lean` — connects `Erdos643.erdos_643.parts.i` to the complete proof.
- `Erdos643PartsI/Defs.lean` — shared definitions and basic API lemmas.
- `Erdos643PartsI/PrimeGap.lean` — self-contained short-interval prime existence via Newman's Tauberian theorem.
- `Erdos643PartsI/Case12.lean` — exact asymptotics for $t = 1$ and $t = 2$ (given prime gaps).
- `Erdos643PartsI/LocalStar.lean` — local star potential method for high-rank hypergraphs.
- `Erdos643PartsI/Baranyai.lean` — matrix rounding, Baranyai partitioning, and intersecting tail bounds.
- `Erdos643PartsI/DeletionLemma.lean` — bipartite hypergraph deletion lemma.
- `Erdos643PartsI/RankGe4.lean` — asymptotic threshold for all $t \ge 4$.
- `Erdos643PartsI/Rank3.lean` — rank-$3$ `TriGraph` framework and potential inequalities.
- `Erdos643PartsI/Rank3Sec3.lean` — rank-$3$ Section 3 structural reductions.
- `Erdos643PartsI/Rank3Sec4.lean` — rank-$3$ hypergraph bridge, discharging, and $t = 3$ asymptotic formula.
- `Erdos643PartsI.lean` — combines all cases into `Erdos643.erdos_643_parts_i_proof`.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## Literature Search & Provenance

- **Problem statement:** Paul Erdős, Problem 643 (`erdosproblems.com/643`).
- **Prior work adapted:** Z. Füredi (1984) for foundational bounds and $t = 2$; H. Huang, J. Ma, and T. Yang (`arXiv:2609.37744`, 2026) for $t \ge 4$; L. Zhang (`arXiv:2610.34038`, 2026) for $t = 3$; background context from O. Pikhurko and J. Verstraëte (2009).
- **Y. Liu (2026) citation:** `Challenge.lean` also lists Y. Liu, *Extremal Uniform Hypergraphs with Distinct Unions of Disjoint Edges* (2026) on the same problem; no exhaustive comparison against Y. Liu (2026) has been performed, so its exact mathematical relationship to this formalization is unknown.
- **Novelty:** Unknown — this project is a source-based Lean 4 formalization adapting prior work across uniformities; no first-presentation or priority claim is made.

## License

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
