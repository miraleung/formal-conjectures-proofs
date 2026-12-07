# Erdős Problem 569

Lean 4 formalization proving `Erdos569.erdos_569` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/569.lean`).

## Theorem

For every $k \ge 1$, the optimal constant $c_k$ such that

$$R(C_{2k+1}, H) \le c_k m$$

for every finite graph $H$ on $m$ edges without isolated vertices is $c_k = 2k + 1$.

## Proof Idea

1. **Lower bound ($c_k \ge 2k + 1$)**: taking $H = K_2$ ($m = 1$) gives
   $R(C_{2k+1}, K_2) = 2k + 1$, so any valid $C > 0$ satisfies $C \ge 2k + 1$.
2. **Upper bound ($R(C_{2k+1}, H) \le (2k + 1)m$)**: proved by induction on $m$ via:
   - Coloring and path/cycle containment builders,
   - Häggkvist's path vs. complete bipartite lemma,
   - Cambie–Freschi structural reductions (Lemma 3 and Proposition 6),
   - Small-$m$ and second-neighborhood degree estimates, separating $2k + 1 = 3$, $2k + 1 = 5$,
     and $2k + 1 \ge 7$.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring
  `SimpleGraph.graphRamsey`, `Erdos569.erdos_569.answer`, and `Erdos569.erdos_569`.
- `Solution.lean` — connects `Erdos569.erdos_569` to the complete proof in `Erdos569`.
- `Erdos569/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos569/Proof.lean` — full Ramsey upper/lower bound proof (`Erdos569.erdos_569_proof`).
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and
  verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## Literature Search & Provenance

- **Problem statement:** Erdős, Faudree, Rousseau, and Schelp (1993); `erdosproblems.com/569`.
- **Resolving preprint:** S. Cambie and A. Freschi, *A general bound on $R(C_k, H)$* ([`arXiv:2606.11174`](https://arxiv.org/abs/2606.11174), Theorem 3, 2026).
- **Prior work adapted:** S. Cambie, A. Freschi, P. Morawski, K. Petrova, and A. Pokrovskiy, *Ramsey number of a cycle versus a graph of a given size* (`arXiv:2601.10238`, 2026), alongside Häggkvist's path-bipartite lemma.
- **Novelty:** Unknown — this is a source-based Lean 4 formalization adapting prior reductions; no first-presentation or priority claim is made.

## License

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
