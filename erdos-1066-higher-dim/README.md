# Erdős Problem 1066 — Higher-Dimensional Variant (Disproof)

Lean 4 formalization proving `Erdos1066.erdos_1066.variants.higher_dim` (disproof) from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/1066.lean`).

## Theorem

There does **not** exist a universal constant $c > 0$ such that for all $d \ge 1$ and $n \in \mathbb{N}$,

$$g_d(n) \ge \frac{c n}{d},$$

where $g_d(n)$ is the maximum $m$ such that every $n$-point set in $\mathbb{R}^d$ with minimum
pairwise distance $\ge 1$ contains an $m$-point subset with pairwise distances $> 1$.

## Proof Idea

For every $t \ge 0$, using the finite field $\mathbb{F}_{2^{2t+1}}$ and trace characters, we
construct a configuration of $n = 2^{4t+3}$ points in $\mathbb{R}^d$ ($d = 3 \cdot 2^{2t+1}$)
with minimum distance $1$ and only two distinct non-zero pairwise distances. Any subset with pairwise
distances $> 1$ has strictly negative off-diagonal inner products, forcing its cardinality to be at
most $2^{t+1} + 2$, whereas $n / d = \frac{4}{3} \cdot 2^{2t+1} \gg 2^{t+1}$.

## Repository Layout

- `Challenge.lean` — statement-only surface declaring `Erdos1066.gDim` and
  `Erdos1066.erdos_1066.variants.higher_dim`.
- `Solution.lean` — connects `Erdos1066.erdos_1066.variants.higher_dim` to `Erdos1066HigherDim`.
- `Erdos1066HigherDim/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos1066HigherDim/Proof.lean` — finite-field construction and independence bound (`erdos_1066_higher_dim_proof`).
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and verification script.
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

- **Problem statement:** Erdős Problem 1066, reported in R. Pollack, *Increasing the minimum distance of a set of points*, J. Combin. Theory Ser. A 40 (1985), 450 (`erdosproblems.com/1066`).
- **Construction adapted:** A. R. Calderbank, P. J. Cameron, W. M. Kantor, and J. J. Seidel, *Z4-Kerdock codes, orthogonal spreads, and extremal Euclidean line-sets*, Proc. London Math. Soc. (3) 75 (1997), 436–480.
- **Novelty:** Unknown — no exhaustive search of the extremal geometry or coding-theory literature was performed, so this application may already be known to specialists. No first-presentation or priority claim is made.

## License

Licensed under the [Apache License 2.0](../LICENSE).
