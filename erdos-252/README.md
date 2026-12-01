# Erdős Problem 252 — Irrationality of $\sum \sigma_k(n)/n!$

Lean 4 formalization proving `Erdos252.erdos_252` and `Erdos252.erdos_252.variants.k_ge_five` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/252.lean`).

## Theorems

For every $k \ge 1$ (and in particular for $k \ge 5$),

$$\sum_{n=0}^{\infty} \frac{\sigma_k(n)}{n!} \notin \mathbb{Q}.$$

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `Erdos252.erdos_252_sum`,
  `Erdos252.erdos_252`, and `Erdos252.erdos_252.variants.k_ge_five`.
- `Solution.lean` — connects both theorems to the full proof in `Erdos252`.
- `Erdos252/Defs.lean` — shared definition `Erdos252.erdos_252_sum` matching `Challenge.lean`.
- `Erdos252/Proof.lean` — complete unconditional proof via factorial-tail expansions and CRT progressions.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator verification setup.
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
