# Erdős Problem 790 — Near-Linear Sum-Free Subsets

Lean 4 formalization proving `Erdos790.erdos_790.parts.iii` (disproving a power saving $l(n) < n^{1-c}$)
and `Erdos790.erdos_790.variants.near_linear` ($l(n) \ge n^{1-\varepsilon}$ for all $\varepsilon > 0$)
from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/790.lean`).

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `DistinctSubsetSumFree`,
  `Guarantees`, `l`, `erdos_790.parts.iii`, and `erdos_790.variants.near_linear`.
- `Solution.lean` — connects both theorems to the proof in `Erdos790`.
- `Erdos790/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos790/Proof.lean` — dyadic-binning / cut-distance proof of the $\Omega(n / \log^2 n)$ lower bound.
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
