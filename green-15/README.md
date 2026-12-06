# Green's Open Problem 15 — 3-AP-Free Lipschitz Integer Graph

Lean 4 formalization proving `Green15.green_15` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/GreensOpenProblems/15.lean`).

Constructs an explicit $125$-Lipschitz function $f : \mathbb{N} \to \mathbb{Z}$ whose graph
$\{(n, f(n)) : n \in \mathbb{N}\} \subseteq \mathbb{Z}^2$ contains no non-trivial 3-term arithmetic
progressions, formalizing Jensen Kohlmeyer and Liam Kruer,
[*A Lipschitz integer graph without three-term arithmetic progressions*](https://liamkruer.com/assets/work/conjectures/problems/green-15/paper/proof.pdf)
(September 10, 2026; indexed at [liamkruer.com](https://liamkruer.com/)).

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `Set.IsAPOfLengthWith`,
  `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, and `Green15.green_15`.
- `Solution.lean` — connects `Green15.green_15` to `Green15`.
- `Green15/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Green15/Proof.lean` — 4-uniform 6-letter substitution construction and finite-state descent proof.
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
