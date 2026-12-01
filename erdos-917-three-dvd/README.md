# Erdős Problem 917 — Disproof of the $3 \mid k$ Edge-Density Asymptotic

Lean 4 formalization disproving `Erdos917.erdos_917.variants.three_dvd` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/917.lean`).

Constructs arbitrarily large $12$-critical graphs on $n$ vertices with at least
$\frac{376}{1000} n^2 > \frac{3}{8} n^2$ edges, refuting
$f_k(n) \sim \frac{1}{2}\left(1 - \frac{1}{\lfloor k/3 \rfloor}\right) n^2$ for $3 \mid k$.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `SimpleGraph.IsCritical`,
  `SimpleGraph.IsCriticalEdge`, `Erdos917.IsKCritical`, `Erdos917.f`, `Erdos917.conjecturedValue`,
  and `Erdos917.erdos_917.variants.three_dvd`.
- `Solution.lean` — connects `Erdos917.erdos_917.variants.three_dvd` to `Erdos917ThreeDvd`.
- `Erdos917ThreeDvd/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos917ThreeDvd/Proof.lean` — dense $12$-critical graph construction and criticality proof.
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
