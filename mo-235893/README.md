# Mathoverflow 235893 — Connected Bijections of $\mathbb{R}^n$

Lean 4 formalization disproving `Mathoverflow235893.mathoverflow_235893` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Mathoverflow/235893.lean`).

Constructs a bijection $f : \mathbb{R}^2 \to \mathbb{R}^2$ that maps connected sets to connected
sets, while $f^{-1}$ fails to preserve connectedness.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring `ℝ^n`, `IsConnectedMap`,
  and `Mathoverflow235893.mathoverflow_235893`.
- `Solution.lean` — connects `Mathoverflow235893.mathoverflow_235893` to `Mathoverflow235893`.
- `Mathoverflow235893/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Mathoverflow235893/Proof.lean` — recurrent-tube counterexample construction in $\mathbb{R}^2$.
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
