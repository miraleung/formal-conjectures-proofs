# Erdős Problem 174 — Graham's Cospherical Conjecture (Disproof)

Proves `Erdos174.erdos_174.variants.graham` (disproof) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/174.lean`): there exists a finite cospherical subset of $\mathbb{R}^2$ that is not Ramsey.

## Proof Idea

Follows Pálvölgyi's construction using a 7-point cospherical set parametrized by a transcendental real $r > 2$ and a derivation $D : \mathbb{R} \to \mathbb{R}$ with $D(r) = 1$, producing a 60-coloring of $\mathbb{R}^d$ without a monochromatic congruent copy.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring `Erdos174.erdos_174.variants.graham`.
- `Solution.lean` — connects `Erdos174.erdos_174.variants.graham` to the complete proof in `Erdos174`.
- `Erdos174/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos174/Proof.lean` — self-contained Lean 4 proof.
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

## License

Licensed under the Apache License 2.0 (see repository root `LICENSE`).
