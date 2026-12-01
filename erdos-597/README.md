# Erdős Problem 597 (Disproof in ZFC)

Proves `Erdos597.erdos_597` (disproof in ZFC) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/597.lean`): $\omega_1^2 \not\to (\omega_1 \omega, G)^2$ for a $K_4$-free, $K_{\aleph_0,\aleph_0}$-free graph $G$ on $\aleph_1$ vertices.

## Proof Idea

Takes $G$ to be the $\aleph_1$-branching tree on finite sequences of countable ordinals and constructs the nested-interval 2-coloring on $\omega_1^2$ avoiding both a red $\omega_1 \omega$ clique and a blue copy of $G$.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring `Erdos597.erdos_597`.
- `Solution.lean` — connects `Erdos597.erdos_597` to the complete proof in `Erdos597`.
- `Erdos597/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos597/Proof.lean` — self-contained Lean 4 proof.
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
