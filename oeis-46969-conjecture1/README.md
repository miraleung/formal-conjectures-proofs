# OEIS A046969 — Conjecture I

Proves `OeisA46969.conjecture1` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/OEIS/46969.lean`): for every prime $p > 3$ with $2p - 1$ prime, $a(p) / 12$ is prime, where $a(n)$ is the denominator of $B_{2n} / (2n(2n - 1))$.

## Proof Idea

Uses Von Staudt-Clausen and Bernoulli congruences to show $\operatorname{den}(B_{2p}) = 6$, $p \mid \operatorname{num}(B_{2p})$, and $(2p - 1) \nmid \operatorname{num}(B_{2p})$, giving $a(p) = 12(2p - 1)$.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring `OeisA46969.conjecture1`.
- `Solution.lean` — connects `OeisA46969.conjecture1` to the complete proof in `OeisA046969Conjecture1`.
- `OeisA046969Conjecture1/Defs.lean` — shared definitions matching `Challenge.lean`.
- `OeisA046969Conjecture1/Proof.lean` — self-contained Lean 4 proof.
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
