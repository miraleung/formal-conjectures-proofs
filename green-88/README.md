# Ben Green's Open Problem 88

Proves `Green88.green_88` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/GreensOpenProblems/88.lean`): there exists $\delta > 0$ such that every pairwise $2$-comparable subset $S \subseteq [N]^3$ satisfies $|S| \le N^{2 - \delta}$.

## Proof Idea

Establishes a qualitative $o(n^2)$ density bound for pairwise $2$-comparable sets in $[n]^3$ and boosts it to a power saving $N^{2 - \delta}$ via rectangular induction.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring `Green88.green_88`.
- `Solution.lean` — connects `Green88.green_88` to the complete proof in `Green88`.
- `Green88/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Green88/Proof.lean` — self-contained Lean 4 proof.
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
