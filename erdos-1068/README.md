# Erdős Problem 1068 (Disproof in ZFC)

Proves `Erdos1068.erdos_1068` (disproof in ZFC) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/1068.lean`): there exists a graph of chromatic cardinal $\aleph_1$ with no countable infinitely connected induced subgraph.

## Proof Idea

Constructs a graph on $\omega_1$-indexed binary sequences whose chromatic cardinal is $\aleph_1$, while every induced subgraph has a vertex of bounded or finite-separator neighborhood.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring `Erdos1068.erdos_1068`.
- `Solution.lean` — connects `Erdos1068.erdos_1068` to the complete proof in `Erdos1068`.
- `Erdos1068/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos1068/Proof.lean` — self-contained Lean 4 proof.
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
