# Reed's Conjecture for $\Delta = 6$ and $\omega = 2$

Lean 4 formalization proving `ReedOmegaDeltaChi.reed_conjecture_Δ_6_ω_2` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Paper/ReedOmegaDeltaChi.lean`).

## Theorem

Every triangle-free graph $G$ (`G.cliqueNum = 2`) of maximum degree $6$ (`G.emaxDegree = 6`)
is $5$-colorable (`G.chromaticNumber ≤ 5`).

## Proof Idea

Formalizes Gaël Meloux's elementary proof for finite graphs—partitioning vertices into a
maximal bipartite subgraph, decomposing the remaining odd cycles into two forests, bounding
contact degrees, and applying a degree-two independent transversal lemma—and lifts the
result to arbitrary graphs via a Tychonoff compactness reduction.

## Repository Layout

- `Challenge.lean` — statement-only surface (Mathlib-only imports) declaring
  `SimpleGraph.edegree`, `SimpleGraph.emaxDegree`, and `ReedOmegaDeltaChi.reed_conjecture_Δ_6_ω_2`.
- `Solution.lean` — connects `ReedOmegaDeltaChi.reed_conjecture_Δ_6_ω_2` to the proof.
- `ReedOmegaDeltaChi62/Defs.lean` — shared `SimpleGraph.edegree` and `SimpleGraph.emaxDegree`.
- `ReedOmegaDeltaChi62/Meloux.lean` — complete finite proof and compactness reduction.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and check.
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

Licensed under the Apache License 2.0 (see the repository-root `LICENSE`).
