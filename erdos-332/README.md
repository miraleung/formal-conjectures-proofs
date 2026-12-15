# Erdős Problem 332 — Sufficient-Condition Variant for Syndetic $D(A)$

Lean 4 formalization proving the sufficient-condition variant
`Erdos332.erdos_332.variants.sufficient_condition` for
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/332.lean`, PR #8880). The open-ended question
`Erdos332.erdos_332` remains open.

## Theorem

For any $A \subseteq \mathbb{N}$, let $D(A) \subseteq \mathbb{Z}$ be the set of signed
differences $a_1 - a_2$ ($a_1, a_2 \in A$) occurring infinitely often. We define
`Erdos332.sufficientCondition` (regular two-progression block approximations satisfying either
bounded-contact positive hull overlap or a finite circular-gap hull test) and prove
`Erdos332.erdos_332.variants.sufficient_condition`: `sufficientCondition A → HasBoundedGaps (D_A A)`.

## Proof Idea

Under the finite circular-gap hull test, two shifted residue windows inside the hull overlap force
recurrent model differences in every interval of length $2 g H$, transferring to $D(A)$ with gap
bound $2 g H + 4 C$. Under bounded-contact positive hull overlap, compactness of the unit circle
$\mathbb{R}/\mathbb{Z}$ extracts a convergent subsequence of modular inverse slopes and
Bohr-syndeticity of return times transfers bounded gaps to $D(A)$.

## Repository Layout

- `Challenge.lean` — statement-only surface declaring `D_A`, `HasBoundedGaps`,
  `sufficientCondition`, and `Erdos332.erdos_332.variants.sufficient_condition`.
- `Solution.lean` — connects `Erdos332.erdos_332.variants.sufficient_condition` to `Erdos332`.
- `Erdos332/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Erdos332/Proof.lean` — finite-window and Bohr-syndeticity proofs (`erdos_332_proof`).
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository, `erdos-332/comparator.json`, and
full 40-character commit SHA at https://submit.palomar-registry.org/.

## License

Licensed under the [Apache License 2.0](../LICENSE).
