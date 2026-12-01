# Erdős Problem 332 — Sufficient Conditions for Syndetic $D(A)$

Lean 4 formalization proving `Erdos332.erdos_332` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/332.lean`).

## Theorem

For any $A \subseteq \mathbb{N}$, let $D(A) \subseteq \mathbb{Z}$ be the set of signed
differences $a_1 - a_2$ ($a_1, a_2 \in A$) occurring infinitely often. Defining
`Erdos332.erdos_332.answer` concretely as `Erdos332.sufficientCondition` (regular
two-progression block approximations satisfying either bounded-contact positive hull overlap or a
finite circular-gap hull test), we prove that `erdos_332.answer A` implies `HasBoundedGaps (D_A A)`.

## Proof Idea

Under the finite circular-gap hull test, two shifted residue windows inside the hull overlap force
recurrent model differences in every interval of length $2 g H$, transferring to $D(A)$ with gap
bound $2 g H + 4 C$. Under bounded-contact positive hull overlap, compactness of the unit circle
$\mathbb{R}/\mathbb{Z}$ extracts a convergent subsequence of modular inverse slopes and
Bohr-syndeticity of return times transfers bounded gaps to $D(A)$.

## Repository Layout

- `Challenge.lean` — statement-only surface declaring `D_A`, `HasBoundedGaps`, `sufficientCondition`,
  concrete `erdos_332.answer`, and `Erdos332.erdos_332`.
- `Solution.lean` — connects `Erdos332.erdos_332` to `Erdos332`.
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

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## License

Licensed under the [Apache License 2.0](../LICENSE).
