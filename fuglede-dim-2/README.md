# Disproof of Fuglede's Conjecture in Dimension Two

Lean 4 formalization proving `Fuglede.FugledeConjecture.variants.dim_2` (`¬ FugledeConjectureFor 2`)
from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Wikipedia/Fuglede.lean`), following Tao Zhang,
[*Both directions of Fuglede's conjecture fail in dimension two*](https://arxiv.org/abs/2607.15632)
(arXiv:2607.15632).

## Theorem

The compared theorem `Fuglede.FugledeConjecture.variants.dim_2` establishes the negation of
2-dimensional Fuglede's conjecture:

$$\neg\,\mathrm{FugledeConjectureFor}\;2,$$

refuting the equivalence `isSpectral Ω ↔ tilesByTranslation Ω` over bounded, Lebesgue-measurable
subsets $\Omega \subset \mathbb{R}^2$ of positive measure. Internally, the proof realizes this
negation by exhibiting a union of unit squares in $\mathbb{R}^2$ that is spectral yet does not tile
by translations; only the negation `¬ FugledeConjectureFor 2` is exported on the compared
`Challenge` surface.

## Proof Idea

1. **Finite counterexample in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`FugledeDim2/Finite.lean`):**
   Construct an explicit 60-point subset $A_+ \subset \mathbb{Z}_{60} \times \mathbb{Z}_{12}$ together
   with a 60-point orthogonal spectrum $\Lambda_+$, and prove by case analysis over its five
   $\mathbb{Z}_5$-layers that $A_+$ admits no translational tiling complement in
   $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$.
2. **Finite-to-infinite transference (`FugledeDim2/Transfer.lean`):**
   Lift $A_+$ and $\Lambda_+$ into $\mathbb{Z}^2$ and $\mathbb{R}^2$ via a $k \times k$ block lift
   with $k = 97$ (satisfying $8 \cdot 60 \cdot 12 < 60 \cdot 97$). Prove forward spectral
   transference and quantitative non-tiling transference so the lifted set $A_+[97] \subset \mathbb{Z}^2$
   has a $\mathbb{Z}^2$-incongruent orthogonal spectrum of matching cardinality yet does not tile
   $\mathbb{Z}^2$ by translations.
3. **Analytic bridge to $\mathbb{R}^2$ (`FugledeDim2/Bridge.lean`):**
   Associate to any finite $A \subset \mathbb{Z}^2$ the union of half-open unit squares
   $\Omega = \bigcup_{a \in A} ([a_1, a_1 + 1) \times [a_2, a_2 + 1)) \subset \mathbb{R}^2$.
   Show that a discrete orthogonal spectrum of $A$ lifts via $\mathbb{Z}^2$-shifts to a complete
   orthogonal basis of exponentials in $L^2(\Omega)$, while any translational tiling of
   $\mathbb{R}^2$ by $\Omega$ induces a discrete tiling of $\mathbb{Z}^2$ by $A$.

## Repository Layout

- `Challenge.lean` — minimal statement-only surface (Mathlib-only imports) inlining
  `FormalConjecturesForMathlib/Analysis/Fourier/SpectralSets.lean` verbatim and declaring
  `Fuglede.FugledeConjectureFor` and `Fuglede.FugledeConjecture.variants.dim_2`.
- `Solution.lean` — connects `Fuglede.FugledeConjecture.variants.dim_2` to the complete proof.
- `FugledeDim2/Defs.lean` — shared definitions matching `Challenge.lean`.
- `FugledeDim2/Bridge.lean` — analytic square-union bridge in $\mathbb{R}^2$ (spectrality and
  continuous-to-discrete tiling reduction).
- `FugledeDim2/Finite.lean` — explicit 60-point spectral non-tiling counterexample
  $A_+, \Lambda_+ \subset \mathbb{Z}_{60} \times \mathbb{Z}_{12}$.
- `FugledeDim2/Transfer.lean` — $k \times k$ block-lift spectral and quantitative non-tiling
  transference from $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ to $\mathbb{Z}^2$.
- `FugledeDim2/Proof.lean` — final assembly exporting `Fuglede.fuglede_dim_2_proof`.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and
  verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://palomar-registry.org/.

## License

Licensed under the Apache License 2.0 (matching `google-deepmind/formal-conjectures`
and the Palomar template).

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `fuglede-dim-2/comparator.json`.
