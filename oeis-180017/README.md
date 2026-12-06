# OEIS A180017: Base-3 Minus Base-2 Digit Sums

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) proof of Charles R Greathouse IV's 2013 OEIS A180017 conjecture (`OeisA180017.conjecture`), matching `google-deepmind/formal-conjectures` verbatim.

## Theorem

For every integer $z \in \mathbb{Z}$, there are infinitely many natural numbers $n$ whose ternary digit sum minus binary digit sum equals $z$:

$$a(n) = s_3(n) - s_2(n) = z.$$

The proof uses pure integer and natural-number arithmetic (zero measure theory, zero real or complex analysis): carry-free additivity for multiples of $2^p 3^q$, direct second-moment concentration with explicit linear variance bounds, a step-2 discrete intermediate value sweep, a four-stage kernel-verified bootstrap up to $(p, q, S) = (10000, 6324, 2597)$, and unbounded window-filling induction along $p_k = 10000 \cdot 30^k$.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build OeisA180017 Solution
./scripts/verify-comparator.sh
```
