# Erdős Problem 785 — Chen's Conjecture on Additive Complements

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) proof of Chen's conjecture on additive complements (`Erdos785.erdos_785.variants.chen_conjecture`), matching `google-deepmind/formal-conjectures` verbatim.

## Theorem

Let $A, B \subseteq \mathbb{N} \setminus \{0\}$ be infinite additive complements ($A + B$ contains every sufficiently large integer), with counting functions $A(x) = |A \cap [1, x]|$ and $B(x) = |B \cap [1, x]|$. If

$$\limsup_{x \to \infty} \frac{A(x) B(x)}{x} < \frac{3}{2},$$

then $A(x) B(x) - x \to \infty$ as $x \to \infty$.

## Reference

- Zihan Zhang, *A sharp bound for additive complements* (`arXiv:2610.29963`, 2026).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos785 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-785-chen/comparator.json`.
