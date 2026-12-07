# Asymptotic Constant for Erdős Problem 390

Standalone Lean 4 / Mathlib (`v4.35.0-rc2`) proof of `Erdos390.erdos_390` and `Erdos390.erdos_390.variants.theta`, matching `google-deepmind/formal-conjectures` verbatim.

## Theorems

Let $f(n)$ be the smallest integer $m$ such that $n!$ can be written as a product of distinct integers strictly greater than $n$ and at most $m$.

1. **`Erdos390.erdos_390`**: There exists an explicit rational constant
   $$C_0 = \frac{4029639598}{25970038185} = \frac{\sum_{k=1}^{13} \frac{1}{(k+1)(2k+1)}}{\sum_{q \in \{2,3,5,7,11,13,17,19,23\}} \frac{1}{q-1}}$$
   such that $f(n) - 2n \sim C_0 \cdot \frac{n}{\log n}$ as $n \to \infty$.
2. **`Erdos390.erdos_390.variants.theta`**: $f(n) - 2n = \Theta(n / \log n)$ as $n \to \infty$ (the Erdős–Guy–Selfridge 1982 order-of-magnitude bound, deduced directly from the sharp asymptotic).

The proof is completely self-contained over Mathlib (zero external Lean dependencies, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Prime Number Theorem (`Erdos390/PNT.lean`)**: Self-contained contour-free Wiener–Ikehara proof of $\theta(x) \sim x$.
- **Matching Lower Bound (`Erdos390/Lower.lean`, `Erdos390/Bridge.lean`)**: Exact prime-valuation accounting over primes in $(n/29, 2n]$ proving $\liminf (f(n) - 2n) / (n / \log n) \ge C_0$.
- **Five-Stage Constructive Upper Bound (`Erdos390/Stage1..Stage5`, `Erdos390/Stage4Shells*`, `Erdos390/Stage4Pack.lean`)**: Constructs an explicit distinct-factorization of $n!$ inside $(n, 2n + (C_0 + \varepsilon) n / \log n]$ via greedy prime-pair matching, preconditioned Neumann contraction on a 150-cell micro-shell cover (kernel-verified in `Stage4ShellsCert1..15` with soundness proofs in `Stage4ShellsCertCheckA..E`), and zero-remainder gadget absorption.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos390 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-390/comparator.json`.
