# arXiv:2501.03234 Conjecture 4.4 (Theta Arithmetic Sum)

Standalone Lean 4 / Palomar proof of **Conjecture 4.4** (`Arxiv2501_03234.conjecture_4_4`, canonicalized namespace for `Arxiv.«2501.03234».conjecture_4_4` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)):

> For every `n : ℕ`, `n * k < S k` for all sufficiently large odd primes `k`.

## Proof Overview

Adapts Robert Renneson's proof architecture (`hexagon:2611.01493v1`) without Weil's Kloosterman
bound — combining cotangent/digamma decomposition (`Arxiv2501/Reduction.lean`), discrepancy-energy
bounds (`Arxiv2501/LargeNum.lean`), and an elementary bilinear prime-box Bonferroni sieve
(`Arxiv2501/SmallNum1.lean`, `SmallNum2.lean`, `SmallNumB.lean`) — to prove
`S(p) >= 0.05 * p * log p` for `log log p >= 250` (`Arxiv2501/Bridge.lean`), implying
Conjecture 4.4.

## References

- Robert Renneson, *An asymptotic formula and an explicit positivity bound for the theta arithmetic sum*, [hexagon:2611.01493v1](https://hexagonmath.org/2611.01493v1).
- Bruce C. Berndt, Raghavendra N. Bhat, Jeffrey L. Meyer, Likun Xie, and Alexandru Zaharescu, *An Arithmetic Sum Associated with the Classical Theta Function*, Results in Mathematics 81 (2026), article 25 ([doi:10.1007/s00025-025-02584-2](https://doi.org/10.1007/s00025-025-02584-2), [arXiv:2501.03234v3](https://arxiv.org/abs/2501.03234v3)).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build Arxiv2501 Solution
lake build Challenge
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `arxiv-2501-03234/comparator.json`.
