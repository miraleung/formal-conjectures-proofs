# arXiv:2501.03234 Conjecture 4.4 (Theta Arithmetic Sum)

Standalone Lean 4 / Palomar proof of **Conjecture 4.4** (`Arxiv2501_03234.conjecture_4_4`, canonicalized namespace for `Arxiv.«2501.03234».conjecture_4_4` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)):

> For every `n : ℕ`, `n * k < S k` for all sufficiently large odd primes `k`.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build Arxiv2501 Solution
lake build Challenge
./scripts/verify-comparator.sh
```

Submitted to the [Palomar Registry](https://submit.palomar-registry.org/) via `comparator.json`.
