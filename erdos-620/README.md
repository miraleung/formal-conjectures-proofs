# Erdős Problem 620 (`Erdos620.erdos_620`)

Standalone Palomar-ready Lean 4 (`v4.35.0-rc2`) formalization proving
`f(n) = Θ(√(n log n))` for the Erdős–Rogers function `f_{3,4}(n)`, combining the
$K_4$-free upper-bound construction of Morris, Sahasrabudhe, and Verstraëte
([arXiv:2607.16118](https://arxiv.org/abs/2607.16118)) with a Lean 4
formalization of the $\Omega(\sqrt{n \log n})$ lower bound from OpenAI's
September 2026 preprint *A logarithmic independence bound for clique-free
graphs* ([`github.com/openai/math`](https://github.com/openai/math), resolving
the 1981 conjecture of Ajtai–Erdős–Komlós–Szemerédi).

## Main Theorem

- `Erdos620.erdos_620` (with `Erdos620.erdos_620.answer`)

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos620 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-620/comparator.json`.
