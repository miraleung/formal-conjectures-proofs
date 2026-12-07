# Erdős Problem 995 — Disproof (`Erdos995.erdos_995`)

Standalone Lean 4 (`v4.35.0-rc2`) formalization disproving `Erdos995.erdos_995` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/995.lean).

## Main Result

The exported `Challenge.lean` theorem `Erdos995.erdos_995` establishes the bare negation
`¬ (∀ n, IsLacunary n → ∀ f, ...)` refuting the conjectured universal almost-everywhere
$o(N\sqrt{\log\log N})$ bound. Internally, `Erdos995/Ws50Bridge.lean` witnesses this by
constructing a Hadamard lacunary sequence $n_j = 2^{m_j}$ (with $m_{j+1} \ge m_j + 2$, so
$n_{j+1} \ge 4 n_j$) and a mean-zero 1-periodic function $f \in L^2([0, 1])$ such that on a
measurable set $E \subseteq [0, 1]$ of Lebesgue measure at least $1/2$,

$$\limsup_{N \to \infty} \frac{\sum_{j < N} f(\{\alpha n_j\})}{N \sqrt{\log\log N}} = +\infty.$$

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos995 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-995/comparator.json`.
