# Ben Green's Open Problem 35 — Improved $L^2$ Lower Bound (`Green35.green_35.lower`)

Standalone Lean 4 (`v4.35.0-rc2`) Palomar proof of `Green35.green_35.lower` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/GreensOpenProblems/35.lean`).

## Result

Establishes the improved lower bound

$$c(2) = \inf_{f} \|f \ast f\|_{L^2} \ge \sqrt{\frac{5719}{10000}} \approx 0.75624 > \sqrt{\frac{4}{7}} \approx 0.75593$$

over nonnegative integrable densities $f$ supported on $[0, 1]$ with $\int f = 1$, via an explicit
positive-definite cosine polynomial dual witness paired against the autocorrelation $g = f \ast \tilde{f}$
and Cauchy–Schwarz.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Green35Lower Solution
./scripts/verify-comparator.sh
```
