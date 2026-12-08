# Disproof of Uniqueness of Minimum-Surface Integral Boxes (arXiv:2602.02349)

Standalone Lean 4 (`v4.35.0-rc2` + Mathlib4) disproof of `Arxiv.«2602.02349».minimum_surface_box_unique` from `google-deepmind/formal-conjectures` (`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`).

## Counterexample

For volume
$$n = 136\,923\,922\,283\,544 = 2^3 \cdot 3^5 \cdot 11 \cdot 23 \cdot 31 \cdot 43 \cdot 457^2$$
in dimension $k = 3$, the two distinct sorted positive integral boxes
$$(45\,243,\; 53\,406,\; 56\,668) \quad\text{and}\quad (47\,058,\; 49\,356,\; 58\,953)$$
both have product $n$ and attain the global minimum half-surface area $S = 8\,006\,489\,190$.

## Proof Structure

1. **Feasibility & Distinctness**: Both boxes are positive, sorted, multiply to $n$, have half-surface area $S$, and differ in their first coordinate.
2. **Global Optimality**: Any admissible box $(d_1 \le d_2 \le d_3)$ with half-surface area $< S$ satisfies $17\,102 \le d_1 \le 51\,541$; AM-GM plus an exact positive Bernstein cubic certificate on $[17\,102, 45\,062]$ tightens this to $45\,063 \le d_1 \le d_2 \le 55\,122$.
3. **Complete Divisor Enumeration**: A proved-complete prime-factorization divisor generator (`mem_divsLe_of_dvd`) collects all divisors of $n$ in $[45\,063, 55\,122]$, and pure kernel `decide` verifies that no admissible triple beats $S$.

## Build & Verify

```bash
lake --wfail build IntegralBoxUniqueness Solution && lake build Challenge
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
bash scripts/verify-comparator.sh
```
