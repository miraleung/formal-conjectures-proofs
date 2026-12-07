# Erdős Problem 160 — Improved Upper Bound (`Erdos160.erdos_160.better_upper`)

Standalone Lean 4 (`v4.35.0-rc2`) formalization proving `Erdos160.erdos_160.better_upper` and `Erdos160.erdos_160.known_upper` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/160.lean).

## Main Result

Let $h(n)$ be the minimum number of colors needed to color $\{1, \dots, n\}$ so that every nontrivial 4-term arithmetic progression receives at least 3 distinct colors. With the explicit witness

$$\operatorname{answer}(n) = n^{\log 7 / \log 19} \approx n^{0.66088},$$

we prove:
- `Erdos160.erdos_160.better_upper`: $h(n) = O(n^{\log 7 / \log 19})$ and $n^{\log 7 / \log 19} = o(n^{2/3})$.
- `Erdos160.erdos_160.known_upper`: $h(n) = O(n^{2/3})$.

## Proof Idea

1. Exhibit an explicit 7-coloring `baseColor : Fin 19 → Fin 7` of $\mathbb{Z}/19\mathbb{Z}$ whose kernel-checked `decide` theorem `baseColor_hasThreeDistinct` certifies that every nontrivial 4-term arithmetic progression modulo 19 uses at least 3 distinct colors.
2. Lift `baseColor` digitwise in base 19 to a $7^L$-coloring of $\{1, \dots, 19^L - 1\}$. For any nontrivial 4-AP $a, a+d, a+2d, a+3d$, letting $j = v_{19}(d)$ gives $19^j \mid d$ and $19^{j+1} \nmid d$, so there are no carries into base-19 digit $j$ and the $j$-th digits form a nontrivial 4-AP modulo 19.
3. Choose $L = \lfloor \log_{19} n \rfloor + 1$ to obtain $h(n) \le 7^L \le 7 \cdot n^{\log 7 / \log 19}$, and deduce $\log 7 / \log 19 < 2/3$ from $7^3 = 343 < 361 = 19^2$.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build Challenge
lake --wfail build Erdos160Upper Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-160-upper/comparator.json`.
