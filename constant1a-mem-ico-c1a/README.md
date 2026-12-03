# Tao's Optimization Constant 1a — Autoconvolution Upper Bound

Lean 4 formalization proving `Constant1a.mem_Ico_c1a` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/OptimizationConstants/1a.lean`), instantiating
`Constant1a.mem_Ico_c1a.answer := 1.5028628`.

## Theorem

Define Tao's optimization constant $C_{1a}$ as the supremum of all $C \in \mathbb{R}$ such that

$$C \left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2
  \le \sup_{t \in [-1/2, 1/2]} \int_{\mathbb{R}} f(t - x) f(x)\,dx$$

for every nonnegative $f \in L^2(\mathbb{R})$. We prove

$$1.5028628 \in [C_{1a},\, 1.5028628587),$$

i.e., $C_{1a} \le 1.5028628 < 1.5028628587$, improving the benchmark upper bound of Together AI's
*EinsteinArena-new-SOTA* ($1.50286285870\ldots$).

## Proof Idea

1. **Step-function reduction (`Constant1aMemIcoC1a/Kronecker.lean`)**: For any nonnegative integer
   vector $a = (a_0, \dots, a_{N-1})$ with total mass $S = \sum_i a_i > 0$ and discrete
   autoconvolution bounded by $M$, define the piecewise-constant function $f$ on $[-1/4, 1/4)$ with
   $N$ equal bins of width $1/(2N)$. The continuous autoconvolution $(f * f)(t)$ is bounded above
   by a convex combination (piecewise-linear tent kernel) of the discrete autoconvolution values
   $(a * a)_k / (2N)$, yielding $C_{1a} \le 2NM / S^2$.
2. **Block-packed Kronecker substitution (`Constant1aMemIcoC1a/Kronecker.lean`)**: Packing digits in
   base $B = 2^{76} > S^2$ converts discrete autoconvolution into a single big-integer squaring
   $P(B)^2 = Q(B)$, with uniqueness of base-$B$ representations certifying $(a * a)_k \le M$ for all
   $k < 2N$.
3. **Concrete 30,000-bin witness (`Constant1aMemIcoC1a/Cert.lean`)**: A concrete $N = 30{,}000$
   nonnegative integer sequence packed into 20 groups of 25 blocks of 60 digits with
   $S = 68{,}719{,}476{,}757$ and $M = 118{,}284{,}481{,}702{,}597{,}116$ satisfies all Kronecker
   identities by kernel reduction (`rfl`) and yields
   $2NM / S^2 < 1.5028628 < 1.5028628587$.

## Repository Layout

- `Challenge.lean` — small statement-only surface (Mathlib-only imports) declaring
  `Constant1a.C1a`, `Constant1a.mem_Ico_c1a.answer := 1.5028628`, and `Constant1a.mem_Ico_c1a`.
- `Solution.lean` — connects `Constant1a.mem_Ico_c1a` to the complete proof.
- `Constant1aMemIcoC1a/Defs.lean` — shared definitions matching `Challenge.lean`.
- `Constant1aMemIcoC1a/Kronecker.lean` — block-packed Kronecker polynomial arithmetic,
  uniqueness of base-$B$ digits, tent-kernel step-function bridge, and `c1a_le_of_kronecker`.
- `Constant1aMemIcoC1a/Cert.lean` — 30,000-bin packed certificate and `Constant1a.mem_Ico_c1a_proof`.
- `comparator.json` & `scripts/verify-comparator.sh` — Palomar Comparator configuration and
  verification script.
- `formalization.yaml` — Palomar v0.4 metadata record.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake build
./scripts/verify-comparator.sh
```

To register a pinned commit on Palomar, submit the repository and full 40-character commit SHA at
https://submit.palomar-registry.org/.

## Literature Search & Provenance

- **Problem & benchmark checked:** Terence Tao's Optimization Constants page (`constants/1a.html`), Matolcsi–Vinuesa (2010), and Together AI's `EinsteinArena-new-SOTA` benchmark upper bound (`1.5028628587...`).
- **Verification note:** Independent kernel checks are established by the Palomar mechanical verification report.

## License

Licensed under the [Apache License 2.0](../LICENSE) (matching `google-deepmind/formal-conjectures`
and the Palomar template).
