# Disproof of Erdős Problem 60

Standalone Lean 4 (`v4.35.0-rc2`) Palomar project disproving `Erdos60.erdos_60` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/60.lean).

## Theorem

Disproves that there exists `c > 0` such that every sufficiently large `n`-vertex graph with
strictly more than `ex(n; C_4)` edges contains at least `c * sqrt(n)` copies of `C_4`.

## Proof Architecture

- `Erdos60/Ws45/Ws45Base.lean`: Core graph, codegree, and extremal-number preliminaries.
- `Erdos60/Ws45/Ws45HmyPart0.lean`–`Ws45HmyPart4.lean`, `Ws45HmyStability.lean`: Adapted He–Ma–Yang $C_4$-free stability theorem near $\mathrm{ex}(n; C_4)$.
- `Erdos60/Ws45/Ws45DegEst.lean`: Degree estimates and polarity-splitting bounds along $n = q^2 + q + 2$, $q = 4^k$.
- `Erdos60/Ws45/Ws45Deficiency1.lean`–`Ws45Deficiency3.lean`, `Ws45Deficiency.lean`: Deficiency propagation bounds.
- `Erdos60/Ws45/Ws45Packing1.lean`, `Ws45Packing.lean`: Maximal zero-codegree packing.
- `Erdos60/Ws45/Ws45Completion.lean`, `Solution.lean`: Symmetric binary matrix completion and cycle-transition trace contradiction proving `Erdos60.erdos_60`.

## References

- Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *Four-cycles one edge above the extremal threshold*, [hexagon:2611.00751v1](https://hexagonmath.org/2611.00751v1).
- Jialin He, Jie Ma, and Tianchi Yang, *Some exact results on 4-cycles: stability and supersaturation*, CSIAM Transactions on Applied Mathematics 4(1) (2023), pp. 74–128 ([arXiv:1912.00986](https://arxiv.org/abs/1912.00986)).
- Paul Erdős and Miklós Simonovits, [Erdős Problem 60](https://www.erdosproblems.com/60).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build Challenge
lake --wfail build Erdos60 Solution
./scripts/verify-comparator.sh
```

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-60/comparator.json`.
