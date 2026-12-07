# Erdős Problem 156

Standalone Lean 4 / Palomar proof of **Erdős Problem 156** (`Erdos156.erdos_156` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/156.lean)):

> The minimum size of an inclusion-maximal Sidon subset of `{1, ..., N}` is `O(N^(1/3))`.

## Proof Overview

Constructs an inclusion-maximal Sidon subset of `{1, ..., N}` of size `O(N^(1/3))` for all
sufficiently large `N` via a quadratic Sidon seed, periodically tagged Sidon-ruler anchors, and
VC-dimension (`Finset.vcDim` / Sauer–Shelah) sign-pattern bounds.

## References

- Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *Small maximal integer Sidon sets by finite phase colorings*, [hexagon:2611.00767v1](https://hexagonmath.org/2611.00767v1).
- Paul Erdős, András Sárközy, and Vera T. Sós, *On Sum Sets of Sidon Sets, I*, Journal of Number Theory 47(3) (1994), 329–347 ([doi:10.1006/jnth.1994.1040](https://doi.org/10.1006/jnth.1994.1040)); [Erdős Problem 156](https://www.erdosproblems.com/156).

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake --wfail build Erdos156 Solution
lake build Challenge
./scripts/verify-comparator.sh
```

Packaged for submission to the [Palomar Registry](https://palomar-registry.org/) via `comparator.json`.

## Palomar Submission

Submit this project via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/) using `erdos-156/comparator.json`.
