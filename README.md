# Formal Conjectures Proofs

Standalone Lean 4 proofs for problems from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures),
structured as a multi-project [Palomar](https://palomar-registry.org/) repository with one
self-contained Lake project per theorem subdirectory.

## Theorems

| Subdirectory | Theorem | Status | Formal Conjectures PR |
| --- | --- | --- | --- |
| [`green-84-ultraflat-mod/`](green-84-ultraflat-mod/README.md) | `Green84.green_84.variants.ultraflat_mod` | Proved | [#8717](https://github.com/google-deepmind/formal-conjectures/pull/8717) |

## Local Verification

Each theorem subdirectory is an independent Lean 4 project (`lean-toolchain`, `lakefile.toml`,
`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`). For example:

```bash
cd green-84-ultraflat-mod
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

## Palomar Submissions

Register each theorem subdirectory as a selected project at https://submit.palomar-registry.org/
using the full 40-character commit SHA and its subdirectory `comparator.json` path (e.g.,
`green-84-ultraflat-mod/comparator.json`).

## License

Licensed under the [Apache License 2.0](LICENSE) (matching `google-deepmind/formal-conjectures`
and Palomar requirements).
