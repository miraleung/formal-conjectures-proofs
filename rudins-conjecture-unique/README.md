# Disproof of Uniqueness in Rudin's Conjecture (`rudins_conjecture_unique`)

Standalone Palomar v0.4 formalization disproving `RudinsConjecture.rudins_conjecture_unique` from `google-deepmind/formal-conjectures`.

## Mathematical Summary

For `N = 7`, the non-trivial arithmetic progression `8n + 1` (`gcd(8, 1) = 1`) attains `4` perfect squares among its first `7` terms (`n in {0, 1, 3, 6}` giving `1, 9, 25, 49`). Any non-trivial progression `24n + a_0` with `gcd(24, a_0) = 1` has every square root `m = sqrt(24n + a_0)` congruent to `1` or `5 (mod 6)`, so `5` distinct squares would require `m_max >= m_min + 12`, implying `m_max^2 - m_min^2 >= 168 > 144 = 24 * 6`, a contradiction. Hence `Q(7; 8, 1) = Qmax(7) = 4` despite `8 != 24`.

## Verification

- `lake --wfail build RudinsConjectureUnique Solution && lake build Challenge`
- `./scripts/check-lean-sources.py`
- `./scripts/validate-formalization.rb formalization.yaml`
- `./scripts/verify-comparator.sh`
