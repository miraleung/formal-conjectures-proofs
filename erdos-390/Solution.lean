/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
import Erdos390.Bridge
import Erdos390.Stage4Pack

@[expose] public section

open scoped Nat
open Filter Asymptotics Real

namespace Erdos390

/-- Let `f n` be the smallest integer for which `n!` can be represented as the product of distinct
integers greater than n, the largest of which is `f n`. -/
noncomputable def f (n : ℕ) : ℕ := sInf {m : ℕ | ∃ k, ∃ f : ℕ → ℕ, StrictMono f ∧
  n < f 0 ∧ f (k - 1) = m ∧ ∏ i < k, f i = n !}

private lemma erdos_390_equiv :
    (fun n => (f n : ℝ) - 2 * (n : ℝ)) ~[atTop]
      (fun n => Erdos390Lower.C0 * (n : ℝ) / log (n : ℝ)) :=
  Erdos390Bridge.erdos_390_of_upper f (fun _ => rfl) Erdos390Stage4Pack.exists_rep_upper

/-- `f n - 2 * n = θ (n / log n)`. This is proved in [EGS82]. -/
theorem erdos_390.variants.theta :
    (fun n => f n - 2 * n : ℕ → ℝ) =Θ[atTop] (fun n => n / log (n : ℝ)) :=
  Erdos390Bridge.erdos_390_theta_of_equiv f erdos_390_equiv

/-- Does there exists a constant `c` such that `f n - 2 * n ~ c * (n / log n)`? -/
theorem erdos_390 :
    ∃ c,
      (fun n => f n - 2 * n : ℕ → ℝ) ~[atTop] (fun n => c * n / log (n : ℝ)) :=
  ⟨Erdos390Lower.C0, erdos_390_equiv⟩

end Erdos390
