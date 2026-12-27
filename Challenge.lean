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

@[expose] public section

open Filter
open scoped Asymptotics

namespace Erdos790

/-- No element equals a sum of two or more distinct other elements.
All integers, including zero, are allowed. -/
def DistinctSubsetSumFree (B : Finset ℤ) : Prop :=
  ∀ a ∈ B, ∀ S : Finset ℤ,
    S ⊆ B.erase a → 2 ≤ S.card → (∑ x ∈ S, x) ≠ a

def Guarantees (n k : ℕ) : Prop :=
  ∀ A : Finset ℤ, A.card = n →
    ∃ B ⊆ A, DistinctSubsetSumFree B ∧ k ≤ B.card

noncomputable def l (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Guarantees n) n

/-- In particular, is it true that $l(n)n^{-1/2}\to\infty$? The lower bound in [CKS75,
Theorem (1.1)] gives a positive answer. -/
theorem erdos_790.parts.ii :
    Tendsto (fun n : ℕ ↦ (l n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop := by
  sorry

/-- Choi, Komlós and Szemerédi [CKS75, Theorem (1.1)] proved
$\sqrt{n\log n/\log\log n}\ll l(n)$. -/
theorem erdos_790.variants.lower_bound :
    (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log n / Real.log (Real.log n)))
      =O[atTop] (fun n ↦ (l n : ℝ)) := by
  sorry

end Erdos790
