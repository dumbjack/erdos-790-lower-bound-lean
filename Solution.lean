/-
Copyright 2026 洪浩淼 (Hong Haomiao).
Formalized by Gemini Neon.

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

section

/-! ### Part 1: Finite Weighted Powerset Expectation -/

private lemma sum_powerset_weight {α : Type*} [DecidableEq α] (U : Finset α) (p : ℝ) :
    ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) = 1 := by
  induction U using Finset.induction with
  | empty => simp
  | @insert u s hu ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ s.powerset,
          p ^ S.card * (1 - p) ^ ((insert u s).card - S.card) =
          (1 - p) * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        rw [Finset.card_insert_of_notMem hu, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ S ∈ s.powerset.image (insert u),
          p ^ S.card * (1 - p) ^ ((insert u s).card - S.card) =
          p * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have huS : u ∉ S := fun h => hu (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem huS, Finset.card_insert_of_notMem hu,
            Nat.add_sub_add_right, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hu1 : u ∉ S₁ := fun h => hu (Finset.mem_powerset.mp hS₁ h)
          have hu2 : u ∉ S₂ := fun h => hu (Finset.mem_powerset.mp hS₂ h)
          have h := congrArg (fun X => X.erase u) heq
          simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using h
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hSim
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSim
      exact hu (Finset.mem_powerset.mp hS (Finset.mem_insert_self u T))

private lemma sum_powerset_weight_retained {α : Type*} [DecidableEq α]
    (U F : Finset α) (b : α) (hb : b ∈ U) (hFU : F ⊆ U) (hbF : b ∉ F) (p : ℝ) :
    ∑ S ∈ U.powerset.filter (fun S => b ∈ S ∧ Disjoint S F),
      p ^ S.card * (1 - p) ^ (U.card - S.card) = p * (1 - p) ^ F.card := by
  let R := U \ insert b F
  have hsub : insert b F ⊆ U := Finset.insert_subset hb hFU
  have hRcard : R.card + (F.card + 1) = U.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_insert_of_notMem hbF] at h1
    exact h1
  have hbij :
      ∑ S ∈ U.powerset.filter (fun S => b ∈ S ∧ Disjoint S F),
        p ^ S.card * (1 - p) ^ (U.card - S.card) =
      ∑ T ∈ R.powerset,
        p ^ (insert b T).card * (1 - p) ^ (U.card - (insert b T).card) := by
    symm
    refine Finset.sum_bij (fun T _ => insert b T) ?_ ?_ ?_ ?_
    · intro T hT
      have hTR : T ⊆ R := Finset.mem_powerset.mp hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hb (hTR.trans Finset.sdiff_subset), Finset.mem_insert_self _ _, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hxF
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact hbF hxF
      · exact (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_insert_of_mem hxF)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hb1 : b ∉ T₁ := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ h)).2 (Finset.mem_insert_self _ _)
      have hb2 : b ∉ T₂ := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ h)).2 (Finset.mem_insert_self _ _)
      have h := congrArg (fun X => X.erase b) heq
      simpa [Finset.erase_insert hb1, Finset.erase_insert hb2] using h
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      obtain ⟨hSU, hbS, hdisj⟩ := hS
      refine ⟨S.erase b, ?_, Finset.insert_erase hbS⟩
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_erase] at hx
      rw [Finset.mem_sdiff]
      refine ⟨hSU hx.2, ?_⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxF
      · exact hx.1 rfl
      · exact Finset.disjoint_left.mp hdisj hx.2 hxF
    · intro _ _; rfl
  rw [hbij]
  have hfactor : ∑ T ∈ R.powerset,
      p ^ (insert b T).card * (1 - p) ^ (U.card - (insert b T).card) =
      (p * (1 - p) ^ F.card) *
        ∑ T ∈ R.powerset, p ^ T.card * (1 - p) ^ (R.card - T.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    have hbT : b ∉ T := fun h =>
      (Finset.mem_sdiff.mp (hTR h)).2 (Finset.mem_insert_self _ _)
    have hTle : T.card ≤ R.card := Finset.card_le_card hTR
    rw [Finset.card_insert_of_notMem hbT]
    have hexp : U.card - (T.card + 1) = F.card + (R.card - T.card) := by omega
    rw [hexp, pow_succ, pow_add]
    ring
  rw [hfactor, sum_powerset_weight, mul_one]

private lemma exists_good_bin_subset {α : Type*} [DecidableEq α]
    (A : Finset ℕ) (U : Finset α) (bin : ℕ → α) (forbid : ℕ → Finset α) (D : ℕ) (hD : 1 ≤ D)
    (hbin : ∀ x ∈ A, bin x ∈ U)
    (hsub : ∀ x ∈ A, forbid x ⊆ U)
    (hnot : ∀ x ∈ A, bin x ∉ forbid x)
    (hcard : ∀ x ∈ A, (forbid x).card ≤ D) :
    ∃ S ∈ U.powerset,
      (A.card : ℝ) / (4 * (D : ℝ)) ≤
        ((A.filter fun x => bin x ∈ S ∧ Disjoint S (forbid x)).card : ℝ) := by
  let p : ℝ := 1 / (2 * (D : ℝ))
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    positivity
  have hp_le : p ≤ 1 / 2 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    dsimp [p]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let w : Finset α → ℝ := fun S => p ^ S.card * (1 - p) ^ (U.card - S.card)
  have hw_nonneg : ∀ S ∈ U.powerset, 0 ≤ w S := fun S _ => by
    dsimp [w]
    exact mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg (by linarith) _)
  have hsum_w : ∑ S ∈ U.powerset, w S = 1 := sum_powerset_weight U p
  have hexp : (A.card : ℝ) / (4 * (D : ℝ)) ≤
      ∑ S ∈ U.powerset, w S * ((A.filter fun x => bin x ∈ S ∧ Disjoint S (forbid x)).card : ℝ) := by
    have hswap :
        ∑ S ∈ U.powerset, w S * ((A.filter fun x => bin x ∈ S ∧ Disjoint S (forbid x)).card : ℝ) =
        ∑ x ∈ A, ∑ S ∈ U.powerset.filter (fun S => bin x ∈ S ∧ Disjoint S (forbid x)), w S := by
      trans (∑ S ∈ U.powerset,
          ∑ x ∈ A, if bin x ∈ S ∧ Disjoint S (forbid x) then w S else 0)
      · refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_filter]
    rw [hswap]
    have hterm : ∀ x ∈ A, (1 : ℝ) / (4 * (D : ℝ)) ≤
        ∑ S ∈ U.powerset.filter (fun S => bin x ∈ S ∧ Disjoint S (forbid x)), w S := by
      intro x hx
      rw [sum_powerset_weight_retained U (forbid x) (bin x) (hbin x hx) (hsub x hx) (hnot x hx) p]
      have hbern : (1 : ℝ) - ((forbid x).card : ℝ) * p ≤ (1 - p) ^ (forbid x).card := by
        have h := one_add_mul_le_pow (a := -p) (by linarith) (forbid x).card
        simpa [sub_eq_add_neg, mul_neg] using h
      have hFp : ((forbid x).card : ℝ) * p ≤ 1 / 2 := by
        have hle : ((forbid x).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcard x hx
        have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
        calc
          ((forbid x).card : ℝ) * p ≤ (D : ℝ) * (1 / (2 * (D : ℝ))) :=
            mul_le_mul_of_nonneg_right hle hp_pos.le
          _ = 1 / 2 := by field_simp
      have hhalf : (1 / 2 : ℝ) ≤ (1 - p) ^ (forbid x).card := by linarith
      calc
        (1 : ℝ) / (4 * (D : ℝ)) = p * (1 / 2) := by dsimp [p]; ring
        _ ≤ p * (1 - p) ^ (forbid x).card := mul_le_mul_of_nonneg_left hhalf hp_pos.le
    calc
      (A.card : ℝ) / (4 * (D : ℝ)) = ∑ _x ∈ A, (1 : ℝ) / (4 * (D : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ x ∈ A, ∑ S ∈ U.powerset.filter (fun S => bin x ∈ S ∧ Disjoint S (forbid x)), w S :=
        Finset.sum_le_sum hterm
  by_contra hall
  push Not at hall
  have hlt : ∑ S ∈ U.powerset,
      w S * ((A.filter fun x => bin x ∈ S ∧ Disjoint S (forbid x)).card : ℝ) <
      ∑ S ∈ U.powerset, w S * ((A.card : ℝ) / (4 * (D : ℝ))) := by
    have hle : ∀ S ∈ U.powerset,
        w S * ((A.filter fun x => bin x ∈ S ∧ Disjoint S (forbid x)).card : ℝ) ≤
        w S * ((A.card : ℝ) / (4 * (D : ℝ))) := fun S hS =>
      mul_le_mul_of_nonneg_left (hall S hS).le (hw_nonneg S hS)
    have hpos_ex : ∃ S ∈ U.powerset, 0 < w S := by
      refine ⟨∅, Finset.empty_mem_powerset U, ?_⟩
      dsimp [w]
      have h1p : 0 < 1 - p := by linarith
      positivity
    obtain ⟨S₀, hS₀, hw₀⟩ := hpos_ex
    exact Finset.sum_lt_sum hle ⟨S₀, hS₀, mul_lt_mul_of_pos_left (hall S₀ hS₀) hw₀⟩
  rw [← Finset.sum_mul, hsum_w, one_mul] at hlt
  linarith

/-! ### Part 2: Binary Index Separation -/

private lemma exists_msb_sep {i j K : ℕ} (hij : i < j) (hj : j < 2 ^ K) :
    ∃ r < K, i / 2 ^ (r + 1) = j / 2 ^ (r + 1) ∧
      i < (i / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r ∧
      (i / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r ≤ j := by
  induction K generalizing i j with
  | zero => simp at hj; omega
  | succ k ih =>
    have h2k : 0 < 2 ^ k := by positivity
    by_cases hq : i / 2 ^ k = j / 2 ^ k
    · have him : i % 2 ^ k < j % 2 ^ k := by
        have hi := Nat.div_add_mod i (2 ^ k)
        have hj' := Nat.div_add_mod j (2 ^ k)
        rw [hq] at hi
        omega
      have hjm : j % 2 ^ k < 2 ^ k := Nat.mod_lt j h2k
      obtain ⟨r, hrk, hdiv, hlt, hle⟩ := ih him hjm
      have hpow : 2 ^ k = 2 ^ (r + 1) * 2 ^ (k - (r + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hi_eq : i = 2 ^ k * (i / 2 ^ k) + i % 2 ^ k := (Nat.div_add_mod i (2 ^ k)).symm
      have hj_eq : j = 2 ^ k * (j / 2 ^ k) + j % 2 ^ k := (Nat.div_add_mod j (2 ^ k)).symm
      have hi_div : i / 2 ^ (r + 1) = (i / 2 ^ k) * 2 ^ (k - (r + 1)) + (i % 2 ^ k) / 2 ^ (r + 1) := by
        have h1 : 2 ^ k * (i / 2 ^ k) = 2 ^ (r + 1) * ((i / 2 ^ k) * 2 ^ (k - (r + 1))) := by
          rw [hpow]; ring
        have h2 : i = 2 ^ (r + 1) * ((i / 2 ^ k) * 2 ^ (k - (r + 1))) + i % 2 ^ k := by
          rw [← h1]; exact hi_eq
        conv_lhs => rw [h2]
        rw [Nat.mul_add_div (by positivity)]
      have hj_div : j / 2 ^ (r + 1) = (j / 2 ^ k) * 2 ^ (k - (r + 1)) + (j % 2 ^ k) / 2 ^ (r + 1) := by
        have h1 : 2 ^ k * (j / 2 ^ k) = 2 ^ (r + 1) * ((j / 2 ^ k) * 2 ^ (k - (r + 1))) := by
          rw [hpow]; ring
        have h2 : j = 2 ^ (r + 1) * ((j / 2 ^ k) * 2 ^ (k - (r + 1))) + j % 2 ^ k := by
          rw [← h1]; exact hj_eq
        conv_lhs => rw [h2]
        rw [Nat.mul_add_div (by positivity)]
      refine ⟨r, by omega, ?_, ?_, ?_⟩
      · rw [hi_div, hj_div, hq, hdiv]
      · rw [hi_div]
        have hmul : ((i / 2 ^ k) * 2 ^ (k - (r + 1)) + (i % 2 ^ k) / 2 ^ (r + 1)) * 2 ^ (r + 1) =
            2 ^ k * (i / 2 ^ k) + ((i % 2 ^ k) / 2 ^ (r + 1)) * 2 ^ (r + 1) := by
          rw [add_mul, mul_assoc, mul_comm (2 ^ (k - (r + 1))), ← hpow]; ring
        rw [hmul]
        omega
      · rw [hi_div]
        have hmul : ((i / 2 ^ k) * 2 ^ (k - (r + 1)) + (i % 2 ^ k) / 2 ^ (r + 1)) * 2 ^ (r + 1) =
            2 ^ k * (j / 2 ^ k) + ((i % 2 ^ k) / 2 ^ (r + 1)) * 2 ^ (r + 1) := by
          rw [hq, add_mul, mul_assoc, mul_comm (2 ^ (k - (r + 1))), ← hpow]; ring
        rw [hmul]
        omega
    · have hi_div0 : i / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (lt_trans hij hj)
      have hj_div0 : j / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hj
      have hj_le1 : j / 2 ^ k ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred h2k]
        rw [pow_succ] at hj
        omega
      have hi_le_j : i / 2 ^ k ≤ j / 2 ^ k := Nat.div_le_div_right hij.le
      have hi0_hj1 : i / 2 ^ k = 0 ∧ j / 2 ^ k = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj_le1 with hj0 | hj1
        · have hi0 : i / 2 ^ k = 0 := Nat.le_zero.mp (hj0 ▸ hi_le_j)
          exact absurd (hi0.trans hj0.symm) hq
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hj1 ▸ hi_le_j) with hi0 | hi1
          · exact ⟨hi0, hj1⟩
          · exact absurd (hi1.trans hj1.symm) hq
      have hi0 : i / 2 ^ k = 0 := hi0_hj1.1
      have hj1 : j / 2 ^ k = 1 := hi0_hj1.2
      have hi_lt : i < 2 ^ k := by
        have h1 := Nat.div_add_mod i (2 ^ k)
        have h2 := Nat.mod_lt i h2k
        rw [hi0, mul_zero, zero_add] at h1
        omega
      have hj_ge : 2 ^ k ≤ j := by
        have h1 := Nat.div_add_mod j (2 ^ k)
        rw [hj1, mul_one] at h1
        omega
      refine ⟨k, Nat.lt_succ_self k, by rw [hi_div0, hj_div0], ?_, ?_⟩
      · simpa [hi_div0] using hi_lt
      · simpa [hi_div0] using hj_ge

/-! ### Part 3: Dyadic Bin Forbidding -/

private noncomputable def badBins (U : Finset ℕ) (m : ℕ) (δ : ℝ) : Finset ℕ := by
  classical
  exact U.filter fun j => δ / (4 * (m : ℝ)) < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * δ

private lemma card_badBins_le (U : Finset ℕ) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (badBins U m δ).card ≤ Nat.log 2 m + 4 := by
  classical
  by_cases hne : (badBins U m δ).Nonempty
  · let j₀ := (badBins U m δ).min' hne
    have hj₀_mem : j₀ ∈ badBins U m δ := Finset.min'_mem _ hne
    have hj₀_lb : δ / (4 * (m : ℝ)) < (2 : ℝ) ^ j₀ := by
      dsimp [badBins] at hj₀_mem
      exact (Finset.mem_filter.mp hj₀_mem).2.1
    have hsub : badBins U m δ ⊆ Finset.Ico j₀ (j₀ + (Nat.log 2 m + 4)) := by
      intro j hj
      have hj_ge : j₀ ≤ j := Finset.min'_le _ j hj
      have hj_ub : (2 : ℝ) ^ j ≤ 2 * δ := by
        dsimp [badBins] at hj
        exact (Finset.mem_filter.mp hj).2.2
      have hpow_lt : (2 : ℝ) ^ (j - j₀) < 8 * (m : ℝ) := by
        have h1 : (2 : ℝ) ^ j = (2 : ℝ) ^ j₀ * (2 : ℝ) ^ (j - j₀) := by
          rw [← pow_add, Nat.add_sub_of_le hj_ge]
        have h2 : (2 : ℝ) ^ j₀ * (2 : ℝ) ^ (j - j₀) ≤ 2 * δ := by linarith
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have h3 : 2 * δ < (2 : ℝ) ^ j₀ * (8 * (m : ℝ)) := by
          have := mul_lt_mul_of_pos_right hj₀_lb (show (0 : ℝ) < 8 * (m : ℝ) by positivity)
          have heq : δ / (4 * (m : ℝ)) * (8 * (m : ℝ)) = 2 * δ := by field_simp; ring
          linarith
        have h4 : (2 : ℝ) ^ j₀ * (2 : ℝ) ^ (j - j₀) < (2 : ℝ) ^ j₀ * (8 * (m : ℝ)) :=
          lt_of_le_of_lt h2 h3
        exact lt_of_mul_lt_mul_left h4 (by positivity)
      have hnat_lt : 2 ^ (j - j₀) < 8 * m := by exact_mod_cast hpow_lt
      have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have h8m : 8 * m < 2 ^ (Nat.log 2 m + 4) := by
        calc
          8 * m < 8 * 2 ^ (Nat.log 2 m + 1) := by omega
          _ = 2 ^ 3 * 2 ^ (Nat.log 2 m + 1) := by norm_num
          _ = 2 ^ (Nat.log 2 m + 4) := by rw [← pow_add]; congr 1; omega
      have hdiff_lt : j - j₀ < Nat.log 2 m + 4 := by
        by_contra hge
        have hle : Nat.log 2 m + 4 ≤ j - j₀ := by omega
        have hpow_le : 2 ^ (Nat.log 2 m + 4) ≤ 2 ^ (j - j₀) :=
          Nat.pow_le_pow_right (by norm_num) hle
        omega
      exact Finset.mem_Ico.mpr ⟨hj_ge, by omega⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma mem_badBins_of_bounds {U : Finset ℕ} {m z : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hzU : Nat.log 2 z ∈ U)
    (hlb : δ / (2 * (m : ℝ)) ≤ (z : ℝ)) (hub : (z : ℝ) ≤ 2 * δ) :
    Nat.log 2 z ∈ badBins U m δ := by
  classical
  dsimp [badBins]
  rw [Finset.mem_filter]
  refine ⟨hzU, ?_, ?_⟩
  · have hlt : (z : ℝ) < (2 : ℝ) ^ (Nat.log 2 z + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) z
    rw [pow_succ] at hlt
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdiv : δ / (2 * (m : ℝ)) = 2 * (δ / (4 * (m : ℝ))) := by field_simp; ring
    linarith
  · have hle : (2 : ℝ) ^ (Nat.log 2 z) ≤ (z : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : z ≠ 0)
    linarith

private lemma nat_log_two_lt_of_two_mul_lt {z x : ℕ} (hz : 1 ≤ z) (h : 2 * z < x) :
    Nat.log 2 z < Nat.log 2 x := by
  have h1 : 2 ^ (Nat.log 2 z + 1) ≤ x := by
    rw [pow_succ, mul_comm]
    have := Nat.pow_log_le_self 2 (by omega : z ≠ 0)
    omega
  have h2 : Nat.log 2 z + 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) h1
  omega

/-! ### Part 4: Korsky's Lower Bound on Positive Integer Sets and General Integer Sets -/

private lemma exists_sumfree_pos (A : Finset ℕ) (hA_pos : ∀ a ∈ A, 1 ≤ a) (hm : 2 ≤ A.card) :
    ∃ B ⊆ A, DistinctSubsetSumFree (B.image (Nat.cast : ℕ → ℤ)) ∧
      (A.card : ℝ) / (4 * (((Nat.log 2 A.card + 2) * (Nat.log 2 A.card + 4) : ℕ) : ℝ)) ≤
        (B.card : ℝ) := by
  classical
  set m := A.card with hm_def
  let a : Fin m ↪o ℕ := A.orderEmbOfFin rfl
  let K := Nat.log 2 m + 1
  have hm_lt_pow : m < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) m
  let U : Finset ℕ := A.image (Nat.log 2)
  let cutDist : Fin m → ℕ → ℝ := fun i r =>
    let M := (i.1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r
    if hM : M < m then
      have hM1 : M - 1 < m := by omega
      let c : ℝ := ((a ⟨M - 1, hM1⟩ : ℝ) + (a ⟨M, hM⟩ : ℝ)) / 2
      |(a i : ℝ) - c|
    else 0
  let forbidIdx : Fin m → Finset ℕ := fun i =>
    (badBins U m (a i : ℝ) ∪
      (Finset.range K).biUnion (fun r =>
        if ((i.1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r) < m then
          badBins U m (cutDist i r)
        else ∅)).erase (Nat.log 2 (a i))
  -- Map x ∈ A back to its index in Fin m via Classical.choose
  have hmem_a : ∀ x ∈ A, ∃ i : Fin m, a i = x := by
    intro x hx
    have hrange : Set.range a = (A : Set ℕ) := Finset.range_orderEmbOfFin A rfl
    have : x ∈ Set.range a := by rw [hrange]; exact hx
    exact this
  let idxOf : ℕ → Fin m := fun x =>
    if hx : x ∈ A then Classical.choose (hmem_a x hx) else ⟨0, by omega⟩
  have hidx_eq : ∀ x (hx : x ∈ A), a (idxOf x) = x := by
    intro x hx
    dsimp [idxOf]
    simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec (hmem_a x hx)
  have ha_mem : ∀ i : Fin m, a i ∈ A := fun i => A.orderEmbOfFin_mem rfl i
  have hidx_a : ∀ i : Fin m, idxOf (a i) = i := fun i =>
    a.injective (hidx_eq (a i) (ha_mem i))
  let forbid : ℕ → Finset ℕ := fun x => forbidIdx (idxOf x)
  let D : ℕ := (Nat.log 2 m + 2) * (Nat.log 2 m + 4)
  have hD_pos : 1 ≤ D := by dsimp [D]; nlinarith
  have hbin : ∀ x ∈ A, Nat.log 2 x ∈ U := fun x hx => Finset.mem_image_of_mem _ hx
  have hsub : ∀ x ∈ A, forbid x ⊆ U := by
    intro x _ j hj
    dsimp [forbid, forbidIdx] at hj
    have hj' := (Finset.mem_erase.mp hj).2
    rcases Finset.mem_union.mp hj' with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h2
      split_ifs at hr
      · exact (Finset.mem_filter.mp hr).1
      · simp at hr
  have hnot : ∀ x ∈ A, Nat.log 2 x ∉ forbid x := by
    intro x hx
    dsimp [forbid, forbidIdx]
    rw [hidx_eq x hx]
    exact Finset.notMem_erase _ _
  have hcard : ∀ x ∈ A, (forbid x).card ≤ D := by
    intro x hx
    dsimp [forbid, forbidIdx]
    have h1 : (badBins U m (a (idxOf x) : ℝ) ∪
        (Finset.range K).biUnion (fun r =>
          if ((idxOf x).1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r < m then
            badBins U m (cutDist (idxOf x) r)
          else ∅)).erase (Nat.log 2 (a (idxOf x))) ⊆
        badBins U m (a (idxOf x) : ℝ) ∪
          (Finset.range K).biUnion (fun r =>
            if ((idxOf x).1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r < m then
              badBins U m (cutDist (idxOf x) r)
            else ∅) := Finset.erase_subset _ _
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have ha_pos : (0 : ℝ) < (a (idxOf x) : ℝ) := by
      have := hA_pos (a (idxOf x)) (ha_mem _)
      exact_mod_cast (by omega : 0 < a (idxOf x))
    have hself : (badBins U m (a (idxOf x) : ℝ)).card ≤ Nat.log 2 m + 4 :=
      card_badBins_le U (by omega) ha_pos
    have hbi : ((Finset.range K).biUnion (fun r =>
        if ((idxOf x).1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r < m then
          badBins U m (cutDist (idxOf x) r)
        else ∅)).card ≤ K * (Nat.log 2 m + 4) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc
        ∑ r ∈ Finset.range K,
            (if ((idxOf x).1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r < m then
              badBins U m (cutDist (idxOf x) r)
            else ∅).card
            ≤ ∑ _r ∈ Finset.range K, (Nat.log 2 m + 4) := by
              refine Finset.sum_le_sum fun r _ => ?_
              split_ifs with hM
              · have hdist_pos : 0 < cutDist (idxOf x) r := by
                  dsimp [cutDist]
                  simp only [hM, ↓reduceDIte]
                  set M := ((idxOf x).1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r
                  have hM1 : M - 1 < m := by omega
                  have hlt : a ⟨M - 1, hM1⟩ < a ⟨M, hM⟩ :=
                    a.strictMono (show (⟨M - 1, hM1⟩ : Fin m) < ⟨M, hM⟩ by
                      simp only [Fin.mk_lt_mk]; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega)
                  have hltR : (a ⟨M - 1, hM1⟩ : ℝ) < (a ⟨M, hM⟩ : ℝ) := by exact_mod_cast hlt
                  refine abs_pos.mpr ?_
                  rcases lt_or_ge (idxOf x).1 M with hlt_i | hge_i
                  · have hle : a (idxOf x) ≤ a ⟨M - 1, hM1⟩ :=
                      a.monotone (show idxOf x ≤ ⟨M - 1, hM1⟩ by
                        simp only [Fin.le_def]; omega)
                    have hleR : (a (idxOf x) : ℝ) ≤ (a ⟨M - 1, hM1⟩ : ℝ) := by exact_mod_cast hle
                    linarith
                  · have hge : a ⟨M, hM⟩ ≤ a (idxOf x) :=
                      a.monotone (show ⟨M, hM⟩ ≤ idxOf x by
                        simp only [Fin.le_def]; exact hge_i)
                    have hgeR : (a ⟨M, hM⟩ : ℝ) ≤ (a (idxOf x) : ℝ) := by exact_mod_cast hge
                    linarith
                exact card_badBins_le U (by omega) hdist_pos
              · simp
        _ = K * (Nat.log 2 m + 4) := by simp
    have hD_eq : (Nat.log 2 m + 4) + K * (Nat.log 2 m + 4) = D := by
      dsimp [D, K]; ring
    omega
  obtain ⟨S, _, hS_card⟩ :=
    exists_good_bin_subset A U (Nat.log 2) forbid D hD_pos hbin hsub hnot hcard
  let B := A.filter fun x => Nat.log 2 x ∈ S ∧ Disjoint S (forbid x)
  refine ⟨B, Finset.filter_subset _ _, ?_, hS_card⟩
  -- Prove DistinctSubsetSumFree (B.image (Nat.cast : ℕ → ℤ))
  intro xZ hxZ TZ hTZ hTcard hsumZ
  obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hxZ
  have hTZ_sub : TZ ⊆ B.image (Nat.cast : ℕ → ℤ) := hTZ.trans (Finset.erase_subset _ _)
  let T : Finset ℕ := B.filter fun w => (w : ℤ) ∈ TZ
  have hT_img : T.image (Nat.cast : ℕ → ℤ) = TZ := by
    ext z
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩; exact hw
    · intro hz
      obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp (hTZ_sub hz)
      exact ⟨w, ⟨hwB, hz⟩, rfl⟩
  have hT_sub : T ⊆ B.erase x := by
    intro w hw
    have hwB : w ∈ B := (Finset.mem_filter.mp hw).1
    have hwZ : (w : ℤ) ∈ TZ := (Finset.mem_filter.mp hw).2
    have hne : (w : ℤ) ≠ (x : ℤ) := (Finset.mem_erase.mp (hTZ hwZ)).1
    exact Finset.mem_erase.mpr ⟨fun h => hne (by rw [h]), hwB⟩
  have hT_card : 2 ≤ T.card := by
    have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
    have := Finset.card_image_of_injective T hinj
    rw [hT_img] at this
    omega
  have hsum : ∑ w ∈ T, w = x := by
    have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
    have h1 : ∑ w ∈ T, (w : ℤ) = (x : ℤ) := by
      rw [← hT_img, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hsumZ
      exact hsumZ
    rw [← Nat.cast_sum] at h1
    exact Nat.cast_injective h1
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  let y := T.max' hT_ne
  have hyT : y ∈ T := Finset.max'_mem T hT_ne
  have hyB : y ∈ B := (Finset.mem_erase.mp (hT_sub hyT)).2
  let T' := T.erase y
  have hT'_card : 1 ≤ T'.card := by
    rw [Finset.card_erase_of_mem hyT]
    omega
  have hT'_ne : T'.Nonempty := Finset.card_pos.mp (by omega)
  let z := T'.max' hT'_ne
  have hzT' : z ∈ T' := Finset.max'_mem T' hT'_ne
  have hzT : z ∈ T := (Finset.mem_erase.mp hzT').2
  have hz_ne_y : z ≠ y := (Finset.mem_erase.mp hzT').1
  have hzB : z ∈ B := (Finset.mem_erase.mp (hT_sub hzT)).2
  have hxA : x ∈ A := (Finset.mem_filter.mp hxB).1
  have hyA : y ∈ A := (Finset.mem_filter.mp hyB).1
  have hzA : z ∈ A := (Finset.mem_filter.mp hzB).1
  have hx_pos : 1 ≤ x := hA_pos x hxA
  have hy_pos : 1 ≤ y := hA_pos y hyA
  have hz_pos : 1 ≤ z := hA_pos z hzA
  have hz_lt_y : z < y := lt_of_le_of_ne (Finset.le_max' T z hzT) hz_ne_y
  have hsum_split : y + ∑ w ∈ T', w = x := by
    rw [← hsum]
    exact Finset.add_sum_erase T (fun w => w) hyT
  have hsumT'_ge : z ≤ ∑ w ∈ T', w :=
    Finset.single_le_sum (f := fun w => w) (fun _ _ => Nat.zero_le _) hzT'
  have hy_lt_x : y < x := by omega
  have h2z_lt_x : 2 * z < x := by omega
  have hlog_z_lt_x : Nat.log 2 z < Nat.log 2 x := nat_log_two_lt_of_two_mul_lt hz_pos h2z_lt_x
  have hT_le_m : T.card ≤ m :=
    Finset.card_le_card (hT_sub.trans ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)))
  have hT'_le_m : T'.card ≤ m := (Finset.card_erase_le).trans hT_le_m
  have hx_le_my : x ≤ m * y := by
    calc
      x = ∑ w ∈ T, w := hsum.symm
      _ ≤ ∑ _w ∈ T, y := Finset.sum_le_sum fun w hw => Finset.le_max' T w hw
      _ = T.card * y := by simp
      _ ≤ m * y := Nat.mul_le_mul_right y hT_le_m
  have hdiff_le_mz : x - y ≤ m * z := by
    have hdiff_eq : x - y = ∑ w ∈ T', w := by omega
    calc
      x - y = ∑ w ∈ T', w := hdiff_eq
      _ ≤ ∑ _w ∈ T', z := Finset.sum_le_sum fun w hw => Finset.le_max' T' w hw
      _ = T'.card * z := by simp
      _ ≤ m * z := Nat.mul_le_mul_right z hT'_le_m
  have hxS : Nat.log 2 x ∈ S ∧ Disjoint S (forbid x) := (Finset.mem_filter.mp hxB).2
  have hyS : Nat.log 2 y ∈ S ∧ Disjoint S (forbid y) := (Finset.mem_filter.mp hyB).2
  have hzS : Nat.log 2 z ∈ S ∧ Disjoint S (forbid z) := (Finset.mem_filter.mp hzB).2
  by_cases hbin_eq : Nat.log 2 y = Nat.log 2 x
  · -- Case 2: x and y are in the same dyadic bin; use their separating binary cut
    let ix := idxOf x
    let iy := idxOf y
    have hix_eq : a ix = x := hidx_eq x hxA
    have hiy_eq : a iy = y := hidx_eq y hyA
    have hiy_lt_ix : iy.1 < ix.1 := by
      have : iy < ix := a.lt_iff_lt.mp (by rw [hiy_eq, hix_eq]; exact hy_lt_x)
      exact this
    have hix_lt : ix.1 < 2 ^ K := lt_trans ix.2 hm_lt_pow
    obtain ⟨r, hrK, hdiv_eq, hiy_lt_M, hM_le_ix⟩ := exists_msb_sep hiy_lt_ix hix_lt
    set M := (iy.1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r
    have hM_lt_m : M < m := lt_of_le_of_lt hM_le_ix ix.2
    have hM1_lt_m : M - 1 < m := by omega
    let c : ℝ := ((a ⟨M - 1, hM1_lt_m⟩ : ℝ) + (a ⟨M, hM_lt_m⟩ : ℝ)) / 2
    have hM_pos : 1 ≤ M := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    have haM_lt : a ⟨M - 1, hM1_lt_m⟩ < a ⟨M, hM_lt_m⟩ :=
      a.strictMono (show (⟨M - 1, hM1_lt_m⟩ : Fin m) < ⟨M, hM_lt_m⟩ by
        simp only [Fin.mk_lt_mk]; omega)
    have hy_le_M1 : y ≤ a ⟨M - 1, hM1_lt_m⟩ := by
      rw [← hiy_eq]
      exact a.monotone (show iy ≤ ⟨M - 1, hM1_lt_m⟩ by simp only [Fin.le_def]; omega)
    have hM_le_x : a ⟨M, hM_lt_m⟩ ≤ x := by
      rw [← hix_eq]
      exact a.monotone (show ⟨M, hM_lt_m⟩ ≤ ix by simp only [Fin.le_def]; exact hM_le_ix)
    have hy_lt_c : (y : ℝ) < c := by
      have h1 : (y : ℝ) ≤ (a ⟨M - 1, hM1_lt_m⟩ : ℝ) := by exact_mod_cast hy_le_M1
      have h2 : (a ⟨M - 1, hM1_lt_m⟩ : ℝ) < (a ⟨M, hM_lt_m⟩ : ℝ) := by exact_mod_cast haM_lt
      dsimp [c]; linarith
    have hc_lt_x : c < (x : ℝ) := by
      have h1 : (a ⟨M, hM_lt_m⟩ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hM_le_x
      have h2 : (a ⟨M - 1, hM1_lt_m⟩ : ℝ) < (a ⟨M, hM_lt_m⟩ : ℝ) := by exact_mod_cast haM_lt
      dsimp [c]; linarith
    have hdist_y : cutDist iy r = c - (y : ℝ) := by
      dsimp [cutDist]
      split_ifs with h
      · rw [hiy_eq]
        change |(y : ℝ) - c| = c - (y : ℝ)
        rw [abs_of_neg (by linarith)]
        ring
      · exact absurd hM_lt_m h
    have hdist_x : cutDist ix r = (x : ℝ) - c := by
      dsimp [cutDist]
      have hMx : (ix.1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r = M := by
        dsimp [M]; rw [← hdiv_eq]
      simp only [hMx, hM_lt_m, ↓reduceDIte, hix_eq]
      change |(x : ℝ) - c| = (x : ℝ) - c
      rw [abs_of_pos (by linarith)]
    have hdiffR : ((x - y : ℕ) : ℝ) = (x : ℝ) - (y : ℝ) := Nat.cast_sub hy_lt_x.le
    have hz_le_diff : (z : ℝ) ≤ (x : ℝ) - (y : ℝ) := by
      have : z ≤ x - y := by omega
      have hcast : (z : ℝ) ≤ ((x - y : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hdiff_le_mzR : (x : ℝ) - (y : ℝ) ≤ (m : ℝ) * (z : ℝ) := by
      have hcast : ((x - y : ℕ) : ℝ) ≤ (m : ℝ) * (z : ℝ) := by exact_mod_cast hdiff_le_mz
      linarith
    have hm2_pos : (0 : ℝ) < 2 * (m : ℝ) := by
      have : 0 < 2 * m := by omega
      exact_mod_cast this
    rcases le_total (c - (y : ℝ)) ((x : ℝ) - c) with hle | hge
    · -- δ = x - c ≥ (x - y) / 2, forbidden by x
      set δ := cutDist ix r
      have hδ_lb : ((x : ℝ) - (y : ℝ)) / 2 ≤ δ := by rw [hdist_x]; linarith
      have hδ_ub : δ ≤ (x : ℝ) - (y : ℝ) := by rw [hdist_x]; linarith
      have hlb : δ / (2 * (m : ℝ)) ≤ (z : ℝ) := by
        rw [div_le_iff₀ hm2_pos]
        linarith
      have hub : (z : ℝ) ≤ 2 * δ := by linarith
      have hbad : Nat.log 2 z ∈ badBins U m δ :=
        mem_badBins_of_bounds (by omega) hz_pos (hbin z hzA) hlb hub
      have hforb : Nat.log 2 z ∈ forbid x := by
        dsimp [forbid, forbidIdx]
        rw [Finset.mem_erase]
        refine ⟨by rw [hix_eq]; omega, Finset.mem_union_right _ ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨r, Finset.mem_range.mpr hrK, ?_⟩
        have hMx : (ix.1 / 2 ^ (r + 1)) * 2 ^ (r + 1) + 2 ^ r < m := by
          simpa [M, hdiv_eq] using hM_lt_m
        split_ifs with h
        · exact hbad
        · exact absurd hMx h
      exact Finset.disjoint_left.mp hxS.2 hzS.1 hforb
    · -- δ = c - y ≥ (x - y) / 2, forbidden by y
      set δ := cutDist iy r
      have hδ_lb : ((x : ℝ) - (y : ℝ)) / 2 ≤ δ := by rw [hdist_y]; linarith
      have hδ_ub : δ ≤ (x : ℝ) - (y : ℝ) := by rw [hdist_y]; linarith
      have hlb : δ / (2 * (m : ℝ)) ≤ (z : ℝ) := by
        rw [div_le_iff₀ hm2_pos]
        linarith
      have hub : (z : ℝ) ≤ 2 * δ := by linarith
      have hbad : Nat.log 2 z ∈ badBins U m δ :=
        mem_badBins_of_bounds (by omega) hz_pos (hbin z hzA) hlb hub
      have hforb : Nat.log 2 z ∈ forbid y := by
        dsimp [forbid, forbidIdx]
        rw [Finset.mem_erase]
        refine ⟨by rw [hiy_eq, hbin_eq]; omega, Finset.mem_union_right _ ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨r, Finset.mem_range.mpr hrK, ?_⟩
        split_ifs with h
        · exact hbad
        · exact absurd hM_lt_m h
      exact Finset.disjoint_left.mp hyS.2 hzS.1 hforb
  · -- Case 1: y is in a different dyadic bin from x; forbidden by δ = x at x
    have hlb : (x : ℝ) / (2 * (m : ℝ)) ≤ (y : ℝ) := by
      have hm2_pos : (0 : ℝ) < 2 * (m : ℝ) := by
        have : 0 < 2 * m := by omega
        exact_mod_cast this
      rw [div_le_iff₀ hm2_pos]
      have hcast : (x : ℝ) ≤ (m : ℝ) * (y : ℝ) := by exact_mod_cast hx_le_my
      have hmy_nonneg : (0 : ℝ) ≤ (m : ℝ) * (y : ℝ) := by
        exact_mod_cast Nat.zero_le (m * y)
      linarith
    have hub : (y : ℝ) ≤ 2 * (x : ℝ) := by
      have hcast : (y : ℝ) < (x : ℝ) := by exact_mod_cast hy_lt_x
      linarith
    have hbad : Nat.log 2 y ∈ badBins U m (x : ℝ) :=
      mem_badBins_of_bounds (by omega) hy_pos (hbin y hyA) hlb hub
    have hforb : Nat.log 2 y ∈ forbid x := by
      dsimp [forbid, forbidIdx]
      rw [Finset.mem_erase, hidx_eq x hxA]
      exact ⟨hbin_eq, Finset.mem_union_left _ hbad⟩
    exact Finset.disjoint_left.mp hxS.2 hyS.1 hforb

private lemma distinctSubsetSumFree_neg_image {B : Finset ℤ} (hB : DistinctSubsetSumFree B) :
    DistinctSubsetSumFree (B.image (fun x => -x)) := by
  intro a ha S hS hScard hsum
  obtain ⟨a₀, ha₀B, rfl⟩ := Finset.mem_image.mp ha
  let S₀ := S.image (fun x => -x)
  have hS₀_sub : S₀ ⊆ B.erase a₀ := by
    intro w hw
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hw
    have hu_er := hS huS
    rw [Finset.mem_erase] at hu_er
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hu_er.2
    rw [neg_neg, Finset.mem_erase]
    exact ⟨fun h => hu_er.1 (by rw [h]), hbB⟩
  have hS₀_card : 2 ≤ S₀.card := by
    rw [Finset.card_image_of_injective _ neg_injective]
    exact hScard
  have hS₀_sum : ∑ x ∈ S₀, x = a₀ := by
    rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h), Finset.sum_neg_distrib, hsum, neg_neg]
  exact hB a₀ ha₀B S₀ hS₀_sub hS₀_card hS₀_sum

private lemma l_ge_korsky (n : ℕ) (hn : 6 ≤ n) :
    ((n / 3 : ℕ) : ℝ) / (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)) - 1 ≤
      (l n : ℝ) := by
  set k := Nat.floor (((n / 3 : ℕ) : ℝ) /
    (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ))) with hk_def
  have hk_le_n : k ≤ n := by
    rw [hk_def]
    refine Nat.floor_le_of_le ?_
    have hD1 : (1 : ℝ) ≤ (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)) := by
      have : 1 ≤ (Nat.log 2 n + 2) * (Nat.log 2 n + 4) := by nlinarith
      have hcast : (1 : ℝ) ≤ (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hn3 : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 3
    exact (div_le_self (by positivity) hD1).trans hn3
  have hguar : Guarantees n k := by
    intro A hA
    let Apos := A.filter (fun z : ℤ => 0 < z)
    let Aneg := A.filter (fun z : ℤ => z < 0)
    have hcov : A ⊆ Apos ∪ Aneg ∪ {0} := by
      intro z hz
      simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨hz, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨hz, hgt⟩)
    have hsum_card : n ≤ Apos.card + Aneg.card + 1 := by
      calc
        n = A.card := hA.symm
        _ ≤ (Apos ∪ Aneg ∪ {0}).card := Finset.card_le_card hcov
        _ ≤ (Apos ∪ Aneg).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
        _ ≤ Apos.card + Aneg.card + 1 := by
          have := Finset.card_union_le Apos Aneg
          simp at this ⊢
          omega
    have hmax : n / 3 ≤ Apos.card ∨ n / 3 ≤ Aneg.card := by omega
    have hmain : ∀ P : Finset ℤ, (∀ z ∈ P, 0 < z) → n / 3 ≤ P.card → P.card ≤ n →
        ∃ B ⊆ P, DistinctSubsetSumFree B ∧ k ≤ B.card := by
      intro P hP_pos hP_ge hP_le
      let Pn : Finset ℕ := P.image Int.toNat
      have hPn_card : Pn.card = P.card := by
        refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
        have ha' : 0 ≤ a := (hP_pos a ha).le
        have hb' : 0 ≤ b := (hP_pos b hb).le
        omega
      have hPn_pos : ∀ a ∈ Pn, 1 ≤ a := by
        intro a ha
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
        have := hP_pos z hz
        omega
      obtain ⟨Bn, hBn_sub, hBn_sf, hBn_card⟩ :=
        exists_sumfree_pos Pn hPn_pos (by omega)
      refine ⟨Bn.image (Nat.cast : ℕ → ℤ), ?_, hBn_sf, ?_⟩
      · intro z hz
        obtain ⟨w, hwBn, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨u, huP, huw⟩ := Finset.mem_image.mp (hBn_sub hwBn)
        have hu_pos := hP_pos u huP
        have : (w : ℤ) = u := by omega
        rwa [this]
      · have hcard_eq : (Bn.image (Nat.cast : ℕ → ℤ)).card = Bn.card :=
          Finset.card_image_of_injective Bn Nat.cast_injective
        rw [hcard_eq, hk_def]
        refine Nat.floor_le_of_le ?_
        have hlog_le : Nat.log 2 Pn.card ≤ Nat.log 2 n :=
          Nat.log_mono_right (by omega)
        have hD_le : ((Nat.log 2 Pn.card + 2) * (Nat.log 2 Pn.card + 4) : ℕ) ≤
            ((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hnum_le : ((n / 3 : ℕ) : ℝ) ≤ (Pn.card : ℝ) := by exact_mod_cast (by omega : n / 3 ≤ Pn.card)
        have hden_le : (4 * (((Nat.log 2 Pn.card + 2) * (Nat.log 2 Pn.card + 4) : ℕ) : ℝ)) ≤
            (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)) := by
          have : (((Nat.log 2 Pn.card + 2) * (Nat.log 2 Pn.card + 4) : ℕ) : ℝ) ≤
              (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ) := by exact_mod_cast hD_le
          linarith
        have hden_pos : (0 : ℝ) < 4 * (((Nat.log 2 Pn.card + 2) * (Nat.log 2 Pn.card + 4) : ℕ) : ℝ) := by
          have : 0 < (Nat.log 2 Pn.card + 2) * (Nat.log 2 Pn.card + 4) := by positivity
          exact_mod_cast (by omega : 0 < 4 * ((Nat.log 2 Pn.card + 2) * (Nat.log 2 Pn.card + 4)))
        have hstep : ((n / 3 : ℕ) : ℝ) /
              (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)) ≤
            (Pn.card : ℝ) /
              (4 * (((Nat.log 2 Pn.card + 2) * (Nat.log 2 Pn.card + 4) : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_le
        exact hstep.trans hBn_card
    rcases hmax with hpos | hneg
    · obtain ⟨B, hBsub, hBsf, hBcard⟩ :=
        hmain Apos (fun z hz => (Finset.mem_filter.mp hz).2) hpos
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans hA.le)
      exact ⟨B, hBsub.trans (Finset.filter_subset _ _), hBsf, hBcard⟩
    · let Aneg' := Aneg.image (fun z => -z)
      have hAneg'_card : Aneg'.card = Aneg.card :=
        Finset.card_image_of_injective _ neg_injective
      obtain ⟨B, hBsub, hBsf, hBcard⟩ :=
        hmain Aneg'
          (fun z hz => by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            have := (Finset.mem_filter.mp hu).2
            omega)
          (by omega)
          (by rw [hAneg'_card]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hA.le)
      refine ⟨B.image (fun z => -z), ?_, distinctSubsetSumFree_neg_image hBsf, ?_⟩
      · intro z hz
        obtain ⟨u, huB, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hBsub huB)
        rw [neg_neg]
        exact (Finset.mem_filter.mp hv).1
      · rw [Finset.card_image_of_injective _ neg_injective]
        exact hBcard
  have hle_l : k ≤ l n := by
    classical
    dsimp [l]
    exact Nat.le_findGreatest hk_le_n hguar
  have hfloor : ((n / 3 : ℕ) : ℝ) /
      (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)) - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (((n / 3 : ℕ) : ℝ) /
      (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)))
    linarith
  have hcast : (k : ℝ) ≤ (l n : ℝ) := by exact_mod_cast hle_l
  linarith

/-! ### Part 5: Elementary Logarithmic Bounds & Asymptotic Deductions -/

private lemma log_le_eight_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 8 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith

private lemma nat_log_two_le_two_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc
      (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hlt
  nlinarith

private lemma l_ge_div_log_sq {n : ℕ} (hn : 100 ≤ n) :
    (n : ℝ) / (2000 * (Real.log (n : ℝ)) ^ 2) - 1 ≤ (l n : ℝ) := by
  have hk := l_ge_korsky n (by omega)
  have hlogn : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hnatlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := nat_log_two_le_two_log (by omega)
  have hD_ub : 4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ) ≤
      400 * (Real.log (n : ℝ)) ^ 2 := by
    push_cast
    nlinarith
  have hn3_lb : (n : ℝ) / 5 ≤ ((n / 3 : ℕ) : ℝ) := by
    have : n ≤ 3 * (n / 3) + 2 := by omega
    have hcast : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast this
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hD_pos : (0 : ℝ) < 4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ) := by
    have : 0 < (Nat.log 2 n + 2) * (Nat.log 2 n + 4) := by positivity
    exact_mod_cast (by omega : 0 < 4 * ((Nat.log 2 n + 2) * (Nat.log 2 n + 4)))
  have hdiv : (n : ℝ) / (2000 * (Real.log (n : ℝ)) ^ 2) ≤
      ((n / 3 : ℕ) : ℝ) / (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)) := by
    calc
      (n : ℝ) / (2000 * (Real.log (n : ℝ)) ^ 2)
          = ((n : ℝ) / 5) / (400 * (Real.log (n : ℝ)) ^ 2) := by ring
      _ ≤ ((n / 3 : ℕ) : ℝ) / (4 * (((Nat.log 2 n + 2) * (Nat.log 2 n + 4) : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hn3_lb hD_pos hD_ub
  linarith

end

/-- In particular, is it true that $l(n)n^{-1/2}\to\infty$? The lower bound in [CKS75,
Theorem (1.1)] gives a positive answer. -/
theorem erdos_790.parts.ii :
    Tendsto (fun n : ℕ ↦ (l n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let N : ℕ := max 100 (Nat.ceil ((max B 0 + 1) * 128000) ^ 4 + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlb := l_ge_div_log_sq hn100
  have hlog_ub : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := log_le_eight_rpow hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ 64 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_ub 2
    have h2 : (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 64 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_mul hn_pos.le]
      norm_num
    linarith
  have hdiv_lb : (n : ℝ) ^ (3 / 4 : ℝ) / 128000 ≤ (n : ℝ) / (2000 * (Real.log (n : ℝ)) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 4 : ℝ)]
  have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hquot : (n : ℝ) ^ (1 / 4 : ℝ) / 128000 - 1 ≤ (l n : ℝ) / Real.sqrt (n : ℝ) := by
    have h1 : (n : ℝ) ^ (3 / 4 : ℝ) / 128000 - 1 ≤ (l n : ℝ) := by linarith
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]
      exact_mod_cast (by omega : 1 ≤ n)
    have h2 : ((n : ℝ) ^ (3 / 4 : ℝ) / 128000 - 1) / Real.sqrt (n : ℝ) ≤
        (l n : ℝ) / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right h1 hsq_pos.le
    have h3 : (n : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hsqrt, ← Real.rpow_sub hn_pos]
      norm_num
    have h4 : (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 1 := div_le_one_of_le₀ hsq_ge1 hsq_pos.le
    have h5 : ((n : ℝ) ^ (3 / 4 : ℝ) / 128000 - 1) / Real.sqrt (n : ℝ) =
        (n : ℝ) ^ (1 / 4 : ℝ) / 128000 - 1 / Real.sqrt (n : ℝ) := by
      rw [sub_div, div_right_comm, h3]
    linarith
  have hn_ge_pow : (((max B 0 + 1) * 128000) ^ 4 : ℝ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((max B 0 + 1) * 128000) ^ 4 ≤ n := by
      have := le_trans (le_max_right 100 _) hn
      omega
    have h2 : ((Nat.ceil ((max B 0 + 1) * 128000) : ℝ) ^ 4) ≤ (n : ℝ) := by exact_mod_cast h1
    have h3 : (max B 0 + 1) * 128000 ≤ (Nat.ceil ((max B 0 + 1) * 128000) : ℝ) :=
      Nat.le_ceil _
    have h4 : ((max B 0 + 1) * 128000) ^ 4 ≤ (Nat.ceil ((max B 0 + 1) * 128000) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h3 4
    linarith
  have hrpow_ge : (max B 0 + 1) * 128000 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((((max B 0 + 1) * 128000) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simpa using hn_ge_pow) (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have hB_le : B ≤ max B 0 := le_max_left B 0
  linarith

/-- Choi, Komlós and Szemerédi [CKS75, Theorem (1.1)] proved
$\sqrt{n\log n/\log\log n}\ll l(n)$. -/
theorem erdos_790.variants.lower_bound :
    (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log n / Real.log (Real.log n)))
      =O[atTop] (fun n ↦ (l n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  -- Pick N large enough so n^(1/4) ≥ 10^6, ensuring both l(n) ≥ n^(3/4)/256000 and √(n log n) ≤ 4 n^(3/4)
  refine ⟨10000000, Filter.eventually_atTop.mpr ⟨(1000000 : ℕ) ^ 4, fun n hn => ?_⟩⟩
  have hn100 : 100 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlb := l_ge_div_log_sq hn100
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ub : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := log_le_eight_rpow hn_pos
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ 64 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_ub 2
    have h2 : (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 64 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_mul hn_pos.le]
      norm_num
    linarith
  have hdiv_lb : (n : ℝ) ^ (3 / 4 : ℝ) / 128000 ≤ (n : ℝ) / (2000 * (Real.log (n : ℝ)) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hmul : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    nlinarith [Real.rpow_pos_of_pos hn_pos (3 / 4 : ℝ)]
  have hn14_ge : (1000000 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((1000000 : ℝ) ^ 4) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (((1000000 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by simpa using h1) (by positivity)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hn34_ge : (1000000 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have h2 : (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    nlinarith
  have hl_lb : (n : ℝ) ^ (3 / 4 : ℝ) / 256000 ≤ (l n : ℝ) := by linarith
  have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have hlog_ge_e : Real.exp 1 ≤ Real.log (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he3_le : Real.exp 3 ≤ (n : ℝ) := by
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h27 : Real.exp 1 ^ 3 ≤ 27 := by
          calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 3
            _ = 27 := by norm_num
        have hn27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 27 ≤ n)
        linarith
      have hlog3 : (3 : ℝ) ≤ Real.log (n : ℝ) := by
        calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 3) he3_le
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log (Real.exp_pos 1) hlog_ge_e
  have hsqrt_ub : Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      4 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hdiv1 : (n : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
        (n : ℝ) * Real.log (n : ℝ) :=
      div_le_self (by positivity) hloglog_ge1
    have hprod : (n : ℝ) * Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hlog_half : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h18_le_12 : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        linarith
      have h32 : (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        norm_num
      calc
        (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (16 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_half hn_pos.le
        _ = 16 * (n : ℝ) ^ (3 / 2 : ℝ) := by linarith
    have hsq_eq : (4 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 16 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [Real.sqrt_le_left (by positivity), hsq_eq]
    exact hdiv1.trans hprod
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end Erdos790
