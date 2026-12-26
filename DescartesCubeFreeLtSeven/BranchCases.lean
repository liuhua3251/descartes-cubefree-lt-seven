module

public import DescartesCubeFreeLtSeven.SmallOmega
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Case Analysis of the Remaining Mod-3 Branches

With `3 ∈ c.m.primeFactors`, `13 = 3 ^ 2 + 3 + 1 ∣ σ 1 c.m`, so either `13 ∈ c.w.primeFactors`
or `13 ∈ c.m.primeFactors`. Using `#c.S₁ = 2`, the forced prime-divisor lemma `Ctx.mem_w_of_two_S1`,
the three abundant subset exclusions (`{3, 5, 7}`, `{3, 5, 13, 19}`, `{3, 5, 13, 31}`), and
`Ctx.false_of_ub_mod3`, every branch leads to `False` except the single leaf
`c.m.primeFactors = {3, 7, 11, 13}` with `19, 61 ∈ c.w.primeFactors`, which uniquely forces
`c.m = 9018009`, `c.w = 22021`, and `c.m * c.w = 198585576189`.
-/

namespace DescartesNumber.Internal

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Reusable `Dom` Helpers for `c.S₁` and `c.S₂` -/

lemma Ctx.dom_S2_not5_11_17 (c : Ctx) (hnot5 : 5 ∉ c.m.primeFactors) :
    ∀ p ∈ c.S₂, p ∉ ([] : List ℕ) → p ∈ ([11, 17] : List ℕ) ∨ ∀ u ∈ ([11, 17] : List ℕ), u ≤ p := by
  intro p hp _
  rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hgt : 2 < p := c.prime_gt_two_of_mem_m hpm
  rcases odd_prime_mod3_eq_two_cases hpr hgt hmod with rfl | rfl | h17
  · exact False.elim (hnot5 hpm)
  · exact Or.inl (by decide)
  · exact Or.inr (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> omega)

lemma Ctx.dom_S2_not5_11 (c : Ctx) (hnot5 : 5 ∉ c.m.primeFactors) :
    ∀ p ∈ c.S₂, p ∉ ([] : List ℕ) → p ∈ ([11] : List ℕ) ∨ ∀ u ∈ ([11] : List ℕ), u ≤ p := by
  intro p hp _
  rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hgt : 2 < p := c.prime_gt_two_of_mem_m hpm
  rcases odd_prime_mod3_eq_two_cases hpr hgt hmod with rfl | rfl | h17
  · exact False.elim (hnot5 hpm)
  · exact Or.inl (by decide)
  · exact Or.inr (by intro u hu; simp at hu; subst hu; omega)

/-! ### Unique Solution Leaf `c.m.primeFactors = {3, 7, 11, 13}` -/

lemma Ctx.unique_solution_of_3_7_11_13 (c : Ctx)
    (h7 : 7 ∈ c.m.primeFactors) (h11 : 11 ∈ c.m.primeFactors) (h13 : 13 ∈ c.m.primeFactors)
    (h19w : 19 ∈ c.w.primeFactors) (h61w : 61 ∈ c.w.primeFactors) :
    c.m * c.w = 198585576189 := by
  let ks : List ℕ := [3, 7, 11, 13]
  have hnd : ks.Nodup := by decide
  let T : Finset ℕ := ks.toFinset
  have hsub : T ⊆ c.m.primeFactors := by
    intro p hp
    have hmem : p ∈ ks := List.mem_toFinset.mp hp
    simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact c.three_mem_m
    · exact h7
    · exact h11
    · exact h13
  have hcard_m : c.m.primeFactors.card ≤ 4 :=
    c.card_m_le_four_of_two_mem_w h19w h61w (by decide)
  have hcard_T : T.card = 4 := list_toFinset_card_of_nodup hnd
  have hS_eq : c.m.primeFactors = T :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hm_val : c.m = 9018009 := by
    rw [c.m_eq_prod, hS_eq]
    change setDen T = 9018009
    rw [setDen_toFinset_of_nodup hnd]
    norm_num [ks, listDen]
  have hsig_val : σ 1 c.m = 18035199 := by
    rw [c.sigma_m_eq_prod, hS_eq]
    change setNum T = 18035199
    rw [setNum_toFinset_of_nodup hnd]
    norm_num [ks, listNum]
  have hw_eq := c.heq
  rw [hsig_val, hm_val] at hw_eq
  have hw_val : c.w = 22021 := by omega
  calc c.m * c.w
      = 9018009 * 22021 := by rw [hm_val, hw_val]
    _ = 198585576189 := by norm_num

/-! ### Branch I: `13 ∈ c.w.primeFactors` (No Solution) -/

lemma Ctx.branch_13_in_w_5_in_m (c : Ctx)
    (h13w : 13 ∈ c.w.primeFactors) (h5 : 5 ∈ c.m.primeFactors) : False := by
  have h13_not_m : 13 ∉ c.m.primeFactors := c.not_mem_m_of_mem_w h13w
  have h5_S2 : 5 ∈ c.S₂ := c.mem_S2 h5 (by decide)
  have hks5 : ∀ p ∈ ([5] : List ℕ), p ∈ c.S₂ := by
    intro p hp; simp at hp; subst hp; exact h5_S2
  rcases c.mem_m_or_w_of_prime_dvd_sq_add h5 (by decide : Nat.Prime 31)
    (by decide) (by decide) with h31m | h31w
  · have h31_S1 : 31 ∈ c.S₁ := c.mem_S1 h31m (by decide)
    rcases c.mem_m_or_w_of_prime_dvd_sq_add h31m (by norm_num : Nat.Prime 331)
      (by decide) (by decide) with h331m | h331w
    · have h331_S1 : 331 ∈ c.S₁ := c.mem_S1 h331m (by decide)
      have h7w : 7 ∈ c.w.primeFactors :=
        c.mem_w_of_two_S1 h31_S1 h331_S1 (by decide) h331m
          (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      refine c.false_of_ub_mod3 [31, 331] [] [5] [] 91 (by decide) (by decide)
        ?_ hks5 (by decide) ?_ (fun _ _ _ => Or.inr (by simp))
        (fun _ _ _ => Or.inr (by simp))
        (c.w_ge_mul_of_two_mem_w h7w h13w (by decide))
        (by norm_num [listNum, listDen])
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> assumption
      · have hle4 := c.card_m_le_four_of_two_mem_w h7w h13w (by decide)
        simpa using hle4
    · by_cases h7 : 7 ∈ c.m.primeFactors
      · exact c.not_mem_3_5_7 c.three_mem_m h5 h7
      · refine c.false_of_ub_mod3 [31] [19] [5] [] 4303 (by decide) (by decide)
          ?_ hks5 (by decide) ?_ ?_ (fun _ _ _ => Or.inr (by simp))
          (c.w_ge_mul_of_two_mem_w h13w h331w (by decide))
          (by norm_num [listNum, listDen])
        · intro p hp; simp at hp; subst hp; exact h31_S1
        · have hle4 := c.card_m_le_four_of_two_mem_w h13w h331w (by decide)
          simpa using hle4
        · intro p hp hp_not
          rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
          rcases prime_mod3_eq_one_cases hpr hmod with rfl | rfl | rfl | rfl | h37
          · exact False.elim (h7 hpm)
          · exact False.elim (h13_not_m hpm)
          · exact Or.inl (by decide)
          · exact False.elim (hp_not (by decide))
          · exact Or.inr (by intro u hu; simp at hu; subst hu; omega)
  · by_cases h7 : 7 ∈ c.m.primeFactors
    · exact c.not_mem_3_5_7 c.three_mem_m h5 h7
    · have h31_not_m : 31 ∉ c.m.primeFactors := c.not_mem_m_of_mem_w h31w
      refine c.false_of_ub_mod3 [] [19, 37] [5] [] 403 (by decide) (by decide)
        (by simp) hks5 (by decide) ?_ ?_ (fun _ _ _ => Or.inr (by simp))
        (c.w_ge_mul_of_two_mem_w h13w h31w (by decide))
        (by norm_num [listNum, listDen])
      · have hle4 := c.card_m_le_four_of_two_mem_w h13w h31w (by decide)
        simpa using hle4
      · intro p hp _
        rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
        rcases prime_mod3_eq_one_cases hpr hmod with rfl | rfl | rfl | rfl | h37
        · exact False.elim (h7 hpm)
        · exact False.elim (h13_not_m hpm)
        · exact Or.inl (by decide)
        · exact False.elim (h31_not_m hpm)
        · exact Or.inr (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> omega)

lemma Ctx.branch_13_in_w (c : Ctx) (h13w : 13 ∈ c.w.primeFactors) : False := by
  by_cases h5 : 5 ∈ c.m.primeFactors
  · exact c.branch_13_in_w_5_in_m h13w h5
  · have h13_not_m : 13 ∉ c.m.primeFactors := c.not_mem_m_of_mem_w h13w
    by_cases h7 : 7 ∈ c.m.primeFactors
    · have h7_S1 : 7 ∈ c.S₁ := c.mem_S1 h7 (by decide)
      have hks7 : ∀ p ∈ ([7] : List ℕ), p ∈ c.S₁ := by
        intro p hp; simp at hp; subst hp; exact h7_S1
      rcases c.mem_m_or_w_of_prime_dvd_sq_add h7 (by decide : Nat.Prime 19)
        (by decide) (by decide) with h19m | h19w
      · have h19_S1 : 19 ∈ c.S₁ := c.mem_S1 h19m (by decide)
        have h127w : 127 ∈ c.w.primeFactors :=
          c.mem_w_of_two_S1 h7_S1 h19_S1 (by decide) h19m
            (by decide : Nat.Prime 127) (by decide) (by decide) (by decide) (by decide) (by decide)
        refine c.false_of_ub_mod3 [7, 19] [] [] [11] 1651 (by decide) (by decide)
          ?_ (by simp) (by decide) ?_ (fun _ _ _ => Or.inr (by simp))
          (c.dom_S2_not5_11 h5)
          (c.w_ge_mul_of_two_mem_w h13w h127w (by decide))
          (by norm_num [listNum, listDen])
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> assumption
        · have hle4 := c.card_m_le_four_of_two_mem_w h13w h127w (by decide)
          simpa using hle4
      · have h19_not_m : 19 ∉ c.m.primeFactors := c.not_mem_m_of_mem_w h19w
        refine c.false_of_ub_mod3 [7] [31] [] [11] 247 (by decide) (by decide)
          hks7 (by simp) (by decide) ?_ ?_ (c.dom_S2_not5_11 h5)
          (c.w_ge_mul_of_two_mem_w h13w h19w (by decide))
          (by norm_num [listNum, listDen])
        · have hle4 := c.card_m_le_four_of_two_mem_w h13w h19w (by decide)
          simpa using hle4
        · intro p hp hp_not
          rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
          rcases prime_mod3_eq_one_cases hpr hmod with rfl | rfl | rfl | rfl | h37
          · exact False.elim (hp_not (by decide))
          · exact False.elim (h13_not_m hpm)
          · exact False.elim (h19_not_m hpm)
          · exact Or.inl (by decide)
          · exact Or.inr (by intro u hu; simp at hu; subst hu; omega)
    · refine c.false_of_ub_mod3 [] [19, 31] [] [11, 17] 13 (by decide) (by decide)
        (by simp) (by simp) (by decide) ?_ ?_ (c.dom_S2_not5_11_17 h5)
        (c.w_ge_of_mem_w h13w) (by norm_num [listNum, listDen])
      · have hle5 := c.card_m_le_five
        simpa using hle5
      · intro p hp _
        rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
        rcases prime_mod3_eq_one_cases hpr hmod with rfl | rfl | rfl | rfl | h37
        · exact False.elim (h7 hpm)
        · exact False.elim (h13_not_m hpm)
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inr (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> omega)

/-! ### Branch II: `13 ∈ c.m.primeFactors` (Unique Solution) -/

lemma Ctx.branch_13_61_in_m (c : Ctx)
    (h13m : 13 ∈ c.m.primeFactors) (h61m : 61 ∈ c.m.primeFactors) : False := by
  have h13_S1 : 13 ∈ c.S₁ := c.mem_S1 h13m (by decide)
  have h61_S1 : 61 ∈ c.S₁ := c.mem_S1 h61m (by decide)
  have hks1 : ∀ p ∈ ([13, 61] : List ℕ), p ∈ c.S₁ := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  have h97w : 97 ∈ c.w.primeFactors :=
    c.mem_w_of_two_S1 h13_S1 h61_S1 (by decide) h61m
      (by decide : Nat.Prime 97) (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h5 : 5 ∈ c.m.primeFactors
  · have h5_S2 : 5 ∈ c.S₂ := c.mem_S2 h5 (by decide)
    have hks5 : ∀ p ∈ ([5] : List ℕ), p ∈ c.S₂ := by
      intro p hp; simp at hp; subst hp; exact h5_S2
    have h31w : 31 ∈ c.w.primeFactors :=
      c.mem_w_of_two_S1 h13_S1 h61_S1 (by decide) h5
        (by decide : Nat.Prime 31) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine c.false_of_ub_mod3 [13, 61] [] [5] [] 3007 (by decide) (by decide)
      hks1 hks5 (by decide) ?_ (fun _ _ _ => Or.inr (by simp))
      (fun _ _ _ => Or.inr (by simp))
      (c.w_ge_mul_of_two_mem_w h31w h97w (by decide))
      (by norm_num [listNum, listDen])
    have hle4 := c.card_m_le_four_of_two_mem_w h31w h97w (by decide)
    simpa using hle4
  · refine c.false_of_ub_mod3 [13, 61] [] [] [11, 17] 97 (by decide) (by decide)
      hks1 (by simp) (by decide) ?_ (fun _ _ _ => Or.inr (by simp))
      (c.dom_S2_not5_11_17 h5)
      (c.w_ge_of_mem_w h97w) (by norm_num [listNum, listDen])
    have hle5 := c.card_m_le_five
    simpa using hle5

lemma Ctx.branch_13_in_m_61_in_w_5_in_m (c : Ctx)
    (h13m : 13 ∈ c.m.primeFactors) (h61w : 61 ∈ c.w.primeFactors)
    (h5 : 5 ∈ c.m.primeFactors) : False := by
  have h13_S1 : 13 ∈ c.S₁ := c.mem_S1 h13m (by decide)
  have hks13 : ∀ p ∈ ([13] : List ℕ), p ∈ c.S₁ := by
    intro p hp; simp at hp; subst hp; exact h13_S1
  have h5_S2 : 5 ∈ c.S₂ := c.mem_S2 h5 (by decide)
  have hks5 : ∀ p ∈ ([5] : List ℕ), p ∈ c.S₂ := by
    intro p hp; simp at hp; subst hp; exact h5_S2
  rcases c.mem_m_or_w_of_prime_dvd_sq_add h5 (by decide : Nat.Prime 31)
    (by decide) (by decide) with h31m | h31w
  · exact c.not_mem_3_5_13_31 c.three_mem_m h5 h13m h31m
  · by_cases h7 : 7 ∈ c.m.primeFactors
    · exact c.not_mem_3_5_7 c.three_mem_m h5 h7
    · by_cases h19 : 19 ∈ c.m.primeFactors
      · exact c.not_mem_3_5_13_19 c.three_mem_m h5 h13m h19
      · have h31_not_m : 31 ∉ c.m.primeFactors := c.not_mem_m_of_mem_w h31w
        refine c.false_of_ub_mod3 [13] [37] [5] [] 1891 (by decide) (by decide)
          hks13 hks5 (by decide) ?_ ?_ (fun _ _ _ => Or.inr (by simp))
          (c.w_ge_mul_of_two_mem_w h31w h61w (by decide))
          (by norm_num [listNum, listDen])
        · have hle4 := c.card_m_le_four_of_two_mem_w h31w h61w (by decide)
          simpa using hle4
        · intro p hp hp_not
          rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
          rcases prime_mod3_eq_one_cases hpr hmod with rfl | rfl | rfl | rfl | h37
          · exact False.elim (h7 hpm)
          · exact False.elim (hp_not (by decide))
          · exact False.elim (h19 hpm)
          · exact False.elim (h31_not_m hpm)
          · exact Or.inr (by intro u hu; simp at hu; subst hu; omega)

lemma Ctx.branch_13_in_m (c : Ctx) (h13m : 13 ∈ c.m.primeFactors) :
    c.m * c.w = 198585576189 := by
  have h13_S1 : 13 ∈ c.S₁ := c.mem_S1 h13m (by decide)
  rcases c.mem_m_or_w_of_prime_dvd_sq_add h13m (by decide : Nat.Prime 61)
    (by decide) (by decide) with h61m | h61w
  · exact False.elim (c.branch_13_61_in_m h13m h61m)
  · by_cases h5 : 5 ∈ c.m.primeFactors
    · exact False.elim (c.branch_13_in_m_61_in_w_5_in_m h13m h61w h5)
    · by_cases h7 : 7 ∈ c.m.primeFactors
      · have h7_S1 : 7 ∈ c.S₁ := c.mem_S1 h7 (by decide)
        have h19w : 19 ∈ c.w.primeFactors :=
          c.mem_w_of_two_S1 h7_S1 h13_S1 (by decide) h7
            (by decide : Nat.Prime 19) (by decide) (by decide) (by decide) (by decide) (by decide)
        by_cases h11 : 11 ∈ c.m.primeFactors
        · exact c.unique_solution_of_3_7_11_13 h7 h11 h13m h19w h61w
        · exfalso
          refine c.false_of_ub_mod3 [7, 13] [] [] [17] 1159 (by decide) (by decide)
            ?_ (by simp) (by decide) ?_ (fun _ _ _ => Or.inr (by simp)) ?_
            (c.w_ge_mul_of_two_mem_w h19w h61w (by decide))
            (by norm_num [listNum, listDen])
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> assumption
          · have hle4 := c.card_m_le_four_of_two_mem_w h19w h61w (by decide)
            simpa using hle4
          · intro p hp _
            rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
            have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
            have hgt : 2 < p := c.prime_gt_two_of_mem_m hpm
            rcases odd_prime_mod3_eq_two_cases hpr hgt hmod with rfl | rfl | h17
            · exact False.elim (h5 hpm)
            · exact False.elim (h11 hpm)
            · exact Or.inr (by intro u hu; simp at hu; subst hu; omega)
      · exfalso
        have hks13 : ∀ p ∈ ([13] : List ℕ), p ∈ c.S₁ := by
          intro p hp; simp at hp; subst hp; exact h13_S1
        refine c.false_of_ub_mod3 [13] [19] [] [11, 17] 61 (by decide) (by decide)
          hks13 (by simp) (by decide) ?_ ?_ (c.dom_S2_not5_11_17 h5)
          (c.w_ge_of_mem_w h61w) (by norm_num [listNum, listDen])
        · have hle5 := c.card_m_le_five
          simpa using hle5
        · intro p hp hp_not
          rcases Finset.mem_filter.mp hp with ⟨hpm, hmod⟩
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
          rcases prime_mod3_eq_one_cases hpr hmod with rfl | rfl | rfl | rfl | h37
          · exact False.elim (h7 hpm)
          · exact False.elim (hp_not (by decide))
          · exact Or.inl (by decide)
          · exact Or.inr (by intro u hu; simp at hu; subst hu; omega)
          · exact Or.inr (by intro u hu; simp at hu; subst hu; omega)

end DescartesNumber.Internal
