module

public import DescartesCubeFreeLtSeven.Structure
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cross-Multiplied Abundancy Bounds in `ℕ`

Elementary natural-number cross-multiplication inequalities bounding
`σ 1 m / m = ∏ p ∈ m.primeFactors, (p ^ 2 + p + 1) / p ^ 2` both from below
(ruling out abundant subsets `T ⊆ m.primeFactors` with `σ 1 (∏ p ∈ T, p ^ 2) ≥ 2 * ∏ p ∈ T, p ^ 2`)
and from above via list majorization `Dom qs R`.
-/

namespace DescartesNumber.Internal

open Finset
open scoped ArithmeticFunction.sigma

/-- Numerator `∏ p ∈ R, (p ^ 2 + p + 1)` of the square-factor abundance ratio on a finset `R`. -/
def setNum (R : Finset ℕ) : ℕ :=
  ∏ x ∈ R, (x ^ 2 + x + 1)

/-- Denominator `∏ p ∈ R, p ^ 2` of the square-factor abundance ratio on a finset `R`. -/
def setDen (R : Finset ℕ) : ℕ :=
  ∏ x ∈ R, x ^ 2

/-- Numerator `∏ q ∈ qs, (q ^ 2 + q + 1)` on a list of candidate primes `qs`. -/
def listNum (qs : List ℕ) : ℕ :=
  (qs.map (fun q => q ^ 2 + q + 1)).prod

/-- Denominator `∏ q ∈ qs, q ^ 2` on a list of candidate primes `qs`. -/
def listDen (qs : List ℕ) : ℕ :=
  (qs.map (fun q => q ^ 2)).prod

@[simp]
lemma listNum_nil : listNum [] = 1 := rfl

@[simp]
lemma listNum_cons (q : ℕ) (tail : List ℕ) :
    listNum (q :: tail) = (q ^ 2 + q + 1) * listNum tail := rfl

@[simp]
lemma listDen_nil : listDen [] = 1 := rfl

@[simp]
lemma listDen_cons (q : ℕ) (tail : List ℕ) :
    listDen (q :: tail) = q ^ 2 * listDen tail := rfl

@[simp]
lemma setNum_empty : setNum ∅ = 1 := rfl

@[simp]
lemma setDen_empty : setDen ∅ = 1 := rfl

lemma setNum_toFinset_of_nodup {ks : List ℕ} (hnd : ks.Nodup) :
    setNum ks.toFinset = listNum ks :=
  List.prod_toFinset (fun q => q ^ 2 + q + 1) hnd

lemma setDen_toFinset_of_nodup {ks : List ℕ} (hnd : ks.Nodup) :
    setDen ks.toFinset = listDen ks :=
  List.prod_toFinset (fun q => q ^ 2) hnd

lemma setDen_le_setNum (R : Finset ℕ) : setDen R ≤ setNum R := by
  induction R using Finset.cons_induction with
  | empty => simp [setDen, setNum]
  | cons a s ha ih =>
    unfold setDen setNum at ih ⊢
    rw [Finset.prod_cons, Finset.prod_cons]
    exact Nat.mul_le_mul (by omega) ih

/-- Single-factor decreasing monotonicity: `(b ^ 2 + b + 1) / b ^ 2 ≤ (a ^ 2 + a + 1) / a ^ 2`
for `a ≤ b`, expressed in cross-multiplied `ℕ` form. -/
lemma ab_mono_single {a b : ℕ} (hab : a ≤ b) :
    (b ^ 2 + b + 1) * a ^ 2 ≤ (a ^ 2 + a + 1) * b ^ 2 := by
  have h1 : a * b * a ≤ a * b * b := Nat.mul_le_mul_left (a * b) hab
  have h2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
  calc (b ^ 2 + b + 1) * a ^ 2
      = a ^ 2 * b ^ 2 + a * b * a + a * a := by ring
    _ ≤ a ^ 2 * b ^ 2 + a * b * b + b * b :=
        Nat.add_le_add (Nat.add_le_add_left h1 (a ^ 2 * b ^ 2)) h2
    _ = (a ^ 2 + a + 1) * b ^ 2 := by ring

/-- Multiplying two cross-multiplied inequalities `(n₁ / d₁ ≤ N₁ / D₁)` and
`(n₂ / d₂ ≤ N₂ / D₂)` in `ℕ`. -/
lemma mul_cross_le {n₁ d₁ n₂ d₂ N₁ D₁ N₂ D₂ : ℕ}
    (h₁ : n₁ * D₁ ≤ N₁ * d₁) (h₂ : n₂ * D₂ ≤ N₂ * d₂) :
    (n₁ * n₂) * (D₁ * D₂) ≤ (N₁ * N₂) * (d₁ * d₂) := by
  calc (n₁ * n₂) * (D₁ * D₂)
      = (n₁ * D₁) * (n₂ * D₂) := by ring
    _ ≤ (N₁ * d₁) * (N₂ * d₂) := Nat.mul_le_mul h₁ h₂
    _ = (N₁ * N₂) * (d₁ * d₂) := by ring

lemma list_toFinset_card_le : ∀ (l : List ℕ), l.toFinset.card ≤ l.length
  | [] => by simp
  | a :: tail => by
    simp only [List.toFinset_cons, List.length_cons]
    exact le_trans (Finset.card_insert_le a tail.toFinset)
      (Nat.add_le_add_right (list_toFinset_card_le tail) 1)

lemma list_toFinset_card_of_nodup : ∀ {l : List ℕ}, l.Nodup → l.toFinset.card = l.length
  | [], _ => by simp
  | a :: tail, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, htail⟩
    have ha' : a ∉ tail.toFinset := by
      rw [List.mem_toFinset]
      exact ha
    rw [List.toFinset_cons, Finset.card_insert_of_notMem ha',
      list_toFinset_card_of_nodup htail, List.length_cons]

/-- `Dom qs R` states that every element of `R` either belongs to `qs` or is at least every
element of `qs`. -/
def Dom (qs : List ℕ) (R : Finset ℕ) : Prop :=
  ∀ x ∈ R, x ∈ qs ∨ ∀ u ∈ qs, u ≤ x

/-- Majorization bound: if `#R ≤ qs.length` and `Dom qs R`, then the abundance ratio on `R`
is at most the abundance ratio on `qs`. -/
lemma prod_ab_le_list : ∀ (qs : List ℕ) (R : Finset ℕ),
    R.card ≤ qs.length → Dom qs R →
    setNum R * listDen qs ≤ listNum qs * setDen R
  | [], R, hcard, _ => by
    have hempty : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    simp [hempty]
  | q :: tail, R, hcard, hdom => by
    by_cases hq : q ∈ R
    · let R' := R.erase q
      have hcard' : R'.card ≤ tail.length := by
        have hpos : 0 < R.card := Finset.card_pos.mpr ⟨q, hq⟩
        have her : R'.card = R.card - 1 := Finset.card_erase_of_mem hq
        simp only [List.length_cons] at hcard
        omega
      have hdom' : Dom tail R' := by
        intro x hx
        have hne : x ≠ q := (Finset.mem_erase.mp hx).1
        have hxR : x ∈ R := (Finset.mem_erase.mp hx).2
        rcases hdom x hxR with hmem | hge
        · exact Or.inl ((List.mem_cons.mp hmem).resolve_left hne)
        · exact Or.inr fun u hu => hge u (List.mem_cons.mpr (Or.inr hu))
      have ih := prod_ab_le_list tail R' hcard' hdom'
      have hself : (q ^ 2 + q + 1) * q ^ 2 ≤ (q ^ 2 + q + 1) * q ^ 2 := le_rfl
      have hcomb := mul_cross_le hself ih
      have hnum : (q ^ 2 + q + 1) * setNum R' = setNum R :=
        Finset.mul_prod_erase R (fun x => x ^ 2 + x + 1) hq
      have hden : q ^ 2 * setDen R' = setDen R :=
        Finset.mul_prod_erase R (fun x => x ^ 2) hq
      rw [hnum, hden] at hcomb
      simpa only [listNum_cons, listDen_cons] using hcomb
    · have hdom_tail : ∀ {S : Finset ℕ}, S ⊆ R → Dom tail S := by
        intro S hS x hx
        have hxR : x ∈ R := hS hx
        have hne : x ≠ q := fun h => hq (h ▸ hxR)
        rcases hdom x hxR with hmem | hge
        · exact Or.inl ((List.mem_cons.mp hmem).resolve_left hne)
        · exact Or.inr fun u hu => hge u (List.mem_cons.mpr (Or.inr hu))
      by_cases hle : R.card ≤ tail.length
      · have ih := prod_ab_le_list tail R hle (hdom_tail Finset.Subset.rfl)
        have hq_le : 1 * q ^ 2 ≤ (q ^ 2 + q + 1) * 1 := by omega
        have hcomb := mul_cross_le hq_le ih
        simpa only [one_mul, listNum_cons, listDen_cons] using hcomb
      · have hex : ∃ x₀ ∈ R, x₀ ∉ tail := by
          by_contra hall
          have hsub : R ⊆ tail.toFinset := by
            intro x hx
            rw [List.mem_toFinset]
            by_contra hnot
            exact hall ⟨x, hx, hnot⟩
          have hc1 : R.card ≤ tail.toFinset.card := Finset.card_le_card hsub
          have hc2 : tail.toFinset.card ≤ tail.length := list_toFinset_card_le tail
          exact hle (le_trans hc1 hc2)
        rcases hex with ⟨x₀, hx₀, hnot_tail⟩
        have hnot_cons : x₀ ∉ q :: tail := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | ht
          · exact hq hx₀
          · exact hnot_tail ht
        have hqx₀ : q ≤ x₀ := by
          rcases hdom x₀ hx₀ with hm | hge
          · exact False.elim (hnot_cons hm)
          · exact hge q (List.mem_cons.mpr (Or.inl rfl))
        let R' := R.erase x₀
        have hcard' : R'.card ≤ tail.length := by
          have hpos : 0 < R.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
          have her : R'.card = R.card - 1 := Finset.card_erase_of_mem hx₀
          simp only [List.length_cons] at hcard
          omega
        have ih := prod_ab_le_list tail R' hcard' (hdom_tail (Finset.erase_subset x₀ R))
        have hmono : (x₀ ^ 2 + x₀ + 1) * q ^ 2 ≤ (q ^ 2 + q + 1) * x₀ ^ 2 :=
          ab_mono_single hqx₀
        have hcomb := mul_cross_le hmono ih
        have hnum : (x₀ ^ 2 + x₀ + 1) * setNum R' = setNum R :=
          Finset.mul_prod_erase R (fun x => x ^ 2 + x + 1) hx₀
        have hden : x₀ ^ 2 * setDen R' = setDen R :=
          Finset.mul_prod_erase R (fun x => x ^ 2) hx₀
        rw [hnum, hden] at hcomb
        simpa only [listNum_cons, listDen_cons] using hcomb

/-- Lower-bound contradiction: no nodup list `ks` of prime factors of `c.m` can have
`2 * listDen ks ≤ listNum ks`. -/
lemma Ctx.not_subset_of_two_mul_list_le (c : Ctx) (ks : List ℕ)
    (hnd : ks.Nodup) (hsub : ∀ p ∈ ks, p ∈ c.m.primeFactors)
    (hge : 2 * listDen ks ≤ listNum ks) : False := by
  let T := ks.toFinset
  have hT : T ⊆ c.m.primeFactors := by
    intro p hp
    exact hsub p (List.mem_toFinset.mp hp)
  let R := c.m.primeFactors \ T
  have hm_split : setDen R * listDen ks = c.m := by
    rw [← setDen_toFinset_of_nodup hnd, c.m_eq_prod]
    exact Finset.prod_sdiff hT
  have hsig_split : setNum R * listNum ks = σ 1 c.m := by
    rw [← setNum_toFinset_of_nodup hnd, c.sigma_m_eq_prod]
    exact Finset.prod_sdiff hT
  have hR_le : setDen R ≤ setNum R := setDen_le_setNum R
  have h2m_le_sig : 2 * c.m ≤ σ 1 c.m := by
    calc 2 * c.m
        = setDen R * (2 * listDen ks) := by rw [← hm_split]; ring
      _ ≤ setNum R * listNum ks := Nat.mul_le_mul hR_le hge
      _ = σ 1 c.m := hsig_split
  have hsig_pos : 0 < σ 1 c.m := ArithmeticFunction.sigma_pos 1 c.m c.m_ne_zero
  have hlt : 2 * c.m * c.w < σ 1 c.m * (c.w + 1) := by
    calc 2 * c.m * c.w
        ≤ σ 1 c.m * c.w := Nat.mul_le_mul_right c.w h2m_le_sig
      _ < σ 1 c.m * c.w + σ 1 c.m := Nat.lt_add_of_pos_right hsig_pos
      _ = σ 1 c.m * (c.w + 1) := by ring
  exact (ne_of_gt hlt) c.heq

/-- Master upper-bound contradiction from `σ 1 c.m * D ≤ N * c.m`, `w_lb ≤ c.w`,
and `N * (w_lb + 1) < 2 * D * w_lb`. -/
lemma Ctx.false_of_sigma_bound (c : Ctx) {N D w_lb : ℕ}
    (hND : σ 1 c.m * D ≤ N * c.m) (hw : w_lb ≤ c.w)
    (hlt : N * (w_lb + 1) < 2 * D * w_lb) : False := by
  have hw_cross : (c.w + 1) * w_lb ≤ c.w * (w_lb + 1) := by
    calc (c.w + 1) * w_lb
        = c.w * w_lb + w_lb := by ring
      _ ≤ c.w * w_lb + c.w := Nat.add_le_add_left hw (c.w * w_lb)
      _ = c.w * (w_lb + 1) := by ring
  have hmul : (2 * D * w_lb) * (c.m * c.w) ≤ (N * (w_lb + 1)) * (c.m * c.w) := by
    calc (2 * D * w_lb) * (c.m * c.w)
        = (2 * c.m * c.w) * D * w_lb := by ring
      _ = (σ 1 c.m * (c.w + 1)) * D * w_lb := by rw [← c.heq]
      _ = (σ 1 c.m * D) * ((c.w + 1) * w_lb) := by ring
      _ ≤ (N * c.m) * (c.w * (w_lb + 1)) := Nat.mul_le_mul hND hw_cross
      _ = (N * (w_lb + 1)) * (c.m * c.w) := by ring
  have hmw_pos : 0 < c.m * c.w := Nat.mul_pos c.m_pos c.w_pos
  have hle : 2 * D * w_lb ≤ N * (w_lb + 1) := Nat.le_of_mul_le_mul_right hmul hmw_pos
  omega

/-- General list-plus-list upper-bound contradiction on `c.m.primeFactors`. -/
lemma Ctx.false_of_ub_list (c : Ctx) (ks qs : List ℕ) (w_lb : ℕ)
    (hnd : ks.Nodup)
    (hks : ∀ p ∈ ks, p ∈ c.m.primeFactors)
    (hcard : c.m.primeFactors.card ≤ ks.length + qs.length)
    (hdom : ∀ p ∈ c.m.primeFactors, p ∉ ks → p ∈ qs ∨ ∀ u ∈ qs, u ≤ p)
    (hw : w_lb ≤ c.w)
    (hlt : (listNum ks * listNum qs) * (w_lb + 1) < 2 * (listDen ks * listDen qs) * w_lb) :
    False := by
  let K := ks.toFinset
  have hK : K ⊆ c.m.primeFactors := fun p hp => hks p (List.mem_toFinset.mp hp)
  let R := c.m.primeFactors \ K
  have hR_card : R.card ≤ qs.length := by
    have hsum : R.card + K.card = c.m.primeFactors.card :=
      Finset.card_sdiff_add_card_eq_card hK
    have hK_card : K.card = ks.length := list_toFinset_card_of_nodup hnd
    omega
  have hR_dom : Dom qs R := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpm, hpK⟩
    have hp_not_ks : p ∉ ks := fun h => hpK (List.mem_toFinset.mpr h)
    exact hdom p hpm hp_not_ks
  have hR := prod_ab_le_list qs R hR_card hR_dom
  have hK_self : setNum K * setDen K ≤ listNum ks * listDen ks := by
    rw [setNum_toFinset_of_nodup hnd, setDen_toFinset_of_nodup hnd]
  have hK_self' : setNum K * listDen ks ≤ listNum ks * setDen K := by
    rw [setNum_toFinset_of_nodup hnd, setDen_toFinset_of_nodup hnd]
  have hcomb := mul_cross_le hK_self' hR
  have hm_split : setDen K * setDen R = c.m := by
    rw [mul_comm, c.m_eq_prod]
    exact Finset.prod_sdiff hK
  have hsig_split : setNum K * setNum R = σ 1 c.m := by
    rw [mul_comm, c.sigma_m_eq_prod]
    exact Finset.prod_sdiff hK
  rw [hm_split, hsig_split] at hcomb
  exact c.false_of_sigma_bound hcomb hw hlt

/-! ### Concrete Abundant Subsets (`LB >= 2`) -/

lemma Ctx.not_mem_3_5_7 (c : Ctx)
    (h3 : 3 ∈ c.m.primeFactors) (h5 : 5 ∈ c.m.primeFactors) (h7 : 7 ∈ c.m.primeFactors) :
    False := by
  refine c.not_subset_of_two_mul_list_le [3, 5, 7] (by decide) ?_ (by norm_num [listDen, listNum])
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

lemma Ctx.not_mem_3_5_13_19 (c : Ctx)
    (h3 : 3 ∈ c.m.primeFactors) (h5 : 5 ∈ c.m.primeFactors)
    (h13 : 13 ∈ c.m.primeFactors) (h19 : 19 ∈ c.m.primeFactors) :
    False := by
  refine c.not_subset_of_two_mul_list_le [3, 5, 13, 19] (by decide) ?_
    (by norm_num [listDen, listNum])
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

lemma Ctx.not_mem_3_5_13_31 (c : Ctx)
    (h3 : 3 ∈ c.m.primeFactors) (h5 : 5 ∈ c.m.primeFactors)
    (h13 : 13 ∈ c.m.primeFactors) (h31 : 31 ∈ c.m.primeFactors) :
    False := by
  refine c.not_subset_of_two_mul_list_le [3, 5, 13, 31] (by decide) ?_
    (by norm_num [listDen, listNum])
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

/-! ### Small Prime Classification Helpers for `Dom` -/

lemma odd_prime_cases_lt_19 {p : ℕ} (hp : p.Prime) (hgt : 2 < p) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ 19 ≤ p := by
  by_cases h19 : 19 ≤ p
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h19)))))
  · have hnot2 : ¬ 2 ∣ p := by
      intro h2
      rcases (Nat.dvd_prime hp).mp h2 with h | h <;> omega
    have hcases :
        p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 13 ∨ p = 15 ∨ p = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact False.elim ((by decide : ¬ Nat.Prime 9) hp)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact False.elim ((by decide : ¬ Nat.Prime 15) hp)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

lemma prime_mod3_eq_one_cases {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ 37 ≤ p := by
  by_cases h37 : 37 ≤ p
  · exact Or.inr (Or.inr (Or.inr (Or.inr h37)))
  · have h2 : 2 ≤ p := hp.two_le
    have hcases :
        p = 4 ∨ p = 7 ∨ p = 10 ∨ p = 13 ∨ p = 16 ∨ p = 19 ∨
        p = 22 ∨ p = 25 ∨ p = 28 ∨ p = 31 ∨ p = 34 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
    · exact Or.inl rfl
    · exact False.elim ((by decide : ¬ Nat.Prime 10) hp)
    · exact Or.inr (Or.inl rfl)
    · exact False.elim ((by decide : ¬ Nat.Prime 16) hp)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact False.elim ((by decide : ¬ Nat.Prime 22) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 25) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 28) hp)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact False.elim ((by decide : ¬ Nat.Prime 34) hp)

lemma odd_prime_mod3_eq_two_cases {p : ℕ} (hp : p.Prime) (hgt : 2 < p) (hmod : p % 3 = 2) :
    p = 5 ∨ p = 11 ∨ 17 ≤ p := by
  by_cases h17 : 17 ≤ p
  · exact Or.inr (Or.inr h17)
  · have hcases : p = 5 ∨ p = 8 ∨ p = 11 ∨ p = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim ((by decide : ¬ Nat.Prime 8) hp)
    · exact Or.inr (Or.inl rfl)
    · exact False.elim ((by decide : ¬ Nat.Prime 14) hp)

end DescartesNumber.Internal
