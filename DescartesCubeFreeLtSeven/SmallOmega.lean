module

public import DescartesCubeFreeLtSeven.Abundancy
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Divisibility by 3, Mod-3 Valuation Structure, and Small-`ω` Elimination

We establish the core mod-3 structural theorems of Banks–Güloğlu–Nevans–Saidak (2008):
1. `3 ∈ c.m.primeFactors` (so `3 ^ 2 ∥ c.m` and `¬ 3 ∣ c.w`).
2. Every prime divisor `q` of `p ^ 2 + p + 1` satisfies `q = 3` or `q % 3 = 1`.
3. Every prime factor of `c.w` is `≡ 1 (mod 3)`, hence `c.w % 3 = 1` and `¬ 3 ∣ c.w + 1`.
4. Comparing 3-adic valuations in `σ 1 c.m * (c.w + 1) = 2 * c.m * c.w` forces `c.m.primeFactors`
   to contain **exact** count `2` of primes `p ≡ 1 (mod 3)` (hence `#c.m.primeFactors ≥ 3`,
   immediately ruling out `ω(n) ≤ 3`, and decomposing `c.m.primeFactors` into `{3} ⊔ S₁ ⊔ S₂`).
-/

namespace DescartesNumber.Internal

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Step 1: `3 ∈ c.m.primeFactors` -/

lemma Ctx.three_mem_m (c : Ctx) : 3 ∈ c.m.primeFactors := by
  by_contra hnot3
  by_cases h5 : 5 ∈ c.m.primeFactors
  · have h31_or : 31 ∈ c.m.primeFactors ∨ 31 ∈ c.w.primeFactors :=
      c.mem_m_or_w_of_prime_dvd_sq_add h5 (by decide) (by decide) (by decide)
    rcases h31_or with h31m | h31w
    · refine c.false_of_ub_list [5, 31] [7, 11, 13] 9 (by decide) ?_ ?_ ?_ c.nine_le_w
        (by norm_num [listNum, listDen])
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> assumption
      · have hle5 := c.card_m_le_five
        simpa using hle5
      · intro p hpm hp_not
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
        have hgt : 2 < p := c.prime_gt_two_of_mem_m hpm
        have hne3 : p ≠ 3 := fun h => hnot3 (h ▸ hpm)
        have hne5 : p ≠ 5 := fun h => hp_not (by simp [h])
        rcases odd_prime_cases_lt_19 hpr hgt with rfl | rfl | rfl | rfl | rfl | rfl | h19
        · exact False.elim (hne3 rfl)
        · exact False.elim (hne5 rfl)
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inr (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> omega)
        · exact Or.inr (by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> omega)
    · refine c.false_of_ub_list [5] [7, 11, 13, 17] 31 (by decide) ?_ ?_ ?_
        (c.w_ge_of_mem_w h31w) (by norm_num [listNum, listDen])
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact h5
      · have hle5 := c.card_m_le_five
        simpa using hle5
      · intro p hpm hp_not
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
        have hgt : 2 < p := c.prime_gt_two_of_mem_m hpm
        have hne3 : p ≠ 3 := fun h => hnot3 (h ▸ hpm)
        have hne5 : p ≠ 5 := fun h => hp_not (by simp [h])
        rcases odd_prime_cases_lt_19 hpr hgt with rfl | rfl | rfl | rfl | rfl | rfl | h19
        · exact False.elim (hne3 rfl)
        · exact False.elim (hne5 rfl)
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inr (by
            intro u hu
            simp at hu
            rcases hu with rfl | rfl | rfl | rfl <;> omega)
  · refine c.false_of_ub_list [] [7, 11, 13, 17, 19] 9 (by decide) (by simp) ?_ ?_ c.nine_le_w
      (by norm_num [listNum, listDen])
    · have hle5 := c.card_m_le_five
      simpa using hle5
    · intro p hpm _
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hgt : 2 < p := c.prime_gt_two_of_mem_m hpm
      have hne3 : p ≠ 3 := fun h => hnot3 (h ▸ hpm)
      have hne5 : p ≠ 5 := fun h => h5 (h ▸ hpm)
      rcases odd_prime_cases_lt_19 hpr hgt with rfl | rfl | rfl | rfl | rfl | rfl | h19
      · exact False.elim (hne3 rfl)
      · exact False.elim (hne5 rfl)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr (by
          intro u hu
          simp at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega)

lemma Ctx.three_not_mem_w (c : Ctx) : 3 ∉ c.w.primeFactors :=
  c.not_mem_w_of_mem_m c.three_mem_m

lemma Ctx.not_three_dvd_w (c : Ctx) : ¬ 3 ∣ c.w := by
  intro hd
  exact c.three_not_mem_w (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, c.w_ne_zero⟩)

/-! ### Step 2: Prime Divisors of `p ^ 2 + p + 1` and 3-adic Valuation -/

/-- Every prime divisor `q` of `p ^ 2 + p + 1` satisfies `q = 3` or `q ≡ 1 (mod 3)`. -/
lemma prime_dvd_sq_add_self_add_one {p q : ℕ} (hq : q.Prime) (hdvd : q ∣ p ^ 2 + p + 1) :
    q = 3 ∨ q % 3 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := (p : ZMod q)
  have hcast0 : ((p ^ 2 + p + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (p ^ 2 + p + 1) q).mpr hdvd
  have hx0 : x ^ 2 + x + 1 = 0 := by
    simpa [x] using hcast0
  have hx3 : x ^ 3 = 1 := by
    calc x ^ 3 = (x - 1) * (x ^ 2 + x + 1) + 1 := by ring
      _ = (x - 1) * 0 + 1 := by rw [hx0]
      _ = 1 := by ring
  have hne0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at hx3
    exact zero_ne_one hx3
  have hord3 : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
  rcases (Nat.dvd_prime Nat.prime_three).mp hord3 with h1 | h3
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
    rw [hx1] at hx0
    have h30 : ((3 : ℕ) : ZMod q) = 0 := by
      calc ((3 : ℕ) : ZMod q) = (1 : ZMod q) ^ 2 + 1 + 1 := by push_cast; ring
        _ = 0 := hx0
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
    rcases (Nat.dvd_prime Nat.prime_three).mp hq3 with hq1 | hq_eq
    · exact False.elim (hq.ne_one hq1)
    · exact Or.inl hq_eq
  · have hdvd_sub : 3 ∣ q - 1 := by
      rw [← h3]
      exact ZMod.orderOf_dvd_card_sub_one hne0
    have h2 : 2 ≤ q := hq.two_le
    rcases hdvd_sub with ⟨k, hk⟩
    exact Or.inr (by omega)

lemma prime_dvd_finset_prod {ι : Type*} {q : ℕ} (hq : q.Prime) :
    ∀ (s : Finset ι) (f : ι → ℕ), q ∣ ∏ x ∈ s, f x → ∃ x ∈ s, q ∣ f x := by
  intro s f
  induction s using Finset.cons_induction with
  | empty =>
    intro hd
    simp only [Finset.prod_empty] at hd
    exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
  | cons a t ha ih =>
    intro hd
    rw [Finset.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqt
    · exact ⟨a, Finset.mem_cons.mpr (Or.inl rfl), hqa⟩
    · rcases ih hqt with ⟨x, hxt, hqx⟩
      exact ⟨x, Finset.mem_cons.mpr (Or.inr hxt), hqx⟩

lemma Ctx.w_prime_mod3_eq_one (c : Ctx) {q : ℕ} (hqw : q ∈ c.w.primeFactors) :
    q % 3 = 1 := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqw
  have hq_sig : q ∣ ∏ p ∈ c.m.primeFactors, (p ^ 2 + p + 1) := by
    rw [← c.sigma_m_eq_prod]
    exact dvd_trans (Nat.dvd_of_mem_primeFactors hqw) c.w_dvd_sigma_m
  rcases prime_dvd_finset_prod hq c.m.primeFactors (fun p => p ^ 2 + p + 1) hq_sig
    with ⟨p, _, hdvd⟩
  rcases prime_dvd_sq_add_self_add_one hq hdvd with rfl | hmod
  · exact False.elim (c.three_not_mem_w hqw)
  · exact hmod

lemma mod3_eq_one_of_primeFactors :
    ∀ (n : ℕ), n ≠ 0 → (∀ q ∈ n.primeFactors, q % 3 = 1) → n % 3 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hpf
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · have hpr : n.minFac.Prime := Nat.minFac_prime hn1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn0⟩
      have hq1 : n.minFac % 3 = 1 := hpf n.minFac hmem
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by
        intro h0
        apply hn0
        rw [hk, h0, mul_zero]
      have hk_lt : k < n := by
        have h1k : 1 * k < n.minFac * k :=
          Nat.mul_lt_mul_of_pos_right hpr.one_lt (Nat.pos_of_ne_zero hk0)
        omega
      have hk_pf : ∀ r ∈ k.primeFactors, r % 3 = 1 := by
        intro r hr
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ n := by
          rw [hk]
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) n.minFac
        exact hpf r (Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd, hn0⟩)
      have hk1 : k % 3 = 1 := ih k hk_lt hk0 hk_pf
      rw [hk, Nat.mul_mod, hq1, hk1]

lemma Ctx.w_mod3_eq_one (c : Ctx) : c.w % 3 = 1 :=
  mod3_eq_one_of_primeFactors c.w c.w_ne_zero fun _ hq => c.w_prime_mod3_eq_one hq

lemma factorization_sq_add_three (p : ℕ) :
    (p ^ 2 + p + 1).factorization 3 = if p % 3 = 1 then 1 else 0 := by
  have hne : p ^ 2 + p + 1 ≠ 0 := by omega
  split_ifs with h1
  · have hmod9 : (p ^ 2 + p + 1) % 9 = 3 := by
      have hp9 : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
      rcases hp9 with h | h | h <;> simp [pow_two, Nat.add_mod, Nat.mul_mod, h]
    have hdvd3 : 3 ∣ p ^ 2 + p + 1 := by
      refine Nat.dvd_of_mod_eq_zero ?_
      omega
    have hnot9 : ¬ 3 ^ 2 ∣ p ^ 2 + p + 1 := by
      intro h9
      have hz : (p ^ 2 + p + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
      omega
    have hge1 : 1 ≤ (p ^ 2 + p + 1).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hne).mp hdvd3
    have hlt2 : ¬ 2 ≤ (p ^ 2 + p + 1).factorization 3 := by
      intro h2
      exact hnot9 ((Nat.prime_three.pow_dvd_iff_le_factorization hne).mpr h2)
    omega
  · have hnot3 : ¬ 3 ∣ p ^ 2 + p + 1 := by
      intro hd3
      have hz : (p ^ 2 + p + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd3
      have hp3 : p % 3 = 0 ∨ p % 3 = 2 := by omega
      have hmod3 : (p ^ 2 + p + 1) % 3 = 1 := by
        rcases hp3 with h | h <;> simp [pow_two, Nat.add_mod, Nat.mul_mod, h]
      omega
    exact Nat.factorization_eq_zero_of_not_dvd hnot3

/-! ### Step 3: Partition `c.m.primeFactors = insert 3 (S₁ ∪ S₂)` and `#S₁ = 2` -/

/-- Prime factors of `c.m` congruent to `1` modulo `3`. -/
def Ctx.S₁ (c : Ctx) : Finset ℕ :=
  c.m.primeFactors.filter (fun p => p % 3 = 1)

/-- Prime factors of `c.m` congruent to `2` modulo `3`. -/
def Ctx.S₂ (c : Ctx) : Finset ℕ :=
  c.m.primeFactors.filter (fun p => p % 3 = 2)

lemma Ctx.mem_S1 (c : Ctx) {p : ℕ} (hp : p ∈ c.m.primeFactors) (hmod : p % 3 = 1) :
    p ∈ c.S₁ :=
  Finset.mem_filter.mpr ⟨hp, hmod⟩

lemma Ctx.mem_S2 (c : Ctx) {p : ℕ} (hp : p ∈ c.m.primeFactors) (hmod : p % 3 = 2) :
    p ∈ c.S₂ :=
  Finset.mem_filter.mpr ⟨hp, hmod⟩

lemma Ctx.card_S1_eq_two (c : Ctx) : c.S₁.card = 2 := by
  have hsig_ne : σ 1 c.m ≠ 0 := (ArithmeticFunction.sigma_pos 1 c.m c.m_ne_zero).ne'
  have hw1_ne : c.w + 1 ≠ 0 := by omega
  have h2m_ne : 2 * c.m ≠ 0 := by
    have hm := c.m_pos
    omega
  have hlhs :
      (σ 1 c.m * (c.w + 1)).factorization 3 = c.S₁.card := by
    rw [Nat.factorization_mul hsig_ne hw1_ne, Finsupp.add_apply]
    have hw1_not3 : ¬ 3 ∣ c.w + 1 := by
      intro hd
      have hz : (c.w + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      have hw1 := c.w_mod3_eq_one
      omega
    have hw1_z : (c.w + 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hw1_not3
    rw [hw1_z, add_zero, c.sigma_m_eq_prod]
    rw [Nat.factorization_prod_apply (fun p _ => by omega)]
    have hsum :
        (∑ x ∈ c.m.primeFactors, (x ^ 2 + x + 1).factorization 3) =
        ∑ x ∈ c.m.primeFactors, if x % 3 = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => factorization_sq_add_three x
    rw [hsum]
    symm
    unfold Ctx.S₁
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hrhs : (2 * c.m * c.w).factorization 3 = 2 := by
    rw [Nat.factorization_mul h2m_ne c.w_ne_zero,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) c.m_ne_zero,
      Finsupp.add_apply, Finsupp.add_apply]
    have h2z : (2 : ℕ).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hmz : c.m.factorization 3 = 2 := c.factorization_m_eq_two c.three_mem_m
    have hwz : c.w.factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd c.not_three_dvd_w
    omega
  have heq3 : (σ 1 c.m * (c.w + 1)).factorization 3 = (2 * c.m * c.w).factorization 3 :=
    congrArg (fun x => x.factorization 3) c.heq
  omega

lemma Ctx.disjoint_S1_S2 (c : Ctx) : Disjoint c.S₁ c.S₂ := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 : p % 3 = 1 := (Finset.mem_filter.mp hp1).2
  have h2 : p % 3 = 2 := (Finset.mem_filter.mp hp2).2
  omega

lemma Ctx.three_not_mem_S1_union_S2 (c : Ctx) : 3 ∉ c.S₁ ∪ c.S₂ := by
  intro hm
  rcases Finset.mem_union.mp hm with h1 | h2
  · have hm1 := (Finset.mem_filter.mp h1).2
    omega
  · have hm2 := (Finset.mem_filter.mp h2).2
    omega

lemma Ctx.primeFactors_m_eq_insert (c : Ctx) :
    c.m.primeFactors = insert 3 (c.S₁ ∪ c.S₂) := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, Ctx.S₁, Ctx.S₂, Finset.mem_filter]
  constructor
  · intro hp
    by_cases h3 : p = 3
    · exact Or.inl h3
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hnot3 : ¬ 3 ∣ p := by
        intro hd
        rcases (Nat.dvd_prime hpr).mp hd with h | h
        · omega
        · exact h3 h.symm
      have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hmod with hm1 | hm2
      · exact Or.inr (Or.inl ⟨hp, hm1⟩)
      · exact Or.inr (Or.inr ⟨hp, hm2⟩)
  · rintro (rfl | ⟨hp, _⟩ | ⟨hp, _⟩)
    · exact c.three_mem_m
    · exact hp
    · exact hp

lemma Ctx.card_m_eq_three_add_card_S2 (c : Ctx) :
    c.m.primeFactors.card = 3 + c.S₂.card := by
  rw [c.primeFactors_m_eq_insert,
    Finset.card_insert_of_notMem c.three_not_mem_S1_union_S2,
    Finset.card_union_of_disjoint c.disjoint_S1_S2,
    c.card_S1_eq_two]
  omega

/-- Immediate small-`ω` corollary: `#c.m.primeFactors ≥ 3` and `#(c.m * c.w).primeFactors ≥ 4`. -/
lemma Ctx.three_le_card_m (c : Ctx) : 3 ≤ c.m.primeFactors.card := by
  have h := c.card_m_eq_three_add_card_S2
  omega

lemma Ctx.m_eq_nine_mul_S1_S2 (c : Ctx) :
    c.m = 9 * setDen c.S₁ * setDen c.S₂ := by
  rw [c.m_eq_prod, c.primeFactors_m_eq_insert,
    Finset.prod_insert c.three_not_mem_S1_union_S2,
    Finset.prod_union c.disjoint_S1_S2]
  change 3 ^ 2 * (setDen c.S₁ * setDen c.S₂) = 9 * setDen c.S₁ * setDen c.S₂
  ring

lemma Ctx.sigma_m_eq_thirteen_mul_S1_S2 (c : Ctx) :
    σ 1 c.m = 13 * setNum c.S₁ * setNum c.S₂ := by
  rw [c.sigma_m_eq_prod, c.primeFactors_m_eq_insert,
    Finset.prod_insert c.three_not_mem_S1_union_S2,
    Finset.prod_union c.disjoint_S1_S2]
  change (3 ^ 2 + 3 + 1) * (setNum c.S₁ * setNum c.S₂) = 13 * setNum c.S₁ * setNum c.S₂
  ring

/-- When two distinct primes `p₁, p₂ ∈ c.S₁` are already known, `c.S₁ = {p₁, p₂}`, so no third
prime `q ≡ 1 (mod 3)` can belong to `c.m.primeFactors`; if `q ∣ p ^ 2 + p + 1` for some
`p ∈ c.m.primeFactors`, then `q ∈ c.w.primeFactors` automatically. -/
lemma Ctx.not_mem_m_of_two_S1 (c : Ctx) {p₁ p₂ q : ℕ}
    (hp₁ : p₁ ∈ c.S₁) (hp₂ : p₂ ∈ c.S₁) (hne : p₁ ≠ p₂)
    (hq_mod : q % 3 = 1) (hne₁ : q ≠ p₁) (hne₂ : q ≠ p₂) :
    q ∉ c.m.primeFactors := by
  intro hqm
  have hqS1 : q ∈ c.S₁ := c.mem_S1 hqm hq_mod
  have hsub : ({p₁, p₂, q} : Finset ℕ) ⊆ c.S₁ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({p₁, p₂, q} : Finset ℕ).card = 3 := by
    have hnot1 : p₁ ∉ ({p₂, q} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne, hne₁.symm⟩
    have hnot2 : p₂ ∉ ({q} : Finset ℕ) := Finset.notMem_singleton.mpr hne₂.symm
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
  have hle : 3 ≤ c.S₁.card := by
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have heq2 := c.card_S1_eq_two
  omega

lemma Ctx.mem_w_of_two_S1 (c : Ctx) {p₁ p₂ p q : ℕ}
    (hp₁ : p₁ ∈ c.S₁) (hp₂ : p₂ ∈ c.S₁) (hne : p₁ ≠ p₂)
    (hp : p ∈ c.m.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ p ^ 2 + p + 1)
    (hq_mod : q % 3 = 1) (hne₁ : q ≠ p₁) (hne₂ : q ≠ p₂) :
    q ∈ c.w.primeFactors := by
  rcases c.mem_m_or_w_of_prime_dvd_sq_add hp hq hq2 hdvd with hqm | hqw
  · exact False.elim (c.not_mem_m_of_two_S1 hp₁ hp₂ hne hq_mod hne₁ hne₂ hqm)
  · exact hqw

/-- Master mod-3 split upper-bound contradiction on `(c.S₁, c.S₂)`. -/
lemma Ctx.false_of_ub_mod3 (c : Ctx)
    (ks₁ qs₁ ks₂ qs₂ : List ℕ) (w_lb : ℕ)
    (hnd₁ : ks₁.Nodup) (hnd₂ : ks₂.Nodup)
    (hks₁ : ∀ p ∈ ks₁, p ∈ c.S₁)
    (hks₂ : ∀ p ∈ ks₂, p ∈ c.S₂)
    (hcard₁ : 2 ≤ ks₁.length + qs₁.length)
    (hcard₂ : c.m.primeFactors.card ≤ 3 + ks₂.length + qs₂.length)
    (hdom₁ : ∀ p ∈ c.S₁, p ∉ ks₁ → p ∈ qs₁ ∨ ∀ u ∈ qs₁, u ≤ p)
    (hdom₂ : ∀ p ∈ c.S₂, p ∉ ks₂ → p ∈ qs₂ ∨ ∀ u ∈ qs₂, u ≤ p)
    (hw : w_lb ≤ c.w)
    (hlt :
      (13 * (listNum ks₁ * listNum qs₁) * (listNum ks₂ * listNum qs₂)) * (w_lb + 1) <
      2 * (9 * (listDen ks₁ * listDen qs₁) * (listDen ks₂ * listDen qs₂)) * w_lb) :
    False := by
  let K₁ := ks₁.toFinset
  let K₂ := ks₂.toFinset
  have hK₁ : K₁ ⊆ c.S₁ := fun p hp => hks₁ p (List.mem_toFinset.mp hp)
  have hK₂ : K₂ ⊆ c.S₂ := fun p hp => hks₂ p (List.mem_toFinset.mp hp)
  let R₁ := c.S₁ \ K₁
  let R₂ := c.S₂ \ K₂
  have hR₁_card : R₁.card ≤ qs₁.length := by
    have hsum : R₁.card + K₁.card = c.S₁.card := Finset.card_sdiff_add_card_eq_card hK₁
    have hKc : K₁.card = ks₁.length := list_toFinset_card_of_nodup hnd₁
    have hS1c := c.card_S1_eq_two
    omega
  have hR₂_card : R₂.card ≤ qs₂.length := by
    have hsum : R₂.card + K₂.card = c.S₂.card := Finset.card_sdiff_add_card_eq_card hK₂
    have hKc : K₂.card = ks₂.length := list_toFinset_card_of_nodup hnd₂
    have hmc := c.card_m_eq_three_add_card_S2
    omega
  have hR₁_dom : Dom qs₁ R₁ := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpK⟩
    exact hdom₁ p hpS fun h => hpK (List.mem_toFinset.mpr h)
  have hR₂_dom : Dom qs₂ R₂ := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpK⟩
    exact hdom₂ p hpS fun h => hpK (List.mem_toFinset.mpr h)
  have h1 : setNum c.S₁ * (listDen ks₁ * listDen qs₁) ≤
      (listNum ks₁ * listNum qs₁) * setDen c.S₁ := by
    have hR := prod_ab_le_list qs₁ R₁ hR₁_card hR₁_dom
    have hK : setNum K₁ * listDen ks₁ ≤ listNum ks₁ * setDen K₁ := by
      rw [setNum_toFinset_of_nodup hnd₁, setDen_toFinset_of_nodup hnd₁]
    have hc := mul_cross_le hK hR
    have hd : setDen K₁ * setDen R₁ = setDen c.S₁ := by
      rw [mul_comm]
      exact Finset.prod_sdiff hK₁
    have hn : setNum K₁ * setNum R₁ = setNum c.S₁ := by
      rw [mul_comm]
      exact Finset.prod_sdiff hK₁
    rw [hd, hn] at hc
    exact hc
  have h2 : setNum c.S₂ * (listDen ks₂ * listDen qs₂) ≤
      (listNum ks₂ * listNum qs₂) * setDen c.S₂ := by
    have hR := prod_ab_le_list qs₂ R₂ hR₂_card hR₂_dom
    have hK : setNum K₂ * listDen ks₂ ≤ listNum ks₂ * setDen K₂ := by
      rw [setNum_toFinset_of_nodup hnd₂, setDen_toFinset_of_nodup hnd₂]
    have hc := mul_cross_le hK hR
    have hd : setDen K₂ * setDen R₂ = setDen c.S₂ := by
      rw [mul_comm]
      exact Finset.prod_sdiff hK₂
    have hn : setNum K₂ * setNum R₂ = setNum c.S₂ := by
      rw [mul_comm]
      exact Finset.prod_sdiff hK₂
    rw [hd, hn] at hc
    exact hc
  have h12 := mul_cross_le h1 h2
  have h3_self : 13 * 9 ≤ 13 * 9 := le_rfl
  have h123 := mul_cross_le h3_self h12
  have hND :
      σ 1 c.m * (9 * (listDen ks₁ * listDen qs₁) * (listDen ks₂ * listDen qs₂)) ≤
      (13 * (listNum ks₁ * listNum qs₁) * (listNum ks₂ * listNum qs₂)) * c.m := by
    rw [c.sigma_m_eq_thirteen_mul_S1_S2, c.m_eq_nine_mul_S1_S2]
    calc (13 * setNum c.S₁ * setNum c.S₂) *
          (9 * (listDen ks₁ * listDen qs₁) * (listDen ks₂ * listDen qs₂))
        = (13 * (setNum c.S₁ * setNum c.S₂)) *
          (9 * ((listDen ks₁ * listDen qs₁) * (listDen ks₂ * listDen qs₂))) := by ring
      _ ≤ (13 * ((listNum ks₁ * listNum qs₁) * (listNum ks₂ * listNum qs₂))) *
          (9 * (setDen c.S₁ * setDen c.S₂)) := h123
      _ = (13 * (listNum ks₁ * listNum qs₁) * (listNum ks₂ * listNum qs₂)) *
          (9 * setDen c.S₁ * setDen c.S₂) := by ring
  exact c.false_of_sigma_bound hND hw hlt

end DescartesNumber.Internal
