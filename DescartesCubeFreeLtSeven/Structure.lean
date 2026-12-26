module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Structural Properties of Cube-Free Descartes Factorizations

Given a cube-free Descartes factorization `(m, w)` with `< 7` distinct prime factors:
* `m` and `w` are odd and positive, with `9 ≤ w`.
* `σ 1 m` is odd, forcing every prime factor `p ∈ m.primeFactors` to appear with exponent `2`
  (`m = ∏ p ∈ m.primeFactors, p ^ 2` and `σ 1 m = ∏ p ∈ m.primeFactors, (p ^ 2 + p + 1)`).
* `w ∣ σ 1 m`, `Disjoint m.primeFactors w.primeFactors`, and
  `m.primeFactors.card + w.primeFactors.card ≤ 6`.
-/

namespace DescartesNumber.Internal

open Finset
open scoped ArithmeticFunction.sigma

/-- Bundled hypotheses for a cube-free Descartes factorization `(m, w)` with `< 7` prime factors. -/
structure Ctx where
  m : ℕ
  w : ℕ
  hw_gt : 1 < w
  hw_np : ¬ w.Prime
  hodd : Odd (m * w)
  hcop : Nat.Coprime m w
  heq : σ 1 m * (w + 1) = 2 * m * w
  hcf : ∀ x : ℕ, x ^ 3 ∣ m * w → IsUnit x
  hcard : (m * w).primeFactors.card < 7

namespace Ctx

lemma m_odd (c : Ctx) : Odd c.m :=
  Nat.Odd.of_mul_left c.hodd

lemma w_odd (c : Ctx) : Odd c.w :=
  Nat.Odd.of_mul_right c.hodd

lemma m_ne_zero (c : Ctx) : c.m ≠ 0 := by
  intro hm
  have hodd := c.m_odd
  rw [hm] at hodd
  rcases hodd with ⟨k, hk⟩
  omega

lemma w_ne_zero (c : Ctx) : c.w ≠ 0 := by
  have h := c.hw_gt
  omega

lemma m_pos (c : Ctx) : 0 < c.m :=
  Nat.pos_of_ne_zero c.m_ne_zero

lemma w_pos (c : Ctx) : 0 < c.w :=
  Nat.pos_of_ne_zero c.w_ne_zero

lemma nine_le_w (c : Ctx) : 9 ≤ c.w := by
  by_contra hlt
  have hmod : c.w % 2 = 1 := Nat.odd_iff.mp c.w_odd
  have hgt : 1 < c.w := c.hw_gt
  have hcases : c.w = 3 ∨ c.w = 5 ∨ c.w = 7 := by omega
  rcases hcases with h | h | h
  · exact c.hw_np (by rw [h]; decide)
  · exact c.hw_np (by rw [h]; decide)
  · exact c.hw_np (by rw [h]; decide)

lemma prime_gt_two_of_mem_m (c : Ctx) {p : ℕ} (hp : p ∈ c.m.primeFactors) : 2 < p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ c.m := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    rintro rfl
    exact c.m_odd.not_two_dvd_nat hdvd
  have hge : 2 ≤ p := hpr.two_le
  omega

lemma prime_gt_two_of_mem_w (c : Ctx) {p : ℕ} (hp : p ∈ c.w.primeFactors) : 2 < p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ c.w := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    rintro rfl
    exact c.w_odd.not_two_dvd_nat hdvd
  have hge : 2 ≤ p := hpr.two_le
  omega

lemma m_not_cube_dvd (c : Ctx) {p : ℕ} (hp : p.Prime) : ¬ p ^ 3 ∣ c.m := by
  intro hdvd
  have hu : IsUnit p := c.hcf p (dvd_mul_of_dvd_left hdvd c.w)
  exact hp.ne_one (Nat.isUnit_iff.mp hu)

lemma sigma_m_odd (c : Ctx) : Odd (σ 1 c.m) := by
  rw [Nat.odd_iff]
  by_contra hnot
  have hev_sig : 2 ∣ σ 1 c.m := by omega
  have hw1 : 2 ∣ c.w + 1 := by
    have hmod := Nat.odd_iff.mp c.w_odd
    omega
  rcases hev_sig with ⟨a, ha⟩
  rcases hw1 with ⟨b, hb⟩
  have h4 : 2 * (c.m * c.w) = 2 * (2 * (a * b)) := by
    calc 2 * (c.m * c.w) = 2 * c.m * c.w := by ring
      _ = σ 1 c.m * (c.w + 1) := c.heq.symm
      _ = (2 * a) * (2 * b) := by rw [ha, hb]
      _ = 2 * (2 * (a * b)) := by ring
  have hmul : 2 ∣ c.m * c.w := ⟨a * b, by omega⟩
  exact c.hodd.not_two_dvd_nat hmul

lemma factorization_m_eq_two (c : Ctx) {p : ℕ} (hp : p ∈ c.m.primeFactors) :
    c.m.factorization p = 2 := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ c.m := Nat.dvd_of_mem_primeFactors hp
  have hge1 : 1 ≤ c.m.factorization p :=
    (hpr.dvd_iff_one_le_factorization c.m_ne_zero).mp hdvd
  have hlt3 : ¬ 3 ≤ c.m.factorization p := by
    intro h3
    exact c.m_not_cube_dvd hpr ((hpr.pow_dvd_iff_le_factorization c.m_ne_zero).mpr h3)
  have h12 : c.m.factorization p = 1 ∨ c.m.factorization p = 2 := by omega
  rcases h12 with h1 | h2
  · exfalso
    have hsig :=
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) c.m_ne_zero
    have hterm_dvd :
        (∑ i ∈ Finset.range (c.m.factorization p + 1), p ^ (i * 1)) ∣ σ 1 c.m := by
      rw [hsig]
      exact ⟨∏ q ∈ c.m.primeFactors.erase p,
        ∑ i ∈ Finset.range (c.m.factorization q + 1), q ^ (i * 1),
        (Finset.mul_prod_erase c.m.primeFactors _ hp).symm⟩
    rw [h1] at hterm_dvd
    have hsum : (∑ i ∈ Finset.range 2, p ^ (i * 1)) = 1 + p := by
      calc (∑ i ∈ Finset.range 2, p ^ (i * 1))
          = p ^ (0 * 1) + p ^ (1 * 1) := by simp [Finset.sum_range_succ]
        _ = 1 + p := by ring
    rw [hsum] at hterm_dvd
    have hp_gt2 : 2 < p := c.prime_gt_two_of_mem_m hp
    have hp_not2 : ¬ 2 ∣ p := by
      intro h2p
      rcases (Nat.dvd_prime hpr).mp h2p with h | h <;> omega
    have hev : 2 ∣ 1 + p := by omega
    exact c.sigma_m_odd.not_two_dvd_nat (dvd_trans hev hterm_dvd)
  · exact h2

lemma m_eq_prod (c : Ctx) : c.m = ∏ p ∈ c.m.primeFactors, p ^ 2 := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization c.m_ne_zero]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [c.factorization_m_eq_two hp]

lemma sigma_m_eq_prod (c : Ctx) : σ 1 c.m = ∏ p ∈ c.m.primeFactors, (p ^ 2 + p + 1) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul c.m_ne_zero]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [c.factorization_m_eq_two hp]
  calc (∑ i ∈ Finset.range 3, p ^ (i * 1))
      = p ^ (0 * 1) + p ^ (1 * 1) + p ^ (2 * 1) := by simp [Finset.sum_range_succ]
    _ = p ^ 2 + p + 1 := by ring

lemma w_dvd_sigma_m (c : Ctx) : c.w ∣ σ 1 c.m := by
  have hcop_w : Nat.Coprime c.w (c.w + 1) :=
    Nat.coprime_self_add_right.mpr ((Nat.coprime_one_right_iff c.w).mpr trivial)
  have hdvd : c.w ∣ σ 1 c.m * (c.w + 1) := by
    rw [c.heq]
    exact ⟨2 * c.m, by ring⟩
  exact hcop_w.dvd_of_dvd_mul_right hdvd

lemma disjoint_primeFactors (c : Ctx) : Disjoint c.m.primeFactors c.w.primeFactors :=
  c.hcop.disjoint_primeFactors

lemma not_mem_w_of_mem_m (c : Ctx) {p : ℕ} (hp : p ∈ c.m.primeFactors) :
    p ∉ c.w.primeFactors :=
  Finset.disjoint_left.mp c.disjoint_primeFactors hp

lemma not_mem_m_of_mem_w (c : Ctx) {p : ℕ} (hp : p ∈ c.w.primeFactors) :
    p ∉ c.m.primeFactors :=
  Finset.disjoint_right.mp c.disjoint_primeFactors hp

lemma card_add_card_le_six (c : Ctx) :
    c.m.primeFactors.card + c.w.primeFactors.card ≤ 6 := by
  have hunion : (c.m * c.w).primeFactors = c.m.primeFactors ∪ c.w.primeFactors :=
    c.hcop.primeFactors_mul
  have hlt : (c.m.primeFactors ∪ c.w.primeFactors).card < 7 := by
    rw [← hunion]
    exact c.hcard
  rw [Finset.card_union_of_disjoint c.disjoint_primeFactors] at hlt
  omega

lemma card_w_pos (c : Ctx) : 1 ≤ c.w.primeFactors.card := by
  have hne : c.w ≠ 1 := by
    have h := c.hw_gt
    omega
  have hpr : c.w.minFac.Prime := Nat.minFac_prime hne
  have hmem : c.w.minFac ∈ c.w.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpr, Nat.minFac_dvd c.w, c.w_ne_zero⟩
  exact Finset.card_pos.mpr ⟨c.w.minFac, hmem⟩

lemma card_m_le_five (c : Ctx) : c.m.primeFactors.card ≤ 5 := by
  have h1 := c.card_add_card_le_six
  have h2 := c.card_w_pos
  omega

lemma card_m_le_four_of_two_mem_w (c : Ctx) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ c.w.primeFactors) (hq₂ : q₂ ∈ c.w.primeFactors) (hne : q₁ ≠ q₂) :
    c.m.primeFactors.card ≤ 4 := by
  have hsub : ({q₁, q₂} : Finset ℕ) ⊆ c.w.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : 2 ≤ c.w.primeFactors.card := by
    have hc : ({q₁, q₂} : Finset ℕ).card = 2 := Finset.card_pair hne
    rw [← hc]
    exact Finset.card_le_card hsub
  have hsum := c.card_add_card_le_six
  omega

lemma w_ge_of_mem_w (c : Ctx) {q : ℕ} (hq : q ∈ c.w.primeFactors) : q ≤ c.w :=
  Nat.le_of_dvd c.w_pos (Nat.dvd_of_mem_primeFactors hq)

lemma w_ge_mul_of_two_mem_w (c : Ctx) {q₁ q₂ : ℕ}
    (hq₁ : q₁ ∈ c.w.primeFactors) (hq₂ : q₂ ∈ c.w.primeFactors) (hne : q₁ ≠ q₂) :
    q₁ * q₂ ≤ c.w := by
  have hp₁ : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
  have hp₂ : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂
  have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hdvd : q₁ * q₂ ∣ c.w :=
    hcop_q.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hq₁) (Nat.dvd_of_mem_primeFactors hq₂)
  exact Nat.le_of_dvd c.w_pos hdvd

lemma sq_add_dvd_sigma_m (c : Ctx) {p : ℕ} (hp : p ∈ c.m.primeFactors) :
    p ^ 2 + p + 1 ∣ σ 1 c.m := by
  rw [c.sigma_m_eq_prod]
  exact ⟨∏ q ∈ c.m.primeFactors.erase p, (q ^ 2 + q + 1),
    (Finset.mul_prod_erase c.m.primeFactors _ hp).symm⟩

lemma mem_m_or_w_of_prime_dvd_sq_add (c : Ctx) {p q : ℕ}
    (hp : p ∈ c.m.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ p ^ 2 + p + 1) :
    q ∈ c.m.primeFactors ∨ q ∈ c.w.primeFactors := by
  have hsig : q ∣ σ 1 c.m := dvd_trans hdvd (c.sq_add_dvd_sigma_m hp)
  have hprod : q ∣ 2 * (c.m * c.w) := by
    have h1 : q ∣ σ 1 c.m * (c.w + 1) := dvd_mul_of_dvd_left hsig (c.w + 1)
    rw [c.heq, mul_assoc] at h1
    exact h1
  rcases hq.dvd_mul.mp hprod with hq_two | hq_mw
  · exfalso
    rcases (Nat.dvd_prime Nat.prime_two).mp hq_two with h1 | h2
    · exact hq.ne_one h1
    · exact hq2 h2
  · rcases hq.dvd_mul.mp hq_mw with hqm | hqw
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hq, hqm, c.m_ne_zero⟩)
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hq, hqw, c.w_ne_zero⟩)

end Ctx

end DescartesNumber.Internal
