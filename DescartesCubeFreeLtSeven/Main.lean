module

public import DescartesCubeFreeLtSeven.BranchCases

@[expose] public section

/-!
# Main Uniqueness Theorem (Banks–Güloğlu–Nevans–Saidak 2008)

Assembles `Structure`, `Abundancy`, `SmallOmega`, and `BranchCases` to prove that
`198585576189 = 3^2 * 7^2 * 11^2 * 13^2 * 22021` is the unique cube-free Descartes number
with fewer than seven distinct prime factors.
-/

namespace DescartesNumber.Internal

open scoped ArithmeticFunction.sigma

theorem Ctx.mul_eq_descartesExample (c : Ctx) : c.m * c.w = 198585576189 := by
  rcases c.mem_m_or_w_of_prime_dvd_sq_add c.three_mem_m
    (by decide : Nat.Prime 13) (by decide) (by decide) with h13m | h13w
  · exact c.branch_13_in_m h13m
  · exact False.elim (c.branch_13_in_w h13w)

/-- Unpacked library entry point consumed by `Solution.lean`. -/
theorem descartes_cubeFree_lt_seven_primeFactors_unique (n m w : ℕ)
    (hn : n = m * w)
    (hw_gt : 1 < w) (hw_np : ¬ w.Prime)
    (hodd : Odd (m * w)) (hcop : Nat.Coprime m w)
    (heq : σ 1 m * (w + 1) = 2 * m * w)
    (hcf : ∀ x : ℕ, x ^ 3 ∣ n → IsUnit x)
    (hcard : n.primeFactors.card < 7) :
    n = 198585576189 := by
  subst hn
  let c : Ctx :=
    { m := m
      w := w
      hw_gt := hw_gt
      hw_np := hw_np
      hodd := hodd
      hcop := hcop
      heq := heq
      hcf := hcf
      hcard := hcard }
  exact c.mul_eq_descartesExample

end DescartesNumber.Internal
