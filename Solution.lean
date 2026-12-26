module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import DescartesCubeFreeLtSeven

@[expose] public section

/-!
# Uniqueness of Descartes's Number Among Cube-Free Integers with < 7 Prime Factors (BGNS 2008)

Restates every definition of `Challenge.lean` verbatim with identical public imports, and
proves `DescartesNumber.descartes_cubeFree_lt_seven_primeFactors_unique` via the internal
library `DescartesCubeFreeLtSeven`.
-/

/-- A natural number `n` is composite if `1 < n` and `n` is not prime. -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

/-- An element `r` of a monoid is `k`-powerfree if every `x` with `x ^ k ∣ r` is a unit. -/
def Powerfree {M : Type*} [Monoid M] (k : ℕ) (m : M) : Prop :=
  ∀ ⦃x : M⦄, x ^ k ∣ m → IsUnit x

namespace DescartesNumber

open scoped ArithmeticFunction.sigma

def descartesExample : ℕ := 198585576189

def IsDescartesFactorization (m w : ℕ) : Prop :=
  w.Composite ∧ Odd (m * w) ∧ Nat.Coprime m w ∧ σ 1 m * (w + 1) = 2 * m * w

def IsDescartesNumber (n : ℕ) : Prop :=
  ∃ m w : ℕ, n = m * w ∧ IsDescartesFactorization m w

theorem descartes_cubeFree_lt_seven_primeFactors_unique (n : ℕ)
    (hd : IsDescartesNumber n) (hcf : Powerfree 3 n) (hcard : n.primeFactors.card < 7) :
    n = descartesExample := by
  rcases hd with ⟨m, w, rfl, ⟨hw1, hwnp⟩, hodd, hcop, heq⟩
  exact Internal.descartes_cubeFree_lt_seven_primeFactors_unique
    (m * w) m w rfl hw1 hwnp hodd hcop heq (fun x hx => hcf (x := x) hx) hcard

end DescartesNumber
