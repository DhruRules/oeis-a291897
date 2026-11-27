module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Shevelev

/-- Signed Euler number of even index `2*k`, from the product of cosh and sech. -/
def evenEuler (k : ℕ) : ℤ :=
  Nat.strongRecOn (motive := fun _ => ℤ) k fun r prev =>
    if r = 0 then 1
    else -∑ i : Fin r, ((2 * r).choose (2 * i.val) : ℤ) * prev i.val i.isLt

/-- The signed Euler numbers, starting `1, 0, -1, 0, 5, 0, -61`. -/
def secant (m : ℕ) : ℤ :=
  if m % 2 = 1 then 0 else evenEuler (m / 2)

/-- `centeredEuler m x` is `2^m * E_m((x+1)/2)` at integer `x`. -/
def centeredEuler (m : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * secant (m - j) * x ^ j

/-- The rational value of the Euler polynomial of degree `m` at `n`. -/
def eulerValue (m n : ℕ) : ℚ :=
  Rat.divInt (centeredEuler m (2 * (n : ℤ) - 1)) (2 ^ m)

end Shevelev

open Shevelev

/-- Shevelev's conjecture for OEIS A291897. The numerator is taken in lowest terms. -/
theorem Shevelev.square_dvd_numerator : ∀ n : ℕ, 0 < n → (2 * (n : ℤ) - 1)^2 ∣ (eulerValue (2*n-1) n).num := by
  sorry
