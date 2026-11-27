module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Positivity

public section

namespace Shevelev

/-- The signed Euler numbers, starting `1, 0, -1, 0, 5, 0, -61`. -/
def secant (m : ℕ) : ℤ :=
  if m % 2 = 1 then 0
  else if m = 0 then 1
  else -∑ i : Fin m, (m.choose i.val : ℤ) * secant i.val
termination_by m
decreasing_by exact Fin.isLt _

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
