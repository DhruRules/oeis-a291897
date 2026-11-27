module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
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

/-- Cube divisibility for A291897 is equivalent to divisibility of the preceding signed Euler number. -/
theorem Shevelev.cube_dvd_numerator_iff (n : ℕ) (hn : 0 < n) :
    (2 * (n : ℤ) - 1) ^ 3 ∣ (eulerValue (2 * n - 1) n).num ↔
      2 * (n : ℤ) - 1 ∣ secant (2 * n - 2) := by
  sorry

/-- Carlitz (1954), Theorem 1. At positive even indices divisible by the totient of
an odd prime power, the signed Euler number is 0 or 2 modulo that prime power. -/
theorem Shevelev.carlitz_prime_power (p e r : ℕ) (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) (hr : 0 < r) (hdiv : p ^ (e - 1) * (p - 1) ∣ 2 * r) :
    secant (2 * r) ≡ (if p % 4 = 1 then 0 else 2) [ZMOD (p : ℤ) ^ e] := by
  sorry

/-- The odd primes giving cube divisibility in OEIS A292911 are exactly the primes 1 modulo 4. -/
theorem Shevelev.prime_cube_iff (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (p : ℤ) ^ 3 ∣ (eulerValue p ((p + 1) / 2)).num ↔ p % 4 = 1 := by
  sorry
