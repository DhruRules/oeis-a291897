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
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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

/-! The arithmetic used in the centered expansion of the Euler polynomial. -/

namespace A291897Proof

/-- The coefficient of `X` in the centered expansion is a multiple of `m`.
    All higher powers of `X` give multiples of `m²` when evaluated at `m`. -/
theorem square_dvd_centered_sum (e : ℕ → ℤ) (m : ℕ) (hzero : e m = 0) :
    (m : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℤ) * e (m - j) * (m : ℤ) ^ j := by
  apply Finset.dvd_sum
  intro j _
  cases j with
  | zero => simp [hzero]
  | succ j =>
    cases j with
    | zero =>
      refine ⟨e (m - 1), ?_⟩
      change (m.choose 1 : ℤ) * e (m - 1) * (m : ℤ) ^ 1 = _
      simp only [Nat.choose_one_right, pow_one]
      ring
    | succ k =>
      refine ⟨(m.choose (k + 2) : ℤ) * e (m - (k + 2)) * (m : ℤ)^k, ?_⟩
      simp only [pow_succ]
      ring

/-- Reducing a dyadic rational preserves numerator divisibility by any power of an odd integer. -/
theorem power_dvd_reduced_num_iff (m a : ℤ) (hodd : Odd m) (k d : ℕ) :
    m ^ d ∣ (Rat.divInt a (2 ^ k)).num ↔ m ^ d ∣ a := by
  let q := Rat.divInt a (2 ^ k)
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have htwo : (2 : ℤ) ^ k ≠ 0 := by positivity
  have hcross : q.num * (2 : ℤ) ^ k = a * (q.den : ℤ) :=
    (Rat.divInt_eq_divInt_iff hden htwo).mp (Rat.num_divInt_den q)
  have hbase : IsCoprime m 2 := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨1, -t, by omega⟩
  refine ⟨fun h => h.trans (Rat.num_dvd a htwo), ?_⟩
  intro ha
  have hc : IsCoprime (m ^ d) ((2 : ℤ) ^ k) := hbase.pow
  apply hc.dvd_of_dvd_mul_right
  change m ^ d ∣ q.num * (2 : ℤ) ^ k
  rw [hcross]
  exact dvd_mul_of_dvd_left ha _

end A291897Proof

open Shevelev

/-- Shevelev's conjecture for OEIS A291897. The numerator is taken in lowest terms. -/
theorem Shevelev.square_dvd_numerator : ∀ n : ℕ, 0 < n → (2 * (n : ℤ) - 1)^2 ∣ (eulerValue (2*n-1) n).num := by
  intro n hn
  let m := 2 * n - 1
  have hm : (m : ℤ) = 2 * (n : ℤ) - 1 := by dsimp [m]; omega
  have hodd : Odd (m : ℤ) := ⟨(n : ℤ) - 1, by omega⟩
  have hp : m % 2 = 1 := by dsimp [m]; omega
  have hzero : secant m = 0 := by rw [secant, if_pos hp]
  change (2 * (n : ℤ) - 1) ^ 2 ∣
    (Rat.divInt (centeredEuler m (2 * (n : ℤ) - 1)) (2 ^ m)).num
  rw [← hm]
  exact (A291897Proof.power_dvd_reduced_num_iff (m : ℤ) _ hodd m 2).mpr
    (A291897Proof.square_dvd_centered_sum secant m hzero)

namespace A291897Proof

open Finset

/-- After the linear term is removed, the centered expansion at odd m is divisible by m³. -/
private theorem cube_remainder (m : ℕ) (hodd : m % 2 = 1) :
    (m : ℤ) ^ 3 ∣ centeredEuler m m - (m : ℤ) ^ 2 * secant (m - 1) := by
  let term (j : ℕ) := (m.choose j : ℤ) * secant (m - j) * (m : ℤ) ^ j
  let linear := (m : ℤ) ^ 2 * secant (m - 1)
  have h : (m : ℤ) ^ 3 ∣ ∑ j ∈ range (m + 1), (term j - if j = 1 then linear else 0) := by
    apply dvd_sum
    intro j hj
    have hj' := mem_range.mp hj
    match j with
    | 0 => simp [term, secant, hodd]
    | 1 => simp [term, linear, pow_two, mul_assoc, mul_comm]
    | 2 =>
      have : (m - 2) % 2 = 1 := by omega
      simp [term, secant, this]
    | k + 3 =>
      refine ⟨(m.choose (k+3) : ℤ) * secant (m-(k+3)) * (m : ℤ)^k, ?_⟩
      simp only [term, Nat.reduceEqDiff, if_false, sub_zero, pow_add]
      ring
  have h1 : 1 ∈ range (m + 1) := mem_range.mpr (by omega)
  simpa [sum_sub_distrib, h1, term, linear, centeredEuler] using h

end A291897Proof

/-- Cube divisibility for A291897 is equivalent to divisibility of the preceding signed Euler number. -/
theorem Shevelev.cube_dvd_numerator_iff (n : ℕ) (hn : 0 < n) :
    (2 * (n : ℤ) - 1) ^ 3 ∣ (eulerValue (2 * n - 1) n).num ↔
      2 * (n : ℤ) - 1 ∣ secant (2 * n - 2) := by
  let m := 2 * n - 1
  have hm : (m : ℤ) = 2 * (n : ℤ) - 1 := by dsimp [m]; omega
  have hodd : Odd (m : ℤ) := ⟨(n : ℤ) - 1, by omega⟩
  have hmod : m % 2 = 1 := by dsimp [m]; omega
  have hne : (m : ℤ) ≠ 0 := by omega
  change (2 * (n : ℤ) - 1) ^ 3 ∣ (Rat.divInt (centeredEuler m (2 * (n : ℤ) - 1)) (2 ^ m)).num ↔ _
  rw [← hm, A291897Proof.power_dvd_reduced_num_iff _ _ hodd, show 2*n-2 = m-1 by dsimp [m]; omega]
  have rem := A291897Proof.cube_remainder m hmod
  have step : (m : ℤ)^3 ∣ centeredEuler m m ↔ (m : ℤ)^3 ∣ (m : ℤ)^2 * secant (m-1) := by
    constructor
    · intro h
      simpa using dvd_sub h rem
    · intro h
      simpa using dvd_add rem h
  rw [step, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero 2 hne)]

namespace A291897Proof

open Finset

/-! An alternating sum over an odd residue system satisfies the signed Euler recurrence.
This gives a finite proof of the Euler-number identity in each residue ring. -/

private theorem paired_sum {R : Type*} [CommRing R] (f : ℕ → R) (r : ℕ) :
    ∑ j ∈ range (2*r+1), (1 + (-1 : R)^j) * f j =
      2 * ∑ i ∈ range (r+1), f (2*i) := by
  induction r with
  | zero => simp; ring
  | succ r ih =>
    rw [show 2*(r+1)+1 = (2*r+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ (r+1)]
    simp [pow_add, pow_mul, mul_add]
    ring

private theorem even_binomial {R : Type*} [CommRing R] (x : R) (r : ℕ) :
    2 * ∑ i ∈ range (r+1), ((2*r).choose (2*i) : R) * x^(2*i) =
      (x+1)^(2*r) + (x-1)^(2*r) := by
  rw [← paired_sum (fun j => ((2*r).choose j : R) * x^j) r,
    add_pow, sub_pow, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp [pow_add, pow_mul]
  ring

private theorem alternating_telescope {R : Type*} [CommRing R] (f : ℕ → R) (q : ℕ) :
    ∑ j ∈ range q, (-1 : R)^j * (f j + f (j+1)) = f 0 - (-1)^q * f q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih, pow_succ]; ring

private def moment (q k : ℕ) : ZMod q :=
  ∑ j ∈ range q, (-1 : ZMod q)^j * (2*(j : ZMod q)+1)^k

private theorem moment_relation (q r : ℕ) (hq : Odd q) (hr : 0 < r) :
    ∑ i ∈ range (r+1), ((2*r).choose (2*i) : ZMod q) * moment q (2*i) = 0 := by
  have hunit : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat)
  apply hunit.mul_right_inj.mp
  rw [mul_zero]
  calc
    _ = ∑ j ∈ range q, (-1 : ZMod q)^j *
        (2 * ∑ i ∈ range (r+1), ((2*r).choose (2*i) : ZMod q) * (2*(j : ZMod q)+1)^(2*i)) := by
      simp only [moment, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ j ∈ range q, (-1 : ZMod q)^j *
        ((2*(j : ZMod q))^(2*r) + (2*((j+1 : ℕ) : ZMod q))^(2*r)) := by
      apply sum_congr rfl
      intro j _
      rw [even_binomial]
      push_cast
      have h : 2*(j : ZMod q)+1+1 = 2*((j : ZMod q)+1) := by ring
      rw [h, add_sub_cancel_right, add_comm (_ ^ (2*r))]
    _ = 0 := by
      rw [alternating_telescope (fun j => (2*(j : ZMod q))^(2*r))]
      simp [show 2*r ≠ 0 by omega]

private theorem evenEuler_recurrence (r : ℕ) :
    evenEuler r = if r = 0 then 1 else
      -∑ i : Fin r, ((2*r).choose (2*i.val) : ℤ) * evenEuler i.val := by
  unfold evenEuler
  conv_lhs => rw [Nat.strongRecOn_eq]

private theorem moment_even (q : ℕ) (hq : Odd q) (r : ℕ) :
    (evenEuler r : ZMod q) = moment q (2*r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [evenEuler_recurrence]
    split_ifs with hr
    · subst r
      simp [moment, neg_one_geom_sum, Nat.not_even_iff_odd.mpr hq]
    · push_cast
      have rel := moment_relation q r hq (Nat.pos_of_ne_zero hr)
      rw [sum_range_succ] at rel
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at rel
      rw [← Fin.sum_univ_eq_sum_range] at rel
      calc
        _ = -∑ i : Fin r, ((2*r).choose (2*i.val) : ZMod q) * moment q (2*i.val) := by
          congr 1
          apply sum_congr rfl
          intro i _
          rw [ih i.val i.isLt]
        _ = _ := by linear_combination -rel

/-! Evaluate the alternating sum for a positive multiple of the prime-power totient. -/

private theorem power_mod_prime_power (p s k a : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hdiv : p^s * (p-1) ∣ k) :
    (a : ZMod (p^(s+1)))^k = if p ∣ a then 0 else 1 := by
  split_ifs with ha
  · have hle : s + 1 ≤ k := calc
      s + 1 ≤ p^s := Nat.lt_pow_self hp.one_lt
      _ ≤ p^s * (p-1) := Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega)
      _ ≤ k := Nat.le_of_dvd hk hdiv
    have hzero := (ZMod.natCast_eq_zero_iff (a^k) (p^(s+1))).mpr
      (pow_dvd_pow_of_dvd_of_le ha hle)
    simpa using hzero
  · have cop := (hp.coprime_iff_not_dvd.mpr ha).symm.pow_right (s+1)
    have hpow := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient cop)
    rw [Nat.totient_prime_pow_succ hp] at hpow
    push_cast at hpow
    obtain ⟨t, ht⟩ := hdiv
    rw [ht, pow_mul, hpow, one_pow]

/-- Among the p consecutive odd numbers 1,3,...,2p-1, only the middle one is divisible by p. -/
private theorem unique_middle (p i : ℕ) (hodd : Odd p) (hi : i < p) :
    p ∣ 2*i+1 ↔ i = p/2 := by
  have hpar := Nat.odd_iff.mp hodd
  constructor
  · rintro ⟨t, ht⟩
    have ht2 : t < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have ht1 : t = 1 := by
      rcases (show t = 0 ∨ t = 1 by omega) with h | h
      · simp [h] at ht
      · exact h
    rw [ht1, mul_one] at ht
    omega
  · rintro rfl
    rw [show 2*(p/2)+1 = p by omega]

private theorem one_block {R : Type*} [CommRing R] (p b : ℕ) (hodd : Odd p) :
    (∑ i ∈ range p, if p ∣ 2*(p*b+i)+1 then 0 else (-1 : R)^(p*b+i)) =
      (-1 : R)^b * (1-(-1 : R)^(p/2)) := by
  have hpar := Nat.odd_iff.mp hodd
  have hm : p/2 ∈ range p := mem_range.mpr (by omega)
  calc
    _ = (-1 : R)^b * ∑ i ∈ range p, ((-1 : R)^i -
        if i = p/2 then (-1 : R)^(p/2) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have htest : p ∣ 2*(p*b+i)+1 ↔ i = p/2 := by
        rw [show 2*(p*b+i)+1 = p*(2*b)+(2*i+1) by ring,
          Nat.dvd_add_right (dvd_mul_right p (2*b))]
        exact unique_middle p i hodd (mem_range.mp hi)
      simp only [htest, pow_add, pow_mul, hodd.neg_one_pow]
      split_ifs with h <;> simp_all
    _ = _ := by simp [sum_sub_distrib, neg_one_geom_sum, Nat.not_even_iff_odd.mpr hodd, hm]

private theorem signed_units {R : Type*} [CommRing R] (p t : ℕ) (hodd : Odd p) :
    (∑ j ∈ range (p*t), if p ∣ 2*j+1 then 0 else (-1 : R)^j) =
      (∑ b ∈ range t, (-1 : R)^b) * (1-(-1 : R)^(p/2)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, one_block p t hodd, sum_range_succ _ t, add_mul]

private theorem carlitz_residue (p s r : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hr : 0 < r) (hdiv : p^s * (p-1) ∣ 2*r) :
    (evenEuler r : ZMod (p^(s+1))) = if p % 4 = 1 then 0 else 2 := by
  let q := p^(s+1)
  have hsign : (1 - (-1 : ZMod q)^(p/2)) = if p % 4 = 1 then 0 else 2 := by
    have hpar := Nat.odd_iff.mp hodd
    split_ifs with h
    · have : Even (p/2) := Nat.even_iff.mpr (by omega)
      rw [this.neg_one_pow, sub_self]
    · have : Odd (p/2) := Nat.odd_iff.mpr (by omega)
      rw [this.neg_one_pow]; ring
  calc
    _ = moment q (2*r) := moment_even q hodd.pow r
    _ = ∑ j ∈ range q, if p ∣ 2*j+1 then 0 else (-1 : ZMod q)^j := by
      apply sum_congr rfl
      intro j _
      have h := power_mod_prime_power p s (2*r) (2*j+1) hp (by omega) hdiv
      push_cast at h
      change (-1 : ZMod (p^(s+1)))^j * (2*(j : ZMod (p^(s+1)))+1)^(2*r) = _
      rw [h]
      split_ifs <;> simp
    _ = 1 - (-1 : ZMod q)^(p/2) := by
      change (∑ j ∈ range (p^(s+1)), _) = _
      rw [pow_succ', signed_units p (p^s) hodd, neg_one_geom_sum,
        if_neg (Nat.not_even_iff_odd.mpr (show Odd (p^s) from hodd.pow)), one_mul]
    _ = _ := hsign

end A291897Proof

/-- Carlitz (1954), Theorem 1. At positive even indices divisible by the totient of
an odd prime power, the signed Euler number is 0 or 2 modulo that prime power. -/
theorem Shevelev.carlitz_prime_power (p e r : ℕ) (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) (hr : 0 < r) (hdiv : p ^ (e - 1) * (p - 1) ∣ 2 * r) :
    secant (2 * r) ≡ (if p % 4 = 1 then 0 else 2) [ZMOD (p : ℤ) ^ e] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show (p : ℤ)^(s+1) = ((p^(s+1) : ℕ) : ℤ) by norm_cast]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have h := A291897Proof.carlitz_residue p s r hp hodd hr hdiv
  simpa [secant, apply_ite] using h

/-- The odd primes giving cube divisibility in OEIS A292911 are exactly the primes 1 modulo 4. -/
theorem Shevelev.prime_cube_iff (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (p : ℤ) ^ 3 ∣ (eulerValue p ((p + 1) / 2)).num ↔ p % 4 = 1 := by
  have hpar := Nat.odd_iff.mp hodd
  have hp2 := hp.two_le
  have hk : 2*(p/2) = p-1 := by omega
  have cube := cube_dvd_numerator_iff ((p+1)/2) (by omega)
  rw [show 2*((p+1)/2)-1 = p by omega, show 2*((p+1)/2)-2 = p-1 by omega,
    show 2*(((p+1)/2 : ℕ) : ℤ)-1 = (p : ℤ) by omega] at cube
  rw [cube, ← Int.modEq_zero_iff_dvd]
  have c := carlitz_prime_power p 1 (p/2) hp hodd (by decide) (by omega) (by simp [hk])
  rw [hk, pow_one] at c
  by_cases h : p % 4 = 1
  · simpa [h] using c
  · rw [if_neg h] at c
    simp only [h, iff_false]
    intro hz
    have hd : (p : ℤ) ∣ 2 := Int.modEq_zero_iff_dvd.mp (c.symm.trans hz)
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
    omega

/-- Moses's composite example in A292911, proved from the three prime residues at index 1104. -/
example : (1105 : ℤ)^3 ∣ (eulerValue 1105 553).num := by
  have factor (p : ℕ) (hp : p.Prime) (ho : Odd p) (h4 : p % 4 = 1)
      (hd : p-1 ∣ 1104) : (p : ℤ) ∣ secant 1104 := by
    have h := Shevelev.carlitz_prime_power p 1 552 hp ho (by decide) (by decide) (by simpa using hd)
    exact Int.modEq_zero_iff_dvd.mp (by simpa [h4] using h)
  have h65 : IsCoprime (5 : ℤ) 13 := ⟨-5, 2, by decide⟩
  have h1105 : IsCoprime (65 : ℤ) 17 := ⟨-6, 23, by decide⟩
  apply (Shevelev.cube_dvd_numerator_iff 553 (by decide)).mpr
  exact h1105.mul_dvd (h65.mul_dvd
    (factor 5 (by decide) (by decide) (by decide) (by decide))
    (factor 13 (by decide) (by decide) (by decide) (by decide)))
    (factor 17 (by decide) (by decide) (by decide) (by decide))
