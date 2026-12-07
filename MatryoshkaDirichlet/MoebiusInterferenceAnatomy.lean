import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic

/-!
# Anatomy of Truncated Möbius-Defect Interference Coefficients `c_n(X)`

Formalizes four unconditional arithmetic structure theorems (`0 sorryAx`) governing the
Class-I interference coefficients
`moebiusDefect X n := - ∑_{d ∈ n.divisors, d ≤ X} μ(d)`
that arise in the inverse-hole zero detector `1 - ζ(s) M_X(s)`:

1. `moebiusDefect_eq_sum_gt`: High-divisor duality: for every `n ≥ 2` and `X : ℕ`,
   `- ∑_{d ∣ n, d ≤ X} μ(d) = ∑_{d ∣ n, X < d} μ(d)`.
2. `moebiusDefect_first_octave_eq_moebius`: On the entire first high-frequency octave
   `X < n ≤ 2 * X` (`1 ≤ X`), `moebiusDefect X n = μ(n)` identically (`0` on square-full
   integers and `(-1)^r` on squarefree `r`-almost primes).
3. `moebiusDefect_prime_gt`: On **every** prime `p > X` (`1 ≤ X`) up to infinity,
   `moebiusDefect X p = -1`.
4. `moebiusDefect_composite_large_prime_eq_zero`: Exact composite annihilation in `(X, X²]`:
   for **every** prime `q > X` and **every** cofactor `2 ≤ m ≤ X`,
   `moebiusDefect X (m * q) = 0` identically! Thus in `(X, X²]`, all non-smooth composite
   multiples of primes `> X` are completely extinguished, leaving only pure primes `p > X`
   and sparse `X`-smooth integers.
-/

namespace MoebiusInterferenceAnatomy

open Finset
open scoped BigOperators

/-- Truncated Möbius-defect coefficient `c_n(X) = - ∑_{d ∣ n, d ≤ X} μ(d)`. -/
def moebiusDefect (X n : ℕ) : ℤ :=
  - ∑ d ∈ n.divisors.filter (fun d => d ≤ X), ArithmeticFunction.moebius d

private lemma sum_divisors_moebius_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    Nat.sum_divisorsAntidiagonal
      (f := fun x y => ArithmeticFunction.moebius x *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
  have hsum :
      (∑ d ∈ n.divisors,
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d)) =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdLe : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    have hdivPos : 0 < n / d := Nat.div_pos hdLe hdPos
    simp [ArithmeticFunction.zeta_apply, hdivPos.ne']
  rw [hsum] at h
  have hne1 : n ≠ 1 := by omega
  simpa [hne1] using h

/-- High-divisor duality: for `n ≥ 2`, `- ∑_{d ∣ n, d ≤ X} μ(d) = ∑_{d ∣ n, X < d} μ(d)`. -/
theorem moebiusDefect_eq_sum_gt (X n : ℕ) (hn : 2 ≤ n) :
    moebiusDefect X n =
      ∑ d ∈ n.divisors.filter (fun d => X < d), ArithmeticFunction.moebius d := by
  unfold moebiusDefect
  have hTot := sum_divisors_moebius_eq_zero_of_two_le hn
  have hSplit := (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ X)
    (fun d => ArithmeticFunction.moebius d)).symm
  have hNotEq : n.divisors.filter (fun d => ¬ d ≤ X) = n.divisors.filter (fun d => X < d) := by
    ext d; simp [not_le]
  rw [hNotEq] at hSplit
  linarith

/-- On the entire first high-frequency dyadic octave `X < n ≤ 2 * X` (`1 ≤ X`), the
Möbius-defect coefficient equals the pure Möbius function `μ(n)`. -/
theorem moebiusDefect_first_octave_eq_moebius (X n : ℕ) (_hX : 1 ≤ X)
    (hLo : X < n) (hHi : n ≤ 2 * X) :
    moebiusDefect X n = ArithmeticFunction.moebius n := by
  have hn2 : 2 ≤ n := by omega
  rw [moebiusDefect_eq_sum_gt X n hn2]
  have hSingle : n.divisors.filter (fun d => X < d) = {n} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨k, hk⟩, hnNe⟩, hdGt⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk; exact (hnNe hk).elim
      · rcases eq_or_ne k 1 with rfl | hk1
        · omega
        · have hk2 : 2 ≤ k := by omega
          have hBig : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk2
          omega
    · rintro rfl
      exact ⟨⟨dvd_rfl, by omega⟩, hLo⟩
  rw [hSingle, Finset.sum_singleton]

/-- On every prime `p > X` (`1 ≤ X`), `moebiusDefect X p = -1`. -/
theorem moebiusDefect_prime_gt (X p : ℕ) (hX : 1 ≤ X) (hp : Nat.Prime p) (hGt : X < p) :
    moebiusDefect X p = -1 := by
  unfold moebiusDefect
  have hFilt : p.divisors.filter (fun d => d ≤ X) = {1} := by
    rw [hp.divisors]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hdLe⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hX⟩
  rw [hFilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]

/-- Exact annihilation of composite multiples of primes `q > X`: for every prime `q > X` and
every integer `2 ≤ m ≤ X`, `moebiusDefect X (m * q) = 0`. -/
theorem moebiusDefect_composite_large_prime_eq_zero (X m q : ℕ)
    (hm2 : 2 ≤ m) (hmX : m ≤ X) (hq : Nat.Prime q) (hqGt : X < q) :
    moebiusDefect X (m * q) = 0 := by
  unfold moebiusDefect
  have hmPos : 0 < m := by omega
  have hqPos : 0 < q := hq.pos
  have hmulNe : m * q ≠ 0 := Nat.mul_ne_zero hmPos.ne' hqPos.ne'
  have hEqDiv : (m * q).divisors.filter (fun d => d ≤ X) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdMul, _⟩, hdLeX⟩
      have hdPos : 0 < d := Nat.pos_of_dvd_of_pos hdMul (Nat.mul_pos hmPos hqPos)
      have hNotDvd : ¬ (q ∣ d) := by
        intro hqd
        have hqLeD : q ≤ d := Nat.le_of_dvd hdPos hqd
        omega
      have hCop : Nat.Coprime q d := hq.coprime_iff_not_dvd.mpr hNotDvd
      have hdDvdM : d ∣ m := hCop.symm.dvd_of_dvd_mul_right hdMul
      exact ⟨hdDvdM, hmPos.ne'⟩
    · rintro ⟨hdM, _⟩
      have hdLeM : d ≤ m := Nat.le_of_dvd hmPos hdM
      exact ⟨⟨dvd_mul_of_dvd_left hdM q, hmulNe⟩, hdLeM.trans hmX⟩
  rw [hEqDiv, sum_divisors_moebius_eq_zero_of_two_le hm2, neg_zero]

end MoebiusInterferenceAnatomy
