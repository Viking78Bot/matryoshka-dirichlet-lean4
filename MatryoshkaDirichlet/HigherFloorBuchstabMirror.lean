import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.Complex.Basic

/-!
# Higher-Floor `X`-Rough Erasure & Complex-Mirror Separation on `(X², ∞)`

Eliminates "Remainder 3" (higher dyadic floors `n > X²`) in the anatomy of the truncated
Möbius-defect interference coefficients
`moebiusDefect X n := - ∑_{d ∈ n.divisors, d ≤ X} μ(d)` (`0 sorryAx`):

1. `moebiusDefect_mul_prime_gt`: Universal prime-erasure step: for **every** `m ≥ 1`
   (even when `m > X` or `q ∣ m`!) and **every** prime `q > X`,
   `moebiusDefect X (m * q) = moebiusDefect X m`.
2. `moebiusDefect_mul_rough`: Complete `X`-rough tail erasure across all floors `(X², ∞)`:
   if every prime factor of `R ≥ 1` exceeds `X` (`∀ p, p.Prime → p ∣ R → X < p`), then for
   every `m ≥ 1`, `moebiusDefect X (m * R) = moebiusDefect X m`.
3. `moebiusDefect_vanishes_on_medium_smooth_part`: Whenever the `X`-smooth part `m` lies in
   `2 ≤ m ≤ X`, `moebiusDefect X (m * R) = 0` for **every** `X`-rough cofactor `R ≥ 1`
   (`q`, `q₁ q₂`, `q₁ q₂ q₃`, ...) at **any** height up to `∞`.
4. `moebiusDefect_rough_eq_neg_one`: On every purely `X`-rough integer `R ≥ 1` (`1 ≤ X`),
   `moebiusDefect X R = -1`.
5. `complex_mirror_annihilates_rough_semiprimes`: Combining `moebiusDefect X` with the
   Liouville complex mirror `ι_Ω(n) = I ^ n.primeFactorsList.length`, the odd-parity mirror
   projector `1 - (ι_Ω n)²` doubles pure primes `p > X` (`-2`) while **identically
   annihilating (`0`)** every rough semiprime `q₁ * q₂` (`q₁, q₂ > X` prime) on `(X², X⁴]`.
-/

namespace HigherFloorBuchstabMirror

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

/-- Universal large-prime erasure: for **every** `m ≥ 1` and **every** prime `q > X`,
`moebiusDefect X (m * q) = moebiusDefect X m` (requiring neither `m ≤ X` nor `¬ q ∣ m`). -/
theorem moebiusDefect_mul_prime_gt (X m q : ℕ) (hm : 1 ≤ m)
    (hq : Nat.Prime q) (hqGt : X < q) :
    moebiusDefect X (m * q) = moebiusDefect X m := by
  unfold moebiusDefect
  congr 1
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hmPos : 0 < m := hm
    have hqPos : 0 < q := hq.pos
    have hmulNe : m * q ≠ 0 := Nat.mul_ne_zero hmPos.ne' hqPos.ne'
    constructor
    · rintro ⟨⟨hdMul, _⟩, hdLeX⟩
      have hdPos : 0 < d := Nat.pos_of_dvd_of_pos hdMul (Nat.mul_pos hmPos hqPos)
      have hNotDvd : ¬ (q ∣ d) := by
        intro hqd
        have hqLeD : q ≤ d := Nat.le_of_dvd hdPos hqd
        omega
      have hCop : Nat.Coprime q d := hq.coprime_iff_not_dvd.mpr hNotDvd
      exact ⟨⟨hCop.symm.dvd_of_dvd_mul_right hdMul, hmPos.ne'⟩, hdLeX⟩
    · rintro ⟨⟨hdM, _⟩, hdLeX⟩
      exact ⟨⟨dvd_mul_of_dvd_left hdM q, hmulNe⟩, hdLeX⟩
  · intro _ _; rfl

/-- Complete `X`-rough cofactor erasure across all scales: if `R ≥ 1` has all prime factors
strictly above `X`, then `moebiusDefect X (m * R) = moebiusDefect X m` for every `m ≥ 1`. -/
theorem moebiusDefect_mul_rough (X : ℕ) :
    ∀ R : ℕ, 1 ≤ R → (∀ p : ℕ, Nat.Prime p → p ∣ R → X < p) →
      ∀ m : ℕ, 1 ≤ m → moebiusDefect X (m * R) = moebiusDefect X m := by
  intro R
  induction R using Nat.strong_induction_on with
  | h R ih =>
    intro hR1 hRough m hm1
    rcases eq_or_lt_of_le hR1 with rfl | hRgt1
    · simp
    · let q := R.minFac
      have hqPrime : Nat.Prime q := Nat.minFac_prime (by omega)
      have hqDvd : q ∣ R := Nat.minFac_dvd R
      have hqGtX : X < q := hRough q hqPrime hqDvd
      let R' := R / q
      have hR'Mul : R' * q = R := Nat.div_mul_cancel hqDvd
      have hR'Pos : 1 ≤ R' := Nat.div_pos (Nat.le_of_dvd (by omega) hqDvd) hqPrime.pos
      have hR'Lt : R' < R := Nat.div_lt_self (by omega) hqPrime.one_lt
      have hR'Rough : ∀ p : ℕ, Nat.Prime p → p ∣ R' → X < p := by
        intro p hp hpR'
        exact hRough p hp (hpR'.trans ⟨q, by rw [← hR'Mul, mul_comm]⟩)
      calc
        moebiusDefect X (m * R)
          = moebiusDefect X ((m * R') * q) := by rw [mul_assoc, hR'Mul]
        _ = moebiusDefect X (m * R') :=
            moebiusDefect_mul_prime_gt X (m * R') q (Nat.mul_pos hm1 hR'Pos) hqPrime hqGtX
        _ = moebiusDefect X m := ih R' hR'Lt hR'Pos hR'Rough m hm1

/-- Global annihilation of every integer `n = m * R` across `(X², ∞)` whose `X`-smooth part
satisfies `2 ≤ m ≤ X` and whose cofactor `R ≥ 1` is `X`-rough. -/
theorem moebiusDefect_vanishes_on_medium_smooth_part (X m R : ℕ)
    (hm2 : 2 ≤ m) (hmX : m ≤ X) (hR1 : 1 ≤ R)
    (hRough : ∀ p : ℕ, Nat.Prime p → p ∣ R → X < p) :
    moebiusDefect X (m * R) = 0 := by
  rw [moebiusDefect_mul_rough X R hR1 hRough m (by omega)]
  unfold moebiusDefect
  have hAllLe : m.divisors.filter (fun d => d ≤ X) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hd
    exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hmX
  rw [hAllLe, sum_divisors_moebius_eq_zero_of_two_le hm2, neg_zero]

/-- On every purely `X`-rough integer `R ≥ 1` (`1 ≤ X`), `moebiusDefect X R = -1`. -/
theorem moebiusDefect_rough_eq_neg_one (X R : ℕ) (hX : 1 ≤ X) (hR1 : 1 ≤ R)
    (hRough : ∀ p : ℕ, Nat.Prime p → p ∣ R → X < p) :
    moebiusDefect X R = -1 := by
  have h1 := moebiusDefect_mul_rough X R hR1 hRough 1 le_rfl
  rw [one_mul] at h1
  rw [h1]
  unfold moebiusDefect
  have hDiv1 : (1 : ℕ).divisors.filter (fun d => d ≤ X) = {1} := by
    ext d
    simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hX⟩⟩
  rw [hDiv1, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]

/-- Liouville complex mirror `ι_Ω(n) = I ^ Ω(n)` separates primes `p > X` from rough
semiprimes `q₁ * q₂` (`q₁, q₂ > X`): the odd-mirror projector `1 - ι_Ω(n)²` yields `-2` on
every prime `p > X` and `0` on every rough semiprime `q₁ * q₂`. -/
theorem complex_mirror_annihilates_rough_semiprimes (X p q₁ q₂ : ℕ) (hX : 1 ≤ X)
    (hp : Nat.Prime p) (hpGt : X < p)
    (hq₁ : Nat.Prime q₁) (_hq₁Gt : X < q₁)
    (hq₂ : Nat.Prime q₂) (_hq₂Gt : X < q₂) :
    ((1 : ℂ) - (Complex.I ^ p.primeFactorsList.length) ^ 2) *
        (moebiusDefect X p : ℂ) = -2 ∧
      ((1 : ℂ) - (Complex.I ^ (q₁ * q₂).primeFactorsList.length) ^ 2) *
        (moebiusDefect X (q₁ * q₂) : ℂ) = 0 := by
  have hpLen : p.primeFactorsList.length = 1 := by
    rw [Nat.primeFactorsList_prime hp, List.length_singleton]
  have hSemiPerm := Nat.perm_primeFactorsList_mul hq₁.ne_zero hq₂.ne_zero
  have hSemiLen : (q₁ * q₂).primeFactorsList.length = 2 := by
    rw [hSemiPerm.length_eq, List.length_append,
      Nat.primeFactorsList_prime hq₁, Nat.primeFactorsList_prime hq₂]
    rfl
  have hpDef : moebiusDefect X p = -1 :=
    moebiusDefect_rough_eq_neg_one X p hX hp.pos
      (fun r hr hrp => by
        have hEq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
        rwa [hEq])
  rw [hpLen, hSemiLen, hpDef]
  constructor
  · push_cast; norm_num
  · have hI4 : ((Complex.I ^ 2) ^ 2 : ℂ) = 1 := by norm_num
    rw [hI4, sub_self, zero_mul]

end HigherFloorBuchstabMirror
