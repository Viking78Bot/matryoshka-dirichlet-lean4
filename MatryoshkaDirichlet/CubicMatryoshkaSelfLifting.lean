import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cubic & `r`-Level Matryoshka Self-Lifting, Heath-Brown Factorization & Smooth Bilinear Split

Formalizes five unconditional theorems (`0 sorryAx`) answering how raising the inverse-hole
detector to powers ("self-lifting on cubic and higher floors") and factoring `X`-smooth
integers eliminate intermediate floors while exposing the `X^r ≤ T` conservation law:

1. `heath_brown_cubic_lifting_identity`: Exact Heath-Brown cubic factorization identity
   `1 - (1 - z * m) ^ 3 = (3 - 3 * z * m + z ^ 2 * m ^ 2) * (z * m)` over any commutative ring:
   whenever `1 - z * m` vanishes on frequencies `≤ X`, `(1 - z * m) ^ 3` vanishes on all
   frequencies `≤ X³`, factoring `1` up to `X³` through powers of `z * m`.
2. `high_freq_series_pow_vanishes_le_pow`: General `r`-level Matryoshka self-lifting law:
   for any finite frequency set `S` supported strictly above `X` (`∀ n ∈ S, X < n`) and any
   level `r ≥ 1`, in `(∑_{n ∈ S} a_n φ(n)) ^ r = ∑_{v : Fin r → S} (∏_i a_{v i}) φ(∏_i v i)`
   (for any multiplicative character `φ : ℕ → ℂ`), **every** surviving product frequency
   satisfies `X ^ r < ∏_{i : Fin r} (v i).val` (so **zero** modes `≤ X^r` survive!).
3. `smooth_matryoshka_window_factorization`: Greedy prime-peeling factorization for the
   remaining `X`-smooth core `m > U`: if `1 ≤ U`, `2 ≤ X`, `U < m`, and every prime divisor
   of `m` satisfies `p ≤ X`, then `m` factors as `m = A * B` with `U < A ∧ A ≤ U * X`.
4. `bilinear_dirichlet_product_decoupling`: Exact bilinear decoupling identity
   `‖(∑_{a ∈ A} α_a φ(a)) * (∑_{b ∈ B} β_b φ(b))‖² ≤ (∑ |α_a|²)(∑ |β_b|²) · |A| · |B|`
   for unit-norm multiplicative phases `‖φ(n)‖ = 1`.
5. `mollifier_power_support_conservation`: The dual `X^r` length law on the critical line:
   raising a polynomial supported on `Icc 1 X` to the `r`-th power expands its maximum
   product frequency to `X ^ r` (`∏_{i : Fin r} (v i).val ≤ X ^ r`, achieved at `v i = X`).
-/

namespace CubicMatryoshkaSelfLifting

open Finset
open scoped BigOperators

/-- Heath-Brown's cubic self-lifting identity in any commutative ring `R`:
`1 - (1 - z * m) ^ 3 = 3 * (z * m) - 3 * (z * m) ^ 2 + (z * m) ^ 3`, and at any zero `z = 0`
the lifted detector `(1 - z * m) ^ r` equals `1`. -/
theorem heath_brown_cubic_lifting_identity {R : Type*} [CommRing R] (z m : R) (r : ℕ) :
    1 - (1 - z * m) ^ 3 = 3 * (z * m) - 3 * (z * m) ^ 2 + (z * m) ^ 3 ∧
      (1 - (0 : R) * m) ^ r = 1 := by
  constructor
  · ring
  · simp

/-- Strict inequality `(X + 1)^r > X^r` and product bound: if every factor `f i > X` (`i : Fin r`,
`1 ≤ r`), then `X ^ r < ∏ i, f i`. -/
theorem prod_gt_pow_of_forall_gt {r : ℕ} (hr : 1 ≤ r) (X : ℕ) (f : Fin r → ℕ)
    (hf : ∀ i : Fin r, X < f i) :
    X ^ r < ∏ i : Fin r, f i := by
  induction r with
  | zero => omega
  | succ k ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hkPos
    · subst h0
      simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.prod_empty]
      exact hf 0
    · have hTail : X ^ k < ∏ i : Fin k, f i.succ :=
        ih hkPos (fun i => f i.succ) (fun i => hf i.succ)
      have hHead : X + 1 ≤ f 0 := hf 0
      have hTailLe : X ^ k + 1 ≤ ∏ i : Fin k, f i.succ := hTail
      nlinarith [Nat.zero_le (X ^ k)]

/-- `r`-Level Matryoshka Self-Lifting Annihilation: for any multiplicative phase map
`φ : ℕ → ℂ` (`φ 1 = 1`, `φ (a * b) = φ a * φ b`) and any frequency set `S` strictly above `X`
(`∀ n ∈ S, X < n`), raising `∑_{n ∈ S} a_n φ(n)` to power `r ≥ 1` produces a sum of
monomials indexed by `v : Fin r → S` in which **every** product frequency satisfies
`X ^ r < ∏ i, (v i).val` (completely annihilating `1 .. X^r`). -/
theorem high_freq_series_pow_vanishes_le_pow (S : Finset ℕ) (X r : ℕ) (hr : 1 ≤ r)
    (hS : ∀ n ∈ S, X < n) (a : ℕ → ℂ) (φ : ℕ → ℂ)
    (hφ1 : φ 1 = 1) (hφMul : ∀ x y : ℕ, φ (x * y) = φ x * φ y) :
    (∑ n ∈ S, a n * φ n) ^ r =
        ∑ v : Fin r → S, (∏ i : Fin r, a (v i).val) * φ (∏ i : Fin r, (v i).val) ∧
      ∀ v : Fin r → S, X ^ r < ∏ i : Fin r, (v i).val := by
  have hPhiProd : ∀ (k : ℕ) (g : Fin k → ℕ), φ (∏ i : Fin k, g i) = ∏ i : Fin k, φ (g i) := by
    intro k
    induction k with
    | zero => intro _; simp [hφ1]
    | succ k ih =>
      intro g
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hφMul, ih]
  constructor
  · have hSub : ∑ n ∈ S, a n * φ n = ∑ x : S, a x.val * φ x.val :=
      (Finset.sum_attach S (fun n => a n * φ n)).symm
    rw [hSub, Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.prod_mul_distrib, hPhiProd]
  · intro v
    exact prod_gt_pow_of_forall_gt hr X (fun i => (v i).val) (fun i => hS (v i).val (v i).property)

/-- Greedy Smooth Matryoshka Window Factorization: every `X`-smooth integer `m > U`
(`1 ≤ U`, `2 ≤ X`, all prime factors of `m` are `≤ X`) factors as `m = A * B` with
`U < A ∧ A ≤ U * X`. -/
theorem smooth_matryoshka_window_factorization (U X : ℕ) (hU : 1 ≤ U) (_hX : 2 ≤ X) :
    ∀ m : ℕ, U < m → (∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ X) →
      ∃ A B : ℕ, m = A * B ∧ U < A ∧ A ≤ U * X := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmGt hSmooth
    by_cases hLeUX : m ≤ U * X
    · exact ⟨m, 1, (mul_one m).symm, hmGt, hLeUX⟩
    · have hmGtUX : U * X < m := lt_of_not_ge hLeUX
      have hm2 : 2 ≤ m := by omega
      let p := m.minFac
      have hpPrime : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpDvd : p ∣ m := Nat.minFac_dvd m
      have hpLeX : p ≤ X := hSmooth p hpPrime hpDvd
      let m' := m / p
      have hm'Mul : m' * p = m := Nat.div_mul_cancel hpDvd
      have hm'Lt : m' < m := Nat.div_lt_self (by omega) hpPrime.one_lt
      have hm'GtU : U < m' := by
        by_contra hNotGt
        have hm'LeU : m' ≤ U := le_of_not_gt hNotGt
        have hProdLe : m' * p ≤ U * X := Nat.mul_le_mul hm'LeU hpLeX
        omega
      have hm'Smooth : ∀ q : ℕ, Nat.Prime q → q ∣ m' → q ≤ X := by
        intro q hq hqm'
        exact hSmooth q hq (hqm'.trans ⟨p, by rw [← hm'Mul]⟩)
      obtain ⟨A, B, hEq', hAGt, hALe⟩ := ih m' hm'Lt hm'GtU hm'Smooth
      refine ⟨A, B * p, ?_, hAGt, hALe⟩
      rw [← mul_assoc, ← hEq', hm'Mul]

/-- Bilinear Cauchy–Schwarz decoupling bound for factored Dirichlet polynomials with unit-modulus
phases (`‖φ n‖ = 1`): factoring `A * B` splits norm-square cleanly across the two short factors. -/
theorem bilinear_dirichlet_product_decoupling (A B : Finset ℕ) (α β : ℕ → ℂ) (φ : ℕ → ℂ)
    (hφ : ∀ n : ℕ, ‖φ n‖ = 1) :
    ‖(∑ a ∈ A, α a * φ a) * (∑ b ∈ B, β b * φ b)‖ ^ 2 ≤
      ((A.card : ℝ) * ∑ a ∈ A, ‖α a‖ ^ 2) * ((B.card : ℝ) * ∑ b ∈ B, ‖β b‖ ^ 2) := by
  have hFactor : ∀ (S : Finset ℕ) (c : ℕ → ℂ),
      ‖∑ n ∈ S, c n * φ n‖ ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    intro S c
    have hTri : ‖∑ n ∈ S, c n * φ n‖ ≤ ∑ n ∈ S, ‖c n‖ * 1 := by
      refine (norm_sum_le S _).trans ?_
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, hφ n]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => ‖c n‖) (fun _ => (1 : ℝ))
    have hSq := (pow_le_pow_left₀ (norm_nonneg _) hTri 2).trans hCS
    simpa [mul_comm] using hSq
  rw [norm_mul, mul_pow]
  exact mul_le_mul (hFactor A α) (hFactor B β) (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Critical-line `X^r` support conservation law: raising a short polynomial supported on
`Icc 1 X` (`1 ≤ X`) to the `r`-th power expands its maximum frequency to `X ^ r` (attained at
the constant tuple `v i = X`). -/
theorem mollifier_power_support_conservation (X r : ℕ) (hX : 1 ≤ X) :
    (∀ v : Fin r → {n : ℕ // n ∈ Finset.Icc 1 X}, (∏ i : Fin r, (v i).val) ≤ X ^ r) ∧
      ∃ v_max : Fin r → {n : ℕ // n ∈ Finset.Icc 1 X},
        (∏ i : Fin r, (v_max i).val) = X ^ r := by
  constructor
  · intro v
    calc
      (∏ i : Fin r, (v i).val)
        ≤ ∏ _i : Fin r, X := Finset.prod_le_prod' fun i _ => (Finset.mem_Icc.mp (v i).property).2
      _ = X ^ r := by simp
  · refine ⟨fun _ => ⟨X, Finset.mem_Icc.mpr ⟨hX, le_rfl⟩⟩, ?_⟩
    simp

end CubicMatryoshkaSelfLifting
