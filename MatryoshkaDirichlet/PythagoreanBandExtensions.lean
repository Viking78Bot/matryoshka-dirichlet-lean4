/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# Pythagorean, Parallelogram, and Centered Telescoping Extensions of Energy Bands

This module formalizes three elementary algebraic mechanisms discovered in the Algebraic Bands
Laboratory that strictly widen the applicability of Dirichlet-polynomial zero-density energy bands
and divisor-sum strata bounds:

1. **Two-Level Pythagorean Hollow-Gram Identity over Arbitrary Sieved Supports (`S ⊆ ℕ₊`):**
   - `sieved_hollow_gram_expand`: generalizes `hollow_gram_expand_complex` from `(N, 2N]` to any
     sieved support `S : Finset ℕ` (e.g. odd integers `|S| = N/2` or `Q`-rough integers
     `|S| ≈ (φ(Q)/Q) N`), replacing the diagonal coefficient `N` by `S.card`.
   - `pythagorean_unit_decomp` & `two_level_pythagorean_gram_identity`: decomposes
     `h = (d - S.card) • u + h_perp` (`u ⊥ h_perp`) and `w = (⟨v, w⟩ / d) • v + w_perp`
     (`v ⊥ w_perp`) to obtain the **exact identity**
     `∑ n ∈ S, ‖w n‖² = d * (d - S.card)² + 2 * (d - S.card) * ‖h_perp‖² + ‖h_perp‖⁴ / d + ‖w_perp‖²`.
   - `wide_band_sieved_cubic_gram_bound`: extends Guth–Maynard's cubic energy bound all the way down
     from `2 N² < |W| V²` to the exact orthogonality barrier `S.card * K < |W| V²` (at `S = (N, 2N]`,
     `N² < |W| V²`, unlocking the previously blind region `(N², 2 N²]`), while retaining a strictly
     nonnegative quartic off-eigenvector bound `‖h_perp‖⁴ / S.card` right on the wall `d = S.card`.

2. **Parallelogram Even/Odd Dirichlet Split (`parallelogram_even_odd_dirichlet`):**
   - Applies `‖A + B‖² + ‖A - B‖² = 2 ‖A‖² + 2 ‖B‖²` to split any Dirichlet polynomial into its
     even and odd sub-supports (`ζ(s)` + pole-free alternating `η(s)` vs half-size supports).

3. **Universal Centered Binomial-Pythagorean Telescoping Hierarchy (`centered_telescoping_pow_lt`):**
   - Proves `(r * j + 1)^r * (2 * r * j - r + 1) < (r * j)^r * (2 * r * j + r + 1)` for **every**
     integer degree `r ≥ 2` and `j ≥ 1` via exact binomial cancellation of the top two powers of `j`,
     together with the sharp `r = 2` odd-divisor bound `(σ₁(m) : ℝ)² ≤ m² * (4 * ω(m) + 3) / 3`.
-/

namespace PythagoreanBandExtensions

open Complex Finset
open scoped BigOperators ArithmeticFunction.sigma

/-! ## Part 1: Sieved Hollow-Gram Decomposition & Two-Level Pythagorean Identity -/

theorem star_nat_cpow_mul_nat_cpow (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I) =
      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem star_nat_cpow_diff (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) =
      (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

/-- Generalized hollow-Gram expansion on an arbitrary sieved support `S ⊆ ℕ₊`: the diagonal energy
equals `S.card * ∑ ‖f(t)‖²` instead of `N * ∑ ‖f(t)‖²`. -/
theorem sieved_hollow_gram_expand (S : Finset ℕ) (W : Finset ℝ) (f : ℝ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) :
    (((∑ n ∈ S, ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
      (((S.card : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (if t₁ = t₂ then 0 else
            ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
  have hPoint : ∀ n ∈ S,
      ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
    intro n hn
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₁ t₂ (hS n hn)]
    ring
  calc
    (((∑ n ∈ S, ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ S, ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    _ = ∑ n ∈ S, ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := Finset.sum_congr rfl hPoint
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => by rw [← Finset.mul_sum]
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ((if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
            star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
              ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))) := by
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      by_cases hEq : t₁ = t₂ <;> simp [hEq]
    _ = (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
            ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      simp only [Finset.sum_add_distrib]
    _ = (((S.card : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      have hDiag :
          (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) =
            ∑ t₁ ∈ W, ((‖f t₁‖ ^ 2 : ℝ) : ℂ) * (S.card : ℂ) := by
        refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
        rw [Finset.sum_ite_eq W t₁, if_pos ht₁]
        simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        have hSumOne : (∑ _n ∈ S, (1 : ℂ)) = (S.card : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hStarF : star (f t₁) * f t₁ = ((‖f t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [hSumOne, hStarF]
      rw [hDiag, ← Finset.sum_mul]; push_cast; ring

/-- **Finite-Dimensional Complex Pythagorean Projection Identity:** for any finite index set `I` and
vectors `a, b : ι → ℂ` with `∑ ‖a_i‖² = d > 0`, letting `c = (∑ star(a_i) * b_i) / d`, we have
`∑ ‖b_i‖² = ‖∑ star(a_i) * b_i‖² / d + ∑ ‖b_i - c * a_i‖²`. -/
theorem complex_pythagorean_projection {ι : Type*} (s : Finset ι) (a b : ι → ℂ) {d : ℝ}
    (hd : 0 < d) (ha : ∑ i ∈ s, ‖a i‖ ^ 2 = d) :
    let ip : ℂ := ∑ i ∈ s, star (a i) * b i
    ∑ i ∈ s, ‖b i‖ ^ 2 =
      ‖ip‖ ^ 2 / d + ∑ i ∈ s, ‖b i - (ip / (d : ℂ)) * a i‖ ^ 2 := by
  dsimp only
  let ip : ℂ := ∑ i ∈ s, star (a i) * b i
  let c : ℂ := ip / (d : ℂ)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hPoint : ∀ i ∈ s,
      ((‖b i - c * a i‖ ^ 2 : ℝ) : ℂ) =
        ((‖b i‖ ^ 2 : ℝ) : ℂ) - star c * (star (a i) * b i) -
          c * star (star (a i) * b i) + ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
    intro i _
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def,
      map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hSumC :
      (((∑ i ∈ s, ‖b i - c * a i‖ ^ 2) : ℝ) : ℂ) =
        (((∑ i ∈ s, ‖b i‖ ^ 2) : ℝ) : ℂ) - star c * ip - c * star ip +
          ((‖c‖ ^ 2 : ℝ) : ℂ) * (d : ℂ) := by
    calc
      (((∑ i ∈ s, ‖b i - c * a i‖ ^ 2) : ℝ) : ℂ) =
          ∑ i ∈ s, ((‖b i - c * a i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ∑ i ∈ s, (((‖b i‖ ^ 2 : ℝ) : ℂ) - star c * (star (a i) * b i) -
            c * star (star (a i) * b i) + ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖a i‖ ^ 2 : ℝ) : ℂ)) :=
        Finset.sum_congr rfl hPoint
      _ = (∑ i ∈ s, ((‖b i‖ ^ 2 : ℝ) : ℂ)) - star c * (∑ i ∈ s, star (a i) * b i) -
            c * (∑ i ∈ s, star (star (a i) * b i)) +
            ((‖c‖ ^ 2 : ℝ) : ℂ) * (∑ i ∈ s, ((‖a i‖ ^ 2 : ℝ) : ℂ)) := by
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum]
      _ = (((∑ i ∈ s, ‖b i‖ ^ 2) : ℝ) : ℂ) - star c * ip - c * star ip +
            ((‖c‖ ^ 2 : ℝ) : ℂ) * (d : ℂ) := by
        have hStarSum : ∑ i ∈ s, star (star (a i) * b i) = star ip := (star_sum s _).symm
        have haC : ∑ i ∈ s, ((‖a i‖ ^ 2 : ℝ) : ℂ) = (d : ℂ) := by
          rw [← ha]; push_cast; rfl
        have hbC : ∑ i ∈ s, ((‖b i‖ ^ 2 : ℝ) : ℂ) = (((∑ i ∈ s, ‖b i‖ ^ 2) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hStarSum, haC, hbC]
  have hCancel :
      star c * ip + c * star ip - ((‖c‖ ^ 2 : ℝ) : ℂ) * (d : ℂ) =
        ((‖ip‖ ^ 2 / d : ℝ) : ℂ) := by
    have hcNorm : ((‖c‖ ^ 2 : ℝ) : ℂ) = star c * c := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hipNorm : ((‖ip‖ ^ 2 : ℝ) : ℂ) = star ip * ip := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hcNorm, Complex.ofReal_div, hipNorm]
    dsimp [c]
    simp only [map_div₀, Complex.conj_ofReal]
    field_simp [hdC]; ring
  have hFinalC :
      (((∑ i ∈ s, ‖b i‖ ^ 2) : ℝ) : ℂ) =
        (((‖ip‖ ^ 2 / d + ∑ i ∈ s, ‖b i - c * a i‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add]
    linear_combination -hSumC + hCancel
  exact Complex.ofReal_injective hFinalC

/-- **Exact Two-Level Pythagorean Master Identity for Hollow Gram Operators:**
For any sieved support `S ⊆ ℕ₊` and normalized `u : ℝ → ℂ` (`∑_{t ∈ W} ‖u(t)‖² = 1`) with positive
Dirichlet energy `d = ∑_{n ∈ S} ‖v_n‖² > 0`, decomposing `h = (d - S.card) • u + h_perp` and
`w = (⟨v, w⟩ / d) • v + w_perp` yields the exact identity
`S.card * ‖h‖² + Re ⟨h, H h⟩ = d * (d - S.card)² + 2 * (d - S.card) * ‖h_perp‖² + ‖h_perp‖⁴ / d + ‖w_perp‖²`. -/
theorem two_level_pythagorean_gram_identity (S : Finset ℕ) (W : Finset ℝ) (u : ℝ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) (huNorm : ∑ t ∈ W, ‖u t‖ ^ 2 = 1)
    (hdPos : 0 < ∑ n ∈ S, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) :
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
      ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    let v : ℕ → ℂ := fun n => ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)
    let w : ℕ → ℂ := fun n => ∑ t₁ ∈ W, h t₁ * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)
    let d : ℝ := ∑ n ∈ S, ‖v n‖ ^ 2
    let h_perp : ℝ → ℂ := fun t => h t - ((d - (S.card : ℝ) : ℝ) : ℂ) * u t
    let ip_vw : ℂ := ∑ n ∈ S, star (v n) * w n
    let w_perp : ℕ → ℂ := fun n => w n - (ip_vw / (d : ℂ)) * v n
    (S.card : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re =
      d * (d - (S.card : ℝ)) ^ 2 +
        2 * (d - (S.card : ℝ)) * (∑ t ∈ W, ‖h_perp t‖ ^ 2) +
        (∑ t ∈ W, ‖h_perp t‖ ^ 2) ^ 2 / d +
        ∑ n ∈ S, ‖w_perp n‖ ^ 2 := by
  dsimp only
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
    ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  let v : ℕ → ℂ := fun n => ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  let w : ℕ → ℂ := fun n => ∑ t₁ ∈ W, h t₁ * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)
  let d : ℝ := ∑ n ∈ S, ‖v n‖ ^ 2
  have hExpandH := sieved_hollow_gram_expand S W h hS
  have hFreqEq : (S.card : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re =
      ∑ n ∈ S, ‖w n‖ ^ 2 := by
    have hRe := congr_arg Complex.re hExpandH
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hRe
    exact hRe.symm
  have hExpandU := sieved_hollow_gram_expand S W u hS
  have hInnerUH : (∑ t₁ ∈ W, star (u t₁) * h t₁) = ((d - (S.card : ℝ) : ℝ) : ℂ) := by
    have hRewrite : (∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂) =
        ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      dsimp [h]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t₂ _ => by ring
    have hU : (d : ℂ) = (((S.card : ℝ) * 1 : ℝ) : ℂ) + ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      have hTmp : (d : ℂ) = (((S.card : ℝ) * ∑ t ∈ W, ‖u t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂ := hExpandU
      rwa [huNorm, hRewrite] at hTmp
    push_cast at hU ⊢
    linear_combination -hU
  -- Level-1 Pythagoras on (u, h) in ℂ^W
  have hPythUH := complex_pythagorean_projection W u h zero_lt_one huNorm
  dsimp only at hPythUH
  rw [hInnerUH, Complex.ofReal_one, div_one, div_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hPythUH
  -- Exact inner product ⟨v, w⟩ = (S.card * (d - S.card) + ‖h‖²)
  have hInnerVW : (∑ n ∈ S, star (v n) * w n) =
      (((S.card : ℝ) * (d - (S.card : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
    have hStarKernel : ∀ t₁ ∈ W, ∀ t₂ ∈ W,
        (∑ n ∈ S, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I)) =
          (if t₁ = t₂ then (S.card : ℂ) else 0) + star (H t₁ t₂) := by
      intro t₁ _ t₂ _
      by_cases hEq : t₁ = t₂
      · subst hEq
        simp only [H, ↓reduceIte, star_zero, add_zero, sub_self,
          Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      · simp only [H, hEq, ↓reduceIte, zero_add, star_sum]
        exact Finset.sum_congr rfl fun n hn => (star_nat_cpow_diff n t₁ t₂ (hS n hn)).symm
    have hAdjV : ∀ t₁ ∈ W,
        (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
          (S.card : ℂ) * star (u t₁) + star (h t₁) := by
      intro t₁ ht₁
      calc
        (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
            ∑ n ∈ S, ∑ t₂ ∈ W, star (u t₂) *
              (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          change star (∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)) *
              (n : ℂ) ^ ((t₁ : ℂ) * Complex.I) = _
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t₂ _ => ?_
          rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₂ t₁ (hS n hn)]; ring
        _ = ∑ t₂ ∈ W, star (u t₂) *
              ∑ n ∈ S, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t₂ _ => by rw [← Finset.mul_sum]
        _ = ∑ t₂ ∈ W, ((if t₁ = t₂ then star (u t₂) * (S.card : ℂ) else 0) +
              star (H t₁ t₂ * u t₂)) := by
          refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
          rw [hStarKernel t₁ ht₁ t₂ ht₂, mul_add, star_mul]
          by_cases hEq : t₁ = t₂ <;> simp [hEq, mul_comm]
        _ = (S.card : ℂ) * star (u t₁) + star (h t₁) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq W t₁, if_pos ht₁]
          have hStarH : star (h t₁) = ∑ t₂ ∈ W, star (H t₁ t₂ * u t₂) := star_sum _ _
          rw [hStarH, mul_comm]
    calc
      (∑ n ∈ S, star (v n) * w n) =
          ∑ t₁ ∈ W, (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
        calc
          (∑ n ∈ S, star (v n) * w n) =
              ∑ n ∈ S, ∑ t₁ ∈ W, (star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp [w]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t₁ _ => by ring
          _ = ∑ t₁ ∈ W, (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t₁ _ => by rw [← Finset.sum_mul]
      _ = ∑ t₁ ∈ W, ((S.card : ℂ) * (star (u t₁) * h t₁) + ((‖h t₁‖ ^ 2 : ℝ) : ℂ)) := by
        refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
        rw [hAdjV t₁ ht₁]
        have hStarH : star (h t₁) * h t₁ = ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        linear_combination hStarH
      _ = (S.card : ℂ) * (∑ t₁ ∈ W, star (u t₁) * h t₁) +
            ∑ t₁ ∈ W, ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (((S.card : ℝ) * (d - (S.card : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [hInnerUH]; push_cast; ring
  -- Level-2 Pythagoras on (v, w) in ℂ^S
  have hPythVW := complex_pythagorean_projection S v w hdPos rfl
  dsimp only at hPythVW
  -- Key algebraic miracle: S.card * (d - S.card) + (d - S.card)^2 = d * (d - S.card) !
  have hNormIP :
      ‖∑ n ∈ S, star (v n) * w n‖ ^ 2 =
        (d * (d - (S.card : ℝ)) +
          ∑ t ∈ W, ‖h t - ((d - (S.card : ℝ) : ℝ) : ℂ) * u t‖ ^ 2) ^ 2 := by
    rw [hInnerVW, Complex.norm_real, Real.norm_eq_abs, sq_abs, hPythUH]
    ring
  rw [hFreqEq]
  change ∑ n ∈ S, ‖w n‖ ^ 2 =
    d * (d - (S.card : ℝ)) ^ 2 +
      2 * (d - (S.card : ℝ)) * (∑ t ∈ W, ‖h t - ((d - (S.card : ℝ) : ℝ) : ℂ) * u t‖ ^ 2) +
      (∑ t ∈ W, ‖h t - ((d - (S.card : ℝ) : ℝ) : ℂ) * u t‖ ^ 2) ^ 2 / d +
      ∑ n ∈ S, ‖w n - ((∑ m ∈ S, star (v m) * w m) / (d : ℂ)) * v n‖ ^ 2
  rw [hPythVW, hNormIP]
  set HP : ℝ := ∑ t ∈ W, ‖h t - ((d - (S.card : ℝ) : ℝ) : ℂ) * u t‖ ^ 2
  set WP : ℝ := ∑ n ∈ S, ‖w n - ((∑ m ∈ S, star (v m) * w m) / (d : ℂ)) * v n‖ ^ 2
  have hdNe : d ≠ 0 := hdPos.ne'
  field_simp [hdNe]
  ring

/-- **Wide-Band Sieved Cubic Gram Bound:** extends Guth–Maynard's cubic energy inequality all the
way down from `2 * N² < |W| * V²` to the exact orthogonality threshold `S.card² < |W| * V²` (and
supports arbitrary `Q`-rough sieved supports `S`), without losing a factor of `4`. -/
theorem wide_band_sieved_cubic_gram_bound (S : Finset ℕ) (V : ℝ) (W : Finset ℝ) (u : ℝ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) (hSCard : 0 < S.card)
    (hBand : (S.card : ℝ) ^ (2 : ℕ) < (W.card : ℝ) * V ^ 2)
    (huNorm : ∑ t ∈ W, ‖u t‖ ^ 2 = 1)
    (huL2 : (W.card : ℝ) * V ^ 2 / (S.card : ℝ) ≤
      ∑ n ∈ S, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) :
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
      ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    ((W.card : ℝ) * V ^ 2 / (S.card : ℝ)) *
        ((W.card : ℝ) * V ^ 2 / (S.card : ℝ) - (S.card : ℝ)) ^ 2 ≤
      (S.card : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re := by
  dsimp only
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSCard
  have hRatioGt : (S.card : ℝ) < (W.card : ℝ) * V ^ 2 / (S.card : ℝ) := by
    rw [lt_div_iff₀ hSR]; linarith [hBand]
  let d : ℝ := ∑ n ∈ S, ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2
  have hdPos : 0 < d := lt_of_lt_of_le (lt_trans hSR hRatioGt) huL2
  have hdGtS : 0 ≤ d - (S.card : ℝ) := by linarith [hRatioGt, huL2]
  have hMaster := two_level_pythagorean_gram_identity S W u hS huNorm hdPos
  dsimp only at hMaster
  rw [hMaster]
  have hSq1 : 0 ≤ ∑ t ∈ W, ‖(∑ t₂ ∈ W, (if t = t₂ then 0 else
      ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t : ℝ) : ℂ) * Complex.I)) * u t₂) -
        ((d - (S.card : ℝ) : ℝ) : ℂ) * u t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSq2 : 0 ≤ ∑ n ∈ S, ‖(∑ t₁ ∈ W, (∑ t₂ ∈ W, (if t₁ = t₂ then 0 else
      ∑ m ∈ S, (m : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂) *
        (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) -
      ((∑ m ∈ S, star (∑ t ∈ W, u t * (m : ℂ) ^ ((t : ℂ) * Complex.I)) *
        (∑ t₁ ∈ W, (∑ t₂ ∈ W, (if t₁ = t₂ then 0 else
          ∑ k ∈ S, (k : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂) *
            (m : ℂ) ^ ((t₁ : ℂ) * Complex.I))) / (d : ℂ)) *
        (∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSubNonneg : 0 ≤ (W.card : ℝ) * V ^ 2 / (S.card : ℝ) - (S.card : ℝ) := by linarith
  have hSubLe : (W.card : ℝ) * V ^ 2 / (S.card : ℝ) - (S.card : ℝ) ≤ d - (S.card : ℝ) := by
    linarith [huL2]
  have hSqMono :
      ((W.card : ℝ) * V ^ 2 / (S.card : ℝ) - (S.card : ℝ)) ^ 2 ≤ (d - (S.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hSubNonneg hSubLe 2
  have hCubicMono :
      ((W.card : ℝ) * V ^ 2 / (S.card : ℝ)) *
          ((W.card : ℝ) * V ^ 2 / (S.card : ℝ) - (S.card : ℝ)) ^ 2 ≤
        d * (d - (S.card : ℝ)) ^ 2 :=
    mul_le_mul huL2 hSqMono (sq_nonneg _) hdPos.le
  have hBonus1 : 0 ≤ 2 * (d - (S.card : ℝ)) * (∑ t ∈ W, ‖(∑ t₂ ∈ W, (if t = t₂ then 0 else
      ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t : ℝ) : ℂ) * Complex.I)) * u t₂) -
        ((d - (S.card : ℝ) : ℝ) : ℂ) * u t‖ ^ 2) :=
    mul_nonneg (mul_nonneg zero_le_two hdGtS) hSq1
  have hBonus2 : 0 ≤ (∑ t ∈ W, ‖(∑ t₂ ∈ W, (if t = t₂ then 0 else
      ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t : ℝ) : ℂ) * Complex.I)) * u t₂) -
        ((d - (S.card : ℝ) : ℝ) : ℂ) * u t‖ ^ 2) ^ 2 / d :=
    div_nonneg (sq_nonneg _) hdPos.le
  linarith

/-! ## Part 2: Parallelogram Even/Odd Split for Dirichlet Polynomials -/

/-- **Parallelogram Identity for Dirichlet Polynomials (`ζ(s)` + `η(s)` Even/Odd Decomposition):**
Splitting `S` into even and odd frequencies via `(1 ± (-1)^n)` expresses the sum of squared norms of
`D(t)` and its alternating twist `D_alt(t)` as twice the sum of squared norms on `S_even` and
`S_odd`. -/
theorem parallelogram_even_odd_dirichlet (S : Finset ℕ) (b : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ S, b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 +
      ‖∑ n ∈ S, (-1 : ℂ) ^ n * b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 =
    2 * ‖∑ n ∈ S with Even n, b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 +
      2 * ‖∑ n ∈ S with Odd n, b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
  let A : ℂ := ∑ n ∈ S with Even n, b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  let B : ℂ := ∑ n ∈ S with Odd n, b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  have hSplit1 : (∑ n ∈ S, b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) = A + B := by
    dsimp [A, B]
    have h := Finset.sum_filter_add_sum_filter_not S Even
      (fun n => b n * (n : ℂ) ^ ((t : ℂ) * Complex.I))
    have hNotEven : S.filter (fun n => ¬ Even n) = S.filter Odd := by
      ext n; simp [Nat.not_even_iff_odd]
    rw [hNotEven] at h
    exact h.symm
  have hSplit2 : (∑ n ∈ S, (-1 : ℂ) ^ n * b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) = A - B := by
    have h := (Finset.sum_filter_add_sum_filter_not S Even
      (fun n => (-1 : ℂ) ^ n * b n * (n : ℂ) ^ ((t : ℂ) * Complex.I))).symm
    have hNotEven : S.filter (fun n => ¬ Even n) = S.filter Odd := by
      ext n; simp [Nat.not_even_iff_odd]
    rw [hNotEven] at h
    have hEv : (∑ n ∈ S with Even n, (-1 : ℂ) ^ n * b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) = A := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2.neg_one_pow, one_mul]
    have hOd : (∑ n ∈ S with Odd n, (-1 : ℂ) ^ n * b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) = -B := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2.neg_one_pow]; ring
    rw [h, hEv, hOd, sub_eq_add_neg]
  rw [hSplit1, hSplit2]
  have hPara : ‖A + B‖ ^ 2 + ‖A - B‖ ^ 2 = 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.normSq_eq_conj_mul_self, map_add, map_sub]
    ring
  exact hPara

/-! ## Part 3: Universal Centered Binomial-Pythagorean Telescoping Hierarchy (`r ≥ 2`) -/

/-- **Universal Centered Telescoping Polynomial Inequality (`r ≥ 2`):**
For EVERY integer degree `r ≥ 2` and every `x > 0` (`x = r * j`),
`(x + 1)^r * (2 * x - r + 1) < x^r * (2 * x + r + 1)`.
Proved uniformly for all `r ≥ 2` by exact binomial cancellation of the `x^(r+1)` and `x^r` terms! -/
theorem centered_telescoping_pow_lt {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : 0 < x) :
    (x + 1) ^ r * (2 * x - (r : ℝ) + 1) < x ^ r * (2 * x + (r : ℝ) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k with
  | zero =>
    push_cast
    have hEq : x ^ 2 * (2 * x + 3) - (x + 1) ^ 2 * (2 * x - 1) = 1 := by ring
    linarith
  | succ k ih =>
    have hBernoulli : x ^ (k + 2) * (x + (k : ℝ) + 3) < (x + 1) ^ (k + 3) := by
      clear ih
      induction k with
      | zero =>
        push_cast
        have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
        nlinarith
      | succ m ihm =>
        have hpos : 0 < x + 1 := by linarith
        have hmul := mul_lt_mul_of_pos_left ihm hpos
        have hxm2 : 0 < x ^ (m + 2) := pow_pos hx (m + 2)
        have hdiff : x ^ (m + 3) * (x + ((m + 1 : ℕ) : ℝ) + 3) <
            (x + 1) * (x ^ (m + 2) * (x + (m : ℝ) + 3)) := by
          push_cast
          have hEq : (x + 1) * (x ^ (m + 2) * (x + (m : ℝ) + 3)) -
              x ^ (m + 3) * (x + (m : ℝ) + 4) = ((m : ℝ) + 3) * x ^ (m + 2) := by
            rw [pow_succ x (m + 2)]; ring
          have hRPos : 0 < ((m : ℝ) + 3) * x ^ (m + 2) := by positivity
          linarith
        have hpow : (x + 1) * (x + 1) ^ (m + 3) = (x + 1) ^ (m + 4) := by ring
        linarith
    have hMulIH := mul_lt_mul_of_pos_left ih (by linarith : 0 < x + 1)
    have hIdent :
        x ^ (k + 2 + 1) * (2 * x + ((k + 1 + 2 : ℕ) : ℝ) + 1) -
          (x + 1) ^ (k + 2 + 1) * (2 * x - ((k + 1 + 2 : ℕ) : ℝ) + 1) =
        (x + 1) * (x ^ (k + 2) * (2 * x + ((k + 2 : ℕ) : ℝ) + 1) -
          (x + 1) ^ (k + 2) * (2 * x - ((k + 2 : ℕ) : ℝ) + 1)) +
        ((x + 1) ^ (k + 3) - x ^ (k + 2) * (x + (k : ℝ) + 3)) := by
      push_cast
      rw [pow_succ x (k + 2), pow_succ' (x + 1) (k + 2)]
      ring
    linarith

/-- **Telescoping Product Corollary (`r ≥ 2`):** for every degree `r ≥ 2` and `1 ≤ j₀ ≤ k`,
`∏ j ∈ Icc j₀ k, ((r * j + 1) / (r * j))^r ≤ (2 * r * k + r + 1) / (2 * r * j₀ - r + 1)`. -/
theorem centered_telescoping_prod_le {r : ℕ} (hr : 2 ≤ r) {j₀ k : ℕ} (hj₀ : 1 ≤ j₀) :
    ∏ j ∈ Finset.Icc j₀ k, (((r * j : ℝ) + 1) / (r * j : ℝ)) ^ r ≤
      if j₀ ≤ k then (2 * (r : ℝ) * k + r + 1) / (2 * (r : ℝ) * j₀ - r + 1) else 1 := by
  induction k with
  | zero =>
    have hgt : ¬ j₀ ≤ 0 := by omega
    rw [if_neg hgt, Finset.Icc_eq_empty hgt, Finset.prod_empty]
  | succ k ih =>
    by_cases hjk : j₀ ≤ k
    · have hjk1 : j₀ ≤ k + 1 := by omega
      rw [if_pos hjk1, Finset.prod_Icc_succ_top hjk1]
      rw [if_pos hjk] at ih
      have hrPos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hk1Pos : (0 : ℝ) < (r : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
      have hDen0Pos : (0 : ℝ) < 2 * (r : ℝ) * j₀ - r + 1 := by
        have hj0R : (1 : ℝ) ≤ j₀ := by exact_mod_cast hj₀
        nlinarith
      have hDenKPos : (0 : ℝ) < 2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) - r + 1 := by
        have hk1R : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have hStep := centered_telescoping_pow_lt hr hk1Pos
      have hTermLe :
          (((r : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) * ((k + 1 : ℕ) : ℝ))) ^ r ≤
            (2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) + r + 1) /
              (2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) - r + 1) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hk1Pos r) hDenKPos]
        linarith
      have hMatch :
          2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) - r + 1 = 2 * (r : ℝ) * (k : ℝ) + r + 1 := by
        push_cast; ring
      have hProdLe := mul_le_mul ih hTermLe (by positivity) (div_nonneg (by linarith) hDen0Pos.le)
      calc
        (∏ x ∈ Finset.Icc j₀ k, (((r : ℝ) * x + 1) / ((r : ℝ) * x)) ^ r) *
            (((r : ℝ) * ((k + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) * ((k + 1 : ℕ) : ℝ))) ^ r ≤
          ((2 * (r : ℝ) * k + r + 1) / (2 * (r : ℝ) * j₀ - r + 1)) *
            ((2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) + r + 1) /
              (2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) - r + 1)) := hProdLe
        _ = (2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) + r + 1) / (2 * (r : ℝ) * j₀ - r + 1) := by
          rw [hMatch]
          field_simp [hDen0Pos.ne', (by linarith : (2 * (r : ℝ) * k + r + 1) ≠ 0)]
    · have hk_lt : k < j₀ := Nat.lt_of_not_ge hjk
      by_cases hEq : j₀ = k + 1
      · subst hEq
        simp only [le_refl, ↓reduceIte, Finset.Icc_self, Finset.prod_singleton]
        have hrPos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
        have hxPos : (0 : ℝ) < (r : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
        have hDenPos : (0 : ℝ) < 2 * (r : ℝ) * ((k + 1 : ℕ) : ℝ) - r + 1 := by
          have hk1R : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        have hStep := centered_telescoping_pow_lt hr hxPos
        rw [div_pow, div_le_div_iff₀ (pow_pos hxPos r) hDenPos]
        linarith
      · have hgt : ¬ j₀ ≤ k + 1 := by omega
        have hEmpty : Finset.Icc j₀ (k + 1) = ∅ := Finset.Icc_eq_empty hgt
        simp [hgt, hEmpty]

/-- **Sharp `r = 2` Odd-Integer Divisor-Sum Bound:** for every odd integer `m ≥ 1`, listing its `k`
distinct prime factors `3 ≤ p₁ < ... < p_k` (`p_j ≥ 2j + 1`) and applying `centered_telescoping_prod_le`
at `r = 2` yields `(σ₁(m) : ℝ)² ≤ m² * (4 * m.primeFactors.card + 3) / 3` (tightening `2k + 1` to
`(4k + 3) / 3`!). -/
theorem odd_sigma_one_sq_le_four_thirds_card_primeFactors {m : ℕ} (hm : Odd m) :
    (σ 1 m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * ((4 * (m.primeFactors.card : ℝ) + 3) / 3) := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  -- Euler-product upper bound: σ₁(m) ≤ m * ∏_{p ∈ m.primeFactors} p/(p-1)
  have hEuler : (σ 1 m : ℝ) ≤ (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hs : σ 1 m = ∏ p ∈ m.primeFactors,
        (∑ i ∈ Finset.range (m.factorization p + 1), p ^ i) := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm0]
    have hsR : (σ 1 m : ℝ) = ∏ p ∈ m.primeFactors,
        (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) := by
      rw [hs]; push_cast; rfl
    have hm_eq : (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm0).symm
    calc
      (σ 1 m : ℝ) = ∏ p ∈ m.primeFactors,
          (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) := hsR
      _ ≤ ∏ p ∈ m.primeFactors,
          ((p : ℝ) ^ m.factorization p * ((p : ℝ) / ((p : ℝ) - 1))) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        rw [← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
        linarith
      _ = (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) *
            (∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) := Finset.prod_mul_distrib
      _ = (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by rw [hm_eq]
  -- Every prime factor of odd `m` is odd and ≥ 3; by induction on finite sets of odd integers ≥ 3,
  -- `∏_{p ∈ S} (p / (p - 1))^2 ≤ (4 * S.card + 3) / 3`!
  have hOddSet : ∀ S : Finset ℕ, (∀ p ∈ S, 3 ≤ p ∧ Odd p) →
      ∏ p ∈ S, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ≤ (4 * (S.card : ℝ) + 3) / 3 := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => simp
    | @insert a s hmax ih =>
      intro hS
      have ha_not_mem : a ∉ s := fun ha_in => (lt_irrefl a) (hmax a ha_in)
      have hs_prop : ∀ p ∈ s, 3 ≤ p ∧ Odd p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have ha_prop : 3 ≤ a ∧ Odd a := hS a (Finset.mem_insert_self a s)
      -- Since s consists of `s.card` distinct odd integers ≥ 3 all strictly less than odd `a`,
      -- `a ≥ 2 * s.card + 3 = 2 * (s.card + 1) + 1`!
      have ha_ge : 2 * s.card + 3 ≤ a := by
        -- Map each p ∈ s to (p - 3) / 2 ∈ Finset.range ((a - 3) / 2)
        have hSub : s.image (fun p => (p - 3) / 2) ⊆ Finset.range ((a - 3) / 2) := by
          intro y hy
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          have hplt : p < a := hmax p hp
          obtain ⟨kp, hkp⟩ := (hs_prop p hp).2
          obtain ⟨ka, hka⟩ := ha_prop.2
          have hp3 : 3 ≤ p := (hs_prop p hp).1
          rw [Finset.mem_range]
          omega
        have hInj : Set.InjOn (fun p : ℕ => (p - 3) / 2) ↑s := by
          intro p₁ hp₁ p₂ hp₂ hEq
          obtain ⟨k₁, hk₁⟩ := (hs_prop p₁ hp₁).2
          obtain ⟨k₂, hk₂⟩ := (hs_prop p₂ hp₂).2
          have hp₁3 : 3 ≤ p₁ := (hs_prop p₁ hp₁).1
          have hp₂3 : 3 ≤ p₂ := (hs_prop p₂ hp₂).1
          dsimp at hEq
          omega
        have hCardLe : s.card ≤ (a - 3) / 2 := by
          calc
            s.card = (s.image (fun p => (p - 3) / 2)).card := (Finset.card_image_of_injOn hInj).symm
            _ ≤ (Finset.range ((a - 3) / 2)).card := Finset.card_le_card hSub
            _ = (a - 3) / 2 := Finset.card_range _
        obtain ⟨ka, hka⟩ := ha_prop.2
        have ha3 : 3 ≤ a := ha_prop.1
        omega
      rw [Finset.prod_insert ha_not_mem, Finset.card_insert_of_notMem ha_not_mem]
      let j : ℕ := s.card + 1
      have haR : (2 * (j : ℝ) + 1) ≤ (a : ℝ) := by
        dsimp [j]; push_cast; exact_mod_cast (by omega : 2 * (s.card + 1) + 1 ≤ a)
      have hjPos : (0 : ℝ) < 2 * (j : ℝ) := by dsimp [j]; positivity
      have ha1Pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
      have hRatioLe : (a : ℝ) / ((a : ℝ) - 1) ≤ (2 * (j : ℝ) + 1) / (2 * (j : ℝ)) := by
        rw [div_le_div_iff₀ ha1Pos hjPos]; nlinarith
      have hSqLe : ((a : ℝ) / ((a : ℝ) - 1)) ^ 2 ≤ ((2 * (j : ℝ) + 1) / (2 * (j : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by linarith) ha1Pos.le) hRatioLe 2
      have hStep := centered_telescoping_pow_lt (r := 2) (by decide) hjPos
      have hDenPos : (0 : ℝ) < 4 * (j : ℝ) - 1 := by
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.succ_pos s.card
        linarith
      have hTel : ((2 * (j : ℝ) + 1) / (2 * (j : ℝ))) ^ 2 ≤ (4 * (j : ℝ) + 3) / (4 * (j : ℝ) - 1) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hjPos 2) hDenPos]
        nlinarith [hStep]
      have hFactorLe := hSqLe.trans hTel
      have hIH := ih hs_prop
      have hProdNonneg : 0 ≤ ∏ p ∈ s, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) :=
        Finset.prod_nonneg fun _ _ => sq_nonneg _
      have hComb := mul_le_mul hFactorLe hIH hProdNonneg (div_nonneg (by linarith) hDenPos.le)
      have hMatch : 4 * (j : ℝ) - 1 = 4 * (s.card : ℝ) + 3 := by dsimp [j]; push_cast; ring
      have hTop : 4 * (j : ℝ) + 3 = 4 * ((s.card + 1 : ℕ) : ℝ) + 3 := rfl
      calc
        ((a : ℝ) / ((a : ℝ) - 1)) ^ 2 * ∏ p ∈ s, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ≤
            ((4 * (j : ℝ) + 3) / (4 * (j : ℝ) - 1)) * ((4 * (s.card : ℝ) + 3) / 3) := hComb
        _ = (4 * ((s.card + 1 : ℕ) : ℝ) + 3) / 3 := by
          rw [hMatch, hTop]
          field_simp
  have hPrimeOdd : ∀ p ∈ m.primeFactors, 3 ≤ p ∧ Odd p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hodd_p : Odd p := hm.of_dvd_nat hdvd
    have hpne2 : p ≠ 2 := fun h2 => by subst h2; exact (Nat.not_even_iff_odd.mpr hodd_p) even_two
    exact ⟨by have := hprime.two_le; omega, hodd_p⟩
  have hSqEuler := pow_le_pow_left₀ (Nat.cast_nonneg _) hEuler 2
  rw [mul_pow, ← Finset.prod_pow] at hSqEuler
  exact hSqEuler.trans (mul_le_mul_of_nonneg_left (hOddSet m.primeFactors hPrimeOdd) (sq_nonneg _))

end PythagoreanBandExtensions
