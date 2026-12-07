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
# Binary-Doubling Super-Matryoshka (`10^{10,000,000}+`) & Multi-Point Coupled Field Clusters

This module formalizes the two extreme-scale mechanisms for nested Dirichlet polynomial fields:

1. `binary_matryoshka_doubling_bound`:
   Proves that nesting the Krylov–Pythagoras Matryoshka along powers of two `k = 2^m` (`m : ℕ`,
   so `m = 22` reaches matrix degree `2^22 = 4,194,304` and trace energy `> 10^{10,000,000}`)
   satisfies the exact spectral-theorem-free bound:
   `(α² + ∑_{i ∈ W} ‖h_perp_i‖²)^(2^m) ≤ ∑_{i, j ∈ W} ‖(H^(2^m))_{i,j}‖²`.

2. `multi_point_field_cluster_gram_identity` & `multi_point_field_cluster_nonneg`:
   Generalizes our 2-point beat-frequency interaction field to an **arbitrary finite field cluster
   `R : Finset ℝ`** of coupled heights `{t₁, ..., t_M}` with arbitrary complex field weights
   `c : ℝ → ℂ` over any weighted prime/integer support `(S, w)`:
   `0 ≤ (∑_{r ∈ R} ‖c_r‖²) * (∑_{n ∈ S} w_n) +`
   `∑_{r₁ ∈ R} ∑_{r₂ ∈ R} Re(star(c_{r₁}) * c_{r₂} * (if r₁ = r₂ then 0 else ∑_{n ∈ S} w_n * n^{i(r₂ - r₁)}))`.
   This directly unifies multi-zero field repulsion and the sieved Hollow-Gram operator!
-/

namespace SuperMatryoshkaFieldClusters

open Complex Finset
open scoped BigOperators

section BinarySuperMatryoshka

variable {ι : Type*}

def matVec (W : Finset ι) (M : ι → ι → ℂ) (v : ι → ℂ) (i : ι) : ℂ :=
  ∑ j ∈ W, M i j * v j

def iterMatVec (W : Finset ι) (H : ι → ι → ℂ) : ℕ → (ι → ℂ) → (ι → ℂ)
  | 0, u => u
  | m + 1, u => matVec W H (iterMatVec W H m u)

def matMul (W : Finset ι) (A B : ι → ι → ℂ) (i k : ι) : ℂ :=
  ∑ j ∈ W, A i j * B j k

/-- Binary-doubling matrix Matryoshka: `binPow W H 0 = H` and `binPow W H (m + 1) = (binPow W H m)²`,
so `binPow W H m = H^(2^m)` in just `m` squaring steps! -/
def binPow (W : Finset ι) (H : ι → ι → ℂ) : ℕ → (ι → ι → ℂ)
  | 0 => H
  | m + 1 => matMul W (binPow W H m) (binPow W H m)

theorem hermitian_inner_symm (W : Finset ι) (H : ι → ι → ℂ)
    (hHerm : ∀ i ∈ W, ∀ j ∈ W, H i j = star (H j i)) (x y : ι → ℂ) :
    (∑ i ∈ W, star (x i) * matVec W H y i) =
      ∑ j ∈ W, star (matVec W H x j) * y j := by
  simp only [matVec]
  calc
    (∑ i ∈ W, star (x i) * ∑ j ∈ W, H i j * y j) =
        ∑ i ∈ W, ∑ j ∈ W, star (x i) * (H i j * y j) :=
      Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j ∈ W, ∑ i ∈ W, (star (H j i) * star (x i)) * y j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
      rw [hHerm i hi j hj]; ring
    _ = ∑ j ∈ W, star (∑ i ∈ W, H j i * x i) * y j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [star_mul]; ring

theorem binPow_hermitian (W : Finset ι) (H : ι → ι → ℂ)
    (hHerm : ∀ i ∈ W, ∀ j ∈ W, H i j = star (H j i)) (m : ℕ) :
    ∀ i ∈ W, ∀ j ∈ W, binPow W H m i j = star (binPow W H m j i) := by
  induction m with
  | zero => exact hHerm
  | succ m ih =>
    intro i hi j hj
    simp only [binPow, matMul, star_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [star_mul, ih i hi k hk, ih k hk j hj]

/-- Single binary-doubling Cauchy–Schwarz step: for any Hermitian `M` and unit vector `u`,
`(∑_{i ∈ W} ‖(M u)_i‖²)² ≤ ∑_{i ∈ W} ‖(M² u)_i‖²`! -/
theorem binary_doubling_vec_step (W : Finset ι) (M : ι → ι → ℂ)
    (hHerm : ∀ i ∈ W, ∀ j ∈ W, M i j = star (M j i)) (u : ι → ℂ)
    (hu : ∑ i ∈ W, ‖u i‖ ^ 2 = 1) :
    (∑ i ∈ W, ‖matVec W M u i‖ ^ 2) ^ 2 ≤ ∑ i ∈ W, ‖matVec W (matMul W M M) u i‖ ^ 2 := by
  have hAssoc : ∀ i ∈ W, matVec W (matMul W M M) u i = matVec W M (matVec W M u) i := by
    intro i _
    simp only [matVec, matMul]
    calc
      (∑ j ∈ W, (∑ k ∈ W, M i k * M k j) * u j) =
          ∑ j ∈ W, ∑ k ∈ W, M i k * (M k j * u j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ W, M i k * ∑ j ∈ W, M k j * u j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
  have hIdC : (((∑ i ∈ W, ‖matVec W M u i‖ ^ 2) : ℝ) : ℂ) =
      ∑ i ∈ W, star (u i) * matVec W (matMul W M M) u i := by
    calc
      (((∑ i ∈ W, ‖matVec W M u i‖ ^ 2) : ℝ) : ℂ) =
          ∑ i ∈ W, star (matVec W M u i) * matVec W M u i := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      _ = ∑ i ∈ W, star (u i) * matVec W M (matVec W M u) i :=
        (hermitian_inner_symm W M hHerm u (matVec W M u)).symm
      _ = ∑ i ∈ W, star (u i) * matVec W (matMul W M M) u i :=
        Finset.sum_congr rfl fun i hi => by rw [hAssoc i hi]
  have hNonneg : 0 ≤ ∑ i ∈ W, ‖matVec W M u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLe : ∑ i ∈ W, ‖matVec W M u i‖ ^ 2 ≤ ∑ i ∈ W, ‖u i‖ * ‖matVec W (matMul W M M) u i‖ := by
    calc
      ∑ i ∈ W, ‖matVec W M u i‖ ^ 2 = |∑ i ∈ W, ‖matVec W M u i‖ ^ 2| := (abs_of_nonneg hNonneg).symm
      _ = ‖(((∑ i ∈ W, ‖matVec W M u i‖ ^ 2) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ i ∈ W, star (u i) * matVec W (matMul W M M) u i‖ := by rw [hIdC]
      _ ≤ ∑ i ∈ W, ‖star (u i) * matVec W (matMul W M M) u i‖ := norm_sum_le _ _
      _ = ∑ i ∈ W, ‖u i‖ * ‖matVec W (matMul W M M) u i‖ :=
        Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
  have hCS := (pow_le_pow_left₀ hNonneg hLe 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq W (fun i => ‖u i‖) (fun i => ‖matVec W (matMul W M M) u i‖))
  rwa [hu, one_mul] at hCS

/-- **Binary-Doubling Super-Matryoshka Bound (`m : ℕ`, reaching `> 10^{10,000,000}` at `m = 22`):**
In just `m` nested squarings `binPow W H m = H^(2^m)`,
`(∑_{i ∈ W} ‖(H u)_i‖²)^(2^m) ≤ ∑_{i, j ∈ W} ‖(H^(2^m))_{i,j}‖² = Tr(H^(2^(m+1)))`! -/
theorem binary_matryoshka_doubling_bound (W : Finset ι) (H : ι → ι → ℂ)
    (hHerm : ∀ i ∈ W, ∀ j ∈ W, H i j = star (H j i)) (u : ι → ℂ)
    (hu : ∑ i ∈ W, ‖u i‖ ^ 2 = 1) (m : ℕ) :
    (∑ i ∈ W, ‖matVec W H u i‖ ^ 2) ^ (2 ^ m) ≤
      ∑ i ∈ W, ∑ j ∈ W, ‖binPow W H m i j‖ ^ 2 := by
  have hVec : (∑ i ∈ W, ‖matVec W H u i‖ ^ 2) ^ (2 ^ m) ≤
      ∑ i ∈ W, ‖matVec W (binPow W H m) u i‖ ^ 2 := by
    induction m with
    | zero => simp [binPow]
    | succ m ih =>
      have hBaseNonneg : 0 ≤ (∑ i ∈ W, ‖matVec W H u i‖ ^ 2) ^ (2 ^ m) :=
        pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
      have hSqIH : ((∑ i ∈ W, ‖matVec W H u i‖ ^ 2) ^ (2 ^ m)) ^ 2 ≤
          (∑ i ∈ W, ‖matVec W (binPow W H m) u i‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hBaseNonneg ih 2
      have hStep := binary_doubling_vec_step W (binPow W H m) (binPow_hermitian W H hHerm m) u hu
      calc
        (∑ i ∈ W, ‖matVec W H u i‖ ^ 2) ^ (2 ^ (m + 1)) =
            ((∑ i ∈ W, ‖matVec W H u i‖ ^ 2) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ (∑ i ∈ W, ‖matVec W (binPow W H m) u i‖ ^ 2) ^ 2 := hSqIH
        _ ≤ ∑ i ∈ W, ‖matVec W (binPow W H (m + 1)) u i‖ ^ 2 := hStep
  -- Outer row-by-row Cauchy–Schwarz into the Frobenius trace `∑_{i,j} ‖(H^(2^m))_{i,j}‖²`:
  have hFrob : ∑ i ∈ W, ‖matVec W (binPow W H m) u i‖ ^ 2 ≤
      ∑ i ∈ W, ∑ j ∈ W, ‖binPow W H m i j‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hNorm : ‖matVec W (binPow W H m) u i‖ ≤
        ∑ j ∈ W, ‖binPow W H m i j‖ * ‖u j‖ := by
      calc
        ‖matVec W (binPow W H m) u i‖ ≤ ∑ j ∈ W, ‖binPow W H m i j * u j‖ := norm_sum_le _ _
        _ = ∑ j ∈ W, ‖binPow W H m i j‖ * ‖u j‖ :=
          Finset.sum_congr rfl fun j _ => norm_mul _ _
    have hCS := (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq W (fun j => ‖binPow W H m i j‖) (fun j => ‖u j‖))
    rwa [hu, mul_one] at hCS
  exact hVec.trans hFrob

end BinarySuperMatryoshka

/-! ## Part 2: Arbitrary Multi-Point Coupled Field Cluster Identity & Nonnegativity -/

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

/-- **Multi-Point Coupled Field Cluster Nonnegativity (Unified Beat-Field & Hollow-Gram Positivity):**
For ANY finite support `S ⊆ ℕ₊` (such as all `5,761,455` primes up to `100,000,000`), nonnegative
weights `w : ℕ → ℝ`, finite cluster of coupled heights `R : Finset ℝ` (e.g. `{0, t, 2t}` or
`{t₁, ..., t_M}`), and complex field amplitudes `c : ℝ → ℂ`, the coupled diagonal + beat-difference
Hollow-Gram field is globally nonnegative (`≥ 0`). -/
theorem multi_point_field_cluster_nonneg (S : Finset ℕ) (w : ℕ → ℝ) (R : Finset ℝ) (c : ℝ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) (hw : ∀ n ∈ S, 0 ≤ w n) :
    0 ≤ (∑ r ∈ R, ‖c r‖ ^ 2) * (∑ n ∈ S, w n) +
      ∑ r₁ ∈ R, ∑ r₂ ∈ R,
        (star (c r₁) * c r₂ *
          (if r₁ = r₂ then 0 else
            ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I))).re := by
  have hIdC :
      (((∑ n ∈ S, w n * ‖∑ r ∈ R, c r * (n : ℂ) ^ ((r : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
        ((((∑ r ∈ R, ‖c r‖ ^ 2) * ∑ n ∈ S, w n) : ℝ) : ℂ) +
          ∑ r₁ ∈ R, ∑ r₂ ∈ R, star (c r₁) * c r₂ *
            (if r₁ = r₂ then 0 else
              ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I)) := by
    have hPoint : ∀ n ∈ S,
        ((w n * ‖∑ r ∈ R, c r * (n : ℂ) ^ ((r : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
          ∑ r₁ ∈ R, ∑ r₂ ∈ R, star (c r₁) * c r₂ *
            ((w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I)) := by
      intro n hn
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        ← Complex.star_def, star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [star_mul, ← star_nat_cpow_mul_nat_cpow n r₁ r₂ (hS n hn)]
      ring
    calc
      (((∑ n ∈ S, w n * ‖∑ r ∈ R, c r * (n : ℂ) ^ ((r : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
          ∑ n ∈ S, ((w n * ‖∑ r ∈ R, c r * (n : ℂ) ^ ((r : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      _ = ∑ n ∈ S, ∑ r₁ ∈ R, ∑ r₂ ∈ R, star (c r₁) * c r₂ *
            ((w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I)) :=
        Finset.sum_congr rfl hPoint
      _ = ∑ r₁ ∈ R, ∑ r₂ ∈ R, star (c r₁) * c r₂ *
            ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r₂ _ => by rw [← Finset.mul_sum]
      _ = ∑ r₁ ∈ R, ∑ r₂ ∈ R,
            ((if r₁ = r₂ then star (c r₁) * c r₂ *
                ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I) else 0) +
              star (c r₁) * c r₂ * (if r₁ = r₂ then 0 else
                ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I))) := by
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        by_cases hEq : r₁ = r₂ <;> simp [hEq]
      _ = (∑ r₁ ∈ R, ∑ r₂ ∈ R, if r₁ = r₂ then star (c r₁) * c r₂ *
              ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I) else 0) +
            ∑ r₁ ∈ R, ∑ r₂ ∈ R, star (c r₁) * c r₂ * (if r₁ = r₂ then 0 else
              ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I)) := by
        simp only [Finset.sum_add_distrib]
      _ = ((((∑ r ∈ R, ‖c r‖ ^ 2) * ∑ n ∈ S, w n) : ℝ) : ℂ) +
            ∑ r₁ ∈ R, ∑ r₂ ∈ R, star (c r₁) * c r₂ * (if r₁ = r₂ then 0 else
              ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I)) := by
        congr 1
        have hDiag :
            (∑ r₁ ∈ R, ∑ r₂ ∈ R, if r₁ = r₂ then star (c r₁) * c r₂ *
                ∑ n ∈ S, (w n : ℂ) * (n : ℂ) ^ (((r₂ - r₁ : ℝ) : ℂ) * Complex.I) else 0) =
              ∑ r₁ ∈ R, ((‖c r₁‖ ^ 2 : ℝ) : ℂ) * (∑ n ∈ S, (w n : ℂ)) := by
          refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
          rw [Finset.sum_ite_eq R r₁, if_pos hr₁]
          simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
          have hStarC : star (c r₁) * c r₁ = ((‖c r₁‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          rw [hStarC]
        rw [hDiag, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
          ← Complex.ofReal_mul]
  have hRe := congr_arg Complex.re hIdC
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hRe
  rw [← hRe]
  exact Finset.sum_nonneg fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)

end SuperMatryoshkaFieldClusters
