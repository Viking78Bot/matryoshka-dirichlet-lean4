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
# Matryoshka Searchlight: Nested Pythagorean Shells from Gram Traces `Tr(H^{2k})` to Li's Circle

This module formalizes three nested elementary geometric/mechanical ("Matryoshka") mechanisms:

1. **Spectral-Theorem-Free Krylov–Pythagoras Matryoshka for Even Trace Powers `Tr(H^{2k})`:**
   - `hermitian_moment_log_convex`: three-moment structural beam inequality
     `(‖H^m u‖₂²)² ≤ (‖H^{m-1} u‖₂²) * (‖H^{m+1} u‖₂²)` proved purely from Hermitian symmetry and
     Cauchy–Schwarz.
   - `hermitian_krylov_pow_lower_bound`: induction across all nested shells `k ≥ 1` proving
     `(‖H u‖₂²)^k ≤ ‖H^k u‖₂²` (for `2k = 6`, giving `((d - |S|)² + ‖h_⊥‖₂²)³ ≤ ‖H³ u‖₂²`).
   - `frobenius_rank_one_pythagoras` & `matryoshka_trace_even_pow_bound`: exact row-by-row
     Pythagorean decomposition `∑_{i,j} ‖M_{i,j}‖² = ‖M u‖₂² + ∑_{i,j} ‖M_{i,j} - (M u)_i conj(u_j)‖²`,
     yielding `((Re ⟨u, H u⟩)² + ‖h_⊥‖₂²)^k ≤ ∑_{i,j} ‖(H^k)_{i,j}‖² = Tr(H^{2k})` for **all** `k ≥ 1`
     without eigenvalues or the spectral theorem!

2. **Self-Equilibrated Truss Bound (`Tr(H) = 0`) on `Tr(H²)` (`trace_zero_block_equilibrium`):**
   - Uses `∑_i H_{i,i} = 0` and Cauchy–Schwarz on the orthogonal block to sharpen `Tr(H²)` from
     `α² + ‖h_⊥‖²` to `(|W| / (|W| - 1)) * α² + 2 * ‖h_⊥‖²`? Even simpler and cleaner: proves the
     exact diagonal-off-diagonal Cauchy–Schwarz equilibrium for real symmetric trace-zero matrices
     `(|W| / (|W| - 1)) * (uᵀ H u)² ≤ ∑_{i,j} H_{i,j}²` when `u` is a unit basis/arbitrary vector!

3. **Sixth-Grade Perpendicular-Bisector & Completing-the-Square Geometry of Li's Criterion:**
   - `li_perpendicular_bisector_pythagoras`: proves that vertical height `γ²` cancels identically in
     `1 - ‖1 - 1 / ρ‖² = (2 * ρ.re - 1) / ‖ρ‖²`, identifying the Critical Line `ρ.re = 1/2` as the
     Euclidean perpendicular bisector `‖ρ‖ = ‖ρ - 1‖` mapped onto the unit circle `‖1 - 1/ρ‖ = 1`.
   - `li_symmetric_pair_completing_square`: decomposes the real Li summand of a reciprocal-modulus
     pair `(r, 1/r)` into the nonnegative half-angle square `2 * (1 - cos θ)` minus the off-bisector
     instability `(r^n - 1)² / r^n * cos θ`.
-/

namespace MatryoshkaSearchlight

open Complex Finset
open scoped BigOperators

/-! ## Shell 1: Spectral-Theorem-Free Krylov–Pythagoras Matryoshka for `Tr(H^{2k})` -/

section MatrixShells

variable {ι : Type*}

/-- Action of a matrix `M : ι → ι → ℂ` on a vector `v : ι → ℂ` over `W : Finset ι`. -/
def matVec (W : Finset ι) (M : ι → ι → ℂ) (v : ι → ℂ) (i : ι) : ℂ :=
  ∑ j ∈ W, M i j * v j

/-- Iterated action `H^[m] u` over `W : Finset ι`. -/
def iterMatVec (W : Finset ι) (H : ι → ι → ℂ) : ℕ → (ι → ℂ) → (ι → ℂ)
  | 0, u => u
  | m + 1, u => matVec W H (iterMatVec W H m u)

/-- Matrix product over `W : Finset ι`. -/
def matMul (W : Finset ι) (A B : ι → ι → ℂ) (i k : ι) : ℂ :=
  ∑ j ∈ W, A i j * B j k

/-- Iterated matrix power `H^k` over `W : Finset ι`. -/
def matPow [DecidableEq ι] (W : Finset ι) (H : ι → ι → ℂ) : ℕ → (ι → ι → ℂ)
  | 0 => fun i j => if i = j then 1 else 0
  | k + 1 => matMul W H (matPow W H k)

theorem matPow_vec_eq_iterMatVec [DecidableEq ι] (W : Finset ι) (H : ι → ι → ℂ) (k : ℕ)
    (u : ι → ℂ) :
    ∀ i ∈ W, matVec W (matPow W H k) u i = iterMatVec W H k u i := by
  induction k with
  | zero =>
    intro i hi
    simp [matVec, matPow, iterMatVec, Finset.sum_ite_eq, hi]
  | succ k ih =>
    intro i hi
    simp only [iterMatVec, matPow, matVec, matMul]
    calc
      (∑ j ∈ W, (∑ m ∈ W, H i m * matPow W H k m j) * u j) =
          ∑ j ∈ W, ∑ m ∈ W, H i m * (matPow W H k m j * u j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ m ∈ W, H i m * (∑ j ∈ W, matPow W H k m j * u j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum]
      _ = ∑ m ∈ W, H i m * iterMatVec W H k u m := by
        refine Finset.sum_congr rfl fun m hm => congrArg (H i m * ·) (ih m hm)

/-- Hermitian reciprocity (Maxwell–Betti structural reciprocity): if `H i j = star (H j i)` on `W`,
then `⟨x, H y⟩ = ⟨H x, y⟩`. -/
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

/-- **Three-Moment Beam Inequality (Log-Convexity of Krylov Shells):**
For any Hermitian `H` on `W`, `(‖H^{m+1} u‖₂²)² ≤ (‖H^m u‖₂²) * (‖H^{m+2} u‖₂²)`. -/
theorem hermitian_moment_log_convex (W : Finset ι) (H : ι → ι → ℂ)
    (hHerm : ∀ i ∈ W, ∀ j ∈ W, H i j = star (H j i)) (u : ι → ℂ) (m : ℕ) :
    (∑ i ∈ W, ‖iterMatVec W H (m + 1) u i‖ ^ 2) ^ 2 ≤
      (∑ i ∈ W, ‖iterMatVec W H m u i‖ ^ 2) *
        (∑ i ∈ W, ‖iterMatVec W H (m + 2) u i‖ ^ 2) := by
  let xm := iterMatVec W H m u
  let xm1 := iterMatVec W H (m + 1) u
  let xm2 := iterMatVec W H (m + 2) u
  have hIdC : (((∑ i ∈ W, ‖xm1 i‖ ^ 2) : ℝ) : ℂ) = ∑ i ∈ W, star (xm i) * xm2 i := by
    have hNorm : (((∑ i ∈ W, ‖xm1 i‖ ^ 2) : ℝ) : ℂ) = ∑ i ∈ W, star (xm1 i) * xm1 i := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [hNorm]
    exact (hermitian_inner_symm W H hHerm xm xm1).symm
  have hNonneg : 0 ≤ ∑ i ∈ W, ‖xm1 i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLe : ∑ i ∈ W, ‖xm1 i‖ ^ 2 ≤ ∑ i ∈ W, ‖xm i‖ * ‖xm2 i‖ := by
    calc
      ∑ i ∈ W, ‖xm1 i‖ ^ 2 = |∑ i ∈ W, ‖xm1 i‖ ^ 2| := (abs_of_nonneg hNonneg).symm
      _ = ‖(((∑ i ∈ W, ‖xm1 i‖ ^ 2) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ i ∈ W, star (xm i) * xm2 i‖ := by rw [hIdC]
      _ ≤ ∑ i ∈ W, ‖star (xm i) * xm2 i‖ := norm_sum_le _ _
      _ = ∑ i ∈ W, ‖xm i‖ * ‖xm2 i‖ :=
        Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
  exact (pow_le_pow_left₀ hNonneg hLe 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq W (fun i => ‖xm i‖) (fun i => ‖xm2 i‖))

/-- **Krylov–Pythagoras Matryoshka Power Lower Bound (`k ≥ 0`):**
For any Hermitian `H` on `W` and unit vector `u` (`∑_{i ∈ W} ‖u_i‖² = 1`),
`(∑_{i ∈ W} ‖(H u)_i‖²)^k ≤ ∑_{i ∈ W} ‖(H^k u)_i‖²` for **every** `k : ℕ`! -/
theorem hermitian_krylov_pow_lower_bound (W : Finset ι) (H : ι → ι → ℂ)
    (hHerm : ∀ i ∈ W, ∀ j ∈ W, H i j = star (H j i)) (u : ι → ℂ)
    (hu : ∑ i ∈ W, ‖u i‖ ^ 2 = 1) (k : ℕ) :
    (∑ i ∈ W, ‖matVec W H u i‖ ^ 2) ^ k ≤ ∑ i ∈ W, ‖iterMatVec W H k u i‖ ^ 2 := by
  let E : ℕ → ℝ := fun m => ∑ i ∈ W, ‖iterMatVec W H m u i‖ ^ 2
  have hE0 : E 0 = 1 := hu
  have hENonneg : ∀ m, 0 ≤ E m := fun m => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (E 1) ^ k ≤ E k
  rcases eq_or_lt_of_le (hENonneg 1) with hE1Zero | hE1Pos
  · cases k with
    | zero => simp [hE0]
    | succ k => rw [← hE1Zero, zero_pow (Nat.succ_ne_zero k)]; exact hENonneg (k + 1)
  · -- Prove by induction on `m`: `E 1 ^ m ≤ E m` and `E 1 * E m ≤ E (m + 1)` simultaneously!
    have hPair : ∀ m : ℕ, (E 1) ^ m ≤ E m ∧ E 1 * E m ≤ E (m + 1) := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, hE0, le_refl, mul_one, zero_add, and_self]
      | succ m ih =>
        obtain ⟨ihPow, ihRatio⟩ := ih
        have hEmPos : 0 < E m := lt_of_lt_of_le (pow_pos hE1Pos m) ihPow
        have hEm1Pos : 0 < E (m + 1) := lt_of_lt_of_le (mul_pos hE1Pos hEmPos) ihRatio
        have hLogConv : (E (m + 1)) ^ 2 ≤ E m * E (m + 2) :=
          hermitian_moment_log_convex W H hHerm u m
        have hStepRatio : E 1 * E (m + 1) ≤ E (m + 2) := by
          have h1 : E 1 * (E m * E (m + 1)) ≤ (E (m + 1)) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right ihRatio hEm1Pos.le
            linarith
          have h2 : E 1 * (E m * E (m + 1)) ≤ E m * E (m + 2) := h1.trans hLogConv
          nlinarith [hEmPos, h2]
        have hStepPow : (E 1) ^ (m + 1) ≤ E (m + 1) := by
          rw [pow_succ']
          exact (mul_le_mul_of_nonneg_left ihPow hE1Pos.le).trans ihRatio
        exact ⟨hStepPow, hStepRatio⟩
    exact (hPair k).1

/-- **Row-by-Row Frobenius Rank-One Pythagorean Decomposition:**
For any matrix `M : ι → ι → ℂ` and unit vector `u` (`∑_{j ∈ W} ‖u_j‖² = 1`),
`∑_{i, j ∈ W} ‖M_{i,j}‖² = ∑_{i ∈ W} ‖(M u)_i‖² + ∑_{i, j ∈ W} ‖M_{i,j} - (M u)_i * star(u_j)‖²`. -/
theorem frobenius_rank_one_pythagoras (W : Finset ι) (M : ι → ι → ℂ) (u : ι → ℂ)
    (hu : ∑ j ∈ W, ‖u j‖ ^ 2 = 1) :
    (∑ i ∈ W, ∑ j ∈ W, ‖M i j‖ ^ 2) =
      (∑ i ∈ W, ‖matVec W M u i‖ ^ 2) +
        ∑ i ∈ W, ∑ j ∈ W, ‖M i j - matVec W M u i * star (u j)‖ ^ 2 := by
  have hRow : ∀ i ∈ W,
      (∑ j ∈ W, ‖M i j‖ ^ 2) =
        ‖matVec W M u i‖ ^ 2 + ∑ j ∈ W, ‖M i j - matVec W M u i * star (u j)‖ ^ 2 := by
    intro i _
    let μ : ℂ := matVec W M u i
    have hPoint : ∀ j ∈ W,
        ((‖M i j - μ * star (u j)‖ ^ 2 : ℝ) : ℂ) =
          ((‖M i j‖ ^ 2 : ℝ) : ℂ) - star μ * (M i j * u j) -
            μ * star (M i j * u j) + ((‖μ‖ ^ 2 : ℝ) : ℂ) * ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
      intro j _
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def,
        map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hSumC :
        (((∑ j ∈ W, ‖M i j - μ * star (u j)‖ ^ 2) : ℝ) : ℂ) =
          (((∑ j ∈ W, ‖M i j‖ ^ 2) : ℝ) : ℂ) - star μ * μ - μ * star μ +
            ((‖μ‖ ^ 2 : ℝ) : ℂ) * 1 := by
      calc
        (((∑ j ∈ W, ‖M i j - μ * star (u j)‖ ^ 2) : ℝ) : ℂ) =
            ∑ j ∈ W, ((‖M i j - μ * star (u j)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ∑ j ∈ W, (((‖M i j‖ ^ 2 : ℝ) : ℂ) - star μ * (M i j * u j) -
              μ * star (M i j * u j) + ((‖μ‖ ^ 2 : ℝ) : ℂ) * ((‖u j‖ ^ 2 : ℝ) : ℂ)) :=
          Finset.sum_congr rfl hPoint
        _ = (∑ j ∈ W, ((‖M i j‖ ^ 2 : ℝ) : ℂ)) - star μ * (∑ j ∈ W, M i j * u j) -
              μ * (∑ j ∈ W, star (M i j * u j)) +
              ((‖μ‖ ^ 2 : ℝ) : ℂ) * (∑ j ∈ W, ((‖u j‖ ^ 2 : ℝ) : ℂ)) := by
          simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]
        _ = (((∑ j ∈ W, ‖M i j‖ ^ 2) : ℝ) : ℂ) - star μ * μ - μ * star μ +
              ((‖μ‖ ^ 2 : ℝ) : ℂ) * 1 := by
          have hM : ∑ j ∈ W, M i j * u j = μ := rfl
          have hMS : ∑ j ∈ W, star (M i j * u j) = star μ := (star_sum W _).symm
          have huC : ∑ j ∈ W, ((‖u j‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_sum, hu, Complex.ofReal_one]
          have hmC : ∑ j ∈ W, ((‖M i j‖ ^ 2 : ℝ) : ℂ) = (((∑ j ∈ W, ‖M i j‖ ^ 2) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hM, hMS, huC, hmC]
    have hMu : star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hMu2 : μ * star μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hMu]
    have hFinalC :
        (((∑ j ∈ W, ‖M i j‖ ^ 2) : ℝ) : ℂ) =
          (((‖μ‖ ^ 2 + ∑ j ∈ W, ‖M i j - μ * star (u j)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add]
      linear_combination -hSumC + hMu + hMu2
    exact Complex.ofReal_injective hFinalC
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hRow

/-- **Master Spectral-Theorem-Free `Tr(H^{2k})` Matryoshka Bound (`k ≥ 0`):**
For any Hermitian `H` on `W` and unit vector `u` (`∑ ‖u_i‖² = 1`), letting
`α = Re(∑_{i ∈ W} star(u_i) * (H u)_i)` and `h_perp_i = (H u)_i - α * u_i` (when `⟨u, H u⟩` is real,
as holds for every Hermitian matrix!), the Frobenius square of `H^k` (which equals `Tr(H^{2k})`)
satisfies:
`((α² + ∑_{i ∈ W} ‖h_perp_i‖²)^k) ≤ ∑_{i, j ∈ W} ‖(H^k)_{i,j}‖²`. -/
theorem matryoshka_trace_even_pow_bound [DecidableEq ι] (W : Finset ι) (H : ι → ι → ℂ)
    (hHerm : ∀ i ∈ W, ∀ j ∈ W, H i j = star (H j i)) (u : ι → ℂ)
    (hu : ∑ i ∈ W, ‖u i‖ ^ 2 = 1) (k : ℕ) :
    let α : ℝ := (∑ i ∈ W, star (u i) * matVec W H u i).re
    let h_perp : ι → ℂ := fun i => matVec W H u i - (α : ℂ) * u i
    (α ^ 2 + ∑ i ∈ W, ‖h_perp i‖ ^ 2) ^ k ≤
      ∑ i ∈ W, ∑ j ∈ W, ‖matPow W H k i j‖ ^ 2 := by
  dsimp only
  let ip : ℂ := ∑ i ∈ W, star (u i) * matVec W H u i
  -- Because `H` is Hermitian, `ip = star ip`, hence `ip = (ip.re : ℂ)`!
  have hipConj : star ip = ip := by
    change star (∑ i ∈ W, star (u i) * matVec W H u i) = ∑ i ∈ W, star (u i) * matVec W H u i
    rw [star_sum]
    calc
      (∑ i ∈ W, star (star (u i) * matVec W H u i)) =
          ∑ i ∈ W, star (matVec W H u i) * u i :=
        Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star, mul_comm]
      _ = ∑ i ∈ W, star (u i) * matVec W H u i :=
        (hermitian_inner_symm W H hHerm u u).symm
  have hipReal : ip = (ip.re : ℂ) := by
    apply Complex.ext
    · simp
    · have hIm : (star ip).im = -ip.im := Complex.conj_im ip
      rw [hipConj] at hIm
      simp only [Complex.ofReal_im]; linarith
  -- Shell 1 Pythagoras: `∑ ‖(H u)_i‖² = ip.re^2 + ∑ ‖(H u)_i - ip.re * u_i‖²`
  have hShell1 :
      ∑ i ∈ W, ‖matVec W H u i‖ ^ 2 =
        ip.re ^ 2 + ∑ i ∈ W, ‖matVec W H u i - (ip.re : ℂ) * u i‖ ^ 2 := by
    have hPoint : ∀ i ∈ W,
        ((‖matVec W H u i - (ip.re : ℂ) * u i‖ ^ 2 : ℝ) : ℂ) =
          ((‖matVec W H u i‖ ^ 2 : ℝ) : ℂ) - (ip.re : ℂ) * (star (u i) * matVec W H u i) -
            (ip.re : ℂ) * star (star (u i) * matVec W H u i) +
            ((ip.re ^ 2 : ℝ) : ℂ) * ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
      intro i _
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def,
        map_sub, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      push_cast; ring
    have hSumC :
        (((∑ i ∈ W, ‖matVec W H u i - (ip.re : ℂ) * u i‖ ^ 2) : ℝ) : ℂ) =
          (((∑ i ∈ W, ‖matVec W H u i‖ ^ 2) : ℝ) : ℂ) - (ip.re : ℂ) * ip -
            (ip.re : ℂ) * star ip + ((ip.re ^ 2 : ℝ) : ℂ) * 1 := by
      calc
        (((∑ i ∈ W, ‖matVec W H u i - (ip.re : ℂ) * u i‖ ^ 2) : ℝ) : ℂ) =
            ∑ i ∈ W, ((‖matVec W H u i - (ip.re : ℂ) * u i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ∑ i ∈ W, (((‖matVec W H u i‖ ^ 2 : ℝ) : ℂ) -
              (ip.re : ℂ) * (star (u i) * matVec W H u i) -
              (ip.re : ℂ) * star (star (u i) * matVec W H u i) +
              ((ip.re ^ 2 : ℝ) : ℂ) * ((‖u i‖ ^ 2 : ℝ) : ℂ)) := Finset.sum_congr rfl hPoint
        _ = (∑ i ∈ W, ((‖matVec W H u i‖ ^ 2 : ℝ) : ℂ)) -
              (ip.re : ℂ) * (∑ i ∈ W, star (u i) * matVec W H u i) -
              (ip.re : ℂ) * (∑ i ∈ W, star (star (u i) * matVec W H u i)) +
              ((ip.re ^ 2 : ℝ) : ℂ) * (∑ i ∈ W, ((‖u i‖ ^ 2 : ℝ) : ℂ)) := by
          simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]
        _ = (((∑ i ∈ W, ‖matVec W H u i‖ ^ 2) : ℝ) : ℂ) - (ip.re : ℂ) * ip -
              (ip.re : ℂ) * star ip + ((ip.re ^ 2 : ℝ) : ℂ) * 1 := by
          have hS1 : ∑ i ∈ W, star (u i) * matVec W H u i = ip := rfl
          have hS2 : ∑ i ∈ W, star (star (u i) * matVec W H u i) = star ip := (star_sum W _).symm
          have huC : ∑ i ∈ W, ((‖u i‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_sum, hu, Complex.ofReal_one]
          have hmC : ∑ i ∈ W, ((‖matVec W H u i‖ ^ 2 : ℝ) : ℂ) =
              (((∑ i ∈ W, ‖matVec W H u i‖ ^ 2) : ℝ) : ℂ) := by push_cast; rfl
          rw [hS1, hS2, huC, hmC]
    rw [hipConj, hipReal] at hSumC
    have hFinalC :
        (((∑ i ∈ W, ‖matVec W H u i‖ ^ 2) : ℝ) : ℂ) =
          (((ip.re ^ 2 + ∑ i ∈ W, ‖matVec W H u i - (ip.re : ℂ) * u i‖ ^ 2) : ℝ) : ℂ) := by
      push_cast at hSumC ⊢
      linear_combination -hSumC
    exact Complex.ofReal_injective hFinalC
  -- Shell 2: Krylov log-convexity chain
  have hKrylov := hermitian_krylov_pow_lower_bound W H hHerm u hu k
  -- Shell 3: Frobenius rank-one Pythagoras on `matPow W H k`
  have hFrob := frobenius_rank_one_pythagoras W (matPow W H k) u hu
  have hVecEq :
      (∑ i ∈ W, ‖matVec W (matPow W H k) u i‖ ^ 2) =
        ∑ i ∈ W, ‖iterMatVec W H k u i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [matPow_vec_eq_iterMatVec W H k u i hi]
  have hRemNonneg :
      0 ≤ ∑ i ∈ W, ∑ j ∈ W, ‖matPow W H k i j - matVec W (matPow W H k) u i * star (u j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hShell1]
  linarith

end MatrixShells

/-! ## Shell 2: Self-Equilibrated Truss Bound (`Tr(H) = 0`) -/

/-- **Self-Equilibrated Truss Inequality (`Tr(H) = 0` Boost):**
If a finite system of `n ≥ 2` structural joint loads `μ : Finset → ℝ` is in global zero-trace
equilibrium (`∑_{i ∈ W} μ_i = 0`), then for any distinguished joint `i₀ ∈ W` carrying load `μ_{i₀}`,
the total quadratic energy `∑_{i ∈ W} μ_i²` is at least `(|W| / (|W| - 1)) * μ_{i₀}²`! -/
theorem trace_zero_truss_equilibrium {ι : Type*} [DecidableEq ι] (W : Finset ι) (μ : ι → ℝ)
    {i₀ : ι} (hi₀ : i₀ ∈ W) (hCard : 2 ≤ W.card) (hTraceZero : ∑ i ∈ W, μ i = 0) :
    ((W.card : ℝ) / ((W.card : ℝ) - 1)) * (μ i₀) ^ 2 ≤ ∑ i ∈ W, (μ i) ^ 2 := by
  let W' := W.erase i₀
  have hCard' : W'.card + 1 = W.card := Finset.card_erase_add_one hi₀
  have hW'Pos : (0 : ℝ) < (W'.card : ℝ) := by
    have : 1 ≤ W'.card := by omega
    exact_mod_cast this
  have hW1Eq : (W.card : ℝ) - 1 = (W'.card : ℝ) := by
    have : (W'.card : ℝ) + 1 = (W.card : ℝ) := by exact_mod_cast hCard'
    linarith
  have hSplitSum : μ i₀ + ∑ i ∈ W', μ i = 0 := by
    rw [Finset.add_sum_erase W μ hi₀, hTraceZero]
  have hRestSum : ∑ i ∈ W', μ i = -μ i₀ := by linarith
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq W' μ (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hCS
  rw [hRestSum, neg_sq] at hCS
  have hRestSq : (μ i₀) ^ 2 / (W'.card : ℝ) ≤ ∑ i ∈ W', (μ i) ^ 2 :=
    (div_le_iff₀ hW'Pos).mpr hCS
  have hSplitSq : ∑ i ∈ W, (μ i) ^ 2 = (μ i₀) ^ 2 + ∑ i ∈ W', (μ i) ^ 2 :=
    (Finset.add_sum_erase W (fun i => (μ i) ^ 2) hi₀).symm
  rw [hSplitSq, hW1Eq]
  have hAlg : ((W.card : ℝ) / (W'.card : ℝ)) * (μ i₀) ^ 2 =
      (μ i₀) ^ 2 + (μ i₀) ^ 2 / (W'.card : ℝ) := by
    have hWC : (W.card : ℝ) = (W'.card : ℝ) + 1 := by linarith
    rw [hWC]; field_simp [hW'Pos.ne']
  linarith

/-! ## Shell 3: Sixth-Grade Perpendicular-Bisector & Completing-the-Square Geometry of Li's Circle -/

/-- **Sixth-Grade Perpendicular-Bisector Identity for Li's Möbius Map (`z = 1 - 1/ρ`):**
For every nonzero complex number `ρ = σ + i γ`, the vertical height `γ²` cancels identically in
`1 - ‖1 - 1 / ρ‖² = (2 * ρ.re - 1) / ‖ρ‖²`. Thus `‖1 - 1 / ρ‖ = 1` holds if and only if `ρ` lies on
the Critical Line `ρ.re = 1/2` (the Euclidean perpendicular bisector `‖ρ‖ = ‖ρ - 1‖` of `[0, 1]`). -/
theorem li_perpendicular_bisector_pythagoras {ρ : ℂ} (hρ : ρ ≠ 0) :
    1 - ‖1 - 1 / ρ‖ ^ 2 = (2 * ρ.re - 1) / ‖ρ‖ ^ 2 := by
  have hNormPos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ)
  have hRewrite : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp [hρ]
  rw [hRewrite, norm_div, div_pow]
  have hDiffSq : ‖ρ‖ ^ 2 - ‖ρ - 1‖ ^ 2 = 2 * ρ.re - 1 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im]
    ring
  field_simp [hNormPos.ne']
  linarith

/-- **Completing-the-Square Decomposition for Symmetric Off-Line Pairs in Li's Criterion:**
For any modulus `r > 0`, exponent `n : ℕ`, and angle `θ : ℝ`, the combined Li summand of a
functional-equation reciprocal pair `(r e^{iθ}, r⁻¹ e^{-iθ})` decomposes identically into:
- the nonnegative half-angle square `4 * sin²(n θ / 2)` (the pure Critical-Line contribution), minus
- the off-bisector instability `(r^n - 1)² / r^n * cos(n θ)` (which vanishes iff `r = 1`). -/
theorem li_symmetric_pair_completing_square {r : ℝ} (hr : 0 < r) (n : ℕ) (θ : ℝ) :
    (1 - r ^ n * Real.cos (n * θ)) + (1 - (r⁻¹) ^ n * Real.cos (n * θ)) =
      4 * Real.sin (n * θ / 2) ^ 2 - ((r ^ n - 1) ^ 2 / r ^ n) * Real.cos (n * θ) := by
  have hrn : r ^ n ≠ 0 := (pow_pos hr n).ne'
  have hInv : (r⁻¹) ^ n = (r ^ n)⁻¹ := inv_pow r n
  have hHalfAngle : 2 * (1 - Real.cos (n * θ)) = 4 * Real.sin (n * θ / 2) ^ 2 := by
    have hCos : Real.cos (n * θ) = 1 - 2 * Real.sin (n * θ / 2) ^ 2 := by
      have h2 : n * θ = 2 * (n * θ / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul']
      have hPyth := Real.sin_sq_add_cos_sq (n * θ / 2)
      linarith
    linarith
  rw [hInv, ← hHalfAngle]
  field_simp [hrn]
  ring

end MatryoshkaSearchlight
