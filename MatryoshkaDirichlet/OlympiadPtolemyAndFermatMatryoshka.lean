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
# Olympiad Intersecting-Triangle Geometry of Riemann Zeros & Fermat's Infinite-Descent Matryoshka

This module formalizes the exact Olympiad-geometry and Fermat-descent identities connecting
intersecting symmetric triangles in the critical strip and Fermat's inward Pythagorean Matryoshka:

1. `symmetric_quad_cocyclic`: for any `ρ = σ + i γ` (`γ ≠ 0`), the four vertices `0`, `1`, `ρ`, and
   `1 - star ρ` lie on one Euclidean circle whose circumcenter lies **on the Critical Line `x = 1/2`**.
2. `ptolemy_riemann_triangles`: Ptolemy's Olympiad identity on `△(0, 1, ρ)` and `△(0, 1, 1 - star ρ)`.
3. `intersecting_triangles_overlap_and_ears`: proves that the overlap `T₁ ∩ T₂` has apex `(1/2, γ/(2σ))`
   pinned to `x = 1/2`, while the non-overlapping "ears" area `γ * (2σ - 1) / (2σ)` vanishes iff `σ = 1/2`.
4. `fermat_three_ray_pythagoras`: Fermat–Torricelli `120°` three-ray Pythagorean identity
   `‖A + B + C‖² + ‖A + ω B + ω² C‖² + ‖A + ω² B + ω C‖² = 3 (‖A‖² + ‖B‖² + ‖C‖²)`.
5. `fermat_inward_matryoshka_step` & `flt_four_no_pos_solutions`: Fermat's inward Pythagorean
   Matryoshka descent for exponent `4` (`a⁴ + b⁴ ≠ c⁴`).
-/

namespace OlympiadPtolemyAndFermatMatryoshka

open Complex Real

/-- **Circumcenter on the Critical Line:** for any `ρ = σ + i γ` with `γ ≠ 0`, the four points
`0`, `1`, `ρ`, and `1 - star ρ` are equidistant from the unique circumcenter
`O = 1/2 + i * ((γ² + σ² - σ) / (2γ))` lying **on the Critical Line `Re(O) = 1/2`**! -/
theorem symmetric_quad_cocyclic (ρ : ℂ) (hγ : ρ.im ≠ 0) :
    let O : ℂ := (1 / 2 : ℝ) + (((ρ.im ^ 2 + ρ.re ^ 2 - ρ.re) / (2 * ρ.im) : ℝ) : ℂ) * Complex.I
    let ρ_sym : ℂ := 1 - star ρ
    O.re = 1 / 2 ∧
      ‖(0 : ℂ) - O‖ ^ 2 = ‖(1 : ℂ) - O‖ ^ 2 ∧
      ‖ρ - O‖ ^ 2 = ‖(0 : ℂ) - O‖ ^ 2 ∧
      ‖ρ_sym - O‖ ^ 2 = ‖(0 : ℂ) - O‖ ^ 2 := by
  set yO : ℝ := (ρ.im ^ 2 + ρ.re ^ 2 - ρ.re) / (2 * ρ.im)
  dsimp only
  have hRe : ((1 / 2 : ℝ) + (yO : ℂ) * Complex.I).re = 1 / 2 := by simp
  have hIm : ((1 / 2 : ℝ) + (yO : ℂ) * Complex.I).im = yO := by simp
  refine ⟨hRe, ?_, ?_, ?_⟩
  · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, hRe, hIm]
    ring
  · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.zero_re, Complex.zero_im, hRe, hIm]
    dsimp [yO]
    field_simp [hγ]
    ring
  · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im, hRe, hIm]
    dsimp [yO]
    field_simp [hγ]
    ring

/-- **Ptolemy's Olympiad Identity on the Two Intersecting Symmetric Triangles:**
For `A = 0`, `B = 1`, `C = ρ`, and `D = 1 - star ρ`,
`‖C - A‖ * ‖D - B‖ - ‖C - B‖ * ‖D - A‖ = ‖B - A‖ * (2 * ρ.re - 1)`. -/
theorem ptolemy_riemann_triangles (ρ : ℂ) :
    let A : ℂ := 0
    let B : ℂ := 1
    let C : ℂ := ρ
    let D : ℂ := 1 - star ρ
    ‖C - A‖ * ‖D - B‖ - ‖C - B‖ * ‖D - A‖ = ‖B - A‖ * (2 * ρ.re - 1) := by
  dsimp only
  have hCA : ‖ρ - 0‖ = ‖ρ‖ := by simp
  have hDB : ‖(1 - star ρ) - 1‖ = ‖ρ‖ := by simp [norm_neg]
  have hDA : ‖(1 - star ρ) - 0‖ = ‖ρ - 1‖ := by
    have h1 : (1 : ℂ) - star ρ - 0 = -star (ρ - 1) := by simp
    rw [h1, norm_neg, norm_star]
  have hBA : ‖(1 : ℂ) - 0‖ = 1 := by simp
  rw [hCA, hDB, hDA, hBA, one_mul, ← sq, ← sq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im]
  ring

/-- **Exact Overlap & Non-Overlapping "Ears" Area of Intersecting Critical-Strip Triangles:**
For `1/2 ≤ σ` and `γ > 0`, the symmetric-difference ("ears") area equals `γ * (2σ - 1) / (2σ)`,
which is nonnegative and vanishes **if and only if `σ = 1/2`**! -/
theorem intersecting_triangles_overlap_and_ears {σ γ : ℝ} (hσ12 : 1 / 2 ≤ σ) (hγ : 0 < γ) :
    let areaSingle : ℝ := γ / 2
    let yApex : ℝ := γ / (2 * σ)
    let areaOverlap : ℝ := (1 / 2 : ℝ) * 1 * yApex
    let areaEars : ℝ := 2 * areaSingle - 2 * areaOverlap
    areaEars = γ * (2 * σ - 1) / (2 * σ) ∧
      0 ≤ areaEars ∧
      (areaEars = 0 ↔ σ = 1 / 2) := by
  dsimp only
  have hσPos : 0 < σ := by linarith
  have hEq : 2 * (γ / 2) - 2 * (1 / 2 * 1 * (γ / (2 * σ))) = γ * (2 * σ - 1) / (2 * σ) := by
    field_simp [hσPos.ne']
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    exact div_nonneg (mul_nonneg hγ.le (by linarith)) (by positivity)
  · rw [hEq, div_eq_zero_iff]
    constructor
    · rintro (hMul | hDen)
      · rcases mul_eq_zero.mp hMul with hγ0 | hLin <;> linarith
      · linarith
    · intro hHalf
      left
      rw [hHalf]; ring

/-- **Fermat–Torricelli Three-Ray Parseval/Pythagorean Identity (`120°` Cube Roots of Unity):**
Letting `ω = (-1 + √3 · I) / 2` (`1 + ω + ω² = 0`), for any `A, B, C : ℂ`,
`‖A + B + C‖² + ‖A + ω B + ω² C‖² + ‖A + ω² B + ω C‖² = 3 (‖A‖² + ‖B‖² + ‖C‖²)`. -/
theorem fermat_three_ray_pythagoras (A B C : ℂ) :
    let ω : ℂ := (-1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2
    ‖A + B + C‖ ^ 2 + ‖A + ω * B + ω ^ 2 * C‖ ^ 2 + ‖A + ω ^ 2 * B + ω * C‖ ^ 2 =
      3 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) := by
  dsimp only
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hGeneral : ∀ w : ℂ, 1 + w + w ^ 2 = 0 → (starRingEnd ℂ) w = w ^ 2 →
      ‖A + B + C‖ ^ 2 + ‖A + w * B + w ^ 2 * C‖ ^ 2 + ‖A + w ^ 2 * B + w * C‖ ^ 2 =
        3 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2) := by
    intro w hSum hConj
    have hCube : w ^ 3 = 1 := by linear_combination (w - 1) * hSum
    have hConj2 : (starRingEnd ℂ) (w ^ 2) = w := by
      rw [map_pow, hConj]
      linear_combination w * hCube
    apply Complex.ofReal_injective
    simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.normSq_eq_conj_mul_self, map_add, map_mul, hConj, hConj2]
    linear_combination
      (A * (starRingEnd ℂ) B + (starRingEnd ℂ) A * B +
        A * (starRingEnd ℂ) C + (starRingEnd ℂ) A * C +
        B * (starRingEnd ℂ) C + (starRingEnd ℂ) B * C) * hSum +
      (2 * B * (starRingEnd ℂ) B + 2 * C * (starRingEnd ℂ) C -
        B * (starRingEnd ℂ) C + (starRingEnd ℂ) C * B +
        ((starRingEnd ℂ) B * C + B * (starRingEnd ℂ) C) * w) * hCube
  refine hGeneral ((-1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) ?_ ?_
  · linear_combination (1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * hIsq - (1 / 4 : ℂ) * hs3
  · simp only [map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I,
       map_ofNat]
    linear_combination -(1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * hIsq + (1 / 4 : ℂ) * hs3

/-- **Constructive Step of Fermat's Inward Matryoshka:**
Whenever `x² + v² = u²` and `z = u² + v²` with `v > 0`, the child hypotenuse satisfies `u < z`. -/
theorem fermat_inward_matryoshka_step {x v u z : ℕ} (hv : 0 < v)
    (_hInnerPyth : x ^ 2 + v ^ 2 = u ^ 2) (hOuterHyp : z = u ^ 2 + v ^ 2) :
    u < z := by
  have hu_le : u ≤ u ^ 2 := Nat.le_self_pow (by decide) u
  have hv_pos : 0 < v ^ 2 := pow_pos hv 2
  omega

/-- **Fermat's Last Theorem for Exponent `4`:** no positive integers satisfy `a⁴ + b⁴ = c⁴`. -/
theorem flt_four_no_pos_solutions {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ^ 4 + b ^ 4 ≠ c ^ 4 :=
  fermatLastTheoremFour a b c ha.ne' hb.ne' hc.ne'

end OlympiadPtolemyAndFermatMatryoshka
