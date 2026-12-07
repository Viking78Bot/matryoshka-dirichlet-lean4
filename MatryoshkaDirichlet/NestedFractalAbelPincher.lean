import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-!
# Nested Two-Level ("Pincher-in-Pincher") Abel–Cesàro Coupling & Concave Weight Telescoping

Formalizes three unconditional theorems (`0 sorryAx`) showing what happens when the
Dual-Weight Abel Pincher is iterated to a second nested level ("тиски в тисках") via
second-order Cesàro sums `S₂(k) = ∑_{i ≤ k} A_i`:

1. `second_order_abel_cesaro_identity`: Exact two-level nested Abel identity for any
   weights `w : ℕ → ℝ` and complex sequence `u : ℕ → ℂ` (`M ≥ 2`):
   defining `A k := ∑ j ∈ range (k + 1), u (j + 1)` and `C₂ k := ∑ i ∈ range (k + 1), A i`,
   `∑_{k ∈ range M} w (k + 1) * u (k + 1) =
      w M * A (M - 1) - (w M - w (M - 1)) * C₂ (M - 2) +
      ∑_{k ∈ range (M - 2)} (w (k + 3) - 2 * w (k + 2) + w (k + 1)) * C₂ k`.
2. `concave_second_diff_telescoping`: Whenever increments `d(k) = w(k + 2) - w(k + 1)` are
   monotonically non-increasing (`d(k + 1) ≤ d(k)`, as holds for the concave power
   `w(n) = n^{2σ - 1}` when `1 / 2 < σ < 1` since `0 < 2σ - 1 < 1`), every negative second
   difference `-(w(k + 3) - 2 w(k + 2) + w(k + 1)) = d(k) - d(k + 1) ≥ 0` has constant sign
   and their sum telescopes identically to `d(0) - d(M - 2)` (bounded uniformly by `w(2) - w(1)`
   independently of `M`!).
3. `nested_cesaro_pincher_bound`: Under non-negative decreasing increments `0 ≤ d(k + 1) ≤ d(k)`,
   if the terminal partial sum satisfies `‖A(M - 1)‖ ≤ δ` and every Cesàro sum satisfies
   `‖C₂(k)‖ ≤ B_ces` (`k ≤ M - 2`), then
   `‖∑_{k ∈ range M} w(k + 1) * u(k + 1)‖ ≤ |w M| * δ + (w 2 - w 1) * B_ces` —
   collapsing the weight factor from `w(M) - w(1) ~ M^{2σ - 1}` down to the `O(1)` constant
   `w(2) - w(1) = 2^{2σ - 1} - 1 < 1`!
-/

namespace NestedFractalAbelPincher

open Finset
open scoped BigOperators

/-- First-level Abel helper on `range M` (`M ≥ 1`). -/
private lemma abel_level_one (w : ℕ → ℝ) (v : ℕ → ℂ) :
    ∀ M : ℕ, 1 ≤ M →
      (∑ k ∈ Finset.range M, (w (k + 1) : ℂ) * v k) =
        (w M : ℂ) * (∑ j ∈ Finset.range M, v j) -
          ∑ k ∈ Finset.range (M - 1),
            ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), v j) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hSub : m + 1 - 1 = m := by omega
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hSub, Finset.sum_range_succ (f := fun k => (w (k + 1) : ℂ) * v k) m, ih]
    conv_rhs =>
      rw [hm1, Finset.sum_range_succ
        (f := fun k => ((w (k + 2) - w (k + 1) : ℝ) : ℂ) *
          (∑ j ∈ Finset.range (k + 1), v j)) (m - 1)]
    rw [← hm1, show m - 1 + 2 = m + 1 by omega]
    rw [Finset.sum_range_succ (f := v) m, Complex.ofReal_sub]
    ring

/-- Exact Two-Level Nested Abel–Cesàro Identity ("Тиски в тисках"): applies Abel summation a
second time to the partial-sum sequence `A k = ∑_{j < k + 1} u (j + 1)` (`M ≥ 2`). -/
theorem second_order_abel_cesaro_identity (w : ℕ → ℝ) (u : ℕ → ℂ) (M : ℕ) (hM : 2 ≤ M) :
    let A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), u (j + 1)
    let C₂ : ℕ → ℂ := fun k => ∑ i ∈ Finset.range (k + 1), A i
    (∑ k ∈ Finset.range M, (w (k + 1) : ℂ) * u (k + 1)) =
      (w M : ℂ) * A (M - 1) -
        ((w M - w (M - 1) : ℝ) : ℂ) * C₂ (M - 2) +
          ∑ k ∈ Finset.range (M - 2),
            ((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ) * C₂ k := by
  intro A C₂
  have hM1 : 1 ≤ M := by omega
  have h1 := abel_level_one w (fun k => u (k + 1)) M hM1
  have hMSub : M - 1 + 1 = M := by omega
  have hAEq : (∑ j ∈ Finset.range M, u (j + 1)) = A (M - 1) := by
    dsimp [A]; rw [hMSub]
  -- Apply `abel_level_one` to `M - 1 ≥ 1` with shifted weight `dw n := w (n + 1) - w n` and `v := A`
  let dw : ℕ → ℝ := fun n => w (n + 1) - w n
  have hM1Ge : 1 ≤ M - 1 := by omega
  have h2 := abel_level_one dw A (M - 1) hM1Ge
  have hLhs2 :
      (∑ k ∈ Finset.range (M - 1), ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * A k) =
        ∑ k ∈ Finset.range (M - 1), (dw (k + 1) : ℂ) * A k := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp [dw]
  have hC₂Top : (∑ j ∈ Finset.range (M - 1), A j) = C₂ (M - 2) := by
    dsimp [C₂]; rw [show M - 2 + 1 = M - 1 by omega]
  have hDwTop : dw (M - 1) = w M - w (M - 1) := by
    dsimp [dw]; rw [hMSub]
  have hSub2 : M - 1 - 1 = M - 2 := by omega
  rw [hLhs2, hDwTop, hC₂Top, hSub2] at h2
  have hSecondDiff :
      (∑ k ∈ Finset.range (M - 2),
          ((dw (k + 2) - dw (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), A j)) =
        ∑ k ∈ Finset.range (M - 2),
          ((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ) * C₂ k := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp [dw, C₂]
    congr 2
    ring
  rw [hSecondDiff] at h2
  change (∑ k ∈ Finset.range M, (w (k + 1) : ℂ) * u (k + 1)) =
    (w M : ℂ) * (∑ j ∈ Finset.range M, u (j + 1)) -
      ∑ k ∈ Finset.range (M - 1), ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * A k at h1
  rw [h1, hAEq, h2]
  ring

/-- Concave Increment Telescoping: if `d k = w (k + 2) - w (k + 1)` is non-increasing, then
every `-Δ² w(k) = d k - d (k + 1) ≥ 0` and `∑_{k < N} (d k - d (k + 1)) = d 0 - d N`. -/
theorem concave_second_diff_telescoping (w : ℕ → ℝ)
    (hConcave : ∀ k : ℕ, w (k + 3) - w (k + 2) ≤ w (k + 2) - w (k + 1)) :
    (∀ k : ℕ, 0 ≤ -(w (k + 3) - 2 * w (k + 2) + w (k + 1))) ∧
      ∀ N : ℕ,
        (∑ k ∈ Finset.range N, -(w (k + 3) - 2 * w (k + 2) + w (k + 1))) =
          (w 2 - w 1) - (w (N + 2) - w (N + 1)) := by
  refine ⟨fun k => by linarith [hConcave k], ?_⟩
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Two-Level Nested Cesàro Pincher: when `w` has positive non-increasing increments
`0 ≤ w(k + 3) - w(k + 2) ≤ w(k + 2) - w(k + 1)`, the entire interior + boundary Cesàro
weight collapses identically to the constant `w 2 - w 1`! -/
theorem nested_cesaro_pincher_bound (w : ℕ → ℝ) (u : ℕ → ℂ) (M : ℕ) (hM : 2 ≤ M)
    (δ B_ces : ℝ) (_hδ : 0 ≤ δ) (_hB : 0 ≤ B_ces)
    (hIncNN : ∀ k : ℕ, 0 ≤ w (k + 2) - w (k + 1))
    (hConcave : ∀ k : ℕ, w (k + 3) - w (k + 2) ≤ w (k + 2) - w (k + 1))
    (hFinal : ‖∑ j ∈ Finset.range M, u (j + 1)‖ ≤ δ)
    (hCes : ∀ k ≤ M - 2,
      ‖∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), u (j + 1)‖ ≤ B_ces) :
    ‖∑ k ∈ Finset.range M, (w (k + 1) : ℂ) * u (k + 1)‖ ≤
      |w M| * δ + (w 2 - w 1) * B_ces := by
  let A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), u (j + 1)
  let C₂ : ℕ → ℂ := fun k => ∑ i ∈ Finset.range (k + 1), A i
  have hId := second_order_abel_cesaro_identity w u M hM
  dsimp only at hId
  obtain ⟨hNeg2NN, hTele⟩ := concave_second_diff_telescoping w hConcave
  rw [hId]
  have hAM : A (M - 1) = ∑ j ∈ Finset.range M, u (j + 1) := by
    dsimp [A]; rw [show M - 1 + 1 = M by omega]
  have hHead : ‖(w M : ℂ) * A (M - 1)‖ ≤ |w M| * δ := by
    rw [hAM, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hFinal (abs_nonneg _)
  have hBndNN : 0 ≤ w M - w (M - 1) := by
    have h := hIncNN (M - 2)
    rwa [show M - 2 + 2 = M by omega, show M - 2 + 1 = M - 1 by omega] at h
  have hMid : ‖((w M - w (M - 1) : ℝ) : ℂ) * C₂ (M - 2)‖ ≤
      (w M - w (M - 1)) * B_ces := by
    rw [norm_mul, Complex.norm_of_nonneg hBndNN]
    exact mul_le_mul_of_nonneg_left (hCes (M - 2) le_rfl) hBndNN
  have hSumCes :
      ‖∑ k ∈ Finset.range (M - 2),
          ((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ) * C₂ k‖ ≤
        ((w 2 - w 1) - (w M - w (M - 1))) * B_ces := by
    calc
      ‖∑ k ∈ Finset.range (M - 2),
          ((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ) * C₂ k‖
        ≤ ∑ k ∈ Finset.range (M - 2),
            ‖((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ) * C₂ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (M - 2),
            (-(w (k + 3) - 2 * w (k + 2) + w (k + 1))) * B_ces := by
          apply Finset.sum_le_sum
          intro k hk
          have hkLe : k ≤ M - 2 := (Finset.mem_range.mp hk).le
          have hAbs : ‖((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ)‖ =
              -(w (k + 3) - 2 * w (k + 2) + w (k + 1)) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hNeg2NN k])]
          rw [norm_mul, hAbs]
          exact mul_le_mul_of_nonneg_left (hCes k hkLe) (hNeg2NN k)
      _ = (∑ k ∈ Finset.range (M - 2), -(w (k + 3) - 2 * w (k + 2) + w (k + 1))) * B_ces :=
          (Finset.sum_mul _ _ _).symm
      _ = ((w 2 - w 1) - (w M - w (M - 1))) * B_ces := by
          rw [hTele (M - 2), show M - 2 + 2 = M by omega, show M - 2 + 1 = M - 1 by omega]
  have hTri1 := norm_add_le
    ((w M : ℂ) * A (M - 1) - ((w M - w (M - 1) : ℝ) : ℂ) * C₂ (M - 2))
    (∑ k ∈ Finset.range (M - 2),
      ((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ) * C₂ k)
  have hTri2 := norm_sub_le ((w M : ℂ) * A (M - 1)) (((w M - w (M - 1) : ℝ) : ℂ) * C₂ (M - 2))
  linarith [hTri1, hTri2, hHead, hMid, hSumCes]

end NestedFractalAbelPincher
