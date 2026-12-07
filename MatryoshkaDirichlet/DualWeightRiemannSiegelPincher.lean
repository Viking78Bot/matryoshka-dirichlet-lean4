import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.Basic

/-!
# Dual-Weight Riemann–Siegel Abel Coupling & Partial-Sum Pincher

Formalizes three unconditional theorems (`0 sorryAx`) exposing the structural coupling
between the forward compressed sum `A_M = ∑_{n = 1}^M n^{-σ - it}` and the dual reflected
conjugate sum `B*_M = ∑_{n = 1}^M n^{-(1 - σ) - it}` (`1 / 2 < σ < 1`):

1. `dual_weight_abel_coupling_identity`: Because both sums share the **exact same phase
   sequence** `u_n = n^{-σ - it}` related by the monotone multiplier `w_n = n^{2σ - 1}`,
   for every sequence `u : ℕ → ℂ`, exponent `α : ℝ`, and cutoff `M ≥ 1`:
   `∑_{k ∈ range M} ((k + 1 : ℝ)^α : ℂ) * u (k + 1) =
      ((M : ℝ)^α : ℂ) * (∑_{j ∈ range M} u (j + 1)) -
      ∑_{k ∈ range (M - 1)} (((k + 2 : ℝ)^α - (k + 1 : ℝ)^α : ℝ) : ℂ) * (∑_{j ∈ range (k + 1)} u (j + 1))`.
2. `dual_weight_increments_pos_and_sum`: For `α = 2σ - 1 > 0` (`σ > 1/2`) and `M ≥ 1`, every
   Abel weight `(k + 2)^α - (k + 1)^α` is strictly positive and their sum telescopes
   identically to `M^α - 1`.
3. `dual_weight_pincher_lower_bound`: If `σ > 1/2`, `M ≥ 2`, and every intermediate partial sum
   `A_{k+1} = ∑_{j ≤ k} u_{j+1}` has norm bounded by `K_max` while the final sum satisfies
   `‖A_M‖ ≤ δ`, then the dual weighted sum is trapped inside
   `‖B*_M‖ ≤ M^{2σ - 1} · δ + (M^{2σ - 1} - 1) · K_max`.
   Equivalently, any simultaneous spike of `‖B*_M‖` against a dip `‖A_M‖ ≤ δ` forces an
   intermediate partial sum `A_{k+1}` (`k + 1 < M`) to exceed
   `(‖B*_M‖ - M^{2σ - 1} · δ) / (M^{2σ - 1} - 1)`.
-/

namespace DualWeightRiemannSiegelPincher

open Finset
open scoped BigOperators

/-- Exact Abel coupling between `∑_{n=1}^M w_n u_n` and the partial sums `P_k = ∑_{j=1}^k u_j`
for any weight sequence `w : ℕ → ℝ` and complex phases `u : ℕ → ℂ` (`M ≥ 1`). -/
theorem dual_weight_abel_coupling_general (w : ℕ → ℝ) (u : ℕ → ℂ) :
    ∀ M : ℕ, 1 ≤ M →
      (∑ k ∈ Finset.range M, (w (k + 1) : ℂ) * u (k + 1)) =
        (w M : ℂ) * (∑ j ∈ Finset.range M, u (j + 1)) -
          ∑ k ∈ Finset.range (M - 1),
            ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), u (j + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hSub : m + 1 - 1 = m := by omega
    rw [hSub, Finset.sum_range_succ (f := fun k => (w (k + 1) : ℂ) * u (k + 1)) m, ih]
    have hm1 : m = (m - 1) + 1 := by omega
    conv_rhs =>
      rw [hm1, Finset.sum_range_succ
        (f := fun k => ((w (k + 2) - w (k + 1) : ℝ) : ℂ) *
          (∑ j ∈ Finset.range (k + 1), u (j + 1))) (m - 1)]
    rw [← hm1]
    rw [show m - 1 + 2 = m + 1 by omega]
    rw [Finset.sum_range_succ (f := fun j => u (j + 1)) m, Complex.ofReal_sub]
    ring

/-- Positivity and exact telescoping of the dual-weight increments `(k + 2)^{2σ - 1} - (k + 1)^{2σ - 1}`
for `σ > 1 / 2` and `M ≥ 1`. -/
theorem dual_weight_increments_pos_and_sum (σ : ℝ) (hσ : 1 / 2 < σ) :
    (∀ k : ℕ, 0 < ((k + 2 : ℕ) : ℝ) ^ (2 * σ - 1) - ((k + 1 : ℕ) : ℝ) ^ (2 * σ - 1)) ∧
      ∀ M : ℕ, 1 ≤ M →
        (∑ k ∈ Finset.range (M - 1),
          (((k + 2 : ℕ) : ℝ) ^ (2 * σ - 1) - ((k + 1 : ℕ) : ℝ) ^ (2 * σ - 1))) =
          (M : ℝ) ^ (2 * σ - 1) - 1 := by
  have hExpPos : 0 < 2 * σ - 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro k
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hLt : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 < k + 2)
    have hPow := Real.rpow_lt_rpow h1.le hLt hExpPos
    linarith
  · intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      have hSub : m + 1 - 1 = m := by omega
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hSub, hm1, Finset.sum_range_succ]
      rw [← hm1, ih]
      rw [show m - 1 + 2 = m + 1 by omega]
      ring

/-- Dual-Weight Pincher Inequality: if the terminal sum has norm `‖A_M‖ ≤ δ` while all
intermediate partial sums `A_1, ..., A_{M-1}` have norm `≤ K_max` (`σ > 1/2`, `M ≥ 1`), then
`‖B*_M‖ ≤ M^{2σ - 1} * δ + (M^{2σ - 1} - 1) * K_max`. -/
theorem dual_weight_pincher_upper_bound (σ δ K_max : ℝ) (hσ : 1 / 2 < σ)
    (_hδ : 0 ≤ δ) (_hK : 0 ≤ K_max) (M : ℕ) (hM : 1 ≤ M) (u : ℕ → ℂ)
    (hFinal : ‖∑ j ∈ Finset.range M, u (j + 1)‖ ≤ δ)
    (hInter : ∀ k < M - 1, ‖∑ j ∈ Finset.range (k + 1), u (j + 1)‖ ≤ K_max) :
    ‖∑ k ∈ Finset.range M, ((((k + 1 : ℕ) : ℝ) ^ (2 * σ - 1) : ℝ) : ℂ) * u (k + 1)‖ ≤
      (M : ℝ) ^ (2 * σ - 1) * δ + ((M : ℝ) ^ (2 * σ - 1) - 1) * K_max := by
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ (2 * σ - 1)
  have hAbel := dual_weight_abel_coupling_general w u M hM
  obtain ⟨hIncPos, hIncSum⟩ := dual_weight_increments_pos_and_sum σ hσ
  have hwMNN : 0 ≤ w M := by dsimp [w]; positivity
  rw [hAbel]
  have hTri1 :
      ‖(w M : ℂ) * (∑ j ∈ Finset.range M, u (j + 1)) -
          ∑ k ∈ Finset.range (M - 1),
            ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), u (j + 1))‖ ≤
        ‖(w M : ℂ) * (∑ j ∈ Finset.range M, u (j + 1))‖ +
          ‖∑ k ∈ Finset.range (M - 1),
            ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), u (j + 1))‖ :=
    norm_sub_le _ _
  have hHead : ‖(w M : ℂ) * (∑ j ∈ Finset.range M, u (j + 1))‖ ≤ (M : ℝ) ^ (2 * σ - 1) * δ := by
    rw [norm_mul, Complex.norm_of_nonneg hwMNN]
    exact mul_le_mul_of_nonneg_left hFinal hwMNN
  have hTail :
      ‖∑ k ∈ Finset.range (M - 1),
          ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), u (j + 1))‖ ≤
        ((M : ℝ) ^ (2 * σ - 1) - 1) * K_max := by
    calc
      ‖∑ k ∈ Finset.range (M - 1),
          ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), u (j + 1))‖
        ≤ ∑ k ∈ Finset.range (M - 1),
            ‖((w (k + 2) - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), u (j + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (M - 1), (w (k + 2) - w (k + 1)) * K_max := by
          apply Finset.sum_le_sum
          intro k hk
          have hPosK : 0 ≤ w (k + 2) - w (k + 1) := (hIncPos k).le
          rw [norm_mul, Complex.norm_of_nonneg hPosK]
          exact mul_le_mul_of_nonneg_left (hInter k (Finset.mem_range.mp hk)) hPosK
      _ = (∑ k ∈ Finset.range (M - 1), (w (k + 2) - w (k + 1))) * K_max :=
          (Finset.sum_mul _ _ _).symm
      _ = ((M : ℝ) ^ (2 * σ - 1) - 1) * K_max := by
          dsimp [w]
          rw [hIncSum M hM]
  exact hTri1.trans (add_le_add hHead hTail)

end DualWeightRiemannSiegelPincher
