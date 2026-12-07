import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Master Singularity Funnel: Symmetry Reduction, Real-Axis Shield & Class-II Elimination

Formalizes four unconditional theorems (`0 sorryAx`) showing how all off-line zero
candidates in `ℂ` collapse through successive exclusions to a single dyadic Class-I
resonance condition in the upper-right horn `{1/2 < σ < 1, t > T_min}`:

1. `quadruple_symmetry_reduces_to_upper_right`: For any set `Z ⊆ {0 < Re < 1, Im ≠ 0}`
   closed under conjugation (`star`) and functional reflection (`z ↦ 1 - z`), `Z` lies
   entirely on `Re(z) = 1/2` if and only if the upper-right open quadrant
   `{z ∈ Z | 1 / 2 < z.re ∧ z.re < 1 ∧ 0 < z.im}` is empty.
2. `real_eta_paired_sum_pos`: On the real segment `0 < σ < 1`, every alternating pair
   `(2k + 1)^{-σ} - (2k + 2)^{-σ} > 0`, so every non-empty paired Dirichlet-eta partial
   sum is strictly positive (`0 < ∑_{k < M} ((2k + 1)^{-σ} - (2k + 2)^{-σ})`), explaining
   why `(0, 1)` carries zero real singularities of `ζ`.
3. `class_two_eliminated_at_large_cutoff`: Choosing the Mellin cutoff
   `Y = T ^ (1 / (2 * (σ - 1 / 2)))` (`σ > 1 / 2`, `T ≥ 1`) collapses `Y ^ (1 / 2 - σ) * T ^ (1 / 4)`
   to `T ^ (-1 / 4)`, so whenever `2 * C < T ^ (1 / 4)`, any Class-II critical-line term
   bounded by `C * Y ^ (1 / 2 - σ) * T ^ (1 / 4)` satisfies `‖D_II‖ < 1 / 2`, forcing the
   finite Class-I sum `D_I` (`1 ≤ ‖D_I + D_II‖`) to satisfy `1 / 2 < ‖D_I‖`.
4. `dyadic_pigeonhole_single_resonant_block`: Whenever `1 / 2 ≤ ‖∑_{j ∈ range J} B_j‖` across
   `J ≥ 1` dyadic blocks `B_j = ∑_{n ∈ Ioc (N j) (2 * N j)} c n * n^{-σ - it}` (`1 ≤ N j`, `0 ≤ σ`),
   there exists a single resonant index `j* < J` with block amplitude `≥ 1 / (2 * J)` and
   unweighted `L²` coefficient energy `(1 / (4 * J²)) * (N j*)^{2σ - 1} ≤ ∑ ‖c n‖²`.
-/

namespace MasterSingularityFunnel

open Finset
open scoped BigOperators

/-- Quadruple functional-conjugation symmetry funnel: if `Z ⊆ {0 < Re < 1, Im ≠ 0}` is
closed under `star` (conjugation) and `z ↦ 1 - z`, then every element of `Z` lies on the
critical line `Re(z) = 1 / 2` iff `Z` has no point with `1 / 2 < Re(z) < 1` and `0 < Im(z)`. -/
theorem quadruple_symmetry_reduces_to_upper_right (Z : Set ℂ)
    (hStrip : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0)
    (hConj : ∀ z ∈ Z, star z ∈ Z)
    (hRefl : ∀ z ∈ Z, (1 - z) ∈ Z) :
    (∀ z ∈ Z, z.re = 1 / 2) ↔
      ¬ ∃ w ∈ Z, 1 / 2 < w.re ∧ w.re < 1 ∧ 0 < w.im := by
  constructor
  · rintro hCrit ⟨w, hwZ, hwGt, _, _⟩
    have hEq := hCrit w hwZ
    linarith
  · intro hEmpty z hzZ
    obtain ⟨h0, h1, himNe⟩ := hStrip z hzZ
    by_contra hNeHalf
    -- First ensure `1 / 2 < z₁.re < 1` via reflection `1 - z` if needed
    have hStep1 : ∃ z₁ ∈ Z, 1 / 2 < z₁.re ∧ z₁.re < 1 ∧ z₁.im ≠ 0 := by
      rcases lt_or_gt_of_ne hNeHalf with hLt | hGt
      · refine ⟨1 - z, hRefl z hzZ, ?_, ?_, ?_⟩
        · simp; linarith
        · simp; linarith
        · simp [himNe]
      · exact ⟨z, hzZ, hGt, h1, himNe⟩
    obtain ⟨z₁, hz₁Z, hz₁Gt, hz₁Lt, hz₁Im⟩ := hStep1
    -- Next ensure `0 < w.im` via conjugation `star z₁` if needed
    rcases lt_or_gt_of_ne hz₁Im with hImNeg | hImPos
    · refine hEmpty ⟨star z₁, hConj z₁ hz₁Z, ?_, ?_, ?_⟩
      · simpa using hz₁Gt
      · simpa using hz₁Lt
      · simp; linarith
    · exact hEmpty ⟨z₁, hz₁Z, hz₁Gt, hz₁Lt, hImPos⟩

/-- Strict positivity of paired Dirichlet-eta sums on the real open interval `0 < σ < 1`:
for every `M ≥ 1`, `0 < ∑_{k ∈ range M} ((2k + 1)^{-σ} - (2k + 2)^{-σ})`. -/
theorem real_eta_paired_sum_pos (σ : ℝ) (hσ0 : 0 < σ) (M : ℕ) (hM : 1 ≤ M) :
    0 < ∑ k ∈ Finset.range M,
      (((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
  apply Finset.sum_pos
  · intro k _
    have hPos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hLt : ((2 * k + 1 : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 2)
    have hPowLt : ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) < ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_lt_rpow_of_neg hPos1 hLt (by linarith)
    linarith
  · exact Finset.nonempty_range_iff.mpr (by omega)

/-- Complete deterministic elimination of Class-II at scale `Y = T ^ (1 / (2 * (σ - 1 / 2)))`:
whenever `1 ≤ ‖D_I + D_II‖`, `‖D_II‖ ≤ C * Y ^ (1 / 2 - σ) * T ^ (1 / 4)`, and `2 * C < T ^ (1 / 4)`,
we have `‖D_II‖ < 1 / 2` and `1 / 2 < ‖D_I‖`. -/
theorem class_two_eliminated_at_large_cutoff (D_I D_II : ℂ) (σ T C : ℝ)
    (hσ : 1 / 2 < σ) (hT1 : 1 ≤ T) (_hC : 0 ≤ C)
    (hDet : 1 ≤ ‖D_I + D_II‖)
    (hBoundII : ‖D_II‖ ≤ C * (T ^ (1 / (2 * (σ - 1 / 2)))) ^ (1 / 2 - σ) * T ^ (1 / 4 : ℝ))
    (hLargeT : 2 * C < T ^ (1 / 4 : ℝ)) :
    ‖D_II‖ < 1 / 2 ∧ 1 / 2 < ‖D_I‖ := by
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hDiffPos : 0 < σ - 1 / 2 := by linarith
  have hYExp :
      (T ^ (1 / (2 * (σ - 1 / 2)))) ^ (1 / 2 - σ) * T ^ (1 / 4 : ℝ) =
        T ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_mul hTPos.le, ← Real.rpow_add hTPos]
    congr 1
    have h1 : 1 / (2 * (σ - 1 / 2)) * (1 / 2 - σ) = (-1 / 2 : ℝ) := by
      have hNe : 2 * (σ - 1 / 2) ≠ 0 := by linarith
      rw [div_mul_eq_mul_div, one_mul, div_eq_iff hNe]
      ring
    rw [h1]
    norm_num
  have hTQuarterPos : 0 < T ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hTPos _
  have hInv : T ^ (-1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hTPos]; norm_num
  have hProdLt : C * T ^ (-1 / 4 : ℝ) < 1 / 2 := by
    have hMul : (C * T ^ (-1 / 4 : ℝ)) * T ^ (1 / 4 : ℝ) < (1 / 2) * T ^ (1 / 4 : ℝ) := by
      calc
        (C * T ^ (-1 / 4 : ℝ)) * T ^ (1 / 4 : ℝ)
          = C * (T ^ (-1 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) := by ring
        _ = C := by rw [hInv, mul_one]
        _ < (1 / 2) * T ^ (1 / 4 : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right hMul hTQuarterPos.le
  have hIILt : ‖D_II‖ < 1 / 2 := by
    rw [mul_assoc, hYExp] at hBoundII
    linarith [hBoundII, hProdLt]
  have hTri : 1 ≤ ‖D_I‖ + ‖D_II‖ := hDet.trans (norm_add_le D_I D_II)
  exact ⟨hIILt, by linarith⟩

/-- Dyadic pigeonhole collapse to a single resonant Class-I block: if `J ≥ 1` dyadic blocks
sum to norm `≥ 1 / 2`, at least one block `j* < J` achieves amplitude `≥ 1 / (2 * J)` and
unweighted `L²` coefficient energy `≥ (1 / (4 * J²)) * (N j*)^{2σ - 1}`. -/
theorem dyadic_pigeonhole_single_resonant_block (J : ℕ) (hJ : 1 ≤ J)
    (N : ℕ → ℕ) (hN : ∀ j < J, 1 ≤ N j) (σ t : ℝ) (hσ : 0 ≤ σ) (c : ℕ → ℂ)
    (hSum : (1 / 2 : ℝ) ≤ ‖∑ j ∈ Finset.range J,
      ∑ n ∈ Finset.Ioc (N j) (2 * N j),
        c n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ)))‖) :
    ∃ j < J,
      (1 / (2 * (J : ℝ))) ≤
        ‖∑ n ∈ Finset.Ioc (N j) (2 * N j),
          c n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ)))‖ ∧
      (1 / (4 * (J : ℝ) ^ 2)) * (N j : ℝ) ^ (2 * σ - 1) ≤
        ∑ n ∈ Finset.Ioc (N j) (2 * N j), ‖c n‖ ^ 2 := by
  let s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  let B : ℕ → ℂ := fun j =>
    ∑ n ∈ Finset.Ioc (N j) (2 * N j), c n * (n : ℂ) ^ (-s)
  have hJPos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hPigeon : ∃ j ∈ Finset.range J, (1 / (2 * (J : ℝ))) ≤ ‖B j‖ := by
    by_contra hAllLt
    simp only [not_exists, not_and, not_le] at hAllLt
    have hTri : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range J, ‖B j‖ :=
      hSum.trans (norm_sum_le (Finset.range J) B)
    have hStrict : ∑ j ∈ Finset.range J, ‖B j‖ <
        ∑ _j ∈ Finset.range J, (1 / (2 * (J : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hAllLt
    have hEval : (∑ _j ∈ Finset.range J, (1 / (2 * (J : ℝ)))) = 1 / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hJPos.ne']
    linarith
  obtain ⟨j, hjMem, hjAmp⟩ := hPigeon
  have hjLt : j < J := Finset.mem_range.mp hjMem
  have hNj1 : 1 ≤ N j := hN j hjLt
  have hNjPos : (0 : ℝ) < (N j : ℝ) := by exact_mod_cast hNj1
  let I := Finset.Ioc (N j) (2 * N j)
  have hδNN : 0 ≤ 1 / (2 * (J : ℝ)) := by positivity
  have hTriI : 1 / (2 * (J : ℝ)) ≤ ∑ n ∈ I, ‖c n‖ * ‖(n : ℂ) ^ (-s)‖ := by
    refine hjAmp.trans ((norm_sum_le I _).trans ?_)
    apply Finset.sum_le_sum
    intro n _; rw [norm_mul]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖c n‖) (fun n => ‖(n : ℂ) ^ (-s)‖)
  have hSqLe : (1 / (2 * (J : ℝ))) ^ 2 ≤
      (∑ n ∈ I, ‖c n‖ ^ 2) * (∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2) :=
    (pow_le_pow_left₀ hδNN hTriI 2).trans hCS
  have hWeightLe : ∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2 ≤ (N j : ℝ) ^ (1 - 2 * σ) := by
    have hTerm : ∀ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2 ≤ (N j : ℝ) ^ (-2 * σ) := by
      intro n hn
      simp only [I, Finset.mem_Ioc] at hn
      have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le (N j)) hn.1
      have hnRPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
      have hNLe : (N j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
      have hNorm : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-σ) := by
        have hre : (-s).re = -σ := by simp [s]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnRPos, hre]
      rw [hNorm, ← Real.rpow_natCast, ← Real.rpow_mul hnRPos.le,
        show (-σ) * (2 : ℕ) = -2 * σ by push_cast; ring]
      exact Real.rpow_le_rpow_of_nonpos hNjPos hNLe (by linarith)
    calc
      ∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2
        ≤ ∑ _n ∈ I, (N j : ℝ) ^ (-2 * σ) := Finset.sum_le_sum hTerm
      _ = (I.card : ℝ) * (N j : ℝ) ^ (-2 * σ) := by simp
      _ = (N j : ℝ) * (N j : ℝ) ^ (-2 * σ) := by
          have hcard : I.card = N j := by simp [I]; omega
          rw [hcard]
      _ = (N j : ℝ) ^ (1 - 2 * σ) := by
          nth_rewrite 1 [← Real.rpow_one (N j : ℝ)]
          rw [← Real.rpow_add hNjPos]
          congr 1; ring
  have hProd : 1 / (4 * (J : ℝ) ^ 2) ≤ (∑ n ∈ I, ‖c n‖ ^ 2) * (N j : ℝ) ^ (1 - 2 * σ) := by
    have hEqSq : (1 / (2 * (J : ℝ))) ^ 2 = 1 / (4 * (J : ℝ) ^ 2) := by ring
    rw [← hEqSq]
    exact hSqLe.trans (mul_le_mul_of_nonneg_left hWeightLe
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine ⟨j, hjLt, hjAmp, ?_⟩
  calc
    (1 / (4 * (J : ℝ) ^ 2)) * (N j : ℝ) ^ (2 * σ - 1)
      ≤ ((∑ n ∈ I, ‖c n‖ ^ 2) * (N j : ℝ) ^ (1 - 2 * σ)) * (N j : ℝ) ^ (2 * σ - 1) :=
        mul_le_mul_of_nonneg_right hProd (Real.rpow_nonneg hNjPos.le _)
    _ = (∑ n ∈ I, ‖c n‖ ^ 2) * ((N j : ℝ) ^ (1 - 2 * σ) * (N j : ℝ) ^ (2 * σ - 1)) := by ring
    _ = ∑ n ∈ I, ‖c n‖ ^ 2 := by
        rw [← Real.rpow_add hNjPos, show (1 - 2 * σ) + (2 * σ - 1) = 0 by ring,
          Real.rpow_zero, mul_one]

end MasterSingularityFunnel
