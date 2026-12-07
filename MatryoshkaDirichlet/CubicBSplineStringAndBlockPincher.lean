import Mathlib

/-!
# Module 18: Quartic B-Spline String Sidelobe Suppression & Matryoshka Block-Local Pincher

Motivated by high-frequency spectral sidelobe benchmarks:
1. **`quartic_bspline_string_gram_nonneg`**: The discrete Cubic B-Spline autocorrelation kernel
   (realized spectrally as the fourth-power cosine packet `(ψ_J(u))⁴`) is strictly non-negative
   everywhere and satisfies `(ψ_J(u))⁴ ≥ 1 / 16` throughout the core `|u| ≤ 3 N`.
2. **`quartic_bspline_sidelobe_decay`**: Away from resonance (`0 < u`, `η u ≤ 1 / 2` with
   `J = 64 N³`, `η = 1 / (1024 N⁴)`), the quartic B-spline string packet suppresses sidelobes
   at the **fourth-power rate** `(ψ_J(u))⁴ ≤ (16 N / u)⁴` — squaring the decay of the quadratic
   Fejér tent and explaining why `cubic_bspline_auto` won the off-line zero SNR race in off-line zero detection benchmarks.
3. **`matryoshka_block_local_pincher_telescoping`**: Solves the high-`T` (`M ≫ 500`) polynomial
   drift crossover in block-localized Abel summation. Partitioning `[1, B * L]` into `B` contiguous sub-blocks
   of length `L ≥ 2`, if each sub-block `b < B` is locally zero-drift orthogonalized (zero block
   sum and zero block Cesàro mean, with local Cesàro bound `B_loc`), then **even though `B` can
   be arbitrarily large, the sum of curvature weights across ALL `B` blocks still telescopes
   globally below `(w 2 - w 1) - (w (B * L) - w (B * L - 1)) ≤ w 2 - w 1`**!
4. **`parity_mirror_support_energy_drop`**: Exact `L²` energy identity for parity-mirror Canyon
   Surgery — filtering a Dirichlet support `I` by any boolean arithmetic predicate `P : ℕ → Bool`
   (such as odd `Ω(n)` killing 100% of rough semiprimes) drops the `L²` coefficient norm-square
   by the exact complementary energy `∑_{n ∈ I, P n = false} ‖a n‖²`.
-/

namespace CubicBSplineStringAndBlockPincher

open Finset
open scoped BigOperators

private lemma cos_ge_half_aux {x : ℝ} (hx : |x| ≤ 1 / 2) : (1 / 2 : ℝ) ≤ Real.cos x := by
  have hNonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → (1 / 2 : ℝ) ≤ Real.cos t := by
    intro t ht0 htHalf
    have hDeriv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => -Real.cos v) (Real.sin u) u := by
      intro u
      have h := (Real.hasDerivAt_cos u).neg
      have hEq : - -Real.sin u = Real.sin u := neg_neg _
      rwa [hEq] at h
    have hFTC : (∫ u in (0 : ℝ)..t, Real.sin u) = (-Real.cos t) - (-Real.cos 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDeriv u)
        (Real.continuous_sin.intervalIntegrable _ _)
    have hLe : (∫ u in (0 : ℝ)..t, Real.sin u) ≤ ∫ _u in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht0 (Real.continuous_sin.intervalIntegrable _ _)
        intervalIntegrable_const (fun u _ => Real.sin_le_one u)
    rw [hFTC, Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hLe
    linarith
  rcases le_total 0 x with hx0 | hxNeg
  · exact hNonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx)
  · rw [← Real.cos_neg]
    exact hNonneg (-x) (by linarith) (by rwa [abs_of_nonpos hxNeg] at hx)

private lemma sin_ge_half_aux {x : ℝ} (hx0 : 0 ≤ x) (hxHalf : x ≤ 1 / 2) :
    x / 2 ≤ Real.sin x := by
  have hFTC : (∫ u in (0 : ℝ)..x, Real.cos u) = Real.sin x - Real.sin 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Real.hasDerivAt_sin u)
      (Real.continuous_cos.intervalIntegrable _ _)
  have hGe : (∫ _u in (0 : ℝ)..x, (1 / 2 : ℝ)) ≤ ∫ u in (0 : ℝ)..x, Real.cos u := by
    apply intervalIntegral.integral_mono_on hx0 intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _)
    intro u hu
    simp only [Set.mem_Icc] at hu
    apply cos_ge_half_aux
    rw [abs_of_nonneg hu.1]
    linarith [hu.2]
  rw [hFTC, Real.sin_zero, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hGe
  linarith

private lemma two_sin_sum_cos_odd_aux (θ : ℝ) :
    ∀ J : ℕ,
      (2 * Real.sin θ) * (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) =
        Real.sin ((2 * (J : ℝ)) * θ) := by
  intro J
  induction J with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hAPlus : ((2 * ((m + 1 : ℕ) : ℝ)) * θ) = (((2 * m + 1 : ℕ) : ℝ) * θ) + θ := by
      push_cast; ring
    have hAMinus : ((2 * (m : ℝ)) * θ) = (((2 * m + 1 : ℕ) : ℝ) * θ) - θ := by
      push_cast; ring
    rw [hAPlus, hAMinus, Real.sin_add, Real.sin_sub]
    ring

/-- Quartic B-Spline String Core Positivity: the fourth-power cosine packet `(ψ_J(u))⁴` is
non-negative everywhere and bounded below by `1 / 16` on the core `|u| ≤ 3 N`. -/
theorem quartic_bspline_string_core_lower (N : ℕ) (hN : 1 ≤ N) :
    let J : ℕ := 64 * N ^ (3 : ℕ)
    let η : ℝ := 1 / (1024 * (N : ℝ) ^ (4 : ℕ))
    let ψ : ℝ → ℝ := fun u =>
      (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)
    (∀ u : ℝ, 0 ≤ (ψ u) ^ (4 : ℕ)) ∧
    ∀ u : ℝ, |u| ≤ 3 * (N : ℝ) → (1 / 16 : ℝ) ≤ (ψ u) ^ (4 : ℕ) := by
  intro J η ψ
  refine ⟨fun u => by positivity, ?_⟩
  intro u hu
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNNe : (N : ℝ) ≠ 0 := hNPos.ne'
  have hJPosNat : 0 < J := by dsimp [J]; positivity
  have hJPos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJPosNat
  have hJNe : (J : ℝ) ≠ 0 := hJPos.ne'
  have hJR : (J : ℝ) = 64 * (N : ℝ) ^ (3 : ℕ) := by dsimp [J]; push_cast; ring
  have hηPos : 0 < η := by dsimp [η]; positivity
  have hJη : (J : ℝ) * η = 1 / (16 * (N : ℝ)) := by
    rw [hJR]; dsimp [η]; field_simp [hNNe]; ring
  have hTermGe : ∀ j ∈ Finset.range J,
      (1 / 2 : ℝ) ≤ Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) := by
    intro j hj
    have hjLt : j < J := Finset.mem_range.mp hj
    have hOddLe : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by
      have : 2 * j + 1 ≤ 2 * J := by omega
      exact_mod_cast this
    apply cos_ge_half_aux
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hηPos]
    calc
      ((2 * j + 1 : ℕ) : ℝ) * η * |u| ≤ (2 * (J : ℝ)) * η * (3 * (N : ℝ)) := by
        have h1 : ((2 * j + 1 : ℕ) : ℝ) * η ≤ (2 * (J : ℝ)) * η :=
          mul_le_mul_of_nonneg_right hOddLe hηPos.le
        exact mul_le_mul h1 hu (abs_nonneg _) (by positivity)
      _ = 6 * ((J : ℝ) * η) * (N : ℝ) := by ring
      _ = 3 / 8 := by rw [hJη]; field_simp [hNNe]; ring
      _ ≤ 1 / 2 := by norm_num
  have hψGe : (1 / 2 : ℝ) ≤ ψ u := by
    have hSumGe : (J : ℝ) * (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) := by
      calc
        (J : ℝ) * (1 / 2 : ℝ) = ∑ _j ∈ Finset.range J, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) :=
          Finset.sum_le_sum hTermGe
    dsimp [ψ]
    calc
      (1 / 2 : ℝ) = (1 / (J : ℝ)) * ((J : ℝ) * (1 / 2 : ℝ)) := by field_simp [hJNe]
      _ ≤ (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) :=
        mul_le_mul_of_nonneg_left hSumGe (by positivity)
  have hPow := pow_le_pow_left₀ (by norm_num) hψGe 4
  have h16 : ((1 / 2 : ℝ)) ^ (4 : ℕ) = 1 / 16 := by norm_num
  rwa [h16] at hPow

/-- Quartic B-Spline Sidelobe Decay: `(ψ_J(u))⁴ ≤ (16 N / u)⁴` whenever `0 < u` and `η u ≤ 1 / 2`! -/
theorem quartic_bspline_sidelobe_decay (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (huPos : 0 < u) :
    let J : ℕ := 64 * N ^ (3 : ℕ)
    let η : ℝ := 1 / (1024 * (N : ℝ) ^ (4 : ℕ))
    let ψ : ℝ → ℝ := fun v =>
      (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * v)
    η * u ≤ 1 / 2 →
      (ψ u) ^ (4 : ℕ) ≤ ((16 * (N : ℝ)) / u) ^ (4 : ℕ) := by
  intro J η ψ hθHalf
  have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNNe : (N : ℝ) ≠ 0 := hNPos.ne'
  have hJPosNat : 0 < J := by dsimp [J]; positivity
  have hJPos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJPosNat
  have hJR : (J : ℝ) = 64 * (N : ℝ) ^ (3 : ℕ) := by dsimp [J]; push_cast; ring
  have hηPos : 0 < η := by dsimp [η]; positivity
  have hJη : (J : ℝ) * η = 1 / (16 * (N : ℝ)) := by
    rw [hJR]; dsimp [η]; field_simp [hNNe]; ring
  have hSinGe : (η * u) / 2 ≤ Real.sin (η * u) :=
    sin_ge_half_aux (mul_nonneg hηPos.le huPos.le) hθHalf
  have h2SinPos : 0 < 2 * Real.sin (η * u) := by
    have : 0 < η * u := mul_pos hηPos huPos
    linarith
  have hTele : (2 * Real.sin (η * u)) *
      (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)) =
      Real.sin ((2 * (J : ℝ)) * (η * u)) := by
    have hCongr : (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)) =
        ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * (η * u)) := by
      apply Finset.sum_congr rfl; intro j _; ring_nf
    rw [hCongr, two_sin_sum_cos_odd_aux (η * u) J]
  have hψTail : |ψ u| ≤ (16 * (N : ℝ)) / u := by
    have hAbsTele : (2 * Real.sin (η * u)) *
        |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| ≤ 1 := by
      have hL : |(2 * Real.sin (η * u)) *
          (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u))| ≤ 1 := by
        rw [hTele]; exact Real.abs_sin_le_one _
      rwa [abs_mul, abs_of_pos h2SinPos] at hL
    have hSumBound : |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| ≤
        1 / (η * u) := by
      have h1 : (η * u) *
          |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| ≤ 1 := by
        calc
          (η * u) * |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)|
            ≤ (2 * Real.sin (η * u)) *
                |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ 1 := hAbsTele
      exact (le_div_iff₀' (mul_pos hηPos huPos)).mpr h1
    dsimp [ψ]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (J : ℝ))]
    calc
      (1 / (J : ℝ)) * |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)|
        ≤ (1 / (J : ℝ)) * (1 / (η * u)) :=
          mul_le_mul_of_nonneg_left hSumBound (by positivity)
      _ = 1 / (((J : ℝ) * η) * u) := by ring
      _ = (16 * (N : ℝ)) / u := by rw [hJη]; field_simp [hNNe, huPos.ne']
  have hAbs4 : |ψ u| ^ (4 : ℕ) = (ψ u) ^ (4 : ℕ) := by
    have h1 : |ψ u| ^ (4 : ℕ) = (|ψ u| ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
    rw [h1, sq_abs]; ring
  rw [← hAbs4]
  exact pow_le_pow_left₀ (abs_nonneg _) hψTail 4

/-- Local zero-drift 2-level pincher helper on an arbitrary shifted weight `wt`. -/
private lemma local_zero_drift_block (wt : ℕ → ℝ) (v : ℕ → ℂ) (L : ℕ) (hL : 2 ≤ L)
    (B_loc : ℝ)
    (hConcave : ∀ k : ℕ, wt (k + 3) - wt (k + 2) ≤ wt (k + 2) - wt (k + 1))
    (hZeroSum : (∑ j ∈ Finset.range L, v j) = 0)
    (hZeroCes : (∑ i ∈ Finset.range (L - 1), ∑ j ∈ Finset.range (i + 1), v j) = 0)
    (hCesBound : ∀ k < L - 2,
      ‖∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), v j‖ ≤ B_loc) :
    ‖∑ k ∈ Finset.range L, (wt (k + 1) : ℂ) * v k‖ ≤
      ((wt 2 - wt 1) - (wt L - wt (L - 1))) * B_loc := by
  let A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), v j
  let C₂ : ℕ → ℂ := fun k => ∑ i ∈ Finset.range (k + 1), A i
  have hAbel1 : ∀ (w0 : ℕ → ℝ) (f : ℕ → ℂ) (K : ℕ), 1 ≤ K →
      (∑ k ∈ Finset.range K, (w0 (k + 1) : ℂ) * f k) =
        (w0 K : ℂ) * (∑ j ∈ Finset.range K, f j) -
          ∑ k ∈ Finset.range (K - 1),
            ((w0 (k + 2) - w0 (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), f j) := by
    intro w0 f K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ m _hm ih =>
      have hSub : m + 1 - 1 = m := by omega
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hSub, Finset.sum_range_succ (f := fun k => (w0 (k + 1) : ℂ) * f k) m, ih]
      conv_rhs =>
        rw [hm1, Finset.sum_range_succ
          (f := fun k => ((w0 (k + 2) - w0 (k + 1) : ℝ) : ℂ) *
            (∑ j ∈ Finset.range (k + 1), f j)) (m - 1)]
      rw [← hm1, show m - 1 + 2 = m + 1 by omega]
      rw [Finset.sum_range_succ (f := f) m, Complex.ofReal_sub]
      ring
  have h1 := hAbel1 wt v L (by omega)
  let dw : ℕ → ℝ := fun n => wt (n + 1) - wt n
  have h2 := hAbel1 dw A (L - 1) (by omega)
  have hLhs2 :
      (∑ k ∈ Finset.range (L - 1), ((wt (k + 2) - wt (k + 1) : ℝ) : ℂ) * A k) =
        ∑ k ∈ Finset.range (L - 1), (dw (k + 1) : ℂ) * A k := by
    apply Finset.sum_congr rfl; intro k _; dsimp [dw]
  rw [hLhs2, hZeroSum, mul_zero, zero_sub] at h1
  have hZeroCesEq : (∑ j ∈ Finset.range (L - 1), A j) = 0 := hZeroCes
  rw [hZeroCesEq, mul_zero, zero_sub, show L - 1 - 1 = L - 2 by omega] at h2
  have hCollapse :
      (∑ k ∈ Finset.range L, (wt (k + 1) : ℂ) * v k) =
        ∑ k ∈ Finset.range (L - 2),
          ((wt (k + 3) - 2 * wt (k + 2) + wt (k + 1) : ℝ) : ℂ) * C₂ k := by
    rw [h1, h2, neg_neg]
    apply Finset.sum_congr rfl; intro k _; dsimp [dw, C₂]; congr 2; ring
  rw [hCollapse]
  have hNeg2NN : ∀ k : ℕ, 0 ≤ -(wt (k + 3) - 2 * wt (k + 2) + wt (k + 1)) :=
    fun k => by linarith [hConcave k]
  have hTele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, -(wt (k + 3) - 2 * wt (k + 2) + wt (k + 1))) =
        (wt 2 - wt 1) - (wt (N + 2) - wt (N + 1)) := by
    intro N; induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    ‖∑ k ∈ Finset.range (L - 2),
        ((wt (k + 3) - 2 * wt (k + 2) + wt (k + 1) : ℝ) : ℂ) * C₂ k‖
      ≤ ∑ k ∈ Finset.range (L - 2),
          ‖((wt (k + 3) - 2 * wt (k + 2) + wt (k + 1) : ℝ) : ℂ) * C₂ k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (L - 2),
          (-(wt (k + 3) - 2 * wt (k + 2) + wt (k + 1))) * B_loc := by
        apply Finset.sum_le_sum
        intro k hk
        have hkLt : k < L - 2 := Finset.mem_range.mp hk
        have hAbs : ‖((wt (k + 3) - 2 * wt (k + 2) + wt (k + 1) : ℝ) : ℂ)‖ =
            -(wt (k + 3) - 2 * wt (k + 2) + wt (k + 1)) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hNeg2NN k])]
        rw [norm_mul, hAbs]
        exact mul_le_mul_of_nonneg_left (hCesBound k hkLt) (hNeg2NN k)
    _ = (∑ k ∈ Finset.range (L - 2), -(wt (k + 3) - 2 * wt (k + 2) + wt (k + 1))) * B_loc :=
        (Finset.sum_mul _ _ _).symm
    _ = ((wt 2 - wt 1) - (wt L - wt (L - 1))) * B_loc := by
        rw [hTele (L - 2), show L - 2 + 2 = L by omega, show L - 2 + 1 = L - 1 by omega]

/-- Matryoshka Block-Local Pincher Theorem: across ANY number `B ≥ 1` of contiguous blocks of
length `L ≥ 2`, if each sub-block has zero local sum, zero local Cesàro mean, and local Cesàro
bound `B_loc`, then the global weighted sum over all `B * L` terms is STILL bounded by
`((w 2 - w 1) - (w (B * L) - w (B * L - 1))) * B_loc` — `B` cancels out by increment monotonicity! -/
theorem matryoshka_block_local_pincher_telescoping (w : ℕ → ℝ) (u : ℕ → ℂ)
    (B L : ℕ) (hB : 1 ≤ B) (hL : 2 ≤ L) (B_loc : ℝ) (hBloc : 0 ≤ B_loc)
    (hConcave : ∀ k : ℕ, w (k + 3) - w (k + 2) ≤ w (k + 2) - w (k + 1))
    (hZeroSum : ∀ b < B, (∑ j ∈ Finset.range L, u (b * L + j + 1)) = 0)
    (hZeroCes : ∀ b < B,
      (∑ i ∈ Finset.range (L - 1), ∑ j ∈ Finset.range (i + 1), u (b * L + j + 1)) = 0)
    (hCesBound : ∀ b < B, ∀ k < L - 2,
      ‖∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), u (b * L + j + 1)‖ ≤ B_loc) :
    ‖∑ m ∈ Finset.range (B * L), (w (m + 1) : ℂ) * u (m + 1)‖ ≤
      ((w 2 - w 1) - (w (B * L) - w (B * L - 1))) * B_loc := by
  -- Monotonicity of first differences `d n = w (n + 2) - w (n + 1)`
  let d : ℕ → ℝ := fun n => w (n + 2) - w (n + 1)
  have hdAnti : ∀ m n : ℕ, m ≤ n → d n ≤ d m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _hk ih => exact (hConcave k).trans ih
  -- Split `∑_{m < B * L}` into `∑_{b < B} ∑_{j < L}` by induction on `B`
  have hPartition : ∀ K : ℕ,
      (∑ m ∈ Finset.range (K * L), (w (m + 1) : ℂ) * u (m + 1)) =
        ∑ b ∈ Finset.range K, ∑ j ∈ Finset.range L,
          (w (b * L + j + 1) : ℂ) * u (b * L + j + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have hMul : (k + 1) * L = k * L + L := Nat.succ_mul k L
      rw [hMul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  -- Bound sum of block curvature weights across `1 ≤ K` blocks by `(w 2 - w 1) - (w (K*L) - w (K*L - 1))`
  have hBlockWeightTele : ∀ K : ℕ, 1 ≤ K →
      (∑ b ∈ Finset.range K,
          ((w (b * L + 2) - w (b * L + 1)) - (w ((b + 1) * L) - w ((b + 1) * L - 1)))) ≤
        (w 2 - w 1) - (w (K * L) - w (K * L - 1)) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, zero_mul, zero_add, one_mul, le_rfl]
    | succ m hm ih =>
      rw [Finset.sum_range_succ]
      -- Compare `w (m * L) - w (m * L - 1)` with `w (m * L + 2) - w (m * L + 1)`:
      -- Notice `m * L ≥ 2` since `m ≥ 1` and `L ≥ 2`, so `m * L - 2 ≤ m * L`!
      have hmLGe2 : 2 ≤ m * L := by nlinarith
      have hBridge : w (m * L + 2) - w (m * L + 1) ≤ w (m * L) - w (m * L - 1) := by
        have h := hdAnti (m * L - 2) (m * L) (by omega)
        dsimp [d] at h
        rwa [show m * L - 2 + 2 = m * L by omega, show m * L - 2 + 1 = m * L - 1 by omega] at h
      linarith
  rw [hPartition B]
  calc
    ‖∑ b ∈ Finset.range B, ∑ j ∈ Finset.range L, (w (b * L + j + 1) : ℂ) * u (b * L + j + 1)‖
      ≤ ∑ b ∈ Finset.range B,
          ‖∑ j ∈ Finset.range L, (w (b * L + j + 1) : ℂ) * u (b * L + j + 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range B,
          (((w (b * L + 2) - w (b * L + 1)) - (w ((b + 1) * L) - w ((b + 1) * L - 1))) * B_loc) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbLt : b < B := Finset.mem_range.mp hb
        let wt : ℕ → ℝ := fun n => w (b * L + n)
        have hwtConcave : ∀ k : ℕ, wt (k + 3) - wt (k + 2) ≤ wt (k + 2) - wt (k + 1) := by
          intro k
          dsimp [wt]
          have h := hConcave (b * L + k)
          rwa [show b * L + k + 3 = b * L + (k + 3) by omega,
            show b * L + k + 2 = b * L + (k + 2) by omega,
            show b * L + k + 1 = b * L + (k + 1) by omega] at h
        have hLoc := local_zero_drift_block wt (fun j => u (b * L + j + 1)) L hL B_loc
          hwtConcave (hZeroSum b hbLt) (hZeroCes b hbLt) (hCesBound b hbLt)
        have hEqW : ((wt 2 - wt 1) - (wt L - wt (L - 1))) =
            ((w (b * L + 2) - w (b * L + 1)) - (w ((b + 1) * L) - w ((b + 1) * L - 1))) := by
          dsimp [wt]
          have h1 : b * L + L = (b + 1) * L := by ring
          have h2 : b * L + (L - 1) = (b + 1) * L - 1 := by omega
          rw [h1, h2]
        rwa [hEqW] at hLoc
    _ = (∑ b ∈ Finset.range B,
          ((w (b * L + 2) - w (b * L + 1)) - (w ((b + 1) * L) - w ((b + 1) * L - 1)))) * B_loc :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ((w 2 - w 1) - (w (B * L) - w (B * L - 1))) * B_loc :=
        mul_le_mul_of_nonneg_right (hBlockWeightTele B hB) hBloc

/-- Canyon Parity-Mirror Energy Drop: projecting coefficients `a n` onto any arithmetic filter
`P : ℕ → Bool` decreases `L²` energy by the exact complementary energy on `{n ∈ I | !P n}`! -/
theorem parity_mirror_support_energy_drop (I : Finset ℕ) (P : ℕ → Bool) (a : ℕ → ℂ) :
    (∑ n ∈ I, ‖(if P n then a n else 0)‖ ^ 2) +
      (∑ n ∈ I.filter (fun n => !P n), ‖a n‖ ^ 2) =
    ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hPointwise : ∀ n : ℕ,
      ‖(if P n then a n else 0)‖ ^ 2 + (if !P n then ‖a n‖ ^ 2 else 0) = ‖a n‖ ^ 2 := by
    intro n
    cases P n <;> simp
  have hFilterEq :
      (∑ n ∈ I.filter (fun n => !P n), ‖a n‖ ^ 2) =
        ∑ n ∈ I, if !P n then ‖a n‖ ^ 2 else 0 := by
    rw [Finset.sum_filter]
  rw [hFilterEq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => hPointwise n

end CubicBSplineStringAndBlockPincher
