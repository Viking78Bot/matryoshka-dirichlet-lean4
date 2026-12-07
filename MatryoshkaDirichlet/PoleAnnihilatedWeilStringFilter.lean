import Mathlib

/-!
# Module 19: 5-Tap Hyperbolic Pole-Annihilated Weil String Filter

Solves the low-frequency `s = 1` / `s = 0` pole background problem in smooth explicit-formula test filters:

Given any base autocorrelation kernel `K₀ : ℝ → ℝ` and positive shift `δ > 0`, define the 5-tap
hyperbolic pole-annihilated kernel
`K_⋆(u) = K₀(u + 2δ) - 4 cosh(δ/2) K₀(u + δ) + (4 cosh²(δ/2) + 2) K₀(u) - 4 cosh(δ/2) K₀(u - δ) + K₀(u - 2δ)`.

We prove five unconditional theorems (`0 sorryAx`):
1. **`pole_annihilator_exponential_double_zero`**: The 5-tap hyperbolic operator annihilates both
   zeta-pole exponential modes `u ↦ exp(u / 2)` (`s = 1`) and `u ↦ exp(-u / 2)` (`s = 0`)
   identically at every point `u ∈ ℝ`.
2. **`pole_annihilator_critical_line_strict_positivity`**: On the Riemann critical line `Re(s) = 1/2`
   (`γ ∈ ℝ`), the Fourier symbol `2 cos(2γδ) - 8 cosh(δ/2) cos(γδ) + (4 cosh²(δ/2) + 2)` factors
   as the exact square `4 (cosh(δ/2) - cos(γδ))²` and satisfies the uniform fourth-power floor
   `δ⁴ / 16 ≤ 4 (cosh(δ/2) - 1)² ≤ poleAnnihilatorSymbol δ γ` everywhere on `ℝ`.
3. **`pole_annihilator_critical_strip_no_blind_spots`**: Throughout the entire open critical strip
   `0 < σ < 1` (`|η| < 1/2` where `η = σ - 1/2`, `δ > 0`), `‖cos((γ - iη)δ)‖² = cosh²(ηδ) - sin²(γδ)`
   and `0 < cosh(δ/2) - cosh(ηδ) ≤ ‖cos((γ - iη)δ) - cosh(δ/2)‖` — the filter has **zero blind
   spots anywhere in the open critical strip**.
4. **`pole_annihilator_half_period_constructive_resonance`**: At half-period tuning `γ δ = π`, all
   five taps add constructively on any hypothetical off-line zero:
   `‖cos(π - i η δ) - cosh(δ/2)‖ = cosh(η δ) + cosh(δ/2) ≥ 2`.
5. **`pole_annihilated_integral_vanishes`**: For every measurable kernel `K₀ : ℝ → ℝ` with
   `u ↦ K₀(u) exp(u / 2)` Bochner-integrable on `ℝ`, the `s = 1` pole integral vanishes identically:
   `∫ u : ℝ, poleAnnihilatedKernel K₀ δ u * exp(u / 2) = 0`.
-/

namespace PoleAnnihilatedWeilStringFilter

open MeasureTheory

/-- 5-tap hyperbolic pole-annihilating autocorrelation stencil at shift `δ`. -/
noncomputable def poleAnnihilatedKernel (K₀ : ℝ → ℝ) (δ u : ℝ) : ℝ :=
  K₀ (u + 2 * δ) -
    4 * Real.cosh (δ / 2) * K₀ (u + δ) +
    (4 * Real.cosh (δ / 2) ^ (2 : ℕ) + 2) * K₀ u -
    4 * Real.cosh (δ / 2) * K₀ (u - δ) +
    K₀ (u - 2 * δ)

/-- Critical-line Fourier symbol of the 5-tap hyperbolic pole-annihilator. -/
noncomputable def poleAnnihilatorSymbol (δ γ : ℝ) : ℝ :=
  2 * Real.cos (2 * γ * δ) -
    8 * Real.cosh (δ / 2) * Real.cos (γ * δ) +
    (4 * Real.cosh (δ / 2) ^ (2 : ℕ) + 2)

private lemma cosh_stencil_scalar_zero (δ : ℝ) :
    Real.exp (-δ) -
      4 * Real.cosh (δ / 2) * Real.exp (-(δ / 2)) +
      (4 * Real.cosh (δ / 2) ^ (2 : ℕ) + 2) -
      4 * Real.cosh (δ / 2) * Real.exp (δ / 2) +
      Real.exp δ = 0 := by
  rw [Real.cosh_eq]
  have hp1 : Real.exp (δ / 2) * Real.exp (-(δ / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hp2 : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by
    rw [← Real.exp_add]; ring_nf
  have hp3 : Real.exp (-(δ / 2)) * Real.exp (-(δ / 2)) = Real.exp (-δ) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination -hp2 - hp3 - 2 * hp1

/-- **Theorem 1 (`pole_annihilator_exponential_double_zero`)**: Both exponential zeta-pole modes
`exp(u / 2)` (`s = 1`) and `exp(-u / 2)` (`s = 0`) are annihilated identically on all of `ℝ`. -/
theorem pole_annihilator_exponential_double_zero (δ u : ℝ) :
    poleAnnihilatedKernel (fun x => Real.exp (x / 2)) δ u = 0 ∧
    poleAnnihilatedKernel (fun x => Real.exp (-x / 2)) δ u = 0 := by
  refine ⟨?_, ?_⟩
  · dsimp [poleAnnihilatedKernel]
    have e2p : Real.exp ((u + 2 * δ) / 2) = Real.exp (u / 2) * Real.exp δ := by
      rw [← Real.exp_add]; congr 1; ring
    have e1p : Real.exp ((u + δ) / 2) = Real.exp (u / 2) * Real.exp (δ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e1m : Real.exp ((u - δ) / 2) = Real.exp (u / 2) * Real.exp (-(δ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2m : Real.exp ((u - 2 * δ) / 2) = Real.exp (u / 2) * Real.exp (-δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2p, e1p, e1m, e2m]
    have hFactor :
        Real.exp (u / 2) * Real.exp δ -
          4 * Real.cosh (δ / 2) * (Real.exp (u / 2) * Real.exp (δ / 2)) +
          (4 * Real.cosh (δ / 2) ^ (2 : ℕ) + 2) * Real.exp (u / 2) -
          4 * Real.cosh (δ / 2) * (Real.exp (u / 2) * Real.exp (-(δ / 2))) +
          Real.exp (u / 2) * Real.exp (-δ) =
        Real.exp (u / 2) *
          (Real.exp (-δ) -
            4 * Real.cosh (δ / 2) * Real.exp (-(δ / 2)) +
            (4 * Real.cosh (δ / 2) ^ (2 : ℕ) + 2) -
            4 * Real.cosh (δ / 2) * Real.exp (δ / 2) +
            Real.exp δ) := by ring
    rw [hFactor, cosh_stencil_scalar_zero δ, mul_zero]
  · dsimp [poleAnnihilatedKernel]
    have e2p : Real.exp (-(u + 2 * δ) / 2) = Real.exp (-u / 2) * Real.exp (-δ) := by
      rw [← Real.exp_add]; congr 1; ring
    have e1p : Real.exp (-(u + δ) / 2) = Real.exp (-u / 2) * Real.exp (-(δ / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e1m : Real.exp (-(u - δ) / 2) = Real.exp (-u / 2) * Real.exp (δ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2m : Real.exp (-(u - 2 * δ) / 2) = Real.exp (-u / 2) * Real.exp δ := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2p, e1p, e1m, e2m]
    have hFactor :
        Real.exp (-u / 2) * Real.exp (-δ) -
          4 * Real.cosh (δ / 2) * (Real.exp (-u / 2) * Real.exp (-(δ / 2))) +
          (4 * Real.cosh (δ / 2) ^ (2 : ℕ) + 2) * Real.exp (-u / 2) -
          4 * Real.cosh (δ / 2) * (Real.exp (-u / 2) * Real.exp (δ / 2)) +
          Real.exp (-u / 2) * Real.exp δ =
        Real.exp (-u / 2) *
          (Real.exp (-δ) -
            4 * Real.cosh (δ / 2) * Real.exp (-(δ / 2)) +
            (4 * Real.cosh (δ / 2) ^ (2 : ℕ) + 2) -
            4 * Real.cosh (δ / 2) * Real.exp (δ / 2) +
            Real.exp δ) := by ring
    rw [hFactor, cosh_stencil_scalar_zero δ, mul_zero]

private lemma cosh_quadratic_lower_nonneg (x : ℝ) (hx : 0 ≤ x) :
    1 + x ^ (2 : ℕ) / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  rcases eq_or_lt_of_le hx with rfl | hxPos
  · simp
  · have hDeriv2NN : ∀ t : ℝ, 0 ≤ (Real.exp t + Real.exp (-t)) / 2 - 1 := by
      intro t
      have hProd : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hPos : 0 < Real.exp t := Real.exp_pos t
      have hId : (Real.exp t + Real.exp (-t)) / 2 - 1 =
          (Real.exp t - 1) ^ (2 : ℕ) / (2 * Real.exp t) := by
        field_simp [hPos.ne']
        nlinarith [hProd]
      rw [hId]
      positivity
    let g1 : ℝ → ℝ := fun t => (Real.exp t - Real.exp (-t)) / 2 - t
    have hg1Deriv : ∀ t : ℝ, HasDerivAt g1 ((Real.exp t + Real.exp (-t)) / 2 - 1) t := by
      intro t
      have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
        have hEqD : Real.exp (-t) * -1 = -Real.exp (-t) := by ring
        rwa [hEqD] at h
      have hsub := ((he1.sub he2).div_const 2).sub (hasDerivAt_id' t)
      have hEqD2 : (Real.exp t - -Real.exp (-t)) / 2 - 1 =
          (Real.exp t + Real.exp (-t)) / 2 - 1 := by ring
      rwa [hEqD2] at hsub
    have hg1Mono : Monotone g1 :=
      monotone_of_deriv_nonneg (fun t => (hg1Deriv t).differentiableAt)
        (fun t => by rw [(hg1Deriv t).deriv]; exact hDeriv2NN t)
    let g0 : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2 - (1 + t ^ (2 : ℕ) / 2)
    have hg0Deriv : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := by
      intro t
      have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
        have hEqD : Real.exp (-t) * -1 = -Real.exp (-t) := by ring
        rwa [hEqD] at h
      have hsq : HasDerivAt (fun u : ℝ => u * u) (1 * t + t * 1) t :=
        (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have hp2 : HasDerivAt (fun u : ℝ => 1 + u ^ (2 : ℕ) / 2) t t := by
        have hFn : (fun u : ℝ => 1 + u ^ (2 : ℕ) / 2) = (fun u : ℝ => 1 + (u * u) / 2) := by
          ext u; ring
        rw [hFn]
        have h := (hasDerivAt_const t (1 : ℝ)).add (hsq.div_const 2)
        have hEqD : 0 + (1 * t + t * 1) / 2 = t := by ring
        rwa [hEqD] at h
      exact ((he1.add he2).div_const 2).sub hp2
    have hg0Cont : ContinuousOn g0 (Set.Icc 0 x) :=
      (continuous_iff_continuousAt.mpr fun t => (hg0Deriv t).continuousAt).continuousOn
    obtain ⟨c, hcMem, hcSlope⟩ := exists_hasDerivAt_eq_slope g0 g1 hxPos hg0Cont
      (fun t _ => hg0Deriv t)
    have hg1cNN : 0 ≤ g1 c := by
      have hg10 : g1 0 = 0 := by simp [g1]
      rw [← hg10]
      exact hg1Mono hcMem.1.le
    have hg00 : g0 0 = 0 := by simp [g0]
    have hDiffNN : 0 ≤ g0 x := by
      have hDiv : (g0 x - g0 0) / (x - 0) = g1 c := hcSlope.symm
      rw [hg00, sub_zero, sub_zero] at hDiv
      have hEqX : g0 x = g1 c * x := by
        have hxNe : x ≠ 0 := hxPos.ne'
        field_simp [hxNe] at hDiv
        linarith
      rw [hEqX]
      exact mul_nonneg hg1cNN hxPos.le
    dsimp [g0] at hDiffNN
    linarith

private lemma cosh_quadratic_lower_all (x : ℝ) : 1 + x ^ (2 : ℕ) / 2 ≤ Real.cosh x := by
  have h := cosh_quadratic_lower_nonneg |x| (abs_nonneg x)
  rwa [sq_abs, Real.cosh_abs] at h

/-- **Theorem 2 (`pole_annihilator_critical_line_strict_positivity`)**: Exact square factorization
and uniform strictly positive `δ⁴ / 16` floor on the entire critical line `Re(s) = 1/2`. -/
theorem pole_annihilator_critical_line_strict_positivity (δ γ : ℝ) :
    poleAnnihilatorSymbol δ γ = 4 * (Real.cosh (δ / 2) - Real.cos (γ * δ)) ^ (2 : ℕ) ∧
    δ ^ (4 : ℕ) / 16 ≤ 4 * (Real.cosh (δ / 2) - 1) ^ (2 : ℕ) ∧
    4 * (Real.cosh (δ / 2) - 1) ^ (2 : ℕ) ≤ poleAnnihilatorSymbol δ γ := by
  have hSymEq : poleAnnihilatorSymbol δ γ = 4 * (Real.cosh (δ / 2) - Real.cos (γ * δ)) ^ (2 : ℕ) := by
    dsimp [poleAnnihilatorSymbol]
    have hCos2 : Real.cos (2 * γ * δ) = 2 * Real.cos (γ * δ) ^ (2 : ℕ) - 1 := by
      have hArg : 2 * γ * δ = 2 * (γ * δ) := by ring
      rw [hArg, Real.cos_two_mul]
    rw [hCos2]
    ring
  have hQuad : δ ^ (2 : ℕ) / 8 ≤ Real.cosh (δ / 2) - 1 := by
    have h := cosh_quadratic_lower_all (δ / 2)
    linarith [show (δ / 2) ^ (2 : ℕ) / 2 = δ ^ (2 : ℕ) / 8 by ring]
  have hFloor : δ ^ (4 : ℕ) / 16 ≤ 4 * (Real.cosh (δ / 2) - 1) ^ (2 : ℕ) := by
    have hSq : (δ ^ (2 : ℕ) / 8) ^ (2 : ℕ) ≤ (Real.cosh (δ / 2) - 1) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hQuad 2
    linarith [show 4 * (δ ^ (2 : ℕ) / 8) ^ (2 : ℕ) = δ ^ (4 : ℕ) / 16 by ring]
  have hMono : 4 * (Real.cosh (δ / 2) - 1) ^ (2 : ℕ) ≤ poleAnnihilatorSymbol δ γ := by
    rw [hSymEq]
    have hCosLe : Real.cos (γ * δ) ≤ 1 := Real.cos_le_one (γ * δ)
    have hCoshGe1 : 0 ≤ Real.cosh (δ / 2) - 1 := le_trans (by positivity) hQuad
    have hSubLe : Real.cosh (δ / 2) - 1 ≤ Real.cosh (δ / 2) - Real.cos (γ * δ) := by linarith
    have hSq := pow_le_pow_left₀ hCoshGe1 hSubLe 2
    linarith
  exact ⟨hSymEq, hFloor, hMono⟩

private lemma cosh_strict_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hu1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have huv : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have huPos : 0 < Real.exp a := Real.exp_pos a
  have hvPos : 0 < Real.exp b := Real.exp_pos b
  have hInvA : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  have hInvB : Real.exp (-b) = (Real.exp b)⁻¹ := Real.exp_neg b
  rw [hInvA, hInvB]
  have hDiff :
      (Real.exp b + (Real.exp b)⁻¹) / 2 - (Real.exp a + (Real.exp a)⁻¹) / 2 =
        (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
          (2 * Real.exp a * Real.exp b) := by
    field_simp [huPos.ne', hvPos.ne']
    ring
  have hSubPos : 0 < Real.exp b - Real.exp a := sub_pos.mpr huv
  have hProdGt1 : 0 < Real.exp a * Real.exp b - 1 := by nlinarith
  have hQuotPos : 0 <
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
        (2 * Real.exp a * Real.exp b) := by positivity
  linarith

private lemma complex_cos_strip_decomp (a b : ℝ) :
    Complex.cos (((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I) =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) +
        ((Real.sin a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  ring

private lemma complex_cos_strip_norm_sq (a b : ℝ) :
    ‖Complex.cos (((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ) =
      Real.cosh b ^ (2 : ℕ) - Real.sin a ^ (2 : ℕ) := by
  rw [complex_cos_strip_decomp, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h1 : Real.cos a ^ (2 : ℕ) = 1 - Real.sin a ^ (2 : ℕ) := by
    linarith [Real.sin_sq_add_cos_sq a]
  have h2 : Real.sinh b ^ (2 : ℕ) = Real.cosh b ^ (2 : ℕ) - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq b]
  calc
    (Real.cos a * Real.cosh b) ^ (2 : ℕ) + (Real.sin a * Real.sinh b) ^ (2 : ℕ)
      = Real.cos a ^ (2 : ℕ) * Real.cosh b ^ (2 : ℕ) +
          Real.sin a ^ (2 : ℕ) * Real.sinh b ^ (2 : ℕ) := by ring
    _ = (1 - Real.sin a ^ (2 : ℕ)) * Real.cosh b ^ (2 : ℕ) +
          Real.sin a ^ (2 : ℕ) * (Real.cosh b ^ (2 : ℕ) - 1) := by rw [h1, h2]
    _ = Real.cosh b ^ (2 : ℕ) - Real.sin a ^ (2 : ℕ) := by ring

/-- **Theorem 3 (`pole_annihilator_critical_strip_no_blind_spots`)**: Throughout the entire open
critical strip `|η| < 1/2` (`η = σ - 1/2`, `δ > 0`), the symbol never vanishes. -/
theorem pole_annihilator_critical_strip_no_blind_spots
    (δ γ η : ℝ) (hδ : 0 < δ) (hη : |η| < 1 / 2) :
    ‖Complex.cos (((γ * δ : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ) =
      Real.cosh (η * δ) ^ (2 : ℕ) - Real.sin (γ * δ) ^ (2 : ℕ) ∧
    0 < Real.cosh (δ / 2) - Real.cosh (η * δ) ∧
    Real.cosh (δ / 2) - Real.cosh (η * δ) ≤
      ‖Complex.cos (((γ * δ : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I) -
        ((Real.cosh (δ / 2) : ℝ) : ℂ)‖ := by
  have hNormSq := complex_cos_strip_norm_sq (γ * δ) (η * δ)
  have hNormLe :
      ‖Complex.cos (((γ * δ : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.cosh (η * δ) := by
    have hSqLe :
        ‖Complex.cos (((γ * δ : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ) ≤
          Real.cosh (η * δ) ^ (2 : ℕ) := by
      rw [hNormSq]
      linarith [sq_nonneg (Real.sin (γ * δ))]
    have hCoshNN : 0 ≤ Real.cosh (η * δ) := (Real.cosh_pos (η * δ)).le
    nlinarith [norm_nonneg (Complex.cos (((γ * δ : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I))]
  have hStrictGap : 0 < Real.cosh (δ / 2) - Real.cosh (η * δ) := by
    have hAbsLt : |η * δ| < δ / 2 := by
      rw [abs_mul, abs_of_pos hδ]
      nlinarith
    have hCoshLt := cosh_strict_mono_nonneg (abs_nonneg (η * δ)) hAbsLt
    rw [Real.cosh_abs] at hCoshLt
    linarith
  have hRevTri :
      Real.cosh (δ / 2) - Real.cosh (η * δ) ≤
        ‖Complex.cos (((γ * δ : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I) -
          ((Real.cosh (δ / 2) : ℝ) : ℂ)‖ := by
    let z : ℂ := Complex.cos (((γ * δ : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I)
    let c : ℂ := ((Real.cosh (δ / 2) : ℝ) : ℂ)
    have hTri : ‖c‖ - ‖z‖ ≤ ‖z - c‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le c z
    have hcNorm : ‖c‖ = Real.cosh (δ / 2) := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos (δ / 2))]
    linarith
  exact ⟨hNormSq, hStrictGap, hRevTri⟩

/-- **Theorem 4 (`pole_annihilator_half_period_constructive_resonance`)**: At half-period tuning
`γ δ = π`, all five taps add constructively on any off-line mode `η = σ - 1/2`. -/
theorem pole_annihilator_half_period_constructive_resonance (δ η : ℝ) :
    ‖Complex.cos (((Real.pi : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I) -
        ((Real.cosh (δ / 2) : ℝ) : ℂ)‖ =
      Real.cosh (η * δ) + Real.cosh (δ / 2) ∧
    2 ≤ Real.cosh (η * δ) + Real.cosh (δ / 2) := by
  have hDecomp := complex_cos_strip_decomp Real.pi (η * δ)
  rw [Real.cos_pi, Real.sin_pi] at hDecomp
  have hSimpl :
      Complex.cos (((Real.pi : ℝ) : ℂ) - ((η * δ : ℝ) : ℂ) * Complex.I) -
        ((Real.cosh (δ / 2) : ℝ) : ℂ) =
      ((-(Real.cosh (η * δ) + Real.cosh (δ / 2)) : ℝ) : ℂ) := by
    rw [hDecomp]
    push_cast
    ring
  have hGe1a : 1 ≤ Real.cosh (η * δ) := by
    have h := cosh_quadratic_lower_all (η * δ)
    linarith [sq_nonneg (η * δ)]
  have hGe1b : 1 ≤ Real.cosh (δ / 2) := by
    have h := cosh_quadratic_lower_all (δ / 2)
    linarith [sq_nonneg (δ / 2)]
  have hSumPos : 0 ≤ Real.cosh (η * δ) + Real.cosh (δ / 2) := by linarith
  refine ⟨?_, by linarith⟩
  rw [hSimpl, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hSumPos]

private lemma shifted_pole_integrable {K₀ : ℝ → ℝ}
    (hInt : Integrable (fun u : ℝ => K₀ u * Real.exp (u / 2))) (a : ℝ) :
    Integrable (fun u : ℝ => K₀ (u + a) * Real.exp (u / 2)) ∧
    (∫ u : ℝ, K₀ (u + a) * Real.exp (u / 2)) =
      Real.exp (-(a / 2)) * (∫ u : ℝ, K₀ u * Real.exp (u / 2)) := by
  let g : ℝ → ℝ := fun u => K₀ u * Real.exp (u / 2)
  have hRewrite :
      (fun u : ℝ => K₀ (u + a) * Real.exp (u / 2)) =
        (fun u : ℝ => Real.exp (-(a / 2)) * g (u + a)) := by
    ext u
    dsimp [g]
    have hExp : Real.exp (u / 2) = Real.exp (-(a / 2)) * Real.exp ((u + a) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hExp]
    ring
  rw [hRewrite]
  have hgShift : Integrable (fun u : ℝ => g (u + a)) := hInt.comp_add_right a
  refine ⟨hgShift.const_mul (Real.exp (-(a / 2))), ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self g a]

/-- **Theorem 5 (`pole_annihilated_integral_vanishes`)**: For every Bochner-integrable kernel
`u ↦ K₀(u) exp(u / 2)` on `ℝ`, the `s = 1` pole integral of `poleAnnihilatedKernel K₀ δ` is
identically zero. -/
theorem pole_annihilated_integral_vanishes {K₀ : ℝ → ℝ} (δ : ℝ)
    (hInt : Integrable (fun u : ℝ => K₀ u * Real.exp (u / 2))) :
    (∫ u : ℝ, poleAnnihilatedKernel K₀ δ u * Real.exp (u / 2)) = 0 := by
  obtain ⟨hi2p, he2p⟩ := shifted_pole_integrable hInt (2 * δ)
  obtain ⟨hi1p, he1p⟩ := shifted_pole_integrable hInt δ
  obtain ⟨hi1m, he1m⟩ := shifted_pole_integrable hInt (-δ)
  obtain ⟨hi2m, he2m⟩ := shifted_pole_integrable hInt (-(2 * δ))
  let c : ℝ := Real.cosh (δ / 2)
  let I₀ : ℝ := ∫ u : ℝ, K₀ u * Real.exp (u / 2)
  let f2p : ℝ → ℝ := fun u => K₀ (u + 2 * δ) * Real.exp (u / 2)
  let f1p : ℝ → ℝ := fun u => -(4 * c) * (K₀ (u + δ) * Real.exp (u / 2))
  let f0 : ℝ → ℝ := fun u => (4 * c ^ (2 : ℕ) + 2) * (K₀ u * Real.exp (u / 2))
  let f1m : ℝ → ℝ := fun u => -(4 * c) * (K₀ (u - δ) * Real.exp (u / 2))
  let f2m : ℝ → ℝ := fun u => K₀ (u - 2 * δ) * Real.exp (u / 2)
  have hf1pInt : Integrable f1p := hi1p.const_mul (-(4 * c))
  have hf0Int : Integrable f0 := hInt.const_mul (4 * c ^ (2 : ℕ) + 2)
  have hf1mEq : f1m = fun u => -(4 * c) * (K₀ (u + -δ) * Real.exp (u / 2)) := by
    ext u; dsimp [f1m]; rw [sub_eq_add_neg]
  have hf2mEq : f2m = fun u => K₀ (u + -(2 * δ)) * Real.exp (u / 2) := by
    ext u; dsimp [f2m]; rw [sub_eq_add_neg]
  have hf1mInt : Integrable f1m := by rw [hf1mEq]; exact hi1m.const_mul (-(4 * c))
  have hf2mInt : Integrable f2m := by rw [hf2mEq]; exact hi2m
  have hPointwise :
      (fun u : ℝ => poleAnnihilatedKernel K₀ δ u * Real.exp (u / 2)) =
        fun u : ℝ => (((f2p u + f1p u) + f0 u) + f1m u) + f2m u := by
    ext u
    dsimp [poleAnnihilatedKernel, f2p, f1p, f0, f1m, f2m, c]
    ring
  rw [hPointwise]
  have hiA : Integrable (fun u => f2p u + f1p u) := hi2p.add hf1pInt
  have hiB : Integrable (fun u => (f2p u + f1p u) + f0 u) := hiA.add hf0Int
  have hiC : Integrable (fun u => ((f2p u + f1p u) + f0 u) + f1m u) := hiB.add hf1mInt
  rw [integral_add hiC hf2mInt, integral_add hiB hf1mInt,
    integral_add hiA hf0Int, integral_add hi2p hf1pInt]
  have int2p : (∫ u : ℝ, f2p u) = Real.exp (-δ) * I₀ := by
    dsimp [f2p, I₀]
    rw [he2p]
    congr 1; congr 1; ring
  have int1p : (∫ u : ℝ, f1p u) = -(4 * c) * (Real.exp (-(δ / 2)) * I₀) := by
    dsimp [f1p, I₀]
    rw [integral_const_mul, he1p]
  have int0 : (∫ u : ℝ, f0 u) = (4 * c ^ (2 : ℕ) + 2) * I₀ := by
    dsimp [f0, I₀]
    rw [integral_const_mul]
  have int1m : (∫ u : ℝ, f1m u) = -(4 * c) * (Real.exp (δ / 2) * I₀) := by
    rw [hf1mEq]
    dsimp [I₀]
    rw [integral_const_mul, he1m]
    congr 2; congr 1; ring
  have int2m : (∫ u : ℝ, f2m u) = Real.exp δ * I₀ := by
    rw [hf2mEq]
    dsimp [I₀]
    rw [he2m]
    congr 1; congr 1; ring
  rw [int2p, int1p, int0, int1m, int2m]
  have hCombine :
      Real.exp (-δ) * I₀ + -(4 * c) * (Real.exp (-(δ / 2)) * I₀) +
        (4 * c ^ (2 : ℕ) + 2) * I₀ + -(4 * c) * (Real.exp (δ / 2) * I₀) +
        Real.exp δ * I₀ =
      (Real.exp (-δ) - 4 * c * Real.exp (-(δ / 2)) + (4 * c ^ (2 : ℕ) + 2) -
        4 * c * Real.exp (δ / 2) + Real.exp δ) * I₀ := by ring
  rw [hCombine]
  dsimp [c]
  rw [cosh_stencil_scalar_zero δ, zero_mul]

end PoleAnnihilatedWeilStringFilter
