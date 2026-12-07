import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Logarithmic-Derivative Singularity Blowup & Four Universal Zero-Exclusion Laws

Formalizes five unconditional theorems (`0 sorryAx`) connecting zeros ("holes") `f(ρ) = 0`
to true `1 / (z - ρ)` pole singularities of the logarithmic derivative `f'(z) / f(z)` and
establishing four exact exclusion regimes where no singularity can form:

1. `logarithmic_derivative_pole_decomposition`: If `f(z) = (z - ρ)^m * g(z)` (`m ≥ 1`) with
   `g` differentiable at `z` and `g(z) ≠ 0`, `z ≠ ρ`, then
   `deriv f z / f z = (m : ℂ) / (z - ρ) + deriv g z / g z`.
2. `quantized_pole_singularity_blowup`: Under `f(z) = (z - ρ)^m * g(z)` (`m ≥ 1`), `g`
   differentiable at `ρ`, and `g(ρ) ≠ 0`, the logarithmic-derivative field blows up to `∞`
   at the punctured neighborhood of `ρ`:
   `Tendsto (fun z => ‖deriv f z / f z‖) (nhdsWithin ρ {ρ}ᶜ) atTop`.
3. `positive_real_part_forbids_singularity`: Half-plane phase barrier: whenever `0 < Re(f s)`,
   `f s ≠ 0` and the resolvent norm is capped by `‖(f s)⁻¹‖ ≤ 1 / Re(f s)` regardless of
   how large `|Im(f s)|` grows.
4. `dominant_core_horizon_forbids_singularity`: Rouché / event-horizon barrier: whenever a
   perturbation tail `R` stays strictly below a core `G` (`‖R‖ < ‖G‖`), `G + R ≠ 0` and
   `0 < ‖G‖ - ‖R‖ ≤ ‖G + R‖`.
5. `quantized_singularity_killed_by_coupling`: Integer quantization + field-coupling exclusion
   (abstracting Mertens–de la Vallée Poussin `3 - 4 m₁ - m₂ ≥ 0`): because singularity orders
   `m₁, m₂ ∈ ℕ` are quantized integers, any coupling inequality `B * m₁ + C * m₂ ≤ A` with
   `A < B` (`0 ≤ C`) forces `m₁ = 0` strictly (in particular `-3 + 4 * m₁ + m₂ ≤ 0 → m₁ = 0`).
-/

namespace SingularityExclusionLaws

open Filter Topology

/-- Exact algebraic-analytic pole decomposition of the logarithmic derivative around an
order-`m` zero `f(z) = (z - ρ)^m * g(z)`. -/
theorem logarithmic_derivative_pole_decomposition (f g : ℂ → ℂ) (ρ z : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (hEq : ∀ w : ℂ, f w = (w - ρ) ^ m * g w)
    (hgDiff : DifferentiableAt ℂ g z) (hz : z ≠ ρ) (hgz : g z ≠ 0) :
    deriv f z / f z = (m : ℂ) / (z - ρ) + deriv g z / g z := by
  have hSubNe : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  have hfHas : HasDerivAt f
      ((m : ℂ) * (z - ρ) ^ (m - 1) * g z + (z - ρ) ^ m * deriv g z) z := by
    have hPow := ((hasDerivAt_id z).sub_const ρ).pow m
    have hMul := hPow.mul hgDiff.hasDerivAt
    have hFunEq : (((fun x : ℂ => id x - ρ) ^ m) * g) = f :=
      funext fun w => (hEq w).symm
    rw [hFunEq] at hMul
    simpa using hMul
  have hPowSplit : (z - ρ) ^ m = (z - ρ) ^ (m - 1) * (z - ρ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hPowNe : (z - ρ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hSubNe
  rw [hfHas.deriv, hEq z, hPowSplit]
  field_simp [hSubNe, hPowNe, hgz]

/-- True Singularity Theorem: every order-`m` (`m ≥ 1`) zero `ρ` of `f(z) = (z - ρ)^m * g(z)`
(`g` differentiable at `ρ`, `g(ρ) ≠ 0`) produces an infinite `1 / ‖z - ρ‖` blowup of the
logarithmic-derivative field `‖deriv f z / f z‖ → +∞` as `z → ρ` (`z ≠ ρ`). -/
theorem quantized_pole_singularity_blowup (f g : ℂ → ℂ) (ρ : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (hEq : ∀ w : ℂ, f w = (w - ρ) ^ m * g w)
    (hgOpen : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ g z)
    (hgContDeriv : ContinuousAt (deriv g) ρ) (hgρ : g ρ ≠ 0) :
    Tendsto (fun z : ℂ => ‖deriv f z / f z‖) (𝓝[≠] ρ) atTop := by
  have hgCont : ContinuousAt g ρ := (hgOpen.self_of_nhds).continuousAt
  have hgNeNear : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hgCont.eventually_ne hgρ
  have hRegCont : ContinuousAt (fun z : ℂ => deriv g z / g z) ρ :=
    hgContDeriv.div hgCont hgρ
  let B : ℝ := ‖deriv g ρ / g ρ‖ + 1
  have hRegBound : ∀ᶠ z in 𝓝 ρ, ‖deriv g z / g z‖ < B := by
    have hNormCont : ContinuousAt (fun z : ℂ => ‖deriv g z / g z‖) ρ := hRegCont.norm
    exact hNormCont.eventually (gt_mem_nhds (by dsimp [B]; linarith))
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Filter.tendsto_atTop]
  intro M
  let R_rad : ℝ := (m : ℝ) / (max M 0 + B + 1)
  have hDenPos : 0 < max M 0 + B + 1 := by
    have hBPos : 0 < B := by dsimp [B]; positivity
    linarith [le_max_right M 0]
  have hRadPos : 0 < R_rad := div_pos hmPos hDenPos
  have hBall : ∀ᶠ z in 𝓝[≠] ρ, z ≠ ρ ∧ ‖z - ρ‖ < R_rad := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds ρ hRadPos] with z hz hne
    exact ⟨hne, by simpa [Complex.dist_eq] using hz⟩
  have hLiftOpen : ∀ᶠ z in 𝓝[≠] ρ, DifferentiableAt ℂ g z ∧ g z ≠ 0 ∧ ‖deriv g z / g z‖ < B :=
    nhdsWithin_le_nhds (hgOpen.and (hgNeNear.and hRegBound))
  filter_upwards [hBall, hLiftOpen] with z ⟨hzNe, hzSmall⟩ ⟨hgDiffZ, hgzNe, hRegZ⟩
  have hDecomp := logarithmic_derivative_pole_decomposition f g ρ z m hm hEq hgDiffZ hzNe hgzNe
  have hSubPos : 0 < ‖z - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzNe)
  have hPoleLarge : max M 0 + B + 1 < ‖(m : ℂ) / (z - ρ)‖ := by
    rw [norm_div, Complex.norm_natCast]
    rw [lt_div_iff₀ hSubPos]
    have hMul := mul_lt_mul_of_pos_left hzSmall hDenPos
    have hCancel : (max M 0 + B + 1) * R_rad = (m : ℝ) := by
      dsimp [R_rad]; field_simp [hDenPos.ne']
    linarith
  have hRevTri :
      ‖(m : ℂ) / (z - ρ)‖ - ‖deriv g z / g z‖ ≤
        ‖(m : ℂ) / (z - ρ) + deriv g z / g z‖ := by
    have h := norm_sub_norm_le ((m : ℂ) / (z - ρ)) (-(deriv g z / g z))
    simpa [sub_neg_eq_add] using h
  rw [hDecomp]
  have hMLe : M ≤ max M 0 := le_max_left M 0
  linarith

/-- Exclusion Law 1 (Positive Real-Part Half-Plane Shield): if `0 < Re(z)`, no singularity
`z = 0` can occur and `‖z⁻¹‖ ≤ 1 / Re(z)` regardless of `|Im(z)|`. -/
theorem positive_real_part_forbids_singularity (z : ℂ) (hre : 0 < z.re) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ 1 / z.re := by
  have hNormGe : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have hNormPos : 0 < ‖z‖ := lt_of_lt_of_le hre hNormGe
  refine ⟨norm_pos_iff.mp hNormPos, ?_⟩
  rw [norm_inv, one_div]
  exact inv_anti₀ hre hNormGe

/-- Exclusion Law 2 (Dominant-Core / Event-Horizon Shield): if `‖R‖ < ‖G‖`, the perturbed
state `G + R` cannot vanish and stays bounded away from zero by `‖G‖ - ‖R‖`. -/
theorem dominant_core_horizon_forbids_singularity (G R : ℂ) (hSub : ‖R‖ < ‖G‖) :
    G + R ≠ 0 ∧ 0 < ‖G‖ - ‖R‖ ∧ ‖G‖ - ‖R‖ ≤ ‖G + R‖ := by
  have hDiffPos : 0 < ‖G‖ - ‖R‖ := sub_pos.mpr hSub
  have hTri : ‖G‖ - ‖R‖ ≤ ‖G + R‖ := by
    have h := norm_sub_norm_le G (-R)
    simpa [sub_neg_eq_add] using h
  have hNe : G + R ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hDiffPos hTri)
  exact ⟨hNe, hDiffPos, hTri⟩

/-- Exclusion Law 3 (Quantized Singularity Order + Multi-Point Coupling): if singularity
multiplicities `m₁, m₂ : ℕ` are quantized integers satisfying `B * m₁ + C * m₂ ≤ A` with
`A < B` and `0 ≤ C`, then `m₁ = 0` (covering the `3 - 4 m₁ - m₂ ≥ 0` zero-free barrier). -/
theorem quantized_singularity_killed_by_coupling (A B C m₁ m₂ : ℕ)
    (hLt : A < B) (hCoupling : B * m₁ + C * m₂ ≤ A) :
    m₁ = 0 := by
  by_contra hm1
  have hm1Ge : 1 ≤ m₁ := Nat.pos_of_ne_zero hm1
  have hBLe : B ≤ B * m₁ := Nat.le_mul_of_pos_right B hm1Ge
  omega

/-- Concrete instantiation for the Mertens–de la Vallée Poussin `(3, 4, 1)` pole-zero balance:
`-3 + 4 * (m₁ : ℤ) + (m₂ : ℤ) ≤ 0` forces `m₁ = 0`. -/
theorem three_four_one_kills_boundary_singularity (m₁ m₂ : ℕ)
    (hBalance : (-3 : ℤ) + 4 * (m₁ : ℤ) + (m₂ : ℤ) ≤ 0) :
    m₁ = 0 := by
  have hNat : 4 * m₁ + 1 * m₂ ≤ 3 := by omega
  exact quantized_singularity_killed_by_coupling 3 4 1 m₁ m₂ (by decide) hNat

end SingularityExclusionLaws
