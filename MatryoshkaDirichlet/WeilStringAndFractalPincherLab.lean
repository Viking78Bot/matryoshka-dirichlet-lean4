import Mathlib

/-!
# Module 17: Arithmetic String Positivity, Off-Line Hyperbolic Blowup, and 3rd-Order Zero-Drift Pincher

Unites the three pillars selected for the 8-hour engineering experiment (`0 sorryAx`):
1. **`weil_string_gram_mode_nonneg`**: Finite-packet Weil–Bochner Gram positivity — for any finite
   index set `S`, amplitudes `c : ι → ℂ`, and string node positions `u : ι → ℝ`, the pairwise
   interference sum `∑ i ∈ S, ∑ j ∈ S, (star (c i) * c j * exp(I * ω * (u j - u i))).re` equals
   `‖∑ j ∈ S, c j * exp(I * ω * u j)‖ ^ 2 ≥ 0` identically at every real eigenfrequency `ω : ℝ`.
2. **`offline_string_hyperbolic_blowup`**: Critical-line vs off-line string growth dichotomy —
   for any real string length `Λ ≥ 0`, critical-line modes `ρ = 1/2 + iγ` have unit amplitude
   `‖exp((ρ - 1/2) * Λ)‖ = 1`, whereas any symmetric off-line pair at `σ₀ > 1/2` (`Δ = σ₀ - 1/2 > 0`)
   satisfies `(‖exp((Δ + iγ) * Λ)‖ + ‖exp((-Δ + iγ) * Λ)‖) / 2 = cosh(Δ * Λ) ≥ 1 + (Δ * Λ)² / 2`!
3. **`zero_drift_cesaro_boundary_vanishes`**: In the 2-level Nested Abel–Cesàro Pincher, if a
   Matryoshka-orthogonalized sequence satisfies zero total sum (`A(M - 1) = 0`) and zero Cesàro
   mean (`C₂(M - 2) = 0`), both boundary terms vanish identically and the weighted sum reduces
   purely to the concave interior curvature `∑_{k < M - 2} Δ²w(k) * C₂(k)` bounded by
   `((w 2 - w 1) - (w M - w (M - 1))) * B_ces`.
4. **`third_order_concave_diff_telescoping`**: Iterating "тиски в тисках" to **Level 3** — whenever
   negative second differences `d₂(k) = -(w(k+3) - 2w(k+2) + w(k+1))` are non-increasing
   (`d₂(k + 1) ≤ d₂(k)`, as holds for `w(n) = n^{2σ - 1}` on `1/2 < σ < 1` since `w'''(x) > 0`),
   every third difference `Δ³w(k) = d₂(k) - d₂(k + 1) ≥ 0` has constant sign and sums
   telescopically to `(2 * w 2 - w 3 - w 1) - d₂(N)`.
-/

namespace WeilStringAndFractalPincherLab

open Finset
open scoped BigOperators

/-- Finite-Packet Weil–Bochner String Positivity: at every real frequency `ω : ℝ`, the pairwise
interference matrix over arbitrary prime-log nodes `u : ι → ℝ` is an exact norm-square `≥ 0`. -/
theorem weil_string_gram_mode_nonneg {ι : Type*} (S : Finset ι) (c : ι → ℂ) (u : ι → ℝ) (ω : ℝ) :
    (∑ i ∈ S, ∑ j ∈ S,
        (star (c i) * c j *
          Complex.exp (Complex.I * (ω : ℂ) * ((u j - u i : ℝ) : ℂ))).re) =
      ‖∑ j ∈ S, c j * Complex.exp (Complex.I * (ω : ℂ) * (u j : ℂ))‖ ^ 2 ∧
    0 ≤ ∑ i ∈ S, ∑ j ∈ S,
        (star (c i) * c j *
          Complex.exp (Complex.I * (ω : ℂ) * ((u j - u i : ℝ) : ℂ))).re := by
  let v : ι → ℂ := fun j => c j * Complex.exp (Complex.I * (ω : ℂ) * (u j : ℂ))
  have hPair : ∀ i j : ι,
      star (c i) * c j * Complex.exp (Complex.I * (ω : ℂ) * ((u j - u i : ℝ) : ℂ)) =
        star (v i) * v j := by
    intro i j
    dsimp [v]
    rw [map_mul]
    have hStarExp : (starRingEnd ℂ) (Complex.exp (Complex.I * (ω : ℂ) * (u i : ℂ))) =
        Complex.exp (-(Complex.I * (ω : ℂ) * (u i : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    rw [hStarExp]
    have hSplit : Complex.I * (ω : ℂ) * ((u j - u i : ℝ) : ℂ) =
        -(Complex.I * (ω : ℂ) * (u i : ℂ)) + Complex.I * (ω : ℂ) * (u j : ℂ) := by
      push_cast; ring
    rw [hSplit, Complex.exp_add]
    ring
  have hId :
      (∑ i ∈ S, ∑ j ∈ S,
          (star (c i) * c j *
            Complex.exp (Complex.I * (ω : ℂ) * ((u j - u i : ℝ) : ℂ))).re) =
        ‖∑ j ∈ S, v j‖ ^ 2 := by
    simp_rw [hPair]
    have hReSum :
        (∑ i ∈ S, ∑ j ∈ S, (star (v i) * v j).re) =
          (∑ i ∈ S, ∑ j ∈ S, star (v i) * v j).re := by
      simp_rw [← Complex.re_sum]
    rw [hReSum]
    have hFactor :
        (∑ i ∈ S, ∑ j ∈ S, star (v i) * v j) =
          star (∑ i ∈ S, v i) * (∑ j ∈ S, v j) := by
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [hFactor]
    let Z : ℂ := ∑ j ∈ S, v j
    change (star Z * Z).re = ‖Z‖ ^ 2
    rw [Complex.sq_norm]
    have hConj : star Z * Z = ((Complex.normSq Z : ℝ) : ℂ) := by
      change (starRingEnd ℂ) Z * Z = _
      rw [mul_comm, Complex.mul_conj]
    rw [hConj, Complex.ofReal_re]
  exact ⟨hId, by rw [hId]; positivity⟩

/-- Quadratic lower bound `1 + x² / 2 ≤ (exp x + exp (-x)) / 2` for `x ≥ 0`. -/
private lemma cosh_quadratic_lower_bound (x : ℝ) (hx : 0 ≤ x) :
    1 + x ^ 2 / 2 ≤ (Real.exp x + Real.exp (-x)) / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hxPos
  · simp
  · have hDeriv2NN : ∀ t : ℝ, 0 ≤ (Real.exp t + Real.exp (-t)) / 2 - 1 := by
      intro t
      have hProd : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hPos : 0 < Real.exp t := Real.exp_pos t
      have hId : (Real.exp t + Real.exp (-t)) / 2 - 1 =
          (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by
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
    let g0 : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2 - (1 + t ^ 2 / 2)
    have hg0Deriv : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := by
      intro t
      have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have he2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg
        have hEqD : Real.exp (-t) * -1 = -Real.exp (-t) := by ring
        rwa [hEqD] at h
      have hsq : HasDerivAt (fun u : ℝ => u * u) (1 * t + t * 1) t :=
        (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have hp2 : HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2) t t := by
        have hFn : (fun u : ℝ => 1 + u ^ 2 / 2) = (fun u : ℝ => 1 + (u * u) / 2) := by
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
    have hcPos : 0 ≤ c := le_of_lt hcMem.1
    have hg1cNN : 0 ≤ g1 c := by
      have h0 : g1 0 = 0 := by simp [g1]
      rw [← h0]
      exact hg1Mono hcPos
    have hg0_zero : g0 0 = 0 := by simp [g0]
    rw [hg0_zero, sub_zero, sub_zero] at hcSlope
    have hg0xNN : 0 ≤ g0 x := by
      have hMul := mul_nonneg hg1cNN (le_of_lt hxPos)
      rw [hcSlope, div_mul_cancel₀ _ hxPos.ne'] at hMul
      exact hMul
    dsimp [g0] at hg0xNN
    linarith

/-- Off-Line String Mode Hyperbolic Blowup: critical-line modes keep unit norm `1` for all `Λ ≥ 0`,
whereas an off-line zero pair with shift `Δ = σ₀ - 1/2 > 0` grows at least as `1 + (Δ * Λ)² / 2`. -/
theorem offline_string_hyperbolic_blowup (Δ γ Λ : ℝ) (hΔ : 0 ≤ Δ) (hΛ : 0 ≤ Λ) :
    ‖Complex.exp ((Complex.I * (γ : ℂ)) * (Λ : ℂ))‖ = 1 ∧
    1 + (Δ * Λ) ^ 2 / 2 ≤
      (‖Complex.exp (((Δ : ℂ) + Complex.I * (γ : ℂ)) * (Λ : ℂ))‖ +
        ‖Complex.exp (((-Δ : ℂ) + Complex.I * (γ : ℂ)) * (Λ : ℂ))‖) / 2 := by
  have hOnLine : ‖Complex.exp ((Complex.I * (γ : ℂ)) * (Λ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hEq : (Complex.I * (γ : ℂ)) * (Λ : ℂ) = ((γ * Λ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hEq, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  refine ⟨hOnLine, ?_⟩
  rw [Complex.norm_exp, Complex.norm_exp]
  have hRe1 : (((Δ : ℂ) + Complex.I * (γ : ℂ)) * (Λ : ℂ)).re = Δ * Λ := by
    have hEq : ((Δ : ℂ) + Complex.I * (γ : ℂ)) * (Λ : ℂ) =
        ((Δ * Λ : ℝ) : ℂ) + ((γ * Λ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hEq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]; ring
  have hRe2 : (((-Δ : ℂ) + Complex.I * (γ : ℂ)) * (Λ : ℂ)).re = -(Δ * Λ) := by
    have hEq : ((-Δ : ℂ) + Complex.I * (γ : ℂ)) * (Λ : ℂ) =
        ((-(Δ * Λ) : ℝ) : ℂ) + ((γ * Λ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hEq, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]; ring
  rw [hRe1, hRe2]
  exact cosh_quadratic_lower_bound (Δ * Λ) (mul_nonneg hΔ hΛ)

/-- Zero-Drift Cesàro Pincher Theorem: when a Matryoshka-balanced block `u` has zero sum
(`A(M - 1) = 0`) and zero Cesàro mean (`C₂(M - 2) = 0`), BOTH boundary terms drop out! -/
theorem zero_drift_cesaro_boundary_vanishes (w : ℕ → ℝ) (u : ℕ → ℂ) (M : ℕ) (hM : 2 ≤ M)
    (B_ces : ℝ)
    (hConcave : ∀ k : ℕ, w (k + 3) - w (k + 2) ≤ w (k + 2) - w (k + 1))
    (hZeroSum : (∑ j ∈ Finset.range M, u (j + 1)) = 0)
    (hZeroCes : (∑ i ∈ Finset.range (M - 1), ∑ j ∈ Finset.range (i + 1), u (j + 1)) = 0)
    (hCesBound : ∀ k < M - 2,
      ‖∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), u (j + 1)‖ ≤ B_ces) :
    ‖∑ k ∈ Finset.range M, (w (k + 1) : ℂ) * u (k + 1)‖ ≤
      ((w 2 - w 1) - (w M - w (M - 1))) * B_ces := by
  let A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), u (j + 1)
  let C₂ : ℕ → ℂ := fun k => ∑ i ∈ Finset.range (k + 1), A i
  -- Prove exact 2-level identity directly by induction or reuse helper
  have hAbel1 : ∀ (wt : ℕ → ℝ) (v : ℕ → ℂ) (K : ℕ), 1 ≤ K →
      (∑ k ∈ Finset.range K, (wt (k + 1) : ℂ) * v k) =
        (wt K : ℂ) * (∑ j ∈ Finset.range K, v j) -
          ∑ k ∈ Finset.range (K - 1),
            ((wt (k + 2) - wt (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), v j) := by
    intro wt v K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ m _hm ih =>
      have hSub : m + 1 - 1 = m := by omega
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hSub, Finset.sum_range_succ (f := fun k => (wt (k + 1) : ℂ) * v k) m, ih]
      conv_rhs =>
        rw [hm1, Finset.sum_range_succ
          (f := fun k => ((wt (k + 2) - wt (k + 1) : ℝ) : ℂ) *
            (∑ j ∈ Finset.range (k + 1), v j)) (m - 1)]
      rw [← hm1, show m - 1 + 2 = m + 1 by omega]
      rw [Finset.sum_range_succ (f := v) m, Complex.ofReal_sub]
      ring
  have h1 := hAbel1 w (fun k => u (k + 1)) M (by omega)
  let dw : ℕ → ℝ := fun n => w (n + 1) - w n
  have h2 := hAbel1 dw A (M - 1) (by omega)
  have hLhs2 :
      (∑ k ∈ Finset.range (M - 1), ((w (k + 2) - w (k + 1) : ℝ) : ℂ) * A k) =
        ∑ k ∈ Finset.range (M - 1), (dw (k + 1) : ℂ) * A k := by
    apply Finset.sum_congr rfl; intro k _; dsimp [dw]
  rw [hLhs2, hZeroSum, mul_zero, zero_sub] at h1
  have hZeroCesEq : (∑ j ∈ Finset.range (M - 1), A j) = 0 := hZeroCes
  rw [hZeroCesEq, mul_zero, zero_sub, show M - 1 - 1 = M - 2 by omega] at h2
  have hCollapse :
      (∑ k ∈ Finset.range M, (w (k + 1) : ℂ) * u (k + 1)) =
        ∑ k ∈ Finset.range (M - 2),
          ((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ) * C₂ k := by
    rw [h1, h2, neg_neg]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [dw, C₂]
    congr 2
    ring
  rw [hCollapse]
  have hNeg2NN : ∀ k : ℕ, 0 ≤ -(w (k + 3) - 2 * w (k + 2) + w (k + 1)) :=
    fun k => by linarith [hConcave k]
  have hTele : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, -(w (k + 3) - 2 * w (k + 2) + w (k + 1))) =
        (w 2 - w 1) - (w (N + 2) - w (N + 1)) := by
    intro N; induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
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
        have hkLt : k < M - 2 := Finset.mem_range.mp hk
        have hAbs : ‖((w (k + 3) - 2 * w (k + 2) + w (k + 1) : ℝ) : ℂ)‖ =
            -(w (k + 3) - 2 * w (k + 2) + w (k + 1)) := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hNeg2NN k])]
        rw [norm_mul, hAbs]
        exact mul_le_mul_of_nonneg_left (hCesBound k hkLt) (hNeg2NN k)
    _ = (∑ k ∈ Finset.range (M - 2), -(w (k + 3) - 2 * w (k + 2) + w (k + 1))) * B_ces :=
        (Finset.sum_mul _ _ _).symm
    _ = ((w 2 - w 1) - (w M - w (M - 1))) * B_ces := by
        rw [hTele (M - 2), show M - 2 + 2 = M by omega, show M - 2 + 1 = M - 1 by omega]

/-- Third-Order ("Pincher-in-Pincher-in-Pincher") Difference Telescoping: whenever negative second
differences `d₂(k) = -(w(k+3) - 2 w(k+2) + w(k+1))` are non-increasing, every third difference
`w(k+4) - 3 w(k+3) + 3 w(k+2) - w(k+1) ≥ 0` has constant sign and sums identically to
`(2 w 2 - w 3 - w 1) - d₂(N)`. -/
theorem third_order_concave_diff_telescoping (w : ℕ → ℝ)
    (hConvexD2 : ∀ k : ℕ,
      -(w (k + 4) - 2 * w (k + 3) + w (k + 2)) ≤ -(w (k + 3) - 2 * w (k + 2) + w (k + 1))) :
    (∀ k : ℕ, 0 ≤ w (k + 4) - 3 * w (k + 3) + 3 * w (k + 2) - w (k + 1)) ∧
    ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (w (k + 4) - 3 * w (k + 3) + 3 * w (k + 2) - w (k + 1))) =
        (2 * w 2 - w 3 - w 1) + (w (N + 3) - 2 * w (N + 2) + w (N + 1)) := by
  refine ⟨fun k => by linarith [hConvexD2 k], ?_⟩
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end WeilStringAndFractalPincherLab
