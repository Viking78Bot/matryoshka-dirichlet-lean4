import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse-Hole Energy Cost, Möbius Low-Frequency Annihilation & Quartic Sobolev Halo

Formalizes five unconditional theorems (`0 sorryAx`) quantifying the energy required to
punch a zero ("hole") `ζ(ρ) = 0` at height `t` and abscissa `σ > 1/2` via the truncated
inverse-zeta Möbius mollifier `M_X(s) = ∑_{1 ≤ d ≤ X} μ(d) d^{-s}`:

1. `moebius_divisor_sum_complex`: Exact Möbius divisor-sum orthogonality
   `∑_{d ∈ n.divisors} (μ(d) : ℂ) = if n = 1 then 1 else 0` for `n ≥ 1`.
2. `inverse_hole_low_freq_annihilation`: Multiplying the truncated Dirichlet series
   `ζ_Y(s) = ∑_{1 ≤ m ≤ Y} m^{-s}` by the truncated inverse `M_X(s)` (`1 ≤ X ≤ Y`)
   annihilates **every** low-frequency mode `1 ≤ m · d ≤ X` in `1 - ζ_Y(s) M_X(s)`,
   leaving strictly high-frequency products `m · d > X`.
3. `hole_creation_energy_lower_bound`: Any dyadic high-frequency packet
   `∑_{N < n ≤ 2N} c_n n^{-σ - it}` (`N ≥ 1`, `σ ≥ 0`) achieving hole-detection amplitude
   `≥ δ` must expend unweighted coefficient/wave `L²` energy
   `∑_{N < n ≤ 2N} ‖c_n‖² ≥ δ² · N^{2σ - 1}`, growing exponentially in `σ > 1/2`.
4. `quartic_young_perturbation_bound`: Exact algebraic square inequality
   `4 a³ b ≤ 3 a⁴ + b⁴` for `a, b ≥ 0` via `(a - b)² (3a² + 2ab + b²) ≥ 0`.
5. `quartic_sobolev_halo_inequality`: Singularity-free 1D quartic Sobolev local integral
   majorant `‖g(t)‖⁴ ≤ ∫_{t - 1/2}^{t + 1/2} (4 ‖g(u)‖⁴ + ‖g'(u)‖⁴) du` for any `C¹` curve
   `g : ℝ → ℂ`.
-/

namespace InverseHoleEnergyAndMollifier

open Finset Complex MeasureTheory
open scoped BigOperators

/-- Möbius divisor-sum orthogonality over `ℂ` for `n ≥ 1`. -/
theorem moebius_divisor_sum_complex (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) = if n = 1 then 1 else 0 := by
  have hInt : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if n = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      Nat.sum_divisorsAntidiagonal
        (f := fun x y => ArithmeticFunction.moebius x *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
    have hsum :
        (∑ d ∈ n.divisors,
          ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d)) =
          ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdLe : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
      have hdivPos : 0 < n / d := Nat.div_pos hdLe hdPos
      simp [ArithmeticFunction.zeta_apply, hdivPos.ne']
    rw [hsum] at h
    exact h
  have hCast := congr_arg (Int.cast : ℤ → ℂ) hInt
  push_cast at hCast
  split_ifs at hCast ⊢ <;> exact hCast

/-- Exact low-frequency annihilation in the inverse-hole detector `1 - ζ_Y(s) M_X(s)`:
for `1 ≤ X ≤ Y` and any `s ∈ ℂ`, every product mode `m · d ≤ X` cancels identically,
leaving strictly high frequencies `X < m · d`. -/
theorem inverse_hole_low_freq_annihilation (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y) (s : ℂ) :
    (1 : ℂ) -
        (∑ m ∈ Finset.Icc 1 Y, (m : ℂ) ^ (-s)) *
          (∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) =
      - ∑ p ∈ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 X).filter (fun p => X < p.1 * p.2),
          (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by
  let P := Finset.Icc 1 Y ×ˢ Finset.Icc 1 X
  let term : ℕ × ℕ → ℂ := fun p =>
    (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s)
  have hProd :
      (∑ m ∈ Finset.Icc 1 Y, (m : ℂ) ^ (-s)) *
          (∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) =
        ∑ p ∈ P, term p := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    dsimp [term]
    have hmNN : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
    have hdNN : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
    have hcpow : (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s) = ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by
      have h := Complex.mul_cpow_ofReal_nonneg hmNN hdNN (-s)
      simpa [Nat.cast_mul] using h.symm
    calc
      (p.1 : ℂ) ^ (-s) * ((ArithmeticFunction.moebius p.2 : ℂ) * (p.2 : ℂ) ^ (-s))
        = (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) := by ring
      _ = (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) := by rw [hcpow]
  have hSplit :
      ∑ p ∈ P, term p =
        (∑ p ∈ P.filter (fun p => p.1 * p.2 ≤ X), term p) +
          (∑ p ∈ P.filter (fun p => ¬ p.1 * p.2 ≤ X), term p) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 * p.2 ≤ X) term).symm
  have hLow : ∑ p ∈ P.filter (fun p => p.1 * p.2 ≤ X), term p = 1 := by
    let P_low := P.filter (fun p => p.1 * p.2 ≤ X)
    have hMaps : ∀ p ∈ P_low, p.1 * p.2 ∈ Finset.Icc 1 X := by
      intro p hp
      simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hMaps]
    have hFiber : ∀ k ∈ Finset.Icc 1 X,
        (∑ p ∈ P_low.filter (fun p => p.1 * p.2 = k), term p) =
          if k = 1 then 1 else 0 := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkPos : 0 < k := hk.1
      have hBij :
          (∑ p ∈ P_low.filter (fun p => p.1 * p.2 = k), term p) =
            ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℂ) * (k : ℂ) ^ (-s) := by
        refine Finset.sum_nbij' (fun p => p.2) (fun d => (k / d, d)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          exact Nat.mem_divisors.mpr ⟨⟨p.1, by linarith [hp.2, mul_comm p.1 p.2]⟩, hkPos.ne'⟩
        · intro d hd
          have hdPos : 0 < d := Nat.pos_of_mem_divisors hd
          have hdDvd : d ∣ k := Nat.dvd_of_mem_divisors hd
          have hdLeK : d ≤ k := Nat.le_of_dvd hkPos hdDvd
          have hqPos : 1 ≤ k / d := Nat.div_pos hdLeK hdPos
          have hqLeY : k / d ≤ Y := (Nat.div_le_self k d).trans (hk.2.trans hXY)
          have hmul : (k / d) * d = k := Nat.div_mul_cancel hdDvd
          simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨⟨hqPos, hqLeY⟩, ⟨hdPos, hdLeK.trans hk.2⟩⟩, hmul.trans_le hk.2⟩, hmul⟩
        · intro p hp
          simp only [P_low, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
          ext
          · dsimp
            rw [← hp.2]
            exact Nat.mul_div_cancel p.1 hp.1.1.2.1
          · rfl
        · intro _ _; rfl
        · intro p hp
          simp only [P_low, Finset.mem_filter] at hp
          dsimp [term]
          rw [hp.2]
      rw [hBij, ← Finset.sum_mul, moebius_divisor_sum_complex k hkPos]
      split_ifs with hk1
      · subst hk1; simp
      · simp
    rw [Finset.sum_congr rfl hFiber]
    have h1Mem : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX⟩
    simp [h1Mem]
  have hFilterEq :
      P.filter (fun p => ¬ p.1 * p.2 ≤ X) = P.filter (fun p => X < p.1 * p.2) := by
    ext p; simp [not_le]
  rw [hProd, hSplit, hLow, hFilterEq]
  ring

/-- Minimum unweighted coefficient `L²` energy required for a dyadic tail
`∑_{N < n ≤ 2N} c_n n^{-σ - it}` (`N ≥ 1`, `σ ≥ 0`) to reach hole-punching amplitude `δ`:
`∑_{N < n ≤ 2N} ‖c_n‖² ≥ δ² · N^{2σ - 1}`. -/
theorem hole_creation_energy_lower_bound (N : ℕ) (hN : 1 ≤ N) (σ t δ : ℝ)
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (c : ℕ → ℂ)
    (hAmp : δ ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
      c n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ)))‖) :
    δ ^ 2 * (N : ℝ) ^ (2 * σ - 1) ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖c n‖ ^ 2 := by
  let I := Finset.Ioc N (2 * N)
  let s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hTri : δ ≤ ∑ n ∈ I, ‖c n‖ * ‖(n : ℂ) ^ (-s)‖ := by
    refine hAmp.trans ((norm_sum_le I _).trans ?_)
    apply Finset.sum_le_sum
    intro n _
    rw [norm_mul]
  have hCS :
      (∑ n ∈ I, ‖c n‖ * ‖(n : ℂ) ^ (-s)‖) ^ 2 ≤
        (∑ n ∈ I, ‖c n‖ ^ 2) * (∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖c n‖) (fun n => ‖(n : ℂ) ^ (-s)‖)
  have hSqLe : δ ^ 2 ≤ (∑ n ∈ I, ‖c n‖ ^ 2) * (∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2) :=
    (pow_le_pow_left₀ hδ hTri 2).trans hCS
  have hWeightLe : ∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2 ≤ (N : ℝ) ^ (1 - 2 * σ) := by
    have hTerm : ∀ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2 ≤ (N : ℝ) ^ (-2 * σ) := by
      intro n hn
      simp only [I, Finset.mem_Ioc] at hn
      have hnPos : 0 < n := lt_of_le_of_lt (Nat.zero_le N) hn.1
      have hnRPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
      have hNLe : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
      have hNorm : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-σ) := by
        have hre : (-s).re = -σ := by simp [s]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnRPos, hre]
      rw [hNorm, ← Real.rpow_natCast, ← Real.rpow_mul hnRPos.le,
        show (-σ) * (2 : ℕ) = -2 * σ by push_cast; ring]
      exact Real.rpow_le_rpow_of_nonpos hNpos hNLe (by linarith)
    calc
      ∑ n ∈ I, ‖(n : ℂ) ^ (-s)‖ ^ 2
        ≤ ∑ _n ∈ I, (N : ℝ) ^ (-2 * σ) := Finset.sum_le_sum hTerm
      _ = (I.card : ℝ) * (N : ℝ) ^ (-2 * σ) := by simp
      _ = (N : ℝ) * (N : ℝ) ^ (-2 * σ) := by
          have hcard : I.card = N := by simp [I]; omega
          rw [hcard]
      _ = (N : ℝ) ^ (1 - 2 * σ) := by
          nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]
          congr 1; ring
  have hProd : δ ^ 2 ≤ (∑ n ∈ I, ‖c n‖ ^ 2) * (N : ℝ) ^ (1 - 2 * σ) :=
    hSqLe.trans (mul_le_mul_of_nonneg_left hWeightLe
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    δ ^ 2 * (N : ℝ) ^ (2 * σ - 1)
      ≤ ((∑ n ∈ I, ‖c n‖ ^ 2) * (N : ℝ) ^ (1 - 2 * σ)) * (N : ℝ) ^ (2 * σ - 1) :=
        mul_le_mul_of_nonneg_right hProd (Real.rpow_nonneg hNpos.le _)
    _ = (∑ n ∈ I, ‖c n‖ ^ 2) * ((N : ℝ) ^ (1 - 2 * σ) * (N : ℝ) ^ (2 * σ - 1)) := by ring
    _ = ∑ n ∈ I, ‖c n‖ ^ 2 := by
        rw [← Real.rpow_add hNpos, show (1 - 2 * σ) + (2 * σ - 1) = 0 by ring,
          Real.rpow_zero, mul_one]

/-- Algebraic Young/AM-GM square inequality `4 a³ b ≤ 3 a⁴ + b⁴` for `a, b ≥ 0`. -/
theorem quartic_young_perturbation_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a ^ 3 * b ≤ 3 * a ^ 4 + b ^ 4 := by
  have hsq : 0 ≤ (a - b) ^ 2 * (3 * a ^ 2 + 2 * a * b + b ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith

/-- Singularity-free 1D quartic Sobolev perturbation-halo inequality: for every `C¹` curve
`g : ℝ → ℂ` and every center `t ∈ ℝ`,
`‖g(t)‖⁴ ≤ ∫_{t - 1/2}^{t + 1/2} (4 ‖g(u)‖⁴ + ‖g'(u)‖⁴) du`. -/
theorem quartic_sobolev_halo_inequality (g g' : ℝ → ℂ)
    (hg : ∀ u : ℝ, HasDerivAt g (g' u) u) (hg'Cont : Continuous g') (t : ℝ) :
    ‖g t‖ ^ 4 ≤ ∫ u in (t - 1 / 2)..(t + 1 / 2), (4 * ‖g u‖ ^ 4 + ‖g' u‖ ^ 4) := by
  have hgCont : Continuous g := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
  let G : ℝ → ℂ := fun u => g u * g u
  let G' : ℝ → ℂ := fun u => 2 * g u * g' u
  have hG : ∀ u : ℝ, HasDerivAt G (G' u) u := by
    intro u
    have h := (hg u).mul (hg u)
    have hEq : g' u * g u + g u * g' u = G' u := by change g' u * g u + g u * g' u = 2 * g u * g' u; ring
    rwa [hEq] at h
  let F : ℝ → ℝ := fun u => (G u).re ^ 2 + (G u).im ^ 2
  let F' : ℝ → ℝ := fun u => 2 * (G u).re * (G' u).re + 2 * (G u).im * (G' u).im
  have hFEq : ∀ u : ℝ, F u = ‖g u‖ ^ 4 := by
    intro u
    have h1 : F u = ‖G u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (G u).re ^ 2 + (G u).im ^ 2 = (G u).re * (G u).re + (G u).im * (G u).im
      ring
    have h2 : ‖G u‖ = ‖g u‖ ^ 2 := by change ‖g u * g u‖ = ‖g u‖ ^ 2; rw [norm_mul, sq]
    rw [h1, h2]; ring
  have hFDeriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have hre : HasDerivAt (fun x => (G x).re) (G' u).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hG u)
    have him : HasDerivAt (fun x => (G x).im) (G' u).im u :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hG u)
    have hsum := (hre.pow 2).add (him.pow 2)
    have hEq : (2 : ℕ) * (G u).re ^ (2 - 1) * (G' u).re +
        (2 : ℕ) * (G u).im ^ (2 - 1) * (G' u).im = F' u := by
      change (2 : ℝ) * (G u).re ^ 1 * (G' u).re + (2 : ℝ) * (G u).im ^ 1 * (G' u).im =
        2 * (G u).re * (G' u).re + 2 * (G u).im * (G' u).im
      ring
    rwa [hEq] at hsum
  have hF'Cont : Continuous F' := by
    have hGCont : Continuous G := hgCont.mul hgCont
    have hG'Cont : Continuous G' := (continuous_const.mul hgCont).mul hg'Cont
    dsimp [F']
    continuity
  let M_fn : ℝ → ℝ := fun v => 3 * ‖g v‖ ^ 4 + ‖g' v‖ ^ 4
  have hMCont : Continuous M_fn := by
    dsimp [M_fn]; continuity
  have hF'Bound : ∀ v : ℝ, |F' v| ≤ M_fn v := by
    intro v
    have hCS : |F' v| ≤ 2 * ‖G v‖ * ‖G' v‖ := by
      have hSq : (F' v) ^ 2 ≤ (2 * ‖G v‖ * ‖G' v‖) ^ 2 := by
        have hN1 : ‖G v‖ ^ 2 = (G v).re ^ 2 + (G v).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hN2 : ‖G' v‖ ^ 2 = (G' v).re ^ 2 + (G' v).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hLag : 0 ≤ (2 * ((G v).re * (G' v).im - (G v).im * (G' v).re)) ^ 2 := sq_nonneg _
        dsimp [F']
        nlinarith [hN1, hN2, hLag]
      exact (sq_le_sq.mp hSq).trans_eq (abs_of_nonneg (by positivity))
    have hProd : 2 * ‖G v‖ * ‖G' v‖ = 4 * ‖g v‖ ^ 3 * ‖g' v‖ := by
      have h1 : ‖G v‖ = ‖g v‖ ^ 2 := by change ‖g v * g v‖ = ‖g v‖ ^ 2; rw [norm_mul, sq]
      have h2 : ‖G' v‖ = 2 * ‖g v‖ * ‖g' v‖ := by
        change ‖2 * g v * g' v‖ = 2 * ‖g v‖ * ‖g' v‖
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
      rw [h1, h2]; ring
    exact (hCS.trans_eq hProd).trans
      (quartic_young_perturbation_bound ‖g v‖ ‖g' v‖ (norm_nonneg _) (norm_nonneg _))
  let C_int : ℝ := ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v
  have hPointwise : ∀ u ∈ Set.Icc (t - 1 / 2) (t + 1 / 2), F t ≤ F u + C_int := by
    intro u hu
    simp only [Set.mem_Icc] at hu
    have hFTC : ∫ v in u..t, F' v = F t - F u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hFDeriv x) (hF'Cont.intervalIntegrable _ _)
    have hDiff : F t - F u ≤ |∫ v in u..t, F' v| := (le_abs_self _).trans_eq (by rw [hFTC])
    have hAbsInt : |∫ v in u..t, F' v| ≤ C_int := by
      rcases le_total u t with hut | htu
      · have hSub1 : Set.Ioc u t ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
          intro v hv
          simp only [Set.mem_Ioc] at hv ⊢
          exact ⟨by linarith, by linarith⟩
        calc
          |∫ v in u..t, F' v| ≤ ∫ v in u..t, |F' v| :=
            intervalIntegral.abs_integral_le_integral_abs hut
          _ ≤ ∫ v in u..t, M_fn v :=
            intervalIntegral.integral_mono_on hut (hF'Cont.abs.intervalIntegrable _ _)
              (hMCont.intervalIntegrable _ _) (fun x _ => hF'Bound x)
          _ ≤ ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v := by
            rw [intervalIntegral.integral_of_le hut,
              intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_mono_set hMCont.integrableOn_Ioc
              (Filter.Eventually.of_forall fun v => by dsimp [M_fn]; positivity)
              (Filter.Eventually.of_forall hSub1)
      · have hSub2 : Set.Ioc t u ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
          intro v hv
          simp only [Set.mem_Ioc] at hv ⊢
          exact ⟨by linarith, by linarith⟩
        rw [intervalIntegral.integral_symm t u, abs_neg]
        calc
          |∫ v in t..u, F' v| ≤ ∫ v in t..u, |F' v| :=
            intervalIntegral.abs_integral_le_integral_abs htu
          _ ≤ ∫ v in t..u, M_fn v :=
            intervalIntegral.integral_mono_on htu (hF'Cont.abs.intervalIntegrable _ _)
              (hMCont.intervalIntegrable _ _) (fun x _ => hF'Bound x)
          _ ≤ ∫ v in (t - 1 / 2)..(t + 1 / 2), M_fn v := by
            rw [intervalIntegral.integral_of_le htu,
              intervalIntegral.integral_of_le (by linarith)]
            exact MeasureTheory.setIntegral_mono_set hMCont.integrableOn_Ioc
              (Filter.Eventually.of_forall fun v => by dsimp [M_fn]; positivity)
              (Filter.Eventually.of_forall hSub2)
    linarith
  have hFCont : Continuous F := by dsimp [F]; continuity
  have hAvg := intervalIntegral.integral_mono_on (by linarith : t - 1 / 2 ≤ t + 1 / 2)
    (intervalIntegrable_const (μ := volume))
    ((hFCont.add continuous_const).intervalIntegrable (μ := volume) _ _) hPointwise
  have hConstL : (∫ _u in (t - 1 / 2)..(t + 1 / 2), F t) = F t := by
    rw [intervalIntegral.integral_const]; simp; ring
  have hAddR :
      (∫ u in (t - 1 / 2)..(t + 1 / 2), (F u + C_int)) =
        (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖g u‖ ^ 4) + C_int := by
    rw [intervalIntegral.integral_add (hFCont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp_rw [hFEq]
    simp; ring
  have hG4Cont : Continuous (fun u : ℝ => ‖g u‖ ^ 4) := by continuity
  have hCombine :
      (∫ u in (t - 1 / 2)..(t + 1 / 2), ‖g u‖ ^ 4) + C_int =
        ∫ u in (t - 1 / 2)..(t + 1 / 2), (4 * ‖g u‖ ^ 4 + ‖g' u‖ ^ 4) := by
    dsimp [C_int, M_fn]
    rw [← intervalIntegral.integral_add (hG4Cont.intervalIntegrable (μ := volume) _ _)
      (hMCont.intervalIntegrable (μ := volume) _ _)]
    congr 1; ext u; ring
  rw [← hFEq t, ← hConstL]
  exact hAvg.trans_eq (hAddR.trans hCombine)

end InverseHoleEnergyAndMollifier
