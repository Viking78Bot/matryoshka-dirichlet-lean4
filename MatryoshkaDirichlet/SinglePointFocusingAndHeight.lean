import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Single-Point Energy Focusing Conditions & Multiplicative `Q^K` Height Law

Formalizes five unconditional theorems (`0 sorryAx`) answering when wave energy can
concentrate into a single point `t*` and how the required height scales multiplicatively
across independent frequencies:

1. `unit_wave_pairwise_focusing_identity`: Exact Pythagorean coherent-focusing equation
   for unit-modulus waves (`‖u_n‖ = 1` on `I`):
   `‖∑_{n ∈ I} u_n‖² + (1/2) ∑_{m ∈ I} ∑_{n ∈ I} ‖u_m - u_n‖² = |I|²`.
   Every out-of-phase pair `(m, n)` directly subtracts `(1/2) ‖u_m - u_n‖²` from peak `|I|²`.
2. `phase_locked_cone_lower_bound`: If all phases lie inside a coherence cone around a
   unit direction `e₀` (`‖e₀‖ = 1`, `Re(star e₀ * u_n) ≥ γ`), then single-point amplitude
   reaches `‖∑_{n ∈ I} w_n u_n‖ ≥ γ ∑_{n ∈ I} w_n`.
3. `dirichlet_multiplicative_focusing_height`: Exact multiplicative `Q^K` height theorem
   (Dirichlet simultaneous phase alignment): for any `K` frequencies `ω : Fin K → ℝ` and
   angular precision `Q ≥ 1`, there exists an integer height `1 ≤ t* ≤ Q^K` and integers
   `p : Fin K → ℤ` such that `|t* · ω_j - p_j| < 1 / Q` simultaneously for all `j`.
4. `euler_product_lower_bound_gt_one`: Above `σ > 1`, even worst-case simultaneous phase
   alignment across any finite set of primes `P` (`p ≥ 2`) cannot create a zero:
   `0 < ∏_{p ∈ P} (1 - p^{-σ}) ≤ ‖∏_{p ∈ P} (1 - p^{-σ - it})‖`.
5. `no_hole_when_single_cost_exceeds_budget`: Whenever the energy required to punch a single
   hole `E_hole` strictly exceeds the total interval energy budget `B_interval`, the set `W`
   of holes on the interval is strictly empty (`W = ∅`).
-/

namespace SinglePointFocusingAndHeight

open Finset Complex
open scoped BigOperators

/-- Exact Pythagorean coherent-focusing identity for unit-modulus waves (`‖u n‖ = 1`):
`‖∑_{n ∈ I} u n‖² + (1/2) ∑_{m ∈ I} ∑_{n ∈ I} ‖u m - u n‖² = (I.card : ℝ)²`. -/
theorem unit_wave_pairwise_focusing_identity {ι : Type*} (I : Finset ι) (u : ι → ℂ)
    (hu : ∀ n ∈ I, ‖u n‖ = 1) :
    ‖∑ n ∈ I, u n‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ m ∈ I, ∑ n ∈ I, ‖u m - u n‖ ^ 2 =
      (I.card : ℝ) ^ 2 := by
  have hPair : ∀ m ∈ I, ∀ n ∈ I,
      ‖u m - u n‖ ^ 2 = 2 - 2 * ((star (u m) * u n).re) := by
    intro m hm n hn
    have hm1 : (u m).re ^ 2 + (u m).im ^ 2 = 1 := by
      have h := Complex.sq_norm (u m)
      rw [hu m hm, one_pow, Complex.normSq_apply] at h
      linarith
    have hn1 : (u n).re ^ 2 + (u n).im ^ 2 = 1 := by
      have h := Complex.sq_norm (u n)
      rw [hu n hn, one_pow, Complex.normSq_apply] at h
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith
  have hSumSq :
      ‖∑ n ∈ I, u n‖ ^ 2 = ∑ m ∈ I, ∑ n ∈ I, (star (u m) * u n).re := by
    have h := congr_arg Complex.re (@Complex.normSq_eq_conj_mul_self (∑ n ∈ I, u n))
    rw [Complex.ofReal_re, ← Complex.sq_norm] at h
    rw [h, ← Complex.star_def, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Complex.re_sum]
  have hDouble :
      (∑ m ∈ I, ∑ n ∈ I, ‖u m - u n‖ ^ 2) =
        2 * (I.card : ℝ) ^ 2 - 2 * ∑ m ∈ I, ∑ n ∈ I, (star (u m) * u n).re := by
    have hCongr :
        (∑ m ∈ I, ∑ n ∈ I, ‖u m - u n‖ ^ 2) =
          ∑ m ∈ I, ∑ n ∈ I, (2 - 2 * ((star (u m) * u n).re)) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro n hn
      exact hPair m hm n hn
    rw [hCongr]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hSumSq, hDouble]
  ring

/-- Coherent phase-cone lower bound: if every wave `u n` lies in the coherence cone
`Re(star e₀ * u n) ≥ γ` around a unit vector `e₀` (`‖e₀‖ = 1`), then single-point amplitude
reaches at least `γ * ∑_{n ∈ I} w n`. -/
theorem phase_locked_cone_lower_bound {ι : Type*} (I : Finset ι) (u : ι → ℂ) (w : ι → ℝ)
    (e₀ : ℂ) (γ : ℝ) (he₀ : ‖e₀‖ = 1) (hw : ∀ n ∈ I, 0 ≤ w n)
    (hCone : ∀ n ∈ I, γ ≤ (star e₀ * u n).re) :
    γ * (∑ n ∈ I, w n) ≤ ‖∑ n ∈ I, (w n : ℂ) * u n‖ := by
  calc
    γ * (∑ n ∈ I, w n)
      = ∑ n ∈ I, w n * γ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ ∑ n ∈ I, w n * (star e₀ * u n).re :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hCone n hn) (hw n hn)
    _ = (star e₀ * ∑ n ∈ I, (w n : ℂ) * u n).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro n _
        have hEq : star e₀ * ((w n : ℂ) * u n) = (w n : ℂ) * (star e₀ * u n) := by ring
        rw [hEq, Complex.re_ofReal_mul]
    _ ≤ ‖star e₀ * ∑ n ∈ I, (w n : ℂ) * u n‖ := Complex.re_le_norm _
    _ = ‖∑ n ∈ I, (w n : ℂ) * u n‖ := by rw [norm_mul, norm_star, he₀, one_mul]

/-- Multiplicative `Q^K` Height Law (Dirichlet's simultaneous phase-focusing theorem):
for any `K` real frequencies `ω : Fin K → ℝ` and precision `Q ≥ 1`, there exists an integer
height `t*` with `1 ≤ t* ≤ Q^K` and integers `p : Fin K → ℤ` such that
`|(t* : ℝ) * ω j - (p j : ℝ)| < 1 / Q` simultaneously for all `j : Fin K`. -/
theorem dirichlet_multiplicative_focusing_height (K Q : ℕ) (hQ : 1 ≤ Q) (ω : Fin K → ℝ) :
    ∃ t_star : ℕ, 1 ≤ t_star ∧ t_star ≤ Q ^ K ∧
      ∃ p : Fin K → ℤ, ∀ j : Fin K,
        |(t_star : ℝ) * ω j - (p j : ℝ)| < 1 / (Q : ℝ) := by
  have hQPos : 0 < Q := hQ
  have hQRPos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQPos
  let cell : Fin (Q ^ K + 1) → (Fin K → Fin Q) := fun m j =>
    ⟨⌊(Q : ℝ) * Int.fract ((m.val : ℝ) * ω j)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hQRPos.le (Int.fract_nonneg _))]
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((m.val : ℝ) * ω j)) hQRPos⟩
  have hCardLt : Fintype.card (Fin K → Fin Q) < Fintype.card (Fin (Q ^ K + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hCellEq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hCardLt
  have hWlog : ∃ u v : Fin (Q ^ K + 1), u.val < v.val ∧ cell u = cell v := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a, b, hlt, hCellEq⟩
    · exact (hab (Fin.ext heq)).elim
    · exact ⟨b, a, hgt, hCellEq.symm⟩
  obtain ⟨u, v, huv, hEqUV⟩ := hWlog
  refine ⟨v.val - u.val, by omega, by omega,
    fun j => ⌊(v.val : ℝ) * ω j⌋ - ⌊(u.val : ℝ) * ω j⌋, ?_⟩
  intro j
  have hBinEq : (cell u j).val = (cell v j).val := congr_arg (fun f => (f j).val) hEqUV
  dsimp [cell] at hBinEq
  let fu : ℝ := Int.fract ((u.val : ℝ) * ω j)
  let fv : ℝ := Int.fract ((v.val : ℝ) * ω j)
  have hfuNN : 0 ≤ (Q : ℝ) * fu := mul_nonneg hQRPos.le (Int.fract_nonneg _)
  have hfvNN : 0 ≤ (Q : ℝ) * fv := mul_nonneg hQRPos.le (Int.fract_nonneg _)
  have huLo : (⌊(Q : ℝ) * fu⌋₊ : ℝ) ≤ (Q : ℝ) * fu := Nat.floor_le hfuNN
  have huHi : (Q : ℝ) * fu < (⌊(Q : ℝ) * fu⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hvLo : (⌊(Q : ℝ) * fv⌋₊ : ℝ) ≤ (Q : ℝ) * fv := Nat.floor_le hfvNN
  have hvHi : (Q : ℝ) * fv < (⌊(Q : ℝ) * fv⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hBinEq] at huLo huHi
  have hQDiff : |(Q : ℝ) * (fv - fu)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hFractDiff : |fv - fu| < 1 / (Q : ℝ) := by
    rw [abs_mul, abs_of_pos hQRPos] at hQDiff
    rwa [lt_div_iff₀' hQRPos]
  have hCastSub : ((v.val - u.val : ℕ) : ℝ) = (v.val : ℝ) - (u.val : ℝ) :=
    Nat.cast_sub huv.le
  have hId : ((v.val - u.val : ℕ) : ℝ) * ω j -
      ((⌊(v.val : ℝ) * ω j⌋ - ⌊(u.val : ℝ) * ω j⌋ : ℤ) : ℝ) = fv - fu := by
    dsimp only [fu, fv]
    rw [Int.fract, Int.fract, hCastSub]
    push_cast
    ring
  rwa [hId]

/-- Right of `σ = 1`, even 100% destructive phase alignment across any finite set of integers
`P` (`∀ p ∈ P, 2 ≤ p`) cannot create a zero of the finite Euler product:
`0 < ∏_{p ∈ P} (1 - p^{-σ}) ≤ ‖∏_{p ∈ P} (1 - p^{-(σ + it)})‖`. -/
theorem euler_product_lower_bound_gt_one (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (σ t : ℝ) (hσ : 1 < σ) :
    0 < (∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))) ∧
      (∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))) ≤
        ‖∏ p ∈ P, ((1 : ℂ) - (p : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ))))‖ := by
  let s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  have hFactorPos : ∀ p ∈ P, 0 < 1 - (p : ℝ) ^ (-σ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
    have hlt1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    linarith
  refine ⟨Finset.prod_pos hFactorPos, ?_⟩
  rw [norm_prod]
  apply Finset.prod_le_prod (fun p hp => (hFactorPos p hp).le)
  intro p hp
  have hpPos : (0 : ℝ) < (p : ℝ) := by
    have : 2 ≤ p := hP p hp
    exact_mod_cast (by omega : 0 < p)
  have hNorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-σ) := by
    have hre : (-s).re = -σ := by simp [s]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpPos, hre]
  have hTri : ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ :=
    norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
  rw [norm_one, hNorm] at hTri
  exact hTri

/-- Energy Exclusion Principle: if every candidate hole `t ∈ W` costs energy `≥ E_hole` and the
entire interval energy budget satisfies `∑_{t ∈ W} E(t) ≤ B_interval < E_hole`, then `W = ∅`. -/
theorem no_hole_when_single_cost_exceeds_budget {α : Type*} (W : Finset α) (E : α → ℝ)
    (E_hole B_interval : ℝ)
    (hBudget : (∑ t ∈ W, E t) ≤ B_interval)
    (hCost : ∀ t ∈ W, E_hole ≤ E t)
    (_hNN : ∀ t ∈ W, 0 ≤ E t)
    (hStrict : B_interval < E_hole) :
    W = ∅ := by
  by_contra hne
  obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have h1 : E_hole ≤ E t₀ := hCost t₀ ht₀
  have h2 : E t₀ ≤ ∑ t ∈ W, E t := Finset.single_le_sum _hNN ht₀
  linarith

end SinglePointFocusingAndHeight
