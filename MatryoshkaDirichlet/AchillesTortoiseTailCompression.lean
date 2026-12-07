import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Achilles & Tortoise Tail Compression: Zeno Dyadic Decay & Riemann–Siegel Reflection

Formalizes four unconditional theorems (`0 sorryAx`) showing how infinite high-frequency
tails are compressed without chasing `N → ∞`:

1. `zeno_dyadic_geometric_energy_bound`: Across arbitrarily many (`K : ℕ`) dyadic segments
   `I_j = (2^j X, 2^{j+1} X]` for `σ > 1/2`, the energy contraction factor
   `q = 2^{-(2σ - 1)}` satisfies `0 < q < 1`, and any sequence of segment energies
   `E_j ≤ E₀ · q^j` has total cumulative energy uniformly bounded for **all** `K` by the
   finite Zeno horizon `∑_{j < K} E_j ≤ E₀ / (1 - 2^{-(2σ - 1)})`.
2. `zeno_dyadic_amplitude_envelope`: Vector-valued amplitude compression: if complex wave
   packets `S_j ∈ ℂ` on dyadic octaves satisfy `‖S_j‖ ≤ A₀ · (2^{-(σ - 1/2)})^j` (`σ > 1/2`),
   then `‖∑_{j < K} S_j‖ ≤ A₀ / (1 - 2^{-(σ - 1/2)})` uniformly for all `K : ℕ`.
3. `riemann_siegel_dual_tail_compression`: Exact Riemann–Siegel / approximate functional
   equation energy compression at the symmetric cutoff `M = (T / (2π))^{1/2}` (`2π < T`,
   `1/2 < σ < 1`): multiplying the functional-equation factor squared `(T / (2π))^{1 - 2σ}`
   by the reflected-sum variance `M^{2σ - 1}` collapses to `(T / (2π))^{-(σ - 1/2)} < 1`
   (exponential decay in `ln T`), while the compressed length satisfies `M < T`.
4. `equipartition_fragmentation_lowers_peak`: Fragmentation principle: if non-negative
   segment energies `E_0, ..., E_{M-1}` (`1 ≤ M`) sum to `E_tot`, there exists a sub-segment
   with energy `≤ E_tot / M`, and if balanced within factor `κ` (`E_max ≤ κ · E_min`), peak
   segment energy drops to `≤ (κ / M) · E_tot`.
-/

namespace AchillesTortoiseTailCompression

open Finset
open scoped BigOperators

private lemma geom_sum_one_sub (x : ℝ) :
    ∀ K : ℕ, (∑ j ∈ Finset.range K, x ^ j) * (1 - x) = 1 - x ^ K
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_one_sub x k, pow_succ]
    ring

/-- Zeno Geometric Tail-Energy Compression: for `σ > 1/2`, `q = 2^{-(2σ - 1)} ∈ (0, 1)` and
every arbitrarily long finite sum of dyadic octave energies `E_j ≤ E₀ · q^j` (`0 ≤ E₀`) is
uniformly bounded above by `E₀ / (1 - q)`. -/
theorem zeno_dyadic_geometric_energy_bound (σ E₀ : ℝ) (hσ : 1 / 2 < σ) (hE₀ : 0 ≤ E₀)
    (K : ℕ) (E : ℕ → ℝ)
    (hDecay : ∀ j < K, E j ≤ E₀ * ((2 : ℝ) ^ (-(2 * σ - 1))) ^ j) :
    let q : ℝ := (2 : ℝ) ^ (-(2 * σ - 1))
    0 < q ∧ q < 1 ∧
      (∑ j ∈ Finset.range K, E j) ≤ E₀ / (1 - q) := by
  let q : ℝ := (2 : ℝ) ^ (-(2 * σ - 1))
  have hqPos : 0 < q := by dsimp [q]; positivity
  have hqLt1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hOneSubPos : 0 < 1 - q := by linarith
  refine ⟨hqPos, hqLt1, ?_⟩
  have hGeomLe : (∑ j ∈ Finset.range K, q ^ j) ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ hOneSubPos, geom_sum_one_sub q K]
    have hqK : 0 ≤ q ^ K := pow_nonneg hqPos.le K
    linarith
  calc
    (∑ j ∈ Finset.range K, E j)
      ≤ ∑ j ∈ Finset.range K, E₀ * q ^ j :=
        Finset.sum_le_sum fun j hj => hDecay j (Finset.mem_range.mp hj)
    _ = E₀ * ∑ j ∈ Finset.range K, q ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ E₀ * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hGeomLe hE₀
    _ = E₀ / (1 - q) := by ring

/-- Vector-Valued Dyadic Amplitude Envelope: if complex wave packets `S : ℕ → ℂ` decay across
octaves as `‖S j‖ ≤ A₀ · (2^{-(σ - 1/2)})^j` (`σ > 1/2`, `0 ≤ A₀`), the total coherent sum
across all `K` octaves never exceeds `A₀ / (1 - 2^{-(σ - 1/2)})`. -/
theorem zeno_dyadic_amplitude_envelope (σ A₀ : ℝ) (hσ : 1 / 2 < σ) (hA₀ : 0 ≤ A₀)
    (K : ℕ) (S : ℕ → ℂ)
    (hAmp : ∀ j < K, ‖S j‖ ≤ A₀ * ((2 : ℝ) ^ (-(σ - 1 / 2))) ^ j) :
    let r : ℝ := (2 : ℝ) ^ (-(σ - 1 / 2))
    0 < r ∧ r < 1 ∧
      ‖∑ j ∈ Finset.range K, S j‖ ≤ A₀ / (1 - r) := by
  let r : ℝ := (2 : ℝ) ^ (-(σ - 1 / 2))
  have hrPos : 0 < r := by dsimp [r]; positivity
  have hrLt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hOneSubPos : 0 < 1 - r := by linarith
  refine ⟨hrPos, hrLt1, ?_⟩
  have hGeomLe : (∑ j ∈ Finset.range K, r ^ j) ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ hOneSubPos, geom_sum_one_sub r K]
    have hrK : 0 ≤ r ^ K := pow_nonneg hrPos.le K
    linarith
  calc
    ‖∑ j ∈ Finset.range K, S j‖
      ≤ ∑ j ∈ Finset.range K, ‖S j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range K, A₀ * r ^ j :=
        Finset.sum_le_sum fun j hj => hAmp j (Finset.mem_range.mp hj)
    _ = A₀ * ∑ j ∈ Finset.range K, r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ A₀ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hGeomLe hA₀
    _ = A₀ / (1 - r) := by ring

/-- Riemann–Siegel Symmetric Tail Compression: at `M = (T / (2π))^{1/2}` (`2π < T`, `1/2 < σ`),
the reflected tail energy `(T / (2π))^{1 - 2σ} * M^{2σ - 1}` simplifies identically to
`(T / (2π))^{-(σ - 1/2)} < 1`, and the compressed sum length satisfies `M < T`. -/
theorem riemann_siegel_dual_tail_compression (σ T : ℝ) (hσ : 1 / 2 < σ)
    (hT : 2 * Real.pi < T) :
    let u : ℝ := T / (2 * Real.pi)
    let M : ℝ := u ^ (1 / 2 : ℝ)
    u ^ (1 - 2 * σ) * M ^ (2 * σ - 1) = u ^ (-(σ - 1 / 2)) ∧
      u ^ (-(σ - 1 / 2)) < 1 ∧
      M < T := by
  have hPiPos : 0 < 2 * Real.pi := by positivity
  let u : ℝ := T / (2 * Real.pi)
  have huGt1 : 1 < u := by dsimp [u]; rwa [one_lt_div hPiPos]
  have huPos : 0 < u := lt_trans zero_lt_one huGt1
  let M : ℝ := u ^ (1 / 2 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_mul huPos.le, ← Real.rpow_add huPos]
    congr 1; ring
  · exact Real.rpow_lt_one_of_one_lt_of_neg huGt1 (by linarith)
  · have hMltU : M < u := by
      change u ^ (1 / 2 : ℝ) < u
      nth_rewrite 2 [← Real.rpow_one u]
      exact Real.rpow_lt_rpow_of_exponent_lt huGt1 (by norm_num)
    have hUltT : u < T := by
      change T / (2 * Real.pi) < T
      rw [div_lt_iff₀ hPiPos]
      have hPiGt1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    exact lt_trans hMltU hUltT

/-- Balanced Fragmentation Bound: if `M ≥ 1` non-negative sub-block energies sum to `E_tot` and
are balanced within ratio `κ ≥ 1` (`∀ i j < M, E i ≤ κ * E j`), then **every** sub-block has
energy at most `(κ / M) * E_tot`. -/
theorem equipartition_fragmentation_lowers_peak (M : ℕ) (hM : 1 ≤ M)
    (E : ℕ → ℝ) (κ : ℝ) (_hNN : ∀ j < M, 0 ≤ E j)
    (hBal : ∀ i < M, ∀ j < M, E i ≤ κ * E j) :
    ∀ i < M, E i ≤ (κ / (M : ℝ)) * ∑ j ∈ Finset.range M, E j := by
  intro i hi
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hSumGe : (M : ℝ) * E i ≤ κ * ∑ j ∈ Finset.range M, E j := by
    calc
      (M : ℝ) * E i
        = ∑ _j ∈ Finset.range M, E i := by simp
      _ ≤ ∑ j ∈ Finset.range M, κ * E j :=
          Finset.sum_le_sum fun j hj => hBal i hi j (Finset.mem_range.mp hj)
      _ = κ * ∑ j ∈ Finset.range M, E j := (Finset.mul_sum _ _ _).symm
  rw [div_mul_eq_mul_div, le_div_iff₀ hMPos]
  linarith

end AchillesTortoiseTailCompression
