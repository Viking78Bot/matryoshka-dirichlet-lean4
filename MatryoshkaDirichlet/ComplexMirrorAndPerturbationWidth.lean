/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# Complex Imaginary Mirroring (`i^Ω(n)`) & Perturbation-Field Width Phantom-Zero Exclusion

This module formalizes two complementary geometric-algebraic mechanisms:

1. **Complex Imaginary Mirroring vs Positive Norm Squares (`iotaOmega`):**
   - Assigns each nonzero integer `n` the multiplicative complex phase
     `iotaOmega n = Complex.I ^ (n.primeFactorsList.length)` (`i^Ω(n)`).
   - While the positive norm square `‖iotaOmega n‖² = 1` is blind to prime vs semiprime parity,
     taking the **holomorphic complex square** `(iotaOmega n)^2` mirrors primes into the negative
     real axis (`(iotaOmega p)^2 = -1`) and semiprimes into the positive real axis
     (`(iotaOmega (p * q))^2 = +1`)!
   - Consequently, the complex-mirror filter `(1 - (iotaOmega n)^2) / 2` evaluates to **`1` on every
     prime** and **`0` on every semiprime `p * q`**, annihilating Chen's semiprime impostors!

2. **Exact Perturbation-Field Width Law (`perturbation_width_kills_phantom_zero`):**
   - Formalizes how a hypothetical off-line zero at `σ₀ < 1` generates a Coulomb perturbation spike
     `4 / (σ - σ₀)` inside the 3-point coupled field `0 ≤ 3 / (σ - 1) - 4 / (σ - σ₀) + L`.
   - Proves that the mandatory perturbation halo has width `W_pert(L) = 1 / (14 * L)`: whenever the
     remaining strip gap `1 - σ₀` is narrower than `1 / (14 * L)`, the perturbation field overflows
     the pole + background tension `L`, making a phantom zero mathematically impossible (`False`)!
-/

namespace ComplexMirrorAndPerturbationWidth

open Complex Real

/-! ## Part 1: Complex Imaginary Mirroring `i^Ω(n)` Breaks Semiprime Blindness of `|z|²` -/

/-- Multiplicative imaginary phase `i^Ω(n)`, rotating by `90°` in the complex plane for each prime
factor (with multiplicity) of `n`. -/
def iotaOmega (n : ℕ) : ℂ :=
  Complex.I ^ n.primeFactorsList.length

/-- Exact multiplicativity: `iotaOmega (a * b) = iotaOmega a * iotaOmega b` for `a, b ≠ 0`. -/
theorem iotaOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    iotaOmega (a * b) = iotaOmega a * iotaOmega b := by
  unfold iotaOmega
  have hPerm := Nat.perm_primeFactorsList_mul ha hb
  rw [hPerm.length_eq, List.length_append, pow_add]

/-- Positive norm square `‖iotaOmega n‖² = 1` is completely blind to prime vs semiprime parity. -/
theorem norm_sq_iotaOmega_blind (n : ℕ) : ‖iotaOmega n‖ ^ 2 = 1 := by
  unfold iotaOmega
  rw [norm_pow, Complex.norm_I, one_pow, one_pow]

/-- **Complex Mirroring Theorem:** squaring `iotaOmega n` as a *complex number* (without conjugation!)
maps every prime `p` into `-1` (negative real axis) and every semiprime `p * q` into `+1`! -/
theorem iotaOmega_sq_prime_and_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (iotaOmega p) ^ 2 = -1 ∧ (iotaOmega (p * q)) ^ 2 = 1 := by
  constructor
  · unfold iotaOmega
    rw [Nat.primeFactorsList_prime hp, List.length_singleton, pow_one]
    exact Complex.I_sq
  · rw [iotaOmega_mul hp.ne_zero hq.ne_zero]
    unfold iotaOmega
    simp only [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq,
      List.length_singleton, pow_one]
    have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.I ^ 2 - 1) * hIsq

/-- **Complex Mirror Parity Filter:** `(1 - (iotaOmega n)^2) / 2` equals `1` on every prime `p` and
`0` on every semiprime `p * q`, separating primes from semiprimes identically! -/
theorem complex_mirror_annihilates_semiprimes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (1 - (iotaOmega p) ^ 2) / 2 = 1 ∧ (1 - (iotaOmega (p * q)) ^ 2) / 2 = 0 := by
  obtain ⟨hP, hPQ⟩ := iotaOmega_sq_prime_and_semiprime hp hq
  rw [hP, hPQ]
  constructor <;> norm_num

/-- **Holomorphic Square vs Positive Norm Square on Arbitrary Amplitudes `z : ℂ`:**
Multiplying `z` by `iotaOmega p` flips the sign of the holomorphic square `(iotaOmega p * z)² = -z²`
while leaving `(iotaOmega (p * q) * z)² = +z²`, so `z² - (iotaOmega n * z)²` doubles `z²` on primes
and vanishes (`0`) on semiprimes! -/
theorem holomorphic_mirror_wave_split {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (z : ℂ) :
    z ^ 2 - (iotaOmega p * z) ^ 2 = 2 * z ^ 2 ∧
      z ^ 2 - (iotaOmega (p * q) * z) ^ 2 = 0 := by
  obtain ⟨hP, hPQ⟩ := iotaOmega_sq_prime_and_semiprime hp hq
  constructor
  · calc
      z ^ 2 - (iotaOmega p * z) ^ 2 = z ^ 2 - (iotaOmega p) ^ 2 * z ^ 2 := by ring
      _ = 2 * z ^ 2 := by rw [hP]; ring
  · calc
      z ^ 2 - (iotaOmega (p * q) * z) ^ 2 = z ^ 2 - (iotaOmega (p * q)) ^ 2 * z ^ 2 := by ring
      _ = 0 := by rw [hPQ]; ring

/-! ## Part 2: Perturbation-Field Width Law & Phantom-Zero Exclusion -/

/-- **Exact Perturbation-Field Width Theorem (`W_pert(L) = 1 / (14 * L)`):**
Suppose a hypothetical phantom zero at abscissa `σ₀ < 1` must satisfy the 3-point coupled-field
positivity inequality `0 ≤ 3 / (σ - 1) - 4 / (σ - σ₀) + L` for every probe point `σ > 1`, where
`L > 0` bounds the background logarithmic tension.
If the remaining strip gap `1 - σ₀` is **narrower than the perturbation field width `1 / (14 * L)`**,
then evaluating at the optimal probe `σ = 1 + 1 / (2 * L)` yields a strict contradiction (`False`) —
no phantom zero can exist inside the perturbation halo! -/
theorem perturbation_width_kills_phantom_zero {σ₀ L : ℝ} (hL : 0 < L) (hσ₀ : σ₀ < 1)
    (hFieldLaw : ∀ σ : ℝ, 1 < σ → 0 ≤ 3 / (σ - 1) - 4 / (σ - σ₀) + L)
    (hNarrowerThanHalo : 1 - σ₀ < 1 / (14 * L)) :
    False := by
  let σ_probe : ℝ := 1 + 1 / (2 * L)
  have hHalfPos : 0 < 1 / (2 * L) := by positivity
  have hProbeGt1 : 1 < σ_probe := by dsimp [σ_probe]; linarith
  have hSub1 : σ_probe - 1 = 1 / (2 * L) := by dsimp [σ_probe]; ring
  have hGapPos : 0 < σ_probe - σ₀ := by linarith
  have hGapLt : σ_probe - σ₀ < 4 / (7 * L) := by
    have hEq : σ_probe - σ₀ = (1 - σ₀) + 1 / (2 * L) := by dsimp [σ_probe]; ring
    have hFrac : 1 / (14 * L) + 1 / (2 * L) = 4 / (7 * L) := by field_simp [hL.ne']; ring
    linarith
  -- From `0 < σ_probe - σ₀ < 4 / (7 * L)`, the perturbation spike `4 / (σ_probe - σ₀)` strictly
  -- exceeds `7 * L`!
  have hSpikeGt : 7 * L < 4 / (σ_probe - σ₀) := by
    rw [lt_div_iff₀ hGapPos]
    have hMul := mul_lt_mul_of_pos_left hGapLt (by positivity : 0 < 7 * L)
    have hCancel : (7 * L) * (4 / (7 * L)) = 4 := by field_simp [hL.ne']
    linarith
  -- Meanwhile the pole + background tension at `σ_probe` equals `6 * L + L = 7 * L`:
  have hPoleEq : 3 / (σ_probe - 1) + L = 7 * L := by
    rw [hSub1]
    field_simp [hL.ne']
    ring
  have hPos := hFieldLaw σ_probe hProbeGt1
  linarith

/-- **Full-Strip Phantom-Zero Elimination Criterion:**
If a scale-adapted coupled field achieves background tension `L ≤ 1 / 7` across `[1/2, 1)`, then its
perturbation field width `1 / (14 * L) ≥ 1 / 2` covers the **entire right half-strip `(1/2, 1)`**,
eliminating **every** zero with `1/2 < σ₀ < 1`! -/
theorem full_strip_eliminated_if_halo_covers_half {σ₀ L : ℝ} (hL : 0 < L) (hL_small : L ≤ 1 / 7)
    (hHalf : 1 / 2 < σ₀) (hσ₀ : σ₀ < 1)
    (hFieldLaw : ∀ σ : ℝ, 1 < σ → 0 ≤ 3 / (σ - 1) - 4 / (σ - σ₀) + L) :
    False := by
  have hHaloGeHalf : 1 / 2 ≤ 1 / (14 * L) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact perturbation_width_kills_phantom_zero hL hσ₀ hFieldLaw (by linarith)

end ComplexMirrorAndPerturbationWidth
