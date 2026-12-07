import Mathlib

/-!
# Module 20: Arbitrary-Order Fractal Abel–Cesàro Pinchers & Binomial Curvature Squeeze

Formalizes the infinite fractal tower of `r`-th order "pinchers-in-pinchers" (`∀ r : ℕ`) explored
across large-scale numerical experiments:

Given any complex sequence `u : ℕ → ℂ` and real weight `w : ℕ → ℝ`, define recursively for all
depths `r ∈ ℕ`:
* `iterCesaro r u k`: the `r`-fold iterated cumulative Cesàro sum (`r = 0` is `u`, `r = 1` is
  partial sums, `r = 2` is Cesàro sums, ...),
* `altDiff r w k`: the `r`-fold alternating forward difference (`altDiff (r + 1) w k = altDiff r w k - altDiff r w (k + 1)`).

We prove five unconditional theorems (`0 sorryAx`):
1. **`pascal_binomial_altDiff_formula`**: Exact closed-form binomial stencil for every order `r ∈ ℕ`:
   `altDiff r w k = ∑ j ∈ range (r + 1), (-1)^j * Nat.choose r j * w (k + j)`.
2. **`arbitrary_order_zero_drift_fractal_abel_identity`**: Universal `r`-level summation-by-parts
   identity — whenever the `r` boundary moments `iterCesaro (m + 1) u (M - 1 - m) = 0` vanish for
   all `m < r` (`r ≤ M`),
   `∑ k ∈ range M, w k * u k = ∑ k ∈ range (M - r), (altDiff r w k) * iterCesaro r u k`.
3. **`completely_monotone_fractal_telescoping`**: For `d k = w (k + 1) - w k` and any `m ≥ 1`
   (`m + 1 ≤ M`) with `0 ≤ altDiff m d k` on `range (M - (m + 1))`, the `ℓ¹` norm of the `(m + 1)`-th
   weight difference collapses identically to
   `∑ k ∈ range (M - (m + 1)), |altDiff (m + 1) w k| = altDiff (m - 1) d 0 - altDiff (m - 1) d (M - (m + 1))`.
4. **`arbitrary_order_fractal_pincher_master_bound`**: Master `r = m + 1` zero-drift fractal pincher
   inequality bounding `‖∑ k ∈ range M, w k * u k‖ ≤ (altDiff (m - 1) d 0) * B_cesaro` uniformly in `M`.
5. **`altDiff_origin_monotone_squeeze`**: For completely monotone increments (`∀ j k, 0 ≤ altDiff j d k`),
   the origin weight constant `m ↦ altDiff m d 0` decreases monotonically with fractal depth `m`,
   bounded universally above by `d 0 = w 1 - w 0`.
-/

namespace ArbitraryOrderFractalPincherAndBinomial

open Finset
open scoped BigOperators

/-- `r`-fold iterated cumulative Cesàro sum of a complex sequence `u : ℕ → ℂ`. -/
def iterCesaro : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, u, k => u k
  | r + 1, u, k => ∑ j ∈ Finset.range (k + 1), iterCesaro r u j

/-- `r`-fold alternating forward difference of a real weight sequence `w : ℕ → ℝ`. -/
def altDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, w, k => w k
  | r + 1, w, k => altDiff r w k - altDiff r w (k + 1)

/-- **Theorem 1 (`pascal_binomial_altDiff_formula`)**: Closed-form Pascal binomial expansion of
`altDiff r w k` for every order `r ∈ ℕ`. -/
theorem pascal_binomial_altDiff_formula (r : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    altDiff r w k =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * w (k + j) := by
  induction r generalizing k with
  | zero =>
      simp [altDiff]
  | succ r ih =>
      simp only [altDiff]
      rw [ih k, ih (k + 1)]
      have hLHS :
          (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * w (k + j)) =
            w k + ∑ j ∈ Finset.range r,
              (-1 : ℝ) ^ (j + 1) * (Nat.choose r (j + 1) : ℝ) * w (k + (j + 1)) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have hRHS_split :
          (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * w (k + 1 + j)) =
            (∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * w (k + (j + 1))) +
              (-1 : ℝ) ^ r * w (k + (r + 1)) := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          have hk : k + 1 + j = k + (j + 1) := by omega
          rw [hk]
        · have hk : k + 1 + r = k + (r + 1) := by omega
          rw [hk, Nat.choose_self, Nat.cast_one, mul_one]
      have hTarget :
          (∑ j ∈ Finset.range (r + 2),
              (-1 : ℝ) ^ j * (Nat.choose (r + 1) j : ℝ) * w (k + j)) =
            w k +
              (∑ j ∈ Finset.range r,
                (-1 : ℝ) ^ (j + 1) * (Nat.choose (r + 1) (j + 1) : ℝ) * w (k + (j + 1))) +
              (-1 : ℝ) ^ (r + 1) * w (k + (r + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
          Nat.choose_self, mul_one]
        ring
      rw [hLHS, hRHS_split, hTarget]
      have hCombineMid :
          (∑ j ∈ Finset.range r,
              (-1 : ℝ) ^ (j + 1) * (Nat.choose r (j + 1) : ℝ) * w (k + (j + 1))) -
            (∑ j ∈ Finset.range r,
              (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * w (k + (j + 1))) =
          ∑ j ∈ Finset.range r,
            (-1 : ℝ) ^ (j + 1) * (Nat.choose (r + 1) (j + 1) : ℝ) * w (k + (j + 1)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hPascal : (Nat.choose (r + 1) (j + 1) : ℝ) =
            (Nat.choose r j : ℝ) + (Nat.choose r (j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ r j
        rw [hPascal, pow_succ (-1 : ℝ)]
        ring
      have hEnd : -((-1 : ℝ) ^ r * w (k + (r + 1))) = (-1 : ℝ) ^ (r + 1) * w (k + (r + 1)) := by
        rw [pow_succ (-1 : ℝ)]
        ring
      linarith

private lemma single_step_cesaro_ibp (N : ℕ) (hN : 1 ≤ N) (α : ℕ → ℝ) (v : ℕ → ℂ) :
    (∑ k ∈ Finset.range N, ((α k : ℝ) : ℂ) * v k) =
      ((α (N - 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range N, v j) +
        ∑ k ∈ Finset.range (N - 1),
          (((α k - α (k + 1) : ℝ) : ℂ) * ∑ j ∈ Finset.range (k + 1), v j) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
      simp
  | succ m ih =>
      let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), v j
      have hStepS : v (m + 1) = S (m + 1) - S m := by
        dsimp [S]
        rw [Finset.sum_range_succ]
        ring
      calc
        (∑ k ∈ Finset.range (m + 2), ((α k : ℝ) : ℂ) * v k)
          = (∑ k ∈ Finset.range (m + 1), ((α k : ℝ) : ℂ) * v k) +
              ((α (m + 1) : ℝ) : ℂ) * v (m + 1) := Finset.sum_range_succ _ (m + 1)
        _ = (((α m : ℝ) : ℂ) * S m +
              ∑ k ∈ Finset.range m, (((α k - α (k + 1) : ℝ) : ℂ) * S k)) +
              ((α (m + 1) : ℝ) : ℂ) * (S (m + 1) - S m) := by
            rw [ih (by omega), hStepS]
        _ = ((α (m + 1) : ℝ) : ℂ) * S (m + 1) +
              ((∑ k ∈ Finset.range m, (((α k - α (k + 1) : ℝ) : ℂ) * S k)) +
                (((α m - α (m + 1) : ℝ) : ℂ) * S m)) := by
            push_cast
            ring
        _ = ((α (m + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (m + 2), v j) +
              ∑ k ∈ Finset.range (m + 1),
                (((α k - α (k + 1) : ℝ) : ℂ) * ∑ j ∈ Finset.range (k + 1), v j) := by
            rw [← Finset.sum_range_succ (fun k => (((α k - α (k + 1) : ℝ) : ℂ) * S k)) m]

/-- **Theorem 2 (`arbitrary_order_zero_drift_fractal_abel_identity`)**: Universal `r`-floor
summation-by-parts identity under `r`-order Cesàro boundary vanishing. -/
theorem arbitrary_order_zero_drift_fractal_abel_identity
    (r M : ℕ) (hrM : r ≤ M) (w : ℕ → ℝ) (u : ℕ → ℂ)
    (hZeroDrift : ∀ m : ℕ, m < r → iterCesaro (m + 1) u (M - 1 - m) = 0) :
    (∑ k ∈ Finset.range M, ((w k : ℝ) : ℂ) * u k) =
      ∑ k ∈ Finset.range (M - r), ((altDiff r w k : ℝ) : ℂ) * iterCesaro r u k := by
  induction r with
  | zero =>
      simp [altDiff, iterCesaro]
  | succ r ih =>
      have hrLe : r ≤ M := by omega
      have hPrev := ih hrLe (fun m hm => hZeroDrift m (by omega))
      rw [hPrev]
      have hMr1 : 1 ≤ M - r := by omega
      have hStep := single_step_cesaro_ibp (M - r) hMr1 (altDiff r w) (iterCesaro r u)
      rw [hStep]
      have hBndIdx : M - r - 1 = M - 1 - r := by omega
      have hSumDef : (∑ j ∈ Finset.range (M - r), iterCesaro r u j) =
          iterCesaro (r + 1) u (M - r - 1) := by
        have hSucc : M - r - 1 + 1 = M - r := by omega
        simp only [iterCesaro, hSucc]
      rw [hSumDef, hBndIdx, hZeroDrift r (by omega), mul_zero, zero_add]
      have hLenEq : M - 1 - r = M - (r + 1) := by omega
      rw [hLenEq]
      apply Finset.sum_congr rfl
      intro k _
      rfl

private lemma altDiff_succ_eq_neg_inc (m : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    altDiff (m + 1) w k = -altDiff m (fun n => w (n + 1) - w n) k := by
  induction m generalizing k with
  | zero =>
      simp only [altDiff]
      ring
  | succ m ih =>
      change altDiff (m + 1) w k - altDiff (m + 1) w (k + 1) =
        -(altDiff m (fun n => w (n + 1) - w n) k - altDiff m (fun n => w (n + 1) - w n) (k + 1))
      rw [ih k, ih (k + 1)]
      ring

private lemma altDiff_range_telescope (p N : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, altDiff (p + 1) f k) = altDiff p f 0 - altDiff p f N := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [altDiff]
      ring

/-- **Theorem 3 (`completely_monotone_fractal_telescoping`)**: For `d k = w (k + 1) - w k` and any
`m ≥ 1` (`m + 1 ≤ M`) with `0 ≤ altDiff m d k` on `range (M - (m + 1))`, the `ℓ¹` curvature weight
sum collapses identically to `altDiff (m - 1) d 0 - altDiff (m - 1) d (M - (m + 1))`. -/
theorem completely_monotone_fractal_telescoping
    (m M : ℕ) (hm1 : 1 ≤ m) (hmM : m + 1 ≤ M) (w : ℕ → ℝ)
    (hMono : ∀ k < M - (m + 1), 0 ≤ altDiff m (fun n => w (n + 1) - w n) k) :
    let d : ℕ → ℝ := fun n => w (n + 1) - w n
    (∑ k ∈ Finset.range (M - (m + 1)), |altDiff (m + 1) w k|) =
      altDiff (m - 1) d 0 - altDiff (m - 1) d (M - (m + 1)) := by
  intro d
  have hAbsEq : ∀ k ∈ Finset.range (M - (m + 1)),
      |altDiff (m + 1) w k| = altDiff m d k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [altDiff_succ_eq_neg_inc m w k, abs_neg, abs_of_nonneg (hMono k hk)]
  rw [Finset.sum_congr rfl hAbsEq]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = p + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
  simp only [Nat.add_sub_cancel]
  exact altDiff_range_telescope p (M - (p + 1 + 1)) d

/-- **Theorem 4 (`arbitrary_order_fractal_pincher_master_bound`)**: Master `(m + 1)`-level zero-drift
fractal pincher bound with `M`-independent origin constant `altDiff (m - 1) d 0`. -/
theorem arbitrary_order_fractal_pincher_master_bound
    (m M : ℕ) (hm1 : 1 ≤ m) (hmM : m + 1 ≤ M) (w : ℕ → ℝ) (u : ℕ → ℂ) (B_cesaro : ℝ)
    (hB : 0 ≤ B_cesaro)
    (hZeroDrift : ∀ j : ℕ, j < m + 1 → iterCesaro (j + 1) u (M - 1 - j) = 0)
    (hCesaro : ∀ k < M - (m + 1), ‖iterCesaro (m + 1) u k‖ ≤ B_cesaro)
    (hMono : ∀ k < M - (m + 1), 0 ≤ altDiff m (fun n => w (n + 1) - w n) k)
    (hTailNN : 0 ≤ altDiff (m - 1) (fun n => w (n + 1) - w n) (M - (m + 1))) :
    let d : ℕ → ℝ := fun n => w (n + 1) - w n
    ‖∑ k ∈ Finset.range M, ((w k : ℝ) : ℂ) * u k‖ ≤
      altDiff (m - 1) d 0 * B_cesaro := by
  intro d
  rw [arbitrary_order_zero_drift_fractal_abel_identity (m + 1) M hmM w u hZeroDrift]
  have hTri :
      ‖∑ k ∈ Finset.range (M - (m + 1)),
          ((altDiff (m + 1) w k : ℝ) : ℂ) * iterCesaro (m + 1) u k‖ ≤
        ∑ k ∈ Finset.range (M - (m + 1)),
          |altDiff (m + 1) w k| * B_cesaro := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hCesaro k hk) (abs_nonneg _)
  rw [← Finset.sum_mul, completely_monotone_fractal_telescoping m M hm1 hmM w hMono] at hTri
  have hDropTail : altDiff (m - 1) d 0 - altDiff (m - 1) d (M - (m + 1)) ≤ altDiff (m - 1) d 0 := by
    dsimp [d] at hTailNN ⊢
    linarith
  exact hTri.trans (mul_le_mul_of_nonneg_right hDropTail hB)

/-- **Theorem 5 (`altDiff_origin_monotone_squeeze`)**: Under complete monotonicity of `d`, every
deeper fractal level `m` strictly or non-strictly tightens the origin constant below `d 0`. -/
theorem altDiff_origin_monotone_squeeze
    (d : ℕ → ℝ) (hCM : ∀ j k : ℕ, 0 ≤ altDiff j d k) (m : ℕ) :
    altDiff (m + 1) d 0 ≤ altDiff m d 0 ∧ altDiff m d 0 ≤ d 0 := by
  have hStep : ∀ q : ℕ, altDiff (q + 1) d 0 ≤ altDiff q d 0 := by
    intro q
    simp only [altDiff]
    linarith [hCM q 1]
  refine ⟨hStep m, ?_⟩
  induction m with
  | zero =>
      simp [altDiff]
  | succ q ih =>
      exact (hStep q).trans ih

end ArbitraryOrderFractalPincherAndBinomial
