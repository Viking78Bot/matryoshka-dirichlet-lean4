# Matryoshka Dirichlet Geometry & Higher-Order Abel-Cesaro Pinchers in Lean 4

Standalone Lean 4 (`leanprover/lean4:v4.33.1`) library (`20` modules, `4,965` lines, `0 sorryAx`) formalizing nested Pythagorean / Gram-shell identities ("Matryoshka shells"), arbitrary-order discrete Abel-Cesaro summation pinchers, quartic B-spline and pole-annihilated Weil explicit-formula filters, inverse-hole mollifier energy inequalities, and off-line singularity exclusion laws for Dirichlet polynomials.

## Modules (`MatryoshkaDirichlet/`)

- `AchillesTortoiseTailCompression.lean`: Dyadic geometric tail compression and Zeno remainder bounds.
- `ArbitraryOrderFractalPincherAndBinomial.lean`: Arbitrary-order iterated Abel-Cesaro pinchers and binomial difference operators.
- `ComplexMirrorAndPerturbationWidth.lean`: Liouville / `i^Omega(n)` complex mirror phase orthogonality and perturbation width bounds.
- `CubicBSplineStringAndBlockPincher.lean`: Quartic B-spline `sinc^4` sidelobe decay, block-local Abel pinchers, and parity-mirror energy drop.
- `CubicMatryoshkaSelfLifting.lean`: `r`-level tensor/self-lifting amplification (`M = N^r`) and Heath-Brown factorization bounds.
- `DualWeightRiemannSiegelPincher.lean`: Dual-weight Riemann-Siegel partial-sum coupling.
- `FieldInteractionMatryoshka.lean`: Multi-point coupled Dirichlet field interaction inequalities.
- `HigherFloorBuchstabMirror.lean`: `X`-rough Buchstab floor erasure and mirror separation.
- `InverseHoleEnergyAndMollifier.lean`: Cauchy-Schwarz inverse-hole energy cost (`>= 1 / M(t_0)^2`) and quadratic mollifier optimization.
- `MasterSingularityFunnel.lean`: Critical-strip symmetry reduction and real-axis positivity shield.
- `MatryoshkaSearchlight.lean`: Nested Pythagorean Gram-trace shells and orthogonal residual decompositions.
- `MoebiusInterferenceAnatomy.lean`: Truncated Moebius-defect convolution coefficients (`c_1 = 1`, `c_m = 0` for `2 <= m <= X`).
- `NestedFractalAbelPincher.lean`: Two-level discrete summation by parts (`z_k = q_k (z_{k+1} - z_k)`).
- `OlympiadPtolemyAndFermatMatryoshka.lean`: Ptolemy quadrilateral rank-2 Gram constraints and intersecting-triangle phase relations.
- `PoleAnnihilatedWeilStringFilter.lean`: 5-tap hyperbolic `(s = 0, s = 1)` pole-annihilating spectral filter.
- `PythagoreanBandExtensions.lean`: Parallelogram, polarization, and centered telescoping band identities.
- `SinglePointFocusingAndHeight.lean`: Single-point coherent focusing conditions and multiplicative `Q^K` phase horizon.
- `SingularityExclusionLaws.lean`: Logarithmic-derivative singularity blowup and four zero-exclusion criteria.
- `SuperMatryoshkaFieldClusters.lean`: Iterated binary-doubling (`2^k`-moment) self-amplification and cluster Gram matrices.
- `WeilStringAndFractalPincherLab.lean`: Convolution positivity (`R_Phi >= 0`), off-line hyperbolic `cosh` growth, and 3rd-order zero-drift pincher.

## Building

```bash
lake exe cache get
lake build
```

All `20` modules depend only on Mathlib and use strictly `[propext, Classical.choice, Quot.sound]` (`0 sorryAx`).

## License

Apache-2.0.
