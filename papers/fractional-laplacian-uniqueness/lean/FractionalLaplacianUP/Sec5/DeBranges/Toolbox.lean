import FractionalLaplacianUP.Sec5.DeBranges.Defs

/-!
# Cited results of §5.3, stated as hypotheses

The proof of Theorem 1.4 uses five results from the literature. They are not proved here, and they
are **not** added as axioms: the structure `Toolbox` collects their statements, and the theorems that
depend on them (`theorem_1_4`, `corollary_1_5_ii`) take a term `T : Toolbox` as an explicit
hypothesis. Lean therefore checks, with the standard axioms only, that these five statements imply
Theorem 1.4 and Corollary 1.5 (ii); a mistake in transcribing one of them could only make these two
theorems vacuous, and it cannot affect any other result of the library.

Each field states the result as in its source, specialized where indicated to the objects of the
paper. The definitions involved are in `FractionalLaplacianUP/Sec5/DeBranges/Defs.lean`.

References (as in the bibliography of the paper):

* [deB] L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, 1968.
* [HM03] V. Havin and J. Mashreghi, *Admissible majorants for model subspaces of `H²`, Part I: Slow
  winding of the generating inner function*, Canad. J. Math. 55 (2003), 1231–1263.
* [MNO12] J. Marzo, S. Nitzan and J.-F. Olsen, *Sampling and interpolation in de Branges spaces with
  doubling phase*, J. Anal. Math. 117 (2012), 365–395.
* [FM08] E. Fricain and J. Mashreghi, *Integral representation of the n-th derivative in de
  Branges–Rovnyak spaces and the norm convergence of its reproducing kernel*, Ann. Inst. Fourier 58
  (2008), 2113–2135.
* [PW] The Paley–Wiener theorem for `H²(ℂ₊)`; see, for instance, W. Rudin, *Real and Complex
  Analysis*, 3rd ed., McGraw–Hill, 1987, Chapter 19.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ComplexConjugate Real ContDiff

noncomputable section

namespace FLUP

namespace DeBranges

/-- The results from the literature used in the proof of Theorem 1.4 (§5.3), stated as hypotheses.
A term of this type is an assumption, never a proof: see the module documentation. -/
structure Toolbox : Prop where
  /-- **Reproducing kernel of `𝓗(E)`** ([deB, Theorem 19]). Let `E` be a Hermite–Biehler function
  and `w ∈ ℂ`. The function `z ↦ K(w, z)` given by the closed formula `deBrangesKernel E w`
  (completed by continuity at `z = conj w`) belongs to `𝓗(E)`, and `F(w) = ⟨F, K(w, ·)⟩` for every
  `F ∈ 𝓗(E)`. -/
  reproducingKernel : ∀ E : ℂ → ℂ, IsHermiteBiehler E → ∀ w : ℂ,
    ∃ K ∈ deBrangesSpace E, (∀ z : ℂ, z ≠ conj w → K z = deBrangesKernel E w z) ∧
      ∀ F ∈ deBrangesSpace E, F w = deBrangesInner E F K
  /-- **From meromorphic inner functions to de Branges spaces** (the de Branges correspondence, as
  used in [HM03]; this is the statement invoked in (5.14) and (5.16)). For every meromorphic inner
  function `Θ` there is a Hermite–Biehler function `E` without real zeros such that `Θ = E^*/E`, and
  division by `E` maps `𝓗(E)` isometrically into the model space `K²_Θ`. -/
  modelSpaceCorrespondence : ∀ Θ : ℂ → ℂ, IsMeromorphicInner Θ →
    ∃ E : ℂ → ℂ, IsHermiteBiehler E ∧ (∀ x : ℝ, E x ≠ 0) ∧
      (∀ z : ℂ, E z ≠ 0 → Θ z = starFn E z / E z) ∧
      ∀ F ∈ deBrangesSpace E, (fun z => F z / E z) ∈ modelSpace Θ ∧
        hardy2Norm (fun z => F z / E z) = deBrangesNorm E F
  /-- **Theorem A** ([MNO12, Theorem 1.5]). Let `E` be a Hermite–Biehler function with phase `φ` such
  that `φ'(x) dx` is a doubling measure. If `Γ ⊆ ℝ` is uniformly `φ`-discrete and
  `D⁺_φ(Γ) < 1/π` (the density of Definition 5.1 for the measure `φ'(x) dx`), then every sequence
  `(a_γ)` with `∑_γ |a_γ|² / ‖K_γ‖² < ∞` is interpolated by some `g ∈ 𝓗(E)`. The hypothesis
  `‖K_γ‖ > 0` only excludes the case where the weight `1/‖K_γ‖²` is infinite (in Lean, division by
  zero would make that weight `0`); it holds whenever `E` has no real zeros. -/
  interpolation : ∀ (E : ℂ → ℂ) (φ : ℝ → ℝ), IsHermiteBiehler E → IsPhase E φ →
    IsDoubling (phaseMeasure φ) → ∀ Γ : Set ℝ, IsUniformlyDiscrete (φ '' Γ) →
    upperDensityMeasure (phaseMeasure φ) Γ < ENNReal.ofReal π⁻¹ →
    (∀ γ ∈ Γ, 0 < deBrangesNorm E (deBrangesKernel E γ)) →
    ∀ a : ℝ → ℂ, Summable (fun γ : Γ => ‖a γ‖ ^ 2 / deBrangesNorm E (deBrangesKernel E γ) ^ 2) →
      ∃ g ∈ deBrangesSpace E, ∀ γ ∈ Γ, g γ = a γ
  /-- **Theorem B** ([FM08, Lemma 3.2 and Proposition 5.1]), for the inner function
  `Θ_ℓ = B^ℓ`, where `B` is the Blaschke product with zeros `zₙ ∈ ℂ₊` accumulating only at infinity
  and satisfying the Blaschke condition (5.12). Let `k ∈ ℕ` and `x₀ ∈ ℝ` with
  `∑ₙ Im zₙ / |x₀ - zₙ|^{2k+2} < ∞` (5.17). Then every `f ∈ K²_{Θ_ℓ}` satisfies
  `|f^{(k)}(x₀)| ≤ ‖f‖ ((k!)²/(2π) ∑_{j=0}^{k} |Θ_ℓ^{(j)}(x₀)|/j! · |Θ_ℓ^{(2k+1-j)}(x₀)|/(2k+1-j)!)^{1/2}`.
  Here `f^{(k)}(x₀)` is the derivative at `x₀` of the analytic continuation `g` of `f` across the
  real line near `x₀` (when it exists), and `Θ_ℓ^{(j)}` are derivatives along `ℝ`. -/
  derivativeBound : ∀ zs : ℕ → ℂ, (∀ n, 0 < (zs n).im) →
    Tendsto (fun n => ‖zs n‖) atTop atTop →
    Summable (fun n => (zs n).im / ‖zs n‖ ^ 2) →
    ∀ (ℓ k : ℕ) (x₀ : ℝ), Summable (fun n => (zs n).im / ‖(x₀ : ℂ) - zs n‖ ^ (2 * k + 2)) →
    ∀ f ∈ modelSpace (fun z => blaschkeProduct zs z ^ ℓ),
    ∀ g : ℂ → ℂ, AnalyticAt ℂ g x₀ → (∀ᶠ z in 𝓝 (x₀ : ℂ), 0 < z.im → g z = f z) →
      ‖iteratedDeriv k g x₀‖ ≤ hardy2Norm f * Real.sqrt ((k.factorial : ℝ) ^ 2 / (2 * π) *
        ∑ j ∈ Finset.range (k + 1),
          ‖iteratedDeriv j (fun x : ℝ => blaschkeProduct zs x ^ ℓ) x₀‖ / (j.factorial : ℝ) *
            (‖iteratedDeriv (2 * k + 1 - j) (fun x : ℝ => blaschkeProduct zs x ^ ℓ) x₀‖ /
              ((2 * k + 1 - j).factorial : ℝ)))
  /-- **Paley–Wiener theorem for `H²(ℂ₊)`** ([PW]). Every `F ∈ H²(ℂ₊)` is the Fourier–Laplace
  transform `F(z) = ∫₀^∞ u(t) e^{2πitz} dt` of a square-integrable `u` vanishing on `(-∞, 0)`. -/
  paleyWiener : ∀ F : ℂ → ℂ, IsHardy2 F →
    ∃ u : ℝ → ℂ, MemLp u 2 ∧ (∀ t : ℝ, t < 0 → u t = 0) ∧
      ∀ z : ℂ, 0 < z.im → F z = ∫ t : ℝ, u t * exp (2 * π * I * t * z)

end DeBranges

end FLUP
