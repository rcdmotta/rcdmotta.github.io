import FractionalLaplacianUP.Fourier.Basic

/-!
# Section 5.4: the half-Laplacian of functions with Fourier support in `[0, ∞)`

The proof of Theorem 1.4 uses: if `f ∈ H²(ℂ₊) ∩ 𝒮(ℝ)`, then `supp f̂ ⊆ ℝ₊` and therefore
`(-Δ)^{1/2} f = f'/(2πi)` pointwise.  The Hardy-space part (Paley–Wiener for `H²(ℂ₊)`) is not in
Mathlib; the Fourier-support part is proved here.
-/

open MeasureTheory Filter Topology Set Complex Real
open scoped FourierTransform ENNReal NNReal SchwartzMap ContDiff

noncomputable section

namespace FLUP

namespace HalfLaplacian

/-- For a Schwartz function, `f' = 𝓕⁻(ξ ↦ 2πiξ 𝓕 f(ξ))`. -/
lemma deriv_eq_fourierInv (f : 𝓢(ℝ, ℂ)) :
    deriv (⇑f) = (2 * π * Complex.I) • 𝓕⁻ (fun ξ : ℝ => (ξ : ℂ) * 𝓕 (⇑f) ξ) := by
  set g : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ f with hg
  have hgc : (⇑g : ℝ → ℂ) = deriv (⇑f) := rfl
  have h1 : 𝓕 (deriv (⇑f)) = fun ξ : ℝ => (2 * π * Complex.I * ξ) • 𝓕 (⇑f) ξ :=
    Real.fourier_deriv f.integrable f.differentiable (by rw [← hgc]; exact g.integrable)
  have h2 : 𝓕⁻ (𝓕 (⇑g)) = ⇑g :=
    g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable
  rw [← hgc, ← h2, hgc, h1, ← fourierInv_smul_fun]
  congr 1
  ext ξ
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end HalfLaplacian

/-- §5.4: if `f ∈ 𝒮(ℝ)` and `f̂ = 0` on `(-∞, 0)`, then `(-Δ)^{1/2} f(x) = f'(x)/(2πi)`. -/
theorem halfLaplacian_of_fourier_support_nonneg (f : 𝓢(ℝ, ℂ)) (hsupp : ∀ ξ : ℝ, ξ < 0 → 𝓕 (⇑f) ξ = 0)
    (x : ℝ) : fracLap (1 / 2) f x = deriv (⇑f) x / (2 * π * Complex.I) := by
  -- `|ξ| 𝓕 f(ξ) = ξ 𝓕 f(ξ)` for every `ξ`, since `𝓕 f` vanishes on `(-∞, 0)`
  have hsym : (fun ξ : ℝ => ((‖ξ‖ ^ (2 * (1 / 2 : ℝ)) : ℝ) : ℂ) * 𝓕 (⇑f) ξ) =
      fun ξ : ℝ => (ξ : ℂ) * 𝓕 (⇑f) ξ := by
    ext ξ
    have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [h2, Real.rpow_one, Real.norm_eq_abs]
    rcases lt_or_ge ξ 0 with hξ | hξ
    · rw [hsupp ξ hξ, mul_zero, mul_zero]
    · rw [abs_of_nonneg hξ]
  have hne : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [HalfLaplacian.deriv_eq_fourierInv f, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hne]
  unfold fracLap
  rw [hsym]

end FLUP
