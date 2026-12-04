import FractionalLaplacianUP.Fourier.Basic

/-!
# Section 2.2: translations and dilations (Remark 2.2)

For `h(x) = r^σ g((x-a)/r)`: `ĥ(ξ) = r^{σ+d} e^{-2πi a·ξ} ĝ(rξ)`, `h ∈ 𝒮`, `(-Δ)^s h ∈ 𝒮` whenever
`(-Δ)^s g ∈ 𝒮`, and `∂^ν (-Δ)^s h(x) = r^{σ-2s-|ν|} (∂^ν (-Δ)^s g)((x-a)/r)`.  The last identity
is stated for the full `n`-th Fréchet derivative, which contains every `∂^ν` with `|ν| = n`.
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The rescaled translate `h(x) = r^σ g((x - a)/r)` of Remark 2.2. -/
def rescale (g : V → ℂ) (a : V) (r σ : ℝ) : V → ℂ :=
  fun x => ((r ^ σ : ℝ) : ℂ) * g (r⁻¹ • (x - a))

/-! ### Changes of variables -/

/-- The affine change of variables `x = a + r y`: `∫ G((x - a)/r) dx = r^d ∫ G(y) dy`. No
integrability is needed (both sides vanish for non-integrable `G`). -/
lemma integral_comp_rescale_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : V → E) (a : V) {r : ℝ} (hr : 0 < r) :
    ∫ x, G (r⁻¹ • (x - a)) = r ^ finrank ℝ V • ∫ y, G y := by
  rw [integral_sub_right_eq_self (fun x => G (r⁻¹ • x)) a]
  exact Measure.integral_comp_inv_smul_of_nonneg volume G hr.le

/-- The dilation `ξ = η / r`: `∫ G(r ξ) dξ = r^{-d} ∫ G(η) dη`. -/
lemma integral_comp_rescale_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : V → E) {r : ℝ} (hr : 0 < r) :
    ∫ x, G (r • x) = (r ^ finrank ℝ V)⁻¹ • ∫ y, G y :=
  Measure.integral_comp_smul_of_nonneg volume G r (hR := hr.le)

/-! ### The Fourier transform of `h` -/

/-- `ĥ(ξ) = r^{σ+d} e^{-2πi a·ξ} ĝ(rξ)`, valid for every function `g`. -/
lemma fourier_rescale (g : V → ℂ) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) (ξ : V) :
    𝓕 (rescale g a r σ) ξ =
        ((r ^ (σ + finrank ℝ V) : ℝ) : ℂ) * Complex.exp (↑(-2 * π * ⟪a, ξ⟫) * Complex.I) *
          𝓕 g (r • ξ) := by
  set G : V → ℂ := fun y => Complex.exp (↑(-2 * π * ⟪r • y + a, ξ⟫) * Complex.I) •
    (((r ^ σ : ℝ) : ℂ) * g y) with hG
  have h1 : 𝓕 (rescale g a r σ) ξ = ∫ x, G (r⁻¹ • (x - a)) := by
    rw [Real.fourier_eq']
    congr 1 with x
    simp only [hG, rescale, smul_inv_smul₀ hr.ne', sub_add_cancel]
  have h2 : ∫ y, G y = (((r ^ σ : ℝ) : ℂ) * Complex.exp (↑(-2 * π * ⟪a, ξ⟫) * Complex.I)) *
      𝓕 g (r • ξ) := by
    rw [Real.fourier_eq', ← integral_const_mul]
    congr 1 with y
    simp only [hG, smul_eq_mul, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    have : Complex.exp (↑(-2 * π * (r * ⟪y, ξ⟫ + ⟪a, ξ⟫)) * Complex.I) =
        Complex.exp (↑(-2 * π * ⟪a, ξ⟫) * Complex.I) *
          Complex.exp (↑(-2 * π * (r * ⟪y, ξ⟫)) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  rw [h1, integral_comp_rescale_affine G a hr, h2, Real.rpow_add hr, Real.rpow_natCast]
  simp only [Complex.real_smul]
  push_cast
  ring

/-! ### `h` is a Schwartz function -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma hasTemperateGrowth_rescale_affine (a : V) (r : ℝ) :
    Function.HasTemperateGrowth (fun x : V => r⁻¹ • (x - a)) := by
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|x| ≤ (r + |a|) (1 + |(x - a)/r|)`: the affine map `x ↦ (x - a)/r` is proper with linear
inverse growth, as required by `SchwartzMap.compCLM`. -/
lemma norm_le_rescale_affine (a : V) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (C : ℝ), ∀ x : V, ‖x‖ ≤ C * (1 + ‖r⁻¹ • (x - a)‖) ^ k := by
  refine ⟨1, r + ‖a‖, fun x => ?_⟩
  have h1 : ‖r⁻¹ • (x - a)‖ = r⁻¹ * ‖x - a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  have h2 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
    simpa using norm_add_le (x - a) a
  have h3 : ‖x - a‖ = r * ‖r⁻¹ • (x - a)‖ := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have h4 : 0 ≤ ‖r⁻¹ • (x - a)‖ := norm_nonneg _
  have h5 : 0 ≤ ‖a‖ := norm_nonneg _
  rw [pow_one]
  nlinarith

/-- The Schwartz function `x ↦ c φ((x - a)/r)`. -/
def rescaleSchwartz (φ : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (c : ℂ) : 𝓢(V, ℂ) :=
  c • SchwartzMap.compCLM ℂ (hasTemperateGrowth_rescale_affine a r)
    (norm_le_rescale_affine a hr) φ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma rescaleSchwartz_apply (φ : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (c : ℂ) (x : V) :
    rescaleSchwartz φ a hr c x = c * φ (r⁻¹ • (x - a)) := by
  simp [rescaleSchwartz]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The rescaled translate of a Schwartz function is a Schwartz function. -/
lemma rescale_mem_schwartzClass (φ : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    rescale φ a r σ ∈ schwartzClass V :=
  ⟨rescaleSchwartz φ a hr ((r ^ σ : ℝ) : ℂ), funext fun x => rescaleSchwartz_apply φ a hr _ x⟩

/-! ### The fractional Laplacian of `h` -/

/-- `(-Δ)^s h = r^{σ-2s} ((-Δ)^s g)((· - a)/r)`, valid for every function `g` and every `s`:
substitute `ĥ` into the definition (2.2) and change variables `ξ = η / r`. -/
lemma fracLap_rescale (g : V → ℂ) (a : V) {r : ℝ} (hr : 0 < r) (σ s : ℝ) :
    fracLap s (rescale g a r σ) = rescale (fracLap s g) a r (σ - 2 * s) := by
  funext x
  set K : V → ℂ := fun η => Complex.exp (↑(2 * π * ⟪η, r⁻¹ • (x - a)⟫) * Complex.I) •
    (((‖η‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕 g η) with hK
  have hr2 : r ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr2C : ((r ^ (2 * s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr2
  have h1 : fracLap s (rescale g a r σ) x =
      ∫ ξ, (((r ^ (σ + finrank ℝ V) * (r ^ (2 * s))⁻¹ : ℝ)) : ℂ) * K (r • ξ) := by
    rw [fracLap, Real.fourierInv_eq']
    congr 1 with ξ
    have hin : ⟪r • ξ, r⁻¹ • (x - a)⟫ = ⟪ξ, x⟫ + -⟪a, ξ⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne',
        one_mul, inner_sub_right, real_inner_comm a ξ, sub_eq_add_neg]
    have hexp : Complex.exp (↑(2 * π * ⟪r • ξ, r⁻¹ • (x - a)⟫) * Complex.I) =
        Complex.exp (↑(2 * π * ⟪ξ, x⟫) * Complex.I) *
          Complex.exp (↑(-2 * π * ⟪a, ξ⟫) * Complex.I) := by
      rw [← Complex.exp_add, hin]
      congr 1
      push_cast
      ring
    have hnorm : ‖r • ξ‖ ^ (2 * s) = r ^ (2 * s) * ‖ξ‖ ^ (2 * s) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg _)]
    rw [fourier_rescale g a hr σ ξ]
    simp only [hK, smul_eq_mul, hexp, hnorm]
    push_cast
    field_simp
  have h2 : ∫ y, K y = fracLap s g (r⁻¹ • (x - a)) := by
    rw [fracLap, Real.fourierInv_eq']
  rw [h1, integral_const_mul, integral_comp_rescale_smul K hr, h2, rescale, Complex.real_smul,
    Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_natCast]
  generalize fracLap s g (r⁻¹ • (x - a)) = F
  have hrd : (r : ℂ) ^ finrank ℝ V ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hr.ne')
  push_cast
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Chain rule for the rescaled translate of a smooth function:
`D^n (r^τ F((· - a)/r))(x) = r^{τ-n} (D^n F)((x - a)/r)`. -/
lemma iteratedFDeriv_rescale {F : V → ℂ} (hF : ContDiff ℝ ∞ F) (a : V) {r : ℝ} (hr : 0 < r)
    (τ : ℝ) (n : ℕ) (x : V) :
    iteratedFDeriv ℝ n (rescale F a r τ) x =
      ((r ^ (τ - n) : ℝ) : ℂ) • iteratedFDeriv ℝ n F (r⁻¹ • (x - a)) := by
  have hFn : ContDiff ℝ n F := hF.of_le (by exact_mod_cast le_top)
  have hG : ContDiff ℝ n (fun y : V => F (r⁻¹ • y)) := hFn.comp (contDiff_const_smul r⁻¹)
  have hH : ContDiff ℝ n (fun x : V => F (r⁻¹ • (x - a))) :=
    hG.comp (contDiff_id.sub contDiff_const)
  have e1 : rescale F a r τ = fun x => ((r ^ τ : ℝ) : ℂ) • F (r⁻¹ • (x - a)) := rfl
  rw [e1, iteratedFDeriv_const_smul_apply' hH.contDiffAt,
    iteratedFDeriv_comp_sub (f := fun y => F (r⁻¹ • y)),
    iteratedFDeriv_comp_const_smul r⁻¹ hFn]
  ext v
  simp only [smul_apply, Complex.real_smul, smul_eq_mul]
  rw [Real.rpow_sub hr, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  push_cast
  ring

/-- **Remark 2.2** (`rem:tranla-dila`). Let `g ∈ 𝒮(ℝ^d)`, `a ∈ ℝ^d`, `r > 0`, `σ ∈ ℝ` and
`h(x) = r^σ g((x-a)/r)`. Then `ĥ(ξ) = r^{σ+d} e^{-2πi a·ξ} ĝ(rξ)` and `h ∈ 𝒮(ℝ^d)`; if
`(-Δ)^s g ∈ 𝒮(ℝ^d)` then `(-Δ)^s h ∈ 𝒮(ℝ^d)`; and for every `n`,
`D^n (-Δ)^s h(x) = r^{σ-2s-n} (D^n (-Δ)^s g)((x-a)/r)`. -/
theorem remark_2_2 (g : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∀ ξ : V, 𝓕 (rescale g a r σ) ξ =
        ((r ^ (σ + finrank ℝ V) : ℝ) : ℂ) * Complex.exp (↑(-2 * π * ⟪a, ξ⟫) * Complex.I) *
          𝓕 (⇑g) (r • ξ)) ∧
    rescale g a r σ ∈ schwartzClass V ∧
    (fracLap s g ∈ schwartzClass V → fracLap s (rescale g a r σ) ∈ schwartzClass V) ∧
    ∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n (fracLap s (rescale g a r σ)) x =
      ((r ^ (σ - 2 * s - n) : ℝ) : ℂ) • iteratedFDeriv ℝ n (fracLap s g) (r⁻¹ • (x - a)) := by
  have hfrac := fracLap_rescale (⇑g) a hr σ s
  refine ⟨fourier_rescale g a hr σ, rescale_mem_schwartzClass g a hr σ, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    rw [hfrac, ← hφ]
    exact rescale_mem_schwartzClass φ a hr (σ - 2 * s)
  · intro n x
    rw [hfrac, iteratedFDeriv_rescale (contDiff_fracLap g hs) a hr (σ - 2 * s) n x]

end FLUP
