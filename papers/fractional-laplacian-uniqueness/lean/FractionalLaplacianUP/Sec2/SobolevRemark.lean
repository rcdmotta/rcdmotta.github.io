import FractionalLaplacianUP.Sec2.Silvestre

/-!
# Remark 2.1: `X_{s,σ}(ℝ)` and Sobolev spaces

`H^r(ℝ)` is the usual `L²`-based Sobolev space: `f ∈ L²(ℝ)` with `∫ (1 + ξ²)^r |f̂(ξ)|² dξ < ∞`,
where `f̂` is the `L²` Fourier transform. Its elements are classes of functions; the statements are
made for their continuous representatives.

**Remark 2.1.** For `ε > 0`, `H^{1/2 + (2s + σ) + ε}(ℝ) ⊆ X_{s,σ}(ℝ)` (Sobolev embedding). In
particular, when `2s + σ < 3/2` (so `s < 3/4` and `σ` small), `H²(ℝ) ⊆ X_{s,σ}(ℝ)`, and the inclusion is
strict.
-/

open MeasureTheory Filter Topology Set
open scoped FourierTransform

noncomputable section

namespace FLUP

/-- The Sobolev space `H^r(ℝ)`: `f ∈ L²(ℝ)` with `∫ (1 + ξ²)^r |f̂(ξ)|² dξ < ∞`, where `f̂` is the
`L²` Fourier transform of `f`. -/
def sobolevH (r : ℝ) : Set (ℝ → ℂ) :=
  {f | ∃ hf : MemLp f 2 volume,
    Integrable (fun ξ : ℝ => (1 + ξ ^ 2) ^ r * ‖((𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ ^ 2)}

namespace SobolevRemark

/-!
## Proof of the Sobolev embedding

Let `f` be continuous with `f ∈ H^r(ℝ)`, and let `Φ` be (a representative of) its `L²` Fourier
transform. The proof has three steps.

* Weighted integrability: if `r - 2a > 1/2`, then `(1 + ξ²)^a |Φ(ξ)|` is integrable, by the
  pointwise inequality `(1 + ξ²)^a |Φ| ≤ (1 + ξ²)^{2a - r} + (1 + ξ²)^r |Φ|²`. In particular `Φ` is
  integrable as soon as `r > 1/2`.
* Fourier representation: if `Φ` is integrable, then `f = 𝓕⁻ Φ` at every point. Both sides are
  continuous, and they define the same tempered distribution: this follows from the agreement of the
  `L²` and the distributional Fourier transforms, and from the multiplication formula
  `∫ 𝓕⁻ φ · Φ = ∫ φ · 𝓕⁻ Φ` for Schwartz functions `φ`.
* Regularity of Fourier integrals: `𝓕 Ψ` is bounded and continuous for integrable `Ψ`; it is
  `θ`-Hölder when `|ξ|^θ Ψ` is integrable, from `|e^{ia} - e^{ib}| ≤ 2 |a - b|^θ`; and it is
  differentiable with derivative `𝓕 (-2πiξ Ψ)` when `ξ Ψ` is integrable.
-/

section Embedding

open scoped Real SchwartzMap ContDiff

/-- `(1 + ξ²)^{-b}` is integrable on `ℝ` for `b > 1/2`. -/
lemma integrable_one_add_sq_rpow_neg {b : ℝ} (hb : 1 / 2 < b) :
    Integrable (fun ξ : ℝ => (1 + ξ ^ 2) ^ (-b)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * b)
    (by simp; linarith)
  refine h.congr (Eventually.of_forall fun ξ => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- If `(1 + ξ²)^r |Φ|²` is integrable and `r - 2a > 1/2`, then `(1 + ξ²)^a |Φ|` is integrable. -/
lemma integrable_rpow_mul_norm {Φ : ℝ → ℂ} (hΦ : AEStronglyMeasurable Φ) {r a : ℝ}
    (h : Integrable (fun ξ : ℝ => (1 + ξ ^ 2) ^ r * ‖Φ ξ‖ ^ 2)) (hra : 1 / 2 < r - 2 * a) :
    Integrable (fun ξ : ℝ => (1 + ξ ^ 2) ^ a * ‖Φ ξ‖) := by
  have hw := integrable_one_add_sq_rpow_neg hra
  refine Integrable.mono' (hw.add h) ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (by fun_prop : Measurable fun ξ : ℝ => (1 + ξ ^ 2) ^ a).aestronglyMeasurable.mul
      hΦ.norm
  · have hpos : 0 < 1 + ξ ^ 2 := by positivity
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e1 : (1 + ξ ^ 2) ^ a = (1 + ξ ^ 2) ^ (a - r / 2) * (1 + ξ ^ 2) ^ (r / 2) := by
      rw [← Real.rpow_add hpos]; ring_nf
    have e2 : (1 + ξ ^ 2) ^ (-(r - 2 * a)) = ((1 + ξ ^ 2) ^ (a - r / 2)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hpos.le]; congr 1; push_cast; ring
    have e3 : (1 + ξ ^ 2) ^ r = ((1 + ξ ^ 2) ^ (r / 2)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hpos.le]; congr 1; push_cast; ring
    rw [e1, e2, e3]
    have hX : 0 ≤ (1 + ξ ^ 2) ^ (a - r / 2) := by positivity
    have hY : 0 ≤ (1 + ξ ^ 2) ^ (r / 2) := by positivity
    have ht : 0 ≤ ‖Φ ξ‖ := norm_nonneg _
    nlinarith [sq_nonneg ((1 + ξ ^ 2) ^ (a - r / 2) - (1 + ξ ^ 2) ^ (r / 2) * ‖Φ ξ‖),
      mul_nonneg hX (mul_nonneg hY ht)]

/-- `|ξ|^b ≤ (1 + ξ²)^a` for `0 ≤ b ≤ 2a`. -/
lemma rpow_abs_le_one_add_sq_rpow (ξ : ℝ) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ 2 * a) :
    |ξ| ^ b ≤ (1 + ξ ^ 2) ^ a := by
  have h1 : |ξ| ^ b = (ξ ^ 2) ^ (b / 2) := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg ξ)]; congr 1; push_cast; ring
  rw [h1]
  calc (ξ ^ 2) ^ (b / 2) ≤ (1 + ξ ^ 2) ^ (b / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    _ ≤ (1 + ξ ^ 2) ^ a :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ξ]) (by linarith)

/-- **Fourier representation.** If `f` is continuous and square integrable, and its `L²` Fourier
transform `Φ` is integrable, then `f = 𝓕⁻ Φ` at every point. -/
lemma eq_fourierInv_of_integrable {f : ℝ → ℂ} (hfc : Continuous f) (hf : MemLp f 2 volume)
    (hint : Integrable ((𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)) :
    f = 𝓕⁻ ((𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  set u : Lp ℂ 2 (volume : Measure ℝ) := hf.toLp f
  set Φ : ℝ → ℂ := ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  have hcont : Continuous (𝓕⁻ Φ) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint.comp_neg
  -- Two continuous functions that agree almost everywhere are equal, and two locally integrable
  -- functions with the same integrals against all smooth compactly supported functions agree
  -- almost everywhere.
  refine (hfc.ae_eq_iff_eq volume hcont).mp ?_
  refine ae_eq_of_integral_contDiff_smul_eq hfc.locallyIntegrable hcont.locallyIntegrable ?_
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set φ : 𝓢(ℝ, ℂ) := hg₁.toSchwartzMap hg₂
  have hφ : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  -- Evaluate the tempered distribution defined by `u` at `φ` in two ways: directly, and through
  -- `u = 𝓕⁻ (𝓕 u)` and the agreement of the `L²` and distributional Fourier transforms.
  have h1 : Lp.toTemperedDistribution u φ = ∫ x, g x • f x := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, hφ, Complex.real_smul, smul_eq_mul]
  have h2 : Lp.toTemperedDistribution u φ = ∫ ξ, (𝓕⁻ φ) ξ • Φ ξ := by
    have : Lp.toTemperedDistribution u = 𝓕⁻ (Lp.toTemperedDistribution (𝓕 u)) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, FourierTransform.fourierInv_fourier_eq]
    rw [this, TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  -- The multiplication formula `∫ 𝓕⁻ φ · Φ = ∫ φ · 𝓕⁻ Φ` for integrable `φ` and `Φ`.
  have hflip : (-innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = -innerₗ ℝ := by
    ext; simp
  have h3 : ∫ ξ, (𝓕⁻ φ) ξ • Φ ξ = ∫ x, φ x • 𝓕⁻ Φ x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (μ := volume) (ν := volume) (L := -innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner.neg φ.integrable hint
    rw [hflip] at this
    rw [SchwartzMap.fourierInv_coe]
    exact this
  rw [← h1, h2, h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hφ, Complex.real_smul, smul_eq_mul]

/-- `|e^{ia} - e^{ib}| ≤ 2 |a - b|^θ` for `0 ≤ θ ≤ 1`. -/
lemma norm_exp_sub_exp_le {a b θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ 2 * |a - b| ^ θ := by
  have h1 : ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ |a - b| := by
    have : Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I) =
        Complex.exp (↑b * Complex.I) * (Complex.exp (Complex.I * ↑(a - b)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))
  have h2 : ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  rcases le_total |a - b| 1 with h | h
  · have : |a - b| ≤ |a - b| ^ θ := by
      calc |a - b| = |a - b| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |a - b| ^ θ := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h hθ0 hθ1
    have : 0 ≤ |a - b| ^ θ := by positivity
    linarith
  · have : 1 ≤ |a - b| ^ θ := Real.one_le_rpow h hθ0
    linarith

lemma integrable_exp_mul_smul {Ψ : ℝ → ℂ} (hΨ : Integrable Ψ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun ξ : ℝ => Complex.exp (↑(φ ξ) * Complex.I) • Ψ ξ) := by
  have hm : AEStronglyMeasurable (fun ξ : ℝ => Complex.exp (↑(φ ξ) * Complex.I)) :=
    (by fun_prop : Continuous fun ξ : ℝ => Complex.exp (↑(φ ξ) * Complex.I)).aestronglyMeasurable
  refine hΨ.norm.mono' (hm.smul hΨ.1) (Eventually.of_forall fun ξ => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma continuous_fourier_of_integrable {Ψ : ℝ → ℂ} (hΨ : Integrable Ψ) : Continuous (𝓕 Ψ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hΨ

/-- Hölder estimate for the Fourier transform of `Ψ` when `|ξ|^θ Ψ` is integrable. -/
lemma norm_fourier_sub_le {Ψ : ℝ → ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΨ : Integrable Ψ) (hΨθ : Integrable (fun ξ : ℝ => |ξ| ^ θ * ‖Ψ ξ‖)) (x y : ℝ) :
    ‖𝓕 Ψ x - 𝓕 Ψ y‖ ≤ (2 * (2 * π) ^ θ * ∫ ξ, |ξ| ^ θ * ‖Ψ ξ‖) * |x - y| ^ θ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_sub (integrable_exp_mul_smul hΨ (by fun_prop))
      (integrable_exp_mul_smul hΨ (by fun_prop))]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hΨθ.const_mul (2 * (2 * π) ^ θ * |x - y| ^ θ)) (Eventually.of_forall fun ξ => ?_)).trans_eq ?_
  · simp only
    rw [← sub_smul, norm_smul]
    have hb := norm_exp_sub_exp_le (a := -2 * π * ξ * x) (b := -2 * π * ξ * y) hθ0 hθ1
    have he : |(-2 * π * ξ * x) - (-2 * π * ξ * y)| ^ θ =
        (2 * π) ^ θ * |x - y| ^ θ * |ξ| ^ θ := by
      rw [show (-2 * π * ξ * x) - (-2 * π * ξ * y) = -((2 * π) * ((x - y) * ξ)) by ring, abs_neg,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_mul,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      ring
    rw [he] at hb
    calc _ ≤ 2 * ((2 * π) ^ θ * |x - y| ^ θ * |ξ| ^ θ) * ‖Ψ ξ‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = _ := by ring
  · rw [integral_const_mul]; ring

/-- `𝓕 Ψ ∈ C^{0,θ}` when `Ψ` and `|ξ|^θ Ψ` are integrable. -/
lemma fourier_mem_holderSpace0 {Ψ : ℝ → ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΨ : Integrable Ψ) (hΨθ : Integrable (fun ξ : ℝ => |ξ| ^ θ * ‖Ψ ξ‖)) :
    𝓕 Ψ ∈ holderSpace0 (V := ℝ) θ :=
  ⟨continuous_fourier_of_integrable hΨ,
    ⟨∫ ξ, ‖Ψ ξ‖, fun x => Real.norm_fourier_le_integral_norm Ψ x⟩,
    ⟨_, fun x y => by rw [Real.norm_eq_abs]; exact norm_fourier_sub_le hθ0 hθ1 hΨ hΨθ x y⟩⟩

/-- `𝓕 Ψ ∈ C^{1,θ}` when `Ψ`, `ξ Ψ` and `|ξ|^θ ξ Ψ` are integrable. -/
lemma fourier_mem_holderSpace1 {Ψ : ℝ → ℂ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΨ : Integrable Ψ) (hΨ1 : Integrable (fun ξ : ℝ => ξ • Ψ ξ))
    (hΨθ : Integrable (fun ξ : ℝ => |ξ| ^ θ * ‖(-2 * π * Complex.I * ξ) • Ψ ξ‖)) :
    𝓕 Ψ ∈ holderSpace1 (V := ℝ) θ := by
  set Ψ₁ : ℝ → ℂ := fun ξ => (-2 * π * Complex.I * ξ) • Ψ ξ
  have hderiv : ∀ x, HasDerivAt (𝓕 Ψ) (𝓕 Ψ₁ x) x := Real.hasDerivAt_fourier hΨ hΨ1
  have hΨ₁ : Integrable Ψ₁ := by
    refine (hΨ1.const_mul (-2 * π * Complex.I)).congr (Eventually.of_forall fun ξ => ?_)
    simp only [Ψ₁, Complex.real_smul, smul_eq_mul]
    ring
  have hfd : ∀ x, fderiv ℝ (𝓕 Ψ) x = ContinuousLinearMap.toSpanSingleton ℝ (𝓕 Ψ₁ x) :=
    fun x => (hderiv x).hasFDerivAt.fderiv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (hderiv x).differentiableAt, ?_⟩,
    ⟨max (∫ ξ, ‖Ψ ξ‖) (∫ ξ, ‖Ψ₁ ξ‖), fun x => ⟨?_, ?_⟩⟩,
    ⟨2 * (2 * π) ^ θ * ∫ ξ, |ξ| ^ θ * ‖Ψ₁ ξ‖, fun x y => ?_⟩⟩
  · have : deriv (𝓕 Ψ) = 𝓕 Ψ₁ := funext fun x => (hderiv x).deriv
    rw [this]; exact continuous_fourier_of_integrable hΨ₁
  · exact (Real.norm_fourier_le_integral_norm Ψ x).trans (le_max_left _ _)
  · rw [hfd, ContinuousLinearMap.norm_toSpanSingleton]
    exact (Real.norm_fourier_le_integral_norm Ψ₁ x).trans (le_max_right _ _)
  · rw [hfd, hfd, ← ContinuousLinearMap.toSpanSingletonLIE_apply,
      ← ContinuousLinearMap.toSpanSingletonLIE_apply, ← map_sub, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs]
    exact norm_fourier_sub_le hθ0 hθ1 hΨ₁ hΨθ x y

/-- A continuous `f ∈ H^r(ℝ)` with `r > 1/2` is the Fourier transform of an integrable `Ψ` with
`(1 + ξ²)^a Ψ` integrable whenever `r - 2a > 1/2`. -/
lemma exists_fourier_repr {f : ℝ → ℂ} {r : ℝ} (hfc : Continuous f) (hf : f ∈ sobolevH r)
    (hr : 1 / 2 < r) :
    ∃ Ψ : ℝ → ℂ, f = 𝓕 Ψ ∧ Integrable Ψ ∧
      ∀ a : ℝ, 1 / 2 < r - 2 * a → Integrable (fun ξ : ℝ => (1 + ξ ^ 2) ^ a * ‖Ψ ξ‖) := by
  obtain ⟨hf2, hint⟩ := hf
  set Φ : ℝ → ℂ := ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
  have hΦm : AEStronglyMeasurable Φ := Lp.aestronglyMeasurable _
  have hw : ∀ a : ℝ, 1 / 2 < r - 2 * a →
      Integrable (fun ξ : ℝ => (1 + ξ ^ 2) ^ a * ‖Φ ξ‖) :=
    fun a ha => integrable_rpow_mul_norm hΦm hint ha
  have hΦ : Integrable Φ := by
    have h0 := hw 0 (by linarith)
    simp only [Real.rpow_zero, one_mul] at h0
    exact (integrable_norm_iff hΦm).mp h0
  refine ⟨fun ξ => Φ (-ξ), ?_, hΦ.comp_neg, fun a ha => ?_⟩
  · exact (eq_fourierInv_of_integrable hfc hf2 hΦ).trans (Real.fourierInv_eq_fourier_comp_neg Φ)
  · simpa only [neg_sq] using (hw a ha).comp_neg

/-- **Sobolev embedding into `C^{0,θ}`.** -/
lemma sobolevH_mem_holderSpace0 {f : ℝ → ℂ} {r θ : ℝ} (hfc : Continuous f) (hf : f ∈ sobolevH r)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 1 / 2 + θ < r) : f ∈ holderSpace0 (V := ℝ) θ := by
  obtain ⟨Ψ, rfl, hΨ, hw⟩ := exists_fourier_repr hfc hf (by linarith)
  refine fourier_mem_holderSpace0 hθ0.le hθ1 hΨ ?_
  refine (hw (θ / 2) (by linarith)).mono'
    ((by fun_prop : Measurable fun ξ : ℝ => |ξ| ^ θ).aestronglyMeasurable.mul hΨ.1.norm)
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (rpow_abs_le_one_add_sq_rpow ξ hθ0.le (by linarith))
    (norm_nonneg _)

/-- **Sobolev embedding into `C^{1,θ}`.** -/
lemma sobolevH_mem_holderSpace1 {f : ℝ → ℂ} {r θ : ℝ} (hfc : Continuous f) (hf : f ∈ sobolevH r)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hr : 3 / 2 + θ < r) : f ∈ holderSpace1 (V := ℝ) θ := by
  obtain ⟨Ψ, rfl, hΨ, hw⟩ := exists_fourier_repr hfc hf (by linarith)
  refine fourier_mem_holderSpace1 hθ0.le hθ1 hΨ ?_ ?_
  · refine (hw (1 / 2) (by linarith)).mono' (continuous_id.aestronglyMeasurable.smul hΨ.1)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using rpow_abs_le_one_add_sq_rpow ξ (a := 1 / 2) zero_le_one (by norm_num)
  · have hm1 : AEStronglyMeasurable (fun ξ : ℝ => (-2 * π * Complex.I * ξ) • Ψ ξ) :=
      (by fun_prop : Continuous fun ξ : ℝ => -2 * π * Complex.I * ξ).aestronglyMeasurable.smul
        hΨ.1
    have hm : AEStronglyMeasurable
        (fun ξ : ℝ => |ξ| ^ θ * ‖(-2 * π * Complex.I * ξ) • Ψ ξ‖) :=
      (by fun_prop : Measurable fun ξ : ℝ => |ξ| ^ θ).aestronglyMeasurable.mul hm1.norm
    refine ((hw ((1 + θ) / 2) (by linarith)).const_mul (2 * π)).mono' hm
      (Eventually.of_forall fun ξ => ?_)
    have hn : ‖(-2 * π * Complex.I * ξ) • Ψ ξ‖ = 2 * π * |ξ| * ‖Ψ ξ‖ := by
      rw [norm_smul]
      simp [Complex.norm_I, abs_of_pos Real.pi_pos]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hn]
    have hp : |ξ| ^ (1 + θ) = |ξ| * |ξ| ^ θ := Real.rpow_one_add' (abs_nonneg ξ) (by linarith)
    have hle := rpow_abs_le_one_add_sq_rpow ξ (a := (1 + θ) / 2) (b := 1 + θ) (by linarith)
      (by linarith)
    calc |ξ| ^ θ * (2 * π * |ξ| * ‖Ψ ξ‖) = 2 * π * (|ξ| ^ (1 + θ) * ‖Ψ ξ‖) := by rw [hp]; ring
      _ ≤ 2 * π * ((1 + ξ ^ 2) ^ ((1 + θ) / 2) * ‖Ψ ξ‖) := by gcongr

/-- `1 / (1 + |x|^p)` is integrable on `ℝ` for `p > 1`. -/
lemma integrable_one_div_one_add_rpow {p : ℝ} (hp : 1 < p) :
    Integrable (fun x : ℝ => 1 / (1 + ‖x‖ ^ p)) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := p) (by simpa using hp)
  have hm : AEStronglyMeasurable (fun x : ℝ => 1 / (1 + ‖x‖ ^ p)) :=
    (by fun_prop : Measurable fun x : ℝ => 1 / (1 + ‖x‖ ^ p)).aestronglyMeasurable
  refine (h.const_mul (2 ^ p)).mono' hm (Eventually.of_forall fun x => ?_)
  have ht : 0 ≤ ‖x‖ := norm_nonneg x
  have hp0 : 0 < p := by linarith
  have hD : 0 < 1 + ‖x‖ ^ p := by positivity
  have hE : 0 < (1 + ‖x‖) ^ p := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, div_le_div_iff₀ hD hE, one_mul]
  have hxp : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg ht p
  rcases le_total ‖x‖ 1 with h1 | h1
  · calc (1 + ‖x‖) ^ p ≤ 2 ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
      _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (1 + ‖x‖) ^ p ≤ (2 * ‖x‖) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
      _ = 2 ^ p * ‖x‖ ^ p := Real.mul_rpow (by norm_num) ht
      _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A bounded continuous function on `ℝ` belongs to `L^1_s(ℝ)` for `s > 0`. -/
lemma mem_L1Weighted_of_bounded {f : ℝ → ℂ} (hfc : Continuous f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    {s : ℝ} (hs : 0 < s) : f ∈ L1Weighted (V := ℝ) s := by
  refine ⟨hfc.locallyIntegrable, ?_⟩
  have hp : (1 : ℝ) < (Module.finrank ℝ ℝ : ℝ) + 2 * s := by simp; linarith
  have hfm : Measurable f := hfc.measurable
  have hm : AEStronglyMeasurable
      (fun x : ℝ => ‖f x‖ / (1 + ‖x‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s))) :=
    (by fun_prop : Measurable fun x : ℝ =>
      ‖f x‖ / (1 + ‖x‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s))).aestronglyMeasurable
  refine ((integrable_one_div_one_add_rpow hp).const_mul B).mono' hm
    (Eventually.of_forall fun x => ?_)
  have hD : 0 < 1 + ‖x‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * s) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div]
  exact div_le_div_of_nonneg_right (hB x) hD.le

end Embedding

end SobolevRemark

/-- **Remark 2.1**. (a) For `ε > 0`, every continuous `f ∈ H^{1/2 + (2s + σ) + ε}(ℝ)` belongs to
`X_{s,σ}(ℝ)`. (b) If `2s + σ < 3/2`, then every continuous `f ∈ H²(ℝ)` belongs to `X_{s,σ}(ℝ)`, and
some `f ∈ X_{s,σ}(ℝ)` is not in `H²(ℝ)`. -/
theorem remark_2_1 {s σ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 < σ)
    (hσs : if s < 1 / 2 then 2 * s + σ < 1 else 2 * s - 1 + σ < 1) :
    (∀ ε : ℝ, 0 < ε → ∀ f ∈ sobolevH (1 / 2 + (2 * s + σ) + ε), Continuous f →
      f ∈ xsigmaSpace (V := ℝ) s σ) ∧
    (2 * s + σ < 3 / 2 →
      (∀ f ∈ sobolevH 2, Continuous f → f ∈ xsigmaSpace (V := ℝ) s σ) ∧
      ∃ f ∈ xsigmaSpace (V := ℝ) s σ, f ∉ sobolevH 2) := by
  have partA : ∀ ε : ℝ, 0 < ε → ∀ f ∈ sobolevH (1 / 2 + (2 * s + σ) + ε), Continuous f →
      f ∈ xsigmaSpace (V := ℝ) s σ := by
    intro ε hε f hf hfc
    have hcs : f ∈ csigmaSpace (V := ℝ) s σ := by
      unfold csigmaSpace
      split_ifs with hs
      · rw [ite_eq_left hs] at hσs
        exact SobolevRemark.sobolevH_mem_holderSpace0 hfc hf (by linarith) hσs.le (by linarith)
      · rw [ite_eq_right hs] at hσs
        exact SobolevRemark.sobolevH_mem_holderSpace1 hfc hf (by linarith) hσs.le (by linarith)
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖f x‖ ≤ B := by
      unfold csigmaSpace at hcs
      split_ifs at hcs
      · exact hcs.2.1
      · obtain ⟨B, hB⟩ := hcs.2.1
        exact ⟨B, fun x => (hB x).1⟩
    exact ⟨SobolevRemark.mem_L1Weighted_of_bounded hfc hB hs0, hcs⟩
  refine ⟨partA, fun h32 => ⟨fun f hf hfc => ?_, ?_⟩⟩
  · have e : (1 / 2 + (2 * s + σ) + (3 / 2 - (2 * s + σ)) : ℝ) = 2 := by ring
    exact partA (3 / 2 - (2 * s + σ)) (by linarith) f (by rw [e]; exact hf) hfc
  · -- The constant function `1` lies in `X_{s,σ}(ℝ)` but not in `L²(ℝ)`.
    refine ⟨fun _ => 1, ⟨SobolevRemark.mem_L1Weighted_of_bounded continuous_const (B := 1)
      (fun _ => by simp) hs0, ?_⟩, ?_⟩
    · unfold csigmaSpace
      split_ifs
      · exact ⟨continuous_const, ⟨1, fun _ => by simp⟩, ⟨0, fun x y => by simp⟩⟩
      · exact ⟨contDiff_const, ⟨1, fun x => ⟨by simp, by simp⟩⟩, ⟨0, fun x y => by simp⟩⟩
    · rintro ⟨h2, -⟩
      rw [memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top] at h2
      simp at h2

end FLUP
