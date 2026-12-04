import FractionalLaplacianUP.Defs

/-!
# Fourier-analytic toolkit

Facts about `𝓕`, `𝓕⁻` and `FLUP.fracLap` used throughout the paper:

* integrability and continuity of the symbol `ξ ↦ |ξ|^{2s} 𝓕 f(ξ)` for Schwartz `f`;
* smoothness, derivative bounds and the Lipschitz property of `(-Δ)^s f`;
* the pointwise multiplier identity `𝓕((-Δ)^s f) = |ξ|^{2s} 𝓕 f` (2.2) whenever `(-Δ)^s f ∈ L¹`;
* smoothness of `𝓕 g` for rapidly decaying `g`;
* (holomorphic extension along lines: `Fourier/Holomorphic.lean`);
* Fourier uniqueness for Schwartz functions, linearity of `(-Δ)^s`, and the Schwartz property of
  `(-Δ)^s f` when `𝓕 f` vanishes near the origin.
-/

open MeasureTheory Filter Topology Set Complex Real
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier symbol `ξ ↦ |ξ|^{2s} 𝓕 f(ξ)` of `(-Δ)^s f`, see (2.2). -/
def fracSymbol (s : ℝ) (f : V → ℂ) : V → ℂ :=
  fun ξ => ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕 f ξ

theorem fracLap_eq_fourierInv (s : ℝ) (f : V → ℂ) : fracLap s f = 𝓕⁻ (fracSymbol s f) := rfl

/-- `r^{2s} ≤ 1 + r^{⌈2s⌉}` for `r ≥ 0` and `s ≥ 0`. -/
lemma rpow_two_mul_le_one_add_pow_ceil {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    r ^ (2 * s) ≤ 1 + r ^ ⌈2 * s⌉₊ := by
  rcases le_total r 1 with h | h
  · have h1 : r ^ (2 * s) ≤ 1 := Real.rpow_le_one hr h (by linarith)
    have h2 : 0 ≤ r ^ ⌈2 * s⌉₊ := by positivity
    linarith
  · have h1 : r ^ (2 * s) ≤ r ^ (⌈2 * s⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    linarith

lemma norm_fracSymbol (s : ℝ) (f : V → ℂ) (ξ : V) :
    ‖fracSymbol s f ξ‖ = ‖ξ‖ ^ (2 * s) * ‖𝓕 f ξ‖ := by
  simp only [fracSymbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)]

/-- For `s ≥ 0` the weight `ξ ↦ |ξ|^{2s}` is continuous (also at `ξ = 0`, including `s = 0`). -/
lemma continuous_fracSymbol_aux (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fracSymbol s f) := by
  unfold fracSymbol
  rw [← SchwartzMap.fourier_coe]
  exact (Complex.continuous_ofReal.comp
    ((Real.continuous_rpow_const (by linarith)).comp continuous_norm)).mul (𝓕 f).continuous

/-- For a Schwartz function, every moment of the symbol `|ξ|^{2s} 𝓕 f` is integrable. -/
theorem integrable_pow_mul_fracSymbol (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Integrable (fun ξ : V => ‖ξ‖ ^ k * ‖fracSymbol s f ξ‖) := by
  -- `|ξ|^k |ξ|^{2s} |𝓕 f| ≤ |ξ|^k |𝓕 f| + |ξ|^{k + ⌈2s⌉} |𝓕 f|`, and `𝓕 f` is Schwartz
  have h1 := (𝓕 f).integrable_pow_mul volume k
  have h2 := (𝓕 f).integrable_pow_mul volume (k + ⌈2 * s⌉₊)
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((continuous_norm.pow k).mul (continuous_fracSymbol_aux f hs).norm).aestronglyMeasurable
  · rw [norm_mul, norm_pow, norm_norm, norm_norm, norm_fracSymbol, ← SchwartzMap.fourier_coe,
      Pi.add_apply, pow_add]
    have h3 := rpow_two_mul_le_one_add_pow_ceil hs (norm_nonneg ξ)
    have h0 : 0 ≤ ‖ξ‖ ^ k := by positivity
    have h0' : 0 ≤ ‖(𝓕 f) ξ‖ := norm_nonneg _
    calc ‖ξ‖ ^ k * (‖ξ‖ ^ (2 * s) * ‖(𝓕 f) ξ‖)
        ≤ ‖ξ‖ ^ k * ((1 + ‖ξ‖ ^ ⌈2 * s⌉₊) * ‖(𝓕 f) ξ‖) := by gcongr
      _ = _ := by ring

theorem integrable_fracSymbol (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fracSymbol s f) := by
  have h := integrable_pow_mul_fracSymbol f hs 0
  simp only [pow_zero, one_mul] at h
  exact (integrable_norm_iff (continuous_fracSymbol_aux f hs).aestronglyMeasurable).1 h

theorem continuous_fracSymbol (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fracSymbol s f) :=
  continuous_fracSymbol_aux f hs

/-- `(-Δ)^s f` is the Fourier transform of the reflected symbol `ξ ↦ σ(-ξ)`. -/
lemma fracLap_eq_fourier_neg (s : ℝ) (f : V → ℂ) :
    fracLap s f = 𝓕 (fun ξ => fracSymbol s f (-ξ)) :=
  Real.fourierInv_eq_fourier_comp_neg _

lemma integrable_pow_mul_fracSymbol_neg (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Integrable (fun ξ : V => ‖ξ‖ ^ k * ‖fracSymbol s f (-ξ)‖) := by
  have h := (integrable_pow_mul_fracSymbol f hs k).comp_neg
  simpa only [norm_neg] using h

/-- `(-Δ)^s f` is `C^∞` for Schwartz `f`. -/
theorem contDiff_fracLap (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ ∞ (fracLap s f) := by
  rw [fracLap_eq_fourier_neg]
  exact Real.contDiff_fourier (N := ⊤) fun n _ => integrable_pow_mul_fracSymbol_neg f hs n

/-- `‖D^n (-Δ)^s f(x)‖ ≤ (2π)^n ∫ |ξ|^n |ξ|^{2s} |𝓕 f(ξ)| dξ`. -/
theorem norm_iteratedFDeriv_fracLap_le (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ n (fracLap s f) x‖ ≤
      (2 * π) ^ n * ∫ ξ, ‖ξ‖ ^ n * ‖fracSymbol s f ξ‖ := by
  set g : V → ℂ := fun ξ => fracSymbol s f (-ξ) with hg
  have hmeas : AEStronglyMeasurable g :=
    ((continuous_fracSymbol_aux f hs).comp continuous_neg).aestronglyMeasurable
  rw [fracLap_eq_fourier_neg, Real.iteratedFDeriv_fourier (N := ⊤)
    (fun n _ => integrable_pow_mul_fracSymbol_neg f hs n) hmeas le_top]
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  have hbound : ∀ ξ, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) g ξ n‖ ≤
      (2 * π) ^ n * (‖ξ‖ ^ n * ‖g ξ‖) := by
    intro ξ
    refine (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans ?_
    have h1 : ‖innerSL ℝ (E := V)‖ ≤ 1 := norm_innerSL_le ℝ
    calc (2 * π * ‖innerSL ℝ (E := V)‖) ^ n * ‖ξ‖ ^ n * ‖g ξ‖
        ≤ (2 * π * 1) ^ n * ‖ξ‖ ^ n * ‖g ξ‖ := by gcongr
      _ = _ := by ring
  calc ∫ ξ, ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) g ξ n‖
      ≤ ∫ ξ, (2 * π) ^ n * (‖ξ‖ ^ n * ‖g ξ‖) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_pow_mul_fracSymbol_neg f hs n).const_mul _) (Eventually.of_forall hbound)
    _ = (2 * π) ^ n * ∫ ξ, ‖ξ‖ ^ n * ‖fracSymbol s f ξ‖ := by
        have h2 : ∫ ξ, ‖ξ‖ ^ n * ‖g ξ‖ = ∫ ξ, ‖ξ‖ ^ n * ‖fracSymbol s f ξ‖ := by
          have h3 := integral_neg_eq_self (fun ξ => ‖ξ‖ ^ n * ‖fracSymbol s f ξ‖) volume
          simp only [norm_neg] at h3
          exact h3
        rw [integral_const_mul, h2]

/-- `(-Δ)^s f` is Lipschitz for Schwartz `f`. -/
theorem lipschitz_fracLap (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : ℝ≥0, LipschitzWith K (fracLap s f) := by
  refine ⟨Real.toNNReal ((2 * π) ^ 1 * ∫ ξ, ‖ξ‖ ^ 1 * ‖fracSymbol s f ξ‖), ?_⟩
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_fracLap f hs).differentiable (by simp)) fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one]
  exact (norm_iteratedFDeriv_fracLap_le f hs 1 x).trans (Real.le_coe_toNNReal _)

set_option linter.unusedSectionVars false in
/-- Schwartz functions are Lipschitz. -/
theorem lipschitz_schwartz (f : 𝓢(V, ℂ)) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨C, -, hC⟩ := f.decay 0 1
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le f.differentiable fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one]
  have h := hC x
  rw [pow_zero, one_mul] at h
  exact h.trans (Real.le_coe_toNNReal _)

/-- The pointwise multiplier identity (2.2): if `(-Δ)^s f` is integrable, then
`𝓕((-Δ)^s f)(ξ) = |ξ|^{2s} 𝓕 f(ξ)` for every `ξ`. -/
theorem fourier_fracLap (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) (hint : Integrable (fracLap s f)) :
    𝓕 (fracLap s f) = fracSymbol s f := by
  -- `𝓕 σ = (𝓕⁻ σ) ∘ neg = (-Δ)^s f ∘ neg` is integrable; then use Fourier inversion
  have h𝓕 : 𝓕 (fracSymbol s f) = fun x => fracLap s f (-x) := by
    ext x
    rw [fracLap_eq_fourierInv, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hi : Integrable (𝓕 (fracSymbol s f)) := by
    rw [h𝓕]
    exact hint.comp_neg
  rw [fracLap_eq_fourierInv]
  exact (continuous_fracSymbol f hs).fourier_fourierInv_eq (integrable_fracSymbol f hs) hi

/-- A continuous function with `|g(x)| ≤ C_N (1+|x|)^{-N}` for every `N` is integrable. -/
theorem integrable_of_rapid_decay {g : V → ℂ} (hg : Continuous g)
    (hdec : ∀ N : ℕ, ∃ C : ℝ, ∀ x : V, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))) :
    Integrable g := by
  obtain ⟨C, hC⟩ := hdec (Module.finrank ℝ V + 1)
  have hi : Integrable (fun x : V => (1 + ‖x‖) ^ (-((Module.finrank ℝ V + 1 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by push_cast; linarith)
  exact (hi.const_mul C).mono' hg.aestronglyMeasurable (Eventually.of_forall hC)

/-- Every moment `|x|^n |g(x)|` of a rapidly decaying continuous `g` is integrable. -/
lemma integrable_pow_mul_of_rapid_decay {g : V → ℂ} (hg : Continuous g)
    (hdec : ∀ N : ℕ, ∃ C : ℝ, ∀ x : V, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))) (n : ℕ) :
    Integrable (fun x : V => ‖x‖ ^ n * ‖g x‖) := by
  set d := Module.finrank ℝ V
  obtain ⟨C, hC⟩ := hdec (n + d + 1)
  have hi : Integrable (fun x : V => (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by push_cast; linarith)
  refine (hi.const_mul C).mono' ((continuous_norm.pow n).mul hg.norm).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [norm_mul, norm_pow, norm_norm, norm_norm]
  calc ‖x‖ ^ n * ‖g x‖ ≤ (1 + ‖x‖) ^ n * (C * (1 + ‖x‖) ^ (-((n + d + 1 : ℕ) : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (by linarith) n) (hC x) (norm_nonneg _)
          (by positivity)
    _ = C * (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hx]
        congr 2
        push_cast
        ring

/-- Fourier smoothness: a rapidly decaying continuous function has a `C^∞` Fourier transform. -/
theorem contDiff_fourier_of_rapid_decay {g : V → ℂ} (hg : Continuous g)
    (hdec : ∀ N : ℕ, ∃ C : ℝ, ∀ x : V, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ))) :
    ContDiff ℝ ∞ (𝓕 g) :=
  Real.contDiff_fourier (N := ⊤) fun n _ => integrable_pow_mul_of_rapid_decay hg hdec n

/-- Fourier uniqueness for Schwartz functions (via Fourier inversion). -/
theorem schwartz_eq_zero_of_fourier_eq_zero (f : 𝓢(V, ℂ)) (h : ∀ ξ : V, 𝓕 (⇑f) ξ = 0) :
    (⇑f : V → ℂ) = 0 := by
  have h0 : 𝓕 (⇑f) = 0 := funext h
  have hinv := f.continuous.fourierInv_fourier_eq f.integrable
    (by rw [h0]; exact integrable_zero _ _ _)
  rw [← hinv, h0]
  ext x
  simp [Real.fourierInv_eq]

/-- Additivity of `𝓕` on integrable functions. -/
lemma fourier_add_fun {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g := by
  ext w
  simp only [Real.fourier_eq, Pi.add_apply, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff w).2 hf)
    ((Real.fourierIntegral_convergent_iff w).2 hg)

/-- Additivity of `𝓕⁻` on integrable functions. -/
lemma fourierInv_add_fun {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g := by
  ext w
  simp only [Real.fourierInv_eq_fourier_neg, Pi.add_apply, fourier_add_fun hf hg]

lemma fracSymbol_add (s : ℝ) {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    fracSymbol s (f + g) = fracSymbol s f + fracSymbol s g := by
  ext ξ
  simp only [fracSymbol, fourier_add_fun hf hg, Pi.add_apply, mul_add]

/-- Linearity of `(-Δ)^s` on Schwartz functions. -/
theorem fracLap_add (f g : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    fracLap s (⇑f + ⇑g) = fracLap s f + fracLap s g := by
  simp only [fracLap_eq_fourierInv]
  rw [fracSymbol_add s f.integrable g.integrable]
  exact fourierInv_add_fun (integrable_fracSymbol f hs) (integrable_fracSymbol g hs)

/-- Homogeneity of `𝓕` (no integrability needed). -/
lemma fourier_smul_fun (c : ℂ) (f : V → ℂ) : 𝓕 (c • f) = c • 𝓕 f := by
  ext w
  simp only [Real.fourier_eq, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- Homogeneity of `𝓕⁻` (no integrability needed). -/
lemma fourierInv_smul_fun (c : ℂ) (f : V → ℂ) : 𝓕⁻ (c • f) = c • 𝓕⁻ f := by
  ext w
  simp only [Real.fourierInv_eq_fourier_neg, Pi.smul_apply, fourier_smul_fun]

theorem fracLap_smul (c : ℂ) (f : 𝓢(V, ℂ)) (s : ℝ) :
    fracLap s (c • ⇑f) = c • fracLap s f := by
  have h : fracSymbol s (c • ⇑f) = c • fracSymbol s f := by
    ext ξ
    simp only [fracSymbol, fourier_smul_fun, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [fracLap_eq_fourierInv, h, fourierInv_smul_fun]

end FLUP
