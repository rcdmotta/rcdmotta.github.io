import FractionalLaplacianUP.Sec3.TheoremUP

/-!
# Corollary 1.5 (i): uniqueness pairs for the Hilbert transform

`H f(x) = p.v. (1/π) ∫ f(x - t)/t dt` (Section 1.2).  For `f ∈ 𝒮(ℝ)`: `𝓕(Hf) = -i sgn(ξ) f̂`, hence
`(Hf)' = 2π (-Δ)^{1/2} f` pointwise (proof of Corollary 1.5 (i)); Rolle's theorem between zeros
of the real-valued `Hf` on `M` produces zeros of `(-Δ)^{1/2} f` with positive lower `G_α`-density,
and Theorem 1.1 (ii) with `s = 1/2` concludes.

Formal route: for `ε > 0` the truncated integral equals `∫_ε^∞ (f(x - t) - f(x + t))/t dt`, whose
integrand is integrable on `(0, ∞)`, so the principal value exists.  The multiplier identity
`H f(x) = ∫ e^{2πiξx} (-i sgn ξ) f̂(ξ) dξ` is proved with absolutely convergent integrals only:
`1/t = ∫₀^∞ e^{-tu} du`, the Laplace transform
`∫₀^∞ f(x ∓ t) e^{-ut} dt = ∫ e^{2πiξx} f̂(ξ)/(u ± 2πiξ) dξ` and
`∫₀^∞ 4πξ/(u² + 4π²ξ²) du = π sgn ξ`, with three applications of Fubini's theorem (no Dirichlet
integral).  Differentiation under the integral sign then gives `(H f)' = 2π (-Δ)^{1/2} f`.  For
Corollary 1.5 (i) the complex-valued case is not reduced to the real one: Rolle's theorem is applied
to `Re H f` and `Im H f` on short intervals containing `j + 1` points of `M`, as in the proof of
Proposition 3.4, which gives the rapid decay of `(-Δ)^{1/2} f` directly; the final step is that of
Theorem 1.1 (ii) (`eq_zero_of_exp_decay_of_smooth`), so no auxiliary zero set `M'` is built.
-/

open MeasureTheory Filter Topology Set Complex Real
open scoped FourierTransform ENNReal NNReal SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-- The truncated Hilbert integral `(1/π) ∫_{|t| > ε} f(x - t)/t dt`. -/
def hilbertTrunc (f : ℝ → ℂ) (ε x : ℝ) : ℂ :=
  ((1 / π : ℝ) : ℂ) * ∫ t in {t : ℝ | ε < |t|}, f (x - t) / (t : ℂ)

/-- The Hilbert transform `H f(x) = p.v. (1/π) ∫ f(x - t)/t dt` (definition before Corollary 1.5). -/
def hilbertTransform (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε => hilbertTrunc f ε x)

namespace Hilbert

/-- The odd part `(f(x - t) - f(x + t))/t` of the Hilbert integrand is integrable on `(0, ∞)`. -/
lemma integrableOn_sub_div (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    IntegrableOn (fun t : ℝ => (f (x - t) - f (x + t)) / (t : ℂ)) (Ioi 0) := by
  obtain ⟨K, hK⟩ := lipschitz_schwartz f
  have hcont : ContinuousOn (fun t : ℝ => (f (x - t) - f (x + t)) / (t : ℂ)) (Ioi 0) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    exact_mod_cast (ne_of_gt ht)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hb : IntegrableOn (fun _ : ℝ => 2 * (K : ℝ)) (Ioc 0 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine Integrable.mono' hb ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have h1 : ‖f (x - t) - f (x + t)‖ ≤ K * ‖(x - t) - (x + t)‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hK.dist_le_mul _ _
    have h2 : ‖(x - t) - (x + t)‖ = 2 * t := by
      rw [show (x - t) - (x + t) = -(2 * t) by ring, norm_neg, Real.norm_of_nonneg (by linarith)]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
    have h3 : (K : ℝ) * (2 * t) ≤ 2 * K * t := by linarith
    calc ‖f (x - t) - f (x + t)‖ ≤ K * ‖(x - t) - (x + t)‖ := h1
      _ ≤ 2 * K * t := by rw [h2]; exact h3
  · have hi : Integrable (fun t : ℝ => ‖f (x - t)‖ + ‖f (x + t)‖) :=
      ((f.integrable.comp_sub_left x).norm).add ((f.integrable.comp_add_left x).norm)
    refine Integrable.mono' hi.integrableOn
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    have ht1 : 1 < t := ht
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
    calc ‖f (x - t) - f (x + t)‖ ≤ ‖f (x - t)‖ + ‖f (x + t)‖ := norm_sub_le _ _
      _ ≤ (‖f (x - t)‖ + ‖f (x + t)‖) * t := le_mul_of_one_le_right (by positivity) ht1.le

/-- `t ↦ h(t)/t` is integrable on `{|t| > ε}` for integrable continuous `h`. -/
lemma integrableOn_div_of_abs_gt {h : ℝ → ℂ} (hi : Integrable h) (hc : Continuous h) {ε : ℝ}
    (hε : 0 < ε) : IntegrableOn (fun t : ℝ => h t / (t : ℂ)) {t : ℝ | ε < |t|} := by
  have hmeas : MeasurableSet {t : ℝ | ε < |t|} := measurableSet_lt measurable_const measurable_abs
  have hcont : ContinuousOn (fun t : ℝ => h t / (t : ℂ)) {t : ℝ | ε < |t|} := by
    refine ContinuousOn.div hc.continuousOn (by fun_prop) fun t ht => ?_
    have h0 : 0 < |t| := hε.trans ht
    exact_mod_cast abs_pos.mp h0
  have hb : Integrable (fun t : ℝ => ε⁻¹ * ‖h t‖) := hi.norm.const_mul ε⁻¹
  refine Integrable.mono' (hb.integrableOn (s := {t : ℝ | ε < |t|}))
    (hcont.aestronglyMeasurable hmeas) ?_
  rw [ae_restrict_iff' hmeas]
  refine Eventually.of_forall fun t ht => ?_
  have ht' : ε < |t| := ht
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε ht'.le) (norm_nonneg _)

/-- The truncated integral over `{|t| > ε}` as an integral over `(ε, ∞)`. -/
lemma setIntegral_abs_gt (f : 𝓢(ℝ, ℂ)) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in {t : ℝ | ε < |t|}, f (x - t) / (t : ℂ) =
      ∫ t in Ioi ε, (f (x - t) - f (x + t)) / (t : ℂ) := by
  set g : ℝ → ℂ := fun t => f (x - t) / (t : ℂ) with hg
  have hset : {t : ℝ | ε < |t|} = Iio (-ε) ∪ Ioi ε := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hint : IntegrableOn g {t : ℝ | ε < |t|} :=
    integrableOn_div_of_abs_gt (f.integrable.comp_sub_left x) (by fun_prop) hε
  have hneg : (fun t : ℝ => g (-t)) = fun t : ℝ => (-f (x + t)) / (t : ℂ) := by
    funext t
    simp only [hg, sub_neg_eq_add, ofReal_neg, div_neg, neg_div]
  have hint' : IntegrableOn (fun t : ℝ => g (-t)) {t : ℝ | ε < |t|} := by
    rw [hneg]
    exact integrableOn_div_of_abs_gt (f.integrable.comp_add_left x).neg (by fun_prop) hε
  have hsub : Ioi ε ⊆ {t : ℝ | ε < |t|} := fun t ht => lt_of_lt_of_le ht (le_abs_self t)
  rw [hset] at hint
  have e1 : ∫ t in Iio (-ε), g t = ∫ t in Ioi ε, g (-t) := by
    rw [← integral_Iic_eq_integral_Iio]
    exact (integral_comp_neg_Ioi ε g).symm
  have hdisj : Disjoint (Iio (-ε)) (Ioi ε) :=
    (Iic_disjoint_Ioi (show -ε ≤ ε by linarith)).mono_left Iio_subset_Iic_self
  rw [hset, setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set subset_union_left) (hint.mono_set subset_union_right), e1,
    ← integral_add (hint'.mono_set hsub) (hint.mono_set subset_union_right)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h1 : g (-t) = (-f (x + t)) / (t : ℂ) := congrFun hneg t
  rw [h1]
  simp only [hg]
  ring

/-- `∫_{(ε, ∞)} g → ∫_{(0, ∞)} g` as `ε → 0⁺`, for `g` integrable on `(0, ∞)`. -/
lemma tendsto_setIntegral_Ioi {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun ε => ∫ t in Ioi ε, g t) (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, g t)) := by
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ t in Ioi 0, (Ioi ε).indicator g t = ∫ t in Ioi ε, g t := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (le_of_lt hε)]
  refine Tendsto.congr' h ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun ε => (hg.indicator measurableSet_Ioi).aestronglyMeasurable
  · exact Eventually.of_forall fun ε =>
      Eventually.of_forall fun t => norm_indicator_le_norm_self _ _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t from ht)] with ε hε
    rw [indicator_of_mem (show t ∈ Ioi ε from hε.2)]

/-- The truncated Hilbert integrals converge to `(1/π) ∫₀^∞ (f(x - t) - f(x + t))/t dt`. -/
lemma tendsto_hilbertTrunc_aux (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Tendsto (fun ε => hilbertTrunc f ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (((1 / π : ℝ) : ℂ) * ∫ t in Ioi 0, (f (x - t) - f (x + t)) / (t : ℂ))) := by
  refine Tendsto.congr' ?_ ((tendsto_setIntegral_Ioi (integrableOn_sub_div f x)).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [hilbertTrunc, setIntegral_abs_gt f x hε]

/-- The principal value as an absolutely convergent integral over `(0, ∞)`. -/
lemma hilbertTransform_eq (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    hilbertTransform f x = ((1 / π : ℝ) : ℂ) * ∫ t in Ioi 0, (f (x - t) - f (x + t)) / (t : ℂ) :=
  (tendsto_hilbertTrunc_aux f x).limUnder_eq

/-! ### The Fourier representation of the Hilbert transform -/

/-- Fourier inversion for Schwartz functions on `ℝ`, written with `exp`. -/
lemma fourier_inversion (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    f y = ∫ ξ : ℝ, cexp (↑(2 * π * ξ * y) * I) * 𝓕 (⇑f) ξ := by
  have h := congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) y
  rw [← h, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

/-- `∫₀^∞ e^{-tu} du = 1/t` for `t > 0`. -/
lemma integral_exp_neg_mul_Ioi {t : ℝ} (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), rexp (-t * u) = 1 / t := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp [neg_div_neg_eq]

/-- Laplace transform of a translate, through the Fourier inversion formula:
`∫₀^∞ f(x + σt) e^{-ut} dt = ∫ e^{2πiξx} f̂(ξ) / (u - 2πiσξ) dξ` for `u > 0`. -/
lemma laplace_shift (f : 𝓢(ℝ, ℂ)) (x σ : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, f (x + σ * t) * ((rexp (-t * u) : ℝ) : ℂ) =
      ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ / (u - 2 * π * I * σ * ξ) := by
  have hFc : Continuous (𝓕 (⇑f)) := (𝓕 f).continuous
  have hFi : Integrable (𝓕 (⇑f)) := (𝓕 f).integrable
  have hre : ∀ ξ : ℝ, (-(u : ℂ) + 2 * π * I * σ * ξ).re < 0 := by
    intro ξ; simp; linarith
  have h1 : ∀ t : ℝ, f (x + σ * t) * ((rexp (-t * u) : ℝ) : ℂ) =
      ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ *
        cexp ((-(u : ℂ) + 2 * π * I * σ * ξ) * t) := by
    intro t
    rw [fourier_inversion f (x + σ * t), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have : cexp (↑(2 * π * ξ * (x + σ * t)) * I) * ((rexp (-t * u) : ℝ) : ℂ) =
        cexp (↑(2 * π * ξ * x) * I) * cexp ((-(u : ℂ) + 2 * π * I * σ * ξ) * t) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only
    linear_combination (𝓕 (⇑f) ξ) * this
  have hint : Integrable (Function.uncurry fun (t ξ : ℝ) =>
      cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * cexp ((-(u : ℂ) + 2 * π * I * σ * ξ) * t))
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hu).mul_prod hFi.norm) ?_ ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun p => ?_
      obtain ⟨t, ξ⟩ := p
      have : ((-(u : ℂ) + 2 * π * I * σ * ξ) * t).re = -u * t := by simp
      rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_exp, this, mul_comm]
  calc ∫ t in Ioi (0 : ℝ), f (x + σ * t) * ((rexp (-t * u) : ℝ) : ℂ)
      = ∫ t in Ioi (0 : ℝ), ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ *
          cexp ((-(u : ℂ) + 2 * π * I * σ * ξ) * t) :=
        integral_congr_ae (Eventually.of_forall h1)
    _ = ∫ ξ : ℝ, ∫ t in Ioi (0 : ℝ), cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ *
          cexp ((-(u : ℂ) + 2 * π * I * σ * ξ) * t) :=
        integral_integral_swap hint
    _ = ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ / (u - 2 * π * I * σ * ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [integral_const_mul, integral_exp_mul_complex_Ioi (hre ξ) 0]
        simp only [ofReal_zero, mul_zero, Complex.exp_zero]
        rw [show -(u : ℂ) + 2 * π * I * σ * ξ = -((u : ℂ) - 2 * π * I * σ * ξ) by ring,
          neg_div_neg_eq, mul_one_div]

/-- The kernel `4πξ/(u² + 4π²ξ²) = i (1/(u + 2πiξ) - 1/(u - 2πiξ))`. -/
def kern (u ξ : ℝ) : ℝ := 4 * π * ξ / (u ^ 2 + 4 * π ^ 2 * ξ ^ 2)

/-- `∫₀^∞ c/(u² + c²) du = π/2` for `c > 0` (antiderivative `arctan (u/c)`). -/
lemma arctan_aux {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => c / (u ^ 2 + c ^ 2)) (Ioi 0) ∧
      ∫ u in Ioi 0, c / (u ^ 2 + c ^ 2) = π / 2 := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u => Real.arctan (u / c)) (c / (u ^ 2 + c ^ 2)) u := by
    intro u
    have h := ((hasDerivAt_id' u).div_const c).arctan
    convert h using 1
    have h1 : u ^ 2 + c ^ 2 ≠ 0 := by positivity
    have h2 : c ≠ 0 := hc.ne'
    field_simp
    ring
  have hlim : Tendsto (fun u => Real.arctan (u / c)) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp (tendsto_id.atTop_div_const hc)
  have hint : IntegrableOn (fun u : ℝ => c / (u ^ 2 + c ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hderiv u) (fun u _ => by positivity) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hderiv u) hint hlim]
  simp

/-- `∫₀^∞ 4πξ/(u² + 4π²ξ²) du = π sgn ξ`. -/
lemma kern_integral (ξ : ℝ) :
    IntegrableOn (fun u => kern u ξ) (Ioi 0) ∧ ∫ u in Ioi 0, kern u ξ = π * Real.sign ξ := by
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · have hc : 0 < -(2 * π * ξ) := by
      have := pi_pos; nlinarith
    obtain ⟨h1, h2⟩ := arctan_aux hc
    have heq : (fun u => kern u ξ) =
        fun u => (-2) * (-(2 * π * ξ) / (u ^ 2 + (-(2 * π * ξ)) ^ 2)) := by
      funext u; simp only [kern]; ring
    rw [heq, Real.sign_of_neg hξ]
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul, h2]; ring
  · simp [kern]
  · have hc : 0 < 2 * π * ξ := by positivity
    obtain ⟨h1, h2⟩ := arctan_aux hc
    have heq : (fun u => kern u ξ) = fun u => 2 * (2 * π * ξ / (u ^ 2 + (2 * π * ξ) ^ 2)) := by
      funext u; simp only [kern]; ring
    rw [heq, Real.sign_of_pos hξ]
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul, h2]; ring

/-- `|4πξ/(u² + 4π²ξ²)| = 4π|ξ|/(u² + 4π²|ξ|²)`. -/
lemma abs_kern (u ξ : ℝ) : |kern u ξ| = kern u |ξ| := by
  simp only [kern]
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 + 4 * π ^ 2 * ξ ^ 2), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * π), sq_abs]

/-- Joint measurability of the kernel. -/
lemma measurable_kern : Measurable (Function.uncurry kern) := by
  unfold kern Function.uncurry
  fun_prop

/-- `Real.sign` is measurable. -/
lemma measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- `1/(u + 2πiξ) - 1/(u - 2πiξ) = -i·4πξ/(u² + 4π²ξ²)`. -/
lemma kern_identity {u : ℝ} (hu : 0 < u) (ξ : ℝ) (z : ℂ) :
    z / ((u : ℂ) - 2 * π * I * ((-1 : ℝ) : ℂ) * ξ) - z / ((u : ℂ) - 2 * π * I * ((1 : ℝ) : ℂ) * ξ) =
      z * (-I * (kern u ξ : ℂ)) := by
  have hne : ∀ σ : ℝ, (u : ℂ) - 2 * π * I * σ * ξ ≠ 0 := by
    intro σ h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hD : (u ^ 2 + 4 * π ^ 2 * ξ ^ 2 : ℝ) ≠ 0 := by positivity
  have hAB : ((u : ℂ) - 2 * π * I * ((-1 : ℝ) : ℂ) * ξ) *
      ((u : ℂ) - 2 * π * I * ((1 : ℝ) : ℂ) * ξ) = ((u ^ 2 + 4 * π ^ 2 * ξ ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-4 * (π : ℂ) ^ 2 * (ξ : ℂ) ^ 2) * Complex.I_sq
  have hk : ((kern u ξ : ℝ) : ℂ) * ((u ^ 2 + 4 * π ^ 2 * ξ ^ 2 : ℝ) : ℂ) = 4 * π * ξ := by
    rw [← Complex.ofReal_mul, kern, div_mul_cancel₀ _ hD]
    push_cast
    ring
  rw [div_sub_div z z (hne (-1)) (hne 1), hAB, div_eq_iff (by exact_mod_cast hD)]
  push_cast at hk ⊢
  linear_combination (I * z) * hk

/-- The odd-part integral through the Fourier transform:
`∫₀^∞ (f(x - t) - f(x + t))/t dt = ∫ e^{2πiξx} f̂(ξ) (-iπ sgn ξ) dξ`. -/
lemma integral_sub_div_eq (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (f (x - t) - f (x + t)) / (t : ℂ) =
      ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * ((π * Real.sign ξ : ℝ) : ℂ)) := by
  have hFc : Continuous (𝓕 (⇑f)) := (𝓕 f).continuous
  have hFi : Integrable (𝓕 (⇑f)) := (𝓕 f).integrable
  have hΦn : ∀ ξ : ℝ, ‖cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ‖ = ‖𝓕 (⇑f) ξ‖ := by
    intro ξ; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- `1/t = ∫₀^∞ e^{-tu} du`
  have hS1 : ∀ t ∈ Ioi (0 : ℝ), (f (x - t) - f (x + t)) / (t : ℂ) =
      ∫ u in Ioi (0 : ℝ), (f (x - t) - f (x + t)) * ((rexp (-t * u) : ℝ) : ℂ) := by
    intro t ht
    rw [integral_const_mul, integral_complex_ofReal, integral_exp_neg_mul_Ioi ht]
    push_cast
    ring
  -- Fubini in `(t, u)`
  have hint2 : Integrable (Function.uncurry fun t u : ℝ =>
      (f (x - t) - f (x + t)) * ((rexp (-t * u) : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      simp only [Function.uncurry_apply_pair]
      exact ((exp_neg_integrableOn_Ioi 0 ht).ofReal).const_mul (f (x - t) - f (x + t))
    · refine (integrableOn_sub_div f x).norm.congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      have ht' : (0 : ℝ) < t := ht
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.abs_exp]
      rw [integral_const_mul, integral_exp_neg_mul_Ioi ht', norm_div, Complex.norm_real,
        Real.norm_of_nonneg ht'.le]
      ring
  -- the inner integral for fixed `u > 0`
  have hS3 : ∀ u ∈ Ioi (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), (f (x - t) - f (x + t)) * ((rexp (-t * u) : ℝ) : ℂ) =
        ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * (kern u ξ : ℂ)) := by
    intro u hu
    have hu' : (0 : ℝ) < u := hu
    have hbd : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖((rexp (-t * u) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      have ht' : (0 : ℝ) < t := ht
      rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
      nlinarith
    have hem : AEStronglyMeasurable (fun t : ℝ => ((rexp (-t * u) : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    have hi1 : IntegrableOn (fun t : ℝ => f (x - t) * ((rexp (-t * u) : ℝ) : ℂ)) (Ioi 0) :=
      (f.integrable.comp_sub_left x).integrableOn.mul_bdd hem hbd
    have hi2 : IntegrableOn (fun t : ℝ => f (x + t) * ((rexp (-t * u) : ℝ) : ℂ)) (Ioi 0) :=
      (f.integrable.comp_add_left x).integrableOn.mul_bdd hem hbd
    have hj : ∀ σ : ℝ, Integrable (fun ξ : ℝ =>
        cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ / (u - 2 * π * I * σ * ξ)) := by
      intro σ
      have hne : ∀ ξ : ℝ, (u : ℂ) - 2 * π * I * σ * ξ ≠ 0 := by
        intro ξ h
        have := congrArg Complex.re h
        simp at this
        linarith
      refine Integrable.mono' (hFi.norm.const_mul u⁻¹) ?_ (Eventually.of_forall fun ξ => ?_)
      · exact (Continuous.div (by fun_prop) (by fun_prop) hne).aestronglyMeasurable
      · have hle : u ≤ ‖(u : ℂ) - 2 * π * I * σ * ξ‖ := by
          have h1 := Complex.abs_re_le_norm ((u : ℂ) - 2 * π * I * σ * ξ)
          have h2 : ((u : ℂ) - 2 * π * I * σ * ξ).re = u := by simp
          rw [h2, abs_of_pos hu'] at h1
          exact h1
        rw [norm_div, hΦn, div_le_iff₀ (norm_pos_iff.2 (hne ξ))]
        calc ‖𝓕 (⇑f) ξ‖ = u⁻¹ * ‖𝓕 (⇑f) ξ‖ * u := by field_simp
          _ ≤ u⁻¹ * ‖𝓕 (⇑f) ξ‖ * ‖(u : ℂ) - 2 * π * I * σ * ξ‖ := by gcongr
    have l1 : ∫ t in Ioi (0 : ℝ), f (x - t) * ((rexp (-t * u) : ℝ) : ℂ) =
        ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ /
          (u - 2 * π * I * ((-1 : ℝ) : ℂ) * ξ) := by
      rw [← laplace_shift f x (-1) hu']
      simp only [neg_one_mul, ← sub_eq_add_neg]
    have l2 : ∫ t in Ioi (0 : ℝ), f (x + t) * ((rexp (-t * u) : ℝ) : ℂ) =
        ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ /
          (u - 2 * π * I * ((1 : ℝ) : ℂ) * ξ) := by
      rw [← laplace_shift f x 1 hu']
      simp only [one_mul]
    simp only [sub_mul]
    rw [integral_sub hi1 hi2, l1, l2, ← integral_sub (hj (-1)) (hj 1)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    exact kern_identity hu' ξ _
  -- Fubini in `(u, ξ)`
  have hint4 : Integrable (Function.uncurry fun (u ξ : ℝ) =>
      cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * (kern u ξ : ℂ)))
      ((volume.restrict (Ioi 0)).prod volume) := by
    have h1 : Continuous fun p : ℝ × ℝ => cexp (↑(2 * π * p.2 * x) * I) * 𝓕 (⇑f) p.2 := by
      fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => ((kern p.1 p.2 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp measurable_kern
    have h3 : Measurable fun p : ℝ × ℝ => -I * ((kern p.1 p.2 : ℝ) : ℂ) :=
      measurable_const.mul h2
    have hmeas : Measurable fun p : ℝ × ℝ =>
        cexp (↑(2 * π * p.2 * x) * I) * 𝓕 (⇑f) p.2 * (-I * (kern p.1 p.2 : ℂ)) :=
      h1.measurable.mul h3
    have hAE : AEStronglyMeasurable (Function.uncurry fun (u ξ : ℝ) =>
        cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * (kern u ξ : ℂ)))
        ((volume.restrict (Ioi 0)).prod volume) := hmeas.aestronglyMeasurable
    rw [integrable_prod_iff' hAE]
    refine ⟨Eventually.of_forall fun ξ => ?_, ?_⟩
    · simp only [Function.uncurry_apply_pair]
      exact (((kern_integral ξ).1.ofReal).const_mul (-I)).const_mul
        (cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ)
    · have heq : (fun ξ : ℝ => ∫ u in Ioi (0 : ℝ),
          ‖Function.uncurry (fun (u ξ : ℝ) =>
            cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * (kern u ξ : ℂ))) (u, ξ)‖) =
          fun ξ => ‖𝓕 (⇑f) ξ‖ * (π * Real.sign |ξ|) := by
        funext ξ
        simp only [Function.uncurry_apply_pair, norm_mul, hΦn, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_kern]
        rw [integral_const_mul, (kern_integral |ξ|).2]
      rw [heq]
      refine hFi.norm.mul_bdd (c := π) ?_ (Eventually.of_forall fun ξ => ?_)
      · exact (measurable_const.mul (measurable_sign.comp measurable_abs)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos pi_pos]
        rcases Real.sign_apply_eq |ξ| with h | h | h <;> rw [h] <;> simp [pi_pos.le]
  calc ∫ t in Ioi (0 : ℝ), (f (x - t) - f (x + t)) / (t : ℂ)
      = ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
          (f (x - t) - f (x + t)) * ((rexp (-t * u) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi hS1
    _ = ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          (f (x - t) - f (x + t)) * ((rexp (-t * u) : ℝ) : ℂ) :=
        integral_integral_swap hint2
    _ = ∫ u in Ioi (0 : ℝ), ∫ ξ : ℝ,
          cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * (kern u ξ : ℂ)) :=
        setIntegral_congr_fun measurableSet_Ioi hS3
    _ = ∫ ξ : ℝ, ∫ u in Ioi (0 : ℝ),
          cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * (kern u ξ : ℂ)) :=
        integral_integral_swap hint4
    _ = ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * 𝓕 (⇑f) ξ * (-I * ((π * Real.sign ξ : ℝ) : ℂ)) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, (kern_integral ξ).2]

/-- `H f(x) = ∫ e^{2πiξx} (-i sgn ξ) f̂(ξ) dξ`, i.e. `𝓕(H f) = -i sgn(ξ) f̂`. -/
lemma hilbertTransform_eq_integral (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    hilbertTransform f x =
      ∫ ξ : ℝ, cexp (↑(2 * π * ξ * x) * I) * ((-I * (Real.sign ξ : ℂ)) * 𝓕 (⇑f) ξ) := by
  rw [hilbertTransform_eq, integral_sub_div_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  simp only
  push_cast
  field_simp

end Hilbert

/-- For Schwartz `f` the principal value exists at every point. -/
theorem tendsto_hilbertTrunc (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Tendsto (fun ε => hilbertTrunc f ε x) (𝓝[>] (0 : ℝ)) (𝓝 (hilbertTransform f x)) := by
  rw [Hilbert.hilbertTransform_eq]
  exact Hilbert.tendsto_hilbertTrunc_aux f x

/-- Proof of Corollary 1.5 (i): for `f ∈ 𝒮(ℝ)`, `H f` is differentiable and
`(H f)' = 2π (-Δ)^{1/2} f` pointwise. -/
theorem hasDerivAt_hilbertTransform (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (hilbertTransform f) (2 * π * fracLap (1 / 2) f x) x := by
  have hFc : Continuous (𝓕 (⇑f)) := (𝓕 f).continuous
  have hFi : Integrable (𝓕 (⇑f)) := (𝓕 f).integrable
  have hF1 : Integrable (fun ξ : ℝ => ‖ξ‖ * ‖𝓕 (⇑f) ξ‖) := by
    have := (𝓕 f).integrable_pow_mul volume 1
    simp only [pow_one] at this
    exact this
  have hgm : Measurable fun ξ : ℝ => (-I * (Real.sign ξ : ℂ)) * 𝓕 (⇑f) ξ :=
    (measurable_const.mul (Complex.measurable_ofReal.comp Hilbert.measurable_sign)).mul
      hFc.measurable
  have hfun : hilbertTransform f =
      fun y => ∫ ξ : ℝ, cexp (↑(2 * π * ξ * y) * I) * ((-I * (Real.sign ξ : ℂ)) * 𝓕 (⇑f) ξ) := by
    funext y; exact Hilbert.hilbertTransform_eq_integral f y
  have hsign : ∀ ξ : ℝ, ξ * Real.sign ξ = |ξ| := by
    intro ξ
    rcases lt_trichotomy ξ 0 with h | rfl | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hsign_le : ∀ ξ : ℝ, |Real.sign ξ| ≤ 1 := by
    intro ξ; rcases Real.sign_apply_eq ξ with h | h | h <;> rw [h] <;> norm_num
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := x)
    (F := fun y ξ => cexp (↑(2 * π * ξ * y) * I) * ((-I * (Real.sign ξ : ℂ)) * 𝓕 (⇑f) ξ))
    (F' := fun y ξ => cexp (↑(2 * π * ξ * y) * I) * (((2 * π * |ξ| : ℝ) : ℂ) * 𝓕 (⇑f) ξ))
    (bound := fun ξ => 2 * π * (‖ξ‖ * ‖𝓕 (⇑f) ξ‖)) univ_mem
    (Eventually.of_forall fun y => ((by fun_prop : Continuous fun ξ : ℝ =>
      cexp (↑(2 * π * ξ * y) * I)).measurable.mul hgm).aestronglyMeasurable) ?_ ?_ ?_
    (hF1.const_mul _) ?_
  · rw [hfun]
    convert key.2 using 1
    rw [fracLap_eq_fourierInv, Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [fracSymbol, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      show 2 * π * (x * ξ) = 2 * π * ξ * x by ring]
    push_cast
    ring
  · refine Integrable.mono' hFi.norm ((by fun_prop : Continuous fun ξ : ℝ =>
      cexp (↑(2 * π * ξ * x) * I)).measurable.mul hgm).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_neg,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hsign_le ξ)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun ξ y _ => ?_
    have h0 : (0 : ℝ) ≤ 2 * π * |ξ| := by positivity
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h0, Real.norm_eq_abs]
    exact le_of_eq (by ring)
  · refine Eventually.of_forall fun ξ y _ => ?_
    have h1 : HasDerivAt (fun y : ℝ => ((2 * π * ξ * y : ℝ) : ℂ) * I)
        (((2 * π * ξ : ℝ) : ℂ) * I) y := by
      have := ((hasDerivAt_id y).const_mul (2 * π * ξ)).ofReal_comp.mul_const I
      simpa using this
    have h2 := h1.cexp.mul_const ((-I * (Real.sign ξ : ℂ)) * 𝓕 (⇑f) ξ)
    convert h2 using 1
    have h3 : ((ξ : ℂ) * (Real.sign ξ : ℂ)) = ((|ξ| : ℝ) : ℂ) := by exact_mod_cast hsign ξ
    generalize cexp (↑(2 * π * ξ * y) * I) = E
    push_cast
    linear_combination (-2 * π * E * 𝓕 (⇑f) ξ) * h3 +
      (2 * π * E * 𝓕 (⇑f) ξ * ξ * Real.sign ξ) * Complex.I_sq


namespace Hilbert

/-- Proposition 3.4 for the Hilbert transform: if `H f` vanishes on a set of positive lower
`G_α`-density, then `|(-Δ)^{1/2} f(x)| ≲ |x|^{j(1-1/α)}` for large `|x|`.  Every `x ≠ 0` has
`j + 1` zeros of `H f` within distance `≲ |x|^{1-1/α}`; Rolle's theorem applied to the real and
imaginary parts of `H f`, whose derivative is `2π (-Δ)^{1/2} f`, gives `j` zeros of the real and
imaginary parts of `(-Δ)^{1/2} f`, and the iterated Rolle estimate concludes. -/
lemma decay_fracLap_of_zeros {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (f : 𝓢(ℝ, ℂ)) {Γ : Set ℝ}
    (hD : 0 < lowerDensity (Gfun α) Γ) (hzero : ∀ γ ∈ Γ, hilbertTransform f γ = 0) (j : ℕ) :
    ∃ R > 0, ∃ C : ℝ, ∀ x : ℝ, R ≤ |x| →
      ‖fracLap (1 / 2) f x‖ ≤ C * (∫ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ * |ξ| ^ ((j : ℝ) + 2 * (1 / 2))) *
        |x| ^ ((j : ℝ) * (1 - 1 / α)) := by
  -- a uniform lower bound `b` for the density ratios at all scales `r ≥ r₀`
  obtain ⟨b, hb0, hbD⟩ := exists_between hD
  have hbtop : b ≠ ⊤ := ne_top_of_lt hbD
  have hbD' : b < liminf (fun r : ℝ => sInf (densityRatios (Gfun α) Γ r)) atTop := hbD
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hbD')
  have hbreal : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hbtop
  -- a fixed scale `r` at which every interval of length `r` carries `j + 1` points of `G_α(Γ)`
  set r := max (max r₀ 1) (((j + 1 : ℕ) : ℝ) / b.toReal) with hr_def
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hrr₀ : r₀ ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hjr : ((j + 1 : ℕ) : ℝ≥0∞) ≤ b * ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hbtop, ← ENNReal.ofReal_mul hbreal.le, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have : ((j + 1 : ℕ) : ℝ) / b.toReal ≤ r := le_max_right _ _
    rw [div_le_iff₀ hbreal] at this
    linarith
  have hb : ∀ q ∈ densityRatios (Gfun α) Γ r, b < q := fun q hq =>
    (hr₀ r hrr₀).trans_le (sInf_le hq)
  -- `j + 1` zeros of `H f` within distance `L x = α r |x|^{1 - 1/α}` of every `x ≠ 0`
  set L : ℝ → ℝ := fun x => α * r * |x| ^ (1 - 1 / α) with hL_def
  have hL0 : ∀ x, 0 ≤ L x := fun x => by positivity
  have hzeros : ∀ x : ℝ, x ≠ 0 → ∃ S : Finset ℝ, S.card = j + 1 ∧
      ∀ z ∈ S, z ∈ Icc (x - L x) (x + L x) ∧ hilbertTransform f z = 0 := by
    intro x hx
    rcases hx.lt_or_gt with hneg | hpos
    · obtain ⟨S, hS, hSz⟩ := exists_finset_Ioo hα0 hr0 hb hjr (Gfun α x - r)
      refine ⟨S, hS, fun z hz => ?_⟩
      obtain ⟨hzΓ, hz1, hz2⟩ := hSz z hz
      have hzx : z < x := (Gfun_monotone hα0).reflect_lt (by linarith)
      have hxz : x - L x < z := by
        apply (Gfun_monotone hα0).reflect_lt
        have h1 := Gfun_add_le hα0 hα1 hr0.le (abs_pos.mpr hx)
        have h2 : x - L x = -(|x| + α * r * |x| ^ (1 - 1 / α)) := by
          simp only [hL_def, abs_of_neg hneg]; ring
        have h3 : Gfun α x = -Gfun α |x| := by rw [abs_of_neg hneg, Gfun_neg, neg_neg]
        rw [h2, Gfun_neg]
        linarith
      exact ⟨⟨hxz.le, by linarith [hL0 x]⟩, hzero z hzΓ⟩
    · obtain ⟨S, hS, hSz⟩ := exists_finset_Ioo hα0 hr0 hb hjr (Gfun α x)
      refine ⟨S, hS, fun z hz => ?_⟩
      obtain ⟨hzΓ, hz1, hz2⟩ := hSz z hz
      have hxz : x < z := (Gfun_monotone hα0).reflect_lt hz1
      have hzx : z < x + L x := by
        apply (Gfun_monotone hα0).reflect_lt
        have h1 := Gfun_add_le hα0 hα1 hr0.le hpos
        have h2 : x + L x = x + α * r * x ^ (1 - 1 / α) := by simp only [hL_def, abs_of_pos hpos]
        rw [h2]
        linarith
      exact ⟨⟨by linarith [hL0 x], hzx.le⟩, hzero z hzΓ⟩
  -- the bound `‖D^j (-Δ)^{1/2} f‖ ≤ (2π)^j ∫ |𝓕 f(ξ)| |ξ|^{j+1} dξ`
  set g := fracLap (1 / 2) ⇑f with hg_def
  set A := ∫ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ * |ξ| ^ ((j : ℝ) + 2 * (1 / 2)) with hA_def
  have hs : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hgj : ContDiff ℝ j g := (contDiff_fracLap f hs).of_le (by exact_mod_cast le_top)
  have hAeq : ∫ ξ : ℝ, ‖ξ‖ ^ j * ‖fracSymbol (1 / 2) f ξ‖ = A := by
    rw [hA_def]
    congr 1
    ext ξ
    simp only [fracSymbol, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Real.rpow_add' (abs_nonneg ξ) (by positivity), Real.rpow_natCast,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
    ring
  have hbound : ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ (2 * π) ^ j * A := fun y =>
    hAeq ▸ norm_iteratedFDeriv_fracLap_le f hs j y
  -- Rolle for `P ∘ H f` (`P = Re, Im`), then the iterated Rolle estimate for `P ∘ (-Δ)^{1/2} f`
  have hpart : ∀ (P : ℂ →L[ℝ] ℝ), ‖P‖ = 1 → ∀ x : ℝ, x ≠ 0 →
      |(P ∘ g) x| ≤ (2 * π) ^ j * A * ((x + L x) - (x - L x)) ^ j := by
    intro P hP x hx
    obtain ⟨S, hS, hSz⟩ := hzeros x hx
    have hPd : ∀ z, HasDerivAt (fun y => P (hilbertTransform f y)) (P (2 * π * g z)) z :=
      fun z => P.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_hilbertTransform f z)
    have hPc : Continuous (fun y => P (hilbertTransform f y)) :=
      continuous_iff_continuousAt.2 fun z => (hPd z).continuousAt
    obtain ⟨T, hT, hTz⟩ := exists_finset_deriv_zeros hPc j S hS
      (fun z hz => ⟨(hSz z hz).1, by simp only [(hSz z hz).2, map_zero]⟩)
    refine abs_le_of_card_zeros (by linarith [hL0 x]) j (P.contDiff.comp hgj)
      ⟨T, hT, fun z hz => ⟨(hTz z hz).1, ?_⟩⟩ (fun y _ => ?_) x
      ⟨by linarith [hL0 x], by linarith [hL0 x]⟩
    · have h1 := (hTz z hz).2
      rw [(hPd z).deriv] at h1
      have h2 : (2 * π * g z : ℂ) = ((2 * π : ℝ) : ℂ) * g z := by push_cast; ring
      rw [h2, ← Complex.real_smul, map_smul, smul_eq_mul] at h1
      have h3 : (2 * π : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_left h3
    · have := P.norm_iteratedFDeriv_comp_left (x := y) hgj.contDiffAt (n := j) le_rfl
      rw [hP, one_mul] at this
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact this.trans (hbound y)
  refine ⟨1, one_pos, 2 * (2 * π) ^ j * (2 * α * r) ^ j, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hRe := hpart Complex.reCLM Complex.reCLM_norm x hx0
  have hIm := hpart Complex.imCLM Complex.imCLM_norm x hx0
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hRe hIm
  have hpow : |x| ^ ((j : ℝ) * (1 - 1 / α)) = (|x| ^ (1 - 1 / α)) ^ j := by
    rw [mul_comm, Real.rpow_mul (abs_nonneg x), Real.rpow_natCast]
  calc ‖g x‖ ≤ |(g x).re| + |(g x).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (2 * π) ^ j * A * ((x + L x) - (x - L x)) ^ j +
        (2 * π) ^ j * A * ((x + L x) - (x - L x)) ^ j := add_le_add hRe hIm
    _ = 2 * (2 * π) ^ j * (2 * α * r) ^ j * A * |x| ^ ((j : ℝ) * (1 - 1 / α)) := by
      rw [hpow]; simp only [hL_def]; ring

/-- Rapid decay of `(-Δ)^{1/2} f` when `H f` vanishes on a set of positive lower
`G_α`-density (as in `TheoremUP.rapid_decay_fracLap_of_zeros_Gfun`). -/
lemma rapid_decay_fracLap_of_zeros {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (f : 𝓢(ℝ, ℂ))
    {M : Set ℝ} (hM' : 0 < lowerDensity (Gfun α) M) (hfM : ∀ x ∈ M, hilbertTransform f x = 0)
    (N : ℕ) : ∃ C : ℝ, ∀ x : ℝ, ‖fracLap (1 / 2) f x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  have hβ : 0 < 1 / α - 1 := by
    rw [one_div, sub_pos]; exact one_lt_inv₀ hα0 |>.2 hα1
  obtain ⟨j, hj⟩ := exists_nat_ge ((N : ℝ) / (1 / α - 1) + 1)
  have hjN : (j : ℝ) * (1 - 1 / α) ≤ -(N : ℝ) := by
    have h1 : (N : ℝ) / (1 / α - 1) ≤ j := by linarith
    rw [div_le_iff₀ hβ] at h1
    linarith
  obtain ⟨R, hR, C, hC⟩ := decay_fracLap_of_zeros hα0 hα1 f hM' hfM j
  set A := ∫ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ * |ξ| ^ ((j : ℝ) + 2 * (1 / 2))
  set R' := max R 1 with hR'
  have hcont : Continuous (fracLap (1 / 2) f) :=
    (contDiff_fracLap f (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) R').exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (max (C * A) 0 * 2 ^ N) (max B 0 * (1 + R') ^ N), fun x => ?_⟩
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hpow : (1 + ‖x‖) ^ (-(N : ℝ)) = 1 / (1 + ‖x‖) ^ N := by
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, one_div]
  rcases le_or_gt ‖x‖ R' with hx | hx
  · have hxB : ‖fracLap (1 / 2) f x‖ ≤ max B 0 :=
      (hB x (by simpa using hx)).trans (le_max_left _ _)
    calc ‖fracLap (1 / 2) f x‖ ≤ max B 0 := hxB
      _ = max B 0 * (1 + R') ^ N * (1 / (1 + R') ^ N) := by
          have h1R : 0 < 1 + R' := by have := le_max_right R 1; linarith
          rw [mul_one_div, mul_div_assoc, div_self (pow_ne_zero _ h1R.ne'), mul_one]
      _ ≤ max B 0 * (1 + R') ^ N * (1 / (1 + ‖x‖) ^ N) := by
          gcongr
      _ ≤ max (max (C * A) 0 * 2 ^ N) (max B 0 * (1 + R') ^ N) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
          rw [hpow]; gcongr; exact le_max_right _ _
  · have hx1 : 1 ≤ |x| := by rw [← Real.norm_eq_abs]; exact (le_max_right R 1).trans hx.le
    have hxR : R ≤ |x| := by rw [← Real.norm_eq_abs]; exact (le_max_left R 1).trans hx.le
    have hxpos : 0 < |x| := by linarith
    have h1 : |x| ^ ((j : ℝ) * (1 - 1 / α)) ≤ |x| ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hjN
    have h2 : |x| ^ (-(N : ℝ)) ≤ 2 ^ N * (1 / (1 + ‖x‖) ^ N) := by
      rw [Real.rpow_neg hxpos.le, Real.rpow_natCast, Real.norm_eq_abs, ← one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
      gcongr
      linarith
    calc ‖fracLap (1 / 2) f x‖ ≤ C * A * |x| ^ ((j : ℝ) * (1 - 1 / α)) := hC x hxR
      _ ≤ max (C * A) 0 * |x| ^ ((j : ℝ) * (1 - 1 / α)) := by
          gcongr; exact le_max_left _ _
      _ ≤ max (C * A) 0 * (2 ^ N * (1 / (1 + ‖x‖) ^ N)) := by
          gcongr; exact h1.trans h2
      _ = max (C * A) 0 * 2 ^ N * (1 + ‖x‖) ^ (-(N : ℝ)) := by rw [hpow]; ring
      _ ≤ max (max (C * A) 0 * 2 ^ N) (max B 0 * (1 + R') ^ N) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
          gcongr; exact le_max_left _ _

end Hilbert

-- The discreteness of `M` is not used: only its density enters, through the zeros of `H f`.
set_option linter.unusedVariables false in
/-- **Corollary 1.5 (i)** (`cor:HT`, item `item:1-HT`). Let `0 < α < 1` and `Λ, M ⊆ ℝ` discrete. If
there is `c > 0` with `D^-_{Φ_{1,c}}(Λ) > 0` and `D^-_{G_α}(M) > 0`, then `(Λ, M)` is a
`UP_{H}` for `𝒮(ℝ)`. -/
theorem corollary_1_5_i {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {Λ M : Set ℝ}
    (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M)
    (hdens : ∃ c : ℝ, 0 < c ∧ 0 < lowerDensity (Phi 1 c) Λ ∧ 0 < lowerDensity (Gfun α) M) :
    IsUniquenessPair (schwartzClass ℝ) hilbertTransform Λ M := by
  obtain ⟨c, hc, hΛ', hM'⟩ := hdens
  rintro _ ⟨f, rfl⟩ hfΛ hfM
  obtain ⟨C₁, hC₁⟩ := TheoremUP.exp_decay_of_zeros f hc hΛ hΛ' hfΛ
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hcont : Continuous (fracLap (1 / 2) f) := (contDiff_fracLap f hs0.le).continuous
  have hrap := Hilbert.rapid_decay_fracLap_of_zeros hα0 hα1 f hM' hfM
  exact eq_zero_of_exp_decay_of_smooth hs0 hs1 f (by positivity) hC₁
    (integrable_of_rapid_decay hcont hrap) (contDiff_fourier_of_rapid_decay hcont hrap)

end FLUP
