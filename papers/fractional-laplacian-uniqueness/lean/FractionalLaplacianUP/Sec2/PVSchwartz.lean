import FractionalLaplacianUP.Sec2.Silvestre

/-!
# The singular integral (2.4) on Schwartz functions

On `𝒮(ℝ^d)`, the Fourier definition (2.2) of `(-Δ)^s` and the principal-value formula (2.4) agree at
every point (the paper refers to [Landkof 1972] for this equivalence; it is proved here). Away from the
support of `f` this is `eq_2_4_off_support`.

Proof route. The substitutions `w = x + z` and `w = x - z` turn the truncated integral into
`½ ∫_{|z|>ε} (2f(x) - f(x+z) - f(x-z)) |z|^{-d-2s} dz`. The second difference is `O(|z|²)` and
bounded, so this integrand is integrable on all of `ℝ^d`, and dominated convergence gives the limit
as `ε → 0⁺`. On the Fourier side, the subordination formula
`|ξ|^{2s} = |Γ(-s)|⁻¹ ∫₀^∞ (1 - e^{-t|ξ|²}) t^{-1-s} dt`, Fourier inversion and the heat kernel
(the tools of `KernelRep`) express `(-Δ)^s f(x)` as `c_{d,s}` times the same symmetrized integral.
-/

open MeasureTheory Filter Topology Set Module
open scoped FourierTransform SchwartzMap

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace PVSchwartz

open scoped Real NNReal RealInnerProductSpace

omit [MeasurableSpace V] [BorelSpace V] in
/-- `(d - 1 : ℕ)`, cast to `ℝ`, is `d - 1` in positive dimension. -/
lemma cast_finrank_sub_one [Nontrivial V] :
    ((finrank ℝ V - 1 : ℕ) : ℝ) = (finrank ℝ V : ℝ) - 1 := by
  have h : 1 ≤ finrank ℝ V := Module.finrank_pos
  rw [Nat.cast_sub h, Nat.cast_one]

/-- `|z|^a` is integrable on the unit ball when `a > -d`. -/
lemma integrableOn_norm_rpow_ball [Nontrivial V] {a : ℝ} (ha : -(finrank ℝ V : ℝ) < a) :
    IntegrableOn (fun z : V => ‖z‖ ^ a) (Metric.ball (0 : V) 1) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure V) (f := fun r : ℝ => r ^ a)]
  have h1 : IntegrableOn (fun y : ℝ => y ^ ((finrank ℝ V : ℝ) - 1 + a)) (Ioo 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : (-1 : ℝ) < (finrank ℝ V : ℝ) - 1 + a)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 this
  refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy0 : 0 < y := hy.1
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast, cast_finrank_sub_one, ← Real.rpow_add hy0]

/-- `|z|^{-q}` is integrable on `{|z| > ε}` when `q > d` and `ε > 0`. -/
lemma integrableOn_norm_rpow_far [Nontrivial V] {q ε : ℝ} (hq : (finrank ℝ V : ℝ) < q)
    (hε : 0 < ε) : IntegrableOn (fun z : V => ‖z‖ ^ (-q)) {z : V | ε < ‖z‖} := by
  have hmeas : MeasurableSet {z : V | ε < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  rw [← integrable_indicator_iff hmeas]
  have heq : ({z : V | ε < ‖z‖}.indicator fun z : V => ‖z‖ ^ (-q)) =
      fun z : V => (Ioi ε).indicator (fun r : ℝ => r ^ (-q)) ‖z‖ := by
    ext z
    simp [Set.indicator_apply]
  rw [heq, integrable_fun_norm_addHaar (volume : Measure V)]
  have h1 : IntegrableOn (fun y : ℝ => y ^ ((finrank ℝ V : ℝ) - 1 + -q)) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hε
  have h2 : IntegrableOn ((Ioi ε).indicator fun y : ℝ => y ^ ((finrank ℝ V : ℝ) - 1 + -q))
      (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 h1).integrableOn
  refine h2.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy0 : 0 < y := hy
  simp only [smul_eq_mul, Set.indicator_apply, mem_Ioi]
  split_ifs with h
  · rw [← Real.rpow_natCast, cast_finrank_sub_one, ← Real.rpow_add hy0]
  · simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Schwartz function with values in any real normed space is Lipschitz. -/
lemma lipschitz_schwartz' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(V, F)) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨C, -, hC⟩ := f.decay 0 1
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le f.differentiable fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one]
  have h := hC x
  rw [pow_zero, one_mul] at h
  exact h.trans (Real.le_coe_toNNReal _)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Schwartz function is bounded. -/
lemma schwartz_bounded (f : 𝓢(V, ℂ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖f y‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := f.decay 0 0
  refine ⟨C, hC0.le, fun y => ?_⟩
  have h := hC y
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The second difference of a Schwartz function is `O(|z|²)`. -/
lemma secondDiff_le_sq (f : 𝓢(V, ℂ)) (x : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : V, ‖2 * f x - f (x + z) - f (x - z)‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨K, hK⟩ := lipschitz_schwartz' (SchwartzMap.fderivCLM ℝ V ℂ f)
  have hK' : ∀ a b : V, ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ K * ‖a - b‖ := by
    intro a b
    have := hK.dist_le_mul a b
    simpa [dist_eq_norm] using this
  refine ⟨2 * K, by positivity, fun z => ?_⟩
  set ψ : V → ℂ := fun y => f (x + y) + f (x - y) with hψ
  have hder : ∀ y : V, HasFDerivAt ψ (fderiv ℝ f (x + y) - fderiv ℝ f (x - y)) y := by
    intro y
    have h1 := (f.hasFDerivAt (x + y)).comp y ((hasFDerivAt_id y).const_add x)
    have h2 := (f.hasFDerivAt (x - y)).comp y ((hasFDerivAt_id y).const_sub x)
    convert h1.add h2 using 1
    · rfl
    · ext v
      simp [sub_eq_add_neg]
  have hbound : ∀ y ∈ Metric.closedBall (0 : V) ‖z‖,
      ‖fderiv ℝ f (x + y) - fderiv ℝ f (x - y)‖ ≤ 2 * K * ‖z‖ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    calc ‖fderiv ℝ f (x + y) - fderiv ℝ f (x - y)‖ ≤ K * ‖(x + y) - (x - y)‖ := hK' _ _
      _ = K * ‖y + y‖ := by congr 2; abel
      _ ≤ K * (‖y‖ + ‖y‖) := by gcongr; exact norm_add_le _ _
      _ ≤ K * (‖z‖ + ‖z‖) := by gcongr
      _ = 2 * K * ‖z‖ := by ring
  have hmv := (convex_closedBall (0 : V) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hder y).hasFDerivWithinAt) hbound (Metric.mem_closedBall_self (norm_nonneg z))
    (by simp : z ∈ Metric.closedBall (0 : V) ‖z‖)
  have heq : 2 * f x - f (x + z) - f (x - z) = -(ψ z - ψ 0) := by
    simp only [hψ, add_zero, sub_zero]
    ring
  rw [heq, norm_neg]
  calc ‖ψ z - ψ 0‖ ≤ 2 * K * ‖z‖ * ‖z - 0‖ := hmv
    _ = 2 * K * ‖z‖ ^ 2 := by rw [sub_zero]; ring

/-- The symmetrized integrand `(2f(x) - f(x+z) - f(x-z)) / |z|^p`. -/
def symmKernel (p : ℝ) (f : V → ℂ) (x z : V) : ℂ :=
  (2 * f x - f (x + z) - f (x - z)) / ((‖z‖ ^ p : ℝ) : ℂ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The symmetrized integrand vanishes at `z = 0`. -/
lemma symmKernel_zero (p : ℝ) (f : V → ℂ) (x : V) : symmKernel p f x 0 = 0 := by
  simp only [symmKernel, add_zero, sub_zero]
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|a / |z|^p| ≤ B |z|^{-p}` when `|a| ≤ B` and `z ≠ 0`. -/
lemma norm_div_rpow_le {a : ℂ} {z : V} {p B : ℝ} (hz : z ≠ 0) (ha : ‖a‖ ≤ B) :
    ‖a / ((‖z‖ ^ p : ℝ) : ℂ)‖ ≤ B * ‖z‖ ^ (-p) := by
  have hpos : 0 < ‖z‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hz) p
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    Real.rpow_neg (norm_nonneg z), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ha hpos.le

/-- For `d < p < d + 2` the symmetrized integrand is integrable on the whole space. -/
lemma integrable_symmKernel [Nontrivial V] (f : 𝓢(V, ℂ)) (x : V) {p : ℝ}
    (hp1 : (finrank ℝ V : ℝ) < p) (hp2 : p < (finrank ℝ V : ℝ) + 2) :
    Integrable (symmKernel p f x) := by
  obtain ⟨C, hC0, hC⟩ := secondDiff_le_sq f x
  obtain ⟨M, hM0, hM⟩ := schwartz_bounded f
  have hmeas : AEStronglyMeasurable (symmKernel p f x) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold symmKernel
    refine Measurable.div ?_ (Complex.measurable_ofReal.comp (by fun_prop))
    exact (by fun_prop : Continuous fun z => 2 * f x - f (x + z) - f (x - z)).measurable
  have hnear : IntegrableOn (symmKernel p f x) (Metric.ball (0 : V) 1) := by
    refine ((integrableOn_norm_rpow_ball (V := V) (a := 2 - p) (by linarith)).const_mul C).mono'
      hmeas.restrict (Eventually.of_forall fun z => ?_)
    by_cases hz : z = 0
    · subst hz
      rw [symmKernel_zero, norm_zero]
      positivity
    · calc ‖symmKernel p f x z‖ ≤ (C * ‖z‖ ^ 2) * ‖z‖ ^ (-p) := norm_div_rpow_le hz (hC z)
        _ = C * ‖z‖ ^ (2 - p) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.2 hz)]
          norm_num [sub_eq_add_neg]
  have hfar : IntegrableOn (symmKernel p f x) {z : V | 1 / 2 < ‖z‖} := by
    refine ((integrableOn_norm_rpow_far (V := V) hp1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (4 * M)).mono' hmeas.restrict ?_
    refine (ae_restrict_iff' (measurableSet_lt measurable_const measurable_norm)).2
      (Eventually.of_forall fun z hz => ?_)
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp only [mem_ofPred_eq, norm_zero] at hz
      linarith
    refine norm_div_rpow_le hz0 ?_
    have h1 := norm_sub_le (2 * f x - f (x + z)) (f (x - z))
    have h2 := norm_sub_le (2 * f x) (f (x + z))
    have h3 : ‖(2 : ℂ) * f x‖ = 2 * ‖f x‖ := by rw [norm_mul]; norm_num
    linarith [hM x, hM (x + z), hM (x - z)]
  have hcover : (univ : Set V) ⊆ Metric.ball 0 1 ∪ {z : V | 1 / 2 < ‖z‖} := by
    intro z _
    by_cases h : ‖z‖ < 1
    · left
      simpa using h
    · right
      simp only [mem_ofPred_eq]
      linarith [not_lt.1 h]
  exact integrableOn_univ.1 ((hnear.union hfar).mono_set hcover)

/-- Symmetrization of the truncated integral: substituting `w = x + z` and `w = x - z`,
`∫_{|x-w|>ε} (f(x) - f(w)) |x-w|^{-p} dw = ½ ∫_{|z|>ε} (2f(x) - f(x+z) - f(x-z)) |z|^{-p} dz`. -/
lemma trunc_symm [Nontrivial V] (f : 𝓢(V, ℂ)) (x : V) {p ε : ℝ}
    (hp : (finrank ℝ V : ℝ) < p) (hε : 0 < ε) :
    ∫ w in {w : V | ε < ‖x - w‖}, (f x - f w) / ((‖x - w‖ ^ p : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∫ z in {z : V | ε < ‖z‖}, symmKernel p f x z := by
  obtain ⟨M, hM0, hM⟩ := schwartz_bounded f
  have hS : MeasurableSet {w : V | ε < ‖x - w‖} := measurableSet_lt measurable_const (by fun_prop)
  have hT : MeasurableSet {z : V | ε < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have e1 : ∫ w in {w : V | ε < ‖x - w‖}, (f x - f w) / ((‖x - w‖ ^ p : ℝ) : ℂ) =
      ∫ z in {z : V | ε < ‖z‖}, (f x - f (x + z)) / ((‖z‖ ^ p : ℝ) : ℂ) := by
    rw [← integral_indicator hS, ← integral_indicator hT,
      ← integral_add_left_eq_self _ x]
    congr 1
    ext z
    simp [Set.indicator_apply]
  have e2 : ∫ w in {w : V | ε < ‖x - w‖}, (f x - f w) / ((‖x - w‖ ^ p : ℝ) : ℂ) =
      ∫ z in {z : V | ε < ‖z‖}, (f x - f (x - z)) / ((‖z‖ ^ p : ℝ) : ℂ) := by
    rw [← integral_indicator hS, ← integral_indicator hT,
      ← integral_sub_left_eq_self _ volume x]
    congr 1
    ext z
    simp [Set.indicator_apply]
  have hfarI := integrableOn_norm_rpow_far (V := V) hp hε
  have hne : ∀ z ∈ {z : V | ε < ‖z‖}, z ≠ 0 := by
    intro z hz h0
    rw [h0] at hz
    simp only [mem_ofPred_eq, norm_zero] at hz
    linarith
  have i1 : IntegrableOn (fun z => (f x - f (x + z)) / ((‖z‖ ^ p : ℝ) : ℂ))
      {z : V | ε < ‖z‖} := by
    refine (hfarI.const_mul (2 * M)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.div ?_ (Complex.measurable_ofReal.comp (by fun_prop))
      exact (by fun_prop : Continuous fun z => f x - f (x + z)).measurable
    · refine (ae_restrict_iff' hT).2 (Eventually.of_forall fun z hz => ?_)
      refine norm_div_rpow_le (hne z hz) ?_
      linarith [norm_sub_le (f x) (f (x + z)), hM x, hM (x + z)]
  have i2 : IntegrableOn (fun z => (f x - f (x - z)) / ((‖z‖ ^ p : ℝ) : ℂ))
      {z : V | ε < ‖z‖} := by
    refine (hfarI.const_mul (2 * M)).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.div ?_ (Complex.measurable_ofReal.comp (by fun_prop))
      exact (by fun_prop : Continuous fun z => f x - f (x - z)).measurable
    · refine (ae_restrict_iff' hT).2 (Eventually.of_forall fun z hz => ?_)
      refine norm_div_rpow_le (hne z hz) ?_
      linarith [norm_sub_le (f x) (f (x - z)), hM x, hM (x - z)]
  calc ∫ w in {w : V | ε < ‖x - w‖}, (f x - f w) / ((‖x - w‖ ^ p : ℝ) : ℂ)
      = (1 / 2 : ℂ) * ((∫ z in {z : V | ε < ‖z‖}, (f x - f (x + z)) / ((‖z‖ ^ p : ℝ) : ℂ)) +
          ∫ z in {z : V | ε < ‖z‖}, (f x - f (x - z)) / ((‖z‖ ^ p : ℝ) : ℂ)) := by
        rw [← e1, ← e2]
        ring
    _ = (1 / 2 : ℂ) * ∫ z in {z : V | ε < ‖z‖}, ((f x - f (x + z)) / ((‖z‖ ^ p : ℝ) : ℂ) +
          (f x - f (x - z)) / ((‖z‖ ^ p : ℝ) : ℂ)) := by
        rw [integral_add i1 i2]
    _ = (1 / 2 : ℂ) * ∫ z in {z : V | ε < ‖z‖}, symmKernel p f x z := by
        congr 2
        ext z
        simp only [symmKernel]
        ring

/-- Dominated convergence: `∫_{|z|>ε} g → ∫ g` as `ε → 0⁺` for integrable `g` with `g(0) = 0`. -/
lemma tendsto_setIntegral_far {g : V → ℂ} (hg : Integrable g) (hg0 : g 0 = 0) :
    Tendsto (fun ε : ℝ => ∫ z in {z : V | ε < ‖z‖}, g z) (𝓝[>] 0) (𝓝 (∫ z, g z)) := by
  have hT : ∀ ε : ℝ, MeasurableSet {z : V | ε < ‖z‖} := fun ε =>
    measurableSet_lt measurable_const measurable_norm
  have heq : (fun ε : ℝ => ∫ z in {z : V | ε < ‖z‖}, g z) =
      fun ε : ℝ => ∫ z, {z : V | ε < ‖z‖}.indicator g z := by
    ext ε
    rw [integral_indicator (hT ε)]
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
    (Eventually.of_forall fun ε => hg.aestronglyMeasurable.indicator (hT ε))
    (Eventually.of_forall fun ε => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _)
    hg.norm (Eventually.of_forall fun z => ?_)
  by_cases hz : z = 0
  · subst hz
    simp [Set.indicator_apply, hg0]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε
    simp [hε]

/-- The Gaussian `G_t(z) = (π/t)^{d/2} e^{-π²|z|²/t}` has integral one. -/
lemma integral_gaussKernel {t : ℝ} (ht : 0 < t) :
    ∫ z : V, (π / t) ^ ((finrank ℝ V : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t)) = 1 := by
  have hb : 0 < π ^ 2 / t := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) hb
  have heq : ∀ z : V, Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t)) = Real.exp (-(π ^ 2 / t) * ‖z‖ ^ 2) := by
    intro z
    congr 1
    ring
  simp_rw [heq]
  rw [integral_const_mul, h, ← Real.mul_rpow (by positivity) (by positivity)]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have : π / t * (π / (π ^ 2 / t)) = 1 := by
    field_simp
  rw [this, Real.one_rpow]

/-- Averaging against an even probability density `G`:
`f(x) - ∫ G(x - y) f(y) dy = ½ ∫ G(z) (2f(x) - f(x+z) - f(x-z)) dz`. -/
lemma symm_average {G : V → ℝ} (hGi : Integrable G) (hG1 : ∫ z, G z = 1) (hGc : Continuous G)
    (hGeven : ∀ z, G (-z) = G z) (f : 𝓢(V, ℂ)) (x : V) :
    f x - ∫ y : V, (G (x - y) : ℂ) * f y =
      (1 / 2 : ℂ) * ∫ z : V, (G z : ℂ) * (2 * f x - f (x + z) - f (x - z)) := by
  obtain ⟨M, hM0, hM⟩ := schwartz_bounded f
  have hint : ∀ φ : V → ℂ, Continuous φ → (∀ z, ‖φ z‖ ≤ M) →
      Integrable (fun z => (G z : ℂ) * φ z) := by
    intro φ hφ hφM
    refine (hGi.norm.mul_const M).mono'
      ((Complex.continuous_ofReal.comp hGc).mul hφ).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hφM z) (norm_nonneg _)
  have i0 := hint (fun _ => f x) continuous_const (fun _ => hM x)
  have i1 := hint (fun z => f (x + z)) (by fun_prop) (fun z => hM _)
  have i2 := hint (fun z => f (x - z)) (by fun_prop) (fun z => hM _)
  have e0 : ∫ z, (G z : ℂ) * f x = f x := by
    rw [integral_mul_const, integral_complex_ofReal, hG1]
    simp
  have e1 : ∫ y, (G (x - y) : ℂ) * f y = ∫ z, (G z : ℂ) * f (x + z) := by
    rw [← integral_add_left_eq_self (fun y => (G (x - y) : ℂ) * f y) x]
    congr 1
    ext z
    simp only [sub_add_cancel_left, hGeven]
  have e2 : ∫ y, (G (x - y) : ℂ) * f y = ∫ z, (G z : ℂ) * f (x - z) := by
    rw [← integral_sub_left_eq_self (fun y => (G (x - y) : ℂ) * f y) volume x]
    congr 1
    ext z
    simp only [sub_sub_cancel]
  have i01 : Integrable (fun z => 2 * ((G z : ℂ) * f x) - (G z : ℂ) * f (x + z)) :=
    (i0.const_mul 2).sub i1
  have e3 : ∫ z, (G z : ℂ) * (2 * f x - f (x + z) - f (x - z)) =
      2 * (∫ z, (G z : ℂ) * f x) - (∫ z, (G z : ℂ) * f (x + z)) -
        ∫ z, (G z : ℂ) * f (x - z) := by
    have h : ∀ z, (G z : ℂ) * (2 * f x - f (x + z) - f (x - z)) =
        2 * ((G z : ℂ) * f x) - (G z : ℂ) * f (x + z) - (G z : ℂ) * f (x - z) := fun z => by ring
    simp_rw [h]
    rw [integral_sub i01 i2, integral_sub (i0.const_mul 2) i1, integral_const_mul]
  rw [e3, e0, ← e1, ← e2]
  ring

/-- For fixed `t > 0`: the `ξ`-integral of `t^{-1-s}(1 - e^{-t|ξ|²}) e^{2πi⟨x,ξ⟩} 𝓕 f(ξ)` equals
`½ ∫ t^{-1-s} G_t(z) (2f(x) - f(x+z) - f(x-z)) dz`. -/
lemma step_t (f : 𝓢(V, ℂ)) (x : V) {s t : ℝ} (ht : 0 < t) :
    ∫ ξ : V, ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) =
      (1 / 2 : ℂ) * ∫ z : V, ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t))) : ℝ) : ℂ) * (2 * f x - f (x + z) - f (x - z)) := by
  have hw_int := KernelRep.w_integrable f x
  have hGw_int : Integrable (fun ξ : V =>
      ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ)) := by
    refine hw_int.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (KernelRep.w_continuous f x)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-(t * ‖ξ‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      calc _ ≤ 1 * ‖𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ‖ := by gcongr
        _ = _ := one_mul _
  have hinv : ∫ ξ : V, 𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ = f x := by
    have h := f.continuous.fourierInv_fourier_eq f.integrable (KernelRep.fourier_integrable f)
    rw [← Real.fourierInv_eq, h]
  have hGc : Continuous fun z : V =>
      (π / t) ^ ((finrank ℝ V : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t)) := by
    fun_prop
  have hGi : Integrable fun z : V =>
      (π / t) ^ ((finrank ℝ V : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t)) :=
    Integrable.of_integral_ne_zero (by rw [integral_gaussKernel ht]; exact one_ne_zero)
  have hsym := symm_average hGi (integral_gaussKernel ht) hGc (fun z => by simp only [norm_neg]) f x
  calc _ = ∫ ξ : V, ((t ^ (-1 - s) : ℝ) : ℂ) * ((𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) -
        ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ)) := by
        congr 1
        ext ξ
        push_cast
        ring
    _ = ((t ^ (-1 - s) : ℝ) : ℂ) * ((∫ ξ : V, 𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) -
        ∫ ξ : V, ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ)) := by
        rw [integral_const_mul, integral_sub hw_int hGw_int]
    _ = ((t ^ (-1 - s) : ℝ) : ℂ) * (f x - ∫ y : V, (((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t)) : ℝ) : ℂ) * f y) := by
        rw [hinv, KernelRep.gauss_mul f x ht]
    _ = ((t ^ (-1 - s) : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∫ z : V, (((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t)) : ℝ) : ℂ) * (2 * f x - f (x + z) - f (x - z))) := by
        rw [hsym]
    _ = _ := by
        rw [mul_left_comm, ← integral_const_mul]
        congr 2
        ext z
        push_cast
        ring

/-- Integrability for the exchange of the `t`- and `z`-integrals. -/
lemma fubini_symm_int [Nontrivial V] (f : 𝓢(V, ℂ)) (x : V) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    Integrable (Function.uncurry fun (t : ℝ) (z : V) =>
      ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t))) : ℝ) : ℂ) * (2 * f x - f (x + z) - f (x - z)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure V)) := by
  have hDc : Continuous (fun z : V => 2 * f x - f (x + z) - f (x - z)) := by fun_prop
  have hD0 : 2 * f x - f (x + 0) - f (x - 0) = 0 := by
    simp only [add_zero, sub_zero]
    ring
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (z : V) =>
      ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t))) : ℝ) : ℂ) * (2 * f x - f (x + z) - f (x - z)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure V)) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (Complex.measurable_ofReal.comp ?_).mul (hDc.measurable.comp measurable_snd)
    fun_prop
  rw [integrable_prod_iff' hmeas]
  refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
  · by_cases hz : z = 0
    · subst hz
      simp only [Function.uncurry_apply_pair, hD0, mul_zero]
      exact integrable_zero _ _ _
    · simp only [Function.uncurry_apply_pair]
      exact KernelRep.integrable_ofReal_mul_const
        (KernelRep.kernel_integral (finrank ℝ V) hs0 (norm_pos_iff.2 hz)).1 _
  · have heq : ∀ z : V, ∫ t in Ioi (0 : ℝ), ‖((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t))) : ℝ) : ℂ) * (2 * f x - f (x + z) - f (x - z))‖ =
        π ^ (-2 * s - (finrank ℝ V : ℝ) / 2) * Real.Gamma ((finrank ℝ V : ℝ) / 2 + s) *
          ‖symmKernel ((finrank ℝ V : ℝ) + 2 * s) f x z‖ := by
      intro z
      by_cases hz : z = 0
      · subst hz
        have hD0' : 2 * f x - f x - f x = 0 := by ring
        simp [hD0', symmKernel_zero]
      have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t =>
        (t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
          Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t)))) * ‖2 * f x - f (x + z) - f (x - z)‖) ?_]
      · rw [integral_mul_const, (KernelRep.kernel_integral (finrank ℝ V) hs0 hr).2, symmKernel,
          norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _),
          Real.rpow_neg hr.le]
        ring
      · intro t ht
        have ht' : (0 : ℝ) < t := ht
        have h0 : 0 ≤ t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
            Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t))) := by positivity
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    refine Integrable.congr ((integrable_symmKernel f x (by linarith) (by linarith)).norm.const_mul
      (π ^ (-2 * s - (finrank ℝ V : ℝ) / 2) * Real.Gamma ((finrank ℝ V : ℝ) / 2 + s)))
      (Eventually.of_forall fun z => (heq z).symm)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The `t`-integral of `t^{-1-s} G_t(z)` against the second difference (`kernel_integral`). -/
lemma kernel_t_integral (f : 𝓢(V, ℂ)) (x : V) {s : ℝ} (hs0 : 0 < s) (z : V) :
    ∫ t in Ioi (0 : ℝ), ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t))) : ℝ) : ℂ) * (2 * f x - f (x + z) - f (x - z)) =
      ((π ^ (-2 * s - (finrank ℝ V : ℝ) / 2) * Real.Gamma ((finrank ℝ V : ℝ) / 2 + s) : ℝ) : ℂ) *
        symmKernel ((finrank ℝ V : ℝ) + 2 * s) f x z := by
  by_cases hz : z = 0
  · subst hz
    have hD0 : 2 * f x - f x - f x = 0 := by ring
    simp [hD0, symmKernel_zero]
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [integral_mul_const, integral_complex_ofReal,
    (KernelRep.kernel_integral (finrank ℝ V) hs0 hr).2, Real.rpow_neg (norm_nonneg _), symmKernel]
  push_cast
  ring

/-- The Fourier-defined `(-Δ)^s f(x)` equals
`c_{d,s} · ½ ∫ (2f(x) - f(x+z) - f(x-z)) |z|^{-d-2s} dz`, through subordination and the heat
kernel. -/
lemma fracLap_eq_symm [Nontrivial V] (f : 𝓢(V, ℂ)) (x : V) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    fracLap s f x = (kernelConst (finrank ℝ V) s : ℂ) *
      ((1 / 2 : ℂ) * ∫ z : V, symmKernel ((finrank ℝ V : ℝ) + 2 * s) f x z) := by
  have h1 : fracLap s f x = ∫ ξ : V, (((Real.Gamma (1 - s) / s)⁻¹ : ℝ) : ℂ) *
      ∫ t in Ioi (0 : ℝ),
        ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) := by
    rw [fracLap, Real.fourierInv_eq]
    congr 1
    ext ξ
    rw [integral_mul_const, integral_complex_ofReal, (KernelRep.subord hs0 hs1 (sq_nonneg ‖ξ‖)).2,
      KernelRep.pow_two_rpow, Circle.smul_def, Circle.smul_def]
    simp only [smul_eq_mul]
    have hG0 : (Real.Gamma (1 - s) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hs0' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    push_cast
    field_simp
  have h2 := integral_integral_swap (KernelRep.fubini1_int f x hs0 hs1)
  have h3 : ∫ t in Ioi (0 : ℝ), ∫ ξ : V,
        ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) =
      ∫ t in Ioi (0 : ℝ), (1 / 2 : ℂ) * ∫ z : V, ((t ^ (-1 - s) * ((π / t) ^
        ((finrank ℝ V : ℝ) / 2) * Real.exp (-(π ^ 2 * ‖z‖ ^ 2 / t))) : ℝ) : ℂ) *
          (2 * f x - f (x + z) - f (x - z)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => step_t f x ht)
  have h4 := integral_integral_swap (fubini_symm_int f x hs0 hs1)
  rw [h1, integral_const_mul, h2, h3, integral_const_mul, h4,
    integral_congr_ae (Eventually.of_forall (kernel_t_integral f x hs0)), integral_const_mul,
    kernelConst, KernelRep.abs_Gamma_neg hs0 hs1]
  push_cast
  ring

end PVSchwartz

/-- **(2.2) ⇔ (2.4) on `𝒮(ℝ^d)`**: for `f ∈ 𝒮(ℝ^d)` and `0 < s < 1`, the principal value (2.4) exists
at every point and equals the Fourier-defined `(-Δ)^s f`. -/
theorem eq_2_4_schwartz [Nontrivial V] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : 𝓢(V, ℂ)) (x : V) :
    HasFracLapPV s (⇑f) x (fracLap s (⇑f) x) := by
  have hp1 : (finrank ℝ V : ℝ) < (finrank ℝ V : ℝ) + 2 * s := by linarith
  have hp2 : (finrank ℝ V : ℝ) + 2 * s < (finrank ℝ V : ℝ) + 2 := by linarith
  -- the symmetrized truncated integrals converge (dominated convergence)
  have hlim := PVSchwartz.tendsto_setIntegral_far
    (PVSchwartz.integrable_symmKernel f x hp1 hp2) (PVSchwartz.symmKernel_zero _ _ x)
  -- for `ε > 0` the truncated integral is the symmetrized one
  have hev : (fun ε : ℝ => (kernelConst (finrank ℝ V) s : ℂ) * ((1 / 2 : ℂ) *
      ∫ z in {z : V | ε < ‖z‖}, PVSchwartz.symmKernel ((finrank ℝ V : ℝ) + 2 * s) f x z)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => (kernelConst (finrank ℝ V) s : ℂ) * fracLapTrunc s ε f x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [fracLapTrunc, PVSchwartz.trunc_symm f x hp1 hε]
  unfold HasFracLapPV
  -- the limit is the Fourier-defined `(-Δ)^s f(x)`
  rw [PVSchwartz.fracLap_eq_symm f x hs0 hs1]
  exact ((hlim.const_mul (1 / 2 : ℂ)).const_mul _).congr' hev

/-- On `𝒮(ℝ^d)`, `fracLapPV` and `fracLap` coincide. -/
theorem fracLapPV_eq_fracLap [Nontrivial V] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : 𝓢(V, ℂ)) :
    fracLapPV s (⇑f) = fracLap s (⇑f) := by
  funext x
  unfold fracLapPV
  exact (eq_2_4_schwartz hs0 hs1 f x).limUnder_eq

end FLUP
