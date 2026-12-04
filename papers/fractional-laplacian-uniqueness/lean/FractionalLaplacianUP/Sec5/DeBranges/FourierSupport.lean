import FractionalLaplacianUP.Sec5.DeBranges.Defs

/-!
# Fourier support on a half-line

Two facts used at the end of the proof of Theorem 1.4 to show `supp ĥ ⊆ ℝ₊`:

* `fourier_mul_eq_zero_of_lt`: if `a ∈ 𝒮(ℝ)` has `â = 0` on `(-∞, A)` and `b ∈ L²(ℝ)` has `b̂ = 0`
  almost everywhere on `(-∞, 0)` (`b̂` the `L²` Fourier transform), then `(ab)^ = 0` on `(-∞, A)`;
  indeed `(ab)^ = â * b̂` (by Plancherel).
* `boundary_of_paleyWiener`: if `F(z) = ∫₀^∞ u(t) e^{2πitz} dt` on `ℂ₊` with `u ∈ L²(0, ∞)`, and `F`
  is continuous up to the real line, then the boundary function `x ↦ F(x)` is in `L²(ℝ)` and its
  `L²` Fourier transform is `u`.
-/

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform SchwartzMap Real

noncomputable section

namespace FLUP

namespace DeBranges

namespace FourierSupport

/-! ### Auxiliary results

The `L²` Fourier transform is paired with Schwartz functions through tempered distributions. On
`L¹ ∩ L²`, the inverse `L²` Fourier transform agrees with the inverse Fourier integral. For `y > 0`,
the damped function `t ↦ u(t) e^{-2πty}` lies in `L¹ ∩ L²`, its inverse Fourier integral is
`x ↦ F(x + iy)`, and it converges to `u` in `L²` as `y → 0⁺`.
-/

open scoped ENNReal

/-- For `f ∈ L²(ℝ)` and `φ ∈ 𝒮(ℝ)`, `∫ φ · 𝓕f = ∫ 𝓕φ · f`, where `𝓕f` is the `L²` Fourier
transform. -/
theorem integral_smul_fourier_Lp (f : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, φ x • ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x =
      ∫ x, (𝓕 φ) x • (f : ℝ → ℂ) x := by
  have := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at this
  exact this.symm

/-- For `f ∈ L²(ℝ)` and `φ ∈ 𝒮(ℝ)`, `∫ φ · 𝓕⁻f = ∫ 𝓕⁻φ · f`, where `𝓕⁻f` is the inverse `L²`
Fourier transform. -/
theorem integral_smul_fourierInv_Lp (f : Lp ℂ 2 (volume : Measure ℝ)) (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, φ x • ((𝓕⁻ f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x =
      ∫ x, (𝓕⁻ φ) x • (f : ℝ → ℂ) x := by
  have := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ) (Lp.fourierInv_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at this
  exact this.symm

/-- The modulation `x ↦ e^{-2πixξ}` has temperate growth. -/
theorem hasTemperateGrowth_modulation (ξ : ℝ) :
    (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * I)).HasTemperateGrowth := by
  have h : (fun x : ℝ => -2 * π * x * ξ).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp h

/-- The multiplication formula `∫ 𝓕⁻f · g = ∫ f · 𝓕⁻g` for integrable `f` and `g`. -/
theorem integral_fourierInv_smul_eq {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕⁻ f x • g x = ∫ x, f x • 𝓕⁻ g x := by
  have hL : (-innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = -innerₗ ℝ := by
    ext
    simp
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (L := -innerₗ ℝ)
    Real.continuous_fourierChar (by fun_prop) hf hg
  rw [hL] at this
  exact this

/-- The inverse Fourier integral of an integrable function is continuous. -/
theorem continuous_fourierInv_of_integrable {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have h1 : MemLp g 1 := memLp_one_iff_integrable.mpr hg
  rw [← Real.Lp.fourierTransformInv_toLp h1]
  exact (Real.Lp.fourierTransformInv h1.toLp).continuous

/-- For `g ∈ L¹(ℝ) ∩ L²(ℝ)`, the inverse `L²` Fourier transform of `g` agrees almost everywhere with
the inverse Fourier integral of `g`. -/
theorem fourierInv_toLp_ae_eq {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  -- Both sides are locally integrable and have the same integral against every test function.
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (continuous_fourierInv_of_integrable hg1).locallyIntegrable
  · intro φ hφ hφc
    have hΦ1 : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
    have hΦ2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
    -- The test function `φ`, seen as a complex-valued Schwartz function.
    set Φ : 𝓢(ℝ, ℂ) := hΦ1.toSchwartzMap hΦ2
    have e1 : ∀ x, Φ x = (φ x : ℂ) := fun x => rfl
    have key := integral_smul_fourierInv_Lp (hg2.toLp g) Φ
    have s1 : ∫ x, φ x • ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
        = ∫ x, Φ x • ((𝓕⁻ (hg2.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x := by
      simp only [e1, Complex.coe_smul]
    have s3 : ∫ x, (𝓕⁻ Φ) x • ((hg2.toLp g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
        = ∫ x, 𝓕⁻ (⇑Φ) x • g x := by
      rw [SchwartzMap.fourierInv_coe]
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx]
    have s4 : ∫ x, 𝓕⁻ (⇑Φ) x • g x = ∫ x, Φ x • 𝓕⁻ g x :=
      integral_fourierInv_smul_eq Φ.integrable hg1
    have s5 : ∫ x, Φ x • 𝓕⁻ g x = ∫ x, φ x • 𝓕⁻ g x := by
      simp only [e1, Complex.coe_smul]
    rw [s1, key, s3, s4, s5]

/-- For `r ≤ 0`, `‖e^r - 1‖ ≤ 1`. -/
theorem norm_exp_sub_one_le {r : ℝ} (hr : r ≤ 0) : ‖Complex.exp (r : ℂ) - 1‖ ≤ 1 := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor
  · linarith [Real.exp_pos r]
  · linarith [Real.exp_le_one_iff.mpr hr]

/-- If `u ∈ L²(ℝ)` vanishes on `(-∞, 0)` and `y ≥ 0`, then `t ↦ u(t) e^{-2πty}` is in `L²(ℝ)`. -/
theorem memLp_damped {u : ℝ → ℂ} (hu : MemLp u 2) (hu0 : ∀ t : ℝ, t < 0 → u t = 0) {y : ℝ}
    (hy : 0 ≤ y) : MemLp (fun t : ℝ => u t * Complex.exp (↑(-2 * π * t * y))) 2 := by
  refine hu.of_le (hu.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (ae_of_all _ fun t => ?_)
  rcases lt_or_ge t 0 with ht | ht
  · simp [hu0 t ht]
  · rw [norm_mul, Complex.norm_exp_ofReal]
    apply mul_le_of_le_one_right (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ t * y := mul_nonneg ht hy
    nlinarith [Real.pi_pos]

/-- If `u ∈ L²(ℝ)` vanishes on `(-∞, 0)` and `y > 0`, then `t ↦ u(t) e^{-2πty}` is integrable:
it is the product of `u` and of `t ↦ 1_{t ≥ 0} e^{-2πty}`, both in `L²(ℝ)`. -/
theorem integrable_damped {u : ℝ → ℂ} (hu : MemLp u 2) (hu0 : ∀ t : ℝ, t < 0 → u t = 0) {y : ℝ}
    (hy : 0 < y) : Integrable (fun t : ℝ => u t * Complex.exp (↑(-2 * π * t * y))) := by
  set e : ℝ → ℂ := (Ici (0 : ℝ)).indicator (fun t => Complex.exp (↑(-2 * π * t * y)))
    with he_def
  have he_meas : AEStronglyMeasurable e :=
    (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ici
  have he : MemLp e 2 := by
    rw [memLp_two_iff_integrable_sq_norm he_meas]
    have h1 : (fun t => ‖e t‖ ^ 2) =
        (Ici (0 : ℝ)).indicator (fun t => Real.exp (-(4 * π * y) * t)) := by
      ext t
      by_cases ht : t ∈ Ici (0 : ℝ)
      · simp only [he_def, Set.indicator_of_mem ht, Complex.norm_exp_ofReal, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      · simp [he_def, Set.indicator_of_notMem ht]
    rw [h1, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (by nlinarith [Real.pi_pos]) 0
  refine (hu.integrable_mul he).congr (ae_of_all _ fun t => ?_)
  by_cases ht : t < 0
  · simp [hu0 t ht]
  · simp [he_def, Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from not_lt.mp ht)]

/-- For `y > 0`, `F(x + iy)` is the inverse Fourier integral of `t ↦ u(t) e^{-2πty}` at `x`. -/
theorem eq_fourierInv_damped {F : ℂ → ℂ} {u : ℝ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.im → F z = ∫ t : ℝ, u t * exp (2 * π * I * t * z)) {y : ℝ} (hy : 0 < y)
    (x : ℝ) : F (x + y * I) = 𝓕⁻ (fun t : ℝ => u t * Complex.exp (↑(-2 * π * t * y))) x := by
  rw [hF _ (by simpa using hy), Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext t
  rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (2 * π * t * y) * I_sq

/-- If `y n → 0` with `y n ≥ 0`, then `t ↦ u(t) e^{-2πt y n}` converges to `u` in `L²(ℝ)`, by
dominated convergence. -/
theorem tendsto_damped {u : ℝ → ℂ} (hu : MemLp u 2) (hu0 : ∀ t : ℝ, t < 0 → u t = 0)
    {y : ℕ → ℝ} (hy0 : ∀ n, 0 ≤ y n) (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (fun n => (memLp_damped hu hu0 (hy0 n)).toLp _) atTop (𝓝 (hu.toLp u)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hmeas : ∀ n, AEStronglyMeasurable
      ((fun t : ℝ => u t * Complex.exp (↑(-2 * π * t * y n))) - u) :=
    fun n => (memLp_damped hu hu0 (hy0 n)).aestronglyMeasurable.sub hu.aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hmeas _)]
  have hlim : Tendsto (fun n => ∫⁻ x,
      ‖((fun t : ℝ => u t * Complex.exp (↑(-2 * π * t * y n))) - u) x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (F := fun n x =>
        ‖((fun t : ℝ => u t * Complex.exp (↑(-2 * π * t * y n))) - u) x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (f := fun _ => 0)
      (fun x => ‖u x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun n => ((hmeas n).eNorm.pow_const _))
      (fun n => ae_of_all _ fun x => ?_)
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        hu.eLpNorm_lt_top).ne
      (ae_of_all _ fun x => ?_)
    · simpa using h
    · -- The bound `|u(x) (e^{-2πxy} - 1)| ≤ |u(x)|`.
      apply ENNReal.rpow_le_rpow _ (by positivity)
      rw [eNorm_le_iff_norm_le]
      simp only [Pi.sub_apply]
      rcases lt_or_ge x 0 with hx | hx
      · simp [hu0 x hx]
      · rw [← mul_sub_one, norm_mul]
        apply mul_le_of_le_one_right (norm_nonneg _)
        apply norm_exp_sub_one_le
        nlinarith [Real.pi_pos, hy0 n, mul_nonneg hx (hy0 n)]
    · -- Pointwise convergence.
      have hc : Continuous (fun s : ℝ =>
          ‖u x * Complex.exp (↑(-2 * π * x * s)) - u x‖ₑ ^ (2 : ℝ≥0∞).toReal) := by
        fun_prop
      have := (hc.tendsto 0).comp hy
      simpa [Function.comp_def] using this
  have := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  exact this

end FourierSupport

/-- If `â` vanishes on `(-∞, A)` and the `L²` Fourier transform of `b` vanishes almost everywhere on
`(-∞, 0)`, then the Fourier transform of `ab` vanishes on `(-∞, A)`. -/
theorem fourier_mul_eq_zero_of_lt {a : 𝓢(ℝ, ℂ)} {A : ℝ} (ha : ∀ ξ : ℝ, ξ < A → 𝓕 (⇑a) ξ = 0)
    {b : ℝ → ℂ} (hb : MemLp b 2) (hbF : ∀ᵐ ξ : ℝ, ξ < 0 → ((𝓕 (hb.toLp b) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ = 0) :
    ∀ ξ : ℝ, ξ < A → 𝓕 (fun x : ℝ => a x * b x) ξ = 0 := by
  intro ξ hξ
  have hmT := FourierSupport.hasTemperateGrowth_modulation ξ
  -- The Schwartz function `h(x) = e^{-2πixξ} a(x)`; its inverse Fourier transform is
  -- `η ↦ â(ξ - η)`.
  set h : 𝓢(ℝ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * I)) a with hh
  have hgξ : ∀ η, (𝓕⁻ h) η = 𝓕 (⇑a) (ξ - η) := by
    intro η
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    ext x
    rw [hh, SchwartzMap.smulLeftCLM_apply_apply hmT, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- `∫ â(ξ - η) b̂(η) dη = ∫ h b = (ab)^(ξ)`.
  have key := FourierSupport.integral_smul_fourier_Lp (hb.toLp b) (𝓕⁻ h)
  rw [FourierTransform.fourier_fourierInv_eq] at key
  -- For almost every `η`, either `ξ - η < A` and `â(ξ - η) = 0`, or `η ≤ ξ - A < 0` and
  -- `b̂(η) = 0`.
  have h0 : ∫ x, (𝓕⁻ h) x • ((𝓕 (hb.toLp b) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hbF] with η hη
    by_cases hη' : ξ - η < A
    · rw [hgξ, ha _ hη', zero_smul]
      rfl
    · rw [hη (by linarith [not_lt.mp hη']), smul_zero]
      rfl
  rw [key] at h0
  rw [Real.fourier_real_eq_integral_exp_smul, ← h0]
  apply integral_congr_ae
  filter_upwards [hb.coeFn_toLp] with x hx
  rw [hx, hh, SchwartzMap.smulLeftCLM_apply_apply hmT, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- The boundary function of a Fourier–Laplace transform `F(z) = ∫ u(t) e^{2πitz} dt`
(`u ∈ L²`, `u = 0` on `(-∞, 0)`) that is continuous up to the real line is square integrable, and
its `L²` Fourier transform is `u`. -/
theorem boundary_of_paleyWiener {F : ℂ → ℂ} {u : ℝ → ℂ} (hu : MemLp u 2)
    (hu0 : ∀ t : ℝ, t < 0 → u t = 0)
    (hF : ∀ z : ℂ, 0 < z.im → F z = ∫ t : ℝ, u t * exp (2 * π * I * t * z))
    (hcont : ∀ x : ℝ, ContinuousWithinAt F {z : ℂ | 0 ≤ z.im} x) :
    ∃ h : MemLp (fun x : ℝ => F x) 2, ((𝓕 (h.toLp (fun x : ℝ => F x)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] u := by
  -- The heights `y n = 1 / (n + 1) → 0⁺`.
  set y : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hy_pos : ∀ n, 0 < y n := fun n => by positivity
  have hy_lim : Tendsto y atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- The damped functions converge to `u` in `L²`, hence their inverse `L²` Fourier transforms
  -- converge to `G = 𝓕⁻ u` in `L²`, and a subsequence converges almost everywhere.
  have hconv := FourierSupport.tendsto_damped hu hu0 (fun n => (hy_pos n).le) hy_lim
  set G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hu.toLp u) with hG
  have hconvG :=
    ((FourierTransform.continuous_fourierInv (E := Lp ℂ 2 (volume : Measure ℝ))).tendsto
      (hu.toLp u)).comp hconv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hconvG).exists_seq_tendsto_ae
  -- The inverse `L²` Fourier transform of the `n`-th damped function is `x ↦ F(x + i y n)`.
  have hid : ∀ᵐ x : ℝ, ∀ n, ((𝓕⁻ ((FourierSupport.memLp_damped hu hu0 (hy_pos n).le).toLp
      (fun t : ℝ => u t * Complex.exp (↑(-2 * π * t * y n)))) : Lp ℂ 2 (volume : Measure ℝ)) :
      ℝ → ℂ) x = F (x + y n * I) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [FourierSupport.fourierInv_toLp_ae_eq
      (FourierSupport.integrable_damped hu hu0 (hy_pos n))
      (FourierSupport.memLp_damped hu hu0 (hy_pos n).le)] with x hx
    rw [hx, FourierSupport.eq_fourierInv_damped hF (hy_pos n) x]
  -- Along the subsequence, `F(x + i y (ns i))` tends to `G(x)` for almost every `x`, and to `F(x)`
  -- for every `x` by continuity up to the real line.
  have hbd : (fun x : ℝ => F x) =ᵐ[volume] G := by
    filter_upwards [hae, hid] with x hx1 hx2
    have h1 : Tendsto (fun i => F (x + y (ns i) * I)) atTop (𝓝 (G x)) := by
      simpa only [Function.comp_apply, hx2] using hx1
    have h2 : Tendsto (fun i => F (x + y (ns i) * I)) atTop (𝓝 (F x)) := by
      apply (hcont x).tendsto.comp
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun s : ℝ => (x : ℂ) + (s : ℂ) * I) := by fun_prop
        have := (hc.tendsto 0).comp (hy_lim.comp hns.tendsto_atTop)
        simpa [Function.comp_def] using this
      · exact Eventually.of_forall fun i => by simp [(hy_pos _).le]
    exact tendsto_nhds_unique h2 h1
  have hmem : MemLp (fun x : ℝ => F x) 2 := (Lp.memLp G).ae_eq hbd.symm
  refine ⟨hmem, ?_⟩
  have hG' : hmem.toLp (fun x : ℝ => F x) = G :=
    (MemLp.toLp_congr hmem (Lp.memLp G) hbd).trans (Lp.toLp_coeFn G (Lp.memLp G))
  rw [hG', hG, FourierTransform.fourier_fourierInv_eq]
  exact hu.coeFn_toLp

end DeBranges

end FLUP
