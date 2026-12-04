import FractionalLaplacianUP.Fourier.Basic

/-!
# Section 2.2: the singular-integral representation (2.4) away from the support

With the normalization (2.2) (`𝓕((-Δ)^s f) = |ξ|^{2s} f̂`, Fourier transform with `e^{-2πi x·ξ}`),
for `0 < s < 1`, `f ∈ 𝒮(ℝ^d)` and `x` outside the support of `f`,
`(-Δ)^s f(x) = -c_{d,s} ∫ f(y) |x - y|^{-d-2s} dy`, with
`c_{d,s} = π^{-2s-d/2} Γ(d/2 + s) / |Γ(-s)|`.

The paper cites (2.4) in full (principal value at every point, [Landkof]); the formal statement is
the part used in Section 3.3: points outside the support, where the integral converges absolutely.
Proof route: subordination `|ξ|^{2s} = |Γ(-s)|⁻¹ ∫₀^∞ (1 - e^{-t|ξ|²}) t^{-1-s} dt` and the Gaussian
Fourier transform.
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-- The constant `c_{d,s} = π^{-2s-d/2} Γ(d/2 + s) / |Γ(-s)|` of (2.4) for the normalization (2.2). -/
def kernelConst (d : ℕ) (s : ℝ) : ℝ :=
  π ^ (-2 * s - (d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + s) / |Real.Gamma (-s)|

namespace KernelRep

/-- `|Γ(-s)| = Γ(1 - s)/s` for `0 < s < 1`. -/
lemma abs_Gamma_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    |Real.Gamma (-s)| = Real.Gamma (1 - s) / s := by
  have h : Real.Gamma (-s + 1) = -s * Real.Gamma (-s) := Real.Gamma_add_one (by linarith)
  have hpos : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : Real.Gamma (-s) = -(Real.Gamma (1 - s) / s) := by
    rw [show (1 : ℝ) - s = -s + 1 by ring, h]
    field_simp
  rw [h2, abs_neg, abs_of_pos (div_pos hpos hs0)]

end KernelRep

theorem kernelConst_pos (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < kernelConst d s := by
  unfold kernelConst
  rw [KernelRep.abs_Gamma_neg hs0 hs1]
  have h1 : 0 < π ^ (-2 * s - (d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h2 : 0 < Real.Gamma ((d : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma (1 - s) / s := div_pos (Real.Gamma_pos_of_pos (by linarith)) hs0
  exact div_pos (mul_pos h1 h2) h3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace KernelRep

/-- `0 ≤ 1 - e^{-ta} ≤ min(ta, 1)` for `t, a ≥ 0`. -/
lemma one_sub_exp_bounds {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    0 ≤ 1 - Real.exp (-(t * a)) ∧ 1 - Real.exp (-(t * a)) ≤ t * a ∧
      1 - Real.exp (-(t * a)) ≤ 1 := by
  have h1 : Real.exp (-(t * a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : -(t * a) + 1 ≤ Real.exp (-(t * a)) := Real.add_one_le_exp _
  have h3 : 0 < Real.exp (-(t * a)) := Real.exp_pos _
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Subordination: `∫₀^∞ t^{-1-s} (1 - e^{-ta}) dt = Γ(1-s)/s · a^s = |Γ(-s)| a^s` for `a ≥ 0`. -/
lemma subord {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ (-1 - s) * (1 - Real.exp (-(t * a)))) (Ioi 0) ∧
    ∫ t in Ioi 0, t ^ (-1 - s) * (1 - Real.exp (-(t * a))) = Real.Gamma (1 - s) / s * a ^ s := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [Real.zero_rpow hs0.ne']
  set u : ℝ → ℝ := fun t => 1 - Real.exp (-(t * a)) with hu_def
  set u' : ℝ → ℝ := fun t => a * Real.exp (-(t * a)) with hu'_def
  set v : ℝ → ℝ := fun t => -(t ^ (-s)) / s with hv_def
  set v' : ℝ → ℝ := fun t => t ^ (-1 - s) with hv'_def
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -(t * a)) (-(1 * a)) t := ((hasDerivAt_id t).mul_const a).neg
    have h2 := (h1.exp).const_sub 1
    convert h2 using 1
    simp only [u']
    ring
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt v (v' t) t := by
    intro t ht
    have h1 := ((Real.hasDerivAt_rpow_const (p := -s) (Or.inl (ne_of_gt ht))).neg).div_const s
    convert h1 using 1
    simp only [v']
    rw [show -s - 1 = -1 - s by ring]
    field_simp
  -- integrability of `u * v'`
  have huv' : IntegrableOn (u * v') (Ioi 0) := by
    have hmeas : AEStronglyMeasurable (u * v') := by
      refine Measurable.aestronglyMeasurable ?_
      simp only [u, v']
      fun_prop
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    refine IntegrableOn.union ?_ ?_
    · have hint : IntegrableOn (fun t : ℝ => a * t ^ (-s)) (Ioc 0 1) := by
        have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by linarith : (-1 : ℝ) < -s))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
        exact this.const_mul a
      refine hint.mono' hmeas.restrict ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      obtain ⟨b0, b1, -⟩ := one_sub_exp_bounds ht.1.le ha.le
      simp only [Pi.mul_apply, u, v', norm_mul, Real.norm_eq_abs,
        abs_of_nonneg b0, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
      calc (1 - Real.exp (-(t * a))) * t ^ (-1 - s) ≤ (t * a) * t ^ (-1 - s) :=
            mul_le_mul_of_nonneg_right b1 (Real.rpow_nonneg ht.1.le _)
        _ = a * t ^ (-s) := by
            rw [mul_comm t a, mul_assoc, mul_comm t, ← Real.rpow_add_one ht.1.ne']
            ring_nf
    · have hint : IntegrableOn (fun t : ℝ => t ^ (-1 - s)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine hint.mono' hmeas.restrict ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      obtain ⟨b0, -, b2⟩ := one_sub_exp_bounds ht0.le ha.le
      simp only [Pi.mul_apply, u, v', norm_mul, Real.norm_eq_abs,
        abs_of_nonneg b0, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      calc (1 - Real.exp (-(t * a))) * t ^ (-1 - s) ≤ 1 * t ^ (-1 - s) := by gcongr
        _ = t ^ (-1 - s) := one_mul _
  -- integrability of `u' * v`
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -s) (p := 1) (b := a)
      (by linarith) zero_lt_one ha).const_mul (-(a / s))
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, u', v, Real.rpow_one]
    field_simp
  -- boundary terms
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => a / s * t ^ (1 - s)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (1 - s)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (1 - s) (Or.inr (by linarith))).tendsto
        rwa [Real.zero_rpow (by linarith)] at this
      simpa using (h1.const_mul (a / s)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : (0 : ℝ) < t := ht
    obtain ⟨b0, b1, -⟩ := one_sub_exp_bounds ht.le ha.le
    simp only [Pi.mul_apply, u, v, norm_mul, Real.norm_eq_abs, abs_of_nonneg b0, abs_div, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_pos hs0]
    calc (1 - Real.exp (-(t * a))) * (t ^ (-s) / s) ≤ (t * a) * (t ^ (-s) / s) := by gcongr
      _ = a / s * t ^ (1 - s) := by
        rw [show (1 : ℝ) - s = -s + 1 by ring, Real.rpow_add_one ht.ne']
        field_simp
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => t ^ (-s) / s) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hs0).div_const s
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨b0, -, b2⟩ := one_sub_exp_bounds ht.le ha.le
    simp only [Pi.mul_apply, u, v, norm_mul, Real.norm_eq_abs, abs_of_nonneg b0, abs_div, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_pos hs0]
    calc (1 - Real.exp (-(t * a))) * (t ^ (-s) / s) ≤ 1 * (t ^ (-s) / s) := by gcongr
      _ = t ^ (-s) / s := one_mul _
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have hint_eq : IntegrableOn (fun t : ℝ => t ^ (-1 - s) * (1 - Real.exp (-(t * a)))) (Ioi 0) := by
    refine huv'.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, u, v']
    ring
  refine ⟨hint_eq, ?_⟩
  have hG : ∫ t in Ioi 0, u' t * v t = -(a / s) * ((1 / a) ^ (1 - s) * Real.Gamma (1 - s)) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : (0 : ℝ) < 1 - s) ha,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [u', v]
    rw [show (1 - s) - 1 = -s by ring]
    field_simp
  calc ∫ t in Ioi 0, t ^ (-1 - s) * (1 - Real.exp (-(t * a)))
      = ∫ t in Ioi 0, u t * v' t := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
        simp only [u, v']
        ring
    _ = 0 - 0 - ∫ t in Ioi 0, u' t * v t := hibp
    _ = Real.Gamma (1 - s) / s * a ^ s := by
        rw [hG]
        rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
        have : a * a ^ (-(1 - s)) = a ^ s := by
          rw [← Real.rpow_one_add' ha.le (by norm_num; linarith)]
          ring_nf
        field_simp
        rw [← this]
        ring

/-- The heat kernel `(π/t)^{d/2} e^{-π² r²/t}` integrated against `t^{-1-s}`. -/
lemma kernel_integral (d : ℕ) {s r : ℝ} (hs0 : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (-1 - s) *
      ((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t)))) (Ioi 0) ∧
    ∫ t in Ioi 0, t ^ (-1 - s) * ((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t))) =
      π ^ (-2 * s - (d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + s) * r ^ (-((d : ℝ) + 2 * s)) := by
  set g : ℝ → ℝ := fun t => t ^ (-1 - s) *
    ((π / t) ^ ((d : ℝ) / 2) * Real.exp (-(π ^ 2 * r ^ 2 / t))) with hg
  set a : ℝ := (d : ℝ) / 2 + s with ha_def
  have ha : 0 < a := by positivity
  have hb : 0 < π ^ 2 * r ^ 2 := by positivity
  have key : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)) =
      π ^ ((d : ℝ) / 2) * (x ^ (a - 1) * Real.exp (-((π ^ 2 * r ^ 2) * x ^ (1 : ℝ)))) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [g, smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one, Real.rpow_one]
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, div_inv_eq_mul,
      Real.mul_rpow Real.pi_pos.le hx.le, div_inv_eq_mul]
    have e1 : x ^ ((-1 : ℝ) - 1) * x ^ (-(-1 - s)) * x ^ ((d : ℝ) / 2) = x ^ (a - 1) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      simp only [a]
      ring
    rw [← e1]
    ring_nf
  have hint_sub : IntegrableOn (fun x : ℝ => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)))
      (Ioi 0) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (p := 1) (b := π ^ 2 * r ^ 2)
      (by linarith) zero_lt_one hb).const_mul (π ^ ((d : ℝ) / 2))
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    rw [key x hx]
    simp only [neg_mul]
  have hint : IntegrableOn g (Ioi 0) :=
    (integrableOn_Ioi_comp_rpow_iff g (by norm_num : (-1 : ℝ) ≠ 0)).1 hint_sub
  refine ⟨hint, ?_⟩
  rw [← integral_comp_rpow_Ioi g (by norm_num : (-1 : ℝ) ≠ 0),
    setIntegral_congr_fun measurableSet_Ioi key]
  simp only [Real.rpow_one]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb]
  have h1 : (1 / (π ^ 2 * r ^ 2)) ^ a = π ^ (-2 * a) * r ^ (-2 * a) := by
    rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le,
      Real.mul_rpow (by positivity) (by positivity)]
    rw [show π ^ 2 = π ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul Real.pi_pos.le,
      show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le]
    ring_nf
  rw [h1]
  have h2 : π ^ ((d : ℝ) / 2) * π ^ (-2 * a) = π ^ (-2 * s - (d : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1
    simp only [a]
    ring
  have h3 : r ^ (-2 * a) = r ^ (-((d : ℝ) + 2 * s)) := by
    congr 1
    simp only [a]
    ring
  rw [h3, ← h2]
  ring

/-- The Gaussian step: `∫ e^{-t|ξ|²} e^{2πi⟨x,ξ⟩} 𝓕 f(ξ) dξ = ∫ G_t(x - y) f(y) dy`. -/
lemma gauss_mul (f : 𝓢(V, ℂ)) (x : V) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : V, ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) =
      ∫ y : V, (((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t)) : ℝ) : ℂ) * f y := by
  have hb : 0 < ((t : ℂ)).re := by simpa using ht
  have J : Integrable (fun w : V ↦ cexp (-(t : ℂ) * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb _ _
  have H : ∫ w : V, cexp (-(t : ℂ) * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫) • 𝓕 (⇑f) w =
      ∫ w : V, 𝓕 (fun w : V ↦ cexp (-(t : ℂ) * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫)) w • f w := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner J f.integrable).symm
  have hL : ∀ ξ : V, ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) =
      cexp (-(t : ℂ) * ‖ξ‖ ^ 2 + 2 * π * I * ⟪x, ξ⟫) • 𝓕 (⇑f) ξ := by
    intro ξ
    rw [Circle.smul_def, Real.fourierChar_apply]
    simp only [smul_eq_mul]
    rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast
    ring
  have hR : ∀ y : V, 𝓕 (fun w : V ↦ cexp (-(t : ℂ) * ‖w‖ ^ 2 + 2 * π * I * ⟪x, w⟫)) y • f y =
      (((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t)) : ℝ) : ℂ) * f y := by
    intro y
    rw [fourier_gaussian_innerProductSpace' hb x y, smul_eq_mul]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [hL, H, hR]

/-- Fourier inversion at a point where `f` vanishes. -/
lemma inv_at (f : 𝓢(V, ℂ)) (x : V) (hfx : f x = 0) :
    ∫ ξ : V, 𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ = 0 := by
  have hF : Integrable (𝓕 (⇑f)) := by
    have := (𝓕 f).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have h := f.continuous.fourierInv_fourier_eq f.integrable hF
  rw [← Real.fourierInv_eq, h, hfx]

/-- A real integrable function, viewed in `ℂ` and multiplied by a constant, is integrable. -/
lemma integrable_ofReal_mul_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) (c : ℂ) : Integrable (fun a => ((g a : ℝ) : ℂ) * c) μ :=
  (Complex.ofRealCLM.integrable_comp hg).mul_const c

/-- `𝓕 f` is integrable for `f ∈ 𝒮`. -/
lemma fourier_integrable (f : 𝓢(V, ℂ)) : Integrable (𝓕 (⇑f)) := by
  have := (𝓕 f).integrable (μ := volume)
  rwa [SchwartzMap.fourier_coe] at this

/-- `𝓕 f` is continuous for `f ∈ 𝒮`. -/
lemma fourier_continuous (f : 𝓢(V, ℂ)) : Continuous (𝓕 (⇑f)) := by
  have := (𝓕 f).continuous
  rwa [SchwartzMap.fourier_coe] at this

/-- `ξ ↦ e^{2πi⟨ξ,x⟩} 𝓕 f(ξ)` is continuous. -/
lemma w_continuous (f : 𝓢(V, ℂ)) (x : V) : Continuous (fun ξ : V => 𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) :=
  (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    (fourier_continuous f)

/-- `ξ ↦ e^{2πi⟨ξ,x⟩} 𝓕 f(ξ)` is integrable. -/
lemma w_integrable (f : 𝓢(V, ℂ)) (x : V) : Integrable (fun ξ : V => 𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) :=
  (fourier_integrable f).norm.mono' (w_continuous f x).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Circle.norm_smul _ _).le)

/-- Steps 3–4: for `t > 0`, the `ξ`-integral of `t^{-1-s}(1 - e^{-t|ξ|²}) e^{2πi⟨x,ξ⟩} 𝓕 f(ξ)`. -/
lemma step34 (f : 𝓢(V, ℂ)) (x : V) (hfx : f x = 0) {s t : ℝ} (ht : 0 < t) :
    ∫ ξ : V, ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) =
      -∫ y : V, ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y := by
  have hw_int := w_integrable f x
  have hGw_int : Integrable (fun ξ : V =>
      ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ)) := by
    refine hw_int.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (w_continuous f x)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-(t * ‖ξ‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      calc _ ≤ 1 * ‖𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ‖ := by gcongr
        _ = _ := one_mul _
  calc _ = ∫ ξ : V, ((t ^ (-1 - s) : ℝ) : ℂ) * ((𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) -
        ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ)) := by
        congr 1
        ext ξ
        push_cast
        ring
    _ = ((t ^ (-1 - s) : ℝ) : ℂ) * ((∫ ξ : V, 𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) -
        ∫ ξ : V, ((Real.exp (-(t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ)) := by
        rw [integral_const_mul, integral_sub hw_int hGw_int]
    _ = _ := by
        rw [inv_at f x hfx, gauss_mul f x ht, zero_sub, mul_neg, ← integral_const_mul]
        congr 2
        ext y
        push_cast
        ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `(|ξ|²)^s = |ξ|^{2s}`. -/
lemma pow_two_rpow (ξ : V) (s : ℝ) : (‖ξ‖ ^ 2) ^ s = ‖ξ‖ ^ (2 * s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]
  norm_num

/-- Integrability for the first exchange of integrals (`t` and `ξ`). -/
lemma fubini1_int (f : 𝓢(V, ℂ)) (x : V) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (Function.uncurry fun (ξ : V) (t : ℝ) =>
      ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ))
      ((volume : Measure V).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (ξ : V) (t : ℝ) =>
      ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ))
      ((volume : Measure V).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (Complex.measurable_ofReal.comp ?_).mul
      ((w_continuous f x).measurable.comp measurable_fst)
    fun_prop
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun ξ => ?_, ?_⟩
  · simp only [Function.uncurry_apply_pair]
    exact integrable_ofReal_mul_const (subord hs0 hs1 (sq_nonneg ‖ξ‖)).1 _
  · have heq : ∀ ξ : V, ∫ t in Ioi (0 : ℝ),
        ‖((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ)‖ =
        Real.Gamma (1 - s) / s * ‖fracSymbol s f ξ‖ := by
      intro ξ
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t =>
        (t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2)))) * ‖𝓕 (⇑f) ξ‖) ?_]
      · rw [integral_mul_const, (subord hs0 hs1 (sq_nonneg ‖ξ‖)).2, norm_fracSymbol,
          pow_two_rpow]
        ring
      · intro t ht
        have ht' : (0 : ℝ) < t := ht
        have h0 : 0 ≤ t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) :=
          mul_nonneg (Real.rpow_nonneg ht'.le _) (one_sub_exp_bounds ht'.le (sq_nonneg _)).1
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, Circle.norm_smul]
    refine Integrable.congr ((integrable_fracSymbol f hs0.le).norm.const_mul
      (Real.Gamma (1 - s) / s)) (Eventually.of_forall fun ξ => (heq ξ).symm)

/-- Integrability for the second exchange of integrals (`t` and `y`). -/
lemma fubini3_int (f : 𝓢(V, ℂ)) (x : V) {s δ : ℝ} (hs0 : 0 < s) (hδ : 0 < δ)
    (hfar : ∀ y : V, f y ≠ 0 → δ ≤ ‖x - y‖) :
    Integrable (Function.uncurry fun (t : ℝ) (y : V) =>
      ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure V)) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (y : V) =>
      ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure V)) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (Complex.measurable_ofReal.comp ?_).mul (f.continuous.measurable.comp measurable_snd)
    fun_prop
  rw [integrable_prod_iff' hmeas]
  have hκ : 0 < π ^ (-2 * s - (finrank ℝ V : ℝ) / 2) * Real.Gamma ((finrank ℝ V : ℝ) / 2 + s) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · by_cases hy : f y = 0
    · simp [hy]
    · have hr : 0 < ‖x - y‖ := lt_of_lt_of_le hδ (hfar y hy)
      simp only [Function.uncurry_apply_pair]
      exact integrable_ofReal_mul_const (kernel_integral (finrank ℝ V) hs0 hr).1 _
  · have heq : ∀ y : V, ∫ t in Ioi (0 : ℝ), ‖((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y‖ =
        π ^ (-2 * s - (finrank ℝ V : ℝ) / 2) * Real.Gamma ((finrank ℝ V : ℝ) / 2 + s) *
          ‖x - y‖ ^ (-((finrank ℝ V : ℝ) + 2 * s)) * ‖f y‖ := by
      intro y
      by_cases hy : f y = 0
      · simp [hy]
      have hr : 0 < ‖x - y‖ := lt_of_lt_of_le hδ (hfar y hy)
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t =>
        (t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
          Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t)))) * ‖f y‖) ?_]
      · rw [integral_mul_const, (kernel_integral (finrank ℝ V) hs0 hr).2]
      · intro t ht
        have ht' : (0 : ℝ) < t := ht
        have h0 : 0 ≤ t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
            Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) := by positivity
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (heq y).symm)
    refine (f.integrable.norm.const_mul (π ^ (-2 * s - (finrank ℝ V : ℝ) / 2) *
      Real.Gamma ((finrank ℝ V : ℝ) / 2 + s) * δ ^ (-((finrank ℝ V : ℝ) + 2 * s)))).mono' ?_
      (Eventually.of_forall fun y => ?_)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · by_cases hy : f y = 0
      · simp [hy]
      have hxy := hfar y hy
      have hle : ‖x - y‖ ^ (-((finrank ℝ V : ℝ) + 2 * s)) ≤
          δ ^ (-((finrank ℝ V : ℝ) + 2 * s)) :=
        Real.rpow_le_rpow_of_nonpos hδ hxy (by
          have : (0 : ℝ) ≤ (finrank ℝ V : ℝ) := Nat.cast_nonneg _
          linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr

end KernelRep

/-- **(2.4)** away from the support: for `0 < s < 1`, `f ∈ 𝒮(ℝ^d)` and `x ∉ supp f`,
`(-Δ)^s f(x) = -c_{d,s} ∫ f(y)/|x - y|^{d+2s} dy`, the integral converging absolutely. -/
theorem eq_2_4_off_support {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : 𝓢(V, ℂ)) {x : V}
    (hx : x ∉ tsupport (⇑f)) :
    Integrable (fun y : V => f y / ((‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)) ∧
    fracLap s f x = -((kernelConst (finrank ℝ V) s : ℝ) : ℂ) *
      ∫ y : V, f y / ((‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ) := by
  have hp0 : 0 < (finrank ℝ V : ℝ) + 2 * s := by positivity
  -- a ball around `x` on which `f` vanishes
  obtain ⟨δ, hδ, hδf⟩ : ∃ δ > 0, ∀ y : V, ‖x - y‖ < δ → f y = 0 := by
    have hopen : IsOpen (tsupport (⇑f))ᶜ := (isClosed_tsupport _).isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen x hx
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have : y ∈ (tsupport (⇑f))ᶜ :=
      hball (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hy)
    exact image_eq_zero_of_notMem_tsupport this
  have hfx : f x = 0 := hδf x (by simpa using hδ)
  have hfar : ∀ y : V, f y ≠ 0 → δ ≤ ‖x - y‖ := by
    intro y hy
    by_contra h
    exact hy (hδf y (lt_of_not_ge h))
  -- part 1: absolute convergence
  have hbound : ∀ y : V, ‖f y / ((‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)‖ ≤
      δ ^ (-((finrank ℝ V : ℝ) + 2 * s)) * ‖f y‖ := by
    intro y
    by_cases hy : f y = 0
    · simp [hy]
    have h1 : δ ^ ((finrank ℝ V : ℝ) + 2 * s) ≤ ‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) :=
      Real.rpow_le_rpow hδ.le (hfar y hy) hp0.le
    have h2 : 0 < δ ^ ((finrank ℝ V : ℝ) + 2 * s) := Real.rpow_pos_of_pos hδ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_neg hδ.le,
      div_le_iff₀ (lt_of_lt_of_le h2 h1)]
    calc ‖f y‖ = (δ ^ ((finrank ℝ V : ℝ) + 2 * s))⁻¹ * ‖f y‖ *
          δ ^ ((finrank ℝ V : ℝ) + 2 * s) := by field_simp
      _ ≤ (δ ^ ((finrank ℝ V : ℝ) + 2 * s))⁻¹ * ‖f y‖ *
          ‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) := by gcongr
  have hmeas : AEStronglyMeasurable
      (fun y : V => f y / ((‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)) := by
    refine (f.continuous.measurable.div ?_).aestronglyMeasurable
    exact Complex.measurable_ofReal.comp (by fun_prop)
  have hint : Integrable (fun y : V => f y / ((‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)) :=
    (f.integrable.norm.const_mul (δ ^ (-((finrank ℝ V : ℝ) + 2 * s)))).mono' hmeas
      (Eventually.of_forall hbound)
  -- part 2: the identity, through subordination and the heat kernel
  refine ⟨hint, ?_⟩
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
  have h2 : ∫ ξ : V, ∫ t in Ioi (0 : ℝ),
        ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) =
      ∫ t in Ioi (0 : ℝ), ∫ ξ : V,
        ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) :=
    integral_integral_swap (KernelRep.fubini1_int f x hs0 hs1)
  have h3 : ∫ t in Ioi (0 : ℝ), ∫ ξ : V,
        ((t ^ (-1 - s) * (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) : ℝ) : ℂ) * (𝐞 ⟪ξ, x⟫ • 𝓕 (⇑f) ξ) =
      -∫ t in Ioi (0 : ℝ), ∫ y : V, ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => KernelRep.step34 f x hfx ht)
  have h4 : ∫ t in Ioi (0 : ℝ), ∫ y : V, ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y =
      ∫ y : V, ∫ t in Ioi (0 : ℝ), ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y :=
    integral_integral_swap (KernelRep.fubini3_int f x hs0 hδ hfar)
  have h5 : ∀ y : V, ∫ t in Ioi (0 : ℝ), ((t ^ (-1 - s) * ((π / t) ^ ((finrank ℝ V : ℝ) / 2) *
        Real.exp (-(π ^ 2 * ‖x - y‖ ^ 2 / t))) : ℝ) : ℂ) * f y =
      ((π ^ (-2 * s - (finrank ℝ V : ℝ) / 2) * Real.Gamma ((finrank ℝ V : ℝ) / 2 + s) : ℝ) : ℂ) *
        (f y / ((‖x - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)) := by
    intro y
    by_cases hy : f y = 0
    · simp [hy]
    have hr : 0 < ‖x - y‖ := lt_of_lt_of_le hδ (hfar y hy)
    rw [integral_mul_const, integral_complex_ofReal,
      (KernelRep.kernel_integral (finrank ℝ V) hs0 hr).2, Real.rpow_neg (norm_nonneg _)]
    push_cast
    ring
  rw [h1, integral_const_mul, h2, h3, h4, integral_congr_ae (Eventually.of_forall h5),
    integral_const_mul, kernelConst, KernelRep.abs_Gamma_neg hs0 hs1]
  push_cast
  ring

end FLUP
