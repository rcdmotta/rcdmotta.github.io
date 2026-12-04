import FractionalLaplacianUP.Sec4.Gevrey
import FractionalLaplacianUP.Fourier.Multiplier

/-!
# Section 4.1: the basic interpolating functions (Proposition 4.2)

Functions `φ, ψ ∈ 𝒮(ℝ^d)` with Fourier support compactly inside the annulus `{1 < |ξ| < 2}`,
`φ(0) = 1, (-Δ)^s φ(0) = 0, ψ(0) = 0, (-Δ)^s ψ(0) = 1`, all of whose derivatives, and those of
their fractional Laplacians, decay like `e^{-c|x|^δ}`.

Instead of the rank argument of the paper we use two explicit Gevrey bumps `h₁, h₂ ≥ 0` of order
`r = 1/δ`, supported in the balls `B((5/4) e, 1/8)` and `B((7/4) e, 1/8)` (`|e| = 1`).  With
`u_j = 𝓕⁻ h_j`, `A_j = u_j(0) = ∫ h_j > 0` and `B_j = (-Δ)^s u_j(0) = ∫ |ξ|^{2s} h_j`, one has
`B₁ ≤ (11/8)^{2s} A₁` and `B₂ ≥ (13/8)^{2s} A₂`, so `A₁ B₂ - A₂ B₁ > 0` and the `2 × 2` system for
`φ, ψ ∈ span {u₁, u₂}` is solved explicitly.  The decay follows from Remark 4.1 applied to `h_j`
and to `|ξ|^{2s} h_j` (`|ξ|^{2s}` is real analytic away from the origin).
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

section Subexp

variable {V : Type*} [NormedAddCommGroup V]

/-- `g(x) ≤ C e^{-c|x|^δ}` for some `C, c > 0`. -/
def PhiPsiDecay (δ : ℝ) (g : V → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, g x ≤ C * Real.exp (-(c * ‖x‖ ^ δ))

theorem PhiPsiDecay.add {δ : ℝ} {f g : V → ℝ} (hf : PhiPsiDecay δ f) (hg : PhiPsiDecay δ g) :
    PhiPsiDecay δ (fun x => f x + g x) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := hf
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun x => ?_⟩
  have ht : 0 ≤ ‖x‖ ^ δ := Real.rpow_nonneg (norm_nonneg x) δ
  have e₁ : Real.exp (-(c₁ * ‖x‖ ^ δ)) ≤ Real.exp (-(min c₁ c₂ * ‖x‖ ^ δ)) := by
    gcongr
    exact min_le_left _ _
  have e₂ : Real.exp (-(c₂ * ‖x‖ ^ δ)) ≤ Real.exp (-(min c₁ c₂ * ‖x‖ ^ δ)) := by
    gcongr
    exact min_le_right _ _
  calc f x + g x ≤ C₁ * Real.exp (-(c₁ * ‖x‖ ^ δ)) + C₂ * Real.exp (-(c₂ * ‖x‖ ^ δ)) :=
        add_le_add (h₁ x) (h₂ x)
    _ ≤ C₁ * Real.exp (-(min c₁ c₂ * ‖x‖ ^ δ)) + C₂ * Real.exp (-(min c₁ c₂ * ‖x‖ ^ δ)) := by
        gcongr
    _ = (C₁ + C₂) * Real.exp (-(min c₁ c₂ * ‖x‖ ^ δ)) := by ring

theorem PhiPsiDecay.const_mul {δ : ℝ} {f : V → ℝ} (hf : PhiPsiDecay δ f) {a : ℝ} (ha : 0 ≤ a) :
    PhiPsiDecay δ (fun x => a * f x) := by
  obtain ⟨C, c, hC, hc, h⟩ := hf
  refine ⟨(a + 1) * C, c, by positivity, hc, fun x => ?_⟩
  have hE : 0 ≤ C * Real.exp (-(c * ‖x‖ ^ δ)) := by positivity
  calc a * f x ≤ a * (C * Real.exp (-(c * ‖x‖ ^ δ))) := mul_le_mul_of_nonneg_left (h x) ha
    _ ≤ (a + 1) * (C * Real.exp (-(c * ‖x‖ ^ δ))) := by nlinarith
    _ = (a + 1) * C * Real.exp (-(c * ‖x‖ ^ δ)) := by ring

variable [NormedSpace ℝ V]

/-- `|D^n (c₁ f₁ + c₂ f₂)| ≤ |c₁| |D^n f₁| + |c₂| |D^n f₂|` for smooth `f₁, f₂`. -/
theorem phiPsi_norm_iteratedFDeriv_lincomb_le {f₁ f₂ : V → ℂ} (h₁ : ContDiff ℝ ∞ f₁)
    (h₂ : ContDiff ℝ ∞ f₂) (c₁ c₂ : ℂ) (n : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ n (c₁ • f₁ + c₂ • f₂) x‖ ≤
      ‖c₁‖ * ‖iteratedFDeriv ℝ n f₁ x‖ + ‖c₂‖ * ‖iteratedFDeriv ℝ n f₂ x‖ := by
  have h₁' : ContDiff ℝ n f₁ := h₁.of_le (by exact_mod_cast le_top)
  have h₂' : ContDiff ℝ n f₂ := h₂.of_le (by exact_mod_cast le_top)
  have k₁ : ContDiff ℝ n (c₁ • f₁) := h₁'.const_smul c₁
  have k₂ : ContDiff ℝ n (c₂ • f₂) := h₂'.const_smul c₂
  rw [iteratedFDeriv_add_apply k₁.contDiffAt k₂.contDiffAt,
    iteratedFDeriv_const_smul_apply h₁'.contDiffAt, iteratedFDeriv_const_smul_apply h₂'.contDiffAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]

end Subexp

section Analytic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The symbol `ξ ↦ |ξ|^{2s}` is real analytic away from the origin. -/
theorem phiPsi_analyticOnNhd_symbol (s : ℝ) :
    AnalyticOnNhd ℝ (fun ξ : V => ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ)) {ξ | ξ ≠ 0} := by
  intro ξ hξ
  -- near `ξ ≠ 0`, `|η|^{2s} = exp (s log ⟪η, η⟫)`
  have hq : AnalyticAt ℝ (fun η : V => ⟪η, η⟫) ξ := by
    have h := (innerSL ℝ (E := V)).analyticAt_bilinear (ξ, ξ)
    have hd : AnalyticAt ℝ (fun η : V => (η, η)) ξ := analyticAt_id.prod analyticAt_id
    exact h.comp (f := fun η : V => (η, η)) hd
  have hpos : 0 < ⟪ξ, ξ⟫ := real_inner_self_pos.mpr hξ
  have hl : AnalyticAt ℝ (fun η : V => Real.log ⟪η, η⟫) ξ :=
    (analyticAt_log hpos).comp (f := fun η : V => ⟪η, η⟫) hq
  have hls : AnalyticAt ℝ (fun η : V => Real.log ⟪η, η⟫ * s) ξ := hl.mul analyticAt_const
  have h1 : AnalyticAt ℝ (fun η : V => Real.exp (Real.log ⟪η, η⟫ * s)) ξ := hls.rexp'
  have h2 : AnalyticAt ℝ (fun η : V => ((Real.exp (Real.log ⟪η, η⟫ * s) : ℝ) : ℂ)) ξ :=
    (Complex.ofRealCLM.analyticAt _).comp h1
  refine h2.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hξ] with η hη
  have hη' : 0 < ‖η‖ := norm_pos_iff.mpr hη
  congr 1
  rw [real_inner_self_eq_norm_sq, ← Real.rpow_def_of_pos (by positivity),
    Real.rpow_mul (norm_nonneg _)]
  norm_cast

end Analytic

section Witness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phiPsi_ne_zero_of_mem_ball {ξ₀ ξ : V} {ρ : ℝ} (hρ : ρ ≤ ‖ξ₀‖) (hξ : ξ ∈ Metric.ball ξ₀ ρ) :
    ξ ≠ 0 := by
  rintro rfl
  rw [Metric.mem_ball, dist_zero_left] at hξ
  linarith

/-- The Schwartz function `u = 𝓕⁻ h` attached to a real Gevrey bump `h` supported in a ball avoiding
the origin, with its values at `0` and its sub-exponential decay. -/
theorem phiPsi_exists_schwartz_of_bump {r : ℝ} (hr : 1 < r) {s : ℝ} {h : V → ℝ}
    (hG : IsGevrey r univ (fun ξ => (h ξ : ℂ))) {ξ₀ : V} {ρ : ℝ} (hρ : ρ ≤ ‖ξ₀‖)
    (hsupp : tsupport h ⊆ Metric.ball ξ₀ ρ) :
    ∃ u : 𝓢(V, ℂ), 𝓕 (⇑u) = (fun ξ => (h ξ : ℂ)) ∧
      u 0 = ((∫ ξ, h ξ : ℝ) : ℂ) ∧
      fracLap s u 0 = ((∫ ξ, ‖ξ‖ ^ (2 * s) * h ξ : ℝ) : ℂ) ∧
      ∀ n : ℕ, PhiPsiDecay (1 / r) (fun x => ‖iteratedFDeriv ℝ n u x‖) ∧
        PhiPsiDecay (1 / r) (fun x => ‖iteratedFDeriv ℝ n (fracLap s u) x‖) := by
  set H : V → ℂ := fun ξ => (h ξ : ℂ)
  have hHsmooth : ContDiff ℝ ∞ H := contDiffOn_univ.mp hG.1
  have hcs : HasCompactSupport h :=
    IsCompact.of_isClosed_subset (isCompact_closedBall ξ₀ ρ) (isClosed_tsupport h)
      (hsupp.trans Metric.ball_subset_closedBall)
  have hHcs : HasCompactSupport H := hcs.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  have hHsupp : tsupport H ⊆ {ξ | ξ ≠ 0} := fun ξ hξ =>
    phiPsi_ne_zero_of_mem_ball hρ (hsupp (tsupport_comp_subset (g := ((↑) : ℝ → ℂ))
      Complex.ofReal_zero h hξ))
  let g : 𝓢(V, ℂ) := hHcs.toSchwartzMap hHsmooth
  let u : 𝓢(V, ℂ) := 𝓕⁻ g
  have hFu : 𝓕 (⇑u) = H := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    rfl
  have hu : (⇑u : V → ℂ) = 𝓕⁻ H := SchwartzMap.fourierInv_coe g
  have hLu : fracLap s ⇑u = 𝓕⁻ (fun ξ => ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * H ξ) := by
    rw [fracLap, hFu]
  refine ⟨u, hFu, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [hu, Real.fourierInv_eq]
    simp [H, integral_complex_ofReal]
  · rw [hLu, Real.fourierInv_eq, ← integral_complex_ofReal]
    simp [H]
  · obtain ⟨C, c, hC, hc, hb⟩ := remark_4_1 hr hG hHcs n
    exact ⟨C, c, hC, hc, fun x => by rw [hu]; exact hb x⟩
  · obtain ⟨C, c, hC, hc, hb⟩ :=
      remark_4_1_mul hr hG hHcs isOpen_ne hHsupp (phiPsi_analyticOnNhd_symbol s) n
    exact ⟨C, c, hC, hc, fun x => by rw [hLu]; exact hb x⟩

end Witness

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phiPsi_norm_bounds_of_mem_ball {ξ₀ ξ : V} {ρ : ℝ} (hξ : ξ ∈ Metric.ball ξ₀ ρ) :
    ‖ξ₀‖ - ρ < ‖ξ‖ ∧ ‖ξ‖ < ‖ξ₀‖ + ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  have h1 := norm_sub_norm_le ξ₀ ξ
  have h2 := norm_sub_norm_le ξ ξ₀
  rw [norm_sub_rev] at h1
  constructor <;> linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phiPsi_norm_bounds_of_mem_closedBall {ξ₀ ξ : V} {ρ : ℝ} (hξ : ξ ∈ Metric.closedBall ξ₀ ρ) :
    ‖ξ₀‖ - ρ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ ‖ξ₀‖ + ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hξ
  have h1 := norm_sub_norm_le ξ₀ ξ
  have h2 := norm_sub_norm_le ξ ξ₀
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-- Comparison of `∫ |ξ|^{2s} h` with `∫ h` for a nonnegative `h` supported in a ball. -/
theorem phiPsi_integral_symbol_bounds {h : V → ℝ} (hcont : Continuous h) (hnn : ∀ ξ, 0 ≤ h ξ)
    {ξ₀ : V} {ρ : ℝ} (hρ : ρ ≤ ‖ξ₀‖) (hsupp : tsupport h ⊆ Metric.ball ξ₀ ρ) {s : ℝ}
    (hs : 0 ≤ s) :
    (‖ξ₀‖ - ρ) ^ (2 * s) * ∫ ξ, h ξ ≤ ∫ ξ, ‖ξ‖ ^ (2 * s) * h ξ ∧
      ∫ ξ, ‖ξ‖ ^ (2 * s) * h ξ ≤ (‖ξ₀‖ + ρ) ^ (2 * s) * ∫ ξ, h ξ := by
  have hcs : HasCompactSupport h :=
    IsCompact.of_isClosed_subset (isCompact_closedBall ξ₀ ρ) (isClosed_tsupport h)
      (hsupp.trans Metric.ball_subset_closedBall)
  have hi : Integrable h := hcont.integrable_of_hasCompactSupport hcs
  have hcont' : Continuous (fun ξ : V => ‖ξ‖ ^ (2 * s) * h ξ) :=
    (continuous_norm.rpow_const (fun _ => Or.inr (by linarith))).mul hcont
  have hi' : Integrable (fun ξ : V => ‖ξ‖ ^ (2 * s) * h ξ) :=
    hcont'.integrable_of_hasCompactSupport hcs.mul_left
  have h2s : 0 ≤ 2 * s := by linarith
  constructor
  · rw [← integral_const_mul]
    refine integral_mono (hi.const_mul _) hi' fun ξ => ?_
    by_cases hξ : h ξ = 0
    · simp [hξ]
    · have hb := phiPsi_norm_bounds_of_mem_ball (hsupp (subset_tsupport h hξ))
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by linarith) hb.1.le h2s) (hnn ξ)
  · rw [← integral_const_mul]
    refine integral_mono hi' (hi.const_mul _) fun ξ => ?_
    by_cases hξ : h ξ = 0
    · simp [hξ]
    · have hb := phiPsi_norm_bounds_of_mem_ball (hsupp (subset_tsupport h hξ))
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hb.2.le h2s) (hnn ξ)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phiPsi_tsupport_lincomb_subset {h₁ h₂ : V → ℝ} (c₁ c₂ : ℂ) {K : Set V} (hK : IsClosed K)
    (h₁K : tsupport h₁ ⊆ K) (h₂K : tsupport h₂ ⊆ K) :
    tsupport (fun ξ => c₁ * (h₁ ξ : ℂ) + c₂ * (h₂ ξ : ℂ)) ⊆ K := by
  refine closure_minimal (fun ξ hξ => ?_) hK
  by_contra hξK
  have e₁ : h₁ ξ = 0 := image_eq_zero_of_notMem_tsupport fun h => hξK (h₁K h)
  have e₂ : h₂ ξ = 0 := image_eq_zero_of_notMem_tsupport fun h => hξK (h₂K h)
  exact hξ (by simp [e₁, e₂])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phiPsi_continuous_of_isGevrey {r : ℝ} {h : V → ℝ}
    (hG : IsGevrey r univ (fun ξ => (h ξ : ℂ))) : Continuous h := by
  have h' := Complex.continuous_re.comp (contDiffOn_univ.mp hG.1).continuous
  convert h' using 1
  funext ξ
  simp

/-- Proposition 4.2 on a finite-dimensional real inner product space containing a unit
vector `e`, assuming the existence of compactly supported Gevrey functions `G` (§4.1, cited). -/
theorem proposition_4_2_of_unit (G : GevreyBumps (V := V)) (e : V) (he : ‖e‖ = 1) {s δ : ℝ}
    (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ φ ψ : 𝓢(V, ℂ),
      (∃ K : Set V, IsCompact K ∧ K ⊆ {ξ | 1 < ‖ξ‖ ∧ ‖ξ‖ < 2} ∧
        tsupport (𝓕 (⇑φ)) ⊆ K ∧ tsupport (𝓕 (⇑ψ)) ⊆ K) ∧
      φ 0 = 1 ∧ fracLap s φ 0 = 0 ∧ ψ 0 = 0 ∧ fracLap s ψ 0 = 1 ∧
      ∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : V,
        ‖iteratedFDeriv ℝ n φ x‖ + ‖iteratedFDeriv ℝ n ψ x‖ +
          ‖iteratedFDeriv ℝ n (fracLap s φ) x‖ + ‖iteratedFDeriv ℝ n (fracLap s ψ) x‖ ≤
            C * Real.exp (-(c * ‖x‖ ^ δ)) := by
  -- the Gevrey order `r = 1/δ > 1`
  set r : ℝ := 1 / δ with hr_def
  have hr : 1 < r := by rw [hr_def, lt_div_iff₀ hδ0]; linarith
  have hrδ : 1 / r = δ := by rw [hr_def, one_div_one_div]
  -- two Gevrey bumps, given by `G`, supported near `(5/4) e` and `(7/4) e`
  set ξ₁ : V := (5 / 4 : ℝ) • e with hξ₁_def
  set ξ₂ : V := (7 / 4 : ℝ) • e with hξ₂_def
  have hξ₁ : ‖ξ₁‖ = 5 / 4 := by rw [hξ₁_def, norm_smul, he]; norm_num
  have hξ₂ : ‖ξ₂‖ = 7 / 4 := by rw [hξ₂_def, norm_smul, he]; norm_num
  have hρ : (0 : ℝ) < 1 / 8 := by norm_num
  have hρ₁ : (1 / 8 : ℝ) ≤ ‖ξ₁‖ := by rw [hξ₁]; norm_num
  have hρ₂ : (1 / 8 : ℝ) ≤ ‖ξ₂‖ := by rw [hξ₂]; norm_num
  obtain ⟨h₁, hG₁, hnn₁, hpos₁, hsupp₁⟩ := G hr ξ₁ hρ
  obtain ⟨h₂, hG₂, hnn₂, hpos₂, hsupp₂⟩ := G hr ξ₂ hρ
  obtain ⟨u₁, hFu₁, hu₁0, hLu₁0, hdec₁⟩ :=
    phiPsi_exists_schwartz_of_bump (s := s) hr hG₁ hρ₁ hsupp₁
  obtain ⟨u₂, hFu₂, hu₂0, hLu₂0, hdec₂⟩ :=
    phiPsi_exists_schwartz_of_bump (s := s) hr hG₂ hρ₂ hsupp₂
  -- the moments `A_j = ∫ h_j = u_j(0)`, `B_j = ∫ |ξ|^{2s} h_j = (-Δ)^s u_j(0)`
  have hcont₁ : Continuous h₁ := phiPsi_continuous_of_isGevrey hG₁
  have hcont₂ : Continuous h₂ := phiPsi_continuous_of_isGevrey hG₂
  have hcs₁ : HasCompactSupport h₁ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall ξ₁ (1 / 8)) (isClosed_tsupport h₁)
      (hsupp₁.trans Metric.ball_subset_closedBall)
  have hcs₂ : HasCompactSupport h₂ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall ξ₂ (1 / 8)) (isClosed_tsupport h₂)
      (hsupp₂.trans Metric.ball_subset_closedBall)
  set A₁ : ℝ := ∫ ξ, h₁ ξ
  set A₂ : ℝ := ∫ ξ, h₂ ξ
  set B₁ : ℝ := ∫ ξ, ‖ξ‖ ^ (2 * s) * h₁ ξ
  set B₂ : ℝ := ∫ ξ, ‖ξ‖ ^ (2 * s) * h₂ ξ
  have hA₁ : 0 < A₁ := Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcont₁ hcs₁
    (fun ξ => hnn₁ ξ) hpos₁.ne'
  have hA₂ : 0 < A₂ := Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcont₂ hcs₂
    (fun ξ => hnn₂ ξ) hpos₂.ne'
  have hB₁ : B₁ ≤ (11 / 8) ^ (2 * s) * A₁ := by
    have := (phiPsi_integral_symbol_bounds hcont₁ hnn₁ hρ₁ hsupp₁ hs.le).2
    rw [hξ₁] at this
    norm_num at this
    exact this
  have hB₂ : (13 / 8) ^ (2 * s) * A₂ ≤ B₂ := by
    have := (phiPsi_integral_symbol_bounds hcont₂ hnn₂ hρ₂ hsupp₂ hs.le).1
    rw [hξ₂] at this
    norm_num at this
    exact this
  have hgap : (11 / 8 : ℝ) ^ (2 * s) < (13 / 8) ^ (2 * s) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
  -- the determinant of the system
  set D : ℝ := A₁ * B₂ - A₂ * B₁ with hD_def
  have hD : 0 < D := by
    have k₁ := mul_le_mul_of_nonneg_left hB₂ hA₁.le
    have k₂ := mul_le_mul_of_nonneg_left hB₁ hA₂.le
    have k₃ : A₁ * A₂ * (11 / 8) ^ (2 * s) < A₁ * A₂ * (13 / 8) ^ (2 * s) :=
      mul_lt_mul_of_pos_left hgap (mul_pos hA₁ hA₂)
    rw [hD_def]
    nlinarith
  have hD' : D ≠ 0 := hD.ne'
  -- linearity of `u ↦ u`, `u ↦ (-Δ)^s u` and `u ↦ 𝓕 u` on `span {u₁, u₂}`
  have hcoe : ∀ a b : ℂ, (⇑(a • u₁ + b • u₂) : V → ℂ) = a • ⇑u₁ + b • ⇑u₂ := by
    intro a b
    simp
  have hlin : ∀ a b : ℂ,
      fracLap s ⇑(a • u₁ + b • u₂) = a • fracLap s ⇑u₁ + b • fracLap s ⇑u₂ := by
    intro a b
    rw [FunLike.coe_add, fracLap_add _ _ hs.le, FunLike.coe_smul, FunLike.coe_smul, fracLap_smul,
      fracLap_smul]
  have hval : ∀ a b : ℂ, (a • u₁ + b • u₂) 0 = a * A₁ + b * A₂ := by
    intro a b
    rw [hcoe]
    simp [hu₁0, hu₂0]
  have hLval : ∀ a b : ℂ, fracLap s ⇑(a • u₁ + b • u₂) 0 = a * B₁ + b * B₂ := by
    intro a b
    rw [hlin]
    simp [hLu₁0, hLu₂0]
  have hF : ∀ a b : ℂ,
      𝓕 (⇑(a • u₁ + b • u₂)) = fun ξ => a * (h₁ ξ : ℂ) + b * (h₂ ξ : ℂ) := by
    intro a b
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_add, FourierTransform.fourier_smul,
      FourierTransform.fourier_smul]
    ext ξ
    simp [SchwartzMap.fourier_coe, hFu₁, hFu₂]
  -- the Fourier support
  set K : Set V := Metric.closedBall ξ₁ (1 / 8) ∪ Metric.closedBall ξ₂ (1 / 8)
  have hK : IsCompact K := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hKU : K ⊆ {ξ | 1 < ‖ξ‖ ∧ ‖ξ‖ < 2} := by
    rintro ξ (hξ | hξ)
    · have hb := phiPsi_norm_bounds_of_mem_closedBall hξ
      rw [hξ₁] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · have hb := phiPsi_norm_bounds_of_mem_closedBall hξ
      rw [hξ₂] at hb
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have h₁K : tsupport h₁ ⊆ K :=
    hsupp₁.trans (Metric.ball_subset_closedBall.trans subset_union_left)
  have h₂K : tsupport h₂ ⊆ K :=
    hsupp₂.trans (Metric.ball_subset_closedBall.trans subset_union_right)
  -- `φ = (B₂ u₁ - B₁ u₂) / D` and `ψ = (-A₂ u₁ + A₁ u₂) / D`
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℂ, c = ((B₂ / D : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℂ, c = ((-B₁ / D : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨d₁, hd₁⟩ : ∃ c : ℂ, c = ((-A₂ / D : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ c : ℂ, c = ((A₁ / D : ℝ) : ℂ) := ⟨_, rfl⟩
  refine ⟨c₁ • u₁ + c₂ • u₂, d₁ • u₁ + d₂ • u₂,
    ⟨K, hK, hKU, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    exact phiPsi_tsupport_lincomb_subset _ _ hK.isClosed h₁K h₂K
  · rw [hF]
    exact phiPsi_tsupport_lincomb_subset _ _ hK.isClosed h₁K h₂K
  · rw [hval, hc₁, hc₂]
    have e : B₂ / D * A₁ + -B₁ / D * A₂ = 1 := by
      have e' : B₂ / D * A₁ + -B₁ / D * A₂ = (A₁ * B₂ - A₂ * B₁) / D := by ring
      rw [e', ← hD_def, div_self hD']
    exact_mod_cast e
  · rw [hLval, hc₁, hc₂]
    have e : B₂ / D * B₁ + -B₁ / D * B₂ = 0 := by
      field_simp
      ring
    exact_mod_cast e
  · rw [hval, hd₁, hd₂]
    have e : -A₂ / D * A₁ + A₁ / D * A₂ = 0 := by
      field_simp
      ring
    exact_mod_cast e
  · rw [hLval, hd₁, hd₂]
    have e : -A₂ / D * B₁ + A₁ / D * B₂ = 1 := by
      have e' : -A₂ / D * B₁ + A₁ / D * B₂ = (A₁ * B₂ - A₂ * B₁) / D := by ring
      rw [e', ← hD_def, div_self hD']
    exact_mod_cast e
  -- the decay estimates
  intro n
  obtain ⟨b₁u, b₁L⟩ := hdec₁ n
  obtain ⟨b₂u, b₂L⟩ := hdec₂ n
  have hsm₁ : ContDiff ℝ ∞ (⇑u₁ : V → ℂ) := u₁.smooth ⊤
  have hsm₂ : ContDiff ℝ ∞ (⇑u₂ : V → ℂ) := u₂.smooth ⊤
  have hL₁ : ContDiff ℝ ∞ (fracLap s ⇑u₁) := contDiff_fracLap u₁ hs.le
  have hL₂ : ContDiff ℝ ∞ (fracLap s ⇑u₂) := contDiff_fracLap u₂ hs.le
  obtain ⟨C, c, hC, hc, hbd⟩ :=
    ((((b₁u.const_mul (norm_nonneg c₁)).add (b₂u.const_mul (norm_nonneg c₂))).add
      ((b₁u.const_mul (norm_nonneg d₁)).add (b₂u.const_mul (norm_nonneg d₂)))).add
      ((b₁L.const_mul (norm_nonneg c₁)).add (b₂L.const_mul (norm_nonneg c₂)))).add
      ((b₁L.const_mul (norm_nonneg d₁)).add (b₂L.const_mul (norm_nonneg d₂)))
  refine ⟨C, c, hC, hc, fun x => ?_⟩
  rw [← hrδ]
  refine le_trans ?_ (hbd x)
  rw [hlin, hlin, hcoe, hcoe]
  exact add_le_add (add_le_add (add_le_add
    (phiPsi_norm_iteratedFDeriv_lincomb_le hsm₁ hsm₂ c₁ c₂ n x)
    (phiPsi_norm_iteratedFDeriv_lincomb_le hsm₁ hsm₂ d₁ d₂ n x))
    (phiPsi_norm_iteratedFDeriv_lincomb_le hL₁ hL₂ c₁ c₂ n x))
    (phiPsi_norm_iteratedFDeriv_lincomb_le hL₁ hL₂ d₁ d₂ n x)

end Main

/-- **Proposition 4.2** (`prop:phi-psi`), assuming the existence of compactly supported Gevrey
functions `G` (§4.1, cited). Let `s > 0`, `U = {ξ ∈ ℝ^d : 1 < |ξ| < 2}`, `0 < δ < 1`.
There are `φ, ψ ∈ 𝒮(ℝ^d)` with `supp φ̂ ∪ supp ψ̂ ⋐ U`, `φ(0) = 1`, `(-Δ)^s φ(0) = 0`,
`ψ(0) = 0`, `(-Δ)^s ψ(0) = 1` (4.1), and for every `n` constants `C_n, c_n > 0` with
`|D^n φ(x)| + |D^n ψ(x)| + |D^n (-Δ)^s φ(x)| + |D^n (-Δ)^s ψ(x)| ≤ C_n e^{-c_n |x|^δ}`. -/
theorem proposition_4_2 {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d)))
    (hd : 1 ≤ d) {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ φ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K ⊆ {ξ | 1 < ‖ξ‖ ∧ ‖ξ‖ < 2} ∧
        tsupport (𝓕 (⇑φ)) ⊆ K ∧ tsupport (𝓕 (⇑ψ)) ⊆ K) ∧
      φ 0 = 1 ∧ fracLap s φ 0 = 0 ∧ ψ 0 = 0 ∧ fracLap s ψ 0 = 1 ∧
      ∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ n φ x‖ + ‖iteratedFDeriv ℝ n ψ x‖ +
          ‖iteratedFDeriv ℝ n (fracLap s φ) x‖ + ‖iteratedFDeriv ℝ n (fracLap s ψ) x‖ ≤
            C * Real.exp (-(c * ‖x‖ ^ δ)) := by
  exact proposition_4_2_of_unit G (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
    (EuclideanSpace.orthonormal_single.1 _) hs hδ0 hδ1

end FLUP
