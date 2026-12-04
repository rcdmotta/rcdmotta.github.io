import FractionalLaplacianUP.Fourier.Basic

/-!
# Holomorphic extension of Fourier transforms along lines

If `|f(x)| ≤ C e^{-a|x|}`, then `t ↦ 𝓕 f(t ξ)` extends holomorphically to a strip around `ℝ`
(the analyticity input of Section 3.2, used one complex line at a time).

The extension is `F z = ∫ e^{-2πi z ⟨x, ξ⟩} f(x) dx`; it is holomorphic by differentiation under
the integral sign, the derivative of the integrand being dominated on a thinner strip
`|Im z| < b` by a multiple of `(1 + |x|) e^{-κ|x|}` with `κ = a - 2π b |ξ| > 0`.
-/

open MeasureTheory Filter Topology Set Complex Real
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- On a finite-dimensional space, `x ↦ (1 + ‖x‖) e^{-κ‖x‖}` is integrable for `κ > 0`: it is
bounded by a multiple of `(1 + ‖x‖)^{-(dim V + 1)}`. -/
theorem integrable_one_add_norm_mul_exp_neg_mul_norm {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : V => (1 + ‖x‖) * Real.exp (-(κ * ‖x‖))) := by
  set d : ℕ := Module.finrank ℝ V with hd
  set N : ℕ := d + 2 with hN
  set M : ℝ := N.factorial * Real.exp κ / κ ^ N with hM
  have hr : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hint := (integrable_one_add_norm (E := V) (μ := volume) hr).const_mul M
  refine hint.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  have hu : 0 < 1 + ‖x‖ := by positivity
  -- `(1 + ‖x‖)^N ≤ M e^{κ‖x‖}`, from `y^N / N! ≤ e^y` with `y = κ (1 + ‖x‖)`
  have hpow : (1 + ‖x‖) ^ N ≤ M * Real.exp (κ * ‖x‖) := by
    have h := Real.pow_div_factorial_le_exp (κ * (1 + ‖x‖)) (mul_nonneg hκ.le hu.le) N
    have hexp : Real.exp (κ * (1 + ‖x‖)) = Real.exp κ * Real.exp (κ * ‖x‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, mul_pow, div_le_iff₀ (by positivity)] at h
    rw [hM, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos κ, Real.exp_pos (κ * ‖x‖)]
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hu.le,
    show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hupos : 0 < (1 + ‖x‖) ^ (d + 1) := by positivity
  calc (1 + ‖x‖) * Real.exp (-(κ * ‖x‖))
      = (1 + ‖x‖) ^ N * Real.exp (-(κ * ‖x‖)) * ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
        rw [hN]; field_simp; ring
    _ ≤ (M * Real.exp (κ * ‖x‖)) * Real.exp (-(κ * ‖x‖)) * ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
        gcongr
    _ = M * ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
        rw [mul_assoc M, ← Real.exp_add]; simp

/-- Analyticity along lines: if `|f(x)| ≤ C e^{-a|x|}`, then for every `ξ` the function
`t ↦ 𝓕 f(t ξ)` is the restriction to `ℝ` of a function holomorphic on the strip
`{z : |Im z| |ξ| < a/(2π)}`. -/
theorem exists_holomorphic_fourier_line {f : V → ℂ} (hf : Continuous f) {a C : ℝ} (ha : 0 < a)
    (hdec : ∀ x : V, ‖f x‖ ≤ C * Real.exp (-(a * ‖x‖))) (ξ : V) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | |z.im| * ‖ξ‖ < a / (2 * π)} ∧
      ∀ t : ℝ, F t = 𝓕 f (t • ξ) := by
  have hC : 0 ≤ C := by
    have h0 := hdec 0
    simp only [norm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  -- the integrand `G z x = e^{-2πi z ⟨x, ξ⟩} f(x)` and its `z`-derivative `G' z x`
  set G : ℂ → V → ℂ := fun z x => cexp (-(2 * π * I) * z * (⟪x, ξ⟫ : ℂ)) * f x with hG
  set G' : ℂ → V → ℂ := fun z x =>
    (-(2 * π * I) * (⟪x, ξ⟫ : ℂ)) * cexp (-(2 * π * I) * z * (⟪x, ξ⟫ : ℂ)) * f x with hG'
  have hGcont : ∀ z, Continuous (G z) := fun z => by
    simp only [hG]; fun_prop
  have hG'cont : ∀ z, Continuous (G' z) := fun z => by
    simp only [hG']; fun_prop
  refine ⟨fun z => ∫ x, G z x, ?_, ?_⟩
  · intro z₀ hz₀
    have hz₀' : |z₀.im| * ‖ξ‖ < a / (2 * π) := hz₀
    -- a thinner strip `S = {|Im z| < b}` around `z₀`, still inside the strip of the statement
    set g := a / (2 * π) - |z₀.im| * ‖ξ‖ with hg
    have hgpos : 0 < g := by linarith
    set b := |z₀.im| + g / (‖ξ‖ + 1) with hb
    have hb0 : |z₀.im| < b := by
      have : 0 < g / (‖ξ‖ + 1) := by positivity
      linarith
    have hbξ : b * ‖ξ‖ < a / (2 * π) := by
      have h1 : g / (‖ξ‖ + 1) * ‖ξ‖ < g := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg ξ]
      calc b * ‖ξ‖ = |z₀.im| * ‖ξ‖ + g / (‖ξ‖ + 1) * ‖ξ‖ := by rw [hb]; ring
        _ < |z₀.im| * ‖ξ‖ + g := by linarith
        _ = a / (2 * π) := by rw [hg]; ring
    set κ := a - 2 * π * b * ‖ξ‖ with hκ
    have hκpos : 0 < κ := by
      have h2π : (0 : ℝ) < 2 * π := by positivity
      have := mul_lt_mul_of_pos_left hbξ h2π
      rw [mul_div_cancel₀ _ h2π.ne'] at this
      rw [hκ]; nlinarith
    set S := {z : ℂ | |z.im| < b} with hS_def
    have hS : S ∈ 𝓝 z₀ :=
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds hb0
    -- `|e^{-2πi z ⟨x, ξ⟩} f(x)| ≤ C e^{-κ|x|}` on `S`
    have hexp : ∀ z ∈ S, ∀ x : V,
        ‖cexp (-(2 * π * I) * z * (⟪x, ξ⟫ : ℂ))‖ * ‖f x‖ ≤ C * Real.exp (-(κ * ‖x‖)) := by
      intro z hz x
      have hz' : |z.im| < b := hz
      rw [Complex.norm_exp]
      have hre : (-(2 * π * I) * z * (⟪x, ξ⟫ : ℂ)).re = 2 * π * z.im * ⟪x, ξ⟫ := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have h1 : 2 * π * z.im * ⟪x, ξ⟫ ≤ 2 * π * b * ‖ξ‖ * ‖x‖ := by
        have h2 : z.im * ⟪x, ξ⟫ ≤ |z.im| * |⟪x, ξ⟫| := by
          rw [← abs_mul]; exact le_abs_self _
        have h3 : |⟪x, ξ⟫| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
        have h4 : |z.im| * |⟪x, ξ⟫| ≤ b * (‖x‖ * ‖ξ‖) :=
          mul_le_mul hz'.le h3 (abs_nonneg _) (by linarith [abs_nonneg z.im])
        have h2π : (0 : ℝ) < 2 * π := by positivity
        have := mul_le_mul_of_nonneg_left (h2.trans h4) h2π.le
        nlinarith
      calc Real.exp (2 * π * z.im * ⟪x, ξ⟫) * ‖f x‖
          ≤ Real.exp (2 * π * b * ‖ξ‖ * ‖x‖) * (C * Real.exp (-(a * ‖x‖))) := by
            gcongr
            exact hdec x
        _ = C * Real.exp (-(κ * ‖x‖)) := by
            rw [mul_left_comm, ← Real.exp_add, hκ]; ring_nf
    have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) volume :=
      Eventually.of_forall fun z => (hGcont z).aestronglyMeasurable
    have hint0 : Integrable (G z₀) volume := by
      refine ((integrable_one_add_norm_mul_exp_neg_mul_norm (V := V) hκpos).const_mul C).mono'
        (hGcont z₀).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have := hexp z₀ (mem_of_mem_nhds hS) x
      rw [hG, norm_mul]
      refine this.trans ?_
      have : Real.exp (-(κ * ‖x‖)) ≤ (1 + ‖x‖) * Real.exp (-(κ * ‖x‖)) := by
        have := norm_nonneg x
        nlinarith [Real.exp_pos (-(κ * ‖x‖))]
      nlinarith
    -- domination of the derivative on `S`
    have hbound : ∀ᵐ x ∂(volume : Measure V), ∀ z ∈ S,
        ‖G' z x‖ ≤ 2 * π * ‖ξ‖ * C * ((1 + ‖x‖) * Real.exp (-(κ * ‖x‖))) := by
      refine Eventually.of_forall fun x z hz => ?_
      have h1 := hexp z hz x
      have h2 : ‖(-(2 * π * I) * (⟪x, ξ⟫ : ℂ))‖ ≤ 2 * π * ‖ξ‖ * (1 + ‖x‖) := by
        have hn : ‖(-(2 * π * I) * (⟪x, ξ⟫ : ℂ))‖ = 2 * π * |⟪x, ξ⟫| := by
          simp [abs_of_pos Real.pi_pos]
        rw [hn]
        have h3 : |⟪x, ξ⟫| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
        have h2π : (0 : ℝ) < 2 * π := by positivity
        have := norm_nonneg ξ
        nlinarith
      rw [hG', norm_mul, norm_mul, mul_assoc]
      calc ‖(-(2 * π * I) * (⟪x, ξ⟫ : ℂ))‖ *
            (‖cexp (-(2 * π * I) * z * (⟪x, ξ⟫ : ℂ))‖ * ‖f x‖)
          ≤ (2 * π * ‖ξ‖ * (1 + ‖x‖)) * (C * Real.exp (-(κ * ‖x‖))) := by
            gcongr
        _ = 2 * π * ‖ξ‖ * C * ((1 + ‖x‖) * Real.exp (-(κ * ‖x‖))) := by ring
    have hbint : Integrable (fun x : V =>
        2 * π * ‖ξ‖ * C * ((1 + ‖x‖) * Real.exp (-(κ * ‖x‖)))) volume :=
      (integrable_one_add_norm_mul_exp_neg_mul_norm hκpos).const_mul _
    have hdiff : ∀ᵐ x ∂(volume : Measure V), ∀ z ∈ S, HasDerivAt (G · x) (G' z x) z := by
      refine Eventually.of_forall fun x z _ => ?_
      have h1 : HasDerivAt (fun w : ℂ => -(2 * π * I) * w * (⟪x, ξ⟫ : ℂ))
          (-(2 * π * I) * 1 * (⟪x, ξ⟫ : ℂ)) z :=
        ((hasDerivAt_id z).const_mul (-(2 * π * I))).mul_const _
      have h2 := (h1.cexp).mul_const (f x)
      convert h2 using 1
      simp only [hG']
      ring
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hmeas hint0
      (hG'cont z₀).aestronglyMeasurable hbound hbint hdiff
    exact key.2.differentiableAt.differentiableWithinAt
  · -- on the real line, `F t` is the Fourier integral at `t ξ`
    intro t
    simp only [hG]
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_right, smul_eq_mul]
    push_cast
    ring_nf

end FLUP
