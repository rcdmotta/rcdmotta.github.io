import FractionalLaplacianUP.Sec3.Hilbert
import FractionalLaplacianUP.Sec5.DeBranges.Construction
import FractionalLaplacianUP.Sec5.HalfLaplacian

/-!
# Theorem 1.4 and Corollary 1.5 (ii): real-analytic non-uniqueness at the power scale

The statements only involve Schwartz functions, real analyticity, densities and the Hilbert
transform, and they are stated exactly. Their proofs (Sections 5.3–5.4) use five results from the
literature: the reproducing kernel of de Branges spaces, the correspondence between meromorphic inner
functions and de Branges spaces, Theorem A (Marzo–Nitzan–Olsen), Theorem B (Fricain–Mashreghi) and
the Paley–Wiener theorem for `H²(ℂ₊)`. These are collected in `DeBranges.Toolbox` and enter both
theorems as an explicit hypothesis `T : DeBranges.Toolbox`; they are not axioms. Everything else is
proved. Both theorems are therefore **verified modulo cited results**.
-/

open MeasureTheory Filter Topology Set Complex Real
open scoped FourierTransform ENNReal NNReal SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-- The space `𝒮_{𝐇}^{p,q}(ℝ)` of Corollary 1.5 (ii): Schwartz `f` with
`sup |f| e^{c|x|^p} + sup |𝐇 f| e^{c|x|^q} < ∞` for some `c > 0`. -/
def GSHilbert (p q : ℝ) : Set (ℝ → ℂ) :=
  {f | f ∈ schwartzClass ℝ ∧ ∃ c > 0, ∃ C : ℝ, ∀ x : ℝ,
    ‖f x‖ * Real.exp (c * |x| ^ p) ≤ C ∧ ‖hilbertTransform f x‖ * Real.exp (c * |x| ^ q) ≤ C}

/-- `𝓗(ℝ)`: real-analytic functions on `ℝ` (§2.1). -/
def realAnalytic : Set (ℝ → ℂ) := {f | AnalyticOnNhd ℝ f univ}

/-- `t^p ≤ 1 + t^r` for `t ≥ 0` and `0 ≤ p ≤ r`. -/
private lemma rpow_le_one_add_rpow {p r t : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) (ht : 0 ≤ t) :
    t ^ p ≤ 1 + t ^ r := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 := Real.rpow_le_one ht ht1 hp
    have h2 := Real.rpow_nonneg ht r
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le ht1.le hpr
    linarith

/-- A bound with the weight `e^{c t^r}` gives a bound with the weight `e^{c t^p}` for `p ≤ r`. -/
private lemma mul_exp_le_of_le {p r c t a C : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (h : a * Real.exp (c * t ^ r) ≤ C) :
    a * Real.exp (c * t ^ p) ≤ Real.exp c * C := by
  have h1 := mul_le_mul_of_nonneg_left (rpow_le_one_add_rpow hp hpr ht) hc
  have h2 : Real.exp (c * t ^ p) ≤ Real.exp c * Real.exp (c * t ^ r) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc a * Real.exp (c * t ^ p) ≤ a * (Real.exp c * Real.exp (c * t ^ r)) :=
        mul_le_mul_of_nonneg_left h2 ha
    _ = Real.exp c * (a * Real.exp (c * t ^ r)) := by ring
    _ ≤ Real.exp c * C := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- If `supp ĥ ⊆ [0, ∞)`, then `𝐇 h = -i h`. -/
private lemma hilbertTransform_eq_neg_I_mul (h : 𝓢(ℝ, ℂ))
    (hF : ∀ ξ : ℝ, ξ < 0 → 𝓕 (⇑h) ξ = 0) (x : ℝ) : hilbertTransform (⇑h) x = -I * h x := by
  -- `𝐇 h(x) = ∫ e^{2πiξx} (-i sgn ξ) ĥ(ξ) dξ`, and `sgn ξ ĥ(ξ) = ĥ(ξ)` for `ξ ≠ 0`
  rw [Hilbert.hilbertTransform_eq_integral, Hilbert.fourier_inversion h x, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with ξ hξ
  rcases lt_or_gt_of_ne hξ with hneg | hpos
  · rw [hF ξ hneg]
    simp
  · rw [Real.sign_of_pos hpos]
    push_cast
    ring

/-- **Theorem 1.4** (`thm:debranges-nup`), assuming the cited results `T` and `G`. Let
`0 < α, p, q < 1` and `Λ, M ⊆ ℝ` discrete with `D^+_{G_α}(Λ), D^+_{G_α}(M) < ∞`. Then `(Λ, M)` is
a `NUP_{1/2}` for `𝒮_{1/2}^{p,q}(ℝ) ∩ 𝓗(ℝ)`. -/
theorem theorem_1_4 (T : DeBranges.Toolbox) (G : GevreyBumps (V := ℝ)) {α p q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) {Λ M : Set ℝ} (hΛ : IsDiscreteSet Λ)
    (hM : IsDiscreteSet M) (hDΛ : upperDensity (Gfun α) Λ < ⊤)
    (hDM : upperDensity (Gfun α) M < ⊤) :
    IsNonUniquenessPair (GSspace (1 / 2) p q ∩ realAnalytic) (fracLap (1 / 2)) Λ M := by
  obtain ⟨h, hne, hA, hF, hz, c, hc, C, hC⟩ := DeBranges.exists_double_zero_function T G hα0 hα1
    (lt_max_of_lt_left hp0) (max_lt hp1 hq1) hΛ hM hDΛ hDM
  -- `(-Δ)^{1/2} h = h'/(2πi)`, since `supp ĥ ⊆ [0, ∞)`
  have hfrac : ∀ x, fracLap (1 / 2) (⇑h) x = deriv (⇑h) x / (2 * π * I) :=
    halfLaplacian_of_fourier_support_nonneg h hF
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  have hfrac_le : ∀ x, ‖fracLap (1 / 2) (⇑h) x‖ ≤ ‖deriv (⇑h) x‖ := by
    intro x
    rw [hfrac x, norm_div, h2π]
    exact div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])
  intro hUP
  apply hne
  refine hUP (⇑h) ⟨⟨⟨h, rfl⟩, ?_, c, hc, Real.exp c * C, fun x => ⟨?_, ?_⟩⟩, hA⟩
    (fun x hx => (hz x (Or.inl hx)).1) (fun x hx => ?_)
  · refine ⟨(2 * π * I)⁻¹ • SchwartzMap.derivCLM ℝ ℂ h, ?_⟩
    funext x
    show ((2 * π * I)⁻¹ • SchwartzMap.derivCLM ℝ ℂ h : 𝓢(ℝ, ℂ)) x = fracLap (1 / 2) (⇑h) x
    rw [hfrac x]
    simp [SchwartzMap.derivCLM_apply, div_eq_inv_mul]
  · rw [Real.norm_eq_abs]
    exact mul_exp_le_of_le hp0.le (le_max_left p q) hc.le (abs_nonneg x) (norm_nonneg _) (hC x).1
  · rw [Real.norm_eq_abs]
    refine mul_exp_le_of_le hq0.le (le_max_right p q) hc.le (abs_nonneg x) (norm_nonneg _) ?_
    exact (mul_le_mul_of_nonneg_right (hfrac_le x) (Real.exp_pos _).le).trans (hC x).2
  · rw [hfrac x, (hz x (Or.inr hx)).2, zero_div]

/-- **Corollary 1.5 (ii)** (`cor:HT`, item `item:2-HT`), assuming the cited results `T` and `G`.
Under the hypotheses of Theorem 1.4, `(Λ, M)` is a `NUP_{𝐇}` for `𝒮_{𝐇}^{p,q}(ℝ) ∩ 𝓗(ℝ)`. -/
theorem corollary_1_5_ii (T : DeBranges.Toolbox) (G : GevreyBumps (V := ℝ)) {α p q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) {Λ M : Set ℝ} (hΛ : IsDiscreteSet Λ)
    (hM : IsDiscreteSet M) (hDΛ : upperDensity (Gfun α) Λ < ⊤)
    (hDM : upperDensity (Gfun α) M < ⊤) :
    IsNonUniquenessPair (GSHilbert p q ∩ realAnalytic) hilbertTransform Λ M := by
  obtain ⟨h, hne, hA, hF, hz, c, hc, C, hC⟩ := DeBranges.exists_double_zero_function T G hα0 hα1
    (lt_max_of_lt_left hp0) (max_lt hp1 hq1) hΛ hM hDΛ hDM
  -- `𝐇 h = -i h`, since `supp ĥ ⊆ [0, ∞)`
  have hH := hilbertTransform_eq_neg_I_mul h hF
  intro hUP
  apply hne
  refine hUP (⇑h) ⟨⟨⟨h, rfl⟩, c, hc, Real.exp c * C, fun x => ⟨?_, ?_⟩⟩, hA⟩
    (fun x hx => (hz x (Or.inl hx)).1) (fun x hx => ?_)
  · exact mul_exp_le_of_le hp0.le (le_max_left p q) hc.le (abs_nonneg x) (norm_nonneg _) (hC x).1
  · rw [hH x, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact mul_exp_le_of_le hq0.le (le_max_right p q) hc.le (abs_nonneg x) (norm_nonneg _) (hC x).1
  · rw [hH x, (hz x (Or.inr hx)).1, mul_zero]

end FLUP
