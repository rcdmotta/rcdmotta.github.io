import FractionalLaplacianUP.Fourier.Basic
import FractionalLaplacianUP.Fourier.Holomorphic
import FractionalLaplacianUP.Sec3.ZerosDecay
import FractionalLaplacianUP.Sec3.Flatness
import FractionalLaplacianUP.Sec3.PowerDecay

/-!
# Section 3.2: proof of Theorem 1.1

Both parts share the Fourier mechanism:

1. zeros of `f` on `Λ` with `D^-_{Φ_{1,c}}(Λ) > 0` give `|f(x)| ≲ e^{-|x|/(2c)}`
   (Proposition 3.2 with `σ = 1`), hence `t ↦ 𝓕 f(t ξ)` extends holomorphically to a strip;
2. zeros of `(-Δ)^s f` on `M` give enough decay of `(-Δ)^s f` (Proposition 3.2 for part (i),
   Proposition 3.4 for part (ii)) for `𝓕((-Δ)^s f)` to be `C^∞`;
3. the multiplier identity `𝓕((-Δ)^s f)(ξ) = |ξ|^{2s} 𝓕 f(ξ)` and Lemma 3.5 make every line
   `t ↦ 𝓕 f(t ξ)` flat at `t = 0`;
4. analytic continuation along each line gives `𝓕 f ≡ 0`, and Fourier inversion gives `f ≡ 0`.

Formal route versus the paper: the theorem is stated for `𝒮(ℝ^d)` and `(-Δ)^s` is defined by
(2.2), so the multiplier identity follows from Fourier inversion as soon as `(-Δ)^s f ∈ L¹`; the
Gaussian regularization `ψ = f * e^{-π|x|²}` of the paper (needed there for `X_{s,σ}`) is not
used.  Analyticity is used along complex lines `z ↦ 𝓕 f(z ξ)` (one complex variable) instead of
on the tube `{|Im z| < θ/(4π c₁)} ⊆ ℂ^d`; this gives the same conclusion.

Proposition 3.2 is stated for discrete zero sets.  For the version
`uniquenessPair_of_lowerDensity_Phi` without discreteness hypotheses, a set of positive lower
`Φ_{α,c}`-density is first replaced by a discrete subset of positive lower `Φ_{α,c}`-density: the
preimage of a maximal `1`-separated subset of its image
(`TheoremUP.exists_discrete_subset_lowerDensity`); a covering argument bounds the density of the
subset from below.
-/

open MeasureTheory Filter Topology Set Real
open scoped FourierTransform ENNReal NNReal SchwartzMap ContDiff

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace TheoremUP

/-- The complex iterated derivatives of a function holomorphic on an open set containing `ℝ`
restrict to the real iterated derivatives of its restriction to `ℝ`. -/
lemma iteratedDeriv_ofReal_eq {F : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hF : DifferentiableOn ℂ F S) (hR : ∀ t : ℝ, (t : ℂ) ∈ S) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun t : ℝ => F t) t = iteratedDeriv k F t := by
  have han : AnalyticOnNhd ℂ F S := hF.analyticOnNhd hS
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have : iteratedDeriv k (fun t : ℝ => F t) = fun t : ℝ => iteratedDeriv k F t := funext ih
    rw [this]
    have hd : DifferentiableAt ℂ (iteratedDeriv k F) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((han.iterated_deriv k) _ (hR t)).differentiableAt
    exact (hd.hasDerivAt.comp_ofReal).deriv

/-- Core of the proof of Theorem 1.1: if `f` decays exponentially and `|ξ|^{2s} 𝓕 f` is `C^∞`,
then `𝓕 f` vanishes on every line `t ↦ t ξ`, `ξ ≠ 0`.  The line `t ↦ 𝓕 f(t ξ)` is flat at `0`
by Lemma 3.5 and extends holomorphically to a strip, so it vanishes by analytic continuation. -/
lemma fourier_smul_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : 𝓢(V, ℂ)) {a C : ℝ} (ha : 0 < a) (hdec : ∀ x : V, ‖f x‖ ≤ C * Real.exp (-(a * ‖x‖)))
    (hsym : ContDiff ℝ ∞ (fracSymbol s f)) {ξ : V} (hξ : ξ ≠ 0) (t : ℝ) :
    𝓕 (⇑f) (t • ξ) = 0 := by
  obtain ⟨F, hFd, hFt⟩ := exists_holomorphic_fourier_line f.continuous ha hdec ξ
  set S : Set ℂ := {z : ℂ | |z.im| * ‖ξ‖ < a / (2 * π)} with hS_def
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hK : 0 < a / (2 * π) := by positivity
  have hSopen : IsOpen S :=
    isOpen_lt ((continuous_abs.comp Complex.continuous_im).mul continuous_const) continuous_const
  have hR : ∀ t : ℝ, (t : ℂ) ∈ S := fun t => by simp [S, hK]
  -- the restriction `g t = 𝓕 f (t ξ)` of `F` to the real axis
  set g : ℝ → ℂ := fun t => F t with hg_def
  have hg_eq : ∀ t, g t = 𝓕 (⇑f) (t • ξ) := hFt
  have hg_smooth : ContDiff ℝ ∞ g := by
    have h1 : ContDiffOn ℝ ∞ F S := (hFd.contDiffOn hSopen).restrict_scalars ℝ
    exact h1.comp_contDiff Complex.ofRealCLM.contDiff hR
  -- `|t|^{2s} g(t) = |ξ|^{-2s} 𝓕((-Δ)^s f)(t ξ)` is smooth
  have hgK : ContDiff ℝ ∞ (fun t => ((|t| ^ (2 * s) : ℝ) : ℂ) * g t) := by
    have hpos : 0 < ‖ξ‖ ^ (2 * s) := Real.rpow_pos_of_pos hξpos _
    have heq : (fun t => ((|t| ^ (2 * s) : ℝ) : ℂ) * g t) =
        fun t => (((‖ξ‖ ^ (2 * s))⁻¹ : ℝ) : ℂ) * fracSymbol s f (t • ξ) := by
      funext t
      simp only [fracSymbol, hg_eq, norm_smul, Real.norm_eq_abs]
      rw [Real.mul_rpow (abs_nonneg t) (norm_nonneg ξ)]
      have hc : ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp
    rw [heq]
    exact contDiff_const.mul (hsym.comp (contDiff_id.smul contDiff_const))
  -- flatness (Lemma 3.5): all complex derivatives of `F` vanish at `0`
  have hflat : ∀ k : ℕ, iteratedDeriv k F 0 = 0 := by
    intro k
    have := (flat_of_abs_rpow_mul_smooth hs0 hs1 univ_mem hg_smooth.contDiffOn
      hgK.contDiffOn k).1
    rw [iteratedDeriv_ofReal_eq hSopen hFd hR k 0] at this
    simpa using this
  -- hence `F = 0` near `0` (Taylor expansion on a disc inside the strip)
  set r : ℝ := a / (2 * π) / ‖ξ‖ with hr
  have hrpos : 0 < r := by positivity
  have hball : Metric.ball (0 : ℂ) r ⊆ S := by
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    show |z.im| * ‖ξ‖ < a / (2 * π)
    calc |z.im| * ‖ξ‖ ≤ ‖z‖ * ‖ξ‖ := by gcongr; exact Complex.abs_im_le_norm z
      _ < r * ‖ξ‖ := by gcongr
      _ = a / (2 * π) := by rw [hr]; field_simp
  have hzero_near : F =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrpos] with z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hFd.mono hball)]
    simp [hflat]
  -- identity theorem on the (convex) strip
  have hSconv : Convex ℝ S := by
    have : S = {z : ℂ | z.im < a / (2 * π) / ‖ξ‖} ∩ {z : ℂ | -(a / (2 * π) / ‖ξ‖) < z.im} := by
      ext z
      simp only [S, mem_ofPred_eq, mem_inter_iff]
      rw [← lt_div_iff₀ hξpos, abs_lt]
      tauto
    rw [this]
    exact (convex_halfSpace_im_lt _).inter (convex_halfSpace_im_gt _)
  have h0S : (0 : ℂ) ∈ S := by simpa using hR 0
  have hFS : EqOn F 0 S :=
    (hFd.analyticOnNhd hSopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hSconv.isPreconnected h0S hzero_near
  rw [← hFt]
  exact hFS (hR t)

end TheoremUP

/-- Common final step of both parts: if a Schwartz function decays exponentially and the
Fourier transform of `(-Δ)^s f` is `C^∞` with `(-Δ)^s f ∈ L¹`, then `f = 0`. -/
theorem eq_zero_of_exp_decay_of_smooth [Nontrivial V] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : 𝓢(V, ℂ)) {a C : ℝ} (ha : 0 < a) (hdec : ∀ x : V, ‖f x‖ ≤ C * Real.exp (-(a * ‖x‖)))
    (hint : Integrable (fracLap s f)) (hsmooth : ContDiff ℝ ∞ (𝓕 (fracLap s f))) :
    (⇑f : V → ℂ) = 0 := by
  have hsym : ContDiff ℝ ∞ (fracSymbol s f) := by
    rw [← fourier_fracLap f hs0.le hint]; exact hsmooth
  apply schwartz_eq_zero_of_fourier_eq_zero
  intro ξ
  by_cases hξ : ξ = 0
  · obtain ⟨η, hη⟩ := exists_ne (0 : V)
    simpa [hξ] using TheoremUP.fourier_smul_eq_zero hs0 hs1 f ha hdec hsym hη 0
  · simpa using TheoremUP.fourier_smul_eq_zero hs0 hs1 f ha hdec hsym hξ 1

namespace TheoremUP

/-! ### Decay estimates -/

/-- `e^{-b t^β} ≤ K (1+t)^{-N}` on `[0, ∞)`. -/
lemma exp_neg_mul_rpow_le {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-(b * t ^ β)) ≤ K * (1 + t) ^ (-(N : ℝ)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (N : ℝ) ≤ β * M := by
    obtain ⟨M, hM⟩ := exists_nat_ge ((N : ℝ) / β)
    exact ⟨M, by rwa [div_le_iff₀' hβ] at hM⟩
  set K : ℝ := 2 ^ N * (1 + (M.factorial : ℝ) / b ^ M) with hK
  refine ⟨K, by positivity, fun t ht => ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hE : 1 ≤ Real.exp (b * t ^ β) := Real.one_le_exp (by positivity)
  have key : (1 + t) ^ N ≤ K * Real.exp (b * t ^ β) := by
    rcases le_total t 1 with h | h
    · calc (1 + t) ^ N ≤ 2 ^ N := by gcongr; linarith
        _ = 2 ^ N * 1 * 1 := by ring
        _ ≤ 2 ^ N * (1 + (M.factorial : ℝ) / b ^ M) * Real.exp (b * t ^ β) := by
          gcongr
          · have : 0 ≤ (M.factorial : ℝ) / b ^ M := by positivity
            linarith
    · have h2 : (1 + t) ^ N ≤ 2 ^ N * t ^ N := by
        rw [← mul_pow]; gcongr; linarith
      have h3 : t ^ N ≤ (t ^ β) ^ M := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht]
        exact Real.rpow_le_rpow_of_exponent_le h hM
      have h4 : (t ^ β) ^ M ≤ (M.factorial : ℝ) / b ^ M * Real.exp (b * t ^ β) := by
        have := Real.pow_div_factorial_le_exp (x := b * t ^ β) (by positivity) M
        rw [mul_pow, div_le_iff₀ (by positivity)] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [this]
      calc (1 + t) ^ N ≤ 2 ^ N * t ^ N := h2
        _ ≤ 2 ^ N * ((M.factorial : ℝ) / b ^ M * Real.exp (b * t ^ β)) := by gcongr; linarith
        _ ≤ 2 ^ N * ((1 + (M.factorial : ℝ) / b ^ M) * Real.exp (b * t ^ β)) := by
          gcongr; linarith
        _ = K * Real.exp (b * t ^ β) := by rw [hK]; ring
  rw [Real.rpow_neg h1t.le, Real.rpow_natCast, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Stretched-exponential decay `|g(x)| ≤ C e^{-b|x|^β}` implies rapid decay. -/
lemma rapid_decay_of_exp_rpow {g : V → ℂ} {b β C : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (h : ∀ x, ‖g x‖ ≤ C * Real.exp (-(b * ‖x‖ ^ β))) :
    ∀ N : ℕ, ∃ C' : ℝ, ∀ x : V, ‖g x‖ ≤ C' * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  intro N
  obtain ⟨K, hK0, hK⟩ := exp_neg_mul_rpow_le hb hβ N
  refine ⟨max C 0 * K, fun x => ?_⟩
  calc ‖g x‖ ≤ C * Real.exp (-(b * ‖x‖ ^ β)) := h x
    _ ≤ max C 0 * Real.exp (-(b * ‖x‖ ^ β)) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le
    _ ≤ max C 0 * (K * (1 + ‖x‖) ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hK _ (norm_nonneg _)) (le_max_right C 0)
    _ = max C 0 * K * (1 + ‖x‖) ^ (-(N : ℝ)) := by ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Lipschitz function is `1`-Hölder in the form used by Proposition 3.2. -/
lemma holder_one_of_lipschitz {h : V → ℂ} {K : ℝ≥0} (hK : LipschitzWith K h) :
    ∀ x y : V, ‖h y - h x‖ ≤ (K : ℝ) * ‖x - y‖ ^ (1 : ℝ) := by
  intro x y
  rw [Real.rpow_one, ← dist_eq_norm, ← dist_eq_norm, dist_comm x y]
  exact hK.dist_le_mul y x

/-- Exponential decay of a Schwartz function vanishing on a discrete set of positive lower
`Φ_{1,c}`-density (Proposition 3.2 with `σ = 1`). -/
lemma exp_decay_of_zeros [Nontrivial V] (f : 𝓢(V, ℂ)) {Λ : Set V} {c : ℝ} (hc : 0 < c)
    (hΛd : IsDiscreteSet Λ) (hΛ : 0 < lowerDensity (Phi 1 c) Λ) (hf : ∀ x ∈ Λ, f x = 0) :
    ∃ C : ℝ, ∀ x : V, ‖f x‖ ≤ C * Real.exp (-((1 / (2 * c)) * ‖x‖)) := by
  obtain ⟨K, hK⟩ := lipschitz_schwartz f
  obtain ⟨C, hC⟩ := proposition_3_2 one_pos hc one_pos hΛd hΛ (holder_one_of_lipschitz hK) hf
  refine ⟨C, fun x => ?_⟩
  have := hC x
  rwa [div_one, Real.rpow_one, show (1 : ℝ) / 2 * (‖x‖ / c) = 1 / (2 * c) * ‖x‖ by
    field_simp] at this

/-- Theorem 1.1 (i) for discrete `Λ, M` (any `α > 0`). -/
theorem uniquenessPair_of_lowerDensity_Phi_of_discrete [Nontrivial V] {α s : ℝ} (hα : 0 < α)
    (hs0 : 0 < s) (hs1 : s < 1) {Λ M : Set V} (hΛd : IsDiscreteSet Λ) (hMd : IsDiscreteSet M)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ : 0 < lowerDensity (Phi 1 c₁) Λ) (hM : 0 < lowerDensity (Phi α⁻¹ c₂) M) :
    IsUniquenessPair (schwartzClass V) (fracLap s) Λ M := by
  rintro _ ⟨f, rfl⟩ hfΛ hfM
  obtain ⟨C₁, hC₁⟩ := exp_decay_of_zeros f hc₁ hΛd hΛ hfΛ
  obtain ⟨K₂, hK₂⟩ := lipschitz_fracLap f hs0.le
  obtain ⟨C₂, hC₂⟩ := proposition_3_2 (inv_pos.2 hα) hc₂ one_pos hMd hM
    (holder_one_of_lipschitz hK₂) hfM
  have hdec₂ : ∀ x : V, ‖fracLap s f x‖ ≤ C₂ * Real.exp (-((1 / 2 / c₂ ^ α) * ‖x‖ ^ α)) := by
    intro x
    have := hC₂ x
    rwa [one_div (α⁻¹), inv_inv, Real.div_rpow (norm_nonneg _) hc₂.le,
      show (1 : ℝ) / 2 * (‖x‖ ^ α / c₂ ^ α) = 1 / 2 / c₂ ^ α * ‖x‖ ^ α by ring] at this
  have hcont : Continuous (fracLap s f) := (contDiff_fracLap f hs0.le).continuous
  have hrap := rapid_decay_of_exp_rpow (by positivity) hα hdec₂
  exact eq_zero_of_exp_decay_of_smooth hs0 hs1 f (by positivity) hC₁
    (integrable_of_rapid_decay hcont hrap) (contDiff_fourier_of_rapid_decay hcont hrap)

/-! ### Discrete subsets of positive lower density -/

lemma volume_ball_one_toReal_pos : 0 < (volume (Metric.ball (0 : V) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- `|B(x,R)| = R^n |B(0,1)|`. -/
lemma volume_ball_eq_ofReal [Nontrivial V] (x : V) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball x R) =
      ENNReal.ofReal (R ^ Module.finrank ℝ V * (volume (Metric.ball (0 : V) 1)).toReal) := by
  rw [Measure.addHaar_ball volume x hR, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma exists_lt_densityRatios {F : V → V} {Γ : Set V} (h : 0 < lowerDensity F Γ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ r₀ : ℝ, ∀ r, r₀ ≤ r → ∀ q ∈ densityRatios F Γ r, δ < q := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_between h
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hδ)
  exact ⟨δ, hδ0, r₀, fun r hr q hq => (hr₀ r hr).trans_le (sInf_le hq)⟩

/-- A set of positive lower `F`-density meets every large ball contained in the range of `F`. -/
lemma exists_radius_nonempty [Nontrivial V] {F : V → V} {Γ : Set V}
    (h : 0 < lowerDensity F Γ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (x : V) (R : ℝ), ρ₀ ≤ R → Metric.ball x R ⊆ Set.range F →
      (F '' Γ ∩ Metric.ball x R).Nonempty := by
  obtain ⟨δ, hδ0, r₀, hr₀⟩ := exists_lt_densityRatios h
  set n := Module.finrank ℝ V
  set w := (volume (Metric.ball (0 : V) 1)).toReal
  have hw : 0 < w := volume_ball_one_toReal_pos
  have hn : 1 ≤ n := Module.finrank_pos
  refine ⟨max 1 (r₀ / w), lt_max_of_lt_left one_pos, fun x R hR hsub => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hr : r₀ ≤ R ^ n * w := by
    have h1 : r₀ / w ≤ R := (le_max_right _ _).trans hR
    have h2 : R ≤ R ^ n := le_self_pow₀ hR1 (by omega)
    rw [div_le_iff₀ hw] at h1
    nlinarith
  have hq := hr₀ _ hr _ ⟨x, R, hR0, hsub, volume_ball_eq_ofReal x hR0.le, rfl⟩
  rw [Set.nonempty_iff_ne_empty]
  intro hempty
  rw [hempty, Set.encard_empty] at hq
  simp at hq

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A maximal `1`-separated subset (Zorn). -/
lemma exists_maximal_separated (P : Set V) :
    ∃ S ⊆ P, (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ dist s s') ∧ ∀ p ∈ P, ∃ s ∈ S, dist p s < 1 := by
  let 𝒮 : Set (Set V) := {S | S ⊆ P ∧ ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ dist s s'}
  obtain ⟨S, hS⟩ := zorn_subset 𝒮 (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun A hA => (hc hA).1
    · rintro s ⟨A, hA, hsA⟩ s' ⟨B, hB, hsB⟩ hne
      rcases hchain.total hA hB with hAB | hBA
      · exact (hc hB).2 s (hAB hsA) s' hsB hne
      · exact (hc hA).2 s hsA s' (hBA hsB) hne)
  refine ⟨S, hS.prop.1, hS.prop.2, fun p hp => ?_⟩
  by_contra! hcon
  have hmem : insert p S ∈ 𝒮 := by
    refine ⟨Set.insert_subset hp hS.prop.1, ?_⟩
    rintro s (rfl | hs) s' (rfl | hs') hne
    · exact absurd rfl hne
    · exact hcon s' hs'
    · rw [dist_comm]; exact hcon s hs
    · exact hS.prop.2 s hs s' hs' hne
  have hpS : p ∈ S := hS.2 hmem (Set.subset_insert _ _) (Set.mem_insert _ _)
  have := hcon p hpS
  rw [dist_self] at this
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
/-- A `1`-separated set meets every ball in a finite set. -/
lemma finite_inter_closedBall_of_separated {S : Set V}
    (hS : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ dist s s') (R : ℝ) :
    (S ∩ Metric.closedBall 0 R).Finite := by
  by_contra hinf
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall 0 R) Set.inter_subset_right
  rw [accPt_iff_nhds] at hz
  obtain ⟨y₁, ⟨hy₁b, hy₁S⟩, hy₁z⟩ := hz _ (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨y₂, ⟨⟨hy₂b, hy₂ne⟩, hy₂S⟩, -⟩ := hz (Metric.ball z (1 / 2) ∩ {y₁}ᶜ)
    (inter_mem (Metric.ball_mem_nhds z (by norm_num)) (compl_singleton_mem_nhds hy₁z.symm))
  have h1 := hS y₁ hy₁S.1 y₂ hy₂S.1 (Ne.symm hy₂ne)
  rw [Metric.mem_ball] at hy₁b hy₂b
  have := dist_triangle_right y₁ y₂ z
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- If `F` is injective on `Γ'`, maps bounded sets to bounded sets, and `F(Γ')` is contained in a
locally finite set, then `Γ'` is discrete. -/
lemma isDiscreteSet_of_injOn {F : V → V} {Γ' S : Set V} (hinj : Set.InjOn F Γ')
    (himg : F '' Γ' ⊆ S) (hSfin : ∀ R, (S ∩ Metric.closedBall 0 R).Finite)
    (hFb : ∀ R, ∃ B, ∀ y, ‖y‖ ≤ R → ‖F y‖ ≤ B) : IsDiscreteSet Γ' := by
  intro x hx
  obtain ⟨B, hB⟩ := hFb (‖x‖ + 1)
  have hfin : (Γ' ∩ Metric.ball x 1).Finite := by
    apply Set.Finite.of_finite_image _ (hinj.mono Set.inter_subset_left)
    apply (hSfin B).subset
    rintro _ ⟨y, ⟨hyΓ, hyb⟩, rfl⟩
    refine ⟨himg ⟨y, hyΓ, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB y (norm_lt_of_mem_ball hyb).le
  rw [accPt_iff_nhds] at hx
  obtain ⟨y, ⟨⟨hyb, hyn⟩, hyΓ⟩, hyx⟩ := hx (Metric.ball x 1 ∩ ((Γ' ∩ Metric.ball x 1) \ {x})ᶜ)
    (inter_mem (Metric.ball_mem_nhds x one_pos)
      ((hfin.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)))
  exact hyn ⟨⟨hyΓ, hyb⟩, hyx⟩

/-- A set of positive lower `F`-density contains a discrete subset of positive lower
`F`-density, provided `F` maps bounded sets to bounded sets. -/
lemma exists_discrete_subset_lowerDensity [Nontrivial V] {F : V → V}
    (hFb : ∀ R, ∃ B, ∀ y, ‖y‖ ≤ R → ‖F y‖ ≤ B) {Γ : Set V} (hΓ : 0 < lowerDensity F Γ) :
    ∃ Γ' ⊆ Γ, IsDiscreteSet Γ' ∧ 0 < lowerDensity F Γ' := by
  obtain ⟨ρ₀, hρ₀, hball⟩ := exists_radius_nonempty hΓ
  obtain ⟨S, hSP, hSsep, hSnet⟩ := exists_maximal_separated (F '' Γ)
  have hSfin := finite_inter_closedBall_of_separated hSsep
  obtain ⟨Γ', hΓ'sub, hbij⟩ := Set.exists_subset_bijOn (Γ ∩ F ⁻¹' S) F
  have himg : F '' Γ' = S := by
    rw [hbij.image_eq, Set.image_inter_preimage, Set.inter_eq_right.2 hSP]
  refine ⟨Γ', fun x hx => (hΓ'sub hx).1,
    isDiscreteSet_of_injOn hbij.injOn himg.subset hSfin hFb, ?_⟩
  set n := Module.finrank ℝ V
  have hn : 1 ≤ n := Module.finrank_pos
  set w := (volume (Metric.ball (0 : V) 1)).toReal
  have hw : 0 < w := volume_ball_one_toReal_pos
  set ρ := ρ₀ + 1 with hρdef
  have hρ : 0 < ρ := by linarith
  set δ : ℝ≥0∞ := ENNReal.ofReal (1 / (2 ^ n * ρ ^ n * w))
  have hδ : 0 < δ := ENNReal.ofReal_pos.2 (by positivity)
  refine hδ.trans_le ?_
  refine le_liminf_of_le (by isBoundedDefault) ?_
  rw [eventually_atTop]
  refine ⟨(2 * ρ) ^ n * w, fun r hr => le_sInf ?_⟩
  rintro q ⟨x, R, hR, hsub, hvol, rfl⟩
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hRn : R ^ n * w = r := by
    rw [volume_ball_eq_ofReal x hR.le] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) hr0).1 hvol
  have hR2 : 2 * ρ ≤ R := by
    have : (2 * ρ) ^ n ≤ R ^ n := le_of_mul_le_mul_right (by rw [hRn]; exact hr) hw
    exact (pow_le_pow_iff_left₀ (by positivity) hR.le (by omega)).1 this
  set T := S ∩ Metric.ball x R with hT
  have hTfin : T.Finite := (hSfin (‖x‖ + R)).subset fun s hs =>
    ⟨hs.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_lt_of_mem_ball hs.2).le⟩
  -- covering: `B(x, R - ρ) ⊆ ⋃_{s ∈ S ∩ B(x,R)} B(s, ρ)`
  have hcover : Metric.ball x (R - ρ) ⊆ ⋃ s ∈ hTfin.toFinset, Metric.ball s ρ := by
    intro y hy
    rw [Metric.mem_ball] at hy
    have hsub' : Metric.ball y ρ₀ ⊆ Set.range F :=
      (Metric.ball_subset_ball' (by linarith)).trans hsub
    obtain ⟨p, hpΓ, hpb⟩ := hball y ρ₀ le_rfl hsub'
    obtain ⟨s, hs, hps⟩ := hSnet p hpΓ
    rw [Metric.mem_ball] at hpb
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    refine ⟨s, ⟨hs, ?_⟩, ?_⟩
    · rw [Metric.mem_ball]
      have h1 := dist_triangle s p y
      have h2 := dist_triangle s y x
      rw [dist_comm s p] at h1
      linarith
    · rw [Metric.mem_ball]
      have := dist_triangle y p s
      rw [dist_comm y p] at this
      linarith
  have hmeas : volume (Metric.ball x (R - ρ)) ≤
      (hTfin.toFinset.card : ℝ≥0∞) * volume (Metric.ball (0 : V) ρ) := by
    calc volume (Metric.ball x (R - ρ))
        ≤ volume (⋃ s ∈ hTfin.toFinset, Metric.ball s ρ) := measure_mono hcover
      _ ≤ ∑ s ∈ hTfin.toFinset, volume (Metric.ball s ρ) := measure_biUnion_finset_le _ _
      _ = ∑ s ∈ hTfin.toFinset, volume (Metric.ball (0 : V) ρ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          exact Measure.addHaar_ball_center volume s ρ
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [volume_ball_eq_ofReal x (by linarith), volume_ball_eq_ofReal 0 hρ.le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
  set c : ℝ := (hTfin.toFinset.card : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have h1 : (R / 2) ^ n ≤ (R - ρ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  have h2 : (R - ρ) ^ n ≤ c * ρ ^ n :=
    le_of_mul_le_mul_right (by rw [mul_assoc]; exact hmeas) hw
  rw [div_pow] at h1
  have key : 1 / (2 ^ n * ρ ^ n * w) * (R ^ n * w) ≤ c := by
    calc 1 / (2 ^ n * ρ ^ n * w) * (R ^ n * w) = R ^ n / 2 ^ n / ρ ^ n := by
          field_simp
      _ ≤ c * ρ ^ n / ρ ^ n := by gcongr; linarith
      _ = c := by field_simp
  rw [himg, hTfin.encard_eq_coe_toFinset_card, volume_ball_eq_ofReal x hR.le,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)]
  simp only [ENat.toENNReal_coe]
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hc0]
  exact key

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|Φ_{α,c}(y)| ≤ e^{(R/c)^{1/α}}` for `|y| ≤ R`. -/
lemma norm_Phi_le {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {R : ℝ} (y : V) (hy : ‖y‖ ≤ R) :
    ‖Phi α c y‖ ≤ Real.exp ((R / c) ^ (1 / α)) := by
  unfold Phi
  split_ifs with h
  · simp only [norm_zero]; positivity
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_norm,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]
    gcongr

/-- A set of positive lower `Φ_{α,c}`-density contains a discrete subset of positive lower
`Φ_{α,c}`-density. -/
lemma exists_discrete_subset_lowerDensity_Phi [Nontrivial V] {α c : ℝ} (hα : 0 < α)
    (hc : 0 < c) {Γ : Set V} (hΓ : 0 < lowerDensity (Phi α c) Γ) :
    ∃ Γ' ⊆ Γ, IsDiscreteSet Γ' ∧ 0 < lowerDensity (Phi α c) Γ' :=
  exists_discrete_subset_lowerDensity
    (fun R => ⟨Real.exp ((R / c) ^ (1 / α)), fun y hy => norm_Phi_le hα hc y hy⟩) hΓ

end TheoremUP

/-- Theorem 1.1 (i) on an arbitrary finite-dimensional real inner product space `V ≠ 0`
(without the discreteness hypotheses, which the proof does not use, and for every `α > 0`). -/
theorem uniquenessPair_of_lowerDensity_Phi [Nontrivial V] {α s : ℝ} (hα : 0 < α) (hs0 : 0 < s)
    (hs1 : s < 1) {Λ M : Set V} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hΛ : 0 < lowerDensity (Phi 1 c₁) Λ) (hM : 0 < lowerDensity (Phi α⁻¹ c₂) M) :
    IsUniquenessPair (schwartzClass V) (fracLap s) Λ M := by
  obtain ⟨Λ', hΛ'sub, hΛ'd, hΛ'⟩ := TheoremUP.exists_discrete_subset_lowerDensity_Phi one_pos hc₁ hΛ
  obtain ⟨M', hM'sub, hM'd, hM'⟩ :=
    TheoremUP.exists_discrete_subset_lowerDensity_Phi (inv_pos.2 hα) hc₂ hM
  intro f hf hfΛ hfM
  exact TheoremUP.uniquenessPair_of_lowerDensity_Phi_of_discrete hα hs0 hs1 hΛ'd hM'd hc₁ hc₂
    hΛ' hM' f hf (fun x hx => hfΛ x (hΛ'sub hx)) (fun x hx => hfM x (hM'sub hx))

/-- **Theorem 1.1 (i)** (`thm:UP`, item `item:1-thmUP`). Let `H = 𝒮(ℝ^d)`, `0 < α, s < 1`,
`Λ, M ⊆ ℝ^d` discrete, `β = α⁻¹`. If `d ≥ 1` and there are `c₁, c₂ > 0` with
`D^-_{Φ_{1,c₁}}(Λ) > 0` and `D^-_{Φ_{β,c₂}}(M) > 0`, then `(Λ, M)` is a `UP_s` for `H`. -/
theorem theorem_1_1_i {d : ℕ} (hd : 1 ≤ d) {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs0 : 0 < s)
    (hs1 : s < 1) {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsDiscreteSet Λ)
    (hM : IsDiscreteSet M)
    (hdens : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < lowerDensity (Phi 1 c₁) Λ ∧
      0 < lowerDensity (Phi α⁻¹ c₂) M) :
    IsUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin d))) (fracLap s) Λ M := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hΛ', hM'⟩ := hdens
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact TheoremUP.uniquenessPair_of_lowerDensity_Phi_of_discrete hα0 hs0 hs1 hΛ hM hc₁ hc₂ hΛ' hM'

namespace TheoremUP

/-- Rapid decay of `(-Δ)^s f` on `ℝ` from Proposition 3.4: for `|x| ≥ R_j`,
`|(-Δ)^s f(x)| ≲ |x|^{j(1-1/α)}` with `j(1/α - 1) ≥ N`, and continuity on `[-R_j, R_j]`. -/
lemma rapid_decay_fracLap_of_zeros_Gfun {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs0 : 0 < s)
    (hs1 : s < 1) (f : 𝓢(ℝ, ℂ)) {M : Set ℝ} (hM : IsDiscreteSet M)
    (hM' : 0 < lowerDensity (Gfun α) M) (hfM : ∀ x ∈ M, fracLap s f x = 0) (N : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖fracLap s f x‖ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) := by
  have hβ : 0 < 1 / α - 1 := by
    rw [one_div, sub_pos]; exact one_lt_inv₀ hα0 |>.2 hα1
  obtain ⟨j, hj⟩ := exists_nat_ge ((N : ℝ) / (1 / α - 1) + 1)
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := le_trans (by have := div_nonneg (Nat.cast_nonneg N) hβ.le; linarith) hj
    exact_mod_cast this
  have hjN : (j : ℝ) * (1 - 1 / α) ≤ -(N : ℝ) := by
    have h1 : (N : ℝ) / (1 / α - 1) ≤ j := by linarith
    rw [div_le_iff₀ hβ] at h1
    linarith
  obtain ⟨R, hR, C, hC⟩ := proposition_3_4 hα0 hα1 hs0 hs1 f hM hM' hfM j hj1
  set I := ∫ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ * |ξ| ^ ((j : ℝ) + 2 * s)
  set R' := max R 1 with hR'
  have hcont : Continuous (fracLap s f) := (contDiff_fracLap f hs0.le).continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) R').exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max (max (C * I) 0 * 2 ^ N) (max B 0 * (1 + R') ^ N), fun x => ?_⟩
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hpow : (1 + ‖x‖) ^ (-(N : ℝ)) = 1 / (1 + ‖x‖) ^ N := by
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, one_div]
  rcases le_or_gt ‖x‖ R' with hx | hx
  · -- bounded part
    have hxB : ‖fracLap s f x‖ ≤ max B 0 :=
      (hB x (by simpa using hx)).trans (le_max_left _ _)
    calc ‖fracLap s f x‖ ≤ max B 0 := hxB
      _ = max B 0 * (1 + R') ^ N * (1 / (1 + R') ^ N) := by
          have h1R : 0 < 1 + R' := by have := le_max_right R 1; linarith
          rw [mul_one_div, mul_div_assoc, div_self (pow_ne_zero _ h1R.ne'), mul_one]
      _ ≤ max B 0 * (1 + R') ^ N * (1 / (1 + ‖x‖) ^ N) := by
          gcongr
      _ ≤ max (max (C * I) 0 * 2 ^ N) (max B 0 * (1 + R') ^ N) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
          rw [hpow]; gcongr; exact le_max_right _ _
  · -- tail
    have hx1 : 1 ≤ |x| := by rw [← Real.norm_eq_abs]; exact (le_max_right R 1).trans hx.le
    have hxR : R ≤ |x| := by rw [← Real.norm_eq_abs]; exact (le_max_left R 1).trans hx.le
    have hxpos : 0 < |x| := by linarith
    have h1 : |x| ^ ((j : ℝ) * (1 - 1 / α)) ≤ |x| ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hjN
    have h2 : |x| ^ (-(N : ℝ)) ≤ 2 ^ N * (1 / (1 + ‖x‖) ^ N) := by
      rw [Real.rpow_neg hxpos.le, Real.rpow_natCast, Real.norm_eq_abs, ← one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
      gcongr
      linarith
    calc ‖fracLap s f x‖ ≤ C * I * |x| ^ ((j : ℝ) * (1 - 1 / α)) := hC x hxR
      _ ≤ max (C * I) 0 * |x| ^ ((j : ℝ) * (1 - 1 / α)) := by
          gcongr; exact le_max_left _ _
      _ ≤ max (C * I) 0 * (2 ^ N * (1 / (1 + ‖x‖) ^ N)) := by
          gcongr; exact h1.trans h2
      _ = max (C * I) 0 * 2 ^ N * (1 + ‖x‖) ^ (-(N : ℝ)) := by rw [hpow]; ring
      _ ≤ max (max (C * I) 0 * 2 ^ N) (max B 0 * (1 + R') ^ N) * (1 + ‖x‖) ^ (-(N : ℝ)) := by
          gcongr; exact le_max_left _ _

end TheoremUP

/-- **Theorem 1.1 (ii)** (`thm:UP`, item `item:2-thmUP`). Let `H = 𝒮(ℝ)`, `0 < α, s < 1`,
`Λ, M ⊆ ℝ` discrete. If there is `c > 0` with `D^-_{Φ_{1,c}}(Λ) > 0` and `D^-_{G_α}(M) > 0`, then
`(Λ, M)` is a `UP_s` for `H`. -/
theorem theorem_1_1_ii {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs0 : 0 < s) (hs1 : s < 1)
    {Λ M : Set ℝ} (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M)
    (hdens : ∃ c : ℝ, 0 < c ∧ 0 < lowerDensity (Phi 1 c) Λ ∧ 0 < lowerDensity (Gfun α) M) :
    IsUniquenessPair (schwartzClass ℝ) (fracLap s) Λ M := by
  obtain ⟨c, hc, hΛ', hM'⟩ := hdens
  rintro _ ⟨f, rfl⟩ hfΛ hfM
  obtain ⟨C₁, hC₁⟩ := TheoremUP.exp_decay_of_zeros f hc hΛ hΛ' hfΛ
  have hcont : Continuous (fracLap s f) := (contDiff_fracLap f hs0.le).continuous
  have hrap := TheoremUP.rapid_decay_fracLap_of_zeros_Gfun hα0 hα1 hs0 hs1 f hM hM' hfM
  exact eq_zero_of_exp_decay_of_smooth hs0 hs1 f (by positivity) hC₁
    (integrable_of_rapid_decay hcont hrap) (contDiff_fourier_of_rapid_decay hcont hrap)

end FLUP
