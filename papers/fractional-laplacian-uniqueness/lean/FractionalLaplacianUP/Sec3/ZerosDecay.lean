import FractionalLaplacianUP.Defs

/-!
# Section 3.1: from zeros to decay (Propositions 3.1 and 3.2)

A positive lower `Φ_{α,c}`-density of a zero set forces every point `x` to be within
`≲ e^{-δ(|x|/c)^{1/α}}` of the set (Proposition 3.1); hence a Hölder function vanishing on the set
decays like `exp(-(σ/2)(|x|/c)^{1/α})` (Proposition 3.2).

`[Nontrivial V]` encodes the standing assumption `d ≥ 1` of the paper.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### The change of variables `Φ_{α,c}` and its inverse branch `Ψ_{α,c}` -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|Φ_{α,c}(x)| = e^{(|x|/c)^{1/α}}` for `x ≠ 0`. -/
lemma norm_Phi_of_ne {α c : ℝ} {x : V} (hx : x ≠ 0) :
    ‖Phi α c x‖ = Real.exp ((‖x‖ / c) ^ (1 / α)) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Phi, ite_eq_right hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.exp_pos _) hx'), div_mul_cancel₀ _ hx'.ne']

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma Phi_zero {α c : ℝ} : Phi α c (0 : V) = 0 := by
  simp [Phi]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `Ψ_{α,c}` is a left inverse of `Φ_{α,c}` on `ℝ^d ∖ {0}`. -/
lemma Psi_Phi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {x : V} (hx : x ≠ 0) :
    Psi α c (Phi α c x) = x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ((‖x‖ / c) ^ (1 / α)) ^ α = ‖x‖ / c := by
    rw [one_div, Real.rpow_inv_rpow (div_nonneg hx'.le hc.le) hα.ne']
  rw [Psi, norm_Phi_of_ne hx, Real.log_exp, h1, Phi, ite_eq_right hx, smul_smul]
  have : c * (‖x‖ / c) / Real.exp ((‖x‖ / c) ^ (1 / α)) *
      (Real.exp ((‖x‖ / c) ^ (1 / α)) / ‖x‖) = 1 := by
    field_simp
  rw [this, one_smul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `Ψ_{α,c}` is a right inverse of `Φ_{α,c}` on `{|u| > 1}`. -/
lemma Phi_Psi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {u : V} (hu : 1 < ‖u‖) :
    Phi α c (Psi α c u) = u := by
  have hu0 : 0 < ‖u‖ := one_pos.trans hu
  have hlog : 0 < Real.log ‖u‖ := Real.log_pos hu
  have hcoef : 0 < c * Real.log ‖u‖ ^ α / ‖u‖ := by positivity
  have hnorm : ‖Psi α c u‖ = c * Real.log ‖u‖ ^ α := by
    rw [Psi, norm_smul, Real.norm_eq_abs, abs_of_pos hcoef, div_mul_cancel₀ _ hu0.ne']
  have hne : Psi α c u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    have : 0 < c * Real.log ‖u‖ ^ α := by positivity
    linarith
  have h1 : (c * Real.log ‖u‖ ^ α / c) ^ (1 / α) = Real.log ‖u‖ := by
    rw [mul_div_cancel_left₀ _ hc.ne', one_div, Real.rpow_rpow_inv hlog.le hα.ne']
  rw [Phi, ite_eq_right hne, hnorm, h1, Real.exp_log hu0, Psi, smul_smul]
  have : ‖u‖ / (c * Real.log ‖u‖ ^ α) * (c * Real.log ‖u‖ ^ α / ‖u‖) = 1 := by
    have : 0 < c * Real.log ‖u‖ ^ α := by positivity
    field_simp
  rw [this, one_smul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A ball of radius `R` centred at a point of norm `≥ R + 1` lies in `Φ_{α,c}(ℝ^d)`. -/
lemma ball_subset_range_Phi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {u : V} {R : ℝ}
    (hu : R + 1 ≤ ‖u‖) : Metric.ball u R ⊆ Set.range (Phi α c) := by
  intro w hw
  have h1 : 1 < ‖w‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le u w
    rw [norm_sub_rev] at hw
    linarith
  exact ⟨Psi α c w, Phi_Psi hα hc h1⟩

/-- First step of the proof of Proposition 3.1: a positive lower `Φ_{α,c}`-density yields a radius
`R > 0` such that every ball `B(u, R)` with `|u| ≥ R + 1` meets `Φ_{α,c}(Γ)`. -/
lemma exists_radius_hit [Nontrivial V] {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {Γ : Set V}
    (hD : 0 < lowerDensity (Phi α c) Γ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : V, R + 1 ≤ ‖u‖ → ∃ γ ∈ Γ, Phi α c γ ∈ Metric.ball u R := by
  have hev := Filter.eventually_lt_of_lt_liminf hD
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp hev
  set ω := volume (Metric.ball (0 : V) 1) with hω
  have hω0 : 0 < ω := Metric.measure_ball_pos volume 0 one_pos
  have hωtop : ω ≠ ∞ := measure_ball_lt_top.ne
  set ωr := ω.toReal with hωr_def
  have hωr : 0 < ωr := ENNReal.toReal_pos hω0.ne' hωtop
  set R := max 1 (r₁ / ωr) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  refine ⟨R, hR0, fun u hu => ?_⟩
  set r := (volume (Metric.ball u R)).toReal with hr_def
  have hvol : volume (Metric.ball u R) = ENNReal.ofReal r :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hr : r₁ ≤ r := by
    have hball : volume (Metric.ball u R) = ENNReal.ofReal (R ^ Module.finrank ℝ V) * ω :=
      Measure.addHaar_ball_of_pos volume u hR0
    have hr_eq : r = R ^ Module.finrank ℝ V * ωr := by
      rw [hr_def, hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hn : Module.finrank ℝ V ≠ 0 := Module.finrank_pos.ne'
    have h1 : R ≤ R ^ Module.finrank ℝ V := le_self_pow₀ hR1 hn
    have h2 : r₁ / ωr ≤ R := le_max_right _ _
    rw [hr_eq]
    calc r₁ = r₁ / ωr * ωr := by field_simp
      _ ≤ R * ωr := by gcongr
      _ ≤ R ^ Module.finrank ℝ V * ωr := by gcongr
  have hpos := hr₁ r hr
  have hmem : ((Phi α c '' Γ ∩ Metric.ball u R).encard : ℝ≥0∞) / volume (Metric.ball u R) ∈
      densityRatios (Phi α c) Γ r :=
    ⟨u, R, hR0, ball_subset_range_Phi hα hc hu, hvol, rfl⟩
  have hle := sInf_le hmem
  have hne : (Phi α c '' Γ ∩ Metric.ball u R).encard ≠ 0 := by
    intro h0
    rw [h0] at hle
    simp only [ENat.toENNReal_zero, ENNReal.zero_div] at hle
    exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
  obtain ⟨w, ⟨γ, hγ, rfl⟩, hw⟩ := Set.encard_ne_zero.mp hne
  exact ⟨γ, hγ, hw⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Lipschitz-type bound for `Ψ_{α,c}` far from the origin (replaces the mean value inequality
for `D Ψ_{α,c}` in the paper): if `|u - v| < R`, `|u| ≥ 2R` and `log |u| ≥ 2`, then
`|Ψ(u) - Ψ(v)| ≤ 2cR(α+1) (log |u| + 1)^α / |u|`. -/
lemma norm_Psi_sub_Psi_le {α c R : ℝ} (hα : 0 < α) (hc : 0 < c) (hR : 0 < R) {u v : V}
    (huv : ‖u - v‖ < R) (h2R : 2 * R ≤ ‖u‖) (hlog : 2 ≤ Real.log ‖u‖) :
    ‖Psi α c u - Psi α c v‖ ≤ 2 * c * R * (α + 1) * (Real.log ‖u‖ + 1) ^ α / ‖u‖ := by
  set a := ‖u‖ with ha_def
  set b := ‖v‖ with hb_def
  set p := Real.log a with hp_def
  set q := Real.log b with hq_def
  have ha : 0 < a := by linarith
  have hab : |a - b| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
  have hab' := abs_le.mp hab
  have hb : a / 2 ≤ b := by linarith [hab'.2]
  have hb0 : 0 < b := by linarith
  have hpq1 : p - q ≤ 2 * R / a := by
    have h1 : p - q = Real.log (a / b) := by rw [Real.log_div ha.ne' hb0.ne']
    have h2 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb0)
    have h3 : a / b - 1 ≤ 2 * R / a := by
      rw [div_sub_one hb0.ne', div_le_div_iff₀ hb0 ha]
      nlinarith [mul_pos hR ha, mul_nonneg hR.le (by linarith : (0:ℝ) ≤ 2 * b - a),
        mul_nonneg ha.le (by linarith : (0:ℝ) ≤ R - (a - b))]
    linarith
  have hpq2 : q - p ≤ 2 * R / a := by
    have h1 : q - p = Real.log (b / a) := by rw [Real.log_div hb0.ne' ha.ne']
    have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha)
    have h3 : b / a - 1 ≤ 2 * R / a := by
      rw [div_sub_one ha.ne']
      gcongr
      linarith [hab'.1]
    linarith
  have h2Ra : 2 * R / a ≤ 1 := (div_le_one ha).mpr h2R
  have hpq : |p - q| ≤ 2 * R / a := abs_le.mpr ⟨by linarith, hpq1⟩
  have hq1 : 1 ≤ q := by linarith
  have hqp : q ≤ p + 1 := by linarith
  have hp1 : 1 ≤ p := by linarith
  -- one-dimensional mean value inequality for `s ↦ s ^ α` on `[1, p + 1]`
  have hmvt : |p ^ α - q ^ α| ≤ α * (p + 1) ^ α * |p - q| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => s ^ α)
      (f' := fun s => α * s ^ (α - 1)) (s := Set.Icc 1 (p + 1)) (C := α * (p + 1) ^ α)
      (fun s hs => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))).hasDerivWithinAt)
      (fun s hs => by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : s ^ (α - 1) ≤ s ^ α := Real.rpow_le_rpow_of_exponent_le hs.1 (by linarith)
        have h2 : s ^ α ≤ (p + 1) ^ α := Real.rpow_le_rpow hs0 hs.2 hα.le
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hα.le)
      (convex_Icc 1 (p + 1)) (x := q) (y := p) ⟨hq1, hqp⟩ ⟨hp1, by linarith⟩
    simpa only [Real.norm_eq_abs] using this
  have hunit : ‖a⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_cancel₀ ha.ne']
  -- the angular part: `|u/|u| - v/|v|| ≤ 2|u - v|/|u|`
  have hdir : ‖a⁻¹ • u - b⁻¹ • v‖ ≤ 2 * R / a := by
    have e : a⁻¹ • u - b⁻¹ • v = a⁻¹ • (u - v) + (a⁻¹ - b⁻¹) • v := by module
    have e2 : ‖(a⁻¹ - b⁻¹) • v‖ = |b - a| / a := by
      rw [norm_smul, Real.norm_eq_abs, ← hb_def]
      have : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
      rw [this, abs_div, abs_of_pos (mul_pos ha hb0)]
      field_simp
    have e3 : ‖a⁻¹ • (u - v)‖ = ‖u - v‖ / a := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_eq_div]
    have hba : |b - a| ≤ ‖u - v‖ := by rw [abs_sub_comm]; exact hab
    calc ‖a⁻¹ • u - b⁻¹ • v‖ = ‖a⁻¹ • (u - v) + (a⁻¹ - b⁻¹) • v‖ := by rw [e]
      _ ≤ ‖a⁻¹ • (u - v)‖ + ‖(a⁻¹ - b⁻¹) • v‖ := norm_add_le _ _
      _ = ‖u - v‖ / a + |b - a| / a := by rw [e2, e3]
      _ ≤ R / a + R / a := by gcongr; linarith
      _ = 2 * R / a := by ring
  -- radial/angular decomposition of `Ψ(u) - Ψ(v)`
  have hPu : Psi α c u = (c * p ^ α / a) • u := rfl
  have hPv : Psi α c v = (c * q ^ α / b) • v := rfl
  have hdecomp : Psi α c u - Psi α c v =
      (c * p ^ α - c * q ^ α) • (a⁻¹ • u) + (c * q ^ α) • (a⁻¹ • u - b⁻¹ • v) := by
    rw [hPu, hPv]
    module
  have hqα : q ^ α ≤ (p + 1) ^ α := Real.rpow_le_rpow (by linarith) hqp hα.le
  have hqα0 : 0 ≤ q ^ α := by positivity
  have n1 : ‖(c * p ^ α - c * q ^ α) • (a⁻¹ • u)‖ = c * |p ^ α - q ^ α| := by
    rw [norm_smul, hunit, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hc]
  have n2 : ‖(c * q ^ α) • (a⁻¹ • u - b⁻¹ • v)‖ = c * q ^ α * ‖a⁻¹ • u - b⁻¹ • v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hdecomp]
  calc ‖(c * p ^ α - c * q ^ α) • (a⁻¹ • u) + (c * q ^ α) • (a⁻¹ • u - b⁻¹ • v)‖
      ≤ ‖(c * p ^ α - c * q ^ α) • (a⁻¹ • u)‖ + ‖(c * q ^ α) • (a⁻¹ • u - b⁻¹ • v)‖ :=
        norm_add_le _ _
    _ = c * |p ^ α - q ^ α| + c * q ^ α * ‖a⁻¹ • u - b⁻¹ • v‖ := by rw [n1, n2]
    _ ≤ c * (α * (p + 1) ^ α * (2 * R / a)) + c * (p + 1) ^ α * (2 * R / a) := by
        gcongr
        exact hmvt.trans (by gcongr)
    _ = 2 * c * R * (α + 1) * (p + 1) ^ α / a := by ring

/-- `(t + 1)^β ≤ K e^{ε t}` for `t ≥ 0` (used to absorb `t^α e^{-t}` into `e^{-δ t}`). -/
lemma add_one_rpow_le_mul_exp {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → (t + 1) ^ β ≤ K * Real.exp (ε * t) := by
  have hk0 : 0 < ε / β := div_pos hε hβ
  refine ⟨Real.exp (ε - β) / (ε / β) ^ β, by positivity, fun t ht => ?_⟩
  have h1 : t + 1 ≤ Real.exp (ε / β * (t + 1) - 1) / (ε / β) := by
    rw [le_div_iff₀ hk0]
    have := Real.add_one_le_exp (ε / β * (t + 1) - 1)
    linarith
  have h2 : (ε / β * (t + 1) - 1) * β = ε - β + ε * t := by
    field_simp
    ring
  calc (t + 1) ^ β ≤ (Real.exp (ε / β * (t + 1) - 1) / (ε / β)) ^ β :=
        Real.rpow_le_rpow (by linarith) h1 hβ.le
    _ = Real.exp ((ε / β * (t + 1) - 1) * β) / (ε / β) ^ β := by
        rw [Real.div_rpow (Real.exp_pos _).le hk0.le, ← Real.exp_mul]
    _ = Real.exp (ε - β) / (ε / β) ^ β * Real.exp (ε * t) := by
        rw [h2, Real.exp_add]
        ring

/-! ### Propositions 3.1 and 3.2 -/

/-- **Proposition 3.1** (`prop:zeros-decay`). Let `α, c > 0` and let `Γ ⊆ ℝ^d` be discrete with
`D^-_{Φ_{α,c}}(Γ) > 0`. Then for every `δ ∈ (0,1)` there is a constant `C` such that every
`x ∈ ℝ^d` has some `γ ∈ Γ` with `|x - γ| ≤ C e^{-δ (|x|/c)^{1/α}}`. -/
theorem proposition_3_1 [Nontrivial V] {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {Γ : Set V}
    (hΓ : IsDiscreteSet Γ) (hD : 0 < lowerDensity (Phi α c) Γ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ C : ℝ, ∀ x : V, ∃ γ ∈ Γ, ‖x - γ‖ ≤ C * Real.exp (-(δ * (‖x‖ / c) ^ (1 / α))) := by
  -- the discreteness hypothesis `hΓ` is not needed for this estimate
  obtain ⟨R, hR0, hhit⟩ := exists_radius_hit hα hc hD
  obtain ⟨K, hK0, hK⟩ := add_one_rpow_le_mul_exp hα (by linarith : 0 < 1 - δ)
  have hT₀pos : 0 < 2 * R + 2 := by linarith
  -- points with `t = (|x|/c)^{1/α} ≥ 2R + 2`, i.e. `|Φ(x)| = e^t` large
  have hlarge : ∀ x : V, 2 * R + 2 ≤ (‖x‖ / c) ^ (1 / α) → ∃ γ ∈ Γ,
      ‖x - γ‖ ≤ 2 * c * R * (α + 1) * K * Real.exp (-(δ * (‖x‖ / c) ^ (1 / α))) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero, zero_div, Real.zero_rpow (one_div_ne_zero hα.ne')] at hx
      linarith
    set t := (‖x‖ / c) ^ (1 / α) with ht_def
    have ht0 : 0 ≤ t := by positivity
    have hnu : ‖Phi α c x‖ = Real.exp t := norm_Phi_of_ne hx0
    have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hu1 : R + 1 ≤ ‖Phi α c x‖ := by rw [hnu]; linarith
    obtain ⟨γ, hγ, hγball⟩ := hhit (Phi α c x) hu1
    rw [Metric.mem_ball, dist_eq_norm] at hγball
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      rw [Phi_zero, zero_sub, norm_neg] at hγball
      linarith
    refine ⟨γ, hγ, ?_⟩
    have huv : ‖Phi α c x - Phi α c γ‖ < R := by rw [norm_sub_rev]; exact hγball
    have h2R : 2 * R ≤ ‖Phi α c x‖ := by rw [hnu]; linarith
    have hlog : 2 ≤ Real.log ‖Phi α c x‖ := by rw [hnu, Real.log_exp]; linarith
    have key := norm_Psi_sub_Psi_le hα hc hR0 huv h2R hlog
    rw [Psi_Phi hα hc hx0, Psi_Phi hα hc hγ0, hnu, Real.log_exp] at key
    have hKt := hK t ht0
    calc ‖x - γ‖ ≤ 2 * c * R * (α + 1) * (t + 1) ^ α / Real.exp t := key
      _ ≤ 2 * c * R * (α + 1) * (K * Real.exp ((1 - δ) * t)) / Real.exp t := by gcongr
      _ = 2 * c * R * (α + 1) * K * Real.exp (-(δ * t)) := by
          rw [show -(δ * t) = (1 - δ) * t - t by ring, Real.exp_sub]
          ring
  -- a fixed point `γ₀ ∈ Γ` handles the bounded region `t < 2R + 2`
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq V (by positivity : 0 ≤ c * (2 * R + 2) ^ α)
  have ht₀ : 2 * R + 2 ≤ (‖x₀‖ / c) ^ (1 / α) := by
    rw [hx₀, mul_div_cancel_left₀ _ hc.ne', one_div, Real.rpow_rpow_inv hT₀pos.le hα.ne']
  obtain ⟨γ₀, hγ₀, -⟩ := hlarge x₀ ht₀
  have hM0 : 0 ≤ c * (2 * R + 2) ^ α + ‖γ₀‖ := by positivity
  refine ⟨max (2 * c * R * (α + 1) * K)
    ((c * (2 * R + 2) ^ α + ‖γ₀‖) * Real.exp (δ * (2 * R + 2))), fun x => ?_⟩
  by_cases hx : 2 * R + 2 ≤ (‖x‖ / c) ^ (1 / α)
  · obtain ⟨γ, hγ, hb⟩ := hlarge x hx
    exact ⟨γ, hγ, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  · rw [not_le] at hx
    refine ⟨γ₀, hγ₀, ?_⟩
    set t := (‖x‖ / c) ^ (1 / α) with ht_def
    have ht0 : 0 ≤ t := by positivity
    have hnx : ‖x‖ ≤ c * (2 * R + 2) ^ α := by
      have h1 : ‖x‖ / c = t ^ α := by
        rw [ht_def, one_div, Real.rpow_inv_rpow (by positivity) hα.ne']
      have h2 : t ^ α ≤ (2 * R + 2) ^ α := Real.rpow_le_rpow ht0 hx.le hα.le
      have h3 : ‖x‖ = c * t ^ α := by
        rw [← h1]
        field_simp
      rw [h3]
      gcongr
    have hexp : Real.exp (-(δ * (2 * R + 2))) ≤ Real.exp (-(δ * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.le hδ0.le))
    calc ‖x - γ₀‖ ≤ ‖x‖ + ‖γ₀‖ := norm_sub_le _ _
      _ ≤ c * (2 * R + 2) ^ α + ‖γ₀‖ := by linarith
      _ = (c * (2 * R + 2) ^ α + ‖γ₀‖) * Real.exp (δ * (2 * R + 2)) *
            Real.exp (-(δ * (2 * R + 2))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (c * (2 * R + 2) ^ α + ‖γ₀‖) * Real.exp (δ * (2 * R + 2)) * Real.exp (-(δ * t)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ max (2 * c * R * (α + 1) * K)
            ((c * (2 * R + 2) ^ α + ‖γ₀‖) * Real.exp (δ * (2 * R + 2))) * Real.exp (-(δ * t)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Common form of Propositions 3.2 and 3.2': Proposition 3.1 at `δ` and the Hölder bound give
`|h(x)| ≲ exp(-σδ (|x|/c)^{1/α})`. The constant `K` may be nonpositive. -/
lemma holder_decay_of_density [Nontrivial V] {α c σ δ : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Γ : Set V} (hΓ : IsDiscreteSet Γ) (hD : 0 < lowerDensity (Phi α c) Γ) {h : V → ℂ} {K : ℝ}
    (hh : ∀ x y : V, ‖h y - h x‖ ≤ K * ‖x - y‖ ^ σ) (hzero : ∀ γ ∈ Γ, h γ = 0) :
    ∃ C : ℝ, ∀ x : V, ‖h x‖ ≤ C * Real.exp (-((σ * δ) * (‖x‖ / c) ^ (1 / α))) := by
  obtain ⟨C, hC⟩ := proposition_3_1 hα hc hΓ hD hδ0 hδ1
  refine ⟨max K 0 * (max C 0) ^ σ, fun x => ?_⟩
  obtain ⟨γ, hγ, hxγ⟩ := hC x
  set t := (‖x‖ / c) ^ (1 / α) with ht_def
  have h1 : ‖h x‖ ≤ K * ‖x - γ‖ ^ σ := by
    have := hh x γ
    rwa [hzero γ hγ, zero_sub, norm_neg] at this
  have h2 : ‖x - γ‖ ≤ max C 0 * Real.exp (-(δ * t)) :=
    hxγ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  calc ‖h x‖ ≤ K * ‖x - γ‖ ^ σ := h1
    _ ≤ max K 0 * ‖x - γ‖ ^ σ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max K 0 * (max C 0 * Real.exp (-(δ * t))) ^ σ := by gcongr
    _ = max K 0 * (max C 0) ^ σ * Real.exp (-((σ * δ) * t)) := by
        rw [Real.mul_rpow (le_max_right _ _) (Real.exp_pos _).le, ← Real.exp_mul,
          show -(δ * t) * σ = -((σ * δ) * t) by ring]
        ring

/-- **Proposition 3.2** (`prop:Hol-decay`). Let `α, c, σ > 0` and `Γ ⊆ ℝ^d` discrete with
`D^-_{Φ_{α,c}}(Γ) > 0`. If `h` satisfies `|h(y) - h(x)| ≲ |x - y|^σ` for all `x, y` and vanishes on
`Γ`, then `|h(x)| ≲ exp(-(σ/2)(|x|/c)^{1/α})` with a constant independent of `x`. -/
theorem proposition_3_2 [Nontrivial V] {α c σ : ℝ} (hα : 0 < α) (hc : 0 < c) (hσ : 0 < σ)
    {Γ : Set V} (hΓ : IsDiscreteSet Γ) (hD : 0 < lowerDensity (Phi α c) Γ) {h : V → ℂ} {K : ℝ}
    (hh : ∀ x y : V, ‖h y - h x‖ ≤ K * ‖x - y‖ ^ σ) (hzero : ∀ γ ∈ Γ, h γ = 0) :
    ∃ C : ℝ, ∀ x : V, ‖h x‖ ≤ C * Real.exp (-((σ / 2) * (‖x‖ / c) ^ (1 / α))) := by
  obtain ⟨C, hC⟩ := holder_decay_of_density hα hc hσ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hΓ hD hh hzero
  refine ⟨C, fun x => ?_⟩
  have := hC x
  rwa [show σ * (1 / 2) = σ / 2 by ring] at this

/-- Variant of Proposition 3.2 with an arbitrary `δ ∈ (0,1)` in place of `1/2` (the proof of
Proposition 3.2 with Proposition 3.1 applied at `δ`); used for sharper strips. -/
theorem proposition_3_2' [Nontrivial V] {α c σ δ : ℝ} (hα : 0 < α) (hc : 0 < c) (hσ : 0 < σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Γ : Set V} (hΓ : IsDiscreteSet Γ) (hD : 0 < lowerDensity (Phi α c) Γ) {h : V → ℂ} {K : ℝ}
    (hh : ∀ x y : V, ‖h y - h x‖ ≤ K * ‖x - y‖ ^ σ) (hzero : ∀ γ ∈ Γ, h γ = 0) :
    ∃ C : ℝ, ∀ x : V, ‖h x‖ ≤ C * Real.exp (-((σ * δ) * (‖x‖ / c) ^ (1 / α))) := by
  exact holder_decay_of_density hα hc hσ hδ0 hδ1 hΓ hD hh hzero

end FLUP
