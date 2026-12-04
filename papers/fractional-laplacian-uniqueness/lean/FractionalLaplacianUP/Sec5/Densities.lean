import FractionalLaplacianUP.Defs

/-!
# Section 5.2: densities with respect to a measure, doubling measures, Claim 1

* Definition 5.1 and (5.10)–(5.11): for `φ ∈ C¹` strictly increasing and `dμ_φ = φ' dx`,
  `D^±_{μ_φ}(Γ) = D^±_φ(Γ)`, and `D^±_φ(Γ) = D^±(φ(Γ))` when `φ(ℝ) = ℝ`.
* Definition 5.2, Example 5.3, Remark 5.4: doubling measures.
* Definition 5.5, Remark 5.6: finite upper density gives a finite union of uniformly discrete sets.
* Claim 1 (Section 5.4): under (P₁), `D^+_{φ_{α,ℓ}}(Γ) ≲ D^+_{G_α}(Γ)/ℓ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

/-- **Definition 5.1**: the ratios `#(Γ ∩ I)/μ(I)` over bounded intervals `I ⊆ ℝ` with
`μ(I) = r` (an interval is a nonempty bounded order-connected set). -/
def measureDensityRatios (μ : Measure ℝ) (Γ : Set ℝ) (r : ℝ) : Set ℝ≥0∞ :=
  {q | ∃ I : Set ℝ, I.OrdConnected ∧ I.Nonempty ∧ Bornology.IsBounded I ∧
    μ I = ENNReal.ofReal r ∧ q = ((Γ ∩ I).encard : ℝ≥0∞) / μ I}

/-- **Definition 5.1**: the upper Beurling density `D^+_μ(Γ)` (5.9). -/
def upperDensityMeasure (μ : Measure ℝ) (Γ : Set ℝ) : ℝ≥0∞ :=
  limsup (fun r : ℝ => sSup (measureDensityRatios μ Γ r)) atTop

/-- **Definition 5.1**: the lower Beurling density `D^-_μ(Γ)` (5.9). -/
def lowerDensityMeasure (μ : Measure ℝ) (Γ : Set ℝ) : ℝ≥0∞ :=
  liminf (fun r : ℝ => sInf (measureDensityRatios μ Γ r)) atTop

/-- The measure `dμ_φ = φ'(x) dx`. -/
def phaseMeasure (φ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (deriv φ x))

namespace Densities

/-- The fundamental theorem of calculus for a measure with a continuous nonnegative density. -/
lemma withDensity_Icc_eq {w F : ℝ → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x) {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ x ∈ Icc a b, HasDerivAt F (w x) x) :
    volume.withDensity (fun x => ENNReal.ofReal (w x)) (Icc a b) = ENNReal.ofReal (F b - F a) := by
  rw [withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hw.integrableOn_Icc (ae_of_all _ hw0),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab])
      (hw.intervalIntegrable _ _)]

/-- The derivative of a monotone function is nonnegative. -/
lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (x : ℝ) : 0 ≤ deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [slope_def_field]
    rcases le_total x y with hxy | hxy
    · exact div_nonneg (sub_nonneg.2 (hf hxy)) (sub_nonneg.2 hxy)
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hf hxy)) (sub_nonpos.2 hxy)
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- Counting points through a strictly increasing map. -/
lemma encard_image_inter_Ioo {φ : ℝ → ℝ} (hmono : StrictMono φ) (Γ : Set ℝ) (a b : ℝ) :
    (φ '' Γ ∩ Ioo (φ a) (φ b)).encard = (Γ ∩ Ioo a b).encard := by
  have h : φ '' Γ ∩ Ioo (φ a) (φ b) = φ '' (Γ ∩ Ioo a b) := by
    ext t
    simp only [mem_inter_iff, mem_image, mem_Ioo]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h1, h2⟩
      exact ⟨u, ⟨hu, hmono.lt_iff_lt.1 h1, hmono.lt_iff_lt.1 h2⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, hmono h1, hmono h2⟩
  rw [h, hmono.injective.encard_image]

/-- Closing an open interval adds at most two points. -/
lemma encard_inter_Icc_le (Γ : Set ℝ) (a b : ℝ) :
    ((Γ ∩ Icc a b).encard : ℝ≥0∞) ≤ ((Γ ∩ Ioo a b).encard : ℝ≥0∞) + 2 := by
  have hsub : Γ ∩ Icc a b ⊆ (Γ ∩ Ioo a b) ∪ {a, b} := by
    rintro t ⟨ht, h1, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact Or.inl ⟨ht, h1, h2⟩
      · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1.symm)
  have h2 : ({a, b} : Set ℝ).encard ≤ 2 := by
    calc ({a, b} : Set ℝ).encard ≤ ({b} : Set ℝ).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton, one_add_one_eq_two]
  have h3 : (Γ ∩ Icc a b).encard ≤ (Γ ∩ Ioo a b).encard + 2 :=
    (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans (add_le_add le_rfl h2))
  have h4 := ENat.toENNReal_le.2 h3
  simpa using h4

/-- A nonempty bounded order-connected subset of `ℝ` lies between the open and the closed
interval with the same endpoints. -/
lemma ordConnected_sandwich {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty)
    (hb : Bornology.IsBounded I) :
    sInf I ≤ sSup I ∧ Ioo (sInf I) (sSup I) ⊆ I ∧ I ⊆ Icc (sInf I) (sSup I) := by
  obtain ⟨hbb, hba⟩ := isBounded_iff_bddBelow_bddAbove.1 hb
  obtain ⟨t₀, ht₀⟩ := hne
  refine ⟨(csInf_le hbb ht₀).trans (le_csSup hba ht₀), fun t ht => ?_,
    fun t ht => ⟨csInf_le hbb ht, le_csSup hba ht⟩⟩
  obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩ ht.1
  obtain ⟨v, hv, htv⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ ht.2
  exact hI.out hu hv ⟨hut.le, htv.le⟩

/-- The cardinality of a set is bounded by any bound on its finite subsets. -/
lemma encard_le_of_forall_finite {S : Set ℝ} {c : ℝ≥0∞}
    (h : ∀ F ⊆ S, F.Finite → (F.encard : ℝ≥0∞) ≤ c) : (S.encard : ℝ≥0∞) ≤ c := by
  rcases S.finite_or_infinite with hS | hS
  · exact h S subset_rfl hS
  · have hc : c = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun t => ?_
      obtain ⟨F, hFS, hFc⟩ := hS.exists_subset_card_eq ⌈t⌉₊
      have h1 := h (F : Set ℝ) hFS F.finite_toSet
      rw [Set.encard_coe_eq_coe_finsetCard, hFc, ENat.toENNReal_coe] at h1
      calc (t : ℝ≥0∞) ≤ ((⌈t⌉₊ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 (Nat.le_ceil t)
        _ = (⌈t⌉₊ : ℝ≥0∞) := ENNReal.coe_natCast _
        _ ≤ c := h1
    rw [hc]
    exact le_top

/-- A finite subset of an open interval stays inside slightly smaller open intervals. -/
lemma eventually_finite_subset_Ioo {F : Set ℝ} (hF : F.Finite) {p q : ℝ} (hFpq : F ⊆ Ioo p q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ⊆ Ioo (p + ε) (q - ε) := by
  have h : ∀ f ∈ F, ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ∈ Ioo (p + ε) (q - ε) := by
    intro f hf
    have h1 := hFpq hf
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < min (f - p) (q - f) :=
      eventually_lt_nhds (lt_min (by linarith [h1.1]) (by linarith [h1.2]))
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with ε hε
    exact ⟨by linarith [min_le_left (f - p) (q - f)], by linarith [min_le_right (f - p) (q - f)]⟩
  filter_upwards [(Filter.eventually_all_finite hF).2 h] with ε hε
  exact fun f hf => hε f hf

/-- The measure `μ_φ` of an interval with endpoints `a ≤ b` is `φ(b) - φ(a)`. -/
lemma phaseMeasure_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hmono : Monotone φ) {I : Set ℝ}
    {a b : ℝ} (hab : a ≤ b) (h1 : Ioo a b ⊆ I) (h2 : I ⊆ Icc a b) :
    phaseMeasure φ I = ENNReal.ofReal (φ b - φ a) := by
  have hc : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hIcc : phaseMeasure φ (Icc a b) = ENNReal.ofReal (φ b - φ a) :=
    withDensity_Icc_eq hc (deriv_nonneg_of_monotone hmono) hab fun x _ => (hd x).hasDerivAt
  have hIoo : phaseMeasure φ (Ioo a b) = phaseMeasure φ (Icc a b) := by
    unfold phaseMeasure
    rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Icc]
    exact setLIntegral_congr Ioo_ae_eq_Icc
  refine le_antisymm ((measure_mono h2).trans hIcc.le) ?_
  calc ENNReal.ofReal (φ b - φ a) = phaseMeasure φ (Ioo a b) := (hIoo.trans hIcc).symm
    _ ≤ phaseMeasure φ I := measure_mono h1

end Densities

/-- **(5.10)**: for `φ ∈ C¹(ℝ)` strictly increasing, `D^±_{μ_φ}(Γ) = D^±_φ(Γ)`. -/
theorem eq_5_10 {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hmono : StrictMono φ) (Γ : Set ℝ) :
    upperDensityMeasure (phaseMeasure φ) Γ = upperDensity φ Γ ∧
      lowerDensityMeasure (phaseMeasure φ) Γ = lowerDensity φ Γ := by
  have hcont : Continuous φ := hφ.continuous
  -- from an interval of `μ_φ`-measure `r` to a ball of length `r` in `φ(ℝ)`
  have hAB : ∀ r, 0 < r → ∀ q ∈ measureDensityRatios (phaseMeasure φ) Γ r,
      ∃ q' ∈ densityRatios φ Γ r, q' ≤ q ∧ q ≤ q' + 2 / ENNReal.ofReal r := by
    intro r hr q hq
    obtain ⟨I, hIoc, hIne, hIb, hIμ, rfl⟩ := hq
    obtain ⟨hab, h1, h2⟩ := Densities.ordConnected_sandwich hIoc hIne hIb
    have hμI := Densities.phaseMeasure_eq hφ hmono.monotone hab h1 h2
    have hr' : φ (sSup I) - φ (sInf I) = r :=
      (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 (hmono.monotone hab)) hr.le).1
        (hμI.symm.trans hIμ)
    have hab' : sInf I < sSup I := by
      rcases hab.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [h] at hr'
        linarith
    have hJeq : Metric.ball ((φ (sInf I) + φ (sSup I)) / 2) ((φ (sSup I) - φ (sInf I)) / 2) =
        Ioo (φ (sInf I)) (φ (sSup I)) := by
      rw [Real.ball_eq_Ioo]
      congr 1 <;> ring
    have hvol : volume (Metric.ball ((φ (sInf I) + φ (sSup I)) / 2)
        ((φ (sSup I) - φ (sInf I)) / 2)) = ENNReal.ofReal r := by
      rw [Real.volume_ball]
      congr 1
      linarith
    refine ⟨((φ '' Γ ∩ Metric.ball ((φ (sInf I) + φ (sSup I)) / 2)
      ((φ (sSup I) - φ (sInf I)) / 2)).encard : ℝ≥0∞) / volume (Metric.ball
      ((φ (sInf I) + φ (sSup I)) / 2) ((φ (sSup I) - φ (sInf I)) / 2)),
      ⟨(φ (sInf I) + φ (sSup I)) / 2, (φ (sSup I) - φ (sInf I)) / 2, by linarith, ?_, hvol, rfl⟩,
      ?_, ?_⟩
    · rw [hJeq]
      intro t ht
      obtain ⟨u, -, hu⟩ := intermediate_value_Ioo hab hcont.continuousOn ht
      exact ⟨u, hu⟩
    · rw [hIμ, hvol, hJeq, Densities.encard_image_inter_Ioo hmono]
      exact ENNReal.div_le_div_right
        (ENat.toENNReal_le.2 (Set.encard_le_encard (inter_subset_inter_right _ h1))) _
    · rw [hIμ, hvol, hJeq, Densities.encard_image_inter_Ioo hmono, ← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      exact (ENat.toENNReal_le.2 (Set.encard_le_encard (inter_subset_inter_right _ h2))).trans
        (Densities.encard_inter_Icc_le Γ _ _)
  -- from a ball of length `2R` to an interval of `μ_φ`-measure `2R - 2ε`
  have hBA : ∀ x R ε, 0 < ε → ε < R → Metric.ball x R ⊆ range φ →
      ((φ '' Γ ∩ Ioo (x - R + ε) (x + R - ε)).encard : ℝ≥0∞) / ENNReal.ofReal (2 * R - 2 * ε) ∈
        measureDensityRatios (phaseMeasure φ) Γ (2 * R - 2 * ε) := by
    intro x R ε hε hεR hJ
    have hp : x - R + ε ∈ Metric.ball x R := by
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith
    have hq : x + R - ε ∈ Metric.ball x R := by
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith
    obtain ⟨a, ha⟩ := hJ hp
    obtain ⟨b, hb⟩ := hJ hq
    have hab : a < b := hmono.lt_iff_lt.1 (by rw [ha, hb]; linarith)
    have hμ : phaseMeasure φ (Ioo a b) = ENNReal.ofReal (2 * R - 2 * ε) := by
      rw [Densities.phaseMeasure_eq hφ hmono.monotone hab.le subset_rfl Ioo_subset_Icc_self, ha, hb]
      congr 1
      ring
    refine ⟨Ioo a b, ordConnected_Ioo, nonempty_Ioo.2 hab, Metric.isBounded_Ioo a b, hμ, ?_⟩
    rw [hμ, ← ha, ← hb, Densities.encard_image_inter_Ioo hmono]
  -- upper densities
  have hup1 : upperDensityMeasure (phaseMeasure φ) Γ ≤ upperDensity φ Γ := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rcases eq_or_ne c ⊤ with hct | hct
    · rw [hct]
      exact le_top
    obtain ⟨b', hb'1, hb'2⟩ := exists_between hc
    have hlim : limsup (fun r : ℝ => sSup (densityRatios φ Γ r)) atTop < b' := hb'1
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hlim)
    have hcb : c - b' ≠ 0 := (tsub_pos_of_lt hb'2).ne'
    have hcb' : c - b' ≠ ⊤ := ne_top_of_le_ne_top hct tsub_le_self
    have hηpos : 0 < (c - b').toReal := ENNReal.toReal_pos hcb hcb'
    have hbη : b' + ENNReal.ofReal (c - b').toReal = c := by
      rw [ENNReal.ofReal_toReal hcb', add_tsub_cancel_of_le hb'2.le]
    unfold upperDensityMeasure
    refine Filter.limsup_le_of_le (h := Filter.eventually_atTop.2
      ⟨max R₀ (2 / (c - b').toReal), fun r hr => ?_⟩)
    have hr1 := le_trans (le_max_right _ _) hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
    refine sSup_le fun q hq => ?_
    obtain ⟨q', hq', -, hqq'⟩ := hAB r hr0 q hq
    have h1 : q' ≤ b' := (le_sSup hq').trans (hR₀ r (le_trans (le_max_left _ _) hr)).le
    have h2 : 2 / ENNReal.ofReal r ≤ ENNReal.ofReal (c - b').toReal := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos hr0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hr0]
      rw [div_le_iff₀ hηpos] at hr1
      linarith
    calc q ≤ q' + 2 / ENNReal.ofReal r := hqq'
      _ ≤ b' + ENNReal.ofReal (c - b').toReal := add_le_add h1 h2
      _ = c := hbη
  have hup2 : upperDensity φ Γ ≤ upperDensityMeasure (phaseMeasure φ) Γ := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hlim : limsup (fun r : ℝ => sSup (measureDensityRatios (phaseMeasure φ) Γ r)) atTop < c :=
      hc
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hlim)
    unfold upperDensity
    refine Filter.limsup_le_of_le (h := Filter.eventually_atTop.2 ⟨max R₀ 0 + 1, fun r hr => ?_⟩)
    have hr0 : 0 < r := by linarith [le_max_right R₀ 0]
    refine sSup_le ?_
    rintro q ⟨x, R, hR, hJ, hvol, rfl⟩
    rw [Real.volume_ball] at hvol ⊢
    have h2R : 2 * R = r := (ENNReal.ofReal_eq_ofReal_iff (by positivity) hr0.le).1 hvol
    rw [h2R, ENNReal.div_le_iff (by simpa using hr0) ENNReal.ofReal_ne_top]
    refine Densities.encard_le_of_forall_finite fun F hFS hF => ?_
    have hFJ : F ⊆ Ioo (x - R) (x + R) := fun t ht => by
      have := (hFS ht).2
      rwa [Real.ball_eq_Ioo] at this
    have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min R (1 / 2) :=
      (eventually_lt_nhds (lt_min hR (by norm_num))).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, ⟨hεF, hεR⟩, hεpos⟩ :=
      (((Densities.eventually_finite_subset_Ioo hF hFJ).and hev2).and
        eventually_mem_nhdsWithin).exists
    have hεpos' : 0 < ε := hεpos
    have hεR' : ε < R := lt_of_lt_of_le hεR (min_le_left _ _)
    have hε2 : ε < 1 / 2 := lt_of_lt_of_le hεR (min_le_right _ _)
    have hmem := hBA x R ε hεpos' hεR' hJ
    have hscale : R₀ ≤ 2 * R - 2 * ε := by linarith [le_max_left R₀ 0]
    have hpos : 0 < 2 * R - 2 * ε := by linarith
    have hlt := (le_sSup hmem).trans_lt (hR₀ _ hscale)
    rw [ENNReal.div_lt_iff (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top)] at hlt
    calc (F.encard : ℝ≥0∞) ≤ ((φ '' Γ ∩ Ioo (x - R + ε) (x + R - ε)).encard : ℝ≥0∞) :=
          ENat.toENNReal_le.2 (Set.encard_le_encard (subset_inter (fun t ht => (hFS ht).1) hεF))
      _ ≤ c * ENNReal.ofReal (2 * R - 2 * ε) := hlt.le
      _ ≤ c * ENNReal.ofReal r := by
          gcongr
          linarith
  -- lower densities
  have hlow1 : lowerDensity φ Γ ≤ lowerDensityMeasure (phaseMeasure φ) Γ := by
    unfold lowerDensity lowerDensityMeasure
    refine Filter.liminf_le_liminf (Filter.eventually_atTop.2 ⟨1, fun r hr => ?_⟩)
    refine le_sInf fun q hq => ?_
    obtain ⟨q', hq', hq'q, -⟩ := hAB r (by linarith) q hq
    exact (sInf_le hq').trans hq'q
  have hlow2 : lowerDensityMeasure (phaseMeasure φ) Γ ≤ lowerDensity φ Γ := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hlim : c < liminf (fun r : ℝ => sInf (measureDensityRatios (phaseMeasure φ) Γ r)) atTop :=
      hc
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_lt_liminf hlim)
    have hct : c ≠ ⊤ := ne_top_of_lt hc
    unfold lowerDensity
    refine Filter.le_liminf_of_le (h := Filter.eventually_atTop.2 ⟨max R₀ 0 + 1, fun r hr => ?_⟩)
    have hr0 : 0 < r := by linarith [le_max_right R₀ 0]
    refine le_sInf ?_
    rintro q ⟨x, R, hR, hJ, hvol, rfl⟩
    rw [Real.volume_ball] at hvol ⊢
    have h2R : 2 * R = r := (ENNReal.ofReal_eq_ofReal_iff (by positivity) hr0.le).1 hvol
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hR)) (Or.inl ENNReal.ofReal_ne_top)]
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal (2 * R - 2 * ε) ≤
        ((φ '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) := by
      have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min R (1 / 2) :=
        (eventually_lt_nhds (lt_min hR (by norm_num))).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev2, eventually_mem_nhdsWithin] with ε hεR hεpos
      have hεpos' : 0 < ε := hεpos
      have hεR' : ε < R := lt_of_lt_of_le hεR (min_le_left _ _)
      have hε2 : ε < 1 / 2 := lt_of_lt_of_le hεR (min_le_right _ _)
      have hmem := hBA x R ε hεpos' hεR' hJ
      have hscale : R₀ ≤ 2 * R - 2 * ε := by linarith [le_max_left R₀ 0]
      have hpos : 0 < 2 * R - 2 * ε := by linarith
      have hlt := (hR₀ _ hscale).trans_le (sInf_le hmem)
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hpos))
        (Or.inl ENNReal.ofReal_ne_top)] at hlt
      refine hlt.le.trans ?_
      refine ENat.toENNReal_le.2 (Set.encard_le_encard (inter_subset_inter_right _ ?_))
      intro t ht
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlimit : Tendsto (fun ε : ℝ => c * ENNReal.ofReal (2 * R - 2 * ε)) (𝓝[>] 0)
        (𝓝 (c * ENNReal.ofReal (2 * R))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr hct)
      refine ENNReal.tendsto_ofReal ?_
      have hc' : Continuous (fun ε : ℝ => 2 * R - 2 * ε) := by fun_prop
      have := hc'.tendsto 0
      simp only [mul_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlimit hev
  exact ⟨le_antisymm hup1 hup2, le_antisymm hlow2 hlow1⟩

/-- **(5.11)**: if moreover `φ(ℝ) = ℝ`, then `D^±_φ(Γ) = D^±(φ(Γ))`, the classical Beurling
densities (`F = id` in (1.5)). -/
theorem eq_5_11 {φ : ℝ → ℝ} (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    (Γ : Set ℝ) :
    upperDensity φ Γ = upperDensity id (φ '' Γ) ∧ lowerDensity φ Γ = lowerDensity id (φ '' Γ) := by
  have h : ∀ r, densityRatios φ Γ r = densityRatios id (φ '' Γ) r := by
    intro r
    simp only [densityRatios, hsurj.range_eq, Set.range_id, Set.image_id]
  exact ⟨by simp only [upperDensity, h], by simp only [lowerDensity, h]⟩

/-- **Definition 5.2**: `μ` is doubling if `μ(2I) ≤ C μ(I)` for every bounded interval `I`
(here: closed intervals `[x - r, x + r]`, `r > 0`). -/
def IsDoubling (μ : Measure ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x r : ℝ, 0 < r →
    μ (Icc (x - 2 * r) (x + 2 * r)) ≤ C * μ (Icc (x - r) (x + r))

namespace Densities

/-- Upper bound for a measure with a density on a closed interval. -/
lemma withDensity_Icc_le {w : ℝ → ℝ} {a b M : ℝ} (hM : ∀ t ∈ Icc a b, w t ≤ M) (hM0 : 0 ≤ M) :
    volume.withDensity (fun x => ENNReal.ofReal (w x)) (Icc a b) ≤
      ENNReal.ofReal (M * (b - a)) := by
  rw [withDensity_apply _ measurableSet_Icc]
  calc ∫⁻ x in Icc a b, ENNReal.ofReal (w x) ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal M :=
        setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal (hM t ht)
    _ = ENNReal.ofReal (M * (b - a)) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hM0]

/-- Lower bound for a measure with a density on a closed interval. -/
lemma le_withDensity_Icc {w : ℝ → ℝ} (hw : Measurable w) {a b m : ℝ}
    (hm : ∀ t ∈ Icc a b, m ≤ w t) (hm0 : 0 ≤ m) :
    ENNReal.ofReal (m * (b - a)) ≤ volume.withDensity (fun x => ENNReal.ofReal (w x)) (Icc a b) := by
  rw [withDensity_apply _ measurableSet_Icc]
  calc ENNReal.ofReal (m * (b - a)) = ∫⁻ _ in Icc a b, ENNReal.ofReal m := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hm0]
    _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal (w x) :=
        setLIntegral_mono hw.ennreal_ofReal fun t ht => ENNReal.ofReal_le_ofReal (hm t ht)

/-- For `-1 < γ ≤ 0`, the measure of `[-s, s]` for the weight `(1 + |x|)^γ` is at most
`2 s (1 + s)^γ / (γ + 1)`. -/
lemma sym_bound {γ : ℝ} (hγ : -1 < γ) (hγ0 : γ ≤ 0) {s : ℝ} (hs : 0 ≤ s) :
    volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ)) (Icc (-s) s) ≤
      ENNReal.ofReal (2 * s * (1 + s) ^ γ / (γ + 1)) := by
  have hγ1 : 0 < γ + 1 := by linarith
  have hbase : ∀ x : ℝ, 1 + |x| ≠ 0 := fun x => by positivity
  have hwc : Continuous (fun x : ℝ => (1 + |x|) ^ γ) :=
    (continuous_const.add continuous_abs).rpow_const fun x => Or.inl (hbase x)
  have hw0 : ∀ x : ℝ, 0 ≤ (1 + |x|) ^ γ := fun x => by positivity
  have hpos : volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ)) (Icc 0 s) =
      ENNReal.ofReal (((1 + s) ^ (γ + 1) - 1) / (γ + 1)) := by
    rw [withDensity_Icc_eq (w := fun x => (1 + |x|) ^ γ)
      (F := fun y => (1 + y) ^ (γ + 1) / (γ + 1)) hwc hw0 hs ?_]
    · congr 1
      simp only [add_zero, Real.one_rpow]
      ring
    · intro t ht
      have h1 : (1 + t) ≠ 0 := by linarith [ht.1]
      have hd := (((hasDerivAt_id' t).const_add 1).rpow_const (p := γ + 1) (Or.inl h1)).div_const
        (γ + 1)
      convert hd using 1
      rw [abs_of_nonneg ht.1, add_sub_cancel_right, one_mul, mul_div_cancel_left₀ _ hγ1.ne']
  have hneg : volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ)) (Icc (-s) 0) =
      ENNReal.ofReal (((1 + s) ^ (γ + 1) - 1) / (γ + 1)) := by
    rw [withDensity_Icc_eq (w := fun x => (1 + |x|) ^ γ)
      (F := fun y => -((1 - y) ^ (γ + 1) / (γ + 1))) hwc hw0 (by linarith) ?_]
    · congr 1
      simp only [sub_zero, Real.one_rpow, sub_neg_eq_add]
      ring
    · intro t ht
      have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
      have hd := ((((hasDerivAt_id' t).const_sub 1).rpow_const (p := γ + 1)
        (Or.inl h1)).div_const (γ + 1)).neg
      convert hd using 1
      rw [abs_of_nonpos ht.2, add_sub_cancel_right, ← sub_eq_add_neg]
      field_simp
  have hkey : (1 + s) ^ (γ + 1) - 1 ≤ s * (1 + s) ^ γ := by
    rw [Real.rpow_add_one (by linarith)]
    have : (1 + s) ^ γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hγ0
    nlinarith
  have hhalf : ((1 + s) ^ (γ + 1) - 1) / (γ + 1) ≤ s * (1 + s) ^ γ / (γ + 1) := by gcongr
  have hnn : 0 ≤ s * (1 + s) ^ γ / (γ + 1) := by positivity
  calc volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ)) (Icc (-s) s)
      ≤ volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ)) (Icc (-s) 0) +
        volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ)) (Icc 0 s) := by
        rw [← Icc_union_Icc_eq_Icc (show -s ≤ 0 by linarith) hs]
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (s * (1 + s) ^ γ / (γ + 1)) +
        ENNReal.ofReal (s * (1 + s) ^ γ / (γ + 1)) := by
        rw [hpos, hneg]
        gcongr
    _ = ENNReal.ofReal (2 * s * (1 + s) ^ γ / (γ + 1)) := by
        rw [← ENNReal.ofReal_add hnn hnn]
        congr 1
        ring

end Densities

/-- **Example 5.3** (`ex:2.4`, [Grafakos, Ex. 7.1.6]): `(1 + |x|)^γ dx` is doubling for `γ > -1`. -/
theorem example_5_3 {γ : ℝ} (hγ : -1 < γ) :
    IsDoubling (volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ))) := by
  set ν := volume.withDensity (fun x => ENNReal.ofReal ((1 + |x|) ^ γ)) with hν
  have hbase : ∀ x : ℝ, 1 + |x| ≠ 0 := fun x => by positivity
  have hwc : Continuous (fun x : ℝ => (1 + |x|) ^ γ) :=
    (continuous_const.add continuous_abs).rpow_const fun x => Or.inl (hbase x)
  have hwm : Measurable (fun x : ℝ => (1 + |x|) ^ γ) := hwc.measurable
  rcases le_or_gt 0 γ with hγ0 | hγ0
  · -- `γ ≥ 0`: the weight increases with `|x|`
    refine ⟨ENNReal.ofReal (8 * 4 ^ γ), ENNReal.ofReal_ne_top, fun x r hr => ?_⟩
    have hup : ν (Icc (x - 2 * r) (x + 2 * r)) ≤
        ENNReal.ofReal ((1 + |x| + 2 * r) ^ γ * (4 * r)) := by
      have e : x + 2 * r - (x - 2 * r) = 4 * r := by ring
      rw [← e]
      refine Densities.withDensity_Icc_le (w := fun x => (1 + |x|) ^ γ) (fun t ht => ?_)
        (by positivity)
      have h1 := abs_sub_abs_le_abs_sub t x
      have h2 : |t - x| ≤ 2 * r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact Real.rpow_le_rpow (by positivity) (by linarith) hγ0
    have hlow : ENNReal.ofReal ((1 + |x| + r / 2) ^ γ * (r / 2)) ≤ ν (Icc (x - r) (x + r)) := by
      rcases le_or_gt 0 x with hx | hx
      · have e : x + r - (x + r / 2) = r / 2 := by ring
        calc ENNReal.ofReal ((1 + |x| + r / 2) ^ γ * (r / 2))
            = ENNReal.ofReal ((1 + |x| + r / 2) ^ γ * (x + r - (x + r / 2))) := by rw [e]
          _ ≤ ν (Icc (x + r / 2) (x + r)) := by
            refine Densities.le_withDensity_Icc (w := fun x => (1 + |x|) ^ γ) hwm
              (fun t ht => ?_) (by positivity)
            have : |x| + r / 2 ≤ |t| := by
              rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [ht.1])]
              linarith [ht.1]
            exact Real.rpow_le_rpow (by positivity) (by linarith) hγ0
          _ ≤ ν (Icc (x - r) (x + r)) := measure_mono (Icc_subset_Icc (by linarith) le_rfl)
      · have e : x - r / 2 - (x - r) = r / 2 := by ring
        calc ENNReal.ofReal ((1 + |x| + r / 2) ^ γ * (r / 2))
            = ENNReal.ofReal ((1 + |x| + r / 2) ^ γ * (x - r / 2 - (x - r))) := by rw [e]
          _ ≤ ν (Icc (x - r) (x - r / 2)) := by
            refine Densities.le_withDensity_Icc (w := fun x => (1 + |x|) ^ γ) hwm
              (fun t ht => ?_) (by positivity)
            have : |x| + r / 2 ≤ |t| := by
              rw [abs_of_neg hx, abs_of_neg (by linarith [ht.2])]
              linarith [ht.2]
            exact Real.rpow_le_rpow (by positivity) (by linarith) hγ0
          _ ≤ ν (Icc (x - r) (x + r)) := measure_mono (Icc_subset_Icc le_rfl (by linarith))
    have hcomp : (1 + |x| + 2 * r) ^ γ * (4 * r) ≤
        8 * 4 ^ γ * ((1 + |x| + r / 2) ^ γ * (r / 2)) := by
      have h1 : (1 + |x| + 2 * r) ^ γ ≤ (4 * (1 + |x| + r / 2)) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg x]) hγ0
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 4 * r)
      linarith
    calc ν (Icc (x - 2 * r) (x + 2 * r)) ≤ ENNReal.ofReal ((1 + |x| + 2 * r) ^ γ * (4 * r)) := hup
      _ ≤ ENNReal.ofReal (8 * 4 ^ γ * ((1 + |x| + r / 2) ^ γ * (r / 2))) :=
          ENNReal.ofReal_le_ofReal hcomp
      _ = ENNReal.ofReal (8 * 4 ^ γ) * ENNReal.ofReal ((1 + |x| + r / 2) ^ γ * (r / 2)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (8 * 4 ^ γ) * ν (Icc (x - r) (x + r)) := by gcongr
  · -- `-1 < γ < 0`: the weight decreases with `|x|`
    have hγ1 : 0 < γ + 1 := by linarith
    refine ⟨ENNReal.ofReal (6 / (γ + 1) + 2 * (2 / 5) ^ γ), ENNReal.ofReal_ne_top,
      fun x r hr => ?_⟩
    have hlow : ENNReal.ofReal ((1 + |x| + r) ^ γ * (2 * r)) ≤ ν (Icc (x - r) (x + r)) := by
      have e : x + r - (x - r) = 2 * r := by ring
      rw [← e]
      refine Densities.le_withDensity_Icc (w := fun x => (1 + |x|) ^ γ) hwm (fun t ht => ?_)
        (by positivity)
      have h1 := abs_sub_abs_le_abs_sub t x
      have h2 : |t - x| ≤ r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hγ0.le
    have hP : 0 < (1 + |x| + r) ^ γ := by positivity
    have hQ : 0 < (2 / 5 : ℝ) ^ γ := by positivity
    have hup : ν (Icc (x - 2 * r) (x + 2 * r)) ≤
        ENNReal.ofReal ((6 / (γ + 1) + 2 * (2 / 5) ^ γ) * ((1 + |x| + r) ^ γ * (2 * r))) := by
      rcases le_or_gt |x| (4 * r) with hx | hx
      · -- near the origin
        calc ν (Icc (x - 2 * r) (x + 2 * r)) ≤ ν (Icc (-(6 * r)) (6 * r)) :=
              measure_mono (Icc_subset_Icc (by linarith [neg_abs_le x])
                (by linarith [le_abs_self x]))
          _ ≤ ENNReal.ofReal (2 * (6 * r) * (1 + 6 * r) ^ γ / (γ + 1)) :=
              Densities.sym_bound hγ hγ0.le (by linarith)
          _ ≤ ENNReal.ofReal ((6 / (γ + 1) + 2 * (2 / 5) ^ γ) * ((1 + |x| + r) ^ γ * (2 * r))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (1 + 6 * r) ^ γ ≤ (1 + |x| + r) ^ γ :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hγ0.le
            have h2 : 2 * (6 * r) * (1 + 6 * r) ^ γ / (γ + 1) =
                6 / (γ + 1) * ((1 + 6 * r) ^ γ * (2 * r)) := by
              field_simp
            rw [h2]
            have h3 : 0 ≤ 2 * (2 / 5 : ℝ) ^ γ * ((1 + |x| + r) ^ γ * (2 * r)) := by positivity
            have h4 : (1 + 6 * r) ^ γ * (2 * r) ≤ (1 + |x| + r) ^ γ * (2 * r) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
            have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 6 / (γ + 1))
            nlinarith
      · -- far from the origin
        have e : x + 2 * r - (x - 2 * r) = 4 * r := by ring
        calc ν (Icc (x - 2 * r) (x + 2 * r))
            ≤ ENNReal.ofReal ((2 / 5) ^ γ * (1 + |x| + r) ^ γ * (x + 2 * r - (x - 2 * r))) := by
              refine Densities.withDensity_Icc_le (w := fun x => (1 + |x|) ^ γ) (fun t ht => ?_)
                (by positivity)
              have h1 := abs_sub_abs_le_abs_sub x t
              have h2 : |x - t| ≤ 2 * r := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
              have h3 : (2 / 5) * (1 + |x| + r) ≤ 1 + |t| := by linarith
              calc (1 + |t|) ^ γ ≤ ((2 / 5) * (1 + |x| + r)) ^ γ :=
                    Real.rpow_le_rpow_of_nonpos (by positivity) h3 hγ0.le
                _ = (2 / 5) ^ γ * (1 + |x| + r) ^ γ := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ ENNReal.ofReal ((6 / (γ + 1) + 2 * (2 / 5) ^ γ) * ((1 + |x| + r) ^ γ * (2 * r))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [e]
            have h0 : 0 ≤ 6 / (γ + 1) * ((1 + |x| + r) ^ γ * (2 * r)) := by positivity
            nlinarith
    calc ν (Icc (x - 2 * r) (x + 2 * r))
        ≤ ENNReal.ofReal ((6 / (γ + 1) + 2 * (2 / 5) ^ γ) * ((1 + |x| + r) ^ γ * (2 * r))) := hup
      _ = ENNReal.ofReal (6 / (γ + 1) + 2 * (2 / 5) ^ γ) *
          ENNReal.ofReal ((1 + |x| + r) ^ γ * (2 * r)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (6 / (γ + 1) + 2 * (2 / 5) ^ γ) * ν (Icc (x - r) (x + r)) := by gcongr

/-- **Remark 5.4** (`rem:2.5`): if `f, w ≥ 0` are continuous, `f ≍ w`, and `w dx` is doubling, then
`f dx` is doubling. -/
theorem remark_5_4 {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w) (hf0 : ∀ x, 0 ≤ f x)
    (hw0 : ∀ x, 0 ≤ w x) {c C : ℝ} (hc : 0 < c) (hcC : ∀ x, c * w x ≤ f x ∧ f x ≤ C * w x)
    (hdoub : IsDoubling (volume.withDensity (fun x => ENNReal.ofReal (w x)))) :
    IsDoubling (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
  obtain ⟨D, hDtop, hD⟩ := hdoub
  have hup : ∀ s, MeasurableSet s → volume.withDensity (fun x => ENNReal.ofReal (f x)) s ≤
      ENNReal.ofReal (max C 0) * volume.withDensity (fun x => ENNReal.ofReal (w x)) s := by
    intro s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal
      ((hcC y).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw0 y)))
  have hlow : ∀ s, MeasurableSet s → volume.withDensity (fun x => ENNReal.ofReal (w x)) s ≤
      ENNReal.ofReal (1 / c) * volume.withDensity (fun x => ENNReal.ofReal (f x)) s := by
    intro s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith [(hcC y).1]
  refine ⟨ENNReal.ofReal (max C 0) * D * ENNReal.ofReal (1 / c),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDtop) ENNReal.ofReal_ne_top,
    fun x r hr => ?_⟩
  calc volume.withDensity (fun x => ENNReal.ofReal (f x)) (Icc (x - 2 * r) (x + 2 * r))
      ≤ ENNReal.ofReal (max C 0) *
        volume.withDensity (fun x => ENNReal.ofReal (w x)) (Icc (x - 2 * r) (x + 2 * r)) :=
        hup _ measurableSet_Icc
    _ ≤ ENNReal.ofReal (max C 0) *
        (D * volume.withDensity (fun x => ENNReal.ofReal (w x)) (Icc (x - r) (x + r))) := by
        gcongr
        exact hD x r hr
    _ ≤ ENNReal.ofReal (max C 0) * (D * (ENNReal.ofReal (1 / c) *
        volume.withDensity (fun x => ENNReal.ofReal (f x)) (Icc (x - r) (x + r)))) := by
        gcongr
        exact hlow _ measurableSet_Icc
    _ = ENNReal.ofReal (max C 0) * D * ENNReal.ofReal (1 / c) *
        volume.withDensity (fun x => ENNReal.ofReal (f x)) (Icc (x - r) (x + r)) := by
        ring

/-- **Definition 5.5** (`def:2.6`): `Γ ⊆ ℝ` is uniformly discrete. -/
def IsUniformlyDiscrete (Γ : Set ℝ) : Prop :=
  ∃ δ > 0, ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → δ ≤ |γ - γ'|

namespace Densities

/-- A finite upper Beurling density gives a uniform bound on the number of points in unit
intervals. -/
lemma local_bound {Γ : Set ℝ} (hD : upperDensity id Γ < ⊤) :
    ∃ K : ℕ, ∀ x : ℝ, (Γ ∩ Icc x (x + 1)).encard ≤ K := by
  have hD' : limsup (fun r : ℝ => sSup (densityRatios id Γ r)) atTop < ⊤ := hD
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hD')
  set r : ℝ := max R₀ 2 with hr
  have hr2 : 2 ≤ r := le_max_right _ _
  have hrpos : 0 < r := by linarith
  set M := sSup (densityRatios id Γ r) with hM
  have hMlt : M < ⊤ := hR₀ r (le_max_left _ _)
  have hfin : M * ENNReal.ofReal r ≠ ⊤ := ENNReal.mul_ne_top hMlt.ne ENNReal.ofReal_ne_top
  refine ⟨⌈(M * ENNReal.ofReal r).toReal⌉₊, fun x => ?_⟩
  have hsub : Icc x (x + 1) ⊆ Metric.ball (x + 1 / 2) (r / 2) := by
    intro t ht
    rw [Real.ball_eq_Ioo]
    constructor <;> linarith [ht.1, ht.2]
  have hmem : ((id '' Γ ∩ Metric.ball (x + 1 / 2) (r / 2)).encard : ℝ≥0∞) /
      volume (Metric.ball (x + 1 / 2) (r / 2)) ∈ densityRatios id Γ r := by
    refine ⟨x + 1 / 2, r / 2, by linarith, by simp, ?_, rfl⟩
    rw [Real.volume_ball]
    congr 1
    ring
  have hle := le_sSup hmem
  rw [← hM, Real.volume_ball, show 2 * (r / 2) = r by ring,
    ENNReal.div_le_iff (by simpa using hrpos) ENNReal.ofReal_ne_top, Set.image_id] at hle
  have h1 : ((Γ ∩ Icc x (x + 1)).encard : ℝ≥0∞) ≤ M * ENNReal.ofReal r :=
    le_trans (ENat.toENNReal_le.2 (Set.encard_le_encard (inter_subset_inter_right _ hsub))) hle
  have h2 : M * ENNReal.ofReal r ≤ ((⌈(M * ENNReal.ofReal r).toReal⌉₊ : ℕ) : ℝ≥0∞) := by
    calc M * ENNReal.ofReal r = ENNReal.ofReal ((M * ENNReal.ofReal r).toReal) :=
          (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (⌈(M * ENNReal.ofReal r).toReal⌉₊ : ℝ) :=
          ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      _ = _ := ENNReal.ofReal_natCast _
  have h3 := h1.trans h2
  rw [← ENat.toENNReal_coe] at h3
  exact ENat.toENNReal_le.1 h3

/-- A set with at most `K` points in each unit interval is a finite disjoint union of
uniformly discrete sets. -/
lemma decomposition {Γ : Set ℝ} {K : ℕ} (hK : ∀ x : ℝ, (Γ ∩ Icc x (x + 1)).encard ≤ K) :
    ∃ (N : ℕ) (Γs : Fin N → Set ℝ), (⋃ i, Γs i) = Γ ∧
      (∀ i j, i ≠ j → Disjoint (Γs i) (Γs j)) ∧ ∀ i, IsUniformlyDiscrete (Γs i) := by
  have hcell : ∀ n : ℤ, (Γ ∩ Ico (n : ℝ) (n + 1)).Finite ∧
      (Γ ∩ Ico (n : ℝ) (n + 1)).ncard ≤ K := by
    intro n
    have h := (Set.encard_le_encard (inter_subset_inter_right Γ
      (Ico_subset_Icc_self (a := (n : ℝ) + 1) (b := (n : ℝ))))).trans (hK n)
    exact Set.encard_le_coe_iff_finite_ncard_le.1 h
  have hmemcell : ∀ γ : ℝ, γ ∈ Ico (⌊γ⌋ : ℝ) (⌊γ⌋ + 1) :=
    fun γ => ⟨Int.floor_le γ, Int.lt_floor_add_one γ⟩
  let idx : ℝ → ℕ := fun γ => (Γ ∩ Ico (⌊γ⌋ : ℝ) γ).ncard
  let col : ℝ → ℕ := fun γ => 2 * idx γ + (⌊γ⌋ % 2).toNat
  have hidx_lt : ∀ γ ∈ Γ, idx γ < K := by
    intro γ hγ
    have hss : Γ ∩ Ico (⌊γ⌋ : ℝ) γ ⊂ Γ ∩ Ico (⌊γ⌋ : ℝ) (⌊γ⌋ + 1) := by
      rw [Set.ssubset_iff_of_subset
        (inter_subset_inter_right Γ (Ico_subset_Ico_right (hmemcell γ).2.le))]
      exact ⟨γ, ⟨hγ, hmemcell γ⟩, fun h => lt_irrefl γ h.2.2⟩
    exact lt_of_lt_of_le (Set.ncard_lt_ncard hss (hcell ⌊γ⌋).1) (hcell ⌊γ⌋).2
  have hidx_mono : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, ⌊γ⌋ = ⌊γ'⌋ → γ < γ' → idx γ < idx γ' := by
    intro γ hγ γ' hγ' hfl hlt
    have hss : Γ ∩ Ico (⌊γ⌋ : ℝ) γ ⊂ Γ ∩ Ico (⌊γ'⌋ : ℝ) γ' := by
      rw [hfl, Set.ssubset_iff_of_subset (inter_subset_inter_right Γ (Ico_subset_Ico_right hlt.le))]
      refine ⟨γ, ⟨hγ, ?_, hlt⟩, fun h => lt_irrefl γ h.2.2⟩
      rw [← hfl]
      exact Int.floor_le γ
    have hfin : (Γ ∩ Ico (⌊γ'⌋ : ℝ) γ').Finite :=
      (hcell ⌊γ'⌋).1.subset (inter_subset_inter_right Γ (Ico_subset_Ico_right (hmemcell γ').2.le))
    exact Set.ncard_lt_ncard hss hfin
  refine ⟨2 * K, fun i => {γ | γ ∈ Γ ∧ col γ = i}, ?_, ?_, ?_⟩
  · ext γ
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨i, hγ, -⟩
      exact hγ
    · intro hγ
      have h1 := hidx_lt γ hγ
      have h2 : (⌊γ⌋ % 2).toNat < 2 := by omega
      exact ⟨⟨col γ, by simp only [col]; omega⟩, hγ, rfl⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro γ ⟨-, hi⟩ ⟨-, hj⟩
    exact hij (Fin.ext (hi.symm.trans hj))
  · intro i
    refine ⟨1, one_pos, ?_⟩
    rintro γ ⟨hγ, hi⟩ γ' ⟨hγ', hi'⟩ hne
    have hcol : col γ = col γ' := hi.trans hi'.symm
    simp only [col] at hcol
    have hb1 : (⌊γ⌋ % 2).toNat < 2 := by omega
    have hb2 : (⌊γ'⌋ % 2).toNat < 2 := by omega
    have hpar : (⌊γ⌋ % 2).toNat = (⌊γ'⌋ % 2).toNat := by omega
    have hid : idx γ = idx γ' := by omega
    by_cases hfl : ⌊γ⌋ = ⌊γ'⌋
    · exfalso
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hidx_mono γ hγ γ' hγ' hfl hlt).ne hid
      · exact (hidx_mono γ' hγ' γ hγ hfl.symm hlt).ne hid.symm
    · have h2 : ⌊γ⌋ + 2 ≤ ⌊γ'⌋ ∨ ⌊γ'⌋ + 2 ≤ ⌊γ⌋ := by omega
      have e1 := Int.floor_le γ
      have e2 := Int.lt_floor_add_one γ
      have e3 := Int.floor_le γ'
      have e4 := Int.lt_floor_add_one γ'
      rcases h2 with h2 | h2
      · have h2' : (⌊γ⌋ : ℝ) + 2 ≤ ⌊γ'⌋ := by exact_mod_cast h2
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      · have h2' : (⌊γ'⌋ : ℝ) + 2 ≤ ⌊γ⌋ := by exact_mod_cast h2
        rw [abs_of_pos (by linarith)]
        linarith

end Densities

/-- **Remark 5.6** (`rem:2.7`): if `D^+(Γ) < ∞`, then `Γ` has a uniform local bound and is a finite
disjoint union of uniformly discrete sets. -/
theorem remark_5_6 {Γ : Set ℝ} (hD : upperDensity id Γ < ⊤) :
    (∃ K : ℕ, ∀ x : ℝ, (Γ ∩ Icc x (x + 1)).encard ≤ K) ∧
    ∃ (N : ℕ) (Γs : Fin N → Set ℝ), (⋃ i, Γs i) = Γ ∧
      (∀ i j, i ≠ j → Disjoint (Γs i) (Γs j)) ∧ ∀ i, IsUniformlyDiscrete (Γs i) := by
  obtain ⟨K, hK⟩ := Densities.local_bound hD
  exact ⟨⟨K, hK⟩, Densities.decomposition hK⟩

/-- Property (P₁) of Section 5.4 with explicit constants: `φ' ≍ ℓ (1+|x|)^{β-1}`, `β = 1/α`, with
constants `c₁, C₁` independent of `ℓ`. -/
def PropertyP1 (α : ℝ) (ℓ : ℕ) (c₁ C₁ : ℝ) (φ : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ ∀ x : ℝ,
    c₁ * ℓ * (1 + |x|) ^ (1 / α - 1) ≤ deriv φ x ∧ deriv φ x ≤ C₁ * ℓ * (1 + |x|) ^ (1 / α - 1)

namespace Densities

/-- On `[0, ∞)`, `G_α(x) = x^{1/α}`. -/
lemma Gfun_of_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : Gfun α x = x ^ (1 / α) := by
  rcases hx.lt_or_eq with hx | hx
  · simp [Gfun, Real.sign_of_pos hx, abs_of_pos hx]
  · subst hx
    rw [Real.zero_rpow (one_div_pos.2 hα).ne']
    simp [Gfun]

/-- On `(-∞, 0]`, `G_α(x) = -(-x)^{1/α}`. -/
lemma Gfun_of_nonpos {α x : ℝ} (hα : 0 < α) (hx : x ≤ 0) : Gfun α x = -((-x) ^ (1 / α)) := by
  rcases hx.lt_or_eq with hx | hx
  · simp [Gfun, Real.sign_of_neg hx, abs_of_neg hx]
  · subst hx
    rw [neg_zero, Real.zero_rpow (one_div_pos.2 hα).ne', neg_zero]
    simp [Gfun]

/-- `G_α` is strictly increasing. -/
lemma Gfun_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (Gfun α) := by
  have hβ : 0 < 1 / α := one_div_pos.2 hα
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [Gfun_of_nonneg hα hx, Gfun_of_nonneg hα (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hβ
  · rcases le_or_gt 0 y with hy | hy
    · rw [Gfun_of_nonpos hα hx.le, Gfun_of_nonneg hα hy]
      have h1 : 0 < (-x) ^ (1 / α) := Real.rpow_pos_of_pos (by linarith) _
      have h2 : 0 ≤ y ^ (1 / α) := Real.rpow_nonneg hy _
      linarith
    · rw [Gfun_of_nonpos hα hx.le, Gfun_of_nonpos hα hy.le]
      have : (-y) ^ (1 / α) < (-x) ^ (1 / α) :=
        Real.rpow_lt_rpow (by linarith) (by linarith) hβ
      linarith

/-- `G_α(ℝ) = ℝ`. -/
lemma Gfun_surjective {α : ℝ} (hα : 0 < α) : Function.Surjective (Gfun α) := by
  intro y
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨y ^ α, ?_⟩
    rw [Gfun_of_nonneg hα (Real.rpow_nonneg hy _), ← Real.rpow_mul hy, mul_one_div_cancel hα.ne',
      Real.rpow_one]
  · refine ⟨-((-y) ^ α), ?_⟩
    have h0 : 0 ≤ (-y) ^ α := Real.rpow_nonneg (by linarith) _
    rw [Gfun_of_nonpos hα (by linarith), neg_neg, ← Real.rpow_mul (by linarith),
      mul_one_div_cancel hα.ne', Real.rpow_one, neg_neg]

/-- If `β (1 + |x|)^(β - 1) ≤ κ φ'(x)` and `G` is the odd extension of `x ↦ x^β`, `β ≥ 1`, then
`G(b) - G(a) ≤ κ (φ(b) - φ(a))` for `a ≤ b`. -/
lemma sub_le_of_deriv {β κ : ℝ} (hβ : 1 ≤ β) {G φ : ℝ → ℝ}
    (hGp : ∀ x, 0 ≤ x → G x = x ^ β) (hGn : ∀ x, x ≤ 0 → G x = -((-x) ^ β))
    (hφ : Differentiable ℝ φ) (h : ∀ x, β * (1 + |x|) ^ (β - 1) ≤ κ * deriv φ x)
    {a b : ℝ} (hab : a ≤ b) : G b - G a ≤ κ * (φ b - φ a) := by
  have hβ0 : 0 < β := by linarith
  have hβ1 : 0 ≤ β - 1 := by linarith
  have hmono : Monotone (fun x => κ * φ x - G x) := by
    refine MonotoneOn.Iic_union_Ici (a := 0) ?_ ?_
    · have hm : MonotoneOn (fun x => κ * φ x + (-x) ^ β) (Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0) ?_ ?_ ?_
        · exact ((continuous_const.mul hφ.continuous).add
            ((Real.continuous_rpow_const hβ0.le).comp continuous_neg)).continuousOn
        · rw [interior_Iic]
          intro x hx
          have hx0 : x < 0 := hx
          exact (((hφ x).hasDerivAt.const_mul κ).add
            ((hasDerivAt_neg x).rpow_const (p := β) (Or.inl (by linarith)))).differentiableAt.differentiableWithinAt
        · rw [interior_Iic]
          intro x hx
          have hx0 : x < 0 := hx
          have hd : HasDerivAt (fun x => κ * φ x + (-x) ^ β)
              (κ * deriv φ x + -1 * β * (-x) ^ (β - 1)) x :=
            ((hφ x).hasDerivAt.const_mul κ).add
              ((hasDerivAt_neg x).rpow_const (p := β) (Or.inl (by linarith)))
          rw [hd.deriv]
          have h1 := h x
          rw [abs_of_neg hx0] at h1
          have h2 : (-x) ^ (β - 1) ≤ (1 + -x) ^ (β - 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) hβ1
          have h3 := mul_le_mul_of_nonneg_left h2 hβ0.le
          linarith
      refine hm.congr fun x hx => ?_
      simp only [hGn x hx]
      ring
    · have hm : MonotoneOn (fun x => κ * φ x - x ^ β) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((continuous_const.mul hφ.continuous).sub
            (Real.continuous_rpow_const hβ0.le)).continuousOn
        · rw [interior_Ici]
          intro x hx
          have hx0 : 0 < x := hx
          exact (((hφ x).hasDerivAt.const_mul κ).sub
            (Real.hasDerivAt_rpow_const (p := β) (Or.inl hx0.ne'))).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]
          intro x hx
          have hx0 : 0 < x := hx
          have hd : HasDerivAt (fun x => κ * φ x - x ^ β) (κ * deriv φ x - β * x ^ (β - 1)) x :=
            ((hφ x).hasDerivAt.const_mul κ).sub
              (Real.hasDerivAt_rpow_const (p := β) (Or.inl hx0.ne'))
          rw [hd.deriv]
          have h1 := h x
          rw [abs_of_pos hx0] at h1
          have h2 : x ^ (β - 1) ≤ (1 + x) ^ (β - 1) :=
            Real.rpow_le_rpow hx0.le (by linarith) hβ1
          have h3 := mul_le_mul_of_nonneg_left h2 hβ0.le
          linarith
      refine hm.congr fun x hx => ?_
      simp only [hGp x hx]
  have := hmono hab
  simp only at this
  linarith

end Densities

/-- **Claim 1** (`claim:1`). Let `0 < α < 1`. There is `C > 0` (depending only on `α` and the
constants of (P₁)) such that for every `ℓ ≥ 1`, every `φ` with (P₁) and every `Γ ⊆ ℝ`,
`D^+_φ(Γ) ≤ (C/ℓ) D^+_{G_α}(Γ)`; with `C₀ = max(D^+(G_α(Λ)), D^+(G_α(M)))` this is the paper's
`D^+_{φ_{α,ℓ}}(Γ) ≤ C C₀/ℓ`. -/
theorem claim_1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hC₁ : c₁ ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ φ : ℝ → ℝ, PropertyP1 α ℓ c₁ C₁ φ →
      ∀ Γ : Set ℝ, upperDensity φ Γ ≤ ENNReal.ofReal (C / ℓ) * upperDensity (Gfun α) Γ := by
  refine ⟨1 / (α * c₁), by positivity, ?_⟩
  intro ℓ hℓ φ hP Γ
  obtain ⟨hφd, hφb⟩ := hP
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hβ1 : (1 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    linarith
  have hder : ∀ x, c₁ * ℓ ≤ deriv φ x := by
    intro x
    have h1 : 1 ≤ (1 + |x|) ^ (1 / α - 1) :=
      Real.one_le_rpow (by linarith [abs_nonneg x]) (by linarith)
    have h2 : 0 ≤ c₁ * ℓ := by positivity
    calc c₁ * ℓ = c₁ * ℓ * 1 := (mul_one _).symm
      _ ≤ c₁ * ℓ * (1 + |x|) ^ (1 / α - 1) := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ deriv φ x := (hφb x).1
  have hmono : StrictMono φ :=
    strictMono_of_deriv_pos fun x => lt_of_lt_of_le (by positivity) (hder x)
  have hgrow := mul_sub_le_image_sub_of_le_deriv hφd hder
  have hsurj : Function.Surjective φ := by
    refine hφd.continuous.surjective ?_ ?_
    · rw [tendsto_atTop_atTop]
      intro M
      refine ⟨max 0 ((M - φ 0) / (c₁ * ℓ)), fun x hx => ?_⟩
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
      have hx1 : (M - φ 0) / (c₁ * ℓ) ≤ x := le_trans (le_max_right _ _) hx
      have := hgrow hx0
      rw [div_le_iff₀ (by positivity)] at hx1
      linarith
    · rw [tendsto_atBot_atBot]
      intro M
      refine ⟨min 0 ((M - φ 0) / (c₁ * ℓ)), fun x hx => ?_⟩
      have hx0 : x ≤ 0 := le_trans hx (min_le_left _ _)
      have hx1 : x ≤ (M - φ 0) / (c₁ * ℓ) := le_trans hx (min_le_right _ _)
      have := hgrow hx0
      rw [le_div_iff₀ (by positivity)] at hx1
      linarith
  set κ : ℝ := 1 / (α * c₁) / ℓ with hκdef
  have hκ : 0 < κ := by positivity
  -- comparison of `G_α` with `φ`
  have hGle : ∀ a b, a ≤ b → Gfun α b - Gfun α a ≤ κ * (φ b - φ a) := by
    intro a b hab
    refine Densities.sub_le_of_deriv hβ1 (fun x hx => Densities.Gfun_of_nonneg hα0 hx)
      (fun x hx => Densities.Gfun_of_nonpos hα0 hx) hφd (fun x => ?_) hab
    have h1 := (hφb x).1
    have hne1 : α ≠ 0 := hα0.ne'
    have hne2 : c₁ ≠ 0 := hc₁.ne'
    have hne3 : (ℓ : ℝ) ≠ 0 := hℓpos.ne'
    have : κ * (c₁ * ℓ * (1 + |x|) ^ (1 / α - 1)) = 1 / α * (1 + |x|) ^ (1 / α - 1) := by
      rw [hκdef]
      field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left h1 hκ.le
  refine ENNReal.le_mul_of_forall_lt (Or.inl (ENNReal.ofReal_pos.2 hκ).ne')
    (Or.inl ENNReal.ofReal_ne_top) ?_
  intro a' ha' b' hb'
  have hb'' : limsup (fun r : ℝ => sSup (densityRatios (Gfun α) Γ r)) atTop < b' := hb'
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hb'')
  set RG : ℝ := max R₁ 1 with hRGdef
  have hRG : 0 < RG := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hGbd : ∀ y s, RG ≤ s →
      ((Gfun α '' Γ ∩ Metric.ball y (s / 2)).encard : ℝ≥0∞) ≤ b' * ENNReal.ofReal s := by
    intro y s hs
    have hs0 : 0 < s := lt_of_lt_of_le hRG hs
    have hmem : ((Gfun α '' Γ ∩ Metric.ball y (s / 2)).encard : ℝ≥0∞) /
        volume (Metric.ball y (s / 2)) ∈ densityRatios (Gfun α) Γ s := by
      refine ⟨y, s / 2, half_pos hs0, ?_, ?_, rfl⟩
      · rw [(Densities.Gfun_surjective hα0).range_eq]
        exact subset_univ _
      · rw [Real.volume_ball]
        congr 1
        ring
    have h1 := (le_sSup hmem).trans (hR₁ s (le_trans (le_max_left _ _) hs)).le
    rwa [Real.volume_ball, show 2 * (s / 2) = s by ring,
      ENNReal.div_le_iff (by simpa using hs0) ENNReal.ofReal_ne_top] at h1
  have hφbd : ∀ r, RG / κ ≤ r → sSup (densityRatios φ Γ r) ≤ ENNReal.ofReal κ * b' := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    refine sSup_le ?_
    rintro q ⟨x, R, hR, -, hvol, rfl⟩
    rw [Real.volume_ball] at hvol ⊢
    have h2R : 2 * R = r := by
      rwa [ENNReal.ofReal_eq_ofReal_iff (by positivity) hr0.le] at hvol
    obtain ⟨a, ha⟩ := hsurj (x - R)
    obtain ⟨b, hb⟩ := hsurj (x + R)
    have hab : a < b := hmono.lt_iff_lt.1 (by rw [ha, hb]; linarith)
    have hcount1 : φ '' Γ ∩ Metric.ball x R = φ '' (Γ ∩ Ioo a b) := by
      ext t
      simp only [mem_inter_iff, mem_image, Real.ball_eq_Ioo, mem_Ioo]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, h1, h2⟩
        refine ⟨u, ⟨hu, ?_, ?_⟩, rfl⟩
        · exact hmono.lt_iff_lt.1 (by rw [ha]; exact h1)
        · exact hmono.lt_iff_lt.1 (by rw [hb]; exact h2)
      · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, ?_, ?_⟩
        · rw [← ha]
          exact hmono h1
        · rw [← hb]
          exact hmono h2
    have hcount2 : Gfun α '' Γ ∩ Ioo (Gfun α a) (Gfun α b) = Gfun α '' (Γ ∩ Ioo a b) := by
      ext t
      simp only [mem_inter_iff, mem_image, mem_Ioo]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, h1, h2⟩
        exact ⟨u, ⟨hu, (Densities.Gfun_strictMono hα0).lt_iff_lt.1 h1,
          (Densities.Gfun_strictMono hα0).lt_iff_lt.1 h2⟩, rfl⟩
      · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, Densities.Gfun_strictMono hα0 h1, Densities.Gfun_strictMono hα0 h2⟩
    have hL : Gfun α b - Gfun α a ≤ κ * r := by
      have := hGle a b hab.le
      rw [hb, ha] at this
      rw [← h2R]
      linarith
    set s : ℝ := max (Gfun α b - Gfun α a) RG with hsdef
    set y : ℝ := (Gfun α a + Gfun α b) / 2 with hydef
    have hsub : Ioo (Gfun α a) (Gfun α b) ⊆ Metric.ball y (s / 2) := by
      intro t ht
      rw [Real.ball_eq_Ioo]
      have : Gfun α b - Gfun α a ≤ s := le_max_left _ _
      constructor <;> linarith [ht.1, ht.2]
    have hcnt : ((φ '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) ≤ b' * ENNReal.ofReal s := by
      rw [hcount1, hmono.injective.encard_image,
        ← (Densities.Gfun_strictMono hα0).injective.encard_image (Γ ∩ Ioo a b), ← hcount2]
      refine le_trans ?_ (hGbd y s (le_max_right _ _))
      exact ENat.toENNReal_le.2 (Set.encard_le_encard (inter_subset_inter_right _ hsub))
    have hs : s ≤ κ * r := by
      refine max_le hL ?_
      rw [div_le_iff₀ hκ] at hr
      linarith
    rw [ENNReal.div_le_iff (by simpa using (by linarith : 0 < 2 * R)) ENNReal.ofReal_ne_top]
    calc ((φ '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) ≤ b' * ENNReal.ofReal s := hcnt
      _ ≤ b' * ENNReal.ofReal (κ * r) := by gcongr
      _ = ENNReal.ofReal κ * b' * ENNReal.ofReal (2 * R) := by
        rw [h2R, ENNReal.ofReal_mul hκ.le]
        ring
  have hlim : upperDensity φ Γ ≤ ENNReal.ofReal κ * b' :=
    Filter.limsup_le_of_le (h := Filter.eventually_atTop.2 ⟨RG / κ, hφbd⟩)
  exact hlim.trans (by gcongr)

end FLUP
