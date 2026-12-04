import FractionalLaplacianUP.Sec2.KernelRep

/-!
# Section 3.3: no two-sided frame bounds (and Remark 3.7)

The sampling energy of (3.9) is `E(h) = ∑_λ w_Λ(λ)|h(λ)|² + ∑_μ w_M(μ)|(-Δ)^s h(μ)|²`.  If a Hilbert
space `H` contains `C_c^∞(ℝ^d)` with `‖h‖_{L²} ≲ ‖h‖_H` there, and the upper frame bound
`E(h) ≲ ‖h‖_H²` holds, then the lower bound `‖h‖_H² ≲ E(h)` fails already on `C_c^∞`: localized
bumps `g_r` with support in a ball avoiding `Λ ∪ M` have `E(g_r) ≲ r^{2d}` by (3.10), while
`‖g_r‖_H² ≳ ‖g_r‖²_{L²} ≍ r^d`.  Remark 3.7: the same with the Gagliardo seminorm `[h]²_{Ḣ^η}`.

Formalization: the `H`-norm enters only through its values `N h` on `C_c^∞` functions, with the
two hypotheses of the paper; energies are `ℝ≥0∞`-valued sums (always defined).
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The middle term of the frame inequalities (3.9). -/
def samplingEnergy (s : ℝ) (Λ M : Set V) (wΛ wM : V → ℝ≥0) (h : V → ℂ) : ℝ≥0∞ :=
  (∑' x : Λ, (wΛ x : ℝ≥0∞) * (‖h x‖₊ : ℝ≥0∞) ^ 2) +
    ∑' y : M, (wM y : ℝ≥0∞) * (‖fracLap s h y‖₊ : ℝ≥0∞) ^ 2

/-- The Gagliardo seminorm squared, `[h]²_{Ḣ^η} = ∬ |h(x) - h(y)|²/|x - y|^{d+2η}` (Remark 3.7). -/
def gagliardoSq (η : ℝ) (h : V → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, (‖h x - h y‖₊ : ℝ≥0∞) ^ 2 / (‖x - y‖₊ : ℝ≥0∞) ^ ((finrank ℝ V : ℝ) + 2 * η)

namespace FrameBounds

/-- A point `x₀` and a radius `r₀ > 0` with `B(x₀, 2r₀) ∩ (Λ ∪ M) = ∅`. -/
lemma exists_far_point {d : ℕ} (hd : 1 ≤ d) {Λ M : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M) :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ Λ ∪ M, 2 * r₀ ≤ ‖z - x₀‖ := by
  have h1 := hΛ 0
  have h2 := hM 0
  rw [accPt_iff_nhds] at h1 h2
  push Not at h1 h2
  obtain ⟨U₁, hU₁, hU₁'⟩ := h1
  obtain ⟨U₂, hU₂, hU₂'⟩ := h2
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 hU₁
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 hU₂
  set δ := min ε₁ ε₂ with hδ
  have hδpos : 0 < δ := lt_min hε₁ hε₂
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with he_def
  have he : ‖e‖ = 1 := by simp [e]
  have hx₀ : ‖(δ / 2) • e‖ = δ / 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  refine ⟨(δ / 2) • e, δ / 8, by positivity, ?_⟩
  intro z hz
  by_contra hlt
  push Not at hlt
  have hzδ : ‖z‖ < δ := by
    calc ‖z‖ = ‖(z - (δ / 2) • e) + (δ / 2) • e‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (δ / 2) • e‖ + ‖(δ / 2) • e‖ := norm_add_le _ _
      _ < δ := by rw [hx₀]; linarith
  have hz0 : z = 0 := by
    rcases hz with hz | hz
    · exact hU₁' z ⟨hb₁ (mem_ball_zero_iff.2 (lt_of_lt_of_le hzδ (min_le_left _ _))), hz⟩
    · exact hU₂' z ⟨hb₂ (mem_ball_zero_iff.2 (lt_of_lt_of_le hzδ (min_le_right _ _))), hz⟩
  rw [hz0, zero_sub, norm_neg, hx₀] at hlt
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
lemma bump_contDiff {x₀ : V} (φ : ContDiffBump x₀) : ContDiff ℝ ∞ (fun y => ((φ y : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp φ.contDiff

omit [MeasurableSpace V] [BorelSpace V] in
lemma bump_hasCompactSupport {x₀ : V} (φ : ContDiffBump x₀) :
    HasCompactSupport (fun y => ((φ y : ℝ) : ℂ)) :=
  φ.hasCompactSupport.comp_left Complex.ofReal_zero

omit [MeasurableSpace V] [BorelSpace V] in
lemma bump_eq_zero {x₀ : V} (φ : ContDiffBump x₀) {y : V} (hy : φ.rOut ≤ ‖y - x₀‖) : φ y = 0 :=
  φ.zero_of_le_dist (by rwa [dist_eq_norm])

omit [MeasurableSpace V] [BorelSpace V] in
lemma lt_of_bump_ne_zero {x₀ : V} (φ : ContDiffBump x₀) {y : V} (hy : φ y ≠ 0) :
    ‖y - x₀‖ < φ.rOut := by
  by_contra h
  push Not at h
  exact hy (bump_eq_zero φ h)

omit [MeasurableSpace V] [BorelSpace V] in
lemma notMem_tsupport_bump {x₀ : V} (φ : ContDiffBump x₀) {y : V} (hy : φ.rOut < ‖y - x₀‖) :
    y ∉ tsupport (fun z => ((φ z : ℝ) : ℂ)) := by
  intro hmem
  have h1 : y ∈ tsupport ⇑φ := tsupport_comp_subset Complex.ofReal_zero (⇑φ) hmem
  rw [φ.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at h1
  linarith

/-- (2.4) for the bump: `|(-Δ)^s φ(μ)| = c_{d,s} ∫ φ(y) |μ - y|^{-d-2s} dy` away from the support. -/
lemma norm_fracLap_bump {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {x₀ : V} (φ : ContDiffBump x₀) {μ : V}
    (hμ : φ.rOut < ‖μ - x₀‖) :
    ‖fracLap s (fun y => ((φ y : ℝ) : ℂ)) μ‖ =
      kernelConst (finrank ℝ V) s * ∫ y, φ y / ‖μ - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) := by
  have hx : μ ∉ tsupport (⇑((bump_hasCompactSupport φ).toSchwartzMap (bump_contDiff φ))) :=
    notMem_tsupport_bump φ hμ
  obtain ⟨-, heq⟩ := eq_2_4_off_support hs0 hs1 _ hx
  have hcoe : (⇑((bump_hasCompactSupport φ).toSchwartzMap (bump_contDiff φ)) : V → ℂ) =
      fun y => ((φ y : ℝ) : ℂ) := rfl
  rw [hcoe] at heq
  rw [heq]
  have hint : ∫ y, ((φ y : ℝ) : ℂ) / ((‖μ - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ) =
      ((∫ y, φ y / ‖μ - y‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext y
    rw [Complex.ofReal_div]
  rw [hint, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (kernelConst_pos _ hs0 hs1).le, Real.norm_of_nonneg]
  exact integral_nonneg fun y => div_nonneg (φ.nonneg' y) (Real.rpow_nonneg (norm_nonneg _) _)

omit [MeasurableSpace V] [BorelSpace V] in
lemma half_le_norm_of_bump_ne_zero {x₀ : V} (φ : ContDiffBump x₀) {μ y : V}
    (hμ : 2 * φ.rOut ≤ ‖μ - x₀‖) (hy : φ y ≠ 0) :
    ‖μ - x₀‖ / 2 ≤ ‖μ - y‖ := by
  have hy' := lt_of_bump_ne_zero φ hy
  have : ‖μ - x₀‖ ≤ ‖μ - y‖ + ‖y - x₀‖ := by
    calc ‖μ - x₀‖ = ‖(μ - y) + (y - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
lemma norm_le_of_bump_ne_zero {x₀ : V} (φ : ContDiffBump x₀) {μ y : V}
    (hμ : 2 * φ.rOut ≤ ‖μ - x₀‖) (hy : φ y ≠ 0) :
    ‖μ - y‖ ≤ 3 * (‖μ - x₀‖ / 2) := by
  have hy' := lt_of_bump_ne_zero φ hy
  have : ‖μ - y‖ ≤ ‖μ - x₀‖ + ‖y - x₀‖ := by
    calc ‖μ - y‖ = ‖(μ - x₀) - (y - x₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
lemma bump_div_le {x₀ : V} (φ : ContDiffBump x₀) {μ : V} {p : ℝ} (hp : 0 ≤ p)
    (hμ : 2 * φ.rOut ≤ ‖μ - x₀‖) (y : V) :
    φ y / ‖μ - y‖ ^ p ≤ φ y / (‖μ - x₀‖ / 2) ^ p := by
  by_cases hy : φ y = 0
  · simp [hy]
  · have hρ : 0 < ‖μ - x₀‖ := by linarith [φ.rOut_pos]
    apply div_le_div_of_nonneg_left (φ.nonneg' y) (by positivity)
    exact Real.rpow_le_rpow (by positivity) (half_le_norm_of_bump_ne_zero φ hμ hy) hp

lemma integrable_bump_div {x₀ : V} (φ : ContDiffBump x₀) {μ : V} {p : ℝ} (hp : 0 ≤ p)
    (hμ : 2 * φ.rOut ≤ ‖μ - x₀‖) :
    Integrable (fun y => φ y / ‖μ - y‖ ^ p) := by
  have hint2 : Integrable (fun y => φ y / (‖μ - x₀‖ / 2) ^ p) := φ.integrable.div_const _
  refine hint2.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (φ.continuous.measurable.div (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (div_nonneg (φ.nonneg' y) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact bump_div_le φ hp hμ y

lemma integral_bump_div_le {x₀ : V} (φ : ContDiffBump x₀) {μ : V} {p : ℝ} (hp : 0 ≤ p)
    (hμ : 2 * φ.rOut ≤ ‖μ - x₀‖) :
    ∫ y, φ y / ‖μ - y‖ ^ p ≤ volume.real (Metric.closedBall x₀ φ.rOut) / (‖μ - x₀‖ / 2) ^ p := by
  have hρ : 0 < ‖μ - x₀‖ := by linarith [φ.rOut_pos]
  calc ∫ y, φ y / ‖μ - y‖ ^ p ≤ ∫ y, φ y / (‖μ - x₀‖ / 2) ^ p :=
        integral_mono (integrable_bump_div φ hp hμ) (φ.integrable.div_const _) (bump_div_le φ hp hμ)
    _ = (∫ y, φ y) / (‖μ - x₀‖ / 2) ^ p := integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right (φ.integral_le_measure_closedBall volume) (by positivity)

lemma le_integral_bump_div {x₀ : V} (φ : ContDiffBump x₀) {μ : V} {p : ℝ} (hp : 0 ≤ p)
    (hμ : 2 * φ.rOut ≤ ‖μ - x₀‖) :
    volume.real (Metric.closedBall x₀ φ.rIn) / (3 * (‖μ - x₀‖ / 2)) ^ p ≤
      ∫ y, φ y / ‖μ - y‖ ^ p := by
  have hρ : 0 < ‖μ - x₀‖ := by linarith [φ.rOut_pos]
  have hpt : ∀ y, φ y / (3 * (‖μ - x₀‖ / 2)) ^ p ≤ φ y / ‖μ - y‖ ^ p := by
    intro y
    by_cases hy : φ y = 0
    · simp [hy]
    · have h1 := half_le_norm_of_bump_ne_zero φ hμ hy
      have h2 := norm_le_of_bump_ne_zero φ hμ hy
      apply div_le_div_of_nonneg_left (φ.nonneg' y) (Real.rpow_pos_of_pos (by linarith) _)
      exact Real.rpow_le_rpow (norm_nonneg _) h2 hp
  calc volume.real (Metric.closedBall x₀ φ.rIn) / (3 * (‖μ - x₀‖ / 2)) ^ p
      ≤ (∫ y, φ y) / (3 * (‖μ - x₀‖ / 2)) ^ p :=
        div_le_div_of_nonneg_right (φ.measure_closedBall_le_integral volume) (by positivity)
    _ = ∫ y, φ y / (3 * (‖μ - x₀‖ / 2)) ^ p := (integral_div _ _).symm
    _ ≤ _ := integral_mono (φ.integrable.div_const _) (integrable_bump_div φ hp hμ) hpt

lemma measureReal_closedBall_pos (x₀ : V) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.closedBall x₀ r) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x₀ hr).ne'
    measure_closedBall_lt_top.ne

/-- Comparison of `(-Δ)^s` of two bumps at a far point (consequence of (2.4)). -/
lemma norm_fracLap_bump_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {x₀ : V} (φ ψ : ContDiffBump x₀)
    (hφψ : φ.rOut ≤ ψ.rOut) {μ : V} (hμ : 2 * ψ.rOut ≤ ‖μ - x₀‖) :
    ‖fracLap s (fun y => ((φ y : ℝ) : ℂ)) μ‖ ≤
      (3 ^ ((finrank ℝ V : ℝ) + 2 * s) * volume.real (Metric.closedBall x₀ φ.rOut) /
        volume.real (Metric.closedBall x₀ ψ.rIn)) * ‖fracLap s (fun y => ((ψ y : ℝ) : ℂ)) μ‖ := by
  set p := (finrank ℝ V : ℝ) + 2 * s with hp_def
  have hp : 0 ≤ p := by positivity
  set ρ := ‖μ - x₀‖ with hρ_def
  have hρ : 0 < ρ := by linarith [ψ.rOut_pos]
  have hμφ : 2 * φ.rOut ≤ ρ := by linarith
  rw [norm_fracLap_bump hs0 hs1 φ (by linarith [φ.rOut_pos]),
    norm_fracLap_bump hs0 hs1 ψ (by linarith [ψ.rOut_pos])]
  have h1 := integral_bump_div_le φ hp hμφ
  have h2 := le_integral_bump_div ψ hp hμ
  have h3 : (3 * (ρ / 2)) ^ p = 3 ^ p * (ρ / 2) ^ p :=
    Real.mul_rpow (by norm_num) (by positivity)
  rw [h3] at h2
  have hc := kernelConst_pos (finrank ℝ V) hs0 hs1
  have hVψ := measureReal_closedBall_pos x₀ ψ.rIn_pos
  have hVφ := measureReal_closedBall_pos x₀ φ.rOut_pos
  have h3p : 0 < (3 : ℝ) ^ p := by positivity
  have hρp : 0 < (ρ / 2) ^ p := by positivity
  set c := kernelConst (finrank ℝ V) s
  set Vψ := volume.real (Metric.closedBall x₀ ψ.rIn)
  set Vφ := volume.real (Metric.closedBall x₀ φ.rOut)
  calc c * ∫ y, φ y / ‖μ - y‖ ^ p ≤ c * (Vφ / (ρ / 2) ^ p) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = (3 ^ p * Vφ / Vψ) * (c * (Vψ / (3 ^ p * (ρ / 2) ^ p))) := by
        field_simp
    _ ≤ (3 ^ p * Vφ / Vψ) * (c * ∫ y, ψ y / ‖μ - y‖ ^ p) := by
        gcongr

lemma coe_nnnorm_sq_le {a b : ℂ} {A : ℝ} (h : ‖a‖ ≤ A * ‖b‖) :
    (‖a‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (A ^ 2) * (‖b‖₊ : ℝ≥0∞) ^ 2 := by
  have e1 : (‖a‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl
  have e2 : (‖b‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖b‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl
  rw [e1, e2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc ‖a‖ ^ 2 ≤ (A * ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = A ^ 2 * ‖b‖ ^ 2 := by ring

/-- `E(g_r) ≤ A² E(g_{r₀})` for two bumps at `x₀`, the smaller one inside the larger one. -/
lemma samplingEnergy_bump_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Λ M : Set V}
    (wΛ wM : V → ℝ≥0) {x₀ : V} (φ ψ : ContDiffBump x₀) (hφψ : φ.rOut ≤ ψ.rOut)
    (hfar : ∀ z ∈ Λ ∪ M, 2 * ψ.rOut ≤ ‖z - x₀‖) :
    samplingEnergy s Λ M wΛ wM (fun y => ((φ y : ℝ) : ℂ)) ≤
      ENNReal.ofReal ((3 ^ ((finrank ℝ V : ℝ) + 2 * s) * volume.real (Metric.closedBall x₀ φ.rOut) /
        volume.real (Metric.closedBall x₀ ψ.rIn)) ^ 2) *
      samplingEnergy s Λ M wΛ wM (fun y => ((ψ y : ℝ) : ℂ)) := by
  set A := 3 ^ ((finrank ℝ V : ℝ) + 2 * s) * volume.real (Metric.closedBall x₀ φ.rOut) /
    volume.real (Metric.closedBall x₀ ψ.rIn) with hA_def
  have hA : 0 ≤ A := by positivity
  unfold samplingEnergy
  have hΛ0 : (∑' x : Λ, (wΛ x : ℝ≥0∞) * (‖((φ x : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2) = 0 := by
    have : ∀ x : Λ, (wΛ x : ℝ≥0∞) * (‖((φ x : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 = 0 := by
      intro x
      have h1 := hfar x (Or.inl x.2)
      have h2 : φ x = 0 := bump_eq_zero φ (by linarith [φ.rOut_pos])
      simp [h2]
    simp only [this, tsum_zero]
  rw [hΛ0, zero_add]
  calc ∑' y : M, (wM y : ℝ≥0∞) * (‖fracLap s (fun y => ((φ y : ℝ) : ℂ)) y‖₊ : ℝ≥0∞) ^ 2
      ≤ ∑' y : M, ENNReal.ofReal (A ^ 2) *
          ((wM y : ℝ≥0∞) * (‖fracLap s (fun y => ((ψ y : ℝ) : ℂ)) y‖₊ : ℝ≥0∞) ^ 2) := by
        apply tsum_le_tsum
        intro y
        have hy := hfar y (Or.inr y.2)
        have h := coe_nnnorm_sq_le (norm_fracLap_bump_le hs0 hs1 φ ψ hφψ hy)
        calc (wM y : ℝ≥0∞) * (‖fracLap s (fun y => ((φ y : ℝ) : ℂ)) y‖₊ : ℝ≥0∞) ^ 2
            ≤ (wM y : ℝ≥0∞) * (ENNReal.ofReal (A ^ 2) *
                (‖fracLap s (fun y => ((ψ y : ℝ) : ℂ)) y‖₊ : ℝ≥0∞) ^ 2) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal (A ^ 2) * ∑' y : M,
          (wM y : ℝ≥0∞) * (‖fracLap s (fun y => ((ψ y : ℝ) : ℂ)) y‖₊ : ℝ≥0∞) ^ 2 :=
        ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr; exact le_add_self

/-- `|B(x₀, r/2)| ≤ ‖g_r‖²_{L²}` (Chebyshev). -/
lemma volume_closedBall_le_eLpNorm_sq {x₀ : V} (φ : ContDiffBump x₀) :
    volume (Metric.closedBall x₀ φ.rIn) ≤
      eLpNorm (fun y => ((φ y : ℝ) : ℂ)) 2 volume ^ 2 := by
  have h := mul_meas_ge_le_pow_eLpNorm' (μ := volume) (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (f := fun y => ((φ y : ℝ) : ℂ)) 1
  simp only [ENNReal.one_rpow, one_mul, ENNReal.toReal_ofNat] at h
  calc volume (Metric.closedBall x₀ φ.rIn) ≤ volume {x | 1 ≤ ‖((φ x : ℝ) : ℂ)‖ₑ} := by
        apply measure_mono
        intro y hy
        simp only [mem_ofPred_eq]
        rw [φ.one_of_mem_closedBall hy]
        simp
    _ ≤ eLpNorm (fun y => ((φ y : ℝ) : ℂ)) 2 volume ^ (2 : ℝ) := h
    _ = eLpNorm (fun y => ((φ y : ℝ) : ℂ)) 2 volume ^ 2 := by
        rw [← ENNReal.rpow_natCast]; norm_num

/-- No `a > 0` satisfies `a ≤ g r` for all `0 < r ≤ r₀` when `g r → 0` as `r → 0⁺`. -/
lemma false_of_forall_le {g : ℝ → ℝ} {a r₀ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) (h : ∀ r, 0 < r → r ≤ r₀ → a ≤ g r) : False := by
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), g r < a := hg.eventually (gt_mem_nhds ha)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 r₀ := Ioo_mem_nhdsGT hr₀
  obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
  exact absurd (h r hr2.1 hr2.2.le) (not_le.2 hr1)

/-- Lower bound for the Gagliardo seminorm of a bump: `[g_r]² ≳ r^{d - 2η}`. -/
lemma gagliardoSq_bump_ge {η : ℝ} (hη : 0 ≤ η) {x₀ : V} (φ : ContDiffBump x₀)
    (hφ : φ.rOut = 2 * φ.rIn) {e : V} (he : ‖e‖ = 1) :
    ENNReal.ofReal (((5 * φ.rIn) ^ ((finrank ℝ V : ℝ) + 2 * η))⁻¹) *
        (volume (Metric.ball (x₀ + (3 * φ.rIn) • e) φ.rIn) * volume (Metric.closedBall x₀ φ.rIn)) ≤
      gagliardoSq η (fun y => ((φ y : ℝ) : ℂ)) := by
  set a := φ.rIn with ha_def
  have ha : 0 < a := φ.rIn_pos
  set p' := (finrank ℝ V : ℝ) + 2 * η with hp'_def
  have hp' : 0 ≤ p' := by positivity
  set z := x₀ + (3 * a) • e with hz_def
  set c := ENNReal.ofReal (((5 * a) ^ p')⁻¹) with hc_def
  have hpt : ∀ x ∈ Metric.closedBall x₀ a, ∀ y ∈ Metric.ball z a,
      c ≤ (‖((φ x : ℝ) : ℂ) - ((φ y : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 / (‖x - y‖₊ : ℝ≥0∞) ^ p' := by
    intro x hx y hy
    have hx' : ‖x - x₀‖ ≤ a := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    have hy' : ‖y - z‖ < a := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    have hz' : ‖z - x₀‖ = 3 * a := by
      rw [hz_def, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
    have hyx₀ : 2 * a ≤ ‖y - x₀‖ := by
      have : ‖z - x₀‖ ≤ ‖y - x₀‖ + ‖y - z‖ := by
        calc ‖z - x₀‖ = ‖(y - x₀) - (y - z)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have hφx : φ x = 1 := φ.one_of_mem_closedBall hx
    have hφy : φ y = 0 := bump_eq_zero φ (by rw [hφ]; exact hyx₀)
    have hxy : ‖x - y‖ < 5 * a := by
      have : ‖x - y‖ ≤ ‖x - x₀‖ + ‖z - x₀‖ + ‖y - z‖ := by
        calc ‖x - y‖ = ‖((x - x₀) - (z - x₀)) - (y - z)‖ := by congr 1; abel
          _ ≤ ‖(x - x₀) - (z - x₀)‖ + ‖y - z‖ := norm_sub_le _ _
          _ ≤ ‖x - x₀‖ + ‖z - x₀‖ + ‖y - z‖ := by gcongr; exact norm_sub_le _ _
      linarith
    have hxy0 : 0 < ‖x - y‖ := by
      have : ‖y - x₀‖ ≤ ‖x - x₀‖ + ‖x - y‖ := by
        calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
      linarith
    rw [hφx, hφy, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, nnNorm_one, ENNReal.coe_one,
      one_pow, one_div]
    have e1 : (‖x - y‖₊ : ℝ≥0∞) ^ p' = ENNReal.ofReal (‖x - y‖ ^ p') := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp', ofReal_norm]; rfl
    rw [e1, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hxy0 _)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hxy0 _)]
    exact Real.rpow_le_rpow hxy0.le hxy.le hp'
  have hinner : ∀ x ∈ Metric.closedBall x₀ a, c * volume (Metric.ball z a) ≤
      ∫⁻ y, (‖((φ x : ℝ) : ℂ) - ((φ y : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 / (‖x - y‖₊ : ℝ≥0∞) ^ p' := by
    intro x hx
    rw [← lintegral_indicator_const Metric.isOpen_ball.measurableSet c]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Metric.ball z a
    · rw [indicator_of_mem hy]; exact hpt x hx y hy
    · rw [indicator_of_notMem hy]; exact zero_le
  calc c * (volume (Metric.ball z a) * volume (Metric.closedBall x₀ a))
      = ∫⁻ x, (Metric.closedBall x₀ a).indicator (fun _ => c * volume (Metric.ball z a)) x := by
        rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, mul_assoc]
    _ ≤ gagliardoSq η (fun y => ((φ y : ℝ) : ℂ)) := by
        unfold gagliardoSq
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Metric.closedBall x₀ a
        · rw [indicator_of_mem hx]; exact hinner x hx
        · rw [indicator_of_notMem hx]; exact zero_le

/-- Finiteness of the Gagliardo seminorm `[h]²_{Ḣ^η}`, `0 < η < 1`, for a bounded Lipschitz `h`
vanishing outside a ball. -/
lemma gagliardoSq_lt_top (hdim : 1 ≤ finrank ℝ V) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {h : V → ℂ} {L : ℝ≥0} (hL : LipschitzWith L h) {Mb : ℝ} (hMb : ∀ x, ‖h x‖ ≤ Mb) {x₀ : V}
    {R : ℝ} (hsupp : ∀ x, R < ‖x - x₀‖ → h x = 0) :
    gagliardoSq η h < ⊤ := by
  set p' := (finrank ℝ V : ℝ) + 2 * η with hp'_def
  have hp' : 0 < p' := by positivity
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  set S := Metric.closedBall x₀ R with hS_def
  have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  set G : V → ℝ≥0∞ := fun z => ENNReal.ofReal (min ((L : ℝ) ^ 2 * ‖z‖ ^ 2) (4 * Mb ^ 2)) /
    (‖z‖₊ : ℝ≥0∞) ^ p' with hG_def
  have hGm : Measurable G := by fun_prop
  have hGsymm : ∀ x y, G (x - y) = G (y - x) := by
    intro x y
    have e : ‖x - y‖₊ = ‖y - x‖₊ := NNReal.eq (norm_sub_rev x y)
    simp only [G, norm_sub_rev x y, e]
  have hind : ∀ y, S.indicator (1 : V → ℝ≥0∞) y ≠ ⊤ := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; simp
    · rw [indicator_of_notMem hy]; simp
  -- pointwise bound
  have hpt : ∀ x y, (‖h x - h y‖₊ : ℝ≥0∞) ^ 2 / (‖x - y‖₊ : ℝ≥0∞) ^ p' ≤
      (S.indicator 1 x + S.indicator 1 y) * G (x - y) := by
    intro x y
    by_cases hxy : x ∈ S ∨ y ∈ S
    · have h1 : (1 : ℝ≥0∞) ≤ S.indicator 1 x + S.indicator 1 y := by
        rcases hxy with hx | hy
        · rw [indicator_of_mem hx]; exact le_self_add
        · rw [indicator_of_mem hy]; exact le_add_self
      have hnum : ‖h x - h y‖ ^ 2 ≤ min ((L : ℝ) ^ 2 * ‖x - y‖ ^ 2) (4 * Mb ^ 2) := by
        apply le_min
        · have := hL.dist_le_mul x y
          rw [dist_eq_norm, dist_eq_norm] at this
          calc ‖h x - h y‖ ^ 2 ≤ ((L : ℝ) * ‖x - y‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) this 2
            _ = (L : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by ring
        · have : ‖h x - h y‖ ≤ 2 * Mb := by
            calc ‖h x - h y‖ ≤ ‖h x‖ + ‖h y‖ := norm_sub_le _ _
              _ ≤ Mb + Mb := add_le_add (hMb x) (hMb y)
              _ = 2 * Mb := by ring
          calc ‖h x - h y‖ ^ 2 ≤ (2 * Mb) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
            _ = 4 * Mb ^ 2 := by ring
      calc (‖h x - h y‖₊ : ℝ≥0∞) ^ 2 / (‖x - y‖₊ : ℝ≥0∞) ^ p' ≤ G (x - y) := by
            apply ENNReal.div_le_div_right
            have e0 : (‖h x - h y‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖h x - h y‖ ^ 2) := by
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl
            rw [e0]
            exact ENNReal.ofReal_le_ofReal hnum
        _ = 1 * G (x - y) := (one_mul _).symm
        _ ≤ _ := by gcongr
    · push Not at hxy
      have hx0 : h x = 0 := hsupp x (by
        have := hxy.1
        rw [hS_def, Metric.mem_closedBall, dist_eq_norm, not_le] at this
        exact this)
      have hy0 : h y = 0 := hsupp y (by
        have := hxy.2
        rw [hS_def, Metric.mem_closedBall, dist_eq_norm, not_le] at this
        exact this)
      simp [hx0, hy0]
  -- integrability of `G`
  have hGint : ∫⁻ z, G z < ⊤ := by
    set H₁ : V → ℝ≥0∞ := (Metric.ball (0 : V) 1).indicator
      (fun z => ENNReal.ofReal ((L : ℝ) ^ 2 * ‖z‖ ^ (2 - p'))) with hH₁_def
    set H₂ : V → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (4 * Mb ^ 2 * 2 ^ p') * ENNReal.ofReal ((1 + ‖z‖) ^ (-p')) with hH₂_def
    have hle : ∀ z, G z ≤ H₁ z + H₂ z := by
      intro z
      by_cases hz : z = 0
      · have : G z = 0 := by
          rw [hz]
          simp only [G, norm_zero, nnNorm_zero]
          have hmin : min ((L : ℝ) ^ 2 * (0 : ℝ) ^ 2) (4 * Mb ^ 2) = 0 := by
            rw [zero_pow two_ne_zero, mul_zero]; exact min_eq_left (by positivity)
          rw [hmin, ENNReal.ofReal_zero, ENNReal.zero_div]
        rw [this]; exact zero_le
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
        have e1 : (‖z‖₊ : ℝ≥0∞) ^ p' = ENNReal.ofReal (‖z‖ ^ p') := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le, ofReal_norm]; rfl
        have hGz : G z = ENNReal.ofReal (min ((L : ℝ) ^ 2 * ‖z‖ ^ 2) (4 * Mb ^ 2) / ‖z‖ ^ p') := by
          simp only [G]
          rw [e1, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hzpos _)]
        rw [hGz]
        by_cases hz1 : ‖z‖ < 1
        · have hmem : z ∈ Metric.ball (0 : V) 1 := mem_ball_zero_iff.2 hz1
          calc ENNReal.ofReal (min ((L : ℝ) ^ 2 * ‖z‖ ^ 2) (4 * Mb ^ 2) / ‖z‖ ^ p')
              ≤ ENNReal.ofReal ((L : ℝ) ^ 2 * ‖z‖ ^ (2 - p')) := by
                apply ENNReal.ofReal_le_ofReal
                rw [Real.rpow_sub hzpos, Real.rpow_two, ← mul_div_assoc]
                exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = H₁ z := by rw [hH₁_def, indicator_of_mem hmem]
            _ ≤ H₁ z + H₂ z := le_self_add
        · push Not at hz1
          have h2z : (1 + ‖z‖) ^ p' ≤ 2 ^ p' * ‖z‖ ^ p' := by
            rw [← Real.mul_rpow (by norm_num) hzpos.le]
            exact Real.rpow_le_rpow (by positivity) (by linarith) hp'.le
          calc ENNReal.ofReal (min ((L : ℝ) ^ 2 * ‖z‖ ^ 2) (4 * Mb ^ 2) / ‖z‖ ^ p')
              ≤ ENNReal.ofReal (4 * Mb ^ 2 * 2 ^ p' * (1 + ‖z‖) ^ (-p')) := by
                apply ENNReal.ofReal_le_ofReal
                calc min ((L : ℝ) ^ 2 * ‖z‖ ^ 2) (4 * Mb ^ 2) / ‖z‖ ^ p'
                    ≤ 4 * Mb ^ 2 / ‖z‖ ^ p' :=
                      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
                  _ ≤ 4 * Mb ^ 2 * 2 ^ p' * (1 + ‖z‖) ^ (-p') := by
                      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
                        div_le_div_iff₀ (by positivity) (by positivity)]
                      calc 4 * Mb ^ 2 * (1 + ‖z‖) ^ p' ≤ 4 * Mb ^ 2 * (2 ^ p' * ‖z‖ ^ p') :=
                            mul_le_mul_of_nonneg_left h2z (by positivity)
                        _ = 4 * Mb ^ 2 * 2 ^ p' * ‖z‖ ^ p' := by ring
            _ = H₂ z := by simp only [H₂]; rw [ENNReal.ofReal_mul (by positivity)]
            _ ≤ H₁ z + H₂ z := le_add_self
    have hH₁m : Measurable H₁ :=
      (by fun_prop : Measurable fun z : V => ENNReal.ofReal ((L : ℝ) ^ 2 * ‖z‖ ^ (2 - p'))).indicator
        Metric.isOpen_ball.measurableSet
    have hH₁ : ∫⁻ z, H₁ z < ⊤ := by
      rw [hH₁_def, lintegral_indicator Metric.isOpen_ball.measurableSet]
      have hint : IntegrableOn (fun z : V => (L : ℝ) ^ 2 * ‖z‖ ^ (2 - p')) (Metric.ball 0 1) := by
        refine integrableOn_ball_of_norm_le_rpow (α := p' - 2) (C := (L : ℝ) ^ 2) hdim ?_ ?_ ?_
        · rw [hp'_def]; linarith
        · refine Eventually.of_forall fun z => ?_
          rw [Real.norm_of_nonneg (by positivity), neg_sub]
        · exact (by fun_prop : Measurable fun z : V => (L : ℝ) ^ 2 * ‖z‖ ^ (2 - p')).aestronglyMeasurable
      exact hint.lintegral_lt_top
    have hH₂ : ∫⁻ z, H₂ z < ⊤ := by
      rw [hH₂_def, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (finite_integral_one_add_norm (by rw [hp'_def]; linarith))
    calc ∫⁻ z, G z ≤ ∫⁻ z, (H₁ z + H₂ z) := lintegral_mono hle
      _ = (∫⁻ z, H₁ z) + ∫⁻ z, H₂ z := lintegral_add_left hH₁m _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hH₁, hH₂⟩
  -- integrate the pointwise bound
  have hinner : ∀ x, ∫⁻ y, (S.indicator 1 x + S.indicator 1 y) * G (x - y) =
      S.indicator 1 x * (∫⁻ z, G z) + ∫⁻ y, S.indicator 1 y * G (y - x) := by
    intro x
    have hm : Measurable fun y => S.indicator (1 : V → ℝ≥0∞) x * G (y - x) :=
      measurable_const.mul (hGm.comp (measurable_id.sub measurable_const))
    calc ∫⁻ y, (S.indicator 1 x + S.indicator 1 y) * G (x - y)
        = ∫⁻ y, (S.indicator 1 x * G (y - x) + S.indicator 1 y * G (y - x)) := by
          congr 1; funext y; rw [add_mul, hGsymm x y]
      _ = (∫⁻ y, S.indicator 1 x * G (y - x)) + ∫⁻ y, S.indicator 1 y * G (y - x) :=
          lintegral_add_left hm _
      _ = S.indicator 1 x * (∫⁻ z, G z) + ∫⁻ y, S.indicator 1 y * G (y - x) := by
          rw [lintegral_const_mul' _ _ (hind x), lintegral_sub_right_eq_self G x]
  have hmeas2 : Measurable
      (Function.uncurry fun x y : V => S.indicator (1 : V → ℝ≥0∞) y * G (y - x)) :=
    ((measurable_one.indicator hSm).comp measurable_snd).mul
      (hGm.comp (measurable_snd.sub measurable_fst))
  calc gagliardoSq η h ≤ ∫⁻ x, ∫⁻ y, (S.indicator 1 x + S.indicator 1 y) * G (x - y) := by
        unfold gagliardoSq; exact lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x, (S.indicator 1 x * (∫⁻ z, G z) + ∫⁻ y, S.indicator 1 y * G (y - x)) := by
        congr 1; funext x; exact hinner x
    _ = (∫⁻ x, S.indicator 1 x * ∫⁻ z, G z) + ∫⁻ x, ∫⁻ y, S.indicator 1 y * G (y - x) :=
        lintegral_add_left ((measurable_one.indicator hSm).mul_const _) _
    _ = volume S * (∫⁻ z, G z) + volume S * ∫⁻ z, G z := by
        congr 1
        · rw [lintegral_mul_const _ (measurable_one.indicator hSm), lintegral_indicator_one hSm]
        · rw [lintegral_lintegral_swap hmeas2.aemeasurable]
          have : ∀ y, ∫⁻ x, S.indicator (1 : V → ℝ≥0∞) y * G (y - x) =
              S.indicator 1 y * ∫⁻ z, G z := by
            intro y
            rw [lintegral_const_mul' _ _ (hind y), lintegral_sub_left_eq_self G y]
          simp_rw [this]
          rw [lintegral_mul_const _ (measurable_one.indicator hSm), lintegral_indicator_one hSm]
    _ < ⊤ := by
        have hS : volume S < ⊤ := measure_closedBall_lt_top
        exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hS hGint, ENNReal.mul_lt_top hS hGint⟩

end FrameBounds

/-- **Section 3.3** (frame bounds). Let `0 < s < 1`, `Λ, M ⊆ ℝ^d` discrete (`d ≥ 1`), weights
`w_Λ, w_M ≥ 0`, and let `N` be the norm of a space `H ⊇ C_c^∞(ℝ^d)` with `‖h‖_{L²} ≲ N(h)` on
`C_c^∞`. If the upper frame bound `E(h) ≲ N(h)²` holds on `C_c^∞`, then the lower frame bound
`N(h)² ≲ E(h)` fails (already on `C_c^∞`). -/
theorem frame_bounds_fail {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M)
    (wΛ wM : EuclideanSpace ℝ (Fin d) → ℝ≥0) (N : (EuclideanSpace ℝ (Fin d) → ℂ) → ℝ≥0)
    (hL2 : ∃ K : ℝ≥0, ∀ h : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      eLpNorm h 2 volume ≤ K * N h)
    (hupper : ∃ K : ℝ≥0, ∀ h : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ h →
      HasCompactSupport h → samplingEnergy s Λ M wΛ wM h ≤ K * (N h : ℝ≥0∞) ^ 2) :
    ¬ ∃ K : ℝ≥0, ∀ h : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      (N h : ℝ≥0∞) ^ 2 ≤ K * samplingEnergy s Λ M wΛ wM h := by
  rintro ⟨K₃, hK₃⟩
  obtain ⟨K₁, hK₁⟩ := hL2
  obtain ⟨K₂, hK₂⟩ := hupper
  obtain ⟨x₀, r₀, hr₀, hfar⟩ := FrameBounds.exists_far_point hd hΛ hM
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hd0 : d ≠ 0 := by omega
  -- the reference bump `g_{r₀}`
  obtain ⟨ψ, hψin, hψout⟩ : ∃ ψ : ContDiffBump x₀, ψ.rIn = r₀ / 2 ∧ ψ.rOut = r₀ :=
    ⟨⟨r₀ / 2, r₀, half_pos hr₀, half_lt_self hr₀⟩, rfl, rfl⟩
  set g₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ((ψ y : ℝ) : ℂ) with hg₀_def
  obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨_, rfl⟩
  have hW : 0 < W := by
    rw [hW_def, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨Vψ, hVψ_def⟩ : ∃ V : ℝ, V = volume.real (Metric.closedBall x₀ ψ.rIn) := ⟨_, rfl⟩
  have hVψ : 0 < Vψ := hVψ_def ▸ FrameBounds.measureReal_closedBall_pos x₀ ψ.rIn_pos
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = 3 ^ ((finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + 2 * s) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ≥0∞, B = (K₁ : ℝ≥0∞) ^ 2 * K₃ * (K₂ * (N g₀ : ℝ≥0∞) ^ 2) :=
    ⟨_, rfl⟩
  have hB : B ≠ ⊤ := by
    rw [hB_def]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      ENNReal.coe_ne_top) (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  obtain ⟨Kc, hKc_def⟩ : ∃ Kc : ℝ, Kc = (P * W / Vψ) ^ 2 * B.toReal := ⟨_, rfl⟩
  have ha : 0 < W / 2 ^ d := div_pos hW (by positivity)
  refine FrameBounds.false_of_forall_le (g := fun r => Kc * r ^ d) (a := W / 2 ^ d) (r₀ := r₀)
    ha hr₀ ?_ ?_
  · have h0 : Tendsto (fun r : ℝ => Kc * r ^ d) (𝓝 0) (𝓝 (Kc * 0 ^ d)) :=
      (continuous_const.mul (continuous_pow d)).tendsto 0
    rw [zero_pow hd0, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · intro r hr hrr₀
    obtain ⟨φ, hφin, hφout⟩ : ∃ φ : ContDiffBump x₀, φ.rIn = r / 2 ∧ φ.rOut = r :=
      ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, rfl, rfl⟩
    set g : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ((φ y : ℝ) : ℂ) with hg_def
    have hE := FrameBounds.samplingEnergy_bump_le hs0 hs1 wΛ wM φ ψ
      (by rw [hφout, hψout]; exact hrr₀) (by rw [hψout]; exact hfar)
    have hVφ : volume.real (Metric.closedBall x₀ φ.rOut) = r ^ d * W := by
      rw [hφout, Measure.addHaar_real_closedBall volume x₀ hr.le, hn, hW_def]
    rw [← hP_def, ← hVψ_def, hVφ] at hE
    have hL := FrameBounds.volume_closedBall_le_eLpNorm_sq φ
    have hpos1 : 0 ≤ (r / 2) ^ d * W := mul_nonneg (pow_nonneg (half_pos hr).le _) hW.le
    have hvol : volume (Metric.closedBall x₀ φ.rIn) = ENNReal.ofReal ((r / 2) ^ d * W) := by
      rw [Measure.addHaar_closedBall volume x₀ φ.rIn_pos.le, hn, hφin, hW_def, measureReal_def,
        ENNReal.ofReal_mul (pow_nonneg (half_pos hr).le _),
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [hvol] at hL
    have h1 := hK₁ g (FrameBounds.bump_contDiff φ) (FrameBounds.bump_hasCompactSupport φ)
    have h3 := hK₃ g (FrameBounds.bump_contDiff φ) (FrameBounds.bump_hasCompactSupport φ)
    have h2 := hK₂ g₀ (FrameBounds.bump_contDiff ψ) (FrameBounds.bump_hasCompactSupport ψ)
    have chain : ENNReal.ofReal ((r / 2) ^ d * W) ≤
        ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) * B := by
      calc ENNReal.ofReal ((r / 2) ^ d * W) ≤ eLpNorm g 2 volume ^ 2 := hL
        _ ≤ ((K₁ : ℝ≥0∞) * (N g : ℝ≥0∞)) ^ 2 := by gcongr
        _ = (K₁ : ℝ≥0∞) ^ 2 * (N g : ℝ≥0∞) ^ 2 := by ring
        _ ≤ (K₁ : ℝ≥0∞) ^ 2 * (K₃ * samplingEnergy s Λ M wΛ wM g) := by gcongr
        _ ≤ (K₁ : ℝ≥0∞) ^ 2 * (K₃ * (ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) *
              samplingEnergy s Λ M wΛ wM g₀)) := by gcongr
        _ ≤ (K₁ : ℝ≥0∞) ^ 2 * (K₃ * (ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) *
              (K₂ * (N g₀ : ℝ≥0∞) ^ 2))) := by gcongr
        _ = ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) * B := by rw [hB_def]; ring
    have hreal : (r / 2) ^ d * W ≤ (P * (r ^ d * W) / Vψ) ^ 2 * B.toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) chain
      rwa [ENNReal.toReal_ofReal hpos1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at h
    have hrn : 0 < r ^ d := by positivity
    have key : r ^ d * (W / 2 ^ d) ≤ r ^ d * (Kc * r ^ d) := by
      calc r ^ d * (W / 2 ^ d) = (r / 2) ^ d * W := by rw [div_pow r 2 d]; ring
        _ ≤ (P * (r ^ d * W) / Vψ) ^ 2 * B.toReal := hreal
        _ = r ^ d * (Kc * r ^ d) := by rw [hKc_def]; ring
    exact le_of_mul_le_mul_left key hrn

/-- **Remark 3.7**: the same obstruction for the Gagliardo seminorm, `0 < η < 1`: if
`E(h) ≲ [h]²_{Ḣ^η}` on `C_c^∞`, then `[h]²_{Ḣ^η} ≲ E(h)` fails on `C_c^∞`. -/
theorem remark_3_7 {d : ℕ} (hd : 1 ≤ d) {s η : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hη0 : 0 < η)
    (hη1 : η < 1) {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsDiscreteSet Λ)
    (hM : IsDiscreteSet M) (wΛ wM : EuclideanSpace ℝ (Fin d) → ℝ≥0)
    (hupper : ∃ K : ℝ≥0, ∀ h : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ h →
      HasCompactSupport h → samplingEnergy s Λ M wΛ wM h ≤ K * gagliardoSq η h) :
    ¬ ∃ K : ℝ≥0, ∀ h : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      gagliardoSq η h ≤ K * samplingEnergy s Λ M wΛ wM h := by
  rintro ⟨K₃, hK₃⟩
  obtain ⟨K₂, hK₂⟩ := hupper
  obtain ⟨x₀, r₀, hr₀, hfar⟩ := FrameBounds.exists_far_point hd hΛ hM
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hn1 : 1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [hn]; exact hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- the reference bump `g_{r₀}` and the finiteness of its Gagliardo seminorm
  obtain ⟨ψ, hψin, hψout⟩ : ∃ ψ : ContDiffBump x₀, ψ.rIn = r₀ / 2 ∧ ψ.rOut = r₀ :=
    ⟨⟨r₀ / 2, r₀, half_pos hr₀, half_lt_self hr₀⟩, rfl, rfl⟩
  set g₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ((ψ y : ℝ) : ℂ) with hg₀_def
  have hG₀ : gagliardoSq η g₀ < ⊤ := by
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
      (FrameBounds.bump_hasCompactSupport ψ) (FrameBounds.bump_contDiff ψ) (by simp)
    refine FrameBounds.gagliardoSq_lt_top hn1 hη0 hη1 hL (Mb := 1) (x₀ := x₀) (R := ψ.rOut)
      (fun y => ?_) (fun y hy => ?_)
    · show ‖((ψ y : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_of_nonneg (ψ.nonneg' y)]
      exact ψ.le_one
    · show ((ψ y : ℝ) : ℂ) = 0
      rw [FrameBounds.bump_eq_zero ψ hy.le, Complex.ofReal_zero]
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with he_def
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨_, rfl⟩
  have hW : 0 < W := by
    rw [hW_def, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨Vψ, hVψ_def⟩ : ∃ V : ℝ, V = volume.real (Metric.closedBall x₀ ψ.rIn) := ⟨_, rfl⟩
  have hVψ : 0 < Vψ := hVψ_def ▸ FrameBounds.measureReal_closedBall_pos x₀ ψ.rIn_pos
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = 3 ^ ((finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + 2 * s) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + 2 * η :=
    ⟨_, rfl⟩
  have hq : 0 < q := by rw [hq_def]; positivity
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ≥0∞, B = (K₃ : ℝ≥0∞) * (K₂ * gagliardoSq η g₀) := ⟨_, rfl⟩
  have hB : B ≠ ⊤ := by
    rw [hB_def]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hG₀.ne)
  obtain ⟨Kc, hKc_def⟩ : ∃ Kc : ℝ, Kc = (P * W / Vψ) ^ 2 * B.toReal := ⟨_, rfl⟩
  have ha : 0 < (W / 2 ^ d) ^ 2 := pow_pos (div_pos hW (by positivity)) 2
  refine FrameBounds.false_of_forall_le (g := fun r => Kc * (5 * (r / 2)) ^ q)
    (a := (W / 2 ^ d) ^ 2) (r₀ := r₀) ha hr₀ ?_ ?_
  · have hc : Continuous fun r : ℝ => Kc * (5 * (r / 2)) ^ q :=
      continuous_const.mul ((Real.continuous_rpow_const hq.le).comp
        (continuous_const.mul (continuous_id.div_const 2)))
    have h0 := hc.tendsto 0
    simp only [zero_div, mul_zero, Real.zero_rpow hq.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · intro r hr hrr₀
    obtain ⟨φ, hφin, hφout⟩ : ∃ φ : ContDiffBump x₀, φ.rIn = r / 2 ∧ φ.rOut = r :=
      ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, rfl, rfl⟩
    set g : EuclideanSpace ℝ (Fin d) → ℂ := fun y => ((φ y : ℝ) : ℂ) with hg_def
    have hE := FrameBounds.samplingEnergy_bump_le hs0 hs1 wΛ wM φ ψ
      (by rw [hφout, hψout]; exact hrr₀) (by rw [hψout]; exact hfar)
    have hVφ : volume.real (Metric.closedBall x₀ φ.rOut) = r ^ d * W := by
      rw [hφout, Measure.addHaar_real_closedBall volume x₀ hr.le, hn, hW_def]
    rw [← hP_def, ← hVψ_def, hVφ] at hE
    have hlow := FrameBounds.gagliardoSq_bump_ge hη0.le φ (by rw [hφin, hφout]; ring) he
    have hvol1 : volume (Metric.ball (x₀ + (3 * φ.rIn) • e) φ.rIn) =
        ENNReal.ofReal ((r / 2) ^ d * W) := by
      rw [Measure.addHaar_ball volume _ φ.rIn_pos.le, hn, hφin, hW_def, measureReal_def,
        ENNReal.ofReal_mul (pow_nonneg (half_pos hr).le _),
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have hvol2 : volume (Metric.closedBall x₀ φ.rIn) = ENNReal.ofReal ((r / 2) ^ d * W) := by
      rw [Measure.addHaar_closedBall volume x₀ φ.rIn_pos.le, hn, hφin, hW_def, measureReal_def,
        ENNReal.ofReal_mul (pow_nonneg (half_pos hr).le _),
        ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    rw [hvol1, hvol2, ← hq_def, hφin] at hlow
    have h3 := hK₃ g (FrameBounds.bump_contDiff φ) (FrameBounds.bump_hasCompactSupport φ)
    have h2 := hK₂ g₀ (FrameBounds.bump_contDiff ψ) (FrameBounds.bump_hasCompactSupport ψ)
    have chain : ENNReal.ofReal (((5 * (r / 2)) ^ q)⁻¹) *
        (ENNReal.ofReal ((r / 2) ^ d * W) * ENNReal.ofReal ((r / 2) ^ d * W)) ≤
        ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) * B := by
      calc _ ≤ gagliardoSq η g := hlow
        _ ≤ K₃ * samplingEnergy s Λ M wΛ wM g := h3
        _ ≤ K₃ * (ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) * samplingEnergy s Λ M wΛ wM g₀) := by
            gcongr
        _ ≤ K₃ * (ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) * (K₂ * gagliardoSq η g₀)) := by
            gcongr
        _ = ENNReal.ofReal ((P * (r ^ d * W) / Vψ) ^ 2) * B := by rw [hB_def]; ring
    have hXpos : 0 < (5 * (r / 2)) ^ q := by positivity
    have hreal : ((5 * (r / 2)) ^ q)⁻¹ * ((r / 2) ^ d * W * ((r / 2) ^ d * W)) ≤
        (P * (r ^ d * W) / Vψ) ^ 2 * B.toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) chain
      have hX : 0 ≤ ((5 * (r / 2)) ^ q)⁻¹ := (inv_pos.2 hXpos).le
      have hY : 0 ≤ (r / 2) ^ d * W := mul_nonneg (pow_nonneg (half_pos hr).le _) hW.le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hX,
        ENNReal.toReal_ofReal hY, ENNReal.toReal_ofReal (sq_nonneg _)] at h
    have hrn : 0 < (r ^ d) ^ 2 := by positivity
    have key : (r ^ d) ^ 2 * (W / 2 ^ d) ^ 2 ≤ (r ^ d) ^ 2 * (Kc * (5 * (r / 2)) ^ q) := by
      have h4 := mul_le_mul_of_nonneg_left hreal hXpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hXpos.ne', one_mul] at h4
      calc (r ^ d) ^ 2 * (W / 2 ^ d) ^ 2 = (r / 2) ^ d * W * ((r / 2) ^ d * W) := by
            rw [div_pow r 2 d]; ring
        _ ≤ (5 * (r / 2)) ^ q * ((P * (r ^ d * W) / Vψ) ^ 2 * B.toReal) := h4
        _ = (r ^ d) ^ 2 * (Kc * (5 * (r / 2)) ^ q) := by rw [hKc_def]; ring
    exact le_of_mul_le_mul_left key hrn

end FLUP
