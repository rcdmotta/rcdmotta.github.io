import FractionalLaplacianUP.Sec2.PVSchwartz
import FractionalLaplacianUP.Sec3.TheoremUP

/-!
# Theorem 1.1 (i) in the space `X_{s,σ}(ℝ^d)`

The paper remarks after Theorem 1.1 that part (i) holds in the larger space `X_{s,σ}(ℝ^d)` of (2.1),
with `(-Δ)^s` given pointwise by the principal value (2.4). This is the statement below.

The proof follows §3.2, with a compactly supported mollifier in place of the Gaussian:

1. `f` is Hölder continuous (of exponent `2s + σ` for `s < 1/2`, Lipschitz for `s ≥ 1/2`) and
   `(-Δ)^s f` is `σ`-Hölder by (2.6); with Proposition 3.2 this gives `|f(x)| ≲ e^{-a|x|}` and
   `|(-Δ)^s f(x)| ≲ e^{-b|x|^α}`.
2. The truncated integrals `T_ε f` of (2.4) are bounded uniformly in `ε > 0` and in the point:
   after symmetrization in `z`, the integrand is `≲ min(|z|^{2s+σ}, 1) |z|^{-d-2s}`.
3. For `ρ` smooth with compact support, `ψ = ρ * f` is a Schwartz function whose derivatives all
   decay like `e^{-a|x|}`. By Fubini, `T_ε ψ = ρ * T_ε f`, and dominated convergence gives
   `(-Δ)^s ψ = ρ * (-Δ)^s f` pointwise; on `𝒮(ℝ^d)` the principal value (2.4) agrees with the
   Fourier definition (2.2).
4. `ρ * (-Δ)^s f` decays like `e^{-b|x|^α}`, so the flatness and analyticity argument of
   Theorem 1.1 (`eq_zero_of_exp_decay_of_smooth`) gives `ψ = 0`.
5. Letting `ρ` run through an approximate identity gives `f = 0`, since `f` is continuous.

With compactly supported mollifiers, the smoothness of `ρ * f` and the bounds on its derivatives
follow from the differentiation of convolutions in Mathlib, and the last step does not divide by
the Fourier transform of the mollifier.
-/

open MeasureTheory Filter Topology Set Module

noncomputable section

namespace FLUP

namespace TheoremUPXs

open scoped Convolution SchwartzMap ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A radial function bounded by `A r^a` for `0 < r ≤ 1` and by `B r^b` for `r > 1`, where
`a > -d > b`, is integrable on `ℝ^d`. -/
lemma integrable_radial [Nontrivial V] {F : ℝ → ℝ} (hF : Measurable F) {A B a b : ℝ}
    (ha : -(finrank ℝ V : ℝ) < a) (hb : b < -(finrank ℝ V : ℝ))
    (h1 : ∀ r, 0 < r → r ≤ 1 → ‖F r‖ ≤ A * r ^ a) (h2 : ∀ r, 1 < r → ‖F r‖ ≤ B * r ^ b) :
    Integrable (fun z : V => F ‖z‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure V)]
  have hd : 1 ≤ finrank ℝ V := finrank_pos
  have hpow : ∀ y : ℝ, 0 < y → y ^ (finrank ℝ V - 1) = y ^ ((finrank ℝ V : ℝ) - 1) := by
    intro y hy
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
  have hmeas : AEStronglyMeasurable (fun y : ℝ => y ^ (finrank ℝ V - 1) • F y) := by
    exact ((measurable_id.pow_const _).smul hF).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun y : ℝ => A * y ^ ((finrank ℝ V : ℝ) - 1 + a)) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ A
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := (finrank ℝ V : ℝ) - 1 + a) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    refine hint.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hy.1.le, hpow y hy.1]
    calc y ^ ((finrank ℝ V : ℝ) - 1) * ‖F y‖ ≤ y ^ ((finrank ℝ V : ℝ) - 1) * (A * y ^ a) :=
          mul_le_mul_of_nonneg_left (h1 y hy.1 hy.2) (Real.rpow_nonneg hy.1.le _)
      _ = A * y ^ ((finrank ℝ V : ℝ) - 1 + a) := by
          rw [Real.rpow_add hy.1]; ring
  · have hint : IntegrableOn (fun y : ℝ => B * y ^ ((finrank ℝ V : ℝ) - 1 + b)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul B
    refine hint.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
    rw [norm_smul, norm_pow, Real.norm_of_nonneg hy0.le, hpow y hy0]
    calc y ^ ((finrank ℝ V : ℝ) - 1) * ‖F y‖ ≤ y ^ ((finrank ℝ V : ℝ) - 1) * (B * y ^ b) :=
          mul_le_mul_of_nonneg_left (h2 y hy) (Real.rpow_nonneg hy0.le _)
      _ = B * y ^ ((finrank ℝ V : ℝ) - 1 + b) := by
          rw [Real.rpow_add hy0]; ring

/-- The radial profile `r ↦ 1_{r > ε} r^{-d-2s}` of the truncated kernel of (2.4). -/
def kerR (d : ℕ) (s ε r : ℝ) : ℝ := if ε < r then (r ^ ((d : ℝ) + 2 * s))⁻¹ else 0

lemma measurable_kerR (d : ℕ) (s ε : ℝ) : Measurable (kerR d s ε) := by
  unfold kerR
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
    measurable_const

lemma kerR_nonneg (d : ℕ) {s ε : ℝ} (hε : 0 ≤ ε) (r : ℝ) : 0 ≤ kerR d s ε r := by
  unfold kerR
  split_ifs with h
  · exact inv_nonneg.2 (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

/-- The truncated kernel is integrable for `ε > 0` and `s > 0`. -/
lemma integrable_kerR [Nontrivial V] {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    Integrable (fun z : V => kerR (finrank ℝ V) s ε ‖z‖) := by
  refine integrable_radial (measurable_kerR _ s ε) (A := (ε ^ ((finrank ℝ V : ℝ) + 2 * s))⁻¹)
    (B := 1) (a := 0) (b := -((finrank ℝ V : ℝ) + 2 * s)) ?_ ?_ ?_ ?_
  · have : (0 : ℝ) < finrank ℝ V := by exact_mod_cast finrank_pos
    linarith
  · linarith
  · intro r hr _
    rw [Real.rpow_zero, mul_one, Real.norm_of_nonneg (kerR_nonneg _ hε.le r)]
    unfold kerR
    split_ifs with h
    · exact inv_anti₀ (Real.rpow_pos_of_pos hε _)
        (Real.rpow_le_rpow hε.le h.le (by positivity))
    · positivity
  · intro r hr
    have hr0 : 0 < r := lt_trans one_pos hr
    rw [one_mul, Real.norm_of_nonneg (kerR_nonneg _ hε.le r), Real.rpow_neg hr0.le]
    unfold kerR
    split_ifs with h
    · exact le_rfl
    · positivity

/-- The truncated integral of (2.4) as an integral over `ℝ^d` against the truncated kernel. -/
lemma fracLapTrunc_eq (s ε : ℝ) (f : V → ℂ) (x : V) :
    fracLapTrunc s ε f x = ∫ z, (f x - f (x - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ) := by
  unfold fracLapTrunc
  have hS : MeasurableSet {w : V | ε < ‖x - w‖} :=
    measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable
  rw [← integral_indicator hS]
  rw [← integral_sub_left_eq_self _ volume x]
  congr 1
  ext z
  simp only [Set.indicator, Set.mem_ofPred_eq, sub_sub_cancel, kerR]
  split_ifs with h
  · rw [div_eq_mul_inv, Complex.ofReal_inv]
  · simp

/-- Uniform bound for the truncated integrals of (2.4) when `f` is bounded and has second
differences `|2f(u) - f(u+z) - f(u-z)| ≤ A |z|^{2s+σ}`: symmetrizing in `z` bounds `|T_ε f(u)|` by
`½ ∫ H(|z|) dz` with `H(r) = A r^{σ-d}` for `r ≤ 1` and `H(r) = 4B r^{-d-2s}` for `r > 1`. -/
lemma exists_bound_fracLapTrunc [Nontrivial V] {s σ : ℝ} (hs0 : 0 < s) (hσ : 0 < σ)
    {f : V → ℂ} (hf : Continuous f) {B A : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hA : ∀ u z, ‖2 * f u - f (u + z) - f (u - z)‖ ≤ A * ‖z‖ ^ (2 * s + σ)) :
    ∃ T : ℝ, ∀ ε, 0 < ε → ∀ u, ‖fracLapTrunc s ε f u‖ ≤ T := by
  set A' := max A 0
  set B' := max B 0
  have hA'0 : 0 ≤ A' := le_max_right _ _
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set H : ℝ → ℝ := fun r => if r ≤ 1 then A' * r ^ (σ - finrank ℝ V)
    else 4 * B' * r ^ (-((finrank ℝ V : ℝ) + 2 * s)) with hH
  have hHm : Measurable H :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have hH0 : ∀ r, 0 ≤ r → 0 ≤ H r := by
    intro r hr
    simp only [hH]
    split_ifs
    · exact mul_nonneg hA'0 (Real.rpow_nonneg hr _)
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg hr _)
  have hHi : Integrable (fun z : V => H ‖z‖) := by
    refine integrable_radial hHm (A := A') (B := 4 * B') (a := σ - finrank ℝ V)
      (b := -((finrank ℝ V : ℝ) + 2 * s)) (by linarith) (by linarith) ?_ ?_
    · intro r hr hr1
      rw [Real.norm_of_nonneg (hH0 r hr.le)]
      simp only [hH, ite_eq_left hr1, le_refl]
    · intro r hr
      rw [Real.norm_of_nonneg (hH0 r (by linarith))]
      simp only [hH, ite_eq_right (not_le.2 hr), le_refl]
  refine ⟨(∫ z : V, H ‖z‖) / 2, fun ε hε u => ?_⟩
  have hkm : Measurable (fun z : V => (kerR (finrank ℝ V) s ε ‖z‖ : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_kerR _ s ε).comp measurable_norm)
  have hki : Integrable (fun z : V => kerR (finrank ℝ V) s ε ‖z‖) := integrable_kerR hs0 hε
  have hk0 : ∀ z : V, 0 ≤ kerR (finrank ℝ V) s ε ‖z‖ := fun z => kerR_nonneg _ hε.le _
  set F : V → ℂ := fun z => (f u - f (u - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ) with hF
  have hFi : Integrable F := by
    refine (hki.const_mul (2 * B')).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hc : Continuous fun z => f u - f (u - z) :=
        continuous_const.sub (hf.comp (continuous_const.sub continuous_id))
      exact hc.aestronglyMeasurable.mul hkm.aestronglyMeasurable
    · simp only [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 z)]
      have : ‖f u - f (u - z)‖ ≤ 2 * B' := by
        calc ‖f u - f (u - z)‖ ≤ ‖f u‖ + ‖f (u - z)‖ := norm_sub_le _ _
          _ ≤ B' + B' :=
              add_le_add ((hB u).trans (le_max_left _ _)) ((hB _).trans (le_max_left _ _))
          _ = 2 * B' := by ring
      exact mul_le_mul_of_nonneg_right this (hk0 z)
  have hT : fracLapTrunc s ε f u = ∫ z, F z := fracLapTrunc_eq s ε f u
  have hneg : ∫ z, F (-z) = ∫ z, F z := integral_neg_eq_self F volume
  have h2 : 2 * fracLapTrunc s ε f u =
      ∫ z, (2 * f u - f (u + z) - f (u - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ) := by
    calc 2 * fracLapTrunc s ε f u = (∫ z, F z) + ∫ z, F (-z) := by rw [hT, hneg]; ring
      _ = ∫ z, (F z + F (-z)) := (integral_add hFi hFi.comp_neg).symm
      _ = _ := by
        congr 1
        ext z
        simp only [hF, norm_neg, sub_neg_eq_add]
        ring
  have hbound : ∀ z : V,
      ‖(2 * f u - f (u + z) - f (u - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ)‖ ≤ H ‖z‖ := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 z)]
    unfold kerR
    split_ifs with hεz
    · have hz0 : 0 < ‖z‖ := lt_trans hε hεz
      simp only [hH]
      split_ifs with hz1
      · calc ‖2 * f u - f (u + z) - f (u - z)‖ * (‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s))⁻¹
            ≤ A' * ‖z‖ ^ (2 * s + σ) * (‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s))⁻¹ := by
              gcongr
              exact (hA u z).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz0.le _))
          _ = A' * ‖z‖ ^ (σ - finrank ℝ V) := by
              rw [mul_assoc, ← Real.rpow_neg hz0.le, ← Real.rpow_add hz0]
              congr 2
              ring
      · calc ‖2 * f u - f (u + z) - f (u - z)‖ * (‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s))⁻¹
            ≤ 4 * B' * (‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s))⁻¹ := by
              gcongr
              have h1 : ‖f u‖ ≤ B' := (hB u).trans (le_max_left _ _)
              have h2 : ‖f (u + z)‖ ≤ B' := (hB _).trans (le_max_left _ _)
              have h3 : ‖f (u - z)‖ ≤ B' := (hB _).trans (le_max_left _ _)
              calc ‖2 * f u - f (u + z) - f (u - z)‖
                  ≤ ‖2 * f u‖ + ‖f (u + z)‖ + ‖f (u - z)‖ :=
                    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
                _ = 2 * ‖f u‖ + ‖f (u + z)‖ + ‖f (u - z)‖ := by
                    rw [norm_mul]; norm_num
                _ ≤ 4 * B' := by linarith
          _ = 4 * B' * ‖z‖ ^ (-((finrank ℝ V : ℝ) + 2 * s)) := by
              rw [Real.rpow_neg hz0.le]
    · rw [mul_zero]
      exact hH0 _ (norm_nonneg _)
  have hle := norm_integral_le_of_norm_le hHi (Eventually.of_forall hbound)
  rw [← h2, norm_mul] at hle
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2n] at hle
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Consequences of `f ∈ C_{s,σ}(ℝ^d)` used in the proof: continuity, boundedness, the bound
`|2f(u) - f(u+z) - f(u-z)| ≲ |z|^{2s+σ}` on second differences, a Hölder bound of some positive
exponent (namely `2s + σ` for `s < 1/2` and `1` for `s ≥ 1/2`), and a bound on the seminorm
`[f]_{C_{s,σ}}`. -/
lemma csigma_facts {s σ : ℝ} (hs0 : 0 < s) (hσ : 0 < σ) {f : V → ℂ}
    (hf : f ∈ csigmaSpace (V := V) s σ) :
    Continuous f ∧ (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) ∧
    (∃ A : ℝ, ∀ u z, ‖2 * f u - f (u + z) - f (u - z)‖ ≤ A * ‖z‖ ^ (2 * s + σ)) ∧
    (∃ θ K : ℝ, 0 < θ ∧ ∀ x y, ‖f y - f x‖ ≤ K * ‖x - y‖ ^ θ) ∧
    ∃ C : ℝ, CsigmaSeminormLE s σ C f := by
  unfold csigmaSpace at hf
  split_ifs at hf with hs
  · obtain ⟨hc, ⟨B, hB⟩, C, hC⟩ := hf
    refine ⟨hc, ⟨B, hB⟩, ⟨2 * C, fun u z => ?_⟩, ⟨2 * s + σ, C, by positivity, fun x y => ?_⟩,
      ⟨C, ?_⟩⟩
    · have h1 := hC u (u + z)
      have h2 := hC u (u - z)
      rw [sub_add_cancel_left, norm_neg] at h1
      rw [sub_sub_cancel] at h2
      calc ‖2 * f u - f (u + z) - f (u - z)‖ = ‖(f u - f (u + z)) + (f u - f (u - z))‖ := by
            congr 1; ring
        _ ≤ ‖f u - f (u + z)‖ + ‖f u - f (u - z)‖ := norm_add_le _ _
        _ ≤ C * ‖z‖ ^ (2 * s + σ) + C * ‖z‖ ^ (2 * s + σ) := add_le_add h1 h2
        _ = 2 * C * ‖z‖ ^ (2 * s + σ) := by ring
    · rw [norm_sub_rev x y]; exact hC y x
    · unfold CsigmaSeminormLE; rw [ite_eq_left hs]; exact hC
  · obtain ⟨hc, ⟨B, hB⟩, C, hC⟩ := hf
    have hdiff : Differentiable ℝ f := hc.differentiable one_ne_zero
    set γ : ℝ := 2 * s - 1 + σ with hγ
    have hγ0 : 0 < γ := by
      have := not_lt.1 hs
      linarith
    set C' := max C 0
    have hC'0 : 0 ≤ C' := le_max_right _ _
    refine ⟨hc.continuous, ⟨B, fun x => (hB x).1⟩, ⟨C' * 2 ^ γ, fun u z => ?_⟩, ?_,
      ⟨C, ?_⟩⟩
    · -- mean value inequality for `v ↦ f(u + v) + f(u - v)` on the ball `B(0, |z|)`
      have hder : ∀ v : V, HasFDerivAt (fun v => f (u + v) + f (u - v))
          (fderiv ℝ f (u + v) - fderiv ℝ f (u - v)) v := by
        intro v
        have h₁ : HasFDerivAt (fun v => f (u + v)) (fderiv ℝ f (u + v)) v := by
          have h := (hdiff (u + v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_add u)
          rw [ContinuousLinearMap.comp_id] at h
          exact h
        have h₂ : HasFDerivAt (fun v => f (u - v)) (-fderiv ℝ f (u - v)) v := by
          have h := (hdiff (u - v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_sub u)
          rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at h
          exact h
        have h := h₁.add h₂
        rw [← sub_eq_add_neg] at h
        exact h
      have hbd : ∀ v ∈ Metric.closedBall (0 : V) ‖z‖,
          ‖fderiv ℝ f (u + v) - fderiv ℝ f (u - v)‖ ≤ C' * 2 ^ γ * ‖z‖ ^ γ := by
        intro v hv
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        have h1 := hC (u + v) (u - v)
        have h2 : ‖(u + v) - (u - v)‖ = 2 * ‖v‖ := by
          rw [show (u + v) - (u - v) = (2 : ℝ) • v by rw [two_smul]; abel, norm_smul]
          norm_num
        rw [h2] at h1
        calc ‖fderiv ℝ f (u + v) - fderiv ℝ f (u - v)‖ ≤ C * (2 * ‖v‖) ^ γ := h1
          _ ≤ C' * (2 * ‖v‖) ^ γ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = C' * 2 ^ γ * ‖v‖ ^ γ := by
              rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]; ring
          _ ≤ C' * 2 ^ γ * ‖z‖ ^ γ := by gcongr
      have hmv := (convex_closedBall (0 : V) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun v _ => (hder v).hasFDerivWithinAt) hbd (Metric.mem_closedBall_self (norm_nonneg z))
        (by simp : z ∈ Metric.closedBall (0 : V) ‖z‖)
      simp only [add_zero, sub_zero] at hmv
      have hexp : 2 * s + σ = γ + 1 := by rw [hγ]; ring
      rw [hexp, Real.rpow_add_one' (norm_nonneg z) (by linarith)]
      calc ‖2 * f u - f (u + z) - f (u - z)‖ = ‖f (u + z) + f (u - z) - (f u + f u)‖ := by
            rw [← norm_neg]; congr 1; ring
        _ ≤ C' * 2 ^ γ * ‖z‖ ^ γ * ‖z‖ := hmv
        _ = C' * 2 ^ γ * (‖z‖ ^ γ * ‖z‖) := by ring
    · -- `f` is Lipschitz since `Df` is bounded
      have hL : LipschitzWith (Real.toNNReal B) f := by
        refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x => ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hB x).2.trans (Real.le_coe_toNNReal _)
      exact ⟨1, Real.toNNReal B, one_pos, TheoremUP.holder_one_of_lipschitz hL⟩
    · unfold CsigmaSeminormLE; rw [ite_eq_right hs]; exact hC

/-! ### Mollification -/

/-- Pointwise bound for a convolution `Φ ⋆ h` with `‖Φ‖ ≤ M` supported in the closed ball of
radius `R`, given a bound `D` for `h` on `x - B(0, R)`. -/
lemma norm_convolution_le {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : E →L[ℝ] ℂ →L[ℝ] F') {Φ : V → E} {R M : ℝ}
    (hΦ0 : ∀ t : V, R < ‖t‖ → Φ t = 0) (hM : ∀ t, ‖Φ t‖ ≤ M) {h : V → ℂ} {x : V} {D : ℝ}
    (hD : ∀ t : V, ‖t‖ ≤ R → ‖h (x - t)‖ ≤ D) :
    ‖(Φ ⋆[L, volume] h) x‖ ≤ ‖L‖ * M * D * volume.real (Metric.closedBall (0 : V) R) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [convolution_def]
  have hint : Integrable ((Metric.closedBall (0 : V) R).indicator fun _ => ‖L‖ * M * D) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const measure_closedBall_lt_top.ne
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)).trans ?_
  · by_cases ht : ‖t‖ ≤ R
    · rw [indicator_of_mem (by simpa using ht)]
      calc ‖L (Φ t) (h (x - t))‖ ≤ ‖L‖ * ‖Φ t‖ * ‖h (x - t)‖ := L.le_opNorm₂ _ _
        _ ≤ ‖L‖ * M * D := by
            gcongr
            · exact hM t
            · exact hD t ht
    · rw [hΦ0 t (not_le.1 ht), indicator_of_notMem (by simpa using ht)]
      simp
  · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]

/-- Derivatives of a mollification of an exponentially decaying function decay exponentially:
if `Φ` is smooth with compact support and `|f(x)| ≤ C e^{-a|x|}`, then every derivative of
`Φ ⋆ f` is `O(e^{-a|x|})`. The derivatives fall on `Φ`
(`HasCompactSupport.hasFDerivAt_convolution_left`). -/
lemma norm_iteratedFDeriv_convolution_le {f : V → ℂ} (hf : Continuous f) {a C₁ : ℝ}
    (ha : 0 ≤ a) (hdec : ∀ x, ‖f x‖ ≤ C₁ * Real.exp (-(a * ‖x‖))) (n : ℕ) :
    ∀ {E F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (L : E →L[ℝ] ℂ →L[ℝ] F') (Φ : V → E), ContDiff ℝ ∞ Φ →
      HasCompactSupport Φ → ∃ C : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ n (Φ ⋆[L, volume] f) x‖ ≤ C * Real.exp (-(a * ‖x‖)) := by
  induction n with
  | zero =>
    intro E F' _ _ _ _ L Φ hΦ hcΦ
    obtain ⟨R, hR⟩ := hcΦ.isCompact.isBounded.subset_closedBall 0
    obtain ⟨M, hM⟩ := hcΦ.exists_bound_of_continuous hΦ.continuous
    set R' := max R 0
    set C₁' := max C₁ 0
    have hΦ0 : ∀ t : V, R' < ‖t‖ → Φ t = 0 := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R 0]
    refine ⟨‖L‖ * M * (C₁' * Real.exp (a * R')) * volume.real (Metric.closedBall (0 : V) R'),
      fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hb := norm_convolution_le L hΦ0 hM (h := f) (x := x)
      (D := C₁' * Real.exp (a * R') * Real.exp (-(a * ‖x‖))) ?_
    · calc _ ≤ _ := hb
        _ = _ := by ring
    · intro t ht
      have h1 : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa using norm_add_le (x - t) t
      calc ‖f (x - t)‖ ≤ C₁ * Real.exp (-(a * ‖x - t‖)) := hdec _
        _ ≤ C₁' * Real.exp (-(a * ‖x - t‖)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ C₁' * (Real.exp (a * R') * Real.exp (-(a * ‖x‖))) := by
            gcongr
            rw [← Real.exp_add]
            apply Real.exp_le_exp.2
            have h2 : a * ‖x‖ ≤ a * (‖x - t‖ + R') :=
              mul_le_mul_of_nonneg_left (h1.trans (by linarith)) ha
            linarith
        _ = _ := by ring
  | succ n ih =>
    intro E F' _ _ _ _ L Φ hΦ hcΦ
    have hderiv : fderiv ℝ (Φ ⋆[L, volume] f) = fderiv ℝ Φ ⋆[L.precompL V, volume] f := by
      funext x
      exact (hcΦ.hasFDerivAt_convolution_left L (contDiff_infty.1 hΦ 1)
        hf.locallyIntegrable x).fderiv
    obtain ⟨C, hC⟩ := ih (L.precompL V) (fderiv ℝ Φ) (contDiff_infty_iff_fderiv.1 hΦ).2
      (hcΦ.fderiv (𝕜 := ℝ))
    refine ⟨C, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hderiv]
    exact hC x

/-- `t^k e^{-a t} ≤ k!/a^k` for `t ≥ 0`. -/
lemma pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-(a * t)) ≤ k.factorial / a ^ k := by
  have h := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le ht) k
  rw [div_le_iff₀ (by positivity)] at h
  have hak : 0 < a ^ k := by positivity
  calc t ^ k * Real.exp (-(a * t)) = (a * t) ^ k / a ^ k * Real.exp (-(a * t)) := by
        rw [mul_pow]; field_simp
    _ ≤ (Real.exp (a * t) * k.factorial) / a ^ k * Real.exp (-(a * t)) := by gcongr
    _ = k.factorial / a ^ k := by
        rw [div_mul_eq_mul_div, mul_comm (Real.exp (a * t)), mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]

/-- The mollification `ρ ⋆ f` of a continuous exponentially decaying `f` by a smooth compactly
supported `ρ` is a Schwartz function. -/
lemma exists_schwartz_convolution {f : V → ℂ} (hf : Continuous f) {a C₁ : ℝ} (ha : 0 < a)
    (hdec : ∀ x, ‖f x‖ ≤ C₁ * Real.exp (-(a * ‖x‖))) {ρ : V → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) :
    ∃ ψ : 𝓢(V, ℂ), (ψ : V → ℂ) = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  refine ⟨⟨ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f, ?_, ?_⟩, rfl⟩
  · exact hρc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ hf.locallyIntegrable
  · intro k n
    obtain ⟨C, hC⟩ := norm_iteratedFDeriv_convolution_le hf ha.le hdec n
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ hρ hρc
    refine ⟨max C 0 * (k.factorial / a ^ k), fun x => ?_⟩
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖
        ≤ ‖x‖ ^ k * (max C 0 * Real.exp (-(a * ‖x‖))) := by
          gcongr
          exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = max C 0 * (‖x‖ ^ k * Real.exp (-(a * ‖x‖))) := by ring
      _ ≤ max C 0 * (k.factorial / a ^ k) := by
          gcongr
          exact pow_mul_exp_neg_le ha k (norm_nonneg x)

/-! ### The fractional Laplacian of a mollification -/

/-- Fubini: the truncated integral of `ρ ⋆ f` is the mollification of the truncated integrals of
`f`. -/
lemma fracLapTrunc_convolution [Nontrivial V] {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) {ρ : V → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) {f : V → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : V) :
    fracLapTrunc s ε (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x =
      ∫ t, ρ t • fracLapTrunc s ε f (x - t) := by
  have hkm : Measurable (fun z : V => (kerR (finrank ℝ V) s ε ‖z‖ : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_kerR _ s ε).comp measurable_norm)
  have hki : Integrable (fun z : V => kerR (finrank ℝ V) s ε ‖z‖) := integrable_kerR hs0 hε
  have hk0 : ∀ z : V, 0 ≤ kerR (finrank ℝ V) s ε ‖z‖ := fun z => kerR_nonneg _ hε.le _
  have hconv : ∀ y, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y = ∫ t, ρ t • f (y - t) :=
    fun y => by rw [convolution_def]; rfl
  have hint1 : ∀ y, Integrable (fun t => ρ t • f (y - t)) := fun y =>
    (hρ.smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hρc.smul_right
  set B' := max B 0
  set G : V → V → ℂ := fun z t =>
    ρ t • ((f (x - t) - f (x - t - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ)) with hG
  have hGi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hprod : Integrable (fun p : V × V =>
        (2 * B' * kerR (finrank ℝ V) s ε ‖p.1‖) * ‖ρ p.2‖) (volume.prod volume) :=
      (hki.const_mul (2 * B')).mul_prod (hρ.norm.integrable_of_hasCompactSupport hρc.norm)
    refine hprod.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have hm : Measurable (Function.uncurry G) := by
        simp only [hG]
        exact (hρ.measurable.comp measurable_snd).smul
          (((hf.measurable.comp (measurable_const.sub measurable_snd)).sub
            (hf.measurable.comp ((measurable_const.sub measurable_snd).sub measurable_fst))).mul
            (hkm.comp measurable_fst))
      exact hm.aestronglyMeasurable
    · show ‖G p.1 p.2‖ ≤ _
      simp only [hG, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 p.1)]
      have h2 : ‖f (x - p.2) - f (x - p.2 - p.1)‖ ≤ 2 * B' := by
        calc ‖f (x - p.2) - f (x - p.2 - p.1)‖ ≤ ‖f (x - p.2)‖ + ‖f (x - p.2 - p.1)‖ :=
              norm_sub_le _ _
          _ ≤ B' + B' := add_le_add ((hB _).trans (le_max_left _ _))
              ((hB _).trans (le_max_left _ _))
          _ = 2 * B' := by ring
      calc ‖ρ p.2‖ * (‖f (x - p.2) - f (x - p.2 - p.1)‖ * kerR (finrank ℝ V) s ε ‖p.1‖)
          ≤ ‖ρ p.2‖ * (2 * B' * kerR (finrank ℝ V) s ε ‖p.1‖) := by
            gcongr
            exact hk0 _
        _ = 2 * B' * kerR (finrank ℝ V) s ε ‖p.1‖ * ‖ρ p.2‖ := by ring
  calc fracLapTrunc s ε (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
      = ∫ z, ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
          (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (x - z)) *
          (kerR (finrank ℝ V) s ε ‖z‖ : ℂ) := fracLapTrunc_eq _ _ _ _
    _ = ∫ z, ∫ t, G z t := by
        congr 1
        ext z
        rw [hconv, hconv, ← integral_sub (hint1 x) (hint1 (x - z)), ← integral_mul_const]
        congr 1
        ext t
        simp only [hG]
        rw [← smul_sub, smul_mul_assoc, sub_right_comm x z t]
    _ = ∫ t, ∫ z, G z t := integral_integral_swap hGi
    _ = ∫ t, ρ t • fracLapTrunc s ε f (x - t) := by
        congr 1
        ext t
        simp only [hG]
        rw [integral_smul, fracLapTrunc_eq]

/-- The principal value (2.4) of a mollification: if the truncations of `f` are uniformly bounded
and the principal value `g(u)` of `f` exists at every point, then the principal value of `ρ ⋆ f`
exists at every point and equals `ρ ⋆ g` (dominated convergence). -/
lemma hasFracLapPV_convolution [Nontrivial V] {s : ℝ} (hs0 : 0 < s) {ρ : V → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) {f g : V → ℂ} (hf : Continuous f) {B T : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hT : ∀ ε, 0 < ε → ∀ u, ‖fracLapTrunc s ε f u‖ ≤ T)
    (hpv : ∀ u, HasFracLapPV s f u (g u)) (x : V) :
    HasFracLapPV s (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) := by
  unfold HasFracLapPV
  set c : ℂ := (kernelConst (finrank ℝ V) s : ℂ)
  have hlim : Tendsto (fun ε => ∫ t, ρ t • (c * fracLapTrunc s ε f (x - t))) (𝓝[>] 0)
      (𝓝 (∫ t, ρ t • g (x - t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖ρ t‖ * (‖c‖ * T))
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hkm : Measurable (fun z : V => (kerR (finrank ℝ V) s ε ‖z‖ : ℂ)) :=
        Complex.measurable_ofReal.comp ((measurable_kerR _ s ε).comp measurable_norm)
      have hm : StronglyMeasurable (fun u : V =>
          ∫ z, (f u - f (u - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ)) := by
        apply StronglyMeasurable.integral_prod_right
          (f := fun u z => (f u - f (u - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ))
        apply Measurable.stronglyMeasurable
        exact ((hf.measurable.comp measurable_fst).sub
          (hf.measurable.comp (measurable_fst.sub measurable_snd))).mul (hkm.comp measurable_snd)
      have heq : (fun u => fracLapTrunc s ε f u) =
          fun u => ∫ z, (f u - f (u - z)) * (kerR (finrank ℝ V) s ε ‖z‖ : ℂ) :=
        funext fun u => fracLapTrunc_eq s ε f u
      have hm' : AEStronglyMeasurable (fun t => fracLapTrunc s ε f (x - t)) := by
        rw [show (fun t => fracLapTrunc s ε f (x - t)) =
          (fun u => fracLapTrunc s ε f u) ∘ (fun t => x - t) from rfl, heq]
        exact (hm.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hρ.aestronglyMeasurable.smul (aestronglyMeasurable_const.mul hm')
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun t => ?_
      rw [norm_smul, norm_mul]
      gcongr
      exact hT ε hε _
    · exact (hρ.norm.integrable_of_hasCompactSupport hρc.norm).mul_const _
    · exact Eventually.of_forall fun t => (hpv (x - t)).const_smul (ρ t)
  have hconvg : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = ∫ t, ρ t • g (x - t) := by
    rw [convolution_def]; rfl
  rw [hconvg]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [fracLapTrunc_convolution hs0 hε hρ hρc hf hB x, ← integral_const_mul]
  congr 1
  ext t
  rw [mul_smul_comm]

/-! ### Every mollification of `f` vanishes -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `e^{-b|x-t|^β} ≤ e^{b R^β} e^{-b|x|^β}` for `|t| ≤ R` and `0 < β ≤ 1`. -/
lemma exp_neg_rpow_sub_le {b β R : ℝ} (hb : 0 ≤ b) (hβ0 : 0 < β) (hβ1 : β ≤ 1) {x t : V}
    (ht : ‖t‖ ≤ R) :
    Real.exp (-(b * ‖x - t‖ ^ β)) ≤ Real.exp (b * R ^ β) * Real.exp (-(b * ‖x‖ ^ β)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by simpa using norm_add_le (x - t) t
  have h2 : ‖x‖ ^ β ≤ ‖x - t‖ ^ β + R ^ β :=
    calc ‖x‖ ^ β ≤ (‖x - t‖ + ‖t‖) ^ β := Real.rpow_le_rpow (norm_nonneg _) h1 hβ0.le
      _ ≤ ‖x - t‖ ^ β + ‖t‖ ^ β :=
          Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hβ0.le hβ1
      _ ≤ ‖x - t‖ ^ β + R ^ β := by
          gcongr
  have h3 := mul_le_mul_of_nonneg_left h2 hb
  linarith

/-- If `f` decays exponentially, its truncations are uniformly bounded, and its principal value
`g` exists everywhere and decays like `e^{-b|x|^β}`, then every mollification `ρ ⋆ f` vanishes:
it is a Schwartz function with `(-Δ)^s (ρ ⋆ f) = ρ ⋆ g` (by (2.4) on `𝒮`), so the Fourier
argument of Theorem 1.1 applies (`eq_zero_of_exp_decay_of_smooth`). -/
lemma convolution_eq_zero [Nontrivial V] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ρ : V → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {f g : V → ℂ} (hf : Continuous f)
    {B T a C₁ b β C₂ : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hT : ∀ ε, 0 < ε → ∀ u, ‖fracLapTrunc s ε f u‖ ≤ T) (hpv : ∀ u, HasFracLapPV s f u (g u))
    (ha : 0 < a) (hdec₁ : ∀ x, ‖f x‖ ≤ C₁ * Real.exp (-(a * ‖x‖)))
    (hb : 0 < b) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hdec₂ : ∀ x, ‖g x‖ ≤ C₂ * Real.exp (-(b * ‖x‖ ^ β))) :
    ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_convolution hf ha hdec₁ hρ hρc
  -- `(-Δ)^s ψ = ρ ⋆ g`
  have hfl : ∀ x, fracLap s ψ x = (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
    intro x
    have h1 := eq_2_4_schwartz hs0 hs1 ψ x
    have h2 := hasFracLapPV_convolution hs0 hρ.continuous hρc hf hB hT hpv x
    rw [← hψ] at h2
    exact tendsto_nhds_unique h1 h2
  -- exponential decay of `ψ`
  obtain ⟨Cψ, hCψ⟩ := norm_iteratedFDeriv_convolution_le hf ha.le hdec₁ 0
    (ContinuousLinearMap.lsmul ℝ ℝ) ρ hρ hρc
  have hdecψ : ∀ x, ‖ψ x‖ ≤ Cψ * Real.exp (-(a * ‖x‖)) := by
    intro x
    rw [hψ, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact hCψ x
  -- stretched-exponential decay of `ρ ⋆ g`
  obtain ⟨R, hR⟩ := hρc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hρc.exists_bound_of_continuous hρ.continuous
  set R' := max R 0
  set C₂' := max C₂ 0
  have hρ0 : ∀ t : V, R' < ‖t‖ → ρ t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith [le_max_left R 0]
  have hdec₃ : ∀ x, ‖fracLap s ψ x‖ ≤
      (‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ * M * (C₂' * Real.exp (b * R' ^ β)) *
        volume.real (Metric.closedBall (0 : V) R')) * Real.exp (-(b * ‖x‖ ^ β)) := by
    intro x
    rw [hfl]
    have hconv := norm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ) hρ0 hM (h := g) (x := x)
      (D := C₂' * Real.exp (b * R' ^ β) * Real.exp (-(b * ‖x‖ ^ β))) (fun t ht => ?_)
    · calc _ ≤ _ := hconv
        _ = _ := by ring
    · calc ‖g (x - t)‖ ≤ C₂ * Real.exp (-(b * ‖x - t‖ ^ β)) := hdec₂ _
        _ ≤ C₂' * Real.exp (-(b * ‖x - t‖ ^ β)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ C₂' * (Real.exp (b * R' ^ β) * Real.exp (-(b * ‖x‖ ^ β))) := by
            gcongr
            exact exp_neg_rpow_sub_le hb.le hβ0 hβ1 ht
        _ = _ := by ring
  have hrap := TheoremUP.rapid_decay_of_exp_rpow hb hβ0 hdec₃
  have hcont : Continuous (fracLap s ψ) := (contDiff_fracLap ψ hs0.le).continuous
  have hzero := eq_zero_of_exp_decay_of_smooth hs0 hs1 ψ ha hdecψ
    (integrable_of_rapid_decay hcont hrap) (contDiff_fourier_of_rapid_decay hcont hrap)
  rw [← hψ]
  exact hzero

/-- Theorem 1.1 (i) in `X_{s,σ}` on a finite-dimensional real inner product space `V ≠ 0`. -/
theorem eq_zero_of_mem_xsigmaSpace [Nontrivial V] {α s σ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 < σ)
    (hσs : if s < 1 / 2 then 2 * s + σ < 1 else 2 * s - 1 + σ < 1)
    {Λ M : Set V} (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hΛ' : 0 < lowerDensity (Phi 1 c₁) Λ) (hM' : 0 < lowerDensity (Phi α⁻¹ c₂) M)
    {f : V → ℂ} (hf : f ∈ xsigmaSpace (V := V) s σ) (hfΛ : ∀ x ∈ Λ, f x = 0)
    (hfM : ∀ x ∈ M, fracLapPV s f x = 0) : f = 0 := by
  obtain ⟨hfc, ⟨B, hB⟩, ⟨A, hA⟩, ⟨θ, K₀, hθ, hhol⟩, ⟨C, hCs⟩⟩ := csigma_facts hs0 hσ hf.2
  obtain ⟨K, -, hK'⟩ := eq_2_6 (V := V) hs0 hs1 hσ hσs
  obtain ⟨-, hpv, hgh⟩ := hK' f hf C hCs
  -- exponential decay of `f` (Proposition 3.2 with `α = 1`)
  obtain ⟨C₁, hC₁⟩ := proposition_3_2 one_pos hc₁ hθ hΛ hΛ' hhol hfΛ
  have hdec₁ : ∀ x, ‖f x‖ ≤ C₁ * Real.exp (-((θ / (2 * c₁)) * ‖x‖)) := by
    intro x
    have := hC₁ x
    rwa [div_one, Real.rpow_one, show θ / 2 * (‖x‖ / c₁) = θ / (2 * c₁) * ‖x‖ by
      field_simp] at this
  -- stretched-exponential decay of `(-Δ)^s f` (by (2.6) and Proposition 3.2)
  have hgh' : ∀ x y, ‖fracLapPV s f y - fracLapPV s f x‖ ≤ (K * C) * ‖x - y‖ ^ σ := by
    intro x y
    rw [norm_sub_rev x y]
    exact hgh y x
  obtain ⟨C₂, hC₂⟩ := proposition_3_2 (inv_pos.2 hα0) hc₂ hσ hM hM' hgh' hfM
  have hdec₂ : ∀ x, ‖fracLapPV s f x‖ ≤ C₂ * Real.exp (-((σ / 2 / c₂ ^ α) * ‖x‖ ^ α)) := by
    intro x
    have := hC₂ x
    rwa [one_div (α⁻¹), inv_inv, Real.div_rpow (norm_nonneg _) hc₂.le,
      show σ / 2 * (‖x‖ ^ α / c₂ ^ α) = σ / 2 / c₂ ^ α * ‖x‖ ^ α by ring] at this
  -- uniform bound on the truncated integrals
  obtain ⟨T, hT⟩ := exists_bound_fracLapTrunc hs0 hσ hfc hB hA
  -- every mollification of `f` vanishes
  have hmoll : ∀ φ : ContDiffBump (0 : V),
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f = 0 := fun φ =>
    convolution_eq_zero hs0 hs1 φ.contDiff_normed φ.hasCompactSupport_normed hfc hB hT hpv
      (by positivity) hdec₁ (by positivity) hα0 hα1 hdec₂
  -- an approximate identity recovers `f`
  funext x₀
  let φ : ℕ → ContDiffBump (0 : V) := fun n =>
    ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity, by
      apply one_div_lt_one_div_of_lt (by positivity); linarith⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hfc x₀
  simp only [hmoll, Pi.zero_apply] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end TheoremUPXs

/-- **Theorem 1.1 (i) in `X_{s,σ}(ℝ^d)`** (claim after Theorem 1.1). Under the hypotheses of
Theorem 1.1 (i), `(Λ, M)` is a `UP_s` for `X_{s,σ}(ℝ^d)`, with `(-Δ)^s` defined pointwise by (2.4). -/
theorem theorem_1_1_i_Xs {d : ℕ} (hd : 1 ≤ d) {α s σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs0 : 0 < s)
    (hs1 : s < 1) (hσ : 0 < σ) (hσs : if s < 1 / 2 then 2 * s + σ < 1 else 2 * s - 1 + σ < 1)
    {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M)
    (hdens : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < lowerDensity (Phi 1 c₁) Λ ∧
      0 < lowerDensity (Phi α⁻¹ c₂) M) :
    IsUniquenessPair (xsigmaSpace (V := EuclideanSpace ℝ (Fin d)) s σ) (fracLapPV s) Λ M := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hΛ', hM'⟩ := hdens
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  intro f hf hfΛ hfM
  exact TheoremUPXs.eq_zero_of_mem_xsigmaSpace hα0 hα1.le hs0 hs1 hσ hσs hΛ hM hc₁ hc₂ hΛ' hM' hf
    hfΛ hfM

end FLUP
