import FractionalLaplacianUP.Sec2.KernelRep

/-!
# Hölder regularity of the fractional Laplacian on `X_{s,σ}` (§2.1–2.2, (2.6))

Definitions of §2.1: the weighted space `L^1_δ(ℝ^d)`, the Hölder spaces `C^{0,γ}` and `C^{1,γ}`,
the space `C_{s,σ}(ℝ^d)` and `X_{s,σ}(ℝ^d) = L^1_s ∩ C_{s,σ}`; and the pointwise fractional Laplacian
of (2.4), `(-Δ)^s f(x) = c_{d,s} p.v. ∫ (f(x) - f(w)) |x - w|^{-d-2s} dw`, with the constant
`c_{d,s} = kernelConst d s` of the normalization (2.2).

**(2.6)** ([Silvestre 2007, Propositions 2.5 and 2.6]; proved here). For `f ∈ X_{s,σ}` the principal
value exists at every point, and `(-Δ)^s f` is `σ`-Hölder with `[(-Δ)^s f]_{C^{0,σ}} ≲_{d,s,σ}
[f]_{C_{s,σ}}`, where `[f]_{C_{s,σ}}` is the Hölder seminorm of `f` (for `s < 1/2`) or of `Df`
(for `s ≥ 1/2`).
-/

open MeasureTheory Filter Topology Set Module
open scoped ContDiff

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `L^1_δ(ℝ^d)`: locally integrable `f` with `∫ |f(x)| / (1 + |x|^{d+2δ}) dx < ∞` (§2.1). -/
def L1Weighted (δ : ℝ) : Set (V → ℂ) :=
  {f | LocallyIntegrable f volume ∧
    Integrable (fun x => ‖f x‖ / (1 + ‖x‖ ^ ((finrank ℝ V : ℝ) + 2 * δ))) volume}

/-- The Hölder space `C^{0,γ}(ℝ^d)`: bounded continuous functions with
`|f(x) - f(y)| ≤ C |x - y|^γ`. -/
def holderSpace0 (γ : ℝ) : Set (V → ℂ) :=
  {f | Continuous f ∧ (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) ∧ ∃ C : ℝ, ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ γ}

/-- The Hölder space `C^{1,γ}(ℝ^d)`: `C¹` functions `f` such that `f` and `Df` are bounded and
`‖Df(x) - Df(y)‖ ≤ C |x - y|^γ`. -/
def holderSpace1 (γ : ℝ) : Set (V → ℂ) :=
  {f | ContDiff ℝ 1 f ∧ (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B) ∧
    ∃ C : ℝ, ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ γ}

/-- `C_{s,σ}(ℝ^d)` (§2.1): `C^{0,2s+σ}` for `0 < s < 1/2` and `C^{1,2s-1+σ}` for `1/2 ≤ s < 1`. -/
def csigmaSpace (s σ : ℝ) : Set (V → ℂ) :=
  if s < 1 / 2 then holderSpace0 (2 * s + σ) else holderSpace1 (2 * s - 1 + σ)

/-- `[f]_{C_{s,σ}} ≤ C`: the Hölder seminorm of `f` (for `s < 1/2`), or of `Df` (for `s ≥ 1/2`),
is at most `C`. -/
def CsigmaSeminormLE (s σ C : ℝ) (f : V → ℂ) : Prop :=
  if s < 1 / 2 then ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ (2 * s + σ)
  else ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ (2 * s - 1 + σ)

/-- `X_{s,σ}(ℝ^d) = L^1_s(ℝ^d) ∩ C_{s,σ}(ℝ^d)` (§2.1). -/
def xsigmaSpace (s σ : ℝ) : Set (V → ℂ) := L1Weighted s ∩ csigmaSpace s σ

/-- The truncated singular integral `∫_{|x - w| > ε} (f(x) - f(w)) / |x - w|^{d+2s} dw`. -/
def fracLapTrunc (s ε : ℝ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ w in {w : V | ε < ‖x - w‖},
    (f x - f w) / ((‖x - w‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)

/-- The principal value in (2.4) exists at `x` and equals `L`:
`c_{d,s} ∫_{|x - w| > ε} (f(x) - f(w)) / |x - w|^{d+2s} dw → L` as `ε → 0⁺`. -/
def HasFracLapPV (s : ℝ) (f : V → ℂ) (x : V) (L : ℂ) : Prop :=
  Tendsto (fun ε : ℝ => (kernelConst (finrank ℝ V) s : ℂ) * fracLapTrunc s ε f x) (𝓝[>] 0) (𝓝 L)

/-- The pointwise fractional Laplacian (2.4), as the principal value of the singular integral. -/
def fracLapPV (s : ℝ) (f : V → ℂ) (x : V) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ => (kernelConst (finrank ℝ V) s : ℂ) * fracLapTrunc s ε f x

namespace Silvestre

/-! ### Auxiliary lemmas for (2.6)

Notation in the comments: `d = finrank ℝ V`, `p = d + 2s`, and
`D_x(z) = 2 f(x) - f(x + z) - f(x - z)` is the symmetric second difference of `f`. -/

/-- For `y > 0`, `y ^ (n - 1) * y ^ (a - n) = y ^ (a - 1)`. -/
lemma pow_mul_rpow_eq {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    y ^ (n - 1) * y ^ (a - n) = y ^ (a - 1) := by
  rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hy]
  congr 1
  ring

/-- Polar coordinates near the origin: for `a > 0`, `|z|^{a-d}` is integrable on `{|z| ≤ r}` and
`∫_{|z| ≤ r} |z|^{a-d} dz = d |B_1| r^a / a`. -/
lemma radial_near [Nontrivial V] {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun z : V => (Iic r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖) ∧
    ∫ z : V, (Iic r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖ =
      finrank ℝ V * volume.real (Metric.ball (0 : V) 1) * (r ^ a / a) := by
  have hn : 1 ≤ finrank ℝ V := Module.finrank_pos
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ (finrank ℝ V - 1) •
      (Iic r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) y = r ^ a / a := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := (Iic r).indicator (fun t : ℝ => t ^ (a - 1))) ?_]
    · rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    · intro y hy
      beta_reduce
      by_cases hyr : y ≤ r
      · rw [indicator_of_mem (show y ∈ Iic r from hyr), indicator_of_mem (show y ∈ Iic r from hyr),
          smul_eq_mul, pow_mul_rpow_eq hn hy]
      · rw [indicator_of_notMem (show y ∉ Iic r from hyr),
          indicator_of_notMem (show y ∉ Iic r from hyr), smul_zero]
  have hint : Integrable
      (fun z : V => (Iic r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖) := by
    rw [integrable_fun_norm_addHaar volume]
    apply Integrable.of_integral_ne_zero
    rw [h1]
    positivity
  refine ⟨hint, ?_⟩
  rw [integral_fun_norm_addHaar volume, h1, nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- Polar coordinates away from the origin: for `a < 0`, `|z|^{a-d}` is integrable on `{|z| > r}`
and `∫_{|z| > r} |z|^{a-d} dz = d |B_1| r^a / (-a)`. -/
lemma radial_far [Nontrivial V] {a r : ℝ} (ha : a < 0) (hr : 0 < r) :
    Integrable (fun z : V => (Ioi r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖) ∧
    ∫ z : V, (Ioi r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖ =
      finrank ℝ V * volume.real (Metric.ball (0 : V) 1) * (r ^ a / (-a)) := by
  have hn : 1 ≤ finrank ℝ V := Module.finrank_pos
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ (finrank ℝ V - 1) •
      (Ioi r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) y = r ^ a / (-a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := (Ioi r).indicator (fun t : ℝ => t ^ (a - 1))) ?_]
    · rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.2 hr.le,
        integral_Ioi_rpow_of_lt (by linarith) hr, sub_add_cancel, neg_div, div_neg]
    · intro y hy
      beta_reduce
      by_cases hyr : r < y
      · rw [indicator_of_mem (show y ∈ Ioi r from hyr), indicator_of_mem (show y ∈ Ioi r from hyr),
          smul_eq_mul, pow_mul_rpow_eq hn hy]
      · rw [indicator_of_notMem (show y ∉ Ioi r from hyr),
          indicator_of_notMem (show y ∉ Ioi r from hyr), smul_zero]
  have hint : Integrable
      (fun z : V => (Ioi r).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖) := by
    rw [integrable_fun_norm_addHaar volume]
    apply Integrable.of_integral_ne_zero
    rw [h1]
    have : 0 < -a := by linarith
    positivity
  refine ⟨hint, ?_⟩
  rw [integral_fun_norm_addHaar volume, h1, nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- The radial constant `d |B_1|` is positive. -/
lemma radial_const_pos [Nontrivial V] :
    0 < (finrank ℝ V : ℝ) * volume.real (Metric.ball (0 : V) 1) := by
  have hn : 0 < finrank ℝ V := Module.finrank_pos
  refine mul_pos (by exact_mod_cast hn) ?_
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- `‖v / t‖ = ‖v‖ / t` for a real `t ≥ 0`. -/
lemma norm_div_ofReal (v : ℂ) {t : ℝ} (ht : 0 ≤ t) : ‖v / (t : ℂ)‖ = ‖v‖ / t := by
  rw [norm_div, Complex.norm_of_nonneg ht]

/-- From `X ≤ M t^e` to `X / t^p ≤ M t^{e-p}`, for `t > 0`. -/
lemma div_rpow_le_of_le {X M t e p : ℝ} (ht : 0 < t) (h : X ≤ M * t ^ e) :
    X / t ^ p ≤ M * t ^ (e - p) := by
  rw [Real.rpow_sub ht, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Real.rpow_nonneg ht.le _)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A Hölder-type bound `F x y ≤ C |x - y|^γ` with `F ≥ 0` forces `C ≥ 0` (as `V ≠ 0`). -/
lemma nonneg_of_forall_le [Nontrivial V] {C γ : ℝ} {F : V → V → ℝ}
    (h : ∀ x y : V, 0 ≤ F x y ∧ F x y ≤ C * ‖x - y‖ ^ γ) : 0 ≤ C := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpos : 0 < ‖v - 0‖ ^ γ := Real.rpow_pos_of_pos (by simpa using hv) γ
  obtain ⟨h1, h2⟩ := h v 0
  by_contra hneg
  push Not at hneg
  linarith [mul_neg_of_neg_of_pos hneg hpos]

/-- A bounded measurable `v`, divided by `|z|^{d+2s}`, is integrable on `{|z| > ε}`. -/
lemma integrable_indicator_div [Nontrivial V] {v : V → ℂ} (hv : Measurable v) {M : ℝ}
    (hM : ∀ z, ‖v z‖ ≤ M) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    Integrable ({z : V | ε < ‖z‖}.indicator
      fun z => v z / ((‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)) := by
  have hrad := (radial_far (V := V) (a := -(2 * s)) (by linarith) hε).1
  refine Integrable.mono' (hrad.const_mul M) ?_ (ae_of_all _ fun z => ?_)
  · refine (Measurable.indicator ?_
      (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable
    exact hv.div (by fun_prop)
  · by_cases hz : ε < ‖z‖
    · have hz0 : 0 < ‖z‖ := hε.trans hz
      rw [indicator_of_mem (show z ∈ {z : V | ε < ‖z‖} from hz),
        indicator_of_mem (show ‖z‖ ∈ Ioi ε from hz), norm_div_ofReal _ (by positivity)]
      have h := div_rpow_le_of_le (p := (finrank ℝ V : ℝ) + 2 * s) hz0
        (show ‖v z‖ ≤ M * ‖z‖ ^ (0 : ℝ) by rw [Real.rpow_zero, mul_one]; exact hM z)
      rwa [show (0 : ℝ) - ((finrank ℝ V : ℝ) + 2 * s) = -(2 * s) - finrank ℝ V by ring] at h
    · rw [indicator_of_notMem (show z ∉ {z : V | ε < ‖z‖} from hz),
        indicator_of_notMem (show ‖z‖ ∉ Ioi ε from hz), norm_zero, mul_zero]

/-- The truncated integral at `x` is absolutely convergent, and equals half of the truncated
integral of the symmetrized integrand `D_x(z) / |z|^{d+2s}` (substitutions `w = x ∓ z`). -/
lemma trunc_eq [Nontrivial V] {s : ℝ} (hs0 : 0 < s) {f : V → ℂ} (hcont : Continuous f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : V) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun w => (f x - f w) / ((‖x - w‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ))
        {w | ε < ‖x - w‖} ∧
    fracLapTrunc s ε f x = (∫ z, {z : V | ε < ‖z‖}.indicator (fun z =>
      (2 * f x - f (x + z) - f (x - z)) / ((‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)) z) / 2 := by
  have hfm : Measurable f := hcont.measurable
  have hbd : ∀ u, ‖f x - f u‖ ≤ 2 * B := fun u =>
    (norm_sub_le _ _).trans (by linarith [hB x, hB u])
  set S : Set V := {w | ε < ‖x - w‖}
  set T : Set V := {z : V | ε < ‖z‖}
  set k : V → ℂ := fun w => (f x - f w) / ((‖x - w‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)
  set Gm : V → ℂ := fun z => (f x - f (x - z)) / ((‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)
  set Gp : V → ℂ := fun z => (f x - f (x + z)) / ((‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  have em : ∀ z, S.indicator k (x - z) = T.indicator Gm z := by
    intro z
    simp only [S, T, k, Gm, indicator_apply, mem_ofPred_eq, sub_sub_cancel]
  have ep : ∀ z, S.indicator k (x + z) = T.indicator Gp z := by
    intro z
    simp only [S, T, k, Gp, indicator_apply, mem_ofPred_eq, sub_add_cancel_left, norm_neg]
  have hm : Integrable (T.indicator Gm) :=
    integrable_indicator_div (by fun_prop) (fun z => hbd (x - z)) hs0 hε
  have hp : Integrable (T.indicator Gp) :=
    integrable_indicator_div (by fun_prop) (fun z => hbd (x + z)) hs0 hε
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff hSm]
    refine (hm.comp_sub_left x).congr (ae_of_all _ fun w => ?_)
    beta_reduce
    rw [← em, sub_sub_cancel]
  · have h1 : fracLapTrunc s ε f x = ∫ z, T.indicator Gm z :=
      calc fracLapTrunc s ε f x = ∫ w, S.indicator k w := (integral_indicator hSm).symm
        _ = ∫ z, S.indicator k (x - z) := (integral_sub_left_eq_self (S.indicator k) volume x).symm
        _ = ∫ z, T.indicator Gm z := integral_congr_ae (ae_of_all _ em)
    have h2 : fracLapTrunc s ε f x = ∫ z, T.indicator Gp z :=
      calc fracLapTrunc s ε f x = ∫ w, S.indicator k w := (integral_indicator hSm).symm
        _ = ∫ z, S.indicator k (x + z) :=
          (integral_add_left_eq_self (μ := volume) (S.indicator k) x).symm
        _ = ∫ z, T.indicator Gp z := integral_congr_ae (ae_of_all _ ep)
    have h3 : (∫ z, T.indicator Gm z) + ∫ z, T.indicator Gp z = ∫ z, T.indicator (fun z =>
        (2 * f x - f (x + z) - f (x - z)) / ((‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ)) z := by
      rw [← integral_add hm hp]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ T
      · simp only [indicator_of_mem hz, Gm, Gp]
        rw [← add_div]
        congr 1
        ring
      · simp only [indicator_of_notMem hz, add_zero]
    rw [← h3, ← h1, ← h2]
    ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- First-order Taylor bound for a `C¹` function whose derivative is `β`-Hölder with constant `C`:
`|f(x + z) - f(x) - Df(x) z| ≤ C |z|^β |z|`. -/
lemma taylor_bound {β C : ℝ} (hβ : 0 ≤ β) (hC0 : 0 ≤ C) {f : V → ℂ} (hdiff : Differentiable ℝ f)
    (hC : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ β) (x z : V) :
    ‖f (x + z) - f x - fderiv ℝ f x z‖ ≤ C * ‖z‖ ^ β * ‖z‖ := by
  have hderiv : ∀ u : V, HasFDerivAt (fun u => f (x + u) - fderiv ℝ f x u)
      (fderiv ℝ f (x + u) - fderiv ℝ f x) u := fun u =>
    ((hasFDerivAt_comp_add_left x).2 (hdiff (x + u)).hasFDerivAt).sub
      (fderiv ℝ f x).hasFDerivAt
  have hbound : ∀ u ∈ Metric.closedBall (0 : V) ‖z‖,
      ‖fderiv ℝ f (x + u) - fderiv ℝ f x‖ ≤ C * ‖z‖ ^ β := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    calc ‖fderiv ℝ f (x + u) - fderiv ℝ f x‖ ≤ C * ‖x + u - x‖ ^ β := hC _ _
      _ = C * ‖u‖ ^ β := by rw [add_sub_cancel_left]
      _ ≤ C * ‖z‖ ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hu hβ) hC0
  have h := (convex_closedBall (0 : V) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun u => f (x + u) - fderiv ℝ f x u)
    (fun u _ => (hderiv u).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.2 le_rfl)
  simp only [add_zero, map_zero, sub_zero] at h
  calc ‖f (x + z) - f x - fderiv ℝ f x z‖ = ‖f (x + z) - fderiv ℝ f x z - f x‖ := by
        congr 1
        ring
    _ ≤ C * ‖z‖ ^ β * ‖z‖ := h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Case `s ≥ 1/2`, near bound: `|D_x(z)| ≤ 2 C |z|^{β+1}`. -/
lemma second_diff_le_of_fderiv {β C : ℝ} (hβ : 0 ≤ β) (hC0 : 0 ≤ C) {f : V → ℂ}
    (hdiff : Differentiable ℝ f)
    (hC : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ β) (x z : V) :
    ‖2 * f x - f (x + z) - f (x - z)‖ ≤ 2 * C * ‖z‖ ^ (β + 1) := by
  have h1 := taylor_bound hβ hC0 hdiff hC x z
  have h2 := taylor_bound hβ hC0 hdiff hC x (-z)
  simp only [norm_neg, ← sub_eq_add_neg, map_neg] at h2
  calc ‖2 * f x - f (x + z) - f (x - z)‖
      = ‖-(f (x + z) - f x - fderiv ℝ f x z) - (f (x - z) - f x - -fderiv ℝ f x z)‖ := by
        congr 1
        ring
    _ ≤ ‖f (x + z) - f x - fderiv ℝ f x z‖ + ‖f (x - z) - f x - -fderiv ℝ f x z‖ :=
        (norm_sub_le _ _).trans (by rw [norm_neg])
    _ ≤ C * ‖z‖ ^ β * ‖z‖ + C * ‖z‖ ^ β * ‖z‖ := add_le_add h1 h2
    _ = 2 * C * ‖z‖ ^ (β + 1) := by
        rw [Real.rpow_add_one' (norm_nonneg z) (by linarith)]
        ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Case `s ≥ 1/2`, far bound (mean value theorem in `x`):
`|(f(x) - f(x + z)) - (f(y) - f(y + z))| ≤ C |z|^β |x - y|`. -/
lemma diff_diff_le_of_fderiv {β C : ℝ} {f : V → ℂ} (hdiff : Differentiable ℝ f)
    (hC : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ β) (x y z : V) :
    ‖(f x - f (x + z)) - (f y - f (y + z))‖ ≤ C * ‖z‖ ^ β * ‖x - y‖ := by
  have hderiv : ∀ u : V, HasFDerivAt (fun u => f u - f (u + z))
      (fderiv ℝ f u - fderiv ℝ f (u + z)) u := fun u =>
    (hdiff u).hasFDerivAt.sub ((hasFDerivAt_comp_add_right z).2 (hdiff (u + z)).hasFDerivAt)
  have hbound : ∀ u ∈ (univ : Set V), ‖fderiv ℝ f u - fderiv ℝ f (u + z)‖ ≤ C * ‖z‖ ^ β := by
    intro u _
    calc ‖fderiv ℝ f u - fderiv ℝ f (u + z)‖ ≤ C * ‖u - (u + z)‖ ^ β := hC _ _
      _ = C * ‖z‖ ^ β := by rw [sub_add_cancel_left, norm_neg]
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (hderiv u).hasFDerivWithinAt) hbound (mem_univ y) (mem_univ x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Case `s ≥ 1/2`, far bound for second differences:
`|D_x(z) - D_y(z)| ≤ 2 C |z|^β |x - y|`. -/
lemma second_diff_sub_le_of_fderiv {β C : ℝ} {f : V → ℂ} (hdiff : Differentiable ℝ f)
    (hC : ∀ x y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ β) (x y z : V) :
    ‖(2 * f x - f (x + z) - f (x - z)) - (2 * f y - f (y + z) - f (y - z))‖ ≤
      2 * C * ‖z‖ ^ β * ‖x - y‖ := by
  have h1 := diff_diff_le_of_fderiv hdiff hC x y z
  have h2 := diff_diff_le_of_fderiv hdiff hC x y (-z)
  simp only [norm_neg, ← sub_eq_add_neg] at h2
  calc ‖(2 * f x - f (x + z) - f (x - z)) - (2 * f y - f (y + z) - f (y - z))‖
      = ‖((f x - f (x + z)) - (f y - f (y + z))) + ((f x - f (x - z)) - (f y - f (y - z)))‖ := by
        congr 1
        ring
    _ ≤ ‖(f x - f (x + z)) - (f y - f (y + z))‖ + ‖(f x - f (x - z)) - (f y - f (y - z))‖ :=
        norm_add_le _ _
    _ ≤ C * ‖z‖ ^ β * ‖x - y‖ + C * ‖z‖ ^ β * ‖x - y‖ := add_le_add h1 h2
    _ = 2 * C * ‖z‖ ^ β * ‖x - y‖ := by ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Case `s < 1/2`: bounds for the second differences of a `γ`-Hölder function. -/
lemma second_diff_le_of_holder {γ C : ℝ} {f : V → ℂ}
    (hC : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ γ) :
    (∀ x z, ‖2 * f x - f (x + z) - f (x - z)‖ ≤ 2 * C * ‖z‖ ^ γ) ∧
    ∀ x y z, ‖(2 * f x - f (x + z) - f (x - z)) - (2 * f y - f (y + z) - f (y - z))‖ ≤
      4 * C * ‖x - y‖ ^ γ := by
  refine ⟨fun x z => ?_, fun x y z => ?_⟩
  · calc ‖2 * f x - f (x + z) - f (x - z)‖ = ‖(f x - f (x + z)) + (f x - f (x - z))‖ := by
          congr 1
          ring
      _ ≤ ‖f x - f (x + z)‖ + ‖f x - f (x - z)‖ := norm_add_le _ _
      _ ≤ C * ‖x - (x + z)‖ ^ γ + C * ‖x - (x - z)‖ ^ γ := add_le_add (hC _ _) (hC _ _)
      _ = 2 * C * ‖z‖ ^ γ := by
          rw [sub_add_cancel_left, norm_neg, sub_sub_cancel]
          ring
  · calc ‖(2 * f x - f (x + z) - f (x - z)) - (2 * f y - f (y + z) - f (y - z))‖
        = ‖(f x - f y) + (f x - f y) - (f (x + z) - f (y + z)) - (f (x - z) - f (y - z))‖ := by
          congr 1
          ring
      _ ≤ ‖(f x - f y) + (f x - f y) - (f (x + z) - f (y + z))‖ + ‖f (x - z) - f (y - z)‖ :=
          norm_sub_le _ _
      _ ≤ ‖(f x - f y) + (f x - f y)‖ + ‖f (x + z) - f (y + z)‖ + ‖f (x - z) - f (y - z)‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖f x - f y‖ + ‖f x - f y‖ + ‖f (x + z) - f (y + z)‖ + ‖f (x - z) - f (y - z)‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ C * ‖x - y‖ ^ γ + C * ‖x - y‖ ^ γ + C * ‖(x + z) - (y + z)‖ ^ γ +
            C * ‖(x - z) - (y - z)‖ ^ γ :=
          add_le_add (add_le_add (add_le_add (hC _ _) (hC _ _)) (hC _ _)) (hC _ _)
      _ = 4 * C * ‖x - y‖ ^ γ := by
          rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
          ring

/-- The core of (2.6). Let `f` be continuous and bounded, with second differences
`|D_x(z)| ≤ 2 C |z|^{2s+σ}` and `|D_x(z) - D_y(z)| ≤ A |x - y|^{σ-a} |z|^{a+2s}` for
`|z| > |x - y|`, where `a < 0`. Then the truncated integrals converge absolutely, the principal
value exists at every point, and `(-Δ)^s f` is `σ`-Hölder with an explicit constant. -/
lemma core [Nontrivial V] {s σ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 < σ) {f : V → ℂ}
    (hcont : Continuous f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) {C : ℝ} (hC0 : 0 ≤ C)
    (hnear : ∀ x z, ‖2 * f x - f (x + z) - f (x - z)‖ ≤ 2 * C * ‖z‖ ^ (2 * s + σ))
    {a A : ℝ} (ha : a < 0)
    (hfar : ∀ x y z, ‖x - y‖ < ‖z‖ →
      ‖(2 * f x - f (x + z) - f (x - z)) - (2 * f y - f (y + z) - f (y - z))‖ ≤
        A * ‖x - y‖ ^ (σ - a) * ‖z‖ ^ (a + 2 * s)) :
    (∀ x : V, ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun w => (f x - f w) / ((‖x - w‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ))
        {w | ε < ‖x - w‖}) ∧
    (∀ x : V, HasFracLapPV s f x (fracLapPV s f x)) ∧
    ∀ x y : V, ‖fracLapPV s f x - fracLapPV s f y‖ ≤
      kernelConst (finrank ℝ V) s / 2 * ((finrank ℝ V : ℝ) * volume.real (Metric.ball (0 : V) 1)) *
        (4 * C / σ + A / (-a)) * ‖x - y‖ ^ σ := by
  have hp0 : 0 < (finrank ℝ V : ℝ) + 2 * s := by positivity
  have hfm : Measurable f := hcont.measurable
  -- the symmetrized integrand `G x z = D_x(z) / |z|^{d+2s}`
  obtain ⟨G, hG⟩ : ∃ G : V → V → ℂ, G = fun x z =>
      (2 * f x - f (x + z) - f (x - z)) / ((‖z‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hGmeas : ∀ x, Measurable (G x) := by
    intro x
    rw [hG]
    exact (by fun_prop : Measurable fun z => 2 * f x - f (x + z) - f (x - z)).div (by fun_prop)
  -- `G x` is integrable: `|G x z| ≤ 2 C |z|^{σ-d}` near `0` and `≤ 4 B |z|^{-2s-d}` away from `0`
  have hGint : ∀ x, Integrable (G x) := by
    intro x
    have h1 := (radial_near (V := V) hσ one_pos).1
    have h2 := (radial_far (V := V) (a := -(2 * s)) (by linarith) one_pos).1
    have hbd : Integrable fun z : V =>
        2 * C * (Iic (1 : ℝ)).indicator (fun t : ℝ => t ^ (σ - finrank ℝ V)) ‖z‖ +
        4 * B * (Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-(2 * s) - finrank ℝ V)) ‖z‖ :=
      (h1.const_mul _).add (h2.const_mul _)
    refine Integrable.mono' hbd (hGmeas x).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [hG]
    by_cases hz1 : ‖z‖ ≤ 1
    · rw [indicator_of_mem (show ‖z‖ ∈ Iic (1 : ℝ) from hz1),
        indicator_of_notMem (show ‖z‖ ∉ Ioi (1 : ℝ) from not_lt.2 hz1), mul_zero, add_zero]
      rcases eq_or_ne z 0 with rfl | hz
      · simp only [norm_zero, Real.zero_rpow hp0.ne', Complex.ofReal_zero, div_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
      · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
        rw [norm_div_ofReal _ (by positivity)]
        have h := div_rpow_le_of_le (p := (finrank ℝ V : ℝ) + 2 * s) hz0 (hnear x z)
        rwa [show 2 * s + σ - ((finrank ℝ V : ℝ) + 2 * s) = σ - finrank ℝ V by ring] at h
    · have hz0 : 0 < ‖z‖ := by linarith
      rw [indicator_of_notMem (show ‖z‖ ∉ Iic (1 : ℝ) from hz1),
        indicator_of_mem (show ‖z‖ ∈ Ioi (1 : ℝ) from not_le.1 hz1), mul_zero, zero_add,
        norm_div_ofReal _ (by positivity)]
      have hb : ‖2 * f x - f (x + z) - f (x - z)‖ ≤ 4 * B * ‖z‖ ^ (0 : ℝ) := by
        rw [Real.rpow_zero, mul_one]
        calc ‖2 * f x - f (x + z) - f (x - z)‖ ≤ ‖2 * f x - f (x + z)‖ + ‖f (x - z)‖ :=
              norm_sub_le _ _
          _ ≤ ‖2 * f x‖ + ‖f (x + z)‖ + ‖f (x - z)‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = 2 * ‖f x‖ + ‖f (x + z)‖ + ‖f (x - z)‖ := by rw [norm_mul, Complex.norm_two]
          _ ≤ 2 * B + B + B := add_le_add (add_le_add (by linarith [hB x]) (hB _)) (hB _)
          _ = 4 * B := by ring
      have h := div_rpow_le_of_le (p := (finrank ℝ V : ℝ) + 2 * s) hz0 hb
      rwa [show (0 : ℝ) - ((finrank ℝ V : ℝ) + 2 * s) = -(2 * s) - finrank ℝ V by ring] at h
  -- the truncated integrals in symmetrized form
  have htrunc : ∀ x ε, 0 < ε →
      IntegrableOn (fun w => (f x - f w) / ((‖x - w‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ))
        {w | ε < ‖x - w‖} ∧
      fracLapTrunc s ε f x = (∫ z, {z : V | ε < ‖z‖}.indicator (G x) z) / 2 := by
    intro x ε hε
    rw [hG]
    exact trunc_eq hs0 hcont hB x hε
  -- dominated convergence as `ε → 0⁺`
  have hlim : ∀ x, Tendsto (fun ε : ℝ => ∫ z, {z : V | ε < ‖z‖}.indicator (G x) z) (𝓝[>] 0)
      (𝓝 (∫ z, G x z)) := by
    intro x
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖G x z‖)
      (Eventually.of_forall fun ε => ((hGmeas x).indicator
        (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => ae_of_all _ fun z => norm_indicator_le_norm_self _ _)
      (hGint x).norm (ae_of_all _ fun z => ?_)
    rcases eq_or_ne z 0 with rfl | hz
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [indicator_of_notMem (show (0 : V) ∉ {z : V | ε < ‖z‖} by simpa using hε.le), hG]
      simp only [add_zero, sub_zero]
      ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 hz)] with ε hε
      rw [indicator_of_mem (show z ∈ {z : V | ε < ‖z‖} from hε.2)]
  have hconv : ∀ x, HasFracLapPV s f x
      ((kernelConst (finrank ℝ V) s : ℂ) * ((∫ z, G x z) / 2)) := by
    intro x
    refine (((hlim x).div_const 2).const_mul _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [(htrunc x ε hε).2]
  have hPV : ∀ x, fracLapPV s f x = (kernelConst (finrank ℝ V) s : ℂ) * ((∫ z, G x z) / 2) :=
    fun x => (hconv x).limUnder_eq
  refine ⟨fun x ε hε => (htrunc x ε hε).1, fun x => by rw [hPV x]; exact hconv x, fun x y => ?_⟩
  -- the Hölder estimate: split `∫ |G x z - G y z| dz` at `|z| = |x - y|`
  have hc : 0 < kernelConst (finrank ℝ V) s := kernelConst_pos _ hs0 hs1
  have e : (kernelConst (finrank ℝ V) s : ℂ) * ((∫ z, G x z) / 2) -
      (kernelConst (finrank ℝ V) s : ℂ) * ((∫ z, G y z) / 2) =
      ((kernelConst (finrank ℝ V) s / 2 : ℝ) : ℂ) * ∫ z, (G x z - G y z) := by
    rw [integral_sub (hGint x) (hGint y)]
    push_cast
    ring
  rw [hPV x, hPV y, e, norm_mul, Complex.norm_of_nonneg (by positivity)]
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, integral_zero, norm_zero, mul_zero, Real.zero_rpow hσ.ne', le_refl]
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hN := radial_near (V := V) hσ hr
  have hF := radial_far (V := V) ha hr
  have hΦ : Integrable fun z : V =>
      4 * C * (Iic ‖x - y‖).indicator (fun t : ℝ => t ^ (σ - finrank ℝ V)) ‖z‖ +
      A * ‖x - y‖ ^ (σ - a) * (Ioi ‖x - y‖).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖ :=
    (hN.1.const_mul _).add (hF.1.const_mul _)
  have hbound : ‖∫ z, (G x z - G y z)‖ ≤ ∫ z : V,
      (4 * C * (Iic ‖x - y‖).indicator (fun t : ℝ => t ^ (σ - finrank ℝ V)) ‖z‖ +
      A * ‖x - y‖ ^ (σ - a) * (Ioi ‖x - y‖).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖) := by
    refine norm_integral_le_of_norm_le hΦ (ae_of_all _ fun z => ?_)
    simp only [hG]
    rw [← sub_div]
    by_cases hz : ‖z‖ ≤ ‖x - y‖
    · rw [indicator_of_mem (show ‖z‖ ∈ Iic ‖x - y‖ from hz),
        indicator_of_notMem (show ‖z‖ ∉ Ioi ‖x - y‖ from not_lt.2 hz), mul_zero, add_zero]
      rcases eq_or_ne z 0 with rfl | hz0
      · simp only [norm_zero, Real.zero_rpow hp0.ne', Complex.ofReal_zero, div_zero]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
        rw [norm_div_ofReal _ (by positivity)]
        have h4 : ‖(2 * f x - f (x + z) - f (x - z)) - (2 * f y - f (y + z) - f (y - z))‖ ≤
            4 * C * ‖z‖ ^ (2 * s + σ) := by
          calc _ ≤ ‖2 * f x - f (x + z) - f (x - z)‖ + ‖2 * f y - f (y + z) - f (y - z)‖ :=
                norm_sub_le _ _
            _ ≤ 2 * C * ‖z‖ ^ (2 * s + σ) + 2 * C * ‖z‖ ^ (2 * s + σ) :=
                add_le_add (hnear x z) (hnear y z)
            _ = 4 * C * ‖z‖ ^ (2 * s + σ) := by ring
        have h := div_rpow_le_of_le (p := (finrank ℝ V : ℝ) + 2 * s) hzpos h4
        rwa [show 2 * s + σ - ((finrank ℝ V : ℝ) + 2 * s) = σ - finrank ℝ V by ring] at h
    · have hlt : ‖x - y‖ < ‖z‖ := not_le.1 hz
      have hzpos : 0 < ‖z‖ := hr.trans hlt
      rw [indicator_of_notMem (show ‖z‖ ∉ Iic ‖x - y‖ from hz),
        indicator_of_mem (show ‖z‖ ∈ Ioi ‖x - y‖ from hlt), mul_zero, zero_add,
        norm_div_ofReal _ (by positivity)]
      have h := div_rpow_le_of_le (p := (finrank ℝ V : ℝ) + 2 * s) hzpos (hfar x y z hlt)
      rwa [show a + 2 * s - ((finrank ℝ V : ℝ) + 2 * s) = a - finrank ℝ V by ring] at h
  have hval : ∫ z : V,
      (4 * C * (Iic ‖x - y‖).indicator (fun t : ℝ => t ^ (σ - finrank ℝ V)) ‖z‖ +
      A * ‖x - y‖ ^ (σ - a) * (Ioi ‖x - y‖).indicator (fun t : ℝ => t ^ (a - finrank ℝ V)) ‖z‖) =
      ((finrank ℝ V : ℝ) * volume.real (Metric.ball (0 : V) 1)) * (4 * C / σ + A / (-a)) *
        ‖x - y‖ ^ σ := by
    rw [integral_add (hN.1.const_mul _) (hF.1.const_mul _), integral_const_mul,
      integral_const_mul, hN.2, hF.2]
    have hpow : ‖x - y‖ ^ (σ - a) * ‖x - y‖ ^ a = ‖x - y‖ ^ σ := by
      rw [← Real.rpow_add hr, sub_add_cancel]
    rw [← hpow]
    ring
  calc kernelConst (finrank ℝ V) s / 2 * ‖∫ z, (G x z - G y z)‖
      ≤ kernelConst (finrank ℝ V) s / 2 * ∫ z : V,
        (4 * C * (Iic ‖x - y‖).indicator (fun t : ℝ => t ^ (σ - finrank ℝ V)) ‖z‖ +
        A * ‖x - y‖ ^ (σ - a) * (Ioi ‖x - y‖).indicator (fun t : ℝ => t ^ (a - finrank ℝ V))
          ‖z‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
        rw [hval]
        ring

end Silvestre

/-- **(2.6)** ([Silvestre 2007, Propositions 2.5 and 2.6]). Let `0 < s < 1` and `σ > 0` with
`2s + σ < 1` (if `s < 1/2`) or `2s - 1 + σ < 1` (if `s ≥ 1/2`). There is `K`, depending only on
`d`, `s` and `σ`, such that for every `f ∈ X_{s,σ}(ℝ^d)` with `[f]_{C_{s,σ}} ≤ C`: the truncated
integrals in (2.4) converge absolutely, the principal value `(-Δ)^s f(x)` exists at every `x`, and
`|(-Δ)^s f(x) - (-Δ)^s f(y)| ≤ K C |x - y|^σ`. -/
theorem eq_2_6 [Nontrivial V] {s σ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 < σ)
    (hσs : if s < 1 / 2 then 2 * s + σ < 1 else 2 * s - 1 + σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ f ∈ xsigmaSpace (V := V) s σ, ∀ C : ℝ, CsigmaSeminormLE s σ C f →
      (∀ x : V, ∀ ε : ℝ, 0 < ε →
        IntegrableOn (fun w => (f x - f w) / ((‖x - w‖ ^ ((finrank ℝ V : ℝ) + 2 * s) : ℝ) : ℂ))
          {w | ε < ‖x - w‖}) ∧
      (∀ x : V, HasFracLapPV s f x (fracLapPV s f x)) ∧
      ∀ x y : V, ‖fracLapPV s f x - fracLapPV s f y‖ ≤ K * C * ‖x - y‖ ^ σ := by
  -- `K = c_{d,s} / 2 · d |B_1| · (4/σ + 2/s + 2/(1-σ))` works in both cases
  have hσ1 : σ < 1 := by
    by_cases hs : s < 1 / 2
    · rw [ite_eq_left hs] at hσs
      linarith
    · rw [ite_eq_right hs] at hσs
      push Not at hs
      linarith
  have hc := kernelConst_pos (finrank ℝ V) hs0 hs1
  have hM := Silvestre.radial_const_pos (V := V)
  have h1σ : 0 < 1 - σ := by linarith
  have hK0 : 0 ≤ kernelConst (finrank ℝ V) s / 2 *
      ((finrank ℝ V : ℝ) * volume.real (Metric.ball (0 : V) 1)) := by positivity
  refine ⟨kernelConst (finrank ℝ V) s / 2 *
      ((finrank ℝ V : ℝ) * volume.real (Metric.ball (0 : V) 1)) *
      (4 / σ + 2 / s + 2 / (1 - σ)), by positivity, ?_⟩
  intro f hf C hC
  obtain ⟨-, hfC⟩ := hf
  by_cases hs : s < 1 / 2
  · -- `0 < s < 1/2`: `f` is bounded and `(2s+σ)`-Hölder
    rw [csigmaSpace, ite_eq_left hs] at hfC
    rw [CsigmaSeminormLE, ite_eq_left hs] at hC
    obtain ⟨hcont, ⟨B, hB⟩, -⟩ := hfC
    have hC0 : 0 ≤ C := Silvestre.nonneg_of_forall_le fun x y => ⟨norm_nonneg _, hC x y⟩
    obtain ⟨hnear, hfar⟩ := Silvestre.second_diff_le_of_holder hC
    obtain ⟨h1, h2, h3⟩ := Silvestre.core hs0 hs1 hσ hcont hB hC0 hnear
      (a := -(2 * s)) (A := 4 * C) (by linarith) (fun x y z _ => by
        rw [show σ - -(2 * s) = 2 * s + σ by ring, show -(2 * s) + 2 * s = (0 : ℝ) by ring,
          Real.rpow_zero, mul_one]
        exact hfar x y z)
    refine ⟨h1, h2, fun x y => (h3 x y).trans ?_⟩
    have key : 4 * C / σ + 4 * C / -(-(2 * s)) ≤ (4 / σ + 2 / s + 2 / (1 - σ)) * C := by
      have h0 : 0 ≤ 2 * C / (1 - σ) := by positivity
      have e : (4 / σ + 2 / s + 2 / (1 - σ)) * C =
          4 * C / σ + 4 * C / -(-(2 * s)) + 2 * C / (1 - σ) := by
        rw [neg_neg]
        ring
      linarith
    calc _ ≤ kernelConst (finrank ℝ V) s / 2 *
          ((finrank ℝ V : ℝ) * volume.real (Metric.ball (0 : V) 1)) *
          ((4 / σ + 2 / s + 2 / (1 - σ)) * C) * ‖x - y‖ ^ σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key hK0)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by ring
  · -- `1/2 ≤ s < 1`: `f` is `C¹`, `f` is bounded, and `Df` is `(2s-1+σ)`-Hölder
    rw [csigmaSpace, ite_eq_right hs] at hfC
    rw [CsigmaSeminormLE, ite_eq_right hs] at hC
    push Not at hs
    obtain ⟨hcd, ⟨B, hB⟩, -⟩ := hfC
    have hdiff : Differentiable ℝ f := hcd.differentiable one_ne_zero
    have hβ : 0 ≤ 2 * s - 1 + σ := by linarith
    have hC0 : 0 ≤ C := Silvestre.nonneg_of_forall_le fun x y => ⟨norm_nonneg _, hC x y⟩
    have hnear : ∀ x z, ‖2 * f x - f (x + z) - f (x - z)‖ ≤ 2 * C * ‖z‖ ^ (2 * s + σ) := by
      intro x z
      have h := Silvestre.second_diff_le_of_fderiv hβ hC0 hdiff hC x z
      rwa [show 2 * s - 1 + σ + 1 = 2 * s + σ by ring] at h
    obtain ⟨h1, h2, h3⟩ := Silvestre.core hs0 hs1 hσ hdiff.continuous (fun x => (hB x).1) hC0
      hnear (a := σ - 1) (A := 2 * C) (by linarith) (fun x y z _ => by
        rw [show σ - (σ - 1) = (1 : ℝ) by ring, Real.rpow_one,
          show σ - 1 + 2 * s = 2 * s - 1 + σ by ring]
        calc _ ≤ 2 * C * ‖z‖ ^ (2 * s - 1 + σ) * ‖x - y‖ :=
              Silvestre.second_diff_sub_le_of_fderiv hdiff hC x y z
          _ = _ := by ring)
    refine ⟨h1, h2, fun x y => (h3 x y).trans ?_⟩
    have key : 4 * C / σ + 2 * C / -(σ - 1) ≤ (4 / σ + 2 / s + 2 / (1 - σ)) * C := by
      have h0 : 0 ≤ 2 * C / s := by positivity
      have e : (4 / σ + 2 / s + 2 / (1 - σ)) * C =
          4 * C / σ + 2 * C / -(σ - 1) + 2 * C / s := by
        rw [neg_sub]
        ring
      linarith
    calc _ ≤ kernelConst (finrank ℝ V) s / 2 *
          ((finrank ℝ V : ℝ) * volume.real (Metric.ball (0 : V) 1)) *
          ((4 / σ + 2 / s + 2 / (1 - σ)) * C) * ‖x - y‖ ^ σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key hK0)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by ring

end FLUP
