import FractionalLaplacianUP.Sec5.DeBranges.Defs
import FractionalLaplacianUP.AppA.Phase

/-!
# The Blaschke products `Θ_ℓ` of the proof of Theorem 1.4

The zeros are those of Appendix A, `zₙ = ±xₙ + i yₙ` (A.1). This file proves the facts about
`Θ_ℓ = B^ℓ` (5.13) that the paper uses besides the cited results:

* the zeros lie in `ℂ₊`, accumulate only at infinity, and satisfy the Blaschke condition (5.12) and
  condition (5.17) at every real point and for every order;
* `Θ_ℓ` is a meromorphic inner function ([deB, Problem 23] in the paper; proved here);
* on the real line, `Θ_ℓ(x) = e^{2iφ_{α,ℓ}(x)}`, where `φ_{α,ℓ} = ℓ ∫₀ˣ S` is the phase of Appendix A
  ((5.15), proved here as suggested by the footnote of the paper: on `ℝ` each factor is
  `exp(2i(arctan((x - p)/q) + arctan(p/q)))`, whose angle is the integral of its logarithmic
  derivative `2 P_q(x - p)`, and the angles sum to `2 ∫₀ˣ S`);
* every derivative of `Θ_ℓ` on the real line grows at most polynomially.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ComplexConjugate Real

noncomputable section

namespace FLUP

namespace DeBranges

/-- The zeros `±xₙ + i yₙ` of Appendix A (A.1), enumerated as `z_{2n} = x_{n+1} + i y_{n+1}` and
`z_{2n+1} = -x_{n+1} + i y_{n+1}`. -/
def zerosA (α : ℝ) (n : ℕ) : ℂ :=
  (if Even n then (xA α (n / 2 + 1) : ℂ) else -(xA α (n / 2 + 1) : ℂ)) + (yA α (n / 2 + 1) : ℂ) * I

/-- `Θ_ℓ = B^ℓ` (5.13), where `B` is the Blaschke product with the zeros of Appendix A. -/
def thetaA (α : ℝ) (ℓ : ℕ) (z : ℂ) : ℂ := blaschkeProduct (zerosA α) z ^ ℓ

variable {α : ℝ}

namespace Blaschke

open scoped ContDiff

/-! ### The zeros -/

/-- The imaginary part of `zₙ` is `y_{⌊n/2⌋+1}`. -/
lemma zerosA_im_eq (n : ℕ) : (zerosA α n).im = yA α (n / 2 + 1) := by
  unfold zerosA; split_ifs <;> simp

/-- The absolute value of the real part of `zₙ` is `x_{⌊n/2⌋+1}`. -/
lemma abs_zerosA_re (n : ℕ) : |(zerosA α n).re| = xA α (n / 2 + 1) := by
  have hx : 0 < xA α (n / 2 + 1) := AppA.xA_pos (n / 2)
  unfold zerosA; split_ifs <;> simp [abs_of_pos hx]

/-- The zeros of even index are the zeros `xₘ + i yₘ` of Appendix A. -/
lemma zerosA_two_mul (m : ℕ) : zerosA α (2 * m) = AppA.zA α m := by
  have h1 : Even (2 * m) := even_two_mul m
  have h2 : 2 * m / 2 = m := by omega
  apply Complex.ext <;> simp [zerosA, AppA.zA, h1, h2]

/-- The zeros of odd index are the zeros `-xₘ + i yₘ` of Appendix A. -/
lemma zerosA_two_mul_add_one (m : ℕ) : zerosA α (2 * m + 1) = AppA.zA' α m := by
  have h1 : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
  have h2 : (2 * m + 1) / 2 = m := by omega
  apply Complex.ext <;> simp [zerosA, AppA.zA', h1, h2]

/-- Every zero lies in the upper half-plane. -/
lemma zerosA_im_pos (n : ℕ) : 0 < (zerosA α n).im := by
  rw [zerosA_im_eq]; exact AppA.yA_pos (n / 2)

/-- No zero vanishes. -/
lemma zerosA_ne_zero (n : ℕ) : zerosA α n ≠ 0 := by
  intro h
  have h1 := zerosA_im_pos (α := α) n
  rw [h, Complex.zero_im] at h1
  exact lt_irrefl _ h1

/-- No point of the closed upper half-plane is the reflection `conj zₙ` of a zero. -/
lemma ne_conj_zerosA {w : ℂ} (hw : 0 ≤ w.im) (n : ℕ) : w ≠ conj (zerosA α n) := by
  intro h
  have h1 := zerosA_im_pos (α := α) n
  rw [h, Complex.conj_im] at hw
  linarith

/-- The zeros tend to infinity, since `|zₙ| ≥ x_{⌊n/2⌋+1}`. -/
lemma tendsto_norm_zerosA (hα0 : 0 < α) : Tendsto (fun n => ‖zerosA α n‖) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => n / 2 + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have h2 : Tendsto (fun n : ℕ => xA α (n / 2 + 1)) atTop atTop :=
    (tendsto_rpow_atTop hα0).comp (tendsto_natCast_atTop_atTop.comp h1)
  refine tendsto_atTop_mono (fun n => ?_) h2
  rw [← abs_zerosA_re]
  exact Complex.abs_re_le_norm _

/-- `|zₙ|² = x² + y²` with `x = x_{⌊n/2⌋+1}` and `y = y_{⌊n/2⌋+1}`. -/
lemma norm_sq_zerosA (n : ℕ) :
    ‖zerosA α n‖ ^ 2 = xA α (n / 2 + 1) ^ 2 + yA α (n / 2 + 1) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← abs_zerosA_re, ← zerosA_im_eq, sq_abs]
  ring

/-- If `g` is summable, then so is `n ↦ g ⌊n/2⌋`. -/
lemma summable_comp_div_two {g : ℕ → ℝ} (hg : Summable g) : Summable (fun n => g (n / 2)) := by
  have he : ∀ k, 2 * k / 2 = k := fun k => by omega
  have ho : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  apply Summable.even_add_odd
  · simpa only [he] using hg
  · simpa only [ho] using hg

/-- The Blaschke condition (5.12), deduced from Proposition A.1. -/
lemma summable_blaschke_zerosA (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (fun n => (zerosA α n).im / ‖zerosA α n‖ ^ 2) :=
  (summable_comp_div_two (proposition_A_1_blaschke hα0 hα1)).congr fun n => by
    rw [zerosA_im_eq, norm_sq_zerosA]

/-- `|x₀ - z|^{2k+2} = ((x₀ - Re z)² + (Im z)²)^{k+1}`. -/
lemma norm_ofReal_sub_pow (x₀ : ℝ) (z : ℂ) (k : ℕ) :
    ‖(x₀ : ℂ) - z‖ ^ (2 * k + 2) = ((x₀ - z.re) ^ 2 + z.im ^ 2) ^ (k + 1) := by
  rw [← AppA.norm_ofReal_sub_sq, ← pow_mul, mul_add, mul_one]

/-- Condition (5.17), deduced from Proposition A.1. -/
lemma summable_derivCond_zerosA (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (x₀ : ℝ) :
    Summable (fun n => (zerosA α n).im / ‖(x₀ : ℂ) - zerosA α n‖ ^ (2 * k + 2)) := by
  have hS := proposition_A_1_5_17 hα0 hα1 k x₀
  have h0 : ∀ m : ℕ,
      0 ≤ yA α (m + 1) / ((x₀ - xA α (m + 1)) ^ 2 + yA α (m + 1) ^ 2) ^ (k + 1) :=
    fun m => div_nonneg (AppA.yA_pos m).le (by positivity)
  have h0' : ∀ m : ℕ,
      0 ≤ yA α (m + 1) / ((x₀ + xA α (m + 1)) ^ 2 + yA α (m + 1) ^ 2) ^ (k + 1) :=
    fun m => div_nonneg (AppA.yA_pos m).le (by positivity)
  apply Summable.even_add_odd
  · refine (Summable.of_nonneg_of_le h0 (fun m => le_add_of_nonneg_right (h0' m)) hS).congr
      fun m => ?_
    rw [zerosA_two_mul, norm_ofReal_sub_pow]
    simp [AppA.zA]
  · refine (Summable.of_nonneg_of_le h0' (fun m => le_add_of_nonneg_left (h0 m)) hS).congr
      fun m => ?_
    rw [zerosA_two_mul_add_one, norm_ofReal_sub_pow]
    simp [AppA.zA']

/-! ### Blaschke factors -/

/-- `|b_a(z)| = |a - z| / |conj a - z|`. -/
lemma norm_blaschkeFactor {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    ‖blaschkeFactor a z‖ = ‖a - z‖ / ‖conj a - z‖ := by
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  rw [blaschkeFactor, one_sub_div ha, one_sub_div hca, norm_div, norm_div, norm_div,
    Complex.norm_conj]
  exact div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr ha) _ _

/-- If `Im a ≥ 0` and `Im z ≥ 0`, then `z` is at least as close to `a` as to `conj a`. -/
lemma norm_sub_le_norm_conj_sub {a z : ℂ} (ha : 0 ≤ a.im) (hz : 0 ≤ z.im) :
    ‖a - z‖ ≤ ‖conj a - z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg ha hz]

/-- A Blaschke factor with its zero in `ℂ₊` is bounded by `1` in the closed upper half-plane. -/
lemma norm_blaschkeFactor_le_one {a z : ℂ} (ha : 0 < a.im) (hz : 0 ≤ z.im) :
    ‖blaschkeFactor a z‖ ≤ 1 := by
  have ha0 : a ≠ 0 := fun h => by rw [h, Complex.zero_im] at ha; exact lt_irrefl _ ha
  rw [norm_blaschkeFactor ha0]
  exact div_le_one_of_le₀ (norm_sub_le_norm_conj_sub ha.le hz) (norm_nonneg _)

/-- `b_a(z) - 1 = z (a - conj a) / (a (conj a - z))`. -/
lemma blaschkeFactor_sub_one {a z : ℂ} (ha : a ≠ 0) (hz : conj a - z ≠ 0) :
    blaschkeFactor a z - 1 = z * (a - conj a) / (a * (conj a - z)) := by
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  rw [blaschkeFactor, one_sub_div ha, one_sub_div hca]
  field_simp
  ring

/-- If `|z| ≤ R` and `|a| ≥ 2R`, then `|b_a(z) - 1| ≤ 4R Im a / |a|²`. -/
lemma norm_blaschkeFactor_sub_one_le {a z : ℂ} {R : ℝ} (ha : 0 < a.im) (hz : ‖z‖ ≤ R)
    (hR : 2 * R ≤ ‖a‖) : ‖blaschkeFactor a z - 1‖ ≤ 4 * R * (a.im / ‖a‖ ^ 2) := by
  have ha0 : a ≠ 0 := fun h => by rw [h, Complex.zero_im] at ha; exact lt_irrefl _ ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hd : ‖a‖ / 2 ≤ ‖conj a - z‖ := by
    have h := norm_sub_norm_le (conj a) z
    rw [Complex.norm_conj] at h
    linarith
  have hd0 : 0 < ‖conj a - z‖ := lt_of_lt_of_le (by positivity) hd
  have h2 : ‖a - conj a‖ = 2 * a.im := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hz
  rw [blaschkeFactor_sub_one ha0 (norm_pos_iff.mp hd0), norm_div, norm_mul, norm_mul, h2]
  calc ‖z‖ * (2 * a.im) / (‖a‖ * ‖conj a - z‖) ≤ R * (2 * a.im) / (‖a‖ * (‖a‖ / 2)) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hz (by linarith))
          (by positivity)
        exact mul_le_mul_of_nonneg_left hd hna.le
    _ = 4 * R * (a.im / ‖a‖ ^ 2) := by field_simp; ring

/-- A Blaschke factor is analytic away from its pole `conj a`. -/
lemma analyticAt_blaschkeFactor {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ conj a) :
    AnalyticAt ℂ (blaschkeFactor a) w := by
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  have hden : 1 - w / conj a ≠ 0 := by
    rw [one_sub_div hca]; exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hw)) hca
  show AnalyticAt ℂ (fun z => (1 - z / a) / (1 - z / conj a)) w
  fun_prop (disch := exact hden)

/-- A Blaschke factor is meromorphic at every point. -/
lemma meromorphicAt_blaschkeFactor (a w : ℂ) : MeromorphicAt (blaschkeFactor a) w := by
  show MeromorphicAt (fun z => (1 - z / a) / (1 - z / conj a)) w
  fun_prop

/-! ### The Blaschke product -/

/-- Near any point `w`, the Blaschke product is a finite product of Blaschke factors times a
function holomorphic near `w`. -/
lemma blaschkeProduct_local (hα0 : 0 < α) (hα1 : α < 1) (w : ℂ) :
    ∃ N : ℕ, ∃ T : ℂ → ℂ, AnalyticAt ℂ T w ∧ blaschkeProduct (zerosA α) =ᶠ[𝓝 w]
      fun z => (∏ n ∈ Finset.range N, blaschkeFactor (zerosA α n) z) * T z := by
  set R : ℝ := ‖w‖ + 1 with hRdef
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_norm_zerosA hα0).eventually_ge_atTop (2 * R))
  have hK : ∀ z ∈ Metric.ball w 1, ‖z‖ ≤ R := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have := norm_sub_norm_le z w
    linarith
  have hfac : ∀ n, ∀ z ∈ Metric.ball w 1, z ≠ conj (zerosA α (n + N)) := by
    intro n z hz h
    have h1 := hK z hz
    have h2 := hN (n + N) (Nat.le_add_left N n)
    rw [h, Complex.norm_conj] at h1
    have : 0 ≤ ‖w‖ := norm_nonneg w
    linarith
  have hdiff : ∀ n, DifferentiableOn ℂ (blaschkeFactor (zerosA α (n + N))) (Metric.ball w 1) :=
    fun n z hz => (analyticAt_blaschkeFactor (zerosA_ne_zero _)
      (hfac n z hz)).differentiableAt.differentiableWithinAt
  have hu : Summable (fun n => 4 * R * ((zerosA α (n + N)).im / ‖zerosA α (n + N)‖ ^ 2)) :=
    ((summable_nat_add_iff N).mpr (summable_blaschke_zerosA hα0 hα1)).mul_left _
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n z => blaschkeFactor (zerosA α (n + N)) z - 1) Metric.isOpen_ball hu
    (Eventually.of_forall fun n z hz =>
      norm_blaschkeFactor_sub_one_le (zerosA_im_pos _) (hK z hz)
        (hN (n + N) (Nat.le_add_left N n)))
    (fun n => ((hdiff n).sub_const 1).continuousOn)
  simp only [add_sub_cancel] at hprod
  have hT : DifferentiableOn ℂ (fun z => ∏' i, blaschkeFactor (zerosA α (i + N)) z)
      (Metric.ball w 1) :=
    hprod.differentiableOn (Eventually.of_forall fun s =>
      DifferentiableOn.fun_finsetProd fun i _ => hdiff i) Metric.isOpen_ball
  have hball : Metric.ball w 1 ∈ 𝓝 w :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)
  refine ⟨N, fun z => ∏' i, blaschkeFactor (zerosA α (i + N)) z, hT.analyticAt hball, ?_⟩
  filter_upwards [hball] with z hz
  exact (HasProd.prod_range_mul (f := fun n => blaschkeFactor (zerosA α n) z)
    (hprod.hasProd hz)).tprod_eq

/-- The Blaschke product is meromorphic in `ℂ`. -/
lemma meromorphicAt_blaschkeProduct (hα0 : 0 < α) (hα1 : α < 1) (w : ℂ) :
    MeromorphicAt (blaschkeProduct (zerosA α)) w := by
  obtain ⟨N, T, hT, hEq⟩ := blaschkeProduct_local hα0 hα1 w
  have hF : MeromorphicAt
      (fun z => (∏ n ∈ Finset.range N, blaschkeFactor (zerosA α n) z) * T z) w :=
    (MeromorphicAt.fun_prod fun n _ => meromorphicAt_blaschkeFactor _ w).fun_mul
      hT.meromorphicAt
  exact hF.congr (hEq.symm.filter_mono nhdsWithin_le_nhds)

/-- The Blaschke product is analytic at every point of the closed upper half-plane. -/
lemma analyticAt_blaschkeProduct (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ} (hw : 0 ≤ w.im) :
    AnalyticAt ℂ (blaschkeProduct (zerosA α)) w := by
  obtain ⟨N, T, hT, hEq⟩ := blaschkeProduct_local hα0 hα1 w
  have hF : AnalyticAt ℂ
      (fun z => (∏ n ∈ Finset.range N, blaschkeFactor (zerosA α n) z) * T z) w :=
    (Finset.analyticAt_fun_prod _ fun n _ =>
      analyticAt_blaschkeFactor (zerosA_ne_zero n) (ne_conj_zerosA hw n)).fun_mul hT
  exact hF.congr hEq.symm

/-- A product of complex numbers of modulus at most `1` has modulus at most `1` (when the
product does not converge, `∏'` is `1` by convention). -/
lemma norm_tprod_le_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) : ‖∏' n, f n‖ ≤ 1 := by
  by_cases h : Multipliable f
  · refine le_of_tendsto' ((continuous_norm.tendsto _).comp h.hasProd) fun s => ?_
    simp only [Function.comp_apply, norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hf i
  · rw [tprod_eq_one_of_not_multipliable h, norm_one]

/-- The Blaschke product is bounded by `1` in the closed upper half-plane. -/
lemma norm_blaschkeProduct_le_one {z : ℂ} (hz : 0 ≤ z.im) :
    ‖blaschkeProduct (zerosA α) z‖ ≤ 1 :=
  norm_tprod_le_one fun n => norm_blaschkeFactor_le_one (zerosA_im_pos n) hz


/-! ### The Blaschke product on the real line -/

/-- `exp (2 i arctan u) = (1 + i u) / (1 - i u)`. -/
lemma exp_two_arctan (u : ℝ) :
    exp (2 * (Real.arctan u : ℂ) * I) = (1 + u * I) / (1 - u * I) := by
  set A := Real.arctan u with hA
  have hc : 0 < Real.cos A := Real.cos_arctan_pos u
  have hs : Real.sin A = u * Real.cos A := by
    have h := Real.tan_arctan u
    rw [← hA, Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h
    exact h
  have hs' : (Real.sin A : ℂ) = u * Real.cos A := by exact_mod_cast hs
  have h1 : (1 : ℂ) - u * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (Real.cos A : ℂ) + -(Real.sin A : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.neg_im, Complex.zero_re, mul_zero, zero_mul,
      sub_zero, neg_zero, add_zero] at this
    linarith
  have hexp : exp (2 * (A : ℂ) * I) = exp (A * I) / exp (-A * I) := by
    rw [← Complex.exp_sub]; ring_nf
  rw [hexp, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, div_eq_div_iff h2 h1]
  linear_combination (2 * I) * hs'

/-- On the real line, a Blaschke factor is `exp (i θ)` with an explicit real angle `θ`. -/
lemma blaschkeFactor_ofReal {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    blaschkeFactor a x =
      exp (2 * ((Real.arctan ((x - a.re) / a.im) + Real.arctan (a.re / a.im) : ℝ) : ℂ) * I) := by
  have ha0 : a ≠ 0 := fun h => by rw [h, Complex.zero_im] at ha; exact lt_irrefl _ ha
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha0
  set p := a.re with hp
  set q := a.im with hq
  set u := (x - p) / q with hu
  set v := p / q with hv
  have hq0 : q ≠ 0 := ha.ne'
  have hqu : (q : ℂ) * u = x - p := by
    have : q * u = x - p := by rw [hu]; field_simp
    exact_mod_cast this
  have hqv : (q : ℂ) * v = p := by
    have : q * v = p := by rw [hv]; field_simp
    exact_mod_cast this
  have ha' : a = p + q * I := (Complex.re_add_im a).symm
  have hca' : conj a = p - q * I := by
    rw [ha']; simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hc : (q : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hq0) Complex.I_ne_zero
  have hc' : -((q : ℂ) * I) ≠ 0 := neg_ne_zero.mpr hc
  have e1 : a - x = (q * I) * (1 + u * I) := by
    rw [ha']; linear_combination hqu - ((q : ℂ) * u) * Complex.I_sq
  have e2 : a = (q * I) * (1 - v * I) := by
    rw [ha']; linear_combination ((q : ℂ) * v) * Complex.I_sq - hqv
  have e3 : conj a - x = -((q : ℂ) * I) * (1 - u * I) := by
    rw [hca']; linear_combination hqu - ((q : ℂ) * u) * Complex.I_sq
  have e4 : conj a = -((q : ℂ) * I) * (1 + v * I) := by
    rw [hca']; linear_combination ((q : ℂ) * v) * Complex.I_sq - hqv
  have hu1 : (1 : ℂ) + u * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hu2 : (1 : ℂ) - u * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hv1 : (1 : ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hv2 : (1 : ℂ) - v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hexp : exp (2 * ((Real.arctan u + Real.arctan v : ℝ) : ℂ) * I) =
      exp (2 * (Real.arctan u : ℂ) * I) * exp (2 * (Real.arctan v : ℂ) * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [hexp, exp_two_arctan, exp_two_arctan, blaschkeFactor, one_sub_div ha0, one_sub_div hca,
    e1, e3, e4]
  nth_rewrite 1 [e2]
  rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc']
  field_simp

/-- For `q > 0`, the Poisson kernel `t ↦ P_q(t - p)` is continuous. -/
lemma continuous_poissonKernel {q : ℝ} (hq : 0 < q) (p : ℝ) :
    Continuous (fun t => poissonKernel q (t - p)) := by
  have h : ∀ t : ℝ, (t - p) ^ 2 + q ^ 2 ≠ 0 := fun t => by positivity
  show Continuous (fun t => q / ((t - p) ^ 2 + q ^ 2))
  exact continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const) h

/-- `∫₀ˣ P_q(t - p) dt = arctan((x - p)/q) + arctan(p/q)` for `q > 0`. -/
lemma integral_poissonKernel {q : ℝ} (hq : 0 < q) (p x : ℝ) :
    ∫ t in (0 : ℝ)..x, poissonKernel q (t - p) =
      Real.arctan ((x - p) / q) + Real.arctan (p / q) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun t => Real.arctan ((t - p) / q)) (poissonKernel q (t - p)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t - p) / q) (1 / q) t :=
      ((hasDerivAt_id' t).sub_const p).div_const q
    convert h1.arctan using 1
    have : 0 < (t - p) ^ 2 + q ^ 2 := by positivity
    unfold poissonKernel
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_poissonKernel hq p).intervalIntegrable _ _)]
  simp only [zero_sub, neg_div, Real.arctan_neg, sub_neg_eq_add]

/-- The density `S` is the sum of the Poisson kernels of all zeros. -/
lemma hasSum_poissonKernel (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    HasSum (fun n => poissonKernel (zerosA α n).im (t - (zerosA α n).re)) (phaseDensity α t) := by
  have he : ∀ m, poissonKernel (zerosA α (2 * m)).im (t - (zerosA α (2 * m)).re) =
      poissonKernel (yA α (m + 1)) (t - xA α (m + 1)) := fun m => by
    rw [zerosA_two_mul]; rfl
  have ho : ∀ m, poissonKernel (zerosA α (2 * m + 1)).im (t - (zerosA α (2 * m + 1)).re) =
      poissonKernel (yA α (m + 1)) (t + xA α (m + 1)) := fun m => by
    rw [zerosA_two_mul_add_one]; simp only [AppA.zA', sub_neg_eq_add]
  have hs := AppA.summable_phaseDensity hα0 hα1 t
  have h1 : ∀ m, 0 ≤ poissonKernel (yA α (m + 1)) (t - xA α (m + 1)) :=
    fun m => AppA.poissonKernel_nonneg (AppA.yA_pos m).le _
  have h2 : ∀ m, 0 ≤ poissonKernel (yA α (m + 1)) (t + xA α (m + 1)) :=
    fun m => AppA.poissonKernel_nonneg (AppA.yA_pos m).le _
  have hs1 := Summable.of_nonneg_of_le h1 (fun m => le_add_of_nonneg_right (h2 m)) hs
  have hs2 := Summable.of_nonneg_of_le h2 (fun m => le_add_of_nonneg_left (h1 m)) hs
  have hse : HasSum (fun k => poissonKernel (zerosA α (2 * k)).im (t - (zerosA α (2 * k)).re))
      (∑' m, poissonKernel (yA α (m + 1)) (t - xA α (m + 1))) := by
    simp only [he]; exact hs1.hasSum
  have hso : HasSum
      (fun k => poissonKernel (zerosA α (2 * k + 1)).im (t - (zerosA α (2 * k + 1)).re))
      (∑' m, poissonKernel (yA α (m + 1)) (t + xA α (m + 1))) := by
    simp only [ho]; exact hs2.hasSum
  have key := HasSum.even_add_odd
    (f := fun n => poissonKernel (zerosA α n).im (t - (zerosA α n).re)) hse hso
  rw [← hs1.tsum_add hs2] at key
  exact key

/-- Termwise integration: `∑ₙ ∫₀ˣ P_{Im zₙ}(t - Re zₙ) dt = ∫₀ˣ S`. -/
lemma hasSum_integral_poissonKernel (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    HasSum (fun n => ∫ t in (0 : ℝ)..x, poissonKernel (zerosA α n).im (t - (zerosA α n).re))
      (∫ t in (0 : ℝ)..x, phaseDensity α t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => poissonKernel (zerosA α n).im (t - (zerosA α n).re))
    (fun n => (continuous_poissonKernel (zerosA_im_pos n) _).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t _ => ?_)
    (Eventually.of_forall fun t _ => (hasSum_poissonKernel hα0 hα1 t).summable) ?_
    (Eventually.of_forall fun t _ => hasSum_poissonKernel hα0 hα1 t)
  · rw [Real.norm_eq_abs, abs_of_nonneg (AppA.poissonKernel_nonneg (zerosA_im_pos n).le _)]
  · have : (fun t => ∑' n, poissonKernel (zerosA α n).im (t - (zerosA α n).re)) =
        phaseDensity α := funext fun t => (hasSum_poissonKernel hα0 hα1 t).tsum_eq
    rw [this]
    exact (AppA.contDiff_phaseDensity hα0 hα1).continuous.intervalIntegrable _ _

/-- On the real line, `B(x) = e^{2i ∫₀ˣ S}`. -/
lemma blaschkeProduct_ofReal (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    blaschkeProduct (zerosA α) x =
      exp (2 * ((∫ t in (0 : ℝ)..x, phaseDensity α t : ℝ) : ℂ) * I) := by
  have h2 := ((Complex.hasSum_ofReal.mpr
    (hasSum_integral_poissonKernel hα0 hα1 x)).mul_left 2).mul_right I
  rw [← h2.cexp.tprod_eq, blaschkeProduct]
  refine tprod_congr fun n => ?_
  simp only [Function.comp_apply]
  rw [integral_poissonKernel (zerosA_im_pos n), blaschkeFactor_ofReal (zerosA_im_pos n)]

/-- `|e^{2ir}| = 1` for real `r`. -/
lemma norm_exp_two_mul_ofReal_mul_I (r : ℝ) : ‖exp (2 * (r : ℂ) * I)‖ = 1 := by
  rw [show (2 : ℂ) * r * I = ((2 * r : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ### Polynomial bounds for derivatives -/

/-- `C t^N ≤ |C| t^M` for `t ≥ 1` and `N ≤ M`. -/
lemma mul_pow_le_abs_mul_pow {C t : ℝ} (ht : 1 ≤ t) {N M : ℕ} (h : N ≤ M) :
    C * t ^ N ≤ |C| * t ^ M :=
  (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (zero_le_one.trans ht) N)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht h) (abs_nonneg C))

/-- Polynomial bounds are stable under finite sums. -/
lemma polyBound_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ∃ C : ℝ, ∃ N : ℕ, ∀ x, f i x ≤ C * (1 + |x|) ^ N) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ x, ∑ i ∈ s, f i x ≤ C * (1 + |x|) ^ N := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, 0, fun x => by simp⟩
  | insert a s ha ih =>
    obtain ⟨C₁, N₁, h₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨C₂, N₂, h₂⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨|C₁| + |C₂|, N₁ + N₂, fun x => ?_⟩
    have hx : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
    rw [Finset.sum_insert ha, add_mul]
    exact add_le_add ((h₁ x).trans (mul_pow_le_abs_mul_pow hx (Nat.le_add_right _ _)))
      ((h₂ x).trans (mul_pow_le_abs_mul_pow hx (Nat.le_add_left _ _)))

/-- Polynomial bounds are stable under products of nonnegative functions. -/
lemma polyBound_mul {f g : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : ∃ C : ℝ, ∃ N : ℕ, ∀ x, f x ≤ C * (1 + |x|) ^ N)
    (hg : ∃ C : ℝ, ∃ N : ℕ, ∀ x, g x ≤ C * (1 + |x|) ^ N) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ x, f x * g x ≤ C * (1 + |x|) ^ N := by
  obtain ⟨C₁, N₁, h₁⟩ := hf
  obtain ⟨C₂, N₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, N₁ + N₂, fun x => ?_⟩
  calc f x * g x ≤ (C₁ * (1 + |x|) ^ N₁) * (C₂ * (1 + |x|) ^ N₂) :=
        mul_le_mul (h₁ x) (h₂ x) (hg0 x) ((hf0 x).trans (h₁ x))
    _ = C₁ * C₂ * (1 + |x|) ^ (N₁ + N₂) := by ring

/-- If `h' = h g`, `|h| ≤ 1` and every derivative of `g` grows at most polynomially, then so does
every derivative of `h`. -/
lemma polyBound_of_deriv_eq {h g : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hg : ContDiff ℝ ∞ g)
    (hd : deriv h = fun y => h y * g y) (h0 : ∀ x, ‖h x‖ ≤ 1)
    (hgb : ∀ k, ∃ C : ℝ, ∃ N : ℕ, ∀ x, ‖iteratedDeriv k g x‖ ≤ C * (1 + |x|) ^ N) (n : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ x, ‖iteratedDeriv n h x‖ ≤ C * (1 + |x|) ^ N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · exact ⟨1, 0, fun x => by simpa using h0 x⟩
    · rw [iteratedDeriv_succ', hd]
      obtain ⟨C, N, hCN⟩ := polyBound_sum (Finset.range (m + 1))
        (fun i x => (m.choose i : ℝ) * ‖iteratedDeriv i h x‖ * ‖iteratedDeriv (m - i) g x‖)
        (fun i hi => polyBound_mul (fun x => by positivity) (fun x => norm_nonneg _)
          (polyBound_mul (fun x => by positivity) (fun x => norm_nonneg _)
            ⟨m.choose i, 0, fun x => by simp⟩ (ih i (Finset.mem_range.mp hi)))
          (hgb (m - i)))
      refine ⟨C, N, fun x => le_trans ?_ (hCN x)⟩
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_mul_le hh hg x (by exact_mod_cast le_top)).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- Iterated derivatives commute with the embedding `ℝ → ℂ` followed by multiplication by a
constant. -/
lemma iteratedDeriv_ofReal_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun y => (f y : ℂ) * c) = fun y => ((iteratedDeriv k f y : ℝ) : ℂ) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have hd : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f y) y := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv k
        (by exact_mod_cast ENat.natCast_lt_top k) y).hasDerivAt
    exact (hd.ofReal_comp.mul_const c).deriv

/-- Every derivative of `x ↦ e^{2iφ_{α,ℓ}(x)}` grows at most polynomially, by (A.2). -/
lemma norm_iteratedDeriv_exp_phaseA_le (hα0 : 0 < α) (hα1 : α < 1) (ℓ n : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv n (fun x : ℝ => exp (2 * (phaseA α ℓ x : ℂ) * I)) x‖ ≤
        C * (1 + |x|) ^ N := by
  have hφ : ContDiff ℝ ∞ (phaseA α ℓ) := AppA.contDiff_phaseA hα0 hα1 ℓ
  have hφ' : ContDiff ℝ ∞ (deriv (phaseA α ℓ)) := (contDiff_infty_iff_deriv.mp hφ).2
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (phaseA α ℓ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ
  have hc' : ContDiff ℝ ∞ (fun x : ℝ => ((deriv (phaseA α ℓ) x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ'
  refine polyBound_of_deriv_eq (g := fun y => ((deriv (phaseA α ℓ) y : ℝ) : ℂ) * (2 * I))
    ((contDiff_const.mul hc).mul contDiff_const).cexp (hc'.mul contDiff_const) ?_
    (fun x => (norm_exp_two_mul_ofReal_mul_I _).le) (fun k => ?_) n
  · funext y
    have h1 : HasDerivAt (phaseA α ℓ) (deriv (phaseA α ℓ) y) y :=
      (hφ.differentiable (by simp) y).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => 2 * (phaseA α ℓ x : ℂ) * I)
        (2 * ((deriv (phaseA α ℓ) y : ℝ) : ℂ) * I) y :=
      (h1.ofReal_comp.const_mul 2).mul_const I
    rw [h2.cexp.deriv]
    ring
  · obtain ⟨C, hC⟩ := proposition_A_1_A2 hα0 hα1 (k + 1) (Nat.le_add_left 1 k)
    refine ⟨2 * |C| * ℓ, ⌈((k + 1 : ℕ) : ℝ) * (1 / α - 1)⌉₊, fun x => ?_⟩
    have hx : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
    have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    have h1 := hC ℓ x
    have h2 : (1 + |x|) ^ (((k + 1 : ℕ) : ℝ) * (1 / α - 1)) ≤
        (1 + |x|) ^ ⌈((k + 1 : ℕ) : ℝ) * (1 / α - 1)⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)
    have h3 : C * ℓ * (1 + |x|) ^ (((k + 1 : ℕ) : ℝ) * (1 / α - 1)) ≤
        |C| * ℓ * (1 + |x|) ^ ⌈((k + 1 : ℕ) : ℝ) * (1 / α - 1)⌉₊ := by
      calc C * ℓ * (1 + |x|) ^ (((k + 1 : ℕ) : ℝ) * (1 / α - 1)) ≤
          |C| * ℓ * (1 + |x|) ^ (((k + 1 : ℕ) : ℝ) * (1 / α - 1)) := by
            gcongr; exact le_abs_self C
        _ ≤ _ := by gcongr
    rw [iteratedDeriv_ofReal_mul hφ' (2 * I) k, ← iteratedDeriv_succ']
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, Complex.norm_two,
      mul_one]
    linarith

end Blaschke

theorem zerosA_im_pos (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) : 0 < (zerosA α n).im := by
  -- the bounds on `α` are not needed here
  have _ := hα0
  have _ := hα1
  exact Blaschke.zerosA_im_pos n

theorem tendsto_norm_zerosA (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => ‖zerosA α n‖) atTop atTop := by
  -- the bound `α < 1` is not needed here
  have _ := hα1
  exact Blaschke.tendsto_norm_zerosA hα0

/-- The Blaschke condition (5.12). -/
theorem summable_blaschke_zerosA (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (fun n => (zerosA α n).im / ‖zerosA α n‖ ^ 2) := by
  exact Blaschke.summable_blaschke_zerosA hα0 hα1

/-- Condition (5.17) at every real point and for every order. -/
theorem summable_derivCond_zerosA (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (x₀ : ℝ) :
    Summable (fun n => (zerosA α n).im / ‖(x₀ : ℂ) - zerosA α n‖ ^ (2 * k + 2)) := by
  exact Blaschke.summable_derivCond_zerosA hα0 hα1 k x₀

/-- `Θ_ℓ` is a meromorphic inner function. -/
theorem isMeromorphicInner_thetaA (hα0 : 0 < α) (hα1 : α < 1) (ℓ : ℕ) :
    IsMeromorphicInner (thetaA α ℓ) := by
  refine ⟨fun w _ => ?_, fun w hw => ?_, fun z hz => ?_, fun x => ⟨?_, ?_⟩⟩
  · exact (Blaschke.meromorphicAt_blaschkeProduct hα0 hα1 w).fun_pow ℓ
  · exact ((Blaschke.analyticAt_blaschkeProduct hα0 hα1
      (le_of_lt (show 0 < w.im from hw))).fun_pow ℓ).differentiableAt.differentiableWithinAt
  · rw [thetaA, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (Blaschke.norm_blaschkeProduct_le_one hz.le)
  · exact (Blaschke.analyticAt_blaschkeProduct hα0 hα1 (by simp)).fun_pow ℓ
  · rw [thetaA, Blaschke.blaschkeProduct_ofReal hα0 hα1, norm_pow,
      Blaschke.norm_exp_two_mul_ofReal_mul_I, one_pow]

/-- (5.15) in integrated form: `Θ_ℓ(x) = e^{2iφ_{α,ℓ}(x)}` on the real line. -/
theorem thetaA_ofReal (hα0 : 0 < α) (hα1 : α < 1) (ℓ : ℕ) (x : ℝ) :
    thetaA α ℓ x = exp (2 * (phaseA α ℓ x : ℂ) * I) := by
  rw [thetaA, Blaschke.blaschkeProduct_ofReal hα0 hα1, ← Complex.exp_nat_mul, phaseA]
  congr 1
  push_cast
  ring

/-- Every derivative of `Θ_ℓ` along the real line grows at most polynomially. -/
theorem norm_iteratedDeriv_thetaA_le (hα0 : 0 < α) (hα1 : α < 1) (ℓ n : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv n (fun x : ℝ => thetaA α ℓ x) x‖ ≤ C * (1 + |x|) ^ N := by
  have h : (fun x : ℝ => thetaA α ℓ x) = fun x : ℝ => exp (2 * (phaseA α ℓ x : ℂ) * I) :=
    funext fun x => thetaA_ofReal hα0 hα1 ℓ x
  rw [h]
  exact Blaschke.norm_iteratedDeriv_exp_phaseA_le hα0 hα1 ℓ n

end DeBranges

end FLUP
