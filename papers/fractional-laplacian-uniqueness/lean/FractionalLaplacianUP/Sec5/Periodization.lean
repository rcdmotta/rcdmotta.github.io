import FractionalLaplacianUP.Sec7.Multipliers

/-!
# Section 5.1: periodization on the dual lattice ((5.1)–(5.4))

For `f ∈ 𝒮(ℝ^d)` and `M ∈ GL_d(ℝ)`: `f(Mk) = ∫_{Q_M} e^{2πi Mk·ξ} F_M(ξ) dξ` with
`F_M(ξ) = ∑_{ℓ ∈ Λ^*} f̂(ξ + ℓ)` (5.2), the same for `(-Δ)^s f` with
`G_M(ξ) = ∑_ℓ |ξ + ℓ|^{2s} f̂(ξ + ℓ)` (5.3), and — by completeness of the exponentials
`{e^{2πi Mk·ξ}}` in `L²(Q_M)` — the vanishing of `f` (resp. `(-Δ)^s f`) on `M ℤ^d` is equivalent
to `F_M = 0` (resp. `G_M = 0`) almost everywhere on `Q_M` (5.4).
-/

open MeasureTheory Filter Topology Set Complex Real Module Matrix
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

variable {d : ℕ}

/-- The periodization `F_M(ξ) = ∑_{ℓ ∈ Λ^*} g(ξ + ℓ)` of a function on the dual lattice (5.4). -/
def periodize (M : GL (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' ℓ : dualLattice M, g (ξ + ℓ)

namespace Periodization

/-!
### Auxiliary results

* `Λ^* = M^{-t} ℤ^d` is the `ℤ`-span of the basis `b_i = M^{-t} e_i` (`dualBasis`), and `Q_M` is
  Mathlib's `ZSpan.fundamentalDomain` of `b`.  Hence `∫_{ℝ^d} h = ∫_{Q_M} ∑_ℓ h(ξ + ℓ) dξ` for every
  integrable `h` (`integral_eq_setIntegral_tsum`), which gives (5.2)–(5.3) since
  `e^{2πi ⟨Mk, ℓ⟩} = 1` for `ℓ ∈ Λ^*`.
* For (5.4) we use that `F_M` and `G_M` are continuous (Weierstrass M-test with the summable
  weights `(1 + |ℓ|)^{-(d+1)}` on the lattice) and `Λ^*`-periodic.  In the coordinates
  `q = Mᵀ ξ` they descend to continuous functions on the torus `𝕋^d = ℝ^d / ℤ^d` whose Fourier
  coefficients are, up to the factor `|det M|`, the numbers `∫_{Q_M} e^{2πi Mk·ξ} F_M(ξ) dξ`.  If
  these all vanish, the multivariate Fourier series (`UnitAddTorus`) shows that the function is
  identically zero; in particular `F_M = 0` everywhere (not only almost everywhere).
-/

open Multipliers

/-- The linear equivalence `ξ ↦ Mᵀ ξ` onto the coordinates in the basis `(M^{-t} e_i)_i`. -/
def coordEquiv (M : GL (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun := dualCoord M
  map_add' := dualCoord_add M
  map_smul' c ξ := by
    simp only [dualCoord, WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply]
  invFun q := WithLp.toLp 2 ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec q)
  left_inv := toLp_dualCoord M
  right_inv := dualCoord_toLp M

lemma coordEquiv_apply (M : GL (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    coordEquiv M ξ = dualCoord M ξ := rfl

lemma coordEquiv_symm_apply (M : GL (Fin d) ℝ) (q : Fin d → ℝ) :
    (coordEquiv M).symm q =
      WithLp.toLp 2 ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec q) := rfl

/-- The basis `(M^{-t} e_i)_i` of `ℝ^d`, which spans the dual lattice over `ℤ`. -/
def dualBasis (M : GL (Fin d) ℝ) : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Pi.basisFun ℝ (Fin d)).map (coordEquiv M).symm

lemma dualBasis_repr (M : GL (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (dualBasis M).repr ξ i = dualCoord M ξ i := by
  simp [dualBasis, coordEquiv_apply]

/-- The dual lattice `Λ^*` as a `ℤ`-submodule of `ℝ^d`. -/
abbrev latt (M : GL (Fin d) ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (dualBasis M))

lemma mem_latt_iff (M : GL (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ξ ∈ latt M ↔ ξ ∈ dualLattice M := by
  rw [Basis.mem_span_iff_repr_mem]
  simp only [dualBasis_repr]
  constructor
  · intro h
    choose k hk using h
    refine ⟨k, ?_⟩
    have : (fun i => (k i : ℝ)) = dualCoord M ξ := funext fun i => by simpa using hk i
    dsimp only
    rw [this, toLp_dualCoord]
  · rintro ⟨k, rfl⟩ i
    rw [dualCoord_toLp]
    exact ⟨k i, by simp⟩

lemma fundamentalDomain_eq (M : GL (Fin d) ℝ) :
    fundamentalDomain M = ZSpan.fundamentalDomain (dualBasis M) := by
  ext ξ
  simp only [ZSpan.mem_fundamentalDomain, dualBasis_repr, Set.mem_Ico]
  constructor
  · rintro ⟨q, hq, rfl⟩ i
    rw [dualCoord_toLp]
    exact hq i
  · intro h
    exact ⟨dualCoord M ξ, h, (toLp_dualCoord M ξ).symm⟩

lemma periodize_eq (M : GL (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    periodize M g ξ = ∑' ℓ : latt M, g (ξ + ℓ) :=
  ((Equiv.subtypeEquivRight (fun x => mem_latt_iff M x)).tsum_eq
    (fun ℓ : dualLattice M => g (ξ + ℓ))).symm

/-- Lebesgue measure is invariant under the translations by `Λ^*`. -/
local instance vaddInvariantMeasure_latt (M : GL (Fin d) ℝ) :
    VAddInvariantMeasure (latt M) (EuclideanSpace ℝ (Fin d)) volume :=
  inferInstanceAs <| VAddInvariantMeasure (latt M).toAddSubgroup _ volume

/-! #### The tiling identity and (5.2)–(5.3) -/

/-- Tiling: `∫_{ℝ^d} h = ∫_{Q_M} ∑_{ℓ ∈ Λ^*} h(ξ + ℓ) dξ` for integrable `h`. -/
lemma integral_eq_setIntegral_tsum (M : GL (Fin d) ℝ) {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : Integrable h) :
    ∫ w, h w = ∫ ξ in fundamentalDomain M, ∑' ℓ : latt M, h (ξ + ℓ) := by
  have hfd := ZSpan.isAddFundamentalDomain (dualBasis M)
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have e : ∀ (ℓ : latt M) (x : EuclideanSpace ℝ (Fin d)), ℓ +ᵥ x = x + ℓ := fun ℓ x => by
    rw [Submodule.vadd_def, vadd_eq_add, add_comm]
  rw [hfd.integral_eq_tsum'' h hh, fundamentalDomain_eq]
  simp_rw [e]
  refine (integral_tsum (fun ℓ => ?_) ?_).symm
  · exact (hh.comp_add_right (ℓ : EuclideanSpace ℝ (Fin d))).aestronglyMeasurable.restrict
  · have h2 := hfd.lintegral_eq_tsum'' (fun x => ‖h x‖ₑ)
    simp_rw [e] at h2
    rw [← h2]
    exact hh.2.ne

/-- `𝓕⁻ g (x) = ∫_{Q_M} e^{2πi x·ξ} ∑_{ℓ ∈ Λ^*} g(ξ + ℓ) dξ` for integrable `g` and `x ∈ M ℤ^d`. -/
lemma fourierInv_eq_setIntegral (M : GL (Fin d) ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable g) (x : EuclideanSpace ℝ (Fin d))
    (hxL : x ∈ latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) :
    𝓕⁻ g x =
      ∫ ξ in fundamentalDomain M,
        Complex.exp (↑(2 * π * ⟪x, ξ⟫) * Complex.I) * periodize M g ξ := by
  have hint : Integrable (fun v => Complex.exp (↑(2 * π * ⟪v, x⟫) * Complex.I) • g v) := by
    have h1 := (Real.fourierIntegral_convergent_iff (μ := volume) (f := g) (-x)).2 hg
    simp only [inner_neg_right, neg_neg, Circle.smul_def, Real.fourierChar_apply] at h1
    exact h1
  rw [Real.fourierInv_eq', integral_eq_setIntegral_tsum M hint]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [periodize_eq, ← tsum_mul_left]
  refine tsum_congr fun ℓ => ?_
  obtain ⟨n, hn⟩ := inner_eq_int_of_mem M ((mem_latt_iff M ℓ).1 ℓ.2) hxL
  rw [smul_eq_mul, inner_add_left, hn, real_inner_comm x ξ, mul_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  have h1 : Complex.exp (↑(2 * π * (n : ℝ)) * Complex.I) = 1 := by
    rw [show (↑(2 * π * (n : ℝ)) * Complex.I : ℂ) = n * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [h1, mul_one]

/-! #### Decay, continuity and periodicity of the periodization -/

lemma schwartz_decay (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (N : ℕ) :
    ∃ C, ∀ w, ‖φ w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ)) := by
  refine ⟨2 ^ N * ((Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)) φ,
    fun w => ?_⟩
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    Real.rpow_natCast, mul_comm]
  simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) (k := N) (n := 0)
    le_rfl le_rfl φ w

lemma fracSymbol_decay (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    ∃ C, ∀ w, ‖fracSymbol s f w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC⟩ := schwartz_decay (𝓕 f) (N + ⌈2 * s⌉₊)
  refine ⟨C, fun w => ?_⟩
  have h1 : 0 < 1 + ‖w‖ := by positivity
  have h2 : ‖w‖ ^ (2 * s) ≤ (1 + ‖w‖) ^ (⌈2 * s⌉₊ : ℝ) :=
    (Real.rpow_le_rpow (norm_nonneg w) (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) (Nat.le_ceil _))
  have h3 := hC w
  rw [SchwartzMap.fourier_coe] at h3
  rw [norm_fracSymbol]
  calc ‖w‖ ^ (2 * s) * ‖𝓕 (⇑f) w‖
      ≤ (1 + ‖w‖) ^ (⌈2 * s⌉₊ : ℝ) * (C * (1 + ‖w‖) ^ (-((N + ⌈2 * s⌉₊ : ℕ) : ℝ))) :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    _ = C * (1 + ‖w‖) ^ (-(N : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add h1]
        congr 2
        push_cast
        ring

/-- The weights `(1 + |ℓ|)^{-(r+1)}`, `r` the rank of `Λ^*`, are summable over `Λ^*`. -/
lemma summable_weight (M : GL (Fin d) ℝ) :
    Summable (fun ℓ : latt M =>
      (1 + ‖(ℓ : EuclideanSpace ℝ (Fin d))‖) ^ (-((finrank ℤ (latt M) + 1 : ℕ) : ℝ))) := by
  refine (ZLattice.summable_norm_rpow (latt M) (-((finrank ℤ (latt M) + 1 : ℕ) : ℝ))
    (by push_cast; linarith)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with ℓ hℓ
  have hpos : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hpos (by simp) (by simp; linarith)

lemma norm_le_weight {g : EuclideanSpace ℝ (Fin d) → ℂ} {C N : ℝ}
    (hC : ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-N)) (hN : 0 ≤ N) {R : ℝ} (hR : 0 ≤ R)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ R) (ℓ : EuclideanSpace ℝ (Fin d)) :
    ‖g (ξ + ℓ)‖ ≤ C * (1 + R) ^ N * (1 + ‖ℓ‖) ^ (-N) := by
  have hC0 : 0 ≤ C := by
    have h := hC 0
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have h1 : 1 + ‖ℓ‖ ≤ (1 + R) * (1 + ‖ξ + ℓ‖) := by
    have h2 : ‖ℓ‖ ≤ ‖ξ + ℓ‖ + ‖ξ‖ := by
      have := norm_sub_le (ξ + ℓ) ξ
      rwa [add_sub_cancel_left] at this
    nlinarith [norm_nonneg (ξ + ℓ)]
  have h2 : ((1 + R) * (1 + ‖ξ + ℓ‖)) ^ (-N) ≤ (1 + ‖ℓ‖) ^ (-N) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h2
  have h3 : (1 + R) ^ N * (1 + R) ^ (-N) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    simp
  calc ‖g (ξ + ℓ)‖ ≤ C * (1 + ‖ξ + ℓ‖) ^ (-N) := hC _
    _ = C * ((1 + R) ^ N * ((1 + R) ^ (-N) * (1 + ‖ξ + ℓ‖) ^ (-N))) := by
        rw [← mul_assoc ((1 + R) ^ N), h3, one_mul]
    _ ≤ C * ((1 + R) ^ N * (1 + ‖ℓ‖) ^ (-N)) := by gcongr
    _ = C * (1 + R) ^ N * (1 + ‖ℓ‖) ^ (-N) := by ring

/-- The periodization of a continuous rapidly decaying function is continuous. -/
lemma continuous_tsum_latt (M : GL (Fin d) ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Continuous g) (hdec : ∀ N : ℕ, ∃ C, ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ))) :
    Continuous (fun ξ => ∑' ℓ : latt M, g (ξ + ℓ)) := by
  obtain ⟨C, hC⟩ := hdec (finrank ℤ (latt M) + 1)
  set N : ℝ := ((finrank ℤ (latt M) + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hon : ContinuousOn (fun ξ => ∑' ℓ : latt M, g (ξ + ℓ)) (Metric.ball 0 (‖ξ₀‖ + 1)) := by
    refine continuousOn_tsum (fun ℓ => (hg.comp (continuous_id.add continuous_const)).continuousOn)
      ((summable_weight M).mul_left (C * (1 + (‖ξ₀‖ + 1)) ^ N)) ?_
    intro ℓ ξ hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ
    exact norm_le_weight hC hN0 (by positivity) hξ.le ℓ
  exact hon.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The periodization is `Λ^*`-periodic. -/
lemma tsum_latt_add (M : GL (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) (ℓ₀ : latt M) :
    ∑' ℓ : latt M, g (ξ + ℓ₀ + ℓ) = ∑' ℓ : latt M, g (ξ + ℓ) := by
  have h := (Equiv.addLeft ℓ₀).tsum_eq (fun ℓ : latt M => g (ξ + ℓ))
  simp only [Equiv.coe_addLeft, Submodule.coe_add, ← add_assoc] at h
  exact h

/-! #### Descent to the torus `𝕋^d = ℝ^d / ℤ^d` -/

lemma isOpenQuotientMap_proj :
    IsOpenQuotientMap (fun (x : Fin d → ℝ) (i : Fin d) => ((x i : ℝ) : UnitAddCircle)) :=
  IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

lemma exists_int_of_proj_eq {x y : Fin d → ℝ}
    (h : (fun i => ((x i : ℝ) : UnitAddCircle)) = (fun i => ((y i : ℝ) : UnitAddCircle))) :
    ∃ n : Fin d → ℤ, x = y + fun i => (n i : ℝ) := by
  have key : ∀ i, ∃ n : ℤ, x i = y i + n := by
    intro i
    have hi := congrFun h i
    have h2 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hi, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hn
    linarith
  choose n hn using key
  exact ⟨n, funext hn⟩

/-- The function on the torus induced by a `ℤ^d`-periodic function on `ℝ^d`. -/
def torusLift (P : (Fin d → ℝ) → ℂ) : UnitAddTorus (Fin d) → ℂ :=
  fun u => P (Function.surjInv isOpenQuotientMap_proj.surjective u)

lemma torusLift_proj {P : (Fin d → ℝ) → ℂ}
    (hP : ∀ x (n : Fin d → ℤ), P (x + fun i => (n i : ℝ)) = P x) (x : Fin d → ℝ) :
    torusLift P (fun i => ((x i : ℝ) : UnitAddCircle)) = P x := by
  obtain ⟨n, hn⟩ := exists_int_of_proj_eq
    (Function.surjInv_eq isOpenQuotientMap_proj.surjective (fun i => ((x i : ℝ) : UnitAddCircle)))
  rw [torusLift, hn, hP]

lemma continuous_torusLift {P : (Fin d → ℝ) → ℂ}
    (hP : ∀ x (n : Fin d → ℤ), P (x + fun i => (n i : ℝ)) = P x) (hc : Continuous P) :
    Continuous (torusLift P) := by
  rw [← isOpenQuotientMap_proj.continuous_comp_iff]
  have h : torusLift P ∘ (fun (x : Fin d → ℝ) (i : Fin d) => ((x i : ℝ) : UnitAddCircle)) = P :=
    funext (torusLift_proj hP)
  rw [h]
  exact hc

lemma mFourier_proj (n : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier n (fun i => ((x i : ℝ) : UnitAddCircle)) =
      Complex.exp (↑(2 * π * ∑ i, (n i : ℝ) * x i) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma inner_toLp_mulVec (M : GL (Fin d) ℝ) (v : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec v), ξ⟫ =
      ∑ i, v i * dualCoord M ξ i := by
  have h : ∑ i, v i * dualCoord M ξ i = v ⬝ᵥ dualCoord M ξ := rfl
  rw [h, dualCoord, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial]

lemma det_transpose_ne_zero (M : GL (Fin d) ℝ) : ((M : Matrix (Fin d) (Fin d) ℝ)ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero

/-- Linear change of variables `ξ = M^{-t} q` from `Q_M` to the unit cube `[0,1)^d`. -/
lemma setIntegral_fundamentalDomain (M : GL (Fin d) ℝ) (H : (Fin d → ℝ) → ℂ) :
    ∫ ξ in fundamentalDomain M, H (dualCoord M ξ) =
      (ENNReal.ofReal |(((M : Matrix (Fin d) (Fin d) ℝ)ᵀ).det)⁻¹|).toReal •
        ∫ q in Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1), H q := by
  let T : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (coordEquiv M).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hT : ∀ ξ, T ξ = dualCoord M ξ := fun ξ => rfl
  have hmap : Measure.map T volume =
      ENNReal.ofReal |(((M : Matrix (Fin d) (Fin d) ℝ)ᵀ).det)⁻¹| • volume := by
    have h1 : (T : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) =
        Matrix.toLin' ((M : Matrix (Fin d) (Fin d) ℝ)ᵀ) ∘ WithLp.ofLp := by
      funext ξ
      simp [hT, dualCoord, Matrix.toLin'_apply]
    rw [h1, ← Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
      (PiLp.continuous_ofLp 2 _).measurable, (PiLp.volume_preserving_ofLp (Fin d)).map_eq,
      Real.map_matrix_volume_pi_eq_smul_volume_pi (det_transpose_ne_zero M)]
  have hpre : T ⁻¹' (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) = fundamentalDomain M := by
    ext ξ
    simp [hT, fundamentalDomain_eq, dualBasis_repr]
  have h := setIntegral_map_equiv (μ := volume) T H (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1)
  rw [hmap, Measure.restrict_smul, integral_smul_measure, hpre] at h
  exact h.symm

lemma ae_eq_Ico_Ioc :
    (Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1) : Set (Fin d → ℝ)) =ᵐ[volume]
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)} := by
  have e : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)} =
      Set.univ.pi (fun _ => Set.Ioc (0 : ℝ) 1) := by
    ext x
    simp
  rw [e]
  exact (Measure.univ_pi_Ico_ae_eq_Icc (f := fun _ => (0 : ℝ)) (g := fun _ => 1)).trans
    (Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ => (0 : ℝ)) (g := fun _ => 1)).symm

/-- The periodization in the coordinates `q = Mᵀ ξ`: `P(q) = F_M(M^{-t} q)`. -/
def perCoord (M : GL (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ) (q : Fin d → ℝ) : ℂ :=
  ∑' ℓ : latt M, g ((coordEquiv M).symm q + ℓ)

lemma periodize_eq_perCoord (M : GL (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : periodize M g ξ = perCoord M g (dualCoord M ξ) := by
  rw [periodize_eq, perCoord, coordEquiv_symm_apply, toLp_dualCoord]

lemma perCoord_add_int (M : GL (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : Fin d → ℝ)
    (n : Fin d → ℤ) : perCoord M g (x + fun i => (n i : ℝ)) = perCoord M g x := by
  have hmem : (coordEquiv M).symm (fun i => (n i : ℝ)) ∈ latt M :=
    (mem_latt_iff M _).2 ⟨n, rfl⟩
  rw [perCoord, perCoord, map_add]
  exact tsum_latt_add M g _ ⟨_, hmem⟩

lemma continuous_perCoord (M : GL (Fin d) ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Continuous g) (hdec : ∀ N : ℕ, ∃ C, ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ))) :
    Continuous (perCoord M g) :=
  (continuous_tsum_latt M hg hdec).comp (coordEquiv M).symm.toContinuousLinearEquiv.continuous

/-- The `n`-th Fourier coefficient of the periodization on the torus is, up to the factor
`|det M|`, the coefficient `∫_{Q_M} e^{2πi Mk·ξ} F_M(ξ) dξ` with `k = -n`. -/
lemma mFourierCoeff_torusLift_eq_zero (M : GL (Fin d) ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (n : Fin d → ℤ)
    (h0 : ∫ ξ in fundamentalDomain M,
        Complex.exp (↑(2 * π * ⟪WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec
          (fun i => (((-n) i : ℤ) : ℝ))), ξ⟫) * Complex.I) * periodize M g ξ = 0) :
    UnitAddTorus.mFourierCoeff (torusLift (perCoord M g)) n = 0 := by
  have h2 : ∀ ξ, Complex.exp (↑(2 * π * ⟪WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec
        (fun i => (((-n) i : ℤ) : ℝ))), ξ⟫) * Complex.I) * periodize M g ξ =
      (fun q : Fin d → ℝ => Complex.exp (↑(2 * π * ∑ i, (((-n) i : ℤ) : ℝ) * q i) * Complex.I) *
        perCoord M g q) (dualCoord M ξ) := by
    intro ξ
    rw [inner_toLp_mulVec, periodize_eq_perCoord]
  have h4 := setIntegral_fundamentalDomain M (fun q : Fin d → ℝ =>
    Complex.exp (↑(2 * π * ∑ i, (((-n) i : ℤ) : ℝ) * q i) * Complex.I) * perCoord M g q)
  rw [integral_congr_ae (Eventually.of_forall h2), h4] at h0
  have hc : (ENNReal.ofReal |(((M : Matrix (Fin d) (Fin d) ℝ)ᵀ).det)⁻¹|).toReal ≠ 0 := by
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    exact abs_ne_zero.2 (inv_ne_zero (det_transpose_ne_zero M))
  have h3 := (smul_eq_zero.1 h0).resolve_left hc
  rw [setIntegral_congr_set ae_eq_Ico_Ioc] at h3
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0, ← h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [mFourier_proj, smul_eq_mul, torusLift_proj (perCoord_add_int M g) x]

/-- Completeness of `{e^{2πi Mk·ξ}}_k` on `Q_M`, for the (continuous) periodization of a
continuous rapidly decaying `g`: if all its coefficients vanish, the periodization vanishes. -/
lemma periodize_eq_zero_of_forall (M : GL (Fin d) ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Continuous g) (hdec : ∀ N : ℕ, ∃ C, ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ)))
    (h0 : ∀ k : Fin d → ℤ, ∫ ξ in fundamentalDomain M,
        Complex.exp (↑(2 * π * ⟪WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec
          (fun i => (k i : ℝ))), ξ⟫) * Complex.I) * periodize M g ξ = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) : periodize M g ξ = 0 := by
  let G : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨torusLift (perCoord M g), continuous_torusLift (perCoord_add_int M g)
      (continuous_perCoord M hg hdec)⟩
  have hcoef : UnitAddTorus.mFourierCoeff (⇑G) = 0 :=
    funext fun n => mFourierCoeff_torusLift_eq_zero M g n (h0 (-n))
  have hsum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := G)
    (by rw [hcoef]; exact summable_zero) (fun i => ((dualCoord M ξ i : ℝ) : UnitAddCircle))
  rw [hcoef] at hsum
  simp only [Pi.zero_apply, zero_smul] at hsum
  rw [periodize_eq_perCoord, ← torusLift_proj (perCoord_add_int M g)]
  exact hsum.unique hasSum_zero

/-- (5.4) for a general symbol: for `g` continuous, integrable and rapidly decaying, `𝓕⁻ g`
vanishes on `M ℤ^d` iff the periodization of `g` vanishes a.e. on `Q_M`. -/
lemma fourierInv_vanishing_iff (M : GL (Fin d) ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hgc : Continuous g) (hgi : Integrable g)
    (hgd : ∀ N : ℕ, ∃ C, ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ))) :
    (∀ x ∈ latticeSet (M : Matrix (Fin d) (Fin d) ℝ), 𝓕⁻ g x = 0) ↔
      ∀ᵐ ξ ∂(volume.restrict (fundamentalDomain M)), periodize M g ξ = 0 := by
  constructor
  · intro h
    refine Eventually.of_forall fun ξ => periodize_eq_zero_of_forall M hgc hgd (fun k => ?_) ξ
    rw [← fourierInv_eq_setIntegral M hgi _ ⟨k, rfl⟩]
    exact h _ ⟨k, rfl⟩
  · rintro h x ⟨k, rfl⟩
    rw [fourierInv_eq_setIntegral M hgi _ ⟨k, rfl⟩]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [h] with ξ hξ
    rw [hξ, mul_zero]

end Periodization

/-- **(5.2)–(5.3)**: `f(Mk) = ∫_{Q_M} e^{2πi Mk·ξ} F_M(ξ) dξ` and
`(-Δ)^s f(Mk) = ∫_{Q_M} e^{2πi Mk·ξ} G_M(ξ) dξ`. -/
theorem eq_5_2_5_3 (M : GL (Fin d) ℝ) {s : ℝ} (hs : 0 < s) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : Fin d → ℤ) :
    f (WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec (fun i => (k i : ℝ)))) =
      ∫ ξ in fundamentalDomain M,
        Complex.exp (↑(2 * π * ⟪WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec
          (fun i => (k i : ℝ))), ξ⟫) * Complex.I) * periodize M (𝓕 (⇑f)) ξ ∧
    fracLap s f (WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec (fun i => (k i : ℝ)))) =
      ∫ ξ in fundamentalDomain M,
        Complex.exp (↑(2 * π * ⟪WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec
          (fun i => (k i : ℝ))), ξ⟫) * Complex.I) *
          periodize M (fun η => ((‖η‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕 (⇑f) η) ξ := by
  have hF : Integrable (𝓕 (⇑f)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have hx : WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec (fun i => (k i : ℝ))) ∈
      latticeSet (M : Matrix (Fin d) (Fin d) ℝ) := ⟨k, rfl⟩
  refine ⟨?_, Periodization.fourierInv_eq_setIntegral M (integrable_fracSymbol f hs.le) _ hx⟩
  have hinv : 𝓕⁻ (𝓕 (⇑f)) = ⇑f := f.continuous.fourierInv_fourier_eq f.integrable hF
  rw [← Periodization.fourierInv_eq_setIntegral M hF _ hx, hinv]

/-- **(5.4)**: `f` vanishes on `M ℤ^d` iff `F_M = 0` a.e. on `Q_M`; `(-Δ)^s f` vanishes on `M ℤ^d`
iff `G_M = 0` a.e. on `Q_M`. -/
theorem eq_5_4 (M : GL (Fin d) ℝ) {s : ℝ} (hs : 0 < s) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ((∀ x ∈ latticeSet (M : Matrix (Fin d) (Fin d) ℝ), f x = 0) ↔
      ∀ᵐ ξ ∂(volume.restrict (fundamentalDomain M)), periodize M (𝓕 (⇑f)) ξ = 0) ∧
    ((∀ x ∈ latticeSet (M : Matrix (Fin d) (Fin d) ℝ), fracLap s f x = 0) ↔
      ∀ᵐ ξ ∂(volume.restrict (fundamentalDomain M)),
        periodize M (fun η => ((‖η‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕 (⇑f) η) ξ = 0) := by
  have hF : Integrable (𝓕 (⇑f)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have hFc : Continuous (𝓕 (⇑f)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).continuous
  have hFd : ∀ N : ℕ, ∃ C, ∀ w, ‖𝓕 (⇑f) w‖ ≤ C * (1 + ‖w‖) ^ (-(N : ℝ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact Periodization.schwartz_decay (𝓕 f)
  have hinv : 𝓕⁻ (𝓕 (⇑f)) = ⇑f := f.continuous.fourierInv_fourier_eq f.integrable hF
  refine ⟨?_, Periodization.fourierInv_vanishing_iff M (continuous_fracSymbol f hs.le)
    (integrable_fracSymbol f hs.le) (Periodization.fracSymbol_decay f hs.le)⟩
  rw [← Periodization.fourierInv_vanishing_iff M hFc hF hFd, hinv]

end FLUP
