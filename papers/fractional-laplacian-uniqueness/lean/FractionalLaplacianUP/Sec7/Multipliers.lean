import FractionalLaplacianUP.Sec5.Lattice

/-!
# Section 7: Fourier multiplier operators (Remark 7.2 and the examples of §7.1)

`T_m f = 𝓕⁻(m 𝓕 f)` for a continuous, polynomially bounded `m` (7.1).  Remark 7.2 extends the
lattice construction of Theorem 1.3: three dual-lattice translates of a small open set and the
non-degeneracy `m(ξ + v₂) ≠ m(ξ + v₁)` give a nonzero Schwartz function vanishing with `T_m f` on
`M ℤ^d`.

Remark 7.1 (uniqueness for multipliers without meromorphic continuation) concerns meromorphic
functions of several complex variables, which are not available in Mathlib; it is not formalized
here.
-/

open MeasureTheory Filter Topology Set Complex Real Module Matrix
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-- (7.1): the Fourier multiplier operator `T_m f = 𝓕⁻(m 𝓕 f)`. -/
def multiplierOp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : V → ℂ) (f : V → ℂ) :
    V → ℂ :=
  𝓕⁻ (fun ξ => m ξ * 𝓕 f ξ)

/-- The dual lattice `Λ^* = M^{-t} ℤ^d`. -/
def dualLattice {d : ℕ} (M : GL (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (fun k : Fin d → ℤ =>
    WithLp.toLp 2 ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec (fun i => (k i : ℝ))))

/-- The fundamental domain `Q_M = M^{-t}[0,1)^d` of the dual lattice. -/
def fundamentalDomain {d : ℕ} (M : GL (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∃ q : Fin d → ℝ, (∀ i, 0 ≤ q i ∧ q i < 1) ∧
    w = WithLp.toLp 2 ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec q)}

/-! ### Auxiliary lemmas for Remark 7.2 -/

namespace Multipliers

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A product `φ g` is smooth if `φ` is smooth and `g` is smooth at every point of `tsupport φ`. -/
lemma contDiff_mul_of_contDiffAt_tsupport {φ g : V → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hg : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ g x) : ContDiff ℝ ∞ (fun x => φ x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact hφ.contDiffAt.mul (hg x hx)
  · have h0 : (fun y => φ y * g y) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- A nonempty open set is not contained in the hyperplane `{ξ : ‖ξ + v₂‖ = ‖ξ + v₁‖}`
when `v₁ ≠ v₂`. -/
lemma exists_mem_norm_add_ne {P : Set V} (hP : IsOpen P) {c : V} (hc : c ∈ P) {v₁ v₂ : V}
    (hv : v₁ ≠ v₂) : ∃ ξ ∈ P, ‖ξ + v₂‖ ≠ ‖ξ + v₁‖ := by
  by_cases h : ‖c + v₂‖ = ‖c + v₁‖
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hP c hc
    set u : V := v₂ - v₁ with hu_def
    have hu : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hv.symm)
    set t : ℝ := ε / (2 * ‖u‖) with ht_def
    have ht : 0 < t := by positivity
    have htu : t * ‖u‖ = ε / 2 := by rw [ht_def]; field_simp
    refine ⟨c + t • u, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le, htu]
      linarith
    · intro h'
      have e1 : ‖(c + v₂) + t • u‖ ^ 2 = ‖(c + v₁) + t • u‖ ^ 2 := by
        rw [show (c + v₂) + t • u = c + t • u + v₂ by abel,
          show (c + v₁) + t • u = c + t • u + v₁ by abel, h']
      rw [norm_add_sq_real (c + v₂) (t • u), norm_add_sq_real (c + v₁) (t • u), h] at e1
      have e2 : ⟪c + v₂, t • u⟫ - ⟪c + v₁, t • u⟫ = ⟪u, t • u⟫ := by
        rw [← inner_sub_left, hu_def]
        congr 1
        abel
      have e3 : ⟪u, t • u⟫ = t * ‖u‖ ^ 2 := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h3 : t * ‖u‖ ^ 2 = 0 := by linarith
      have h4 : 0 < t * ‖u‖ ^ 2 := by positivity
      linarith
  · exact ⟨c, hc, h⟩

/-- The pieces `η ↦ φ(η) (m(η + a) - m(η + b))` of the construction. -/
def piece {c : V} (φ : ContDiffBump c) (m : V → ℂ) (a b : V) (η : V) : ℂ :=
  ((φ η : ℝ) : ℂ) * (m (η + a) - m (η + b))

/-- `piece φ m a b` is smooth if `η ↦ m(η + a)` and `η ↦ m(η + b)` are smooth on `tsupport φ`. -/
lemma contDiff_piece {c : V} (φ : ContDiffBump c) {m : V → ℂ} {a b : V}
    (ha : ∀ η ∈ Metric.closedBall c φ.rOut, ContDiffAt ℝ ∞ (fun η => m (η + a)) η)
    (hb : ∀ η ∈ Metric.closedBall c φ.rOut, ContDiffAt ℝ ∞ (fun η => m (η + b)) η) :
    ContDiff ℝ ∞ (piece φ m a b) := by
  have hφ : ContDiff ℝ ∞ (fun x => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  refine contDiff_mul_of_contDiffAt_tsupport hφ fun η hη => ?_
  have h1 := tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero φ hη
  rw [φ.tsupport_eq] at h1
  exact (ha η h1).sub (hb η h1)

variable [FiniteDimensional ℝ V]

/-- `piece φ m a b` has compact support, contained in that of `φ`. -/
lemma hasCompactSupport_piece {c : V} (φ : ContDiffBump c) (m : V → ℂ) (a b : V) :
    HasCompactSupport (piece φ m a b) := by
  have h : HasCompactSupport (fun x => ((φ x : ℝ) : ℂ)) :=
    φ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  exact h.mul_right

variable [MeasurableSpace V] [BorelSpace V]

/-- Translating the argument by `h` with `⟪h, x⟫ ∈ ℤ` does not change `𝓕⁻ c` at `x`. -/
lemma fourierInv_comp_sub_eq_of_inner_eq_int (c : V → ℂ) {h x : V} {n : ℤ}
    (hn : ⟪h, x⟫ = n) : 𝓕⁻ (fun ξ => c (ξ - h)) x = 𝓕⁻ c x := by
  have he : 𝐞 (n : ℝ) = 1 := by
    rw [Real.fourierChar_apply', Circle.exp_two_pi_mul_int]
  have key : ∀ ξ : V, 𝐞 ⟪ξ, x⟫ • c (ξ - h) = 𝐞 ⟪ξ - h, x⟫ • c (ξ - h) := by
    intro ξ
    rw [inner_sub_left, hn, AddChar.map_sub_eq_div, he, div_one]
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp_rw [key]
  exact integral_sub_right_eq_self (fun η => 𝐞 ⟪η, x⟫ • c η) h

/-- If `c₁ + c₂ + c₃ = 0` and `⟪v_j, x⟫ ∈ ℤ`, then `𝓕⁻(∑_j c_j(· - v_j))(x) = 0`. -/
lemma fourierInv_three_translates_eq_zero {c₁ c₂ c₃ : V → ℂ} (h₁ : Integrable c₁)
    (h₂ : Integrable c₂) (h₃ : Integrable c₃) (hsum : ∀ η, c₁ η + c₂ η + c₃ η = 0)
    {v₁ v₂ v₃ x : V} {n₁ n₂ n₃ : ℤ} (hn₁ : ⟪v₁, x⟫ = n₁) (hn₂ : ⟪v₂, x⟫ = n₂)
    (hn₃ : ⟪v₃, x⟫ = n₃) :
    𝓕⁻ (fun ξ => c₁ (ξ - v₁) + c₂ (ξ - v₂) + c₃ (ξ - v₃)) x = 0 := by
  have hsplit : (fun ξ => c₁ (ξ - v₁) + c₂ (ξ - v₂) + c₃ (ξ - v₃)) =
      (fun ξ => c₁ (ξ - v₁)) + (fun ξ => c₂ (ξ - v₂)) + (fun ξ => c₃ (ξ - v₃)) := rfl
  have hz : 𝓕⁻ (c₁ + c₂ + c₃) x = 0 := by
    have h0 : c₁ + c₂ + c₃ = 0 := funext hsum
    rw [h0, Real.fourierInv_eq]
    simp
  rw [fourierInv_add_fun (h₁.add h₂) h₃, fourierInv_add_fun h₁ h₂] at hz
  rw [hsplit, fourierInv_add_fun ((h₁.comp_sub_right v₁).add (h₂.comp_sub_right v₂))
    (h₃.comp_sub_right v₃), fourierInv_add_fun (h₁.comp_sub_right v₁) (h₂.comp_sub_right v₂)]
  simp only [Pi.add_apply] at hz ⊢
  rw [fourierInv_comp_sub_eq_of_inner_eq_int c₁ hn₁, fourierInv_comp_sub_eq_of_inner_eq_int c₂ hn₂,
    fourierInv_comp_sub_eq_of_inner_eq_int c₃ hn₃]
  exact hz

/-- The construction behind Remark 7.2, on a general space: a nonzero Schwartz function `f` such
that `f` and `T_m f` vanish at every `x` with `⟪v_j, x⟫ ∈ ℤ` for `j = 1, 2, 3`. -/
theorem exists_schwartz_zeros {m : V → ℂ} (hm : Continuous m) {v₁ v₂ v₃ c : V}
    (φ : ContDiffBump c) {U : Set V} (hU : IsOpen U) (hmU : ContDiffOn ℝ ∞ m U)
    (hUmem : ∀ η ∈ Metric.closedBall c φ.rOut, η + v₁ ∈ U ∧ η + v₂ ∈ U ∧ η + v₃ ∈ U)
    (h₁ : φ (c + v₃ - v₁) = 0) (h₂ : φ (c + v₃ - v₂) = 0)
    (hne : m (c + v₂) - m (c + v₁) ≠ 0) :
    ∃ f : 𝓢(V, ℂ), (⇑f : V → ℂ) ≠ 0 ∧ ∀ x : V, (∃ n : ℤ, ⟪v₁, x⟫ = n) →
      (∃ n : ℤ, ⟪v₂, x⟫ = n) → (∃ n : ℤ, ⟪v₃, x⟫ = n) → f x = 0 ∧ multiplierOp m f x = 0 := by
  have hsm : ∀ w : V, (∀ η ∈ Metric.closedBall c φ.rOut, η + w ∈ U) →
      ∀ η ∈ Metric.closedBall c φ.rOut, ContDiffAt ℝ ∞ (fun η => m (η + w)) η := by
    intro w hw η hη
    exact (hmU.contDiffAt (hU.mem_nhds (hw η hη))).comp η (contDiffAt_id.add contDiffAt_const)
  have hsm₁ := hsm v₁ fun η hη => (hUmem η hη).1
  have hsm₂ := hsm v₂ fun η hη => (hUmem η hη).2.1
  have hsm₃ := hsm v₃ fun η hη => (hUmem η hη).2.2
  set a₁ := piece φ m v₃ v₂ with ha₁
  set a₂ := piece φ m v₁ v₃ with ha₂
  set a₃ := piece φ m v₂ v₁ with ha₃
  have hs₁ : ContDiff ℝ ∞ a₁ := contDiff_piece φ hsm₃ hsm₂
  have hs₂ : ContDiff ℝ ∞ a₂ := contDiff_piece φ hsm₁ hsm₃
  have hs₃ : ContDiff ℝ ∞ a₃ := contDiff_piece φ hsm₂ hsm₁
  have hc₁ : HasCompactSupport a₁ := hasCompactSupport_piece φ _ _ _
  have hc₂ : HasCompactSupport a₂ := hasCompactSupport_piece φ _ _ _
  have hc₃ : HasCompactSupport a₃ := hasCompactSupport_piece φ _ _ _
  -- the Fourier transform `f̂ = F` of the function `f`
  set F : V → ℂ := fun ξ => a₁ (ξ - v₁) + a₂ (ξ - v₂) + a₃ (ξ - v₃) with hF
  have hFs : ContDiff ℝ ∞ F :=
    ((hs₁.comp (contDiff_id.sub contDiff_const)).add
      (hs₂.comp (contDiff_id.sub contDiff_const))).add
      (hs₃.comp (contDiff_id.sub contDiff_const))
  have hFc : HasCompactSupport F :=
    ((hc₁.comp_homeomorph (Homeomorph.subRight v₁)).add
      (hc₂.comp_homeomorph (Homeomorph.subRight v₂))).add
      (hc₃.comp_homeomorph (Homeomorph.subRight v₃))
  set FS : 𝓢(V, ℂ) := hFc.toSchwartzMap hFs
  set f : 𝓢(V, ℂ) := 𝓕⁻ FS with hf
  have h𝓕 : 𝓕 (⇑f : V → ℂ) = F := by
    rw [← SchwartzMap.fourier_coe, hf, FourierInvPair.fourier_fourierInv_eq]
    rfl
  refine ⟨f, ?_, ?_⟩
  · -- `f ≠ 0`, since `f̂(c + v₃) = m(c + v₂) - m(c + v₁) ≠ 0`
    intro h0
    have hF0 : F = 0 := by
      rw [← h𝓕, h0]
      ext ξ
      simp [Real.fourier_eq]
    have hval := congrFun hF0 (c + v₃)
    have e₃ : c + v₃ - v₃ = c := add_sub_cancel_right c v₃
    have o₃ : φ c = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    simp only [F, ha₁, ha₂, ha₃, piece, e₃, h₁, h₂, o₃, Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, zero_add, Pi.zero_apply] at hval
    exact hne hval
  · rintro x ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ ⟨n₃, hn₃⟩
    have hF0 : 𝓕⁻ F x = 0 := fourierInv_three_translates_eq_zero
      (hs₁.continuous.integrable_of_hasCompactSupport hc₁)
      (hs₂.continuous.integrable_of_hasCompactSupport hc₂)
      (hs₃.continuous.integrable_of_hasCompactSupport hc₃)
      (fun η => by simp only [ha₁, ha₂, ha₃, piece]; ring) hn₁ hn₂ hn₃
    refine ⟨?_, ?_⟩
    · rw [hf, SchwartzMap.fourierInv_coe]
      exact hF0
    · -- `T_m f(x) = 𝓕⁻(m F)(x) = 0`, by the second equation of (5.6)
      set b₁ : V → ℂ := fun η => m (η + v₁) * a₁ η
      set b₂ : V → ℂ := fun η => m (η + v₂) * a₂ η
      set b₃ : V → ℂ := fun η => m (η + v₃) * a₃ η
      have hint : ∀ (a : V → ℂ) (w : V), ContDiff ℝ ∞ a → HasCompactSupport a →
          Integrable (fun η => m (η + w) * a η) := by
        intro a w ha hca
        exact ((hm.comp (continuous_id.add continuous_const)).mul
          ha.continuous).integrable_of_hasCompactSupport hca.mul_left
      have hmF : (fun ξ => m ξ * F ξ) =
          fun ξ => b₁ (ξ - v₁) + b₂ (ξ - v₂) + b₃ (ξ - v₃) := by
        funext ξ
        simp only [b₁, b₂, b₃, F, sub_add_cancel]
        ring
      show 𝓕⁻ (fun ξ => m ξ * 𝓕 (⇑f : V → ℂ) ξ) x = 0
      rw [h𝓕, hmF]
      exact fourierInv_three_translates_eq_zero (hint a₁ v₁ hs₁ hc₁) (hint a₂ v₂ hs₂ hc₂)
        (hint a₃ v₃ hs₃ hc₃) (fun η => by simp only [ha₁, ha₂, ha₃, piece]; ring) hn₁ hn₂ hn₃

end General

section Lattice

variable {d : ℕ}

/-- The coordinates `Mᵀ ξ` of `ξ` in the basis `(M^{-t} e_i)_i` of the dual lattice `Λ^*`. -/
def dualCoord (M : GL (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  ((M : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec (WithLp.ofLp ξ)

lemma dualCoord_toLp (M : GL (Fin d) ℝ) (q : Fin d → ℝ) :
    dualCoord M (WithLp.toLp 2
      ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec q)) = q := by
  rw [dualCoord, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, M.inv_mul,
    Matrix.transpose_one, Matrix.one_mulVec]

lemma toLp_dualCoord (M : GL (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2
      ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec (dualCoord M ξ)) = ξ := by
  rw [dualCoord, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, M.mul_inv, Matrix.transpose_one,
    Matrix.one_mulVec, WithLp.toLp_ofLp]

lemma dualCoord_add (M : GL (Fin d) ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) :
    dualCoord M (ξ + η) = dualCoord M ξ + dualCoord M η := by
  simp only [dualCoord, WithLp.ofLp_add, Matrix.mulVec_add]

lemma dualCoord_sub (M : GL (Fin d) ℝ) (ξ η : EuclideanSpace ℝ (Fin d)) :
    dualCoord M (ξ - η) = dualCoord M ξ - dualCoord M η := by
  simp only [dualCoord, WithLp.ofLp_sub, Matrix.mulVec_sub]

lemma dualCoord_zero (M : GL (Fin d) ℝ) : dualCoord M 0 = 0 := by
  simp only [dualCoord, WithLp.ofLp_zero, Matrix.mulVec_zero]

lemma continuous_dualCoord (M : GL (Fin d) ℝ) (i : Fin d) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin d) => dualCoord M ξ i := by
  simp only [dualCoord]
  exact (continuous_apply i).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))

/-- `⟪v, x⟫ ∈ ℤ` for `v ∈ Λ^*` and `x ∈ M ℤ^d`. -/
lemma inner_eq_int_of_mem (M : GL (Fin d) ℝ) {v x : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ dualLattice M) (hx : x ∈ latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) :
    ∃ n : ℤ, ⟪v, x⟫ = n := by
  obtain ⟨k', rfl⟩ := hv
  obtain ⟨k, rfl⟩ := hx
  refine ⟨∑ i, k' i * k i, ?_⟩
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, M.inv_mul, Matrix.vecMul_one]
  push_cast
  simp [dotProduct]

/-- Two points of `Q_M` differing by an element of `Λ^* - Λ^*` coincide. -/
lemma eq_of_mem_fundamentalDomain (M : GL (Fin d) ℝ) {ξ u w : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ fundamentalDomain M) (hξ' : ξ + (u - w) ∈ fundamentalDomain M)
    (hu : u ∈ dualLattice M) (hw : w ∈ dualLattice M) : u = w := by
  obtain ⟨q, hq, rfl⟩ := hξ
  obtain ⟨q', hq', hq'eq⟩ := hξ'
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨k', rfl⟩ := hw
  have hcoord := congrArg (dualCoord M) hq'eq
  simp only [dualCoord_add, dualCoord_sub, dualCoord_toLp] at hcoord
  have hk : k = k' := by
    funext i
    have hi := congrFun hcoord i
    simp only [Pi.add_apply, Pi.sub_apply] at hi
    have h3 : ((k i - k' i : ℤ) : ℝ) < 1 := by push_cast; linarith [(hq i).1, (hq' i).2]
    have h4 : (-1 : ℝ) < ((k i - k' i : ℤ) : ℝ) := by push_cast; linarith [(hq i).2, (hq' i).1]
    have h3' : k i - k' i < 1 := by exact_mod_cast h3
    have h4' : -1 < k i - k' i := by exact_mod_cast h4
    omega
  rw [hk]

/-- The open box `M^{-t} (0,1)^d` is open. -/
lemma isOpen_box (M : GL (Fin d) ℝ) :
    IsOpen {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < dualCoord M ξ i ∧ dualCoord M ξ i < 1} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_dualCoord M i)).and
      (isOpen_lt (continuous_dualCoord M i) continuous_const)

/-- The open box `M^{-t} (0,1)^d` lies in the interior of `Q_M`. -/
lemma box_subset_interior (M : GL (Fin d) ℝ) :
    {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < dualCoord M ξ i ∧ dualCoord M ξ i < 1} ⊆
      interior (fundamentalDomain M) :=
  interior_maximal (fun ξ hξ => ⟨dualCoord M ξ, fun i => ⟨(hξ i).1.le, (hξ i).2⟩,
    (toLp_dualCoord M ξ).symm⟩) (isOpen_box M)

end Lattice

end Multipliers

/-- **Remark 7.2** (`rem:7.2`). Let `m : ℝ^d → ℂ` be continuous and polynomially bounded,
`M ∈ GL_d(ℝ)`. Assume there are distinct `v₁, v₂, v₃ ∈ Λ^*` and a nonempty open `O ⋐ int(Q_M)` such
that `m` is `C^∞` on a neighbourhood of `⋃_j (Ō + v_j)` and `m(ξ + v₂) - m(ξ + v₁) ≠ 0` on `Ō`.
Then `(M ℤ^d, M ℤ^d)` is a `NUP_{T_m}` for `𝒮(ℝ^d)`. -/
theorem remark_7_2 {d : ℕ} (hd : 1 ≤ d) (M : GL (Fin d) ℝ) {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : Continuous m) (hpoly : ∃ (C : ℝ) (N : ℕ), ∀ ξ, ‖m ξ‖ ≤ C * (1 + ‖ξ‖) ^ N)
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin d)}
    (hv : v₁ ∈ dualLattice M ∧ v₂ ∈ dualLattice M ∧ v₃ ∈ dualLattice M)
    (hdistinct : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOc : IsCompact (closure O)) (hOQ : closure O ⊆ interior (fundamentalDomain M))
    (hsmooth : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
      (∀ ξ ∈ closure O, ξ + v₁ ∈ U ∧ ξ + v₂ ∈ U ∧ ξ + v₃ ∈ U) ∧ ContDiffOn ℝ ∞ m U)
    (hne : ∀ ξ ∈ closure O, m (ξ + v₂) - m (ξ + v₁) ≠ 0) :
    IsNonUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin d))) (multiplierOp m)
      (latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) (latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) := by
  -- `hd`, `hpoly` and `hOc` are not needed: the Fourier transform of `f` has compact support
  obtain ⟨U, hU, hUmem, hmU⟩ := hsmooth
  -- a bump function `φ` centred at a point `c ∈ O`, supported in `O`
  obtain ⟨c, hc⟩ := hOne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO c hc
  let φ : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hφO : Metric.closedBall c φ.rOut ⊆ O :=
    (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hball
  have hOQ' : O ⊆ fundamentalDomain M := subset_closure.trans (hOQ.trans interior_subset)
  have hφ0 : ∀ η, η ∉ O → φ η = 0 := by
    intro η hη
    refine φ.zero_of_le_dist ?_
    by_contra h
    exact hη (hφO (Metric.mem_closedBall.2 (not_le.1 h).le))
  -- the translates `O + v_j` are pairwise disjoint
  have hout : ∀ {u w}, u ∈ dualLattice M → w ∈ dualLattice M → u ≠ w → c + u - w ∉ O := by
    intro u w hu hw huw hmem
    refine huw (Multipliers.eq_of_mem_fundamentalDomain M (hOQ' hc) ?_ hu hw)
    rw [← add_sub_assoc]
    exact hOQ' hmem
  obtain ⟨f, hf0, hfz⟩ := Multipliers.exists_schwartz_zeros hm φ hU hmU
    (fun η hη => hUmem η (subset_closure (hφO hη)))
    (hφ0 _ (hout hv.2.2 hv.1 hdistinct.2.1.symm)) (hφ0 _ (hout hv.2.2 hv.2.1 hdistinct.2.2.symm))
    (hne c (subset_closure hc))
  intro hUP
  have hz : ∀ x ∈ latticeSet (M : Matrix (Fin d) (Fin d) ℝ),
      f x = 0 ∧ multiplierOp m f x = 0 :=
    fun x hx => hfz x (Multipliers.inner_eq_int_of_mem M hv.1 hx)
      (Multipliers.inner_eq_int_of_mem M hv.2.1 hx) (Multipliers.inner_eq_int_of_mem M hv.2.2 hx)
  exact hf0 (hUP f ⟨f, rfl⟩ (fun x hx => (hz x hx).1) (fun x hx => (hz x hx).2))

namespace Multipliers

/-- Data for Remark 7.2: `v_j = M^{-t}(j e₁)` and a small ball `O ⋐ int(Q_M)` on whose closure
`ξ + v_j ≠ 0` and `|ξ + v₂| ≠ |ξ + v₁|`. -/
lemma exists_remark_data {d : ℕ} (hd : 1 ≤ d) (M : GL (Fin d) ℝ) :
    ∃ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin d),
      (v₁ ∈ dualLattice M ∧ v₂ ∈ dualLattice M ∧ v₃ ∈ dualLattice M) ∧
      (v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) ∧
      ∃ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O ∧ O.Nonempty ∧ IsCompact (closure O) ∧
        closure O ⊆ interior (fundamentalDomain M) ∧
        ∀ ξ ∈ closure O, (ξ + v₁ ≠ 0 ∧ ξ + v₂ ≠ 0 ∧ ξ + v₃ ≠ 0) ∧ ‖ξ + v₂‖ ≠ ‖ξ + v₁‖ := by
  set i₀ : Fin d := ⟨0, hd⟩
  let dv : ℤ → EuclideanSpace ℝ (Fin d) := fun j =>
    WithLp.toLp 2 ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec
      (fun i => ((Pi.single i₀ j : Fin d → ℤ) i : ℝ)))
  have hdv_mem : ∀ j, dv j ∈ dualLattice M := fun j => ⟨Pi.single i₀ j, rfl⟩
  have hdv_coord : ∀ j : ℤ, dualCoord M (dv j) i₀ = j := by
    intro j
    simp only [dv, dualCoord_toLp, Pi.single_eq_same]
  have hdv_ne : ∀ j j' : ℤ, j ≠ j' → dv j ≠ dv j' := by
    intro j j' hjj' h
    have h' := congrArg (fun ξ => dualCoord M ξ i₀) h
    simp only [hdv_coord] at h'
    exact hjj' (by exact_mod_cast h')
  have hcP : WithLp.toLp 2 ((((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ).mulVec
      (fun _ => (1 / 2 : ℝ))) ∈
      {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < dualCoord M ξ i ∧ dualCoord M ξ i < 1} := by
    simp only [Set.mem_ofPred_eq, dualCoord_toLp]
    norm_num
  obtain ⟨c, hcP', hcne⟩ := exists_mem_norm_add_ne (isOpen_box M) hcP (hdv_ne 1 2 (by norm_num))
  have hWopen : IsOpen ({ξ : EuclideanSpace ℝ (Fin d) |
      ∀ i, 0 < dualCoord M ξ i ∧ dualCoord M ξ i < 1} ∩ {ξ | ‖ξ + dv 2‖ ≠ ‖ξ + dv 1‖}) :=
    (isOpen_box M).inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWopen c ⟨hcP', hcne⟩
  have hcl : closure (Metric.ball c (ε / 2)) = Metric.closedBall c (ε / 2) :=
    closure_ball c (by positivity)
  have hsub : Metric.closedBall c (ε / 2) ⊆ {ξ : EuclideanSpace ℝ (Fin d) |
      ∀ i, 0 < dualCoord M ξ i ∧ dualCoord M ξ i < 1} ∩ {ξ | ‖ξ + dv 2‖ ≠ ‖ξ + dv 1‖} :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  refine ⟨dv 1, dv 2, dv 3, ⟨hdv_mem 1, hdv_mem 2, hdv_mem 3⟩,
    ⟨hdv_ne 1 2 (by norm_num), hdv_ne 1 3 (by norm_num), hdv_ne 2 3 (by norm_num)⟩,
    Metric.ball c (ε / 2), Metric.isOpen_ball, ⟨c, Metric.mem_ball_self (by positivity)⟩, ?_, ?_,
    ?_⟩
  · rw [hcl]
    exact isCompact_closedBall c (ε / 2)
  · rw [hcl]
    exact fun ξ hξ => box_subset_interior M (hsub hξ).1
  · rw [hcl]
    intro ξ hξ
    have hξW := hsub hξ
    have hpos : 0 < dualCoord M ξ i₀ := (hξW.1 i₀).1
    have hne0 : ∀ j : ℤ, 0 ≤ j → ξ + dv j ≠ 0 := by
      intro j hj h
      have h' := congrArg (fun ξ => dualCoord M ξ i₀) h
      simp only [dualCoord_add, Pi.add_apply, hdv_coord, dualCoord_zero, Pi.zero_apply] at h'
      have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    exact ⟨⟨hne0 1 (by norm_num), hne0 2 (by norm_num), hne0 3 (by norm_num)⟩, hξW.2⟩

end Multipliers

/-- **§7.1.1** (shifted fractional Laplacian): for `s, λ > 0` and `m(ξ) = (|ξ|² + λ)^s`, Remark 7.2
applies: `(M ℤ^d, M ℤ^d)` is a `NUP` for `(-Δ + λ)^s` on `𝒮(ℝ^d)`. -/
theorem example_7_1_1 {d : ℕ} (hd : 1 ≤ d) (M : GL (Fin d) ℝ) {s lam : ℝ} (hs : 0 < s)
    (hlam : 0 < lam) :
    IsNonUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin d)))
      (multiplierOp (fun ξ => (((‖ξ‖ ^ 2 + lam) ^ s : ℝ) : ℂ)))
      (latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) (latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨v₁, v₂, v₃, hv, hdist, O, hO, hOne, hOc, hOQ, hprop⟩ :=
    Multipliers.exists_remark_data hd M
  have hpos : ∀ ξ : EuclideanSpace ℝ (Fin d), 0 < ‖ξ‖ ^ 2 + lam := fun ξ => by positivity
  refine remark_7_2 hd M ?_ ?_ hv hdist hO hOne hOc hOQ
    ⟨Set.univ, isOpen_univ, fun _ _ => ⟨trivial, trivial, trivial⟩, ?_⟩ ?_
  · exact Complex.continuous_ofReal.comp
      (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ => Or.inr hs.le)
  · refine ⟨(1 + lam) ^ ⌈s⌉₊, 2 * ⌈s⌉₊, fun ξ => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hpos ξ).le _)]
    have h1 : ‖ξ‖ ^ 2 + lam ≤ (1 + lam) * (1 + ‖ξ‖) ^ 2 := by
      nlinarith [norm_nonneg ξ, mul_nonneg hlam.le (norm_nonneg ξ),
        mul_nonneg hlam.le (sq_nonneg ‖ξ‖)]
    have h2 : 1 ≤ (1 + lam) * (1 + ‖ξ‖) ^ 2 := by
      have h3 : 1 ≤ (1 + ‖ξ‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg ξ])
      nlinarith
    calc (‖ξ‖ ^ 2 + lam) ^ s ≤ ((1 + lam) * (1 + ‖ξ‖) ^ 2) ^ s :=
          Real.rpow_le_rpow (hpos ξ).le h1 hs.le
      _ ≤ ((1 + lam) * (1 + ‖ξ‖) ^ 2) ^ (⌈s⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2 (Nat.le_ceil s)
      _ = (1 + lam) ^ ⌈s⌉₊ * (1 + ‖ξ‖) ^ (2 * ⌈s⌉₊) := by
          rw [Real.rpow_natCast, mul_pow, ← pow_mul]
  · exact (Complex.ofRealCLM.contDiff.comp
      (((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne
        fun ξ => (hpos ξ).ne')).contDiffOn
  · intro ξ hξ h
    apply (hprop ξ hξ).2
    simp only [sub_eq_zero, Complex.ofReal_inj] at h
    have h1 := Real.rpow_left_injOn hs.ne' (hpos (ξ + v₂)).le (hpos (ξ + v₁)).le h
    have h2 : ‖ξ + v₂‖ ^ 2 = ‖ξ + v₁‖ ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **§7.1.3** (mixed multipliers): for `s, γ > 0` and `m(ξ) = e^{i|ξ|^{2s}} / (1 + |ξ|²)^{γ/2}`,
Remark 7.2 applies. -/
theorem example_7_1_3 {d : ℕ} (hd : 1 ≤ d) (M : GL (Fin d) ℝ) {s γ : ℝ} (hs : 0 < s)
    (hγ : 0 < γ) :
    IsNonUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin d)))
      (multiplierOp (fun ξ => Complex.exp (Complex.I * ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ)) /
        (((1 + ‖ξ‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ)))
      (latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) (latticeSet (M : Matrix (Fin d) (Fin d) ℝ)) := by
  obtain ⟨v₁, v₂, v₃, hv, hdist, O, hO, hOne, hOc, hOQ, hprop⟩ :=
    Multipliers.exists_remark_data hd M
  have hγ2 : 0 < γ / 2 := by positivity
  have hden : ∀ ξ : EuclideanSpace ℝ (Fin d), 0 < (1 + ‖ξ‖ ^ 2) ^ (γ / 2) :=
    fun ξ => Real.rpow_pos_of_pos (by positivity) _
  have hnorm : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (Complex.I * ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ)) /
        (((1 + ‖ξ‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ)‖ = ((1 + ‖ξ‖ ^ 2) ^ (γ / 2))⁻¹ := by
    intro ξ
    rw [norm_div, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (hden ξ).le, one_div]
  refine remark_7_2 hd M ?_ ⟨1, 0, fun ξ => ?_⟩ hv hdist hO hOne hOc hOQ
    ⟨{0}ᶜ, isOpen_compl_singleton, fun ξ hξ => (hprop ξ hξ).1, ?_⟩ ?_
  · refine Continuous.div ?_ ?_ fun ξ => Complex.ofReal_ne_zero.2 (hden ξ).ne'
    · exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((Real.continuous_rpow_const (by positivity)).comp continuous_norm)))
    · exact Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ => Or.inr hγ2.le)
  · refine (hnorm ξ).le.trans ?_
    rw [pow_zero, mul_one]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) hγ2.le)
  · intro ξ hξ
    have hξ0 : ξ ≠ 0 := hξ
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (2 * s)) ξ :=
      (contDiffAt_norm ℝ hξ0).rpow_const_of_ne (norm_ne_zero_iff.2 hξ0)
    have h2 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (Complex.I * ((‖x‖ ^ (2 * s) : ℝ) : ℂ))) ξ :=
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h1)).cexp
    have h3 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => (1 + ‖x‖ ^ 2) ^ (γ / 2)) :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x => by positivity
    have h4 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) =>
        (((1 + ‖x‖ ^ 2) ^ (γ / 2) : ℝ) : ℂ)) ξ :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h3.contDiffAt
    have h5 := h2.mul (h4.fun_inv (Complex.ofReal_ne_zero.2 (hden ξ).ne'))
    simpa only [div_eq_mul_inv] using h5
  · intro ξ hξ h
    apply (hprop ξ hξ).2
    rw [sub_eq_zero] at h
    have h1 := congrArg norm h
    simp only [hnorm, _root_.inv_inj] at h1
    have h2 := Real.rpow_left_injOn hγ2.ne' (by positivity : (0 : ℝ) ≤ 1 + ‖ξ + v₂‖ ^ 2)
      (by positivity : (0 : ℝ) ≤ 1 + ‖ξ + v₁‖ ^ 2) h1
    have h3 : ‖ξ + v₂‖ ^ 2 = ‖ξ + v₁‖ ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

end FLUP
