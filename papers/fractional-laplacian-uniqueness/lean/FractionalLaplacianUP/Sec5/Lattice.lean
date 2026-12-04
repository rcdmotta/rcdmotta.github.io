import FractionalLaplacianUP.Fourier.Multiplier

/-!
# Section 5.1: bandlimited non-uniqueness on lattices (Theorem 1.3)

For `M ∈ GL_d(ℝ)`, a nonzero `f ∈ 𝒮(ℝ^d)` with `f̂ ∈ C_c^∞` vanishes, together with `(-Δ)^s f`, on
`M ℤ^d`.  Construction: with `v = M^{-t} e₁` (so `⟨Mk, v⟩ = k₁ ∈ ℤ`), take
`f̂(ξ) = ∑_{j=1}^{3} a_j(ξ - j v)`, where `a₃ = φ ∈ C_c^∞(O)` and `a₁, a₂` solve the linear system
(5.6) pointwise; then `f(Mk) = ∫ e^{2πi Mk·ξ} ∑_j a_j(ξ) dξ = 0` and similarly for `(-Δ)^s f`.

## Implementation notes

No fundamental domain is needed: for `⟪v, x⟫ ∈ ℤ` the translation `ξ ↦ ξ - j v` does not change
`𝓕⁻ g (x)`, so `𝓕⁻(∑_j a_j(· - j v))(x) = 𝓕⁻(∑_j a_j)(x)`.  Writing `m_j(η) = |η + j v|^{2s}`, we
use the division-free solution of (5.6) given by the cross product of `(1, 1, 1)` and
`(m₁, m₂, m₃)`: `a₁ = φ (m₃ - m₂)`, `a₂ = φ (m₁ - m₃)`, `a₃ = φ (m₂ - m₁)`, with `φ` a bump
supported in the ball of radius `|v|/2` about `0`.  Then `f̂(3v) = m₂(0) - m₁(0) ≠ 0`.
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-- The class `H = {f ∈ 𝒮(ℝ^d) : f̂ ∈ C_c^∞(ℝ^d)}` of Theorem 1.3. -/
def bandlimitedSchwartz (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℂ) :=
  {f | f ∈ schwartzClass (EuclideanSpace ℝ (Fin d)) ∧ ContDiff ℝ ∞ (𝓕 f) ∧
    HasCompactSupport (𝓕 f)}

/-- The lattice `M ℤ^d ⊆ ℝ^d` for a `d × d` real matrix `M`. -/
def latticeSet {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (fun k : Fin d → ℤ => WithLp.toLp 2 (M.mulVec (fun i => (k i : ℝ))))

/-! ### The Fourier-side construction -/

section Construction

variable {V : Type*} [NormedAddCommGroup V]

/-- The weight `ξ ↦ |ξ|^{2s}` of `(-Δ)^s` on the Fourier side, as a complex-valued function. -/
private def fracWeight (s : ℝ) (ξ : V) : ℂ := ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ)

private lemma continuous_fracWeight {s : ℝ} (hs : 0 ≤ s) : Continuous (fracWeight (V := V) s) :=
  Complex.continuous_ofReal.comp ((Real.continuous_rpow_const (by linarith)).comp continuous_norm)

variable [InnerProductSpace ℝ V]

private lemma contDiffAt_fracWeight (s : ℝ) {ξ : V} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fracWeight s) ξ := by
  have h1 : ContDiffAt ℝ ∞ (fun x : V => ‖x‖) ξ := contDiffAt_norm ℝ hξ
  have h2 : ContDiffAt ℝ ∞ (fun x : V => ‖x‖ ^ (2 * s)) ξ :=
    h1.rpow_const_of_ne (norm_ne_zero_iff.2 hξ)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h2

/-- A product `φ g` is smooth if `φ` is smooth and `g` is smooth at every point of `tsupport φ`. -/
private lemma contDiff_mul_of_contDiffAt_tsupport {φ g : V → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hg : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ g x) : ContDiff ℝ ∞ (fun x => φ x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact hφ.contDiffAt.mul (hg x hx)
  · have h0 : (fun y => φ y * g y) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The pieces `η ↦ φ(η) (|η + a|^{2s} - |η + b|^{2s})` of the construction. -/
private def bumpPiece (s : ℝ) (φ : ContDiffBump (0 : V)) (a b : V) (η : V) : ℂ :=
  ((φ η : ℝ) : ℂ) * (fracWeight s (η + a) - fracWeight s (η + b))

/-- `bumpPiece` is smooth as soon as `-a` and `-b` lie outside the support of the bump. -/
private lemma contDiff_bumpPiece (s : ℝ) (φ : ContDiffBump (0 : V)) {a b : V}
    (ha : φ.rOut < ‖a‖) (hb : φ.rOut < ‖b‖) : ContDiff ℝ ∞ (bumpPiece s φ a b) := by
  have hφ : ContDiff ℝ ∞ (fun x => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hne : ∀ η ∈ tsupport (fun x => ((φ x : ℝ) : ℂ)), ∀ c : V, φ.rOut < ‖c‖ → η + c ≠ 0 := by
    intro η hη c hc h
    have h1 := tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero φ hη
    rw [φ.tsupport_eq, mem_closedBall_zero_iff] at h1
    have h2 : c = -η := eq_neg_of_add_eq_zero_right h
    rw [h2, norm_neg] at hc
    linarith
  refine contDiff_mul_of_contDiffAt_tsupport hφ fun η hη => ?_
  exact ((contDiffAt_fracWeight s (hne η hη a ha)).comp η
    (contDiff_id.add contDiff_const).contDiffAt).sub
    ((contDiffAt_fracWeight s (hne η hη b hb)).comp η (contDiff_id.add contDiff_const).contDiffAt)

variable [FiniteDimensional ℝ V]

private lemma hasCompactSupport_bumpPiece (s : ℝ) (φ : ContDiffBump (0 : V)) (a b : V) :
    HasCompactSupport (bumpPiece s φ a b) := by
  have h : HasCompactSupport (fun x => ((φ x : ℝ) : ℂ)) :=
    φ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  exact h.mul_right

variable [MeasurableSpace V] [BorelSpace V]

/-- Translating the argument by `h` with `⟪h, x⟫ ∈ ℤ` does not change `𝓕⁻ c` at `x`. -/
private lemma fourierInv_comp_sub_eq_of_inner_eq_int (c : V → ℂ) {h x : V} {m : ℤ}
    (hm : ⟪h, x⟫ = m) : 𝓕⁻ (fun ξ => c (ξ - h)) x = 𝓕⁻ c x := by
  have he : 𝐞 (m : ℝ) = 1 := by
    rw [Real.fourierChar_apply', Circle.exp_two_pi_mul_int]
  have key : ∀ ξ : V, 𝐞 ⟪ξ, x⟫ • c (ξ - h) = 𝐞 ⟪ξ - h, x⟫ • c (ξ - h) := by
    intro ξ
    rw [inner_sub_left, hm, AddChar.map_sub_eq_div, he, div_one]
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp_rw [key]
  exact integral_sub_right_eq_self (fun η => 𝐞 ⟪η, x⟫ • c η) h

/-- If `c₁ + c₂ + c₃ = 0` and `⟪v, x⟫ ∈ ℤ`, then `𝓕⁻(∑_j c_j(· - j v))(x) = 0`. -/
private lemma fourierInv_three_translates_eq_zero {c₁ c₂ c₃ : V → ℂ} (h₁ : Integrable c₁)
    (h₂ : Integrable c₂) (h₃ : Integrable c₃) (hsum : ∀ η, c₁ η + c₂ η + c₃ η = 0)
    {v x : V} {n : ℤ} (hn : ⟪v, x⟫ = n) :
    𝓕⁻ (fun ξ => c₁ (ξ - v) + c₂ (ξ - (2 : ℝ) • v) + c₃ (ξ - (3 : ℝ) • v)) x = 0 := by
  have e1 : 𝓕⁻ (fun ξ => c₁ (ξ - v)) x = 𝓕⁻ c₁ x :=
    fourierInv_comp_sub_eq_of_inner_eq_int c₁ hn
  have e2 : 𝓕⁻ (fun ξ => c₂ (ξ - (2 : ℝ) • v)) x = 𝓕⁻ c₂ x :=
    fourierInv_comp_sub_eq_of_inner_eq_int c₂ (m := 2 * n)
      (by rw [real_inner_smul_left, hn]; push_cast; ring)
  have e3 : 𝓕⁻ (fun ξ => c₃ (ξ - (3 : ℝ) • v)) x = 𝓕⁻ c₃ x :=
    fourierInv_comp_sub_eq_of_inner_eq_int c₃ (m := 3 * n)
      (by rw [real_inner_smul_left, hn]; push_cast; ring)
  have hsplit : (fun ξ => c₁ (ξ - v) + c₂ (ξ - (2 : ℝ) • v) + c₃ (ξ - (3 : ℝ) • v)) =
      (fun ξ => c₁ (ξ - v)) + (fun ξ => c₂ (ξ - (2 : ℝ) • v)) +
        (fun ξ => c₃ (ξ - (3 : ℝ) • v)) := rfl
  have hz : 𝓕⁻ (c₁ + c₂ + c₃) x = 0 := by
    have h0 : c₁ + c₂ + c₃ = 0 := funext hsum
    rw [h0, Real.fourierInv_eq]
    simp
  rw [fourierInv_add_fun (h₁.add h₂) h₃, fourierInv_add_fun h₁ h₂] at hz
  rw [hsplit, fourierInv_add_fun ((h₁.comp_sub_right v).add (h₂.comp_sub_right _))
    (h₃.comp_sub_right _), fourierInv_add_fun (h₁.comp_sub_right v) (h₂.comp_sub_right _)]
  simp only [Pi.add_apply] at hz ⊢
  rw [e1, e2, e3]
  exact hz

/-- The construction of Section 5.1: for `v ≠ 0` there is a nonzero Schwartz function `f` with
`𝓕 f ∈ C_c^∞` such that `f` and `(-Δ)^s f` vanish at every `x` with `⟪v, x⟫ ∈ ℤ`. -/
theorem exists_schwartz_lattice_zeros {s : ℝ} (hs : 0 < s) {v : V} (hv : v ≠ 0) :
    ∃ f : 𝓢(V, ℂ), (⇑f : V → ℂ) ≠ 0 ∧ ContDiff ℝ ∞ (𝓕 (⇑f : V → ℂ)) ∧
      HasCompactSupport (𝓕 (⇑f : V → ℂ)) ∧
      ∀ x : V, ∀ n : ℤ, ⟪v, x⟫ = n → f x = 0 ∧ fracLap s f x = 0 := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- the bump `φ`, supported in the closed ball of radius `|v|/2` about `0`
  let φ : ContDiffBump (0 : V) := ⟨‖v‖ / 4, ‖v‖ / 2, by positivity, by linarith⟩
  have hrOut : φ.rOut = ‖v‖ / 2 := rfl
  have h1 : φ.rOut < ‖v‖ := by rw [hrOut]; linarith
  have h2 : φ.rOut < ‖(2 : ℝ) • v‖ := by rw [hrOut, norm_smul]; norm_num; linarith
  have h3 : φ.rOut < ‖(3 : ℝ) • v‖ := by rw [hrOut, norm_smul]; norm_num; linarith
  -- the coefficients `a_j`, solving (5.6) pointwise
  set a₁ := bumpPiece s φ ((3 : ℝ) • v) ((2 : ℝ) • v) with ha₁
  set a₂ := bumpPiece s φ v ((3 : ℝ) • v) with ha₂
  set a₃ := bumpPiece s φ ((2 : ℝ) • v) v with ha₃
  have hs₁ : ContDiff ℝ ∞ a₁ := contDiff_bumpPiece s φ h3 h2
  have hs₂ : ContDiff ℝ ∞ a₂ := contDiff_bumpPiece s φ h1 h3
  have hs₃ : ContDiff ℝ ∞ a₃ := contDiff_bumpPiece s φ h2 h1
  have hc₁ : HasCompactSupport a₁ := hasCompactSupport_bumpPiece s φ _ _
  have hc₂ : HasCompactSupport a₂ := hasCompactSupport_bumpPiece s φ _ _
  have hc₃ : HasCompactSupport a₃ := hasCompactSupport_bumpPiece s φ _ _
  -- the Fourier transform `f̂ = F` of the function `f`
  set F : V → ℂ := fun ξ => a₁ (ξ - v) + a₂ (ξ - (2 : ℝ) • v) + a₃ (ξ - (3 : ℝ) • v)
  have hFs : ContDiff ℝ ∞ F :=
    ((hs₁.comp (contDiff_id.sub contDiff_const)).add
      (hs₂.comp (contDiff_id.sub contDiff_const))).add
      (hs₃.comp (contDiff_id.sub contDiff_const))
  have hFc : HasCompactSupport F :=
    ((hc₁.comp_homeomorph (Homeomorph.subRight v)).add
      (hc₂.comp_homeomorph (Homeomorph.subRight _))).add
      (hc₃.comp_homeomorph (Homeomorph.subRight _))
  set FS : 𝓢(V, ℂ) := hFc.toSchwartzMap hFs
  set f : 𝓢(V, ℂ) := 𝓕⁻ FS with hf
  have h𝓕 : 𝓕 (⇑f : V → ℂ) = F := by
    rw [← SchwartzMap.fourier_coe, hf, FourierInvPair.fourier_fourierInv_eq]
    rfl
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · -- `f ≠ 0`, since `f̂(3v) = |2v|^{2s} - |v|^{2s} ≠ 0`
    intro h0
    have hF0 : F = 0 := by
      rw [← h𝓕, h0]
      ext ξ
      simp [Real.fourier_eq]
    have e1 : (3 : ℝ) • v - v = (2 : ℝ) • v := by module
    have e2 : (3 : ℝ) • v - (2 : ℝ) • v = v := by module
    have z1 : φ ((2 : ℝ) • v) = 0 := φ.zero_of_le_dist (by rw [dist_zero_right]; exact h2.le)
    have z2 : φ v = 0 := φ.zero_of_le_dist (by rw [dist_zero_right]; exact h1.le)
    have o3 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    have hlt : ‖v‖ ^ (2 * s) < ‖(2 : ℝ) • v‖ ^ (2 * s) := by
      apply Real.rpow_lt_rpow (norm_nonneg _) _ (by linarith)
      rw [norm_smul]; norm_num; linarith
    have hval := congrFun hF0 ((3 : ℝ) • v)
    simp only [F, e1, e2, sub_self, ha₁, ha₂, ha₃, bumpPiece, z1, z2, o3, zero_add,
      fracWeight, Pi.zero_apply, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
      sub_eq_zero, Complex.ofReal_inj] at hval
    linarith
  · rw [h𝓕]; exact hFs
  · rw [h𝓕]; exact hFc
  · intro x n hn
    -- `f(x) = 𝓕⁻ F (x) = 0`, by the first equation of (5.6)
    have hF0 : 𝓕⁻ F x = 0 := fourierInv_three_translates_eq_zero
      (hs₁.continuous.integrable_of_hasCompactSupport hc₁)
      (hs₂.continuous.integrable_of_hasCompactSupport hc₂)
      (hs₃.continuous.integrable_of_hasCompactSupport hc₃)
      (fun η => by simp only [ha₁, ha₂, ha₃, bumpPiece]; ring) hn
    refine ⟨?_, ?_⟩
    · rw [hf, SchwartzMap.fourierInv_coe]
      exact hF0
    · -- `(-Δ)^s f(x) = 𝓕⁻(|ξ|^{2s} F)(x) = 0`, by the second equation of (5.6)
      set b₁ : V → ℂ := fun η => fracWeight s (η + v) * a₁ η
      set b₂ : V → ℂ := fun η => fracWeight s (η + (2 : ℝ) • v) * a₂ η
      set b₃ : V → ℂ := fun η => fracWeight s (η + (3 : ℝ) • v) * a₃ η
      have hint : ∀ (a : V → ℂ) (w : V), ContDiff ℝ ∞ a → HasCompactSupport a →
          Integrable (fun η => fracWeight s (η + w) * a η) := by
        intro a w ha hca
        exact (((continuous_fracWeight hs.le).comp (continuous_id.add continuous_const)).mul
          ha.continuous).integrable_of_hasCompactSupport hca.mul_left
      have hmF : (fun ξ => ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * F ξ) =
          fun ξ => b₁ (ξ - v) + b₂ (ξ - (2 : ℝ) • v) + b₃ (ξ - (3 : ℝ) • v) := by
        funext ξ
        simp only [b₁, b₂, b₃, F, sub_add_cancel]
        unfold fracWeight
        ring
      show 𝓕⁻ (fun ξ => ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕 (⇑f : V → ℂ) ξ) x = 0
      rw [h𝓕, hmF]
      exact fourierInv_three_translates_eq_zero (hint a₁ v hs₁ hc₁) (hint a₂ _ hs₂ hc₂)
        (hint a₃ _ hs₃ hc₃) (fun η => by simp only [ha₁, ha₂, ha₃, bumpPiece]; ring) hn

end Construction

/-- For `M ∈ GL_d(ℝ)` and `d ≥ 1`, the vector `v = M^{-t} e₁` is nonzero and satisfies
`⟪v, M k⟫ = k₁ ∈ ℤ` for every `k ∈ ℤ^d`. -/
lemma exists_dual_lattice_vector {d : ℕ} (hd : 1 ≤ d) (M : GL (Fin d) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ ∀ k : Fin d → ℤ, ∃ n : ℤ,
      ⟪v, WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec (fun i => (k i : ℝ)))⟫ = n := by
  set i₀ : Fin d := ⟨0, hd⟩
  set w : Fin d → ℝ := Pi.single i₀ 1
  set v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (Matrix.vecMul w ((M⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
  have hinner : ∀ k : Fin d → ℤ,
      ⟪v, WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ).mulVec (fun i => (k i : ℝ)))⟫ =
        (k i₀ : ℝ) := by
    intro k
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, M.inv_mul, Matrix.vecMul_one, single_dotProduct, one_mul]
  refine ⟨v, ?_, fun k => ⟨k i₀, hinner k⟩⟩
  intro h0
  have h1 := hinner (Pi.single i₀ 1)
  rw [h0, inner_zero_left] at h1
  simp at h1

/-- **Theorem 1.3** (`thm:BL-nup`). Let `s > 0`, `M ∈ GL_d(ℝ)` (`d ≥ 1`) and
`H = {f ∈ 𝒮(ℝ^d) : f̂ ∈ C_c^∞(ℝ^d)}`. Then `(M ℤ^d, M ℤ^d)` is a `NUP_s` for `H`. -/
theorem theorem_1_3 {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (M : GL (Fin d) ℝ) :
    IsNonUniquenessPair (bandlimitedSchwartz d) (fracLap s) (latticeSet (M : Matrix _ _ ℝ))
      (latticeSet (M : Matrix _ _ ℝ)) := by
  obtain ⟨v, hv, hint⟩ := exists_dual_lattice_vector hd M
  obtain ⟨f, hf0, hfs, hfc, hzero⟩ := exists_schwartz_lattice_zeros hs hv
  intro hUP
  refine hf0 (hUP f ⟨⟨f, rfl⟩, hfs, hfc⟩ ?_ ?_)
  · rintro x ⟨k, rfl⟩
    obtain ⟨n, hn⟩ := hint k
    exact (hzero _ n hn).1
  · rintro x ⟨k, rfl⟩
    obtain ⟨n, hn⟩ := hint k
    exact (hzero _ n hn).2

end FLUP
