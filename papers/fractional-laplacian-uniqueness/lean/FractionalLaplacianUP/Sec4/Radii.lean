import FractionalLaplacianUP.Sec4.Separated

/-!
# Section 4.3: choice of the exponentially small radii (Lemmas 4.8 and 4.9)

Throughout `0 < ρ < η < δ < 1`.  Lemma 4.8 controls sums of rescaled sub-exponential profiles
`e^{-a |(x-γ)/r_γ|^δ}` with radii `r_γ = e^{-κ|γ|^ρ}`; Lemma 4.9 chooses finitely many exceptional
radii so that the four off-diagonal sums (4.10)–(4.13) are uniformly smaller than `ε`.

Sums are `HasSum` statements, so summability is part of each conclusion.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## Auxiliary estimates

The helper lemmas live in the namespace `FLUP.Radii`. -/

namespace Radii

/-! ### Elementary real inequalities -/

/-- For `0 < p < q`, every multiple of `t ^ p` is absorbed by `ε t ^ q` up to a constant. -/
lemma rpow_le_eps_mul_rpow_add {p q : ℝ} (hp : 0 < p) (hpq : p < q) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → c * t ^ p ≤ ε * t ^ q + C := by
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hc0 : 0 ≤ |c| / ε := div_nonneg (abs_nonneg c) hε.le
  set T : ℝ := max 1 ((|c| / ε) ^ (q - p)⁻¹) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  refine ⟨|c| * T ^ p, fun t ht => ?_⟩
  have h1 : c * t ^ p ≤ |c| * t ^ p :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg ht p)
  have h3 : 0 ≤ ε * t ^ q := mul_nonneg hε.le (Real.rpow_nonneg ht q)
  rcases le_total t T with htT | hTt
  · have h2 : |c| * t ^ p ≤ |c| * T ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htT hp.le) (abs_nonneg c)
    linarith
  · have ht0 : 0 < t := lt_of_lt_of_le hT0 hTt
    have hTpow : |c| / ε ≤ T ^ (q - p) := by
      calc |c| / ε = ((|c| / ε) ^ (q - p)⁻¹) ^ (q - p) :=
            (Real.rpow_inv_rpow hc0 hqp.ne').symm
        _ ≤ T ^ (q - p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hc0 _) (le_max_right _ _) hqp.le
    have htpow : T ^ (q - p) ≤ t ^ (q - p) := Real.rpow_le_rpow hT0.le hTt hqp.le
    have hsplit : t ^ q = t ^ p * t ^ (q - p) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h2 : |c| ≤ ε * t ^ (q - p) := by
      have := (div_le_iff₀ hε).mp (hTpow.trans htpow)
      linarith
    have h5 : |c| * t ^ p ≤ ε * t ^ (q - p) * t ^ p :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht p)
    have h4 : 0 ≤ |c| * T ^ p := mul_nonneg (abs_nonneg c) (Real.rpow_nonneg hT0.le p)
    rw [hsplit]
    nlinarith

/-- Two powers below `q` are absorbed by `ε t ^ q` up to a constant. -/
lemma two_rpow_le_eps_mul_rpow_add {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (h₁ : p₁ < q) (hp₂ : 0 < p₂)
    (h₂ : p₂ < q) (c₁ c₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → c₁ * t ^ p₁ + c₂ * t ^ p₂ ≤ ε * t ^ q + C := by
  obtain ⟨C₁, hC₁⟩ := rpow_le_eps_mul_rpow_add hp₁ h₁ c₁ (half_pos hε)
  obtain ⟨C₂, hC₂⟩ := rpow_le_eps_mul_rpow_add hp₂ h₂ c₂ (half_pos hε)
  exact ⟨C₁ + C₂, fun t ht => by linarith [hC₁ t ht, hC₂ t ht]⟩

/-- A linear function minus an exponential is bounded above by a negative quadratic. -/
lemma lin_sub_exp_le_quad (K : ℝ) {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    ∃ D e : ℝ, 0 < e ∧ ∀ w : ℝ, 0 ≤ w → K * w - c * Real.exp (k * w) ≤ D - e * w ^ 2 := by
  set m := c * k ^ 2 with hm
  have hm0 : 0 < m := by positivity
  refine ⟨K ^ 2 / m, m / 4, by positivity, fun w hw => ?_⟩
  have hkw : 0 ≤ k * w := mul_nonneg hk.le hw
  have hexp : (k * w) ^ 2 / 2 ≤ Real.exp (k * w) := by
    have := Real.quadratic_le_exp_of_nonneg hkw
    nlinarith
  have h1 : c * ((k * w) ^ 2 / 2) ≤ c * Real.exp (k * w) := mul_le_mul_of_nonneg_left hexp hc.le
  have h1' : c * ((k * w) ^ 2 / 2) = m / 2 * w ^ 2 := by rw [hm]; ring
  have h2 : K * w ≤ m / 4 * w ^ 2 + K ^ 2 / m := by
    have key : m / 4 * w ^ 2 + K ^ 2 / m - K * w = (m * w - 2 * K) ^ 2 / (4 * m) := by
      field_simp
      ring
    have : 0 ≤ (m * w - 2 * K) ^ 2 / (4 * m) := by positivity
    linarith
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Subadditivity of `t ↦ t ^ p` for `0 ≤ p ≤ 1`, in the form used for the weights. -/
lemma norm_rpow_le_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : V) :
    ‖x‖ ^ p ≤ ‖y‖ ^ p + ‖x - y‖ ^ p := by
  have h : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  calc ‖x‖ ^ p ≤ (‖y‖ + ‖x - y‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) h hp0
    _ ≤ ‖y‖ ^ p + ‖x - y‖ ^ p :=
        Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0 hp1

lemma exp_neg_rpow (θ K : ℝ) : Real.exp (-θ) ^ K = Real.exp (-(θ * K)) := by
  rw [← Real.exp_mul, neg_mul]

lemma div_exp_neg_rpow {u : ℝ} (hu : 0 ≤ u) (θ δ : ℝ) :
    (u / Real.exp (-θ)) ^ δ = u ^ δ * Real.exp (δ * θ) := by
  rw [Real.div_rpow hu (Real.exp_pos _).le, ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  ring

lemma rpow_two_mul_eq_sq {x : ℝ} (hx : 0 ≤ x) (ρ : ℝ) : x ^ (2 * ρ) = (x ^ ρ) ^ 2 := by
  rw [mul_comm, Real.rpow_mul hx]
  norm_cast

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A discrete set stays at positive distance from any given point (other than itself). -/
lemma exists_pos_dist_of_isDiscreteSet {S : Set V} (hS : IsDiscreteSet S) (p : V) :
    ∃ d : ℝ, 0 < d ∧ ∀ v ∈ S, v ≠ p → d ≤ ‖v - p‖ := by
  have h := hS p
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨U, hU, hUS⟩ := h
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨d, hd, fun v hv hvp => ?_⟩
  by_contra hlt
  push Not at hlt
  have hvU : v ∈ U := hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt)
  exact hvp (hUS v ⟨hvU, hv⟩)

/-! ### Series bookkeeping -/

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- A series over `{x ∈ Γ | P x}` dominated by a summable nonnegative family on `Γ`. -/
lemma exists_hasSum_le_of_dominated {Γ : Set V} {P : V → Prop}
    {f : {x : V // x ∈ Γ ∧ P x} → ℝ} {B : V → ℝ} {ε' : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B x) (hB0 : ∀ x ∈ Γ, 0 ≤ B x)
    (hB : Summable (fun x : Γ => B x)) (hle : ∑' x : Γ, B x ≤ ε') :
    ∃ S : ℝ, HasSum f S ∧ S ≤ ε' := by
  let e : {x : V // x ∈ Γ ∧ P x} → Γ := fun x => ⟨x.1, x.2.1⟩
  have he : Function.Injective e := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  have hBe : Summable (fun x : {x : V // x ∈ Γ ∧ P x} => B x) := hB.comp_injective he
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfB hBe
  refine ⟨_, hfs.hasSum, ?_⟩
  calc ∑' x, f x ≤ ∑' x : {x : V // x ∈ Γ ∧ P x}, B x := hfs.tsum_le_tsum hfB hBe
    _ ≤ ∑' x : Γ, B x := hBe.tsum_le_tsum_of_inj e he (fun c _ => hB0 c c.2) (fun _ => le_rfl) hB
    _ ≤ ε' := hle

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- The tail of a series outside a large finite set is small. -/
lemma exists_finset_tsum_compl_lt {Γ : Set V} (G : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Γ, ∑' x : {x : Γ // x ∉ s}, G x < ε := by
  classical
  exact ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun x : Γ => G x))).2 ε hε).exists

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
/-- Replacing a summable family by a constant `β` on a finite set. -/
lemma exists_dominator {Γ : Set V} (s : Finset Γ) (G : V → ℝ) (hG0 : ∀ v, 0 ≤ G v)
    (hG : Summable (fun x : Γ => G x)) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ B : V → ℝ, (∀ v ∈ Subtype.val '' (s : Set Γ), B v = β) ∧
      (∀ v ∉ Subtype.val '' (s : Set Γ), B v = G v) ∧ (∀ v, 0 ≤ B v) ∧
      Summable (fun x : Γ => B x) ∧
      ∑' x : Γ, B x = s.card * β + ∑' x : {x : Γ // x ∉ s}, G x := by
  classical
  set F : Set V := Subtype.val '' (s : Set Γ) with hF
  have hmem : ∀ x : Γ, ((x : V) ∈ F ↔ x ∈ s) := fun x => by
    rw [hF, Subtype.val_injective.mem_set_image, Finset.mem_coe]
  refine ⟨fun v => if v ∈ F then β else G v, fun v hv => ite_eq_left hv,
    fun v hv => ite_eq_right hv, fun v => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hβ
    · exact hG0 v
  have h1 : Summable (fun x : Γ => if x ∈ s then β - G x else 0) :=
    summable_of_ne_finset_zero (s := s) (fun b hb => ite_eq_right hb)
  have hsum : Summable (fun x : Γ => if (x : V) ∈ F then β else G x) := by
    convert hG.add h1 using 1
    funext x
    by_cases hx : x ∈ s
    · rw [ite_eq_left ((hmem x).mpr hx), ite_eq_left hx]; ring
    · rw [ite_eq_right (fun h => hx ((hmem x).mp h)), ite_eq_right hx]; ring
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_compl (s := s)]
  congr 1
  · rw [Finset.sum_congr rfl (fun x hx => ite_eq_left ((hmem x).mpr hx)), Finset.sum_const,
      nsmul_eq_mul]
  · exact tsum_congr (fun x => ite_eq_right (fun h => x.2 ((hmem x).mp h)))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A radius function equal to prescribed values on `F` and to `e^{-κ|v|^ρ}` elsewhere. -/
lemma exists_radius_fun (F : Set V) (q : V → ℝ) (hq0 : ∀ v, 0 < q v) (hq1 : ∀ v, q v ≤ 1)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧ (∀ v, r v ≤ 1) ∧ (∀ v ∈ F, r v = q v) ∧
      (∀ v ∉ F, r v = Real.exp (-(κ * ‖v‖ ^ ρ))) := by
  classical
  refine ⟨fun v => if v ∈ F then q v else Real.exp (-(κ * ‖v‖ ^ ρ)), fun v => ?_, fun v => ?_,
    fun v hv => ite_eq_left hv, fun v hv => ite_eq_right hv⟩
  · dsimp only
    split_ifs
    · exact hq0 v
    · exact Real.exp_pos _
  · dsimp only
    split_ifs
    · exact hq1 v
    · exact Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hκ (Real.rpow_nonneg (norm_nonneg _) _)))

/-! ### Exponent estimates -/

/-- The exponent estimate behind the diagonal tails (4.10), (4.11): the separation
`u ≥ A e^{-B n^ρ}` and `κ > B` make `a u^δ e^{δκ n^ρ}` beat every other term. -/
lemma diag_exponent_le {ρ η δ : ℝ} (hρ0 : 0 < ρ) (hρδ : ρ < δ) (hη0 : 0 < η) (hηδ : η < δ)
    (τ L K : ℝ) {a A B κ : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 ≤ B) (hBκ : B < κ) :
    ∃ D e : ℝ, 0 < e ∧ ∀ n u : ℝ, 0 ≤ n → 0 ≤ u → A * Real.exp (-(B * n ^ ρ)) ≤ u →
      τ * u ^ η + L * u ^ ρ + K * n ^ ρ - a * (u ^ δ * Real.exp (δ * (κ * n ^ ρ))) ≤
        D - e * (n ^ ρ) ^ 2 := by
  have hδ0 : 0 < δ := hρ0.trans hρδ
  obtain ⟨C₀, hC₀⟩ := two_rpow_le_eps_mul_rpow_add hη0 hηδ hρ0 hρδ τ L (half_pos ha)
  obtain ⟨D, e, he, hDe⟩ := lin_sub_exp_le_quad K (c := a / 2 * A ^ δ) (k := δ * (κ - B))
    (by positivity) (mul_pos hδ0 (sub_pos.mpr hBκ))
  refine ⟨C₀ + D, e, he, fun n u hn hu hAu => ?_⟩
  have hw0 : 0 ≤ n ^ ρ := Real.rpow_nonneg hn ρ
  have hκ0 : 0 ≤ κ := hB.trans hBκ.le
  have hu_δ : (A * Real.exp (-(B * n ^ ρ))) ^ δ ≤ u ^ δ :=
    Real.rpow_le_rpow (by positivity) hAu hδ0.le
  have hAexp : (A * Real.exp (-(B * n ^ ρ))) ^ δ = A ^ δ * Real.exp (-(B * n ^ ρ) * δ) := by
    rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hE : A ^ δ * Real.exp (δ * (κ - B) * n ^ ρ) ≤ u ^ δ * Real.exp (δ * (κ * n ^ ρ)) := by
    calc A ^ δ * Real.exp (δ * (κ - B) * n ^ ρ)
        = A ^ δ * Real.exp (-(B * n ^ ρ) * δ) * Real.exp (δ * (κ * n ^ ρ)) := by
          rw [mul_assoc (A ^ δ), ← Real.exp_add]; congr 2; ring
      _ ≤ u ^ δ * Real.exp (δ * (κ * n ^ ρ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [← hAexp]; exact hu_δ
  have hE1 : 1 ≤ Real.exp (δ * (κ * n ^ ρ)) := Real.one_le_exp (by positivity)
  have hu1 : u ^ δ ≤ u ^ δ * Real.exp (δ * (κ * n ^ ρ)) :=
    le_mul_of_one_le_right (Real.rpow_nonneg hu δ) hE1
  have h1 := hC₀ u hu
  have h2 := hDe (n ^ ρ) hw0
  have h3 := mul_le_mul_of_nonneg_left hu1 (half_pos ha).le
  have h4 := mul_le_mul_of_nonneg_left hE (half_pos ha).le
  nlinarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Choice of one exceptional radius (proof of Lemma 4.9): if every relevant point `v` lies at
distance `≥ d` from `p`, a small radius makes all weighted profiles at `p` smaller than `β`. -/
lemma exists_small_radius {s ρ η δ τ L a : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η)
    (hηδ : η < δ) (hδ1 : δ < 1) (hτ : 0 < τ) (hL : 0 < L) (ha : 0 < a) (p : V) {d β : ℝ}
    (hd : 0 < d) (hβ : 0 < β) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ v : V, d ≤ ‖v - p‖ →
      Real.exp (τ * ‖v‖ ^ η + L * ‖v‖ ^ ρ) * r ^ (-(2 * s)) *
        Real.exp (-(a * (‖v - p‖ / r) ^ δ)) ≤ β := by
  have hη0 : 0 < η := hρ0.trans hρη
  have hδ0 : 0 < δ := hη0.trans hηδ
  obtain ⟨C₀, hC₀⟩ := two_rpow_le_eps_mul_rpow_add hη0 hηδ hρ0 (hρη.trans hηδ) τ L (half_pos ha)
  obtain ⟨D, e, he, hDe⟩ := lin_sub_exp_le_quad (2 * s) (c := a / 2 * d ^ δ) (k := δ)
    (by positivity) hδ0
  set Ωp : ℝ := τ * ‖p‖ ^ η + L * ‖p‖ ^ ρ with hΩp
  set θ : ℝ := max 1 ((Ωp + C₀ + D - Real.log β) / e) with hθ
  have hθ1 : 1 ≤ θ := le_max_left _ _
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ1
  have hθe : Ωp + C₀ + D - Real.log β ≤ e * θ ^ 2 := by
    have h1 : (Ωp + C₀ + D - Real.log β) / e ≤ θ := le_max_right _ _
    have h2 : Ωp + C₀ + D - Real.log β ≤ e * θ := by
      rw [div_le_iff₀ he] at h1; linarith
    have h3 : e * θ ≤ e * θ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) he.le
    linarith
  refine ⟨Real.exp (-θ), Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith), fun v hv => ?_⟩
  have hu0 : 0 ≤ ‖v - p‖ := norm_nonneg _
  rw [exp_neg_rpow, div_exp_neg_rpow hu0, ← Real.exp_add, ← Real.exp_add]
  calc Real.exp (τ * ‖v‖ ^ η + L * ‖v‖ ^ ρ + -(θ * -(2 * s)) +
        -(a * (‖v - p‖ ^ δ * Real.exp (δ * θ)))) ≤ Real.exp (Real.log β) := by
        rw [Real.exp_le_exp]
        have hη1 : η ≤ 1 := (hηδ.trans hδ1).le
        have hρ1 : ρ ≤ 1 := ((hρη.trans hηδ).trans hδ1).le
        have s1 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hη0.le hη1 v p) hτ.le
        have s2 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hρ0.le hρ1 v p) hL.le
        have s3 := hC₀ ‖v - p‖ hu0
        have s4 := hDe θ hθ0
        have hE1 : 1 ≤ Real.exp (δ * θ) := Real.one_le_exp (by positivity)
        have hdu : d ^ δ ≤ ‖v - p‖ ^ δ := Real.rpow_le_rpow hd.le hv hδ0.le
        have s5 : ‖v - p‖ ^ δ ≤ ‖v - p‖ ^ δ * Real.exp (δ * θ) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hu0 δ) hE1
        have s6 : d ^ δ * Real.exp (δ * θ) ≤ ‖v - p‖ ^ δ * Real.exp (δ * θ) :=
          mul_le_mul_of_nonneg_right hdu (Real.exp_pos _).le
        have s7 := mul_le_mul_of_nonneg_left s5 (half_pos ha).le
        have s8 := mul_le_mul_of_nonneg_left s6 (half_pos ha).le
        nlinarith
    _ = β := Real.exp_log hβ

/-! ### Pointwise tail bounds for the regular radii `e^{-κ|x|^ρ}` -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Tail bound for (4.10): the weighted profile is `≲ e^{-e|x|^{2ρ}}`. -/
lemma tail_bound_LL {s ρ η δ τ L a A B κ : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hηδ : η < δ)
    (hδ1 : δ < 1) (hτ : 0 < τ) (hL : 0 < L) (ha : 0 < a) (hA : 0 < A) (hB : 0 ≤ B)
    (hBκ : B < κ) :
    ∃ D e : ℝ, 0 < e ∧ ∀ x x' : V, A * Real.exp (-(B * ‖x‖ ^ ρ)) ≤ ‖x' - x‖ →
      Real.exp ((τ * ‖x'‖ ^ η + L * ‖x'‖ ^ ρ) - (τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ)) *
        Real.exp (-(κ * ‖x‖ ^ ρ)) ^ (-(2 * s)) *
        Real.exp (-(a * (‖x' - x‖ / Real.exp (-(κ * ‖x‖ ^ ρ))) ^ δ)) ≤
      Real.exp D * Real.exp (-(e * ‖x‖ ^ (2 * ρ))) := by
  have hη0 : 0 < η := hρ0.trans hρη
  obtain ⟨D, e, he, h⟩ :=
    diag_exponent_le hρ0 (hρη.trans hηδ) hη0 hηδ τ L (2 * s * κ) ha hA hB hBκ
  refine ⟨D, e, he, fun x x' hsep => ?_⟩
  have hu0 : 0 ≤ ‖x' - x‖ := norm_nonneg _
  rw [exp_neg_rpow, div_exp_neg_rpow hu0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, rpow_two_mul_eq_sq (norm_nonneg _)]
  have hη1 : η ≤ 1 := (hηδ.trans hδ1).le
  have hρ1 : ρ ≤ 1 := ((hρη.trans hηδ).trans hδ1).le
  have s1 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hη0.le hη1 x' x) hτ.le
  have s2 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hρ0.le hρ1 x' x) hL.le
  have s3 := h ‖x‖ ‖x' - x‖ (norm_nonneg _) hu0 hsep
  nlinarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Tail bound for (4.11): the weighted profile is `≲ e^{-e|y|^{2ρ}}`. -/
lemma tail_bound_MM {ρ η δ τ a A B κ : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hηδ : η < δ)
    (hδ1 : δ < 1) (hτ : 0 < τ) (ha : 0 < a) (hA : 0 < A) (hB : 0 ≤ B) (hBκ : B < κ) :
    ∃ D e : ℝ, 0 < e ∧ ∀ y y' : V, A * Real.exp (-(B * ‖y‖ ^ ρ)) ≤ ‖y' - y‖ →
      Real.exp (τ * ‖y'‖ ^ η - τ * ‖y‖ ^ η) *
        Real.exp (-(a * (‖y' - y‖ / Real.exp (-(κ * ‖y‖ ^ ρ))) ^ δ)) ≤
      Real.exp D * Real.exp (-(e * ‖y‖ ^ (2 * ρ))) := by
  have hη0 : 0 < η := hρ0.trans hρη
  obtain ⟨D, e, he, h⟩ := diag_exponent_le hρ0 (hρη.trans hηδ) hη0 hηδ τ 0 0 ha hA hB hBκ
  refine ⟨D, e, he, fun y y' hsep => ?_⟩
  have hu0 : 0 ≤ ‖y' - y‖ := norm_nonneg _
  rw [div_exp_neg_rpow hu0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    rpow_two_mul_eq_sq (norm_nonneg _)]
  have hη1 : η ≤ 1 := (hηδ.trans hδ1).le
  have s1 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hη0.le hη1 y' y) hτ.le
  have s3 := h ‖y‖ ‖y' - y‖ (norm_nonneg _) hu0 hsep
  nlinarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Tail bound for (4.12): the weighted profile is `≲ e^{-(L-2sκ)|x|^ρ}`. -/
lemma tail_bound_LM {s ρ η δ τ L a κ : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hηδ : η < δ)
    (hδ1 : δ < 1) (hτ : 0 < τ) (ha : 0 < a) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, ∀ x y : V,
      Real.exp (τ * ‖y‖ ^ η - (τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ)) *
        Real.exp (-(κ * ‖x‖ ^ ρ)) ^ (-(2 * s)) *
        Real.exp (-(a * (‖y - x‖ / Real.exp (-(κ * ‖x‖ ^ ρ))) ^ δ)) ≤
      Real.exp C * Real.exp (-((L - 2 * s * κ) * ‖x‖ ^ ρ)) := by
  have hη0 : 0 < η := hρ0.trans hρη
  have hδ0 : 0 < δ := hη0.trans hηδ
  obtain ⟨C, hC⟩ := rpow_le_eps_mul_rpow_add hη0 hηδ τ ha
  refine ⟨C, fun x y => ?_⟩
  have hu0 : 0 ≤ ‖y - x‖ := norm_nonneg _
  rw [exp_neg_rpow, div_exp_neg_rpow hu0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hη1 : η ≤ 1 := (hηδ.trans hδ1).le
  have s1 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hη0.le hη1 y x) hτ.le
  have s3 := hC ‖y - x‖ hu0
  have hE1 : 1 ≤ Real.exp (δ * (κ * ‖x‖ ^ ρ)) := Real.one_le_exp (by positivity)
  have s5 : ‖y - x‖ ^ δ ≤ ‖y - x‖ ^ δ * Real.exp (δ * (κ * ‖x‖ ^ ρ)) :=
    le_mul_of_one_le_right (Real.rpow_nonneg hu0 δ) hE1
  have s6 := mul_le_mul_of_nonneg_left s5 ha.le
  nlinarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Tail bound for (4.13): the weighted profile is `≲ e^{-(2sκ-L)|y|^ρ}`. -/
lemma tail_bound_ML {s ρ η δ τ L a κ : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hηδ : η < δ)
    (hδ1 : δ < 1) (hτ : 0 < τ) (hL : 0 < L) (ha : 0 < a) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, ∀ x y : V,
      Real.exp ((τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ) - τ * ‖y‖ ^ η) *
        Real.exp (-(κ * ‖y‖ ^ ρ)) ^ (2 * s) *
        Real.exp (-(a * (‖x - y‖ / Real.exp (-(κ * ‖y‖ ^ ρ))) ^ δ)) ≤
      Real.exp C * Real.exp (-((2 * s * κ - L) * ‖y‖ ^ ρ)) := by
  have hη0 : 0 < η := hρ0.trans hρη
  have hδ0 : 0 < δ := hη0.trans hηδ
  obtain ⟨C, hC⟩ := two_rpow_le_eps_mul_rpow_add hη0 hηδ hρ0 (hρη.trans hηδ) τ L ha
  refine ⟨C, fun x y => ?_⟩
  have hu0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  rw [exp_neg_rpow, div_exp_neg_rpow hu0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp]
  have hη1 : η ≤ 1 := (hηδ.trans hδ1).le
  have hρ1 : ρ ≤ 1 := ((hρη.trans hηδ).trans hδ1).le
  have s1 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hη0.le hη1 x y) hτ.le
  have s2 := mul_le_mul_of_nonneg_left (norm_rpow_le_add hρ0.le hρ1 x y) hL.le
  have s3 := hC ‖x - y‖ hu0
  have hE1 : 1 ≤ Real.exp (δ * (κ * ‖y‖ ^ ρ)) := Real.one_le_exp (by positivity)
  have s5 : ‖x - y‖ ^ δ ≤ ‖x - y‖ ^ δ * Real.exp (δ * (κ * ‖y‖ ^ ρ)) :=
    le_mul_of_one_le_right (Real.rpow_nonneg hu0 δ) hE1
  have s6 := mul_le_mul_of_nonneg_left s5 ha.le
  nlinarith

end Radii

/-- **Lemma 4.8** (`lem:properties_rl`). Let `0 < ρ < η < δ < 1`, `Γ` `ρ`-separated, and radii
`0 < r_γ ≤ 1` with `r_γ = e^{-κ|γ|^ρ}` outside a finite subset of `Γ` (`κ > 0`). Then
(i) for all `K ≥ 0`, `ε > 0` there is `C` with `r_γ^{-K} ≤ C e^{ε|γ|^η}` on `Γ`;
(ii) for all `K ≥ 0`, `σ, a > 0` there is `c > 0` with
`∑_γ e^{-σ|γ|^η} r_γ^{-K} exp(-a |(x-γ)/r_γ|^δ) ≲ e^{-c|x|^η}` (the series converging). -/
theorem lemma_4_8 {ρ η δ : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hηδ : η < δ) (hδ1 : δ < 1)
    {Γ : Set V} (hΓ : IsRhoSeparated ρ Γ) {r : V → ℝ} (hr : ∀ γ ∈ Γ, 0 < r γ ∧ r γ ≤ 1)
    {κ : ℝ} (hκ : 0 < κ)
    (hexc : ∃ F : Set V, F.Finite ∧ ∀ γ ∈ Γ \ F, r γ = Real.exp (-(κ * ‖γ‖ ^ ρ))) :
    (∀ K ε : ℝ, 0 ≤ K → 0 < ε →
        ∃ C : ℝ, ∀ γ ∈ Γ, r γ ^ (-K) ≤ C * Real.exp (ε * ‖γ‖ ^ η)) ∧
    (∀ K σ a : ℝ, 0 ≤ K → 0 < σ → 0 < a →
        ∃ c C : ℝ, 0 < c ∧ ∀ x : V, ∃ S : ℝ,
          HasSum (fun γ : Γ => Real.exp (-(σ * ‖(γ : V)‖ ^ η)) * r γ ^ (-K) *
            Real.exp (-(a * (‖x - γ‖ / r γ) ^ δ))) S ∧
          S ≤ C * Real.exp (-(c * ‖x‖ ^ η))) := by
  -- the positivity of `κ` is not needed for these estimates
  have _ := hκ
  have hη0 : 0 < η := hρ0.trans hρη
  have hδ0 : 0 < δ := hη0.trans hηδ
  have hρ1 : ρ < 1 := (hρη.trans hηδ).trans hδ1
  obtain ⟨F, hF, hFr⟩ := hexc
  -- Item (i), with a positive constant.
  have part1 : ∀ K ε : ℝ, 0 ≤ K → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Γ, r γ ^ (-K) ≤ C * Real.exp (ε * ‖γ‖ ^ η) := by
    intro K ε hK hε
    obtain ⟨C₀, hC₀⟩ := Radii.rpow_le_eps_mul_rpow_add hρ0 hρη (K * κ) hε
    obtain ⟨B, hB⟩ := (hF.image (fun γ => r γ ^ (-K))).bddAbove
    refine ⟨max (Real.exp C₀) B, lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _),
      fun γ hγ => ?_⟩
    have hE1 : 1 ≤ Real.exp (ε * ‖γ‖ ^ η) := Real.one_le_exp (by positivity)
    have hC0 : 0 ≤ max (Real.exp C₀) B := (Real.exp_pos _).le.trans (le_max_left _ _)
    by_cases hγF : γ ∈ F
    · calc r γ ^ (-K) ≤ B := hB (Set.mem_image_of_mem _ hγF)
        _ ≤ max (Real.exp C₀) B := le_max_right _ _
        _ ≤ max (Real.exp C₀) B * Real.exp (ε * ‖γ‖ ^ η) := le_mul_of_one_le_right hC0 hE1
    · rw [hFr γ ⟨hγ, hγF⟩, Radii.exp_neg_rpow]
      calc Real.exp (-(κ * ‖γ‖ ^ ρ * -K)) ≤ Real.exp (C₀ + ε * ‖γ‖ ^ η) := by
            rw [Real.exp_le_exp]
            have := hC₀ ‖γ‖ (norm_nonneg _)
            linarith
        _ = Real.exp C₀ * Real.exp (ε * ‖γ‖ ^ η) := Real.exp_add _ _
        _ ≤ max (Real.exp C₀) B * Real.exp (ε * ‖γ‖ ^ η) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  refine ⟨fun K ε hK hε => (part1 K ε hK hε).imp fun C hC => hC.2, ?_⟩
  -- Item (ii).
  intro K σ a hK hσ ha
  obtain ⟨C₁, hC₁0, hC₁⟩ := part1 K (σ / 2) hK (half_pos hσ)
  set c : ℝ := σ / 4 / 2 ^ η with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨C₂, hC₂⟩ := Radii.rpow_le_eps_mul_rpow_add hη0 hηδ c (ε := a / 2 ^ δ) (by positivity)
  have hsum := proposition_4_5 hρ0 hρ1 hρη (by positivity : (0 : ℝ) < σ / 4) hΓ
  set T : ℝ := ∑' γ : Γ, Real.exp (-(σ / 4 * ‖(γ : V)‖ ^ η)) with hT
  refine ⟨c, C₁ * Real.exp (max C₂ 0) * T, hc0, fun x => ?_⟩
  set M₀ : ℝ := C₁ * Real.exp (max C₂ 0) * Real.exp (-(c * ‖x‖ ^ η)) with hM₀
  have hpt : ∀ γ : Γ, Real.exp (-(σ * ‖(γ : V)‖ ^ η)) * r γ ^ (-K) *
      Real.exp (-(a * (‖x - γ‖ / r γ) ^ δ)) ≤ M₀ * Real.exp (-(σ / 4 * ‖(γ : V)‖ ^ η)) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨hr0, hr1⟩ := hr γ hγ
    dsimp only
    have step1 : Real.exp (-(σ * ‖γ‖ ^ η)) * r γ ^ (-K) *
        Real.exp (-(a * (‖x - γ‖ / r γ) ^ δ)) ≤
        Real.exp (-(σ * ‖γ‖ ^ η)) * (C₁ * Real.exp (σ / 2 * ‖γ‖ ^ η)) *
        Real.exp (-(a * (‖x - γ‖ / r γ) ^ δ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC₁ γ hγ) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine step1.trans ?_
    have key : c * ‖x‖ ^ η ≤ σ / 4 * ‖γ‖ ^ η + a * (‖x - γ‖ / r γ) ^ δ + max C₂ 0 := by
      have hm0 : 0 ≤ max C₂ 0 := le_max_right _ _
      have hpos1 : 0 ≤ a * (‖x - γ‖ / r γ) ^ δ :=
        mul_nonneg ha.le (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hr0.le) _)
      have hpos2 : 0 ≤ σ / 4 * ‖γ‖ ^ η := by positivity
      by_cases hcase : ‖x‖ / 2 ≤ ‖γ‖
      · have h1 : (‖x‖ / 2) ^ η ≤ ‖γ‖ ^ η := Real.rpow_le_rpow (by positivity) hcase hη0.le
        have h2 : c * ‖x‖ ^ η = σ / 4 * (‖x‖ / 2) ^ η := by
          rw [Real.div_rpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), hc]; ring
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ σ / 4)
        linarith
      · push Not at hcase
        have hxg : ‖x‖ / 2 ≤ ‖x - γ‖ := by linarith [norm_sub_norm_le x γ]
        have hdiv : ‖x - γ‖ ≤ ‖x - γ‖ / r γ := le_div_self (norm_nonneg _) hr0 hr1
        have h1 : (‖x‖ / 2) ^ δ ≤ (‖x - γ‖ / r γ) ^ δ :=
          Real.rpow_le_rpow (by positivity) (hxg.trans hdiv) hδ0.le
        have h2 : a / 2 ^ δ * ‖x‖ ^ δ = a * (‖x‖ / 2) ^ δ := by
          rw [Real.div_rpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]; ring
        have h3 := hC₂ ‖x‖ (norm_nonneg _)
        have h4 := mul_le_mul_of_nonneg_left h1 ha.le
        linarith [le_max_left C₂ 0]
    calc Real.exp (-(σ * ‖γ‖ ^ η)) * (C₁ * Real.exp (σ / 2 * ‖γ‖ ^ η)) *
          Real.exp (-(a * (‖x - γ‖ / r γ) ^ δ))
        = C₁ * Real.exp (-(σ * ‖γ‖ ^ η) + σ / 2 * ‖γ‖ ^ η + -(a * (‖x - γ‖ / r γ) ^ δ)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ C₁ * Real.exp (max C₂ 0 + -(c * ‖x‖ ^ η) + -(σ / 4 * ‖γ‖ ^ η)) := by
          apply mul_le_mul_of_nonneg_left _ hC₁0.le
          rw [Real.exp_le_exp]
          linarith
      _ = M₀ * Real.exp (-(σ / 4 * ‖γ‖ ^ η)) := by
          rw [hM₀, Real.exp_add, Real.exp_add]; ring
  have hnn : ∀ γ : Γ, 0 ≤ Real.exp (-(σ * ‖(γ : V)‖ ^ η)) * r γ ^ (-K) *
      Real.exp (-(a * (‖x - γ‖ / r γ) ^ δ)) := by
    rintro ⟨γ, hγ⟩
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hr γ hγ).1.le _))
      (Real.exp_pos _).le
  have hs2 : Summable (fun γ : Γ => M₀ * Real.exp (-(σ / 4 * ‖(γ : V)‖ ^ η))) :=
    hsum.mul_left M₀
  have hs1 := Summable.of_nonneg_of_le hnn hpt hs2
  refine ⟨_, hs1.hasSum, ?_⟩
  calc _ ≤ ∑' γ : Γ, M₀ * Real.exp (-(σ / 4 * ‖(γ : V)‖ ^ η)) := hs1.tsum_le_tsum hpt hs2
    _ = M₀ * T := tsum_mul_left
    _ = C₁ * Real.exp (max C₂ 0) * T * Real.exp (-(c * ‖x‖ ^ η)) := by rw [hM₀]; ring

/-- **Lemma 4.9** (`lem:existence_rl`). Let `s > 0`, `0 < ρ < η < δ < 1`, `Λ, M` `ρ`-separated with
constants `A_Λ, B_Λ` and `A_M, B_M`, `τ, L > 0`, `Ω₁(x) = τ|x|^η + L|x|^ρ`, `Ω₀(x) = τ|x|^η`,
`κ₀ > B_Λ`, `κ₁ > B_M`, and assume the summability conditions (4.8). Then for all `a, ε > 0` there
are finite `F_Λ ⊆ Λ`, `F_M ⊆ M` and radii `0 < r_λ, t_μ ≤ 1` with `r_λ = e^{-κ₀|λ|^ρ}` off `F_Λ`,
`t_μ = e^{-κ₁|μ|^ρ}` off `F_M` (4.9), such that the four suprema (4.10)–(4.13) are `< ε`. -/
theorem lemma_4_9 {s ρ η δ : ℝ} (hs : 0 < s) (hρ0 : 0 < ρ) (hρη : ρ < η) (hηδ : η < δ)
    (hδ1 : δ < 1) {Λ M : Set V} (hΛd : IsDiscreteSet Λ) (hMd : IsDiscreteSet M)
    {AΛ BΛ AM BM : ℝ} (hAΛ : 0 < AΛ) (hBΛ : 0 < BΛ) (hAM : 0 < AM) (hBM : 0 < BM)
    (hΛsep : ∀ x ∈ Λ, ∀ y ∈ Λ, y ≠ x → AΛ * Real.exp (-(BΛ * ‖x‖ ^ ρ)) ≤ dist x y)
    (hMsep : ∀ x ∈ M, ∀ y ∈ M, y ≠ x → AM * Real.exp (-(BM * ‖x‖ ^ ρ)) ≤ dist x y)
    {τ L κ₀ κ₁ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hκ₀ : BΛ < κ₀) (hκ₁ : BM < κ₁)
    (hsumΛ : Summable (fun x : Λ => Real.exp (-((L - 2 * s * κ₀) * ‖(x : V)‖ ^ ρ))))
    (hsumM : Summable (fun x : M => Real.exp (-((2 * s * κ₁ - L) * ‖(x : V)‖ ^ ρ))))
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (FΛ FM : Set V) (r t : V → ℝ),
      FΛ.Finite ∧ FΛ ⊆ Λ ∧ FM.Finite ∧ FM ⊆ M ∧
      (∀ x ∈ Λ, 0 < r x ∧ r x ≤ 1) ∧ (∀ x ∈ M, 0 < t x ∧ t x ≤ 1) ∧
      (∀ x ∈ Λ \ FΛ, r x = Real.exp (-(κ₀ * ‖x‖ ^ ρ))) ∧
      (∀ x ∈ M \ FM, t x = Real.exp (-(κ₁ * ‖x‖ ^ ρ))) ∧
      -- (4.10): from `Λ` to `Λ`
      (∃ ε' < ε, ∀ x' ∈ Λ, ∃ S : ℝ,
        HasSum (fun x : {x : V // x ∈ Λ ∧ x ≠ x'} =>
          Real.exp ((τ * ‖x'‖ ^ η + L * ‖x'‖ ^ ρ) - (τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) *
            r x ^ (-(2 * s)) * Real.exp (-(a * (‖x' - x‖ / r x) ^ δ))) S ∧ S ≤ ε') ∧
      -- (4.11): from `M` to `M`
      (∃ ε' < ε, ∀ y' ∈ M, ∃ S : ℝ,
        HasSum (fun y : {y : V // y ∈ M ∧ y ≠ y'} =>
          Real.exp (τ * ‖y'‖ ^ η - τ * ‖(y : V)‖ ^ η) *
            Real.exp (-(a * (‖y' - y‖ / t y) ^ δ))) S ∧ S ≤ ε') ∧
      -- (4.12): from `Λ` to `M`
      (∃ ε' < ε, ∀ y ∈ M, ∃ S : ℝ,
        HasSum (fun x : {x : V // x ∈ Λ ∧ x ≠ y} =>
          Real.exp (τ * ‖y‖ ^ η - (τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) *
            r x ^ (-(2 * s)) * Real.exp (-(a * (‖y - x‖ / r x) ^ δ))) S ∧ S ≤ ε') ∧
      -- (4.13): from `M` to `Λ`
      (∃ ε' < ε, ∀ x ∈ Λ, ∃ S : ℝ,
        HasSum (fun y : {y : V // y ∈ M ∧ y ≠ x} =>
          Real.exp ((τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ) - τ * ‖(y : V)‖ ^ η) *
            t y ^ (2 * s) * Real.exp (-(a * (‖x - y‖ / t y) ^ δ))) S ∧ S ≤ ε') := by
  have hη0 : 0 < η := hρ0.trans hρη
  have hρ1 : ρ < 1 := (hρη.trans hηδ).trans hδ1
  have hκ₀0 : 0 < κ₀ := hBΛ.trans hκ₀
  have hκ₁0 : 0 < κ₁ := hBM.trans hκ₁
  have hΛρ : IsRhoSeparated ρ Λ := ⟨hΛd, AΛ, BΛ, hAΛ, hBΛ, hΛsep⟩
  have hMρ : IsRhoSeparated ρ M := ⟨hMd, AM, BM, hAM, hBM, hMsep⟩
  -- Pointwise bounds for the regular radii (tails (4.10)–(4.13)).
  obtain ⟨D₁, e₁, he₁, hT1⟩ :=
    Radii.tail_bound_LL (V := V) (s := s) hρ0 hρη hηδ hδ1 hτ hL ha hAΛ hBΛ.le hκ₀
  obtain ⟨C₂, hT2⟩ := Radii.tail_bound_LM (V := V) (s := s) (L := L) hρ0 hρη hηδ hδ1 hτ ha hκ₀0.le
  obtain ⟨D₃, e₃, he₃, hT3⟩ := Radii.tail_bound_MM (V := V) hρ0 hρη hηδ hδ1 hτ ha hAM hBM.le hκ₁
  obtain ⟨C₄, hT4⟩ := Radii.tail_bound_ML (V := V) (s := s) hρ0 hρη hηδ hδ1 hτ hL ha hκ₁0.le
  -- Summable dominating families on `Λ` and `M`.
  obtain ⟨GΛ, hGΛ0, hGΛ1, hGΛ2, hGΛs⟩ : ∃ G : V → ℝ, (∀ v, 0 ≤ G v) ∧
      (∀ v, Real.exp D₁ * Real.exp (-(e₁ * ‖v‖ ^ (2 * ρ))) ≤ G v) ∧
      (∀ v, Real.exp C₂ * Real.exp (-((L - 2 * s * κ₀) * ‖v‖ ^ ρ)) ≤ G v) ∧
      Summable (fun x : Λ => G x) := by
    refine ⟨fun v => Real.exp D₁ * Real.exp (-(e₁ * ‖v‖ ^ (2 * ρ))) +
      Real.exp C₂ * Real.exp (-((L - 2 * s * κ₀) * ‖v‖ ^ ρ)), fun v => by positivity,
      fun v => le_add_of_nonneg_right (by positivity),
      fun v => le_add_of_nonneg_left (by positivity), ?_⟩
    exact ((proposition_4_5 hρ0 hρ1 (by linarith) he₁ hΛρ).mul_left _).add (hsumΛ.mul_left _)
  obtain ⟨GM, hGM0, hGM1, hGM2, hGMs⟩ : ∃ G : V → ℝ, (∀ v, 0 ≤ G v) ∧
      (∀ v, Real.exp D₃ * Real.exp (-(e₃ * ‖v‖ ^ (2 * ρ))) ≤ G v) ∧
      (∀ v, Real.exp C₄ * Real.exp (-((2 * s * κ₁ - L) * ‖v‖ ^ ρ)) ≤ G v) ∧
      Summable (fun x : M => G x) := by
    refine ⟨fun v => Real.exp D₃ * Real.exp (-(e₃ * ‖v‖ ^ (2 * ρ))) +
      Real.exp C₄ * Real.exp (-((2 * s * κ₁ - L) * ‖v‖ ^ ρ)), fun v => by positivity,
      fun v => le_add_of_nonneg_right (by positivity),
      fun v => le_add_of_nonneg_left (by positivity), ?_⟩
    exact ((proposition_4_5 hρ0 hρ1 (by linarith) he₃ hMρ).mul_left _).add (hsumM.mul_left _)
  -- The finite exceptional sets: tails of the dominating series are `< ε/4`.
  obtain ⟨sΛ, hsΛ⟩ := Radii.exists_finset_tsum_compl_lt (Γ := Λ) GΛ (by positivity : 0 < ε / 4)
  obtain ⟨sM, hsM⟩ := Radii.exists_finset_tsum_compl_lt (Γ := M) GM (by positivity : 0 < ε / 4)
  set β : ℝ := ε / (4 * ((sΛ.card : ℝ) + sM.card + 1)) with hβ
  have hN : (0 : ℝ) < (sΛ.card : ℝ) + sM.card + 1 := by positivity
  have hβ0 : 0 < β := by positivity
  have hβN : ((sΛ.card : ℝ) + sM.card + 1) * β = ε / 4 := by
    rw [hβ]; field_simp
  have hβΛ : (sΛ.card : ℝ) * β ≤ ε / 4 := by
    have : (sΛ.card : ℝ) ≤ sΛ.card + sM.card + 1 := by
      linarith [(Nat.cast_nonneg sM.card : (0 : ℝ) ≤ sM.card)]
    nlinarith
  have hβM : (sM.card : ℝ) * β ≤ ε / 4 := by
    have : (sM.card : ℝ) ≤ sΛ.card + sM.card + 1 := by
      linarith [(Nat.cast_nonneg sΛ.card : (0 : ℝ) ≤ sΛ.card)]
    nlinarith
  obtain ⟨BΛ', hBΛβ, hBΛG, hBΛ0, hBΛs, hBΛeq⟩ := Radii.exists_dominator sΛ GΛ hGΛ0 hGΛs hβ0.le
  obtain ⟨BM', hBMβ, hBMG, hBM0, hBMs, hBMeq⟩ := Radii.exists_dominator sM GM hGM0 hGMs hβ0.le
  have hBΛle : ∑' x : Λ, BΛ' x ≤ ε / 2 := by rw [hBΛeq]; linarith
  have hBMle : ∑' x : M, BM' x ≤ ε / 2 := by rw [hBMeq]; linarith
  -- The exceptional radii, chosen small using the discreteness of `Λ` and `M`.
  have hexc : ∀ p : V, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ v ∈ Λ ∪ M, v ≠ p →
      Real.exp (τ * ‖v‖ ^ η + L * ‖v‖ ^ ρ) * q ^ (-(2 * s)) *
        Real.exp (-(a * (‖v - p‖ / q) ^ δ)) ≤ β := by
    intro p
    obtain ⟨d₁, hd₁, h₁⟩ := Radii.exists_pos_dist_of_isDiscreteSet hΛd p
    obtain ⟨d₂, hd₂, h₂⟩ := Radii.exists_pos_dist_of_isDiscreteSet hMd p
    obtain ⟨q, hq0, hq1, hq⟩ :=
      Radii.exists_small_radius (s := s) hρ0 hρη hηδ hδ1 hτ hL ha p (lt_min hd₁ hd₂) hβ0
    refine ⟨q, hq0, hq1, fun v hv hvp => hq v ?_⟩
    rcases hv with hv | hv
    · exact (min_le_left _ _).trans (h₁ v hv hvp)
    · exact (min_le_right _ _).trans (h₂ v hv hvp)
  choose q hq0 hq1 hq using hexc
  set FΛ : Set V := Subtype.val '' (sΛ : Set Λ) with hFΛ
  set FM : Set V := Subtype.val '' (sM : Set M) with hFM
  obtain ⟨r, hr0, hr1, hrF, hrR⟩ := Radii.exists_radius_fun FΛ q hq0 hq1 (ρ := ρ) hκ₀0.le
  obtain ⟨t, ht0, ht1, htF, htR⟩ := Radii.exists_radius_fun FM q hq0 hq1 (ρ := ρ) hκ₁0.le
  have hq_ge : ∀ p, 1 ≤ q p ^ (-(2 * s)) := fun p =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hq0 p) (hq1 p) (by linarith)
  refine ⟨FΛ, FM, r, t, sΛ.finite_toSet.image _, ?_, sM.finite_toSet.image _, ?_,
    fun x _ => ⟨hr0 x, hr1 x⟩, fun x _ => ⟨ht0 x, ht1 x⟩, fun x hx => hrR x hx.2,
    fun x hx => htR x hx.2, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · -- (4.10)
    refine ⟨ε / 2, by linarith, fun x' hx' => ?_⟩
    refine Radii.exists_hasSum_le_of_dominated (B := BΛ') (fun x => ?_) (fun x => ?_)
      (fun x _ => hBΛ0 x) hBΛs hBΛle
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hr0 _).le _))
        (Real.exp_pos _).le
    · obtain ⟨x, hxΛ, hxne⟩ := x
      dsimp only
      by_cases hxF : x ∈ FΛ
      · rw [hBΛβ x hxF, hrF x hxF]
        refine le_trans ?_ (hq x x' (Or.inl hx') (Ne.symm hxne))
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (hq0 x).le _)) (Real.exp_pos _).le
        rw [Real.exp_le_exp]
        have : 0 ≤ τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ := by positivity
        linarith
      · rw [hBΛG x hxF, hrR x hxF]
        have hsep : AΛ * Real.exp (-(BΛ * ‖x‖ ^ ρ)) ≤ ‖x' - x‖ := by
          have := hΛsep x hxΛ x' hx' (Ne.symm hxne)
          rwa [dist_eq_norm, norm_sub_rev] at this
        exact (hT1 x x' hsep).trans (hGΛ1 x)
  · -- (4.11)
    refine ⟨ε / 2, by linarith, fun y' hy' => ?_⟩
    refine Radii.exists_hasSum_le_of_dominated (B := BM') (fun y => ?_) (fun y => ?_)
      (fun y _ => hBM0 y) hBMs hBMle
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · obtain ⟨y, hyM, hyne⟩ := y
      dsimp only
      by_cases hyF : y ∈ FM
      · rw [hBMβ y hyF, htF y hyF]
        refine le_trans ?_ (hq y y' (Or.inr hy') (Ne.symm hyne))
        have h1 : Real.exp (τ * ‖y'‖ ^ η - τ * ‖y‖ ^ η) ≤
            Real.exp (τ * ‖y'‖ ^ η + L * ‖y'‖ ^ ρ) * q y ^ (-(2 * s)) := by
          have h2 : Real.exp (τ * ‖y'‖ ^ η - τ * ‖y‖ ^ η) ≤
              Real.exp (τ * ‖y'‖ ^ η + L * ‖y'‖ ^ ρ) := by
            rw [Real.exp_le_exp]
            have : 0 ≤ τ * ‖y‖ ^ η := by positivity
            have : 0 ≤ L * ‖y'‖ ^ ρ := by positivity
            linarith
          exact h2.trans (le_mul_of_one_le_right (Real.exp_pos _).le (hq_ge y))
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      · rw [hBMG y hyF, htR y hyF]
        have hsep : AM * Real.exp (-(BM * ‖y‖ ^ ρ)) ≤ ‖y' - y‖ := by
          have := hMsep y hyM y' hy' (Ne.symm hyne)
          rwa [dist_eq_norm, norm_sub_rev] at this
        exact (hT3 y y' hsep).trans (hGM1 y)
  · -- (4.12)
    refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
    refine Radii.exists_hasSum_le_of_dominated (B := BΛ') (fun x => ?_) (fun x => ?_)
      (fun x _ => hBΛ0 x) hBΛs hBΛle
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hr0 _).le _))
        (Real.exp_pos _).le
    · obtain ⟨x, hxΛ, hxne⟩ := x
      dsimp only
      by_cases hxF : x ∈ FΛ
      · rw [hBΛβ x hxF, hrF x hxF]
        refine le_trans ?_ (hq x y (Or.inr hy) (Ne.symm hxne))
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (hq0 x).le _)) (Real.exp_pos _).le
        rw [Real.exp_le_exp]
        have : 0 ≤ τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ := by positivity
        have : 0 ≤ L * ‖y‖ ^ ρ := by positivity
        linarith
      · rw [hBΛG x hxF, hrR x hxF]
        exact (hT2 x y).trans (hGΛ2 x)
  · -- (4.13)
    refine ⟨ε / 2, by linarith, fun x hx => ?_⟩
    refine Radii.exists_hasSum_le_of_dominated (B := BM') (fun y => ?_) (fun y => ?_)
      (fun y _ => hBM0 y) hBMs hBMle
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (ht0 _).le _))
        (Real.exp_pos _).le
    · obtain ⟨y, hyM, hyne⟩ := y
      dsimp only
      by_cases hyF : y ∈ FM
      · rw [hBMβ y hyF, htF y hyF]
        refine le_trans ?_ (hq y x (Or.inl hx) (Ne.symm hyne))
        have hq2 : q y ^ (2 * s) ≤ q y ^ (-(2 * s)) :=
          (Real.rpow_le_one (hq0 y).le (hq1 y) (by positivity)).trans (hq_ge y)
        have h2 : Real.exp ((τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ) - τ * ‖y‖ ^ η) ≤
            Real.exp (τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ) := by
          rw [Real.exp_le_exp]
          have : 0 ≤ τ * ‖y‖ ^ η := by positivity
          linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h2 hq2 (Real.rpow_nonneg (hq0 y).le _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      · rw [hBMG y hyF, htR y hyF]
        exact (hT4 x y).trans (hGM2 y)

end FLUP
