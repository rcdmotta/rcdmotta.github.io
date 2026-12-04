import FractionalLaplacianUP.Defs

/-!
# Section 4.2: `ρ`-separated sets (Propositions 4.3, 4.4, 4.5)

* counting: `#{γ ∈ Γ : |γ| ≤ R} ≲ e^{C R^ρ}` (Proposition 4.3);
* enlargement: an infinite `Y ⊆ ℝ^d ∖ (Λ ∪ M)` with `Λ ∪ Y` still `ρ`-separated (Proposition 4.4);
* summability: `∑_γ e^{-τ|γ|^η} < ∞` for `η > ρ` (Proposition 4.5).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A set satisfying the separation bound (1.4) with a nonnegative exponent `ρ` has no
accumulation point, so the discreteness clause in `IsRhoSeparated` is automatic for `ρ ≥ 0`.
(For `ρ < 0` this fails: `{2⁻ⁿ}` with `ρ = -1`, `A = 1`, `B = 2` accumulates at `0`.) -/
theorem isDiscreteSet_of_separation {ρ A B : ℝ} {Γ : Set V} (hρ : 0 ≤ ρ) (hA : 0 < A)
    (hsep : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ' ≠ γ → A * Real.exp (-(B * ‖γ‖ ^ ρ)) ≤ dist γ γ') :
    IsDiscreteSet Γ := by
  intro x hx
  set δ : ℝ := A * Real.exp (-(|B| * (‖x‖ + 1) ^ ρ)) with hδ
  have hδpos : 0 < δ := mul_pos hA (Real.exp_pos _)
  have hlow : ∀ γ : V, dist γ x < 1 → δ ≤ A * Real.exp (-(B * ‖γ‖ ^ ρ)) := by
    intro γ hγ
    have h1 : ‖γ‖ ≤ ‖x‖ + 1 := by
      have := norm_sub_norm_le γ x
      rw [dist_eq_norm] at hγ
      linarith
    have h2 : B * ‖γ‖ ^ ρ ≤ |B| * (‖x‖ + 1) ^ ρ :=
      calc B * ‖γ‖ ^ ρ ≤ |B| * ‖γ‖ ^ ρ :=
            mul_le_mul_of_nonneg_right (le_abs_self B) (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ |B| * (‖x‖ + 1) ^ ρ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h1 hρ) (abs_nonneg B)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h2)) hA.le
  set r : ℝ := min 1 (δ / 2) with hr
  have hrpos : 0 < r := lt_min one_pos (half_pos hδpos)
  rw [accPt_iff_nhds] at hx
  obtain ⟨y, ⟨hyU, hyΓ⟩, hyx⟩ := hx (Metric.ball x r) (Metric.ball_mem_nhds x hrpos)
  have hdy : 0 < dist y x := dist_pos.mpr hyx
  obtain ⟨z, ⟨hzU, hzΓ⟩, hzx⟩ := hx (Metric.ball x (dist y x)) (Metric.ball_mem_nhds x hdy)
  rw [Metric.mem_ball] at hyU hzU
  have hzy : z ≠ y := by
    rintro rfl
    exact lt_irrefl _ hzU
  have h1 := hsep y hyΓ z hzΓ hzy
  have h2 := hlow y (lt_of_lt_of_le hyU (min_le_left _ _))
  have h3 : dist y z < δ := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ < r + r := add_lt_add hyU (lt_trans hzU hyU)
      _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = δ := add_halves δ
  linarith

/-- Volume packing: points of `closedBall 0 R` at mutual distance `≥ 2r` number at most
`((R + r) / r) ^ d`. -/
lemma card_mul_pow_le_of_separated (s : Finset V) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hs : ∀ c ∈ s, ‖c‖ ≤ R) (h : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → 2 * r ≤ dist c c') :
    (s.card : ℝ) * r ^ Module.finrank ℝ V ≤ (R + r) ^ Module.finrank ℝ V := by
  let μ : Measure V := volume
  have hRr : 0 < R + r := by linarith
  set U := ⋃ c ∈ s, Metric.ball c r with hU
  have D : (s : Set V).PairwiseDisjoint (fun c => Metric.ball c r) := by
    intro c hc c' hc' hcc'
    apply Metric.ball_disjoint_ball
    have := h c hc c' hc' hcc'
    linarith
  have U_sub : U ⊆ Metric.ball (0 : V) (R + r) := by
    refine Set.iUnion₂_subset fun c hc => ?_
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith [hs c hc]
  have I : (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ V) * μ (Metric.ball 0 1) ≤
      ENNReal.ofReal ((R + r) ^ Module.finrank ℝ V) * μ (Metric.ball 0 1) :=
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ V) * μ (Metric.ball 0 1)
          = μ U := by
          rw [hU, measure_biUnion_finset D fun c _ => measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ hr]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (Metric.ball (0 : V) (R + r)) := measure_mono U_sub
      _ = ENNReal.ofReal ((R + r) ^ Module.finrank ℝ V) * μ (Metric.ball 0 1) :=
          μ.addHaar_ball_of_pos _ hRr
  have J : (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ Module.finrank ℝ V) ≤
      ENNReal.ofReal ((R + r) ^ Module.finrank ℝ V) :=
    (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos μ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 I
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at J
  exact J

/-- A set whose finite subsets have uniformly bounded cardinality is finite. -/
lemma finite_ncard_le_of_forall_finset {α : Type*} {S : Set α} {N : ℝ}
    (h : ∀ s : Finset α, (s : Set α) ⊆ S → (s.card : ℝ) ≤ N) :
    S.Finite ∧ (S.ncard : ℝ) ≤ N := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊N⌋₊ + 1)
    have h1 := h t hts
    rw [htc] at h1
    push_cast at h1
    have h2 := Nat.lt_floor_add_one N
    linarith
  refine ⟨hfin, ?_⟩
  have h1 := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card S hfin]

/-- `R ≤ e^{R^ρ/ρ}` for `R ≥ 1`, `ρ > 0`. -/
lemma le_exp_rpow_div {ρ R : ℝ} (hρ : 0 < ρ) (hR : 1 ≤ R) : R ≤ Real.exp (R ^ ρ / ρ) := by
  have hR0 : 0 < R := by linarith
  have h1 : Real.log (R ^ ρ) = ρ * Real.log R := Real.log_rpow hR0 ρ
  have h2 : Real.log (R ^ ρ) ≤ R ^ ρ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR0 ρ)
  have hlog : Real.log R ≤ R ^ ρ / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  calc R = Real.exp (Real.log R) := (Real.exp_log hR0).symm
    _ ≤ Real.exp (R ^ ρ / ρ) := Real.exp_le_exp.mpr hlog

/-- Proposition 4.3 with explicit dependence on the separation constants and `K ≥ 0`. -/
theorem counting_aux {ρ A B : ℝ} (hρ0 : 0 < ρ) (hA : 0 < A) (hB : 0 < B) {Γ : Set V}
    (hsep : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ' ≠ γ → A * Real.exp (-(B * ‖γ‖ ^ ρ)) ≤ dist γ γ') :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
      (Γ ∩ Metric.closedBall (0 : V) R).Finite ∧
      ((Γ ∩ Metric.closedBall (0 : V) R).ncard : ℝ) ≤ K * Real.exp (C * R ^ ρ) := by
  set d := Module.finrank ℝ V
  refine ⟨d * (1 / ρ + B) + 1, (2 / A + 1) ^ d, by positivity, by positivity, fun R hR => ?_⟩
  set r : ℝ := A / 2 * Real.exp (-(B * R ^ ρ)) with hr_def
  have hr : 0 < r := by positivity
  have hR0 : 0 ≤ R := by linarith
  set E : ℝ := Real.exp ((1 / ρ + B) * R ^ ρ) with hE_def
  have hRρ : 0 ≤ R ^ ρ := Real.rpow_nonneg hR0 ρ
  have hratio : (R + r) / r ≤ (2 / A + 1) * E := by
    rw [div_le_iff₀ hr]
    have hX := le_exp_rpow_div hρ0 hR
    have h1 : E * Real.exp (-(B * R ^ ρ)) = Real.exp (R ^ ρ / ρ) := by
      rw [hE_def, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have h2 : Real.exp (-(B * R ^ ρ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : 1 ≤ Real.exp (R ^ ρ / ρ) := Real.one_le_exp (by positivity)
    calc R + r = R + A / 2 * Real.exp (-(B * R ^ ρ)) := rfl
      _ ≤ Real.exp (R ^ ρ / ρ) + A / 2 * Real.exp (R ^ ρ / ρ) :=
          add_le_add hX (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      _ = (2 / A + 1) * E * r := by
          rw [hr_def, show (2 / A + 1) * E * (A / 2 * Real.exp (-(B * R ^ ρ))) =
            (2 / A + 1) * (A / 2) * (E * Real.exp (-(B * R ^ ρ))) by ring, h1]
          field_simp
  have hcard : ∀ s : Finset V, (s : Set V) ⊆ Γ ∩ Metric.closedBall 0 R →
      (s.card : ℝ) ≤ (2 / A + 1) ^ d * Real.exp ((d * (1 / ρ + B) + 1) * R ^ ρ) := by
    intro s hs
    have hnorm : ∀ c ∈ s, ‖c‖ ≤ R := fun c hc => by
      have := (hs hc).2
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hpack := card_mul_pow_le_of_separated s hr hR0 hnorm (fun c hc c' hc' hcc' => by
        have h1 := hsep c (hs hc).1 c' (hs hc').1 (Ne.symm hcc')
        have h2 : ‖c‖ ^ ρ ≤ R ^ ρ := Real.rpow_le_rpow (norm_nonneg _) (hnorm c hc) hρ0.le
        have h3 : A * Real.exp (-(B * R ^ ρ)) ≤ A * Real.exp (-(B * ‖c‖ ^ ρ)) := by
          gcongr
        rw [hr_def]
        linarith)
    have hrd : 0 < r ^ d := pow_pos hr d
    have h1 : (s.card : ℝ) ≤ ((R + r) / r) ^ d := by
      rw [div_pow, le_div_iff₀ hrd]
      exact hpack
    calc (s.card : ℝ) ≤ ((R + r) / r) ^ d := h1
      _ ≤ ((2 / A + 1) * E) ^ d := pow_le_pow_left₀ (by positivity) hratio d
      _ = (2 / A + 1) ^ d * Real.exp (d * ((1 / ρ + B) * R ^ ρ)) := by
          rw [mul_pow, hE_def, ← Real.exp_nat_mul]
      _ ≤ (2 / A + 1) ^ d * Real.exp ((d * (1 / ρ + B) + 1) * R ^ ρ) := by
          gcongr (2 / A + 1) ^ d * ?_
          exact Real.exp_le_exp.mpr (by nlinarith)
  exact finite_ncard_le_of_forall_finset hcard


/-- **Proposition 4.3** (`prop:dens-cntg`). Let `0 < ρ < 1` and `Γ ⊆ ℝ^d` be `ρ`-separated. Then
there is `C > 0` with `#{γ ∈ Γ : |γ| ≤ R} ≲ e^{C R^ρ}` for `R ≥ 1` (the sets being finite). -/
theorem proposition_4_3 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {Γ : Set V}
    (hΓ : IsRhoSeparated ρ Γ) :
    ∃ C K : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (Γ ∩ Metric.closedBall (0 : V) R).Finite ∧
      ((Γ ∩ Metric.closedBall (0 : V) R).ncard : ℝ) ≤ K * Real.exp (C * R ^ ρ) := by
  obtain ⟨-, A, B, hA, hB, hsep⟩ := hΓ
  obtain ⟨C, K, hC, -, h⟩ := counting_aux hρ0 hA hB hsep
  exact ⟨C, K, hC, h⟩

/-- If `#F · ε^d < s^d`, some point of `ball x s` is at distance `≥ ε` from every point of `F`. -/
lemma exists_far_point {F : Set V} (hF : F.Finite) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (x : V)
    (h : (F.ncard : ℝ) * ε ^ Module.finrank ℝ V < s ^ Module.finrank ℝ V) :
    ∃ y ∈ Metric.ball x s, ∀ γ ∈ F, ε ≤ dist y γ := by
  by_contra hcon
  push Not at hcon
  let μ : Measure V := volume
  have hsub : Metric.ball x s ⊆ ⋃ γ ∈ hF.toFinset, Metric.ball γ ε := by
    intro y hy
    obtain ⟨γ, hγ, hd⟩ := hcon y hy
    exact Set.mem_biUnion (hF.mem_toFinset.mpr hγ) (Metric.mem_ball.mpr hd)
  have I : ENNReal.ofReal (s ^ Module.finrank ℝ V) * μ (Metric.ball 0 1) ≤
      (hF.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (ε ^ Module.finrank ℝ V) *
        μ (Metric.ball 0 1) :=
    calc ENNReal.ofReal (s ^ Module.finrank ℝ V) * μ (Metric.ball 0 1)
          = μ (Metric.ball x s) := (μ.addHaar_ball_of_pos x hs).symm
      _ ≤ μ (⋃ γ ∈ hF.toFinset, Metric.ball γ ε) := measure_mono hsub
      _ ≤ ∑ γ ∈ hF.toFinset, μ (Metric.ball γ ε) := measure_biUnion_finset_le _ _
      _ = (hF.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (ε ^ Module.finrank ℝ V) *
            μ (Metric.ball 0 1) := by
          simp only [μ.addHaar_ball_of_pos _ hε]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have J := (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos μ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 I
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at J
  rw [Set.ncard_eq_toFinset_card F hF] at h
  linarith

/-- Counting bound for `(Λ ∪ M) ∩ B̄(0, 3R)`. -/
lemma counting_union {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {Λ M : Set V}
    (hΛ : IsRhoSeparated ρ Λ) (hM : IsRhoSeparated ρ M) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
      ((Λ ∪ M) ∩ Metric.closedBall (0 : V) (3 * R)).Finite ∧
      (((Λ ∪ M) ∩ Metric.closedBall (0 : V) (3 * R)).ncard : ℝ) ≤
        K * Real.exp (C * R ^ ρ) := by
  obtain ⟨-, A₁, B₁, hA₁, hB₁, hsep₁⟩ := hΛ
  obtain ⟨-, A₂, B₂, hA₂, hB₂, hsep₂⟩ := hM
  obtain ⟨C₁, K₁, hC₁, hK₁, h₁⟩ := counting_aux hρ0 hA₁ hB₁ hsep₁
  obtain ⟨C₂, K₂, hC₂, hK₂, h₂⟩ := counting_aux hρ0 hA₂ hB₂ hsep₂
  refine ⟨3 * (C₁ + C₂), K₁ + K₂, by positivity, by positivity, fun R hR => ?_⟩
  have h3R : 1 ≤ 3 * R := by linarith
  obtain ⟨hf₁, hc₁⟩ := h₁ (3 * R) h3R
  obtain ⟨hf₂, hc₂⟩ := h₂ (3 * R) h3R
  rw [Set.union_inter_distrib_right]
  refine ⟨hf₁.union hf₂, ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hRρ : 0 ≤ R ^ ρ := Real.rpow_nonneg hR0 ρ
  have h3 : (3 * R) ^ ρ ≤ 3 * R ^ ρ := by
    rw [Real.mul_rpow (by norm_num) hR0]
    gcongr
    calc (3:ℝ) ^ ρ ≤ 3 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
      _ = 3 := Real.rpow_one 3
  have e₁ : Real.exp (C₁ * (3 * R) ^ ρ) ≤ Real.exp (3 * (C₁ + C₂) * R ^ ρ) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have e₂ : Real.exp (C₂ * (3 * R) ^ ρ) ≤ Real.exp (3 * (C₁ + C₂) * R ^ ρ) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc (((Λ ∩ Metric.closedBall 0 (3 * R)) ∪ (M ∩ Metric.closedBall 0 (3 * R))).ncard : ℝ)
      ≤ ((Λ ∩ Metric.closedBall (0 : V) (3 * R)).ncard : ℝ) +
          (M ∩ Metric.closedBall (0 : V) (3 * R)).ncard := by
        exact_mod_cast Set.ncard_union_le _ _
    _ ≤ K₁ * Real.exp (C₁ * (3 * R) ^ ρ) + K₂ * Real.exp (C₂ * (3 * R) ^ ρ) :=
        add_le_add hc₁ hc₂
    _ ≤ K₁ * Real.exp (3 * (C₁ + C₂) * R ^ ρ) + K₂ * Real.exp (3 * (C₁ + C₂) * R ^ ρ) := by
        gcongr
    _ = (K₁ + K₂) * Real.exp (3 * (C₁ + C₂) * R ^ ρ) := by ring

/-- **Proposition 4.4** (`prop:Y-ela-two-sets`). Let `0 < ρ < 1` and `Λ, M ⊆ ℝ^d` be `ρ`-separated.
Then there is an infinite set `Y ⊆ ℝ^d ∖ (Λ ∪ M)` such that `Λ ∪ Y` is `ρ`-separated. -/
theorem proposition_4_4 [Nontrivial V] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {Λ M : Set V}
    (hΛ : IsRhoSeparated ρ Λ) (hM : IsRhoSeparated ρ M) :
    ∃ Y : Set V, Y.Infinite ∧ Y ⊆ (Λ ∪ M)ᶜ ∧ IsRhoSeparated ρ (Λ ∪ Y) := by
  obtain ⟨C₀, K₀, hC₀, hK₀, hcount⟩ := counting_union hρ0 hρ1.le hΛ hM
  obtain ⟨-, A, B, hA, hB, hsepΛ⟩ := hΛ
  have hd : 0 < Module.finrank ℝ V := Module.finrank_pos
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : V)
  set e : V := ‖e₀‖⁻¹ • e₀ with he_def
  have he : ‖e‖ = 1 := norm_smul_inv_norm he₀
  set c : ℝ := 1 / (K₀ + 1) with hc_def
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc_def, div_le_one (by linarith)]
    linarith
  -- one point far from `Λ ∪ M` in each annulus `R < |x| < 2R`
  have key : ∀ R : ℝ, 2 ≤ R → ∃ y : V, R < ‖y‖ ∧ ‖y‖ < 2 * R ∧
      ∀ γ ∈ Λ ∪ M, c * Real.exp (-(C₀ * R ^ ρ)) ≤ dist y γ := by
    intro R hR
    set ε := c * Real.exp (-(C₀ * R ^ ρ)) with hε_def
    have hRρ : 0 ≤ R ^ ρ := Real.rpow_nonneg (by linarith) ρ
    have hε : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      have : Real.exp (-(C₀ * R ^ ρ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc ε = c * Real.exp (-(C₀ * R ^ ρ)) := rfl
        _ ≤ 1 * 1 := mul_le_mul hc1 this (by positivity) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨hfin, hcard⟩ := hcount R (by linarith)
    set F := (Λ ∪ M) ∩ Metric.closedBall (0 : V) (3 * R) with hF_def
    have hFε : (F.ncard : ℝ) * ε ^ Module.finrank ℝ V < (R / 2) ^ Module.finrank ℝ V := by
      have h1 : ε ^ Module.finrank ℝ V ≤ ε := pow_le_of_le_one hε.le hε1 hd.ne'
      have h2 : (F.ncard : ℝ) * ε ≤ K₀ / (K₀ + 1) := by
        calc (F.ncard : ℝ) * ε ≤ K₀ * Real.exp (C₀ * R ^ ρ) * ε :=
              mul_le_mul_of_nonneg_right hcard hε.le
          _ = K₀ * c * (Real.exp (C₀ * R ^ ρ) * Real.exp (-(C₀ * R ^ ρ))) := by
              rw [hε_def]
              ring
          _ = K₀ / (K₀ + 1) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, hc_def]
              ring
      have h3 : K₀ / (K₀ + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have h4 : (1 : ℝ) ≤ (R / 2) ^ Module.finrank ℝ V := one_le_pow₀ (by linarith)
      calc (F.ncard : ℝ) * ε ^ Module.finrank ℝ V ≤ (F.ncard : ℝ) * ε := by gcongr
        _ ≤ K₀ / (K₀ + 1) := h2
        _ < 1 := h3
        _ ≤ (R / 2) ^ Module.finrank ℝ V := h4
    obtain ⟨y, hy, hyF⟩ :=
      exists_far_point hfin hε (by linarith : (0:ℝ) < R / 2) ((3 * R / 2) • e) hFε
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hce : ‖(3 * R / 2) • e‖ = 3 * R / 2 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hy1 : R < ‖y‖ := by
      have := norm_sub_norm_le ((3 * R / 2) • e) y
      rw [norm_sub_rev] at this
      linarith
    have hy2 : ‖y‖ < 2 * R := by
      have := norm_sub_norm_le y ((3 * R / 2) • e)
      linarith
    refine ⟨y, hy1, hy2, fun γ hγ => ?_⟩
    by_cases hγF : γ ∈ Metric.closedBall (0 : V) (3 * R)
    · exact hyF γ ⟨hγ, hγF⟩
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hγF
      have := norm_sub_norm_le γ y
      rw [dist_eq_norm, norm_sub_rev]
      linarith
  -- the radii `R_j = 2 * 4 ^ j`
  set Rr : ℕ → ℝ := fun j => 2 * 4 ^ j with hRr
  have hRr2 : ∀ j, 2 ≤ Rr j := fun j => by
    have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := j)
    simp only [Rr]
    linarith
  choose y hy using fun j : ℕ => key (Rr j) (hRr2 j)
  have hyy : ∀ i j : ℕ, i < j → 1 ≤ dist (y i) (y j) := by
    intro i j hij
    have h4 : 4 * Rr i ≤ Rr j := by
      have : (4:ℝ) ^ (i + 1) ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hij
      rw [pow_succ] at this
      simp only [Rr]
      linarith
    have := norm_sub_norm_le (y j) (y i)
    rw [dist_eq_norm, norm_sub_rev]
    linarith [(hy i).2.1, (hy j).1, hRr2 i]
  have hyy' : ∀ i j : ℕ, i ≠ j → 1 ≤ dist (y i) (y j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hyy i j h
    · rw [dist_comm]
      exact hyy j i h
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have := hyy' i j hne
    rw [hij, dist_self] at this
    linarith
  refine ⟨Set.range y, Set.infinite_range_of_injective hinj, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩ hmem
    have h1 := (hy j).2.2 (y j) hmem
    rw [dist_self] at h1
    have h2 : 0 < c * Real.exp (-(C₀ * Rr j ^ ρ)) := by positivity
    linarith
  · set A' : ℝ := min (min A c) (1 / 2) with hA'_def
    set B' : ℝ := B + 2 * C₀ with hB'_def
    have hA' : 0 < A' := lt_min (lt_min hA hc) (by norm_num)
    have hB' : 0 < B' := by positivity
    have hA'A : A' ≤ A := le_trans (min_le_left _ _) (min_le_left _ _)
    have hA'c : A' ≤ c := le_trans (min_le_left _ _) (min_le_right _ _)
    have hA'h : A' ≤ 1 / 2 := min_le_right _ _
    have hmono : ∀ a b t : ℝ, A' ≤ a → b ≤ B' → 0 ≤ t →
        A' * Real.exp (-(B' * t)) ≤ a * Real.exp (-(b * t)) := by
      intro a b t ha hb ht
      exact mul_le_mul ha (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
        (hA'.le.trans ha)
    have hsmall : ∀ t : ℝ, 0 ≤ t → A' * Real.exp (-(B' * t)) ≤ 1 / 2 := by
      intro t ht
      have : Real.exp (-(B' * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc A' * Real.exp (-(B' * t)) ≤ A' * 1 := by gcongr
        _ ≤ 1 / 2 := by linarith
    have h2ρ : (2:ℝ) ^ ρ ≤ 2 :=
      calc (2:ℝ) ^ ρ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1.le
        _ = 2 := Real.rpow_one 2
    have hsep : ∀ γ ∈ Λ ∪ Set.range y, ∀ γ' ∈ Λ ∪ Set.range y, γ' ≠ γ →
        A' * Real.exp (-(B' * ‖γ‖ ^ ρ)) ≤ dist γ γ' := by
      intro γ hγ γ' hγ' hne
      have hγρ : 0 ≤ ‖γ‖ ^ ρ := Real.rpow_nonneg (norm_nonneg _) ρ
      rcases hγ with hγΛ | ⟨j, rfl⟩
      · rcases hγ' with hγ'Λ | ⟨i, rfl⟩
        · exact (hmono A B _ hA'A (by linarith) hγρ).trans (hsepΛ γ hγΛ γ' hγ'Λ hne)
        · by_cases hcase : 2 * ‖γ‖ < Rr i
          · have := norm_sub_norm_le (y i) γ
            rw [dist_eq_norm, norm_sub_rev]
            linarith [hsmall _ hγρ, (hy i).1, hRr2 i]
          · push Not at hcase
            have h1 := (hy i).2.2 γ (Or.inl hγΛ)
            rw [dist_comm] at h1
            refine le_trans ?_ h1
            have h2 : Rr i ^ ρ ≤ 2 * ‖γ‖ ^ ρ :=
              calc Rr i ^ ρ ≤ (2 * ‖γ‖) ^ ρ :=
                    Real.rpow_le_rpow (by linarith [hRr2 i]) hcase hρ0.le
                _ = 2 ^ ρ * ‖γ‖ ^ ρ := Real.mul_rpow (by norm_num) (norm_nonneg _)
                _ ≤ 2 * ‖γ‖ ^ ρ := by gcongr
            calc A' * Real.exp (-(B' * ‖γ‖ ^ ρ))
                ≤ c * Real.exp (-((2 * C₀) * ‖γ‖ ^ ρ)) :=
                  hmono c (2 * C₀) _ hA'c (by linarith) hγρ
              _ ≤ c * Real.exp (-(C₀ * Rr i ^ ρ)) := by
                  gcongr c * Real.exp ?_
                  nlinarith
      · rcases hγ' with hγ'Λ | ⟨i, rfl⟩
        · have h1 := (hy j).2.2 γ' (Or.inl hγ'Λ)
          refine le_trans ?_ h1
          have h2 : Rr j ^ ρ ≤ ‖y j‖ ^ ρ :=
            Real.rpow_le_rpow (by linarith [hRr2 j]) (hy j).1.le hρ0.le
          calc A' * Real.exp (-(B' * ‖y j‖ ^ ρ))
              ≤ c * Real.exp (-(C₀ * ‖y j‖ ^ ρ)) := hmono c C₀ _ hA'c (by linarith) hγρ
            _ ≤ c * Real.exp (-(C₀ * Rr j ^ ρ)) := by
                gcongr c * Real.exp ?_
                nlinarith
        · have hij : j ≠ i := fun h => hne (by rw [h])
          linarith [hyy' j i hij, hsmall _ hγρ]
    exact ⟨isDiscreteSet_of_separation hρ0.le hA' hsep, A', B', hA', hB', hsep⟩

/-- `∑ₙ e^{-(n+1)^ρ} < ∞` for `ρ > 0`. -/
lemma summable_exp_neg_rpow_nat {ρ : ℝ} (hρ : 0 < ρ) :
    Summable (fun n : ℕ => Real.exp (-(((n : ℝ) + 1) ^ ρ))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 ≤ ρ * m := ⟨⌈2 / ρ⌉₊, by
    have := Nat.le_ceil (2 / ρ)
    rw [div_le_iff₀ hρ] at this
    linarith⟩
  have hsum : Summable (fun n : ℕ => (m.factorial : ℝ) * (((n : ℝ) + 1) ^ (ρ * m))⁻¹) := by
    apply Summable.mul_left
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < ρ * m))
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hsum
  have hx : 0 < ((n : ℝ) + 1) ^ ρ := Real.rpow_pos_of_pos (by positivity) ρ
  have h1 := Real.pow_div_factorial_le_exp _ hx.le m
  have h2 : ((n : ℝ) + 1) ^ (ρ * m) = (((n : ℝ) + 1) ^ ρ) ^ m := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [h2, Real.exp_neg]
  have hpos : 0 < (((n : ℝ) + 1) ^ ρ) ^ m := pow_pos hx m
  have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hfac] at h1
  rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), mul_inv, inv_inv]
  calc (m.factorial : ℝ)⁻¹ * (((n : ℝ) + 1) ^ ρ) ^ m
      ≤ (m.factorial : ℝ)⁻¹ * (Real.exp (((n : ℝ) + 1) ^ ρ) * m.factorial) := by gcongr
    _ = Real.exp (((n : ℝ) + 1) ^ ρ) := by field_simp

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Summation over unit shells: a counting bound `#(Γ ∩ B̄(0,R)) ≤ K e^{C R^ρ}` gives
`∑_{γ ∈ Γ} e^{-(C+1)(|γ|+1)^ρ} < ∞`. -/
lemma summable_of_counting {ρ C K : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hK : 0 ≤ K) {Γ : Set V}
    (hcount : ∀ R : ℝ, 1 ≤ R → (Γ ∩ Metric.closedBall (0 : V) R).Finite ∧
      ((Γ ∩ Metric.closedBall (0 : V) R).ncard : ℝ) ≤ K * Real.exp (C * R ^ ρ)) :
    Summable (fun γ : Γ => Real.exp (-((C + 1) * (‖(γ : V)‖ + 1) ^ ρ))) := by
  classical
  set g : Γ → ℝ := fun γ => Real.exp (-((C + 1) * (‖(γ : V)‖ + 1) ^ ρ)) with hg
  set a : ℕ → ℝ := fun n => Real.exp (-(((n : ℝ) + 1) ^ ρ)) with ha_def
  have ha : Summable a := summable_exp_neg_rpow_nat hρ
  refine summable_of_sum_le (c := K * ∑' n, a n) (fun γ => (Real.exp_pos _).le) (fun u => ?_)
  set k : Γ → ℕ := fun γ => ⌊‖(γ : V)‖⌋₊ with hk
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image k) (g := k)
    (fun γ hγ => Finset.mem_image_of_mem k hγ)]
  have hshell : ∀ n : ℕ, ∑ γ ∈ u with k γ = n, g γ ≤ K * a n := by
    intro n
    have hterm : ∀ γ ∈ u.filter (fun γ => k γ = n),
        g γ ≤ Real.exp (-((C + 1) * ((n : ℝ) + 1) ^ ρ)) := by
      intro γ hγ
      have hkn : k γ = n := (Finset.mem_filter.mp hγ).2
      have hn : (n : ℝ) ≤ ‖(γ : V)‖ := by
        rw [← hkn]
        exact Nat.floor_le (norm_nonneg _)
      have h1 : ((n : ℝ) + 1) ^ ρ ≤ (‖(γ : V)‖ + 1) ^ ρ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hρ.le
      apply Real.exp_le_exp.mpr
      nlinarith
    have hcardle : ((u.filter (fun γ => k γ = n)).card : ℝ) ≤
        K * Real.exp (C * ((n : ℝ) + 1) ^ ρ) := by
      obtain ⟨hfin, hle⟩ := hcount ((n : ℝ) + 1) (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
      refine le_trans ?_ hle
      have : (u.filter (fun γ => k γ = n)).card ≤
          (Γ ∩ Metric.closedBall (0 : V) ((n : ℝ) + 1)).ncard := by
        rw [← Finset.card_map (Function.Embedding.subtype _), ← Set.ncard_coe_finset]
        apply Set.ncard_le_ncard _ hfin
        intro x hx
        simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
          Finset.mem_coe] at hx
        obtain ⟨γ, hγ, rfl⟩ := hx
        refine ⟨γ.2, ?_⟩
        have hkn : k γ = n := (Finset.mem_filter.mp hγ).2
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := Nat.lt_floor_add_one ‖(γ : V)‖
        have h2 : (⌊‖(γ : V)‖⌋₊ : ℝ) = n := by
          rw [← hkn]
        linarith
      exact_mod_cast this
    calc ∑ γ ∈ u with k γ = n, g γ
        ≤ (u.filter (fun γ => k γ = n)).card • Real.exp (-((C + 1) * ((n : ℝ) + 1) ^ ρ)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (u.filter (fun γ => k γ = n)).card * Real.exp (-((C + 1) * ((n : ℝ) + 1) ^ ρ)) := by
          rw [nsmul_eq_mul]
      _ ≤ K * Real.exp (C * ((n : ℝ) + 1) ^ ρ) * Real.exp (-((C + 1) * ((n : ℝ) + 1) ^ ρ)) := by
          gcongr
      _ = K * a n := by
          simp only [ha_def]
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  calc ∑ n ∈ u.image k, ∑ γ ∈ u with k γ = n, g γ ≤ ∑ n ∈ u.image k, K * a n :=
        Finset.sum_le_sum fun n _ => hshell n
    _ ≤ ∑' n, K * a n := (ha.mul_left K).sum_le_tsum _ (fun n _ => by positivity)
    _ = K * ∑' n, a n := tsum_mul_left

/-- **Proposition 4.5** (`prop:cntg-sum`). Let `0 < ρ < 1` and `Γ ⊆ ℝ^d` be `ρ`-separated. If
`η > ρ` and `τ > 0`, then `∑_{γ ∈ Γ} e^{-τ|γ|^η} < ∞`. -/
theorem proposition_4_5 {ρ η τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρη : ρ < η) (hτ : 0 < τ)
    {Γ : Set V} (hΓ : IsRhoSeparated ρ Γ) :
    Summable (fun γ : Γ => Real.exp (-(τ * ‖(γ : V)‖ ^ η))) := by
  obtain ⟨-, A, B, hA, hB, hsep⟩ := hΓ
  obtain ⟨C, K, hC, hK, hcount⟩ := counting_aux hρ0 hA hB hsep
  have hg := summable_of_counting hρ0 hC.le hK hcount
  set D := C + 1 with hD_def
  have hD : 0 ≤ D := by linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hρη)).eventually_ge_atTop (2 * D / τ))
  set R₁ := max R₀ 1 with hR₁
  set Mc := Real.exp (D * (R₁ + 1) ^ ρ) with hMc_def
  refine Summable.of_nonneg_of_le (fun γ => (Real.exp_pos _).le) (fun γ => ?_) (hg.mul_left Mc)
  have hMc : Mc * Real.exp (-(D * (‖(γ : V)‖ + 1) ^ ρ)) =
      Real.exp (D * (R₁ + 1) ^ ρ - D * (‖(γ : V)‖ + 1) ^ ρ) := by
    rw [hMc_def, ← Real.exp_add]
    ring_nf
  rw [hMc, Real.exp_le_exp]
  have hR₁1 : 1 ≤ R₁ := le_max_right _ _
  by_cases hγ : ‖(γ : V)‖ ≤ R₁
  · have h1 : (‖(γ : V)‖ + 1) ^ ρ ≤ (R₁ + 1) ^ ρ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le
    have h2 : 0 ≤ τ * ‖(γ : V)‖ ^ η :=
      mul_nonneg hτ.le (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith
  · push Not at hγ
    set t := ‖(γ : V)‖ with ht_def
    have ht1 : 1 ≤ t := le_trans hR₁1 hγ.le
    have ht0 : 0 < t := by linarith
    have hpow : 2 * D / τ ≤ t ^ (η - ρ) := hR₀ t (le_trans (le_max_left _ _) hγ.le)
    have hsplit : t ^ η = t ^ (η - ρ) * t ^ ρ := by
      rw [← Real.rpow_add ht0]
      ring_nf
    have h2t : (t + 1) ^ ρ ≤ 2 * t ^ ρ := by
      calc (t + 1) ^ ρ ≤ (2 * t) ^ ρ := Real.rpow_le_rpow (by positivity) (by linarith) hρ0.le
        _ = 2 ^ ρ * t ^ ρ := Real.mul_rpow (by norm_num) ht0.le
        _ ≤ 2 * t ^ ρ := by
          gcongr
          calc (2:ℝ) ^ ρ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1.le
            _ = 2 := Real.rpow_one 2
    have htρ : 0 ≤ t ^ ρ := Real.rpow_nonneg ht0.le ρ
    have hτη : 2 * D * t ^ ρ ≤ τ * t ^ η := by
      rw [hsplit]
      have := (div_le_iff₀ hτ).mp hpow
      nlinarith
    have hR1 : 0 ≤ D * (R₁ + 1) ^ ρ := mul_nonneg hD (Real.rpow_nonneg (by positivity) _)
    nlinarith

end FLUP
