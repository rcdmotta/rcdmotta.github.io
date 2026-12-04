import FractionalLaplacianUP.Sec4.Separated
import FractionalLaplacianUP.Sec3.ZerosDecay

/-!
# Section 4.2: a finite upper `Φ_{α,c}`-density also gives the counting estimate

The paper remarks (before Proposition 4.3) that `D^+_{Φ_{α,c}}(Γ) < ∞` implies the same counting
estimate as `(1/α)`-separation, and proves the estimate only for `ρ`-separated sets.  Here the
density version is proved for discrete `Γ`.  A finite upper density gives a radius `ρ₀ ≥ 1` such
that every ball `B(u, ρ₀)` with `|u| ≥ ρ₀ + 1` (such balls lie in `Φ(ℝ^d)`) contains boundedly many
points of `Φ(Γ)`.  The images of the points with `|Φ(γ)| ≥ ρ₀ + 1` and `|γ| ≤ R` lie in the shell
`ρ₀ + 1 ≤ |u| ≤ e^{(R/c)^{1/α}}`; they are covered by such balls centred at a maximal `1`-separated
subset of them, which has at most `(3 e^{(R/c)^{1/α}})^d` points by packing.  The remaining points
lie in a fixed ball and form a finite set.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

namespace DensityCounting

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A maximal `1`-separated subset (Zorn). -/
lemma exists_maximal_separated (P : Set V) :
    ∃ S ⊆ P, (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ dist s s') ∧ ∀ p ∈ P, ∃ s ∈ S, dist p s < 1 := by
  let 𝒮 : Set (Set V) := {S | S ⊆ P ∧ ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ dist s s'}
  obtain ⟨S, hS⟩ := zorn_subset 𝒮 (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun A hA => (hc hA).1
    · rintro s ⟨A, hA, hsA⟩ s' ⟨B, hB, hsB⟩ hne
      rcases hchain.total hA hB with hAB | hBA
      · exact (hc hB).2 s (hAB hsA) s' hsB hne
      · exact (hc hA).2 s hsA s' (hBA hsB) hne)
  refine ⟨S, hS.prop.1, hS.prop.2, fun p hp => ?_⟩
  by_contra! hcon
  have hmem : insert p S ∈ 𝒮 := by
    refine ⟨Set.insert_subset hp hS.prop.1, ?_⟩
    rintro s (rfl | hs) s' (rfl | hs') hne
    · exact absurd rfl hne
    · exact hcon s' hs'
    · rw [dist_comm]; exact hcon s hs
    · exact hS.prop.2 s hs s' hs' hne
  have hpS : p ∈ S := hS.2 hmem (Set.subset_insert _ _) (Set.mem_insert _ _)
  have := hcon p hpS
  rw [dist_self] at this
  linarith

omit [MeasurableSpace V] [BorelSpace V] in
/-- A discrete set meets every closed ball in a finite set. -/
lemma finite_inter_closedBall {Γ : Set V} (hΓ : IsDiscreteSet Γ) (R : ℝ) :
    (Γ ∩ Metric.closedBall (0 : V) R).Finite := by
  by_contra hinf
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall 0 R) Set.inter_subset_right
  exact hΓ z (hz.mono (Filter.principal_mono.2 Set.inter_subset_left))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `Φ_{α,c}` is injective (`Ψ_{α,c}` is a left inverse off `0`, and `|Φ_{α,c}| > 1` there). -/
lemma Phi_injective {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Function.Injective (Phi α c : V → V) := by
  intro x y hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [hx, hy]
  · exfalso
    have h := norm_Phi_of_ne (α := α) (c := c) hy
    rw [← hxy, hx, Phi_zero, norm_zero] at h
    exact (Real.exp_pos _).ne' h.symm
  · exfalso
    have h := norm_Phi_of_ne (α := α) (c := c) hx
    rw [hxy, hy, Phi_zero, norm_zero] at h
    exact (Real.exp_pos _).ne' h.symm
  · rw [← Psi_Phi hα hc hx, ← Psi_Phi hα hc hy, hxy]

/-- A finite upper `Φ_{α,c}`-density gives a radius `ρ₀ ≥ 1` and a bound `K₁` such that every
ball `B(u, ρ₀) ⊆ Φ_{α,c}(ℝ^d)` with `|u| ≥ ρ₀ + 1` contains at most `K₁` points of `Φ_{α,c}(Γ)`. -/
lemma exists_uniform_ball_bound [Nontrivial V] {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {Γ : Set V} (hD : upperDensity (Phi α c) Γ < ⊤) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∃ K₁ : ℕ, ∀ u : V, ρ₀ + 1 ≤ ‖u‖ →
      (Phi α c '' Γ ∩ Metric.ball u ρ₀).encard ≤ K₁ := by
  obtain ⟨b, hDb, hb⟩ := exists_between hD
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hDb)
  set ω := volume (Metric.ball (0 : V) 1)
  have hω0 : 0 < ω := Metric.measure_ball_pos volume 0 one_pos
  have hωtop : ω ≠ ∞ := measure_ball_lt_top.ne
  set ωr := ω.toReal
  have hωr : 0 < ωr := ENNReal.toReal_pos hω0.ne' hωtop
  set ρ₀ := max 1 (r₀ / ωr)
  have hρ₀1 : 1 ≤ ρ₀ := le_max_left _ _
  have hρ₀ : 0 < ρ₀ := by linarith
  set L := b * volume (Metric.ball (0 : V) ρ₀)
  have hL : L ≠ ⊤ := ENNReal.mul_ne_top hb.ne measure_ball_lt_top.ne
  refine ⟨ρ₀, hρ₀1, ⌈L.toReal⌉₊, fun u hu => ?_⟩
  set r := (volume (Metric.ball u ρ₀)).toReal with hr_def
  have hvol : volume (Metric.ball u ρ₀) = ENNReal.ofReal r :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hr : r₀ ≤ r := by
    have hball : volume (Metric.ball u ρ₀) = ENNReal.ofReal (ρ₀ ^ Module.finrank ℝ V) * ω :=
      Measure.addHaar_ball_of_pos volume u hρ₀
    have hr_eq : r = ρ₀ ^ Module.finrank ℝ V * ωr := by
      rw [hr_def, hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hn : Module.finrank ℝ V ≠ 0 := Module.finrank_pos.ne'
    have h1 : ρ₀ ≤ ρ₀ ^ Module.finrank ℝ V := le_self_pow₀ hρ₀1 hn
    have h2 : r₀ / ωr ≤ ρ₀ := le_max_right _ _
    rw [hr_eq]
    calc r₀ = r₀ / ωr * ωr := by field_simp
      _ ≤ ρ₀ * ωr := by gcongr
      _ ≤ ρ₀ ^ Module.finrank ℝ V * ωr := by gcongr
  have hmem : ((Phi α c '' Γ ∩ Metric.ball u ρ₀).encard : ℝ≥0∞) / volume (Metric.ball u ρ₀) ∈
      densityRatios (Phi α c) Γ r :=
    ⟨u, ρ₀, hρ₀, ball_subset_range_Phi hα hc hu, hvol, rfl⟩
  have hlt : ((Phi α c '' Γ ∩ Metric.ball u ρ₀).encard : ℝ≥0∞) / volume (Metric.ball u ρ₀) < b :=
    (le_sSup hmem).trans_lt (hr₀ r hr)
  rw [ENNReal.div_lt_iff (Or.inl (Metric.measure_ball_pos volume u hρ₀).ne')
    (Or.inl measure_ball_lt_top.ne), Measure.addHaar_ball_center] at hlt
  have hle : ((Phi α c '' Γ ∩ Metric.ball u ρ₀).encard : ℝ≥0∞) ≤ ((⌈L.toReal⌉₊ : ℕ∞) : ℝ≥0∞) := by
    rw [ENat.toENNReal_coe]
    calc ((Phi α c '' Γ ∩ Metric.ball u ρ₀).encard : ℝ≥0∞) ≤ L := hlt.le
      _ = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL).symm
      _ ≤ ENNReal.ofReal (⌈L.toReal⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      _ = (⌈L.toReal⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast _
  exact ENat.toENNReal_le.1 hle

end DensityCounting

/-- Remark before Proposition 4.3: if `Γ` is discrete and `D^+_{Φ_{α,c}}(Γ) < ∞`, then
`#{γ ∈ Γ : |γ| ≤ R} ≲ e^{C R^{1/α}}` for `R ≥ 1`. -/
theorem counting_of_upperDensity_Phi [Nontrivial V] {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {Γ : Set V} (hΓ : IsDiscreteSet Γ) (hD : upperDensity (Phi α c) Γ < ⊤) :
    ∃ C K : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (Γ ∩ Metric.closedBall (0 : V) R).Finite ∧
      ((Γ ∩ Metric.closedBall (0 : V) R).ncard : ℝ) ≤ K * Real.exp (C * R ^ (1 / α)) := by
  obtain ⟨ρ₀, hρ₀1, K₁, hK₁⟩ := DensityCounting.exists_uniform_ball_bound hα hc hD
  set d := Module.finrank ℝ V
  have hd : 1 ≤ d := Module.finrank_pos
  have hlog : 0 ≤ Real.log (ρ₀ + 1) := Real.log_nonneg (by linarith)
  set R₁ := c * Real.log (ρ₀ + 1) ^ α with hR₁_def
  have hR₁ : 0 ≤ R₁ := mul_nonneg hc.le (Real.rpow_nonneg hlog _)
  -- points of `Γ` with `|γ| > R₁` are sent to `{|u| ≥ ρ₀ + 1}`
  have hfar : ∀ γ : V, R₁ < ‖γ‖ → γ ≠ 0 ∧ ρ₀ + 1 ≤ ‖Phi α c γ‖ := by
    intro γ hγ
    have hγ0 : γ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hγ
      linarith
    refine ⟨hγ0, ?_⟩
    rw [norm_Phi_of_ne hγ0]
    have h1 : (R₁ / c) ^ (1 / α) = Real.log (ρ₀ + 1) := by
      rw [hR₁_def, mul_div_cancel_left₀ _ hc.ne', one_div, Real.rpow_rpow_inv hlog hα.ne']
    have h2 : (R₁ / c) ^ (1 / α) ≤ (‖γ‖ / c) ^ (1 / α) := by
      gcongr
    calc ρ₀ + 1 = Real.exp (Real.log (ρ₀ + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((‖γ‖ / c) ^ (1 / α)) := by
          rw [← h1]
          exact Real.exp_le_exp.2 h2
  set C := (d : ℝ) / c ^ (1 / α) with hC_def
  have hC : 0 < C := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc _
    positivity
  refine ⟨C, (Γ ∩ Metric.closedBall (0 : V) R₁).ncard + K₁ * 3 ^ d, hC, fun R hR =>
    ⟨DensityCounting.finite_inter_closedBall hΓ R, ?_⟩⟩
  have hR0 : 0 ≤ R := by linarith
  set T := Real.exp ((R / c) ^ (1 / α)) with hT_def
  have hT1 : 1 ≤ T := Real.one_le_exp (by positivity)
  set A := Γ ∩ Metric.closedBall (0 : V) R
  set A₁ := Γ ∩ Metric.closedBall (0 : V) R₁
  set A₂ := A \ Metric.closedBall (0 : V) R₁
  have hAfin : A.Finite := DensityCounting.finite_inter_closedBall hΓ R
  have hA₁fin : A₁.Finite := DensityCounting.finite_inter_closedBall hΓ R₁
  have hA₂fin : A₂.Finite := hAfin.sdiff
  have hAsplit : A.ncard ≤ A₁.ncard + A₂.ncard := by
    refine (Set.ncard_le_ncard ?_ (hA₁fin.union hA₂fin)).trans (Set.ncard_union_le _ _)
    intro γ hγ
    by_cases h : γ ∈ Metric.closedBall (0 : V) R₁
    · exact Or.inl ⟨hγ.1, h⟩
    · exact Or.inr ⟨hγ, h⟩
  -- the image `P = Φ(A₂)` lies in the shell `ρ₀ + 1 ≤ |u| ≤ T`
  set P := Phi α c '' A₂
  have hPfin : P.Finite := hA₂fin.image _
  have hA₂P : A₂.ncard = P.ncard :=
    (Set.ncard_image_of_injective _ (DensityCounting.Phi_injective hα hc)).symm
  have hPnorm : ∀ p ∈ P, ρ₀ + 1 ≤ ‖p‖ ∧ ‖p‖ ≤ T := by
    rintro _ ⟨γ, ⟨⟨-, hγR⟩, hγR₁⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hγR hγR₁
    obtain ⟨hγ0, hγρ⟩ := hfar γ (not_le.1 hγR₁)
    refine ⟨hγρ, ?_⟩
    rw [norm_Phi_of_ne hγ0, hT_def]
    gcongr
  -- a maximal `1`-separated subset `N ⊆ P`: at most `(3T)^d` points by packing
  obtain ⟨N, hNP, hNsep, hNcov⟩ := DensityCounting.exists_maximal_separated P
  have hNfin : N.Finite := hPfin.subset hNP
  have hNcard : (hNfin.toFinset.card : ℝ) ≤ (3 * T) ^ d := by
    have hpack := card_mul_pow_le_of_separated hNfin.toFinset (r := 1 / 2) (R := T)
      (by norm_num) (by linarith)
      (fun x hx => (hPnorm x (hNP (hNfin.mem_toFinset.1 hx))).2)
      (fun x hx y hy hxy => by
        have := hNsep x (hNfin.mem_toFinset.1 hx) y (hNfin.mem_toFinset.1 hy) hxy
        linarith)
    have h1 : (T + 1 / 2) ^ d ≤ (3 * T / 2) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have h2 : (hNfin.toFinset.card : ℝ) * (1 / 2) ^ d ≤ (3 * T) ^ d * (1 / 2) ^ d := by
      calc (hNfin.toFinset.card : ℝ) * (1 / 2) ^ d ≤ (T + 1 / 2) ^ d := hpack
        _ ≤ (3 * T / 2) ^ d := h1
        _ = (3 * T) ^ d * (1 / 2) ^ d := by rw [← mul_pow]; ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- the balls `B(n, ρ₀)`, `n ∈ N`, cover `P` and each contains at most `K₁` points of `Φ(Γ)`
  have hcov : P ⊆ ⋃ n ∈ hNfin.toFinset, (Phi α c '' Γ ∩ Metric.ball n ρ₀) := by
    intro p hp
    obtain ⟨n, hn, hpn⟩ := hNcov p hp
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
    refine ⟨n, hn, ?_, ?_⟩
    · obtain ⟨γ, hγ, rfl⟩ := hp
      exact ⟨γ, hγ.1.1, rfl⟩
    · rw [Metric.mem_ball]
      linarith
  have hPcard : P.ncard ≤ hNfin.toFinset.card * K₁ := by
    have h2 : P.encard ≤ ∑ n ∈ hNfin.toFinset, (Phi α c '' Γ ∩ Metric.ball n ρ₀).encard :=
      (Set.encard_le_encard hcov).trans (Finset.set_encard_biUnion_le _ _)
    have h3 : ∑ n ∈ hNfin.toFinset, (Phi α c '' Γ ∩ Metric.ball n ρ₀).encard ≤
        ∑ _n ∈ hNfin.toFinset, (K₁ : ℕ∞) :=
      Finset.sum_le_sum fun n hn => hK₁ n (hPnorm n (hNP (hNfin.mem_toFinset.1 hn))).1
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : (P.ncard : ℕ∞) ≤ ((hNfin.toFinset.card * K₁ : ℕ) : ℕ∞) := by
      rw [hPfin.cast_ncard_eq, Nat.cast_mul]
      exact h2.trans h3
    exact_mod_cast h4
  -- conclusion: `T^d = e^{d (R/c)^{1/α}} = e^{C R^{1/α}}`
  have hTd : T ^ d = Real.exp (C * R ^ (1 / α)) := by
    rw [hT_def, ← Real.exp_nat_mul, Real.div_rpow hR0 hc.le, hC_def]
    congr 1
    ring
  have hE : 1 ≤ Real.exp (C * R ^ (1 / α)) := Real.one_le_exp (by positivity)
  calc (A.ncard : ℝ) ≤ A₁.ncard + P.ncard := by
        rw [← hA₂P]
        exact_mod_cast hAsplit
    _ ≤ A₁.ncard + (hNfin.toFinset.card : ℝ) * K₁ := by
        have : (P.ncard : ℝ) ≤ (hNfin.toFinset.card * K₁ : ℕ) := by exact_mod_cast hPcard
        push_cast at this
        linarith
    _ ≤ A₁.ncard + (3 * T) ^ d * K₁ := by
        have := mul_le_mul_of_nonneg_right hNcard (Nat.cast_nonneg K₁ : (0 : ℝ) ≤ K₁)
        linarith
    _ = A₁.ncard + K₁ * 3 ^ d * Real.exp (C * R ^ (1 / α)) := by
        rw [mul_pow, hTd]
        ring
    _ ≤ (A₁.ncard + K₁ * 3 ^ d) * Real.exp (C * R ^ (1 / α)) := by
        rw [add_mul]
        have := le_mul_of_one_le_right (Nat.cast_nonneg A₁.ncard : (0 : ℝ) ≤ A₁.ncard) hE
        linarith

end FLUP
