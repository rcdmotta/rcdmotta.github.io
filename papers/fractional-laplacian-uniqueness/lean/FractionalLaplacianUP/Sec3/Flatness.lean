import FractionalLaplacianUP.Defs

/-!
# Section 3.2: the flatness mechanism (Lemmas 3.5 and 3.6)

If `g` is smooth and `|ξ|^{2s} g` is smooth near the origin (`0 < s < 1`), then `g` vanishes to
infinite order at the origin.  Lemma 3.5 is the one-dimensional statement for an arbitrary
non-smooth continuous factor `h`; Lemma 3.6 is the `d`-dimensional statement for `h = |ξ|^{2s}`.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section

namespace FLUP

/-! ### Auxiliary one-dimensional calculus -/

/-- On an open set, the iterated derivatives of a smooth function are smooth. -/
theorem contDiffOn_iteratedDeriv_of_isOpen_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} {J : Set ℝ} (hJ : IsOpen J) (hF : ContDiffOn ℝ ∞ F J) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k F) J := by
  induction k generalizing F with
  | zero => simpa using hF
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih (hF.deriv_of_isOpen hJ (by simp))

/-- Hadamard division. If `F` is smooth on an open interval `J ∋ a` and `F^{(j)}(a) = 0` for
`j < m`, then `F(y) = (y - a)^m u(y)` on `J` with `u` smooth on `J` and `u(a) = F^{(m)}(a)/m!`.
Here `u(y) = (m-1)!⁻¹ ∫₀¹ (1-t)^{m-1} F^{(m)}(a + t(y-a)) dt` (Taylor's formula with integral
remainder). -/
theorem exists_eq_pow_smul_of_iteratedDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) (hF : ContDiffOn ℝ ∞ F J)
    {a : ℝ} (ha : a ∈ J) (m : ℕ) (hvan : ∀ j < m, iteratedDeriv j F a = 0) :
    ∃ u : ℝ → E, ContDiffOn ℝ ∞ u J ∧ (∀ y ∈ J, F y = (y - a) ^ m • u y) ∧
      u a = ((m.factorial : ℝ)⁻¹) • iteratedDeriv m F a := by
  rcases m with _ | m
  · exact ⟨F, hF, fun y _ => by simp, by simp⟩
  refine ⟨fun y => ((m.factorial : ℝ)⁻¹) • ∫ t in (0:ℝ)..1,
      (1 - t) ^ m • iteratedDeriv (m + 1) F (a + t * (y - a)), ?_, ?_, ?_⟩
  · -- smoothness
    apply ContDiffOn.const_smul
    apply ContDiffOn.parametric_intervalIntegral hJ
    have h1 : ContDiffOn ℝ ∞ (iteratedDeriv (m + 1) F) J :=
      contDiffOn_iteratedDeriv_of_isOpen_aux hJ hF (m + 1)
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv (m + 1) F (a + p.2 * (p.1 - a)))
        (J ×ˢ Set.uIcc (0:ℝ) 1) := by
      refine h1.comp
        (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a + p.2 * (p.1 - a))).contDiffOn ?_
      intro p hp
      rw [uIcc_of_le zero_le_one] at hp
      have := hJc.add_smul_sub_mem ha hp.1 hp.2
      simpa [smul_eq_mul] using this
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 - p.2) ^ m) := by fun_prop
    exact h3.contDiffOn.smul h2
  · intro y hy
    have key := map_add_eq_sum_add_integral_iteratedFDeriv (f := F) (x := a) (y := y - a)
      (n := m) (fun t ht => ?_)
    · rw [add_sub_cancel] at key
      rw [key]
      have hsum : ∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹) • (iteratedFDeriv ℝ k F a (fun _ => y - a)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hvan k (Finset.mem_range.1 hk)]
        simp
      rw [hsum, zero_add]
      simp_rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [smul_comm]
      congr 1
      rw [← intervalIntegral.integral_smul]
      congr 1
      ext t
      rw [smul_comm]
    · have hmem : a + t • (y - a) ∈ J := hJc.add_smul_sub_mem ha hy ht
      exact (hF.contDiffAt (hJ.mem_nhds hmem)).of_le (by exact_mod_cast le_top)
  · simp only [sub_self, mul_zero, add_zero]
    rw [intervalIntegral.integral_smul_const]
    have : ∫ t in (0:ℝ)..1, (1 - t) ^ m = 1 / (m + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ m) 1]
      simp [integral_pow]
    rw [this, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-- `y - a → 0` as `y → a`. -/
theorem tendsto_sub_self_nhds_zero (a : ℝ) : Tendsto (fun y : ℝ => y - a) (𝓝 a) (𝓝 0) := by
  simpa using (tendsto_id.sub_const a : Tendsto (fun y : ℝ => y - a) (𝓝 a) (𝓝 (a - a)))

/-- If the derivatives of order `< n` of a smooth `F` vanish at `a`, then
`F(y) = O((y - a)^n)` as `y → a`. -/
theorem isBigO_pow_of_iteratedDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) (hF : ContDiffOn ℝ ∞ F J)
    {a : ℝ} (ha : a ∈ J) (n : ℕ) (hvan : ∀ j < n, iteratedDeriv j F a = 0) :
    F =O[𝓝 a] (fun y => (y - a) ^ n) := by
  obtain ⟨u, hu, hFu, -⟩ := exists_eq_pow_smul_of_iteratedDeriv_eq_zero hJ hJc hF ha n hvan
  have hu1 : u =O[𝓝 a] (fun _ => (1 : ℝ)) :=
    ((hu.continuousOn.continuousAt (hJ.mem_nhds ha)).tendsto).isBigO_one ℝ
  have h2 : (fun y => (y - a) ^ n • u y) =O[𝓝 a] (fun y => (y - a) ^ n • (1 : ℝ)) :=
    (Asymptotics.isBigO_refl (fun y => (y - a) ^ n) _).smul hu1
  simp only [smul_eq_mul, mul_one] at h2
  refine Asymptotics.IsBigO.congr' h2 ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [hJ.mem_nhds ha] with y hy
  exact (hFu y hy).symm

/-- Conversely, if a smooth `F` satisfies `F(y) = O((y - a)^n)` as `y → a`, then its derivatives
of order `< n` vanish at `a`. -/
theorem iteratedDeriv_eq_zero_of_isBigO_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : Convex ℝ J) (hF : ContDiffOn ℝ ∞ F J)
    {a : ℝ} (ha : a ∈ J) (n : ℕ) (hO : F =O[𝓝 a] (fun y => (y - a) ^ n)) :
    ∀ j < n, iteratedDeriv j F a = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hjn
  obtain ⟨u, hu, hFu, hua⟩ := exists_eq_pow_smul_of_iteratedDeriv_eq_zero hJ hJc hF ha j
    (fun i hi => ih i hi (hi.trans hjn))
  -- `F = O((y - a)^(j + 1))`, hence `u(y) = O(y - a)` and `u(a) = 0`
  have hO' : F =O[𝓝 a] (fun y => (y - a) ^ (j + 1)) := by
    rcases (Nat.succ_le_of_lt hjn).eq_or_lt with h | h
    · subst h; exact hO
    · exact hO.trans ((Asymptotics.isLittleO_pow_pow h).comp_tendsto
        (tendsto_sub_self_nhds_zero a)).isBigO
  obtain ⟨C, hC⟩ := hO'.bound
  have hbound : ∀ᶠ y in 𝓝[≠] a, ‖u y‖ ≤ C * ‖y - a‖ := by
    have h1 : ∀ᶠ y in 𝓝[≠] a, y ∈ J := nhdsWithin_le_nhds (hJ.mem_nhds ha)
    filter_upwards [nhdsWithin_le_nhds hC, h1, self_mem_nhdsWithin] with y hy hyJ hya
    rw [hFu y hyJ, norm_smul, norm_pow, norm_pow, pow_succ] at hy
    have hpos : 0 < ‖y - a‖ ^ j := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hya)) j
    nlinarith
  have hlim : Tendsto u (𝓝[≠] a) (𝓝 0) := by
    refine (Asymptotics.IsBigO.of_bound C hbound).trans_tendsto ?_
    exact (tendsto_sub_self_nhds_zero a).mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto u (𝓝[≠] a) (𝓝 (u a)) :=
    (hu.continuousOn.continuousAt (hJ.mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds
  have hu0 : u a = 0 := tendsto_nhds_unique hlim' hlim
  rw [hua] at hu0
  rcases smul_eq_zero.1 hu0 with h | h
  · exact absurd h (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j))
  · exact h

/-! ### The one-dimensional results -/

/-- **Lemma 3.5** (`lem:non-smooth-one-dim`). Let `I ⊆ ℝ` be an open interval, `f ∈ C^∞(I)` and
`h ∈ C(I)` with `g = f h ∈ C^∞(I)`. If `h` is not smooth at `a ∈ I` (no neighbourhood of `a` on
which `h` is `C^∞`), then `f^{(k)}(a) = g^{(k)}(a) = 0` for all `k`. -/
theorem lemma_3_5 {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {f h : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f I) (hh : ContinuousOn h I)
    (hg : ContDiffOn ℝ ∞ (fun t => f t * h t) I) {a : ℝ} (ha : a ∈ I)
    (hns : ¬ ∃ U ∈ 𝓝 a, ContDiffOn ℝ ∞ h U) (k : ℕ) :
    iteratedDeriv k f a = 0 ∧ iteratedDeriv k (fun t => f t * h t) a = 0 := by
  have hIcv : Convex ℝ I := hIc.convex
  have hIa : I ∈ 𝓝 a := hI.mem_nhds ha
  have hh1 : h =O[𝓝 a] (fun _ => (1 : ℝ)) := (hh.continuousAt hIa).tendsto.isBigO_one ℝ
  -- Step 1: `f` is flat at `a`
  have hflat : ∀ k, iteratedDeriv k f a = 0 := by
    by_contra hne'
    have hne : ∃ k, iteratedDeriv k f a ≠ 0 := not_forall.1 hne'
    classical
    let m := Nat.find hne
    have hm : iteratedDeriv m f a ≠ 0 := Nat.find_spec hne
    have hlt : ∀ j < m, iteratedDeriv j f a = 0 := fun j hj => by
      by_contra H; exact Nat.find_min hne hj H
    -- `f(y) = (y - a)^m u(y)` with `u(a) ≠ 0`
    obtain ⟨u, hu, hfu, hua⟩ := exists_eq_pow_smul_of_iteratedDeriv_eq_zero hI hIcv hf ha m hlt
    have hua0 : u a ≠ 0 := by
      rw [hua]
      exact smul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m)) hm
    -- `f h = O((y - a)^m)`, so `f h = (y - a)^m v(y)` with `v` smooth
    have hfO : f =O[𝓝 a] (fun y => (y - a) ^ m) :=
      isBigO_pow_of_iteratedDeriv_eq_zero hI hIcv hf ha m hlt
    have hgO : (fun t => f t * h t) =O[𝓝 a] (fun y => (y - a) ^ m) := by
      simpa using hfO.mul hh1
    obtain ⟨v, hv, hgv, -⟩ := exists_eq_pow_smul_of_iteratedDeriv_eq_zero hI hIcv hg ha m
      (iteratedDeriv_eq_zero_of_isBigO_pow hI hIcv hg ha m hgO)
    -- hence `h = v / u` near `a`, which is smooth: contradiction
    have hua_ev : ∀ᶠ y in 𝓝 a, u y ≠ 0 := (hu.continuousOn.continuousAt hIa).eventually_ne hua0
    have hid_ne : ∀ᶠ y in 𝓝[≠] a, u y * h y = v y := by
      filter_upwards [nhdsWithin_le_nhds hIa, self_mem_nhdsWithin] with y hyI hya
      have h1 : f y * h y = (y - a) ^ m • v y := hgv y hyI
      rw [hfu y hyI, smul_mul_assoc] at h1
      exact smul_right_injective ℂ (pow_ne_zero m (sub_ne_zero.2 hya)) h1
    have hid : ∀ᶠ y in 𝓝 a, u y * h y = v y :=
      ((ContinuousAt.mul (hu.continuousOn.continuousAt hIa)
        (hh.continuousAt hIa)).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        (hv.continuousOn.continuousAt hIa)).1 hid_ne
    apply hns
    obtain ⟨W, hWsub, hWo, haW⟩ := mem_nhds_iff.1 (inter_mem hIa (hid.and hua_ev))
    refine ⟨W, hWo.mem_nhds haW, ?_⟩
    have hvu : ContDiffOn ℝ ∞ (fun y => v y * (u y)⁻¹) W :=
      (hv.mono (fun y hy => (hWsub hy).1)).mul
        ((hu.mono (fun y hy => (hWsub hy).1)).inv (fun y hy => (hWsub hy).2.2))
    refine hvu.congr ?_
    intro y hy
    obtain ⟨-, h1, h2⟩ := hWsub hy
    rw [← h1]
    field_simp
  -- Step 2: `f h` is flat at `a`
  refine ⟨hflat k, ?_⟩
  have hfO : f =O[𝓝 a] (fun y => (y - a) ^ (k + 1)) :=
    isBigO_pow_of_iteratedDeriv_eq_zero hI hIcv hf ha (k + 1) (fun j _ => hflat j)
  have hgO : (fun t => f t * h t) =O[𝓝 a] (fun y => (y - a) ^ (k + 1)) := by
    simpa using hfO.mul hh1
  exact iteratedDeriv_eq_zero_of_isBigO_pow hI hIcv hg ha (k + 1) hgO k (Nat.lt_succ_self k)

/-- For `0 < s < 1`, the function `t ↦ |t|^{2s}` is not smooth at `0`. -/
theorem not_smooth_abs_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ ∃ U ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ ∞ (fun t : ℝ => ((|t| ^ (2 * s) : ℝ) : ℂ)) U := by
  -- otherwise `φ(t) = |t|^{2s}` would satisfy `φ(0) = φ'(0) = 0`, hence `φ(t) = O(t^2)`
  rintro ⟨U, hU, hsm⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hφsm : ContDiffOn ℝ ∞ (fun t : ℝ => |t| ^ (2 * s)) (Metric.ball 0 r) := by
    have := Complex.reCLM.contDiff.comp_contDiffOn (hsm.mono hball)
    simpa [Function.comp_def] using this
  have h0 : (0:ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hs2 : (2 * s) ≠ 0 := by positivity
  have hvan : ∀ j < 2, iteratedDeriv j (fun t : ℝ => |t| ^ (2 * s)) 0 = 0 := by
    intro j hj
    interval_cases j
    · simp [Real.zero_rpow hs2]
    · rw [iteratedDeriv_one]
      apply IsLocalMin.deriv_eq_zero
      filter_upwards with t
      simp only [abs_zero, Real.zero_rpow hs2]
      exact Real.rpow_nonneg (abs_nonneg t) _
  have hO := isBigO_pow_of_iteratedDeriv_eq_zero Metric.isOpen_ball (convex_ball (0:ℝ) r) hφsm
    h0 2 hvan
  obtain ⟨C, hC⟩ := hO.bound
  have hlim : Tendsto (fun t : ℝ => C * t ^ (2 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun t : ℝ => t ^ (2 - 2 * s)) 0 :=
      Real.continuousAt_rpow_const 0 (2 - 2 * s) (Or.inr (by linarith))
    have h2 := (h1.tendsto.const_mul C).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [Real.zero_rpow (by linarith : (2 - 2 * s) ≠ 0)] using h2
  have hC' : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖|t| ^ (2 * s)‖ ≤ C * ‖(t - 0) ^ 2‖ := nhdsWithin_le_nhds hC
  have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), C * t ^ (2 - 2 * s) < 1 := hlim (Iio_mem_nhds zero_lt_one)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, htpos⟩ := (hC'.and (hlt.and hpos)).exists
  simp only [sub_zero, Real.norm_eq_abs, abs_of_pos htpos] at ht1
  rw [abs_of_nonneg (Real.rpow_nonneg htpos.le _), abs_of_nonneg (sq_nonneg t)] at ht1
  have hsplit : t ^ 2 = t ^ (2 * s) * t ^ (2 - 2 * s) := by
    rw [← Real.rpow_add htpos]
    norm_num
  have hA : 0 < t ^ (2 * s) := Real.rpow_pos_of_pos htpos _
  rw [hsplit] at ht1
  nlinarith

/-- Lemma 3.5 specialized to `h(t) = |t|^{2s}`, `a = 0`, as used in the proof of Theorem 1.1. -/
theorem flat_of_abs_rpow_mul_smooth {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {g : ℝ → ℂ}
    {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) (hg : ContDiffOn ℝ ∞ g U)
    (hK : ContDiffOn ℝ ∞ (fun t => ((|t| ^ (2 * s) : ℝ) : ℂ) * g t) U) (k : ℕ) :
    iteratedDeriv k g 0 = 0 ∧
      iteratedDeriv k (fun t => ((|t| ^ (2 * s) : ℝ) : ℂ) * g t) 0 = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hcont : Continuous (fun t : ℝ => ((|t| ^ (2 * s) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_abs.rpow_const (fun _ => Or.inr (by linarith)))
  have hord : (Metric.ball (0:ℝ) r).OrdConnected := by
    rw [Real.ball_eq_Ioo]; exact Set.ordConnected_Ioo
  have key := lemma_3_5 (I := Metric.ball 0 r) Metric.isOpen_ball hord (f := g)
    (h := fun t => ((|t| ^ (2 * s) : ℝ) : ℂ)) (hg.mono hball) hcont.continuousOn
    ((hK.mono hball).congr (fun t _ => mul_comm _ _)) (Metric.mem_ball_self hr)
    (not_smooth_abs_rpow hs0 hs1) k
  refine ⟨key.1, ?_⟩
  have : (fun t => ((|t| ^ (2 * s) : ℝ) : ℂ) * g t) =
      (fun t => g t * ((|t| ^ (2 * s) : ℝ) : ℂ)) := by
    funext t; ring
  rw [this]; exact key.2

/-! ### Auxiliary multi-dimensional calculus -/

/-- Taylor's formula with a bound on the remainder, deduced from the integral form
`map_add_eq_sum_add_integral_iteratedFDeriv`. -/
theorem norm_sub_sum_iteratedFDeriv_le {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : E → W} {x y : E} {n : ℕ}
    {M : ℝ} (hF : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (n + 1) F (x + t • y))
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) F (x + t • y)‖ ≤ M) :
    ‖F (x + y) - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k F x (fun _ => y)‖ ≤ M * ‖y‖ ^ (n + 1) := by
  rw [map_add_eq_sum_add_integral_iteratedFDeriv hF, add_sub_cancel_left, norm_smul]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hint : ‖∫ t in (0:ℝ)..1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) F (x + t • y) (fun _ => y)‖
      ≤ M * ‖y‖ ^ (n + 1) * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_smul]
    have h1 : ‖(1 - t) ^ n‖ ≤ 1 := by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2])
    have h2 : ‖iteratedFDeriv ℝ (n + 1) F (x + t • y) (fun _ => y)‖ ≤ M * ‖y‖ ^ (n + 1) := by
      refine ((iteratedFDeriv ℝ (n + 1) F (x + t • y)).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hM t ht') (by positivity)
    calc ‖(1 - t) ^ n‖ * ‖iteratedFDeriv ℝ (n + 1) F (x + t • y) (fun _ => y)‖
        ≤ 1 * (M * ‖y‖ ^ (n + 1)) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = M * ‖y‖ ^ (n + 1) := one_mul _
  simp only [sub_zero, abs_one, mul_one] at hint
  have hfac : ‖((n.factorial : ℝ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_natCast]
    exact inv_le_one_of_one_le₀
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
  calc ‖((n.factorial : ℝ))⁻¹‖ * ‖∫ t in (0:ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) F (x + t • y) (fun _ => y)‖
      ≤ 1 * (M * ‖y‖ ^ (n + 1)) := mul_le_mul hfac hint (norm_nonneg _) zero_le_one
    _ = M * ‖y‖ ^ (n + 1) := one_mul _

/-- Derivatives along a line through the origin are diagonal values of the iterated Fréchet
derivatives: `(d/dt)^k g(tθ)|_{t=0} = D^k g(0)(θ, …, θ)`. -/
theorem iteratedDeriv_comp_smul_eq_iteratedFDeriv {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : E → W} {U : Set E}
    (hU : IsOpen U) (h0 : (0:E) ∈ U) (hg : ContDiffOn ℝ ∞ g U) (θ : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => g (t • θ)) 0 = iteratedFDeriv ℝ k g 0 (fun _ => θ) := by
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ θ with hLdef
  have hcomp : (fun t : ℝ => g (t • θ)) = g ∘ L := by
    funext t; simp [L]
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h0' : (0:ℝ) ∈ L ⁻¹' U := by simp [L, h0]
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    ← iteratedFDerivWithin_of_isOpen k hpre h0',
    L.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hpre.uniqueDiffOn (by simpa using h0)
      (by exact_mod_cast le_top),
    map_zero, iteratedFDerivWithin_of_isOpen k hU h0]
  simp [L]

/-- If all diagonal values `D^k g(0)(θ, …, θ)` vanish, then `g(ξ) = O(‖ξ‖^{N+1})` for every `N`. -/
theorem isBigO_of_iteratedFDeriv_diag_eq_zero {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {g : E → W} {U : Set E} (hU : IsOpen U) (h0 : (0:E) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hdiag : ∀ (k : ℕ) (θ : E), iteratedFDeriv ℝ k g 0 (fun _ => θ) = 0) (N : ℕ) :
    g =O[𝓝 0] (fun ξ => ‖ξ‖ ^ (N + 1)) := by
  have hcont : ContinuousAt (iteratedFDeriv ℝ (N + 1) g) 0 :=
    ((hg.contDiffAt (hU.mem_nhds h0)).iteratedFDeriv_right (m := 0) (i := N + 1)
      (by simp)).continuousAt
  set M := ‖iteratedFDeriv ℝ (N + 1) g 0‖ + 1
  have hU0 : ∀ᶠ ζ in 𝓝 (0:E), ζ ∈ U := hU.mem_nhds h0
  have hev : ∀ᶠ ζ in 𝓝 (0:E), ζ ∈ U ∧ ‖iteratedFDeriv ℝ (N + 1) g ζ‖ ≤ M :=
    hU0.and ((hcont.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      fun _ h => h.le)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff_ball.1 hev
  apply Asymptotics.IsBigO.of_bound M
  filter_upwards [Metric.ball_mem_nhds (0:E) hδpos] with ξ hξ
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, (0:E) + t • ξ ∈ Metric.ball (0:E) δ := by
    intro t ht
    rw [zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [mem_ball_zero_iff] at hξ
    nlinarith [norm_nonneg ξ, ht.2]
  have hT := norm_sub_sum_iteratedFDeriv_le (F := g) (x := 0) (y := ξ) (n := N) (M := M)
    (fun t ht => (hg.contDiffAt (hU.mem_nhds (hδ _ (hseg t ht)).1)).of_le
      (by exact_mod_cast le_top))
    (fun t ht => (hδ _ (hseg t ht)).2)
  have hsum : ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k g 0 (fun _ => ξ) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hdiag k ξ, smul_zero]
  rw [hsum, sub_zero, zero_add] at hT
  simpa [norm_pow, norm_norm] using hT

/-- If a smooth `F` is flat at the origin (`F(ξ) = O(‖ξ‖^{N+1})` for every `N`), then so is its
derivative. Interpolation: compare `F(ξ + y) - F(ξ)` with `DF(ξ) y` for a step
`‖y‖ = ‖ξ‖^{N+1}`, using `F(ζ) = O(‖ζ‖^{2N+2})` and a bound on `D²F` near `0`. -/
theorem fderiv_isBigO_pow_of_flat {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : E → W} {U : Set E} (hU : IsOpen U) (h0 : (0:E) ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hflat : ∀ N : ℕ, F =O[𝓝 0] (fun ξ => ‖ξ‖ ^ (N + 1))) (N : ℕ) :
    fderiv ℝ F =O[𝓝 0] (fun ξ => ‖ξ‖ ^ (N + 1)) := by
  obtain ⟨C, hCpos, hC⟩ := (hflat (2 * N + 1)).exists_pos
  have hcont : ContinuousAt (iteratedFDeriv ℝ 2 F) 0 :=
    ((hF.contDiffAt (hU.mem_nhds h0)).iteratedFDeriv_right (m := 0) (i := 2)
      (by simp)).continuousAt
  set M := ‖iteratedFDeriv ℝ 2 F 0‖ + 1 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hev : ∀ᶠ ζ in 𝓝 (0:E), ζ ∈ U ∧ ‖iteratedFDeriv ℝ 2 F ζ‖ ≤ M ∧
      ‖F ζ‖ ≤ C * ‖ζ‖ ^ (2 * N + 1 + 1) := by
    have hU0 : ∀ᶠ ζ in 𝓝 (0:E), ζ ∈ U := hU.mem_nhds h0
    refine hU0.and (((hcont.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      fun _ h => h.le).and ?_)
    filter_upwards [hC.bound] with ζ hζ
    simpa [norm_pow, norm_norm] using hζ
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hD0 : fderiv ℝ F 0 = 0 := by
    have h2 : F =O[𝓝 0] (fun x => ‖x - 0‖ ^ 2) := by simpa using hflat 1
    exact (h2.hasFDerivAt (by norm_num)).fderiv
  set K := C * 4 ^ (N + 1) + C + M with hKdef
  have hK0 : 0 ≤ K := by positivity
  apply Asymptotics.IsBigO.of_bound K
  have hball : Metric.ball (0:E) (min (δ / 2) 1) ∈ 𝓝 (0:E) :=
    Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with ξ hξ
  rw [mem_ball_zero_iff] at hξ
  have hξδ : ‖ξ‖ < δ / 2 := lt_of_lt_of_le hξ (min_le_left _ _)
  have hξ1 : ‖ξ‖ < 1 := lt_of_lt_of_le hξ (min_le_right _ _)
  rw [norm_pow, norm_norm]
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · rw [hD0, norm_zero]; positivity
  set r := ‖ξ‖ ^ (N + 1) with hrdef
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
  have hr : 0 < r := pow_pos hξpos _
  have hrξ : r ≤ ‖ξ‖ := by
    rw [hrdef]
    calc ‖ξ‖ ^ (N + 1) ≤ ‖ξ‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hξ1.le (by omega)
      _ = ‖ξ‖ := pow_one _
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hK0 hr.le)
  intro u hu
  set y := r • u with hydef
  have hy : ‖y‖ = r := by rw [hydef, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, ξ + t • y ∈ Metric.ball (0:E) δ := by
    intro t ht
    rw [mem_ball_zero_iff]
    have : ‖t • y‖ ≤ r := by
      rw [norm_smul, hy, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2]
    calc ‖ξ + t • y‖ ≤ ‖ξ‖ + ‖t • y‖ := norm_add_le _ _
      _ < δ := by linarith
  have hT := norm_sub_sum_iteratedFDeriv_le (F := F) (x := ξ) (y := y) (n := 1) (M := M)
    (fun t ht => (hF.contDiffAt (hU.mem_nhds (hδ _ (hseg t ht)).1)).of_le (by simp))
    (fun t ht => (hδ _ (hseg t ht)).2.1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, Nat.factorial_one,
    iteratedFDeriv_one_apply] at hT
  have hξy : ξ + y ∈ Metric.ball (0:E) δ := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hFξy : ‖F (ξ + y)‖ ≤ C * ‖ξ + y‖ ^ (2 * N + 1 + 1) := (hδ _ hξy).2.2
  have hFξ : ‖F ξ‖ ≤ C * ‖ξ‖ ^ (2 * N + 1 + 1) :=
    (hδ ξ (by rw [mem_ball_zero_iff]; linarith)).2.2
  have hnξy : ‖ξ + y‖ ≤ 2 * ‖ξ‖ := by
    calc ‖ξ + y‖ ≤ ‖ξ‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 2 * ‖ξ‖ := by rw [hy]; linarith
  have hpow : ‖ξ‖ ^ (2 * N + 1 + 1) = r ^ 2 := by
    rw [hrdef, ← pow_mul]; ring_nf
  have hpow2 : ‖ξ + y‖ ^ (2 * N + 1 + 1) ≤ 4 ^ (N + 1) * r ^ 2 := by
    calc ‖ξ + y‖ ^ (2 * N + 1 + 1) ≤ (2 * ‖ξ‖) ^ (2 * N + 1 + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hnξy _
      _ = 4 ^ (N + 1) * r ^ 2 := by
          rw [mul_pow, hpow]
          congr 1
          rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, pow_mul]
          norm_num
  have h1 : ‖fderiv ℝ F ξ y‖ ≤ ‖F (ξ + y)‖ + ‖F ξ‖ + M * r ^ 2 := by
    have : fderiv ℝ F ξ y = F (ξ + y) - F ξ - (F (ξ + y) - (F ξ + fderiv ℝ F ξ y)) := by abel
    rw [this]
    calc _ ≤ ‖F (ξ + y) - F ξ‖ + ‖F (ξ + y) - (F ξ + fderiv ℝ F ξ y)‖ := norm_sub_le _ _
      _ ≤ (‖F (ξ + y)‖ + ‖F ξ‖) + M * ‖y‖ ^ (1 + 1) := add_le_add (norm_sub_le _ _) hT
      _ = _ := by rw [hy]
  have h2 : ‖fderiv ℝ F ξ y‖ = r * ‖fderiv ℝ F ξ u‖ := by
    rw [hydef, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h3 : r * ‖fderiv ℝ F ξ u‖ ≤ (K * r) * r := by
    rw [← h2]
    calc ‖fderiv ℝ F ξ y‖ ≤ ‖F (ξ + y)‖ + ‖F ξ‖ + M * r ^ 2 := h1
      _ ≤ C * (4 ^ (N + 1) * r ^ 2) + C * r ^ 2 + M * r ^ 2 := by
          gcongr
          · exact hFξy.trans (mul_le_mul_of_nonneg_left hpow2 hCpos.le)
          · rw [← hpow]; exact hFξ
      _ = (K * r) * r := by rw [hKdef]; ring
  nlinarith

/-- All iterated derivatives of a smooth function that is flat at the origin are smooth and flat
at the origin. -/
theorem iteratedFDeriv_isBigO_pow_of_flat {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : E → W} {U : Set E} (hU : IsOpen U) (h0 : (0:E) ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hflat : ∀ N : ℕ, F =O[𝓝 0] (fun ξ => ‖ξ‖ ^ (N + 1))) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDeriv ℝ n F) U ∧
      ∀ N : ℕ, iteratedFDeriv ℝ n F =O[𝓝 0] (fun ξ => ‖ξ‖ ^ (N + 1)) := by
  induction n with
  | zero =>
    refine ⟨?_, fun N => ?_⟩
    · rw [iteratedFDeriv_zero_eq_comp]
      exact (LinearIsometryEquiv.contDiff _).comp_contDiffOn hF
    · refine Asymptotics.IsBigO.trans ?_ (hflat N)
      exact Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => by simp)
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, fun N => ?_⟩
    · rw [iteratedFDeriv_succ_eq_comp_left]
      exact (LinearIsometryEquiv.contDiff _).comp_contDiffOn (h1.fderiv_of_isOpen hU (by simp))
    · refine Asymptotics.IsBigO.trans ?_ (fderiv_isBigO_pow_of_flat hU h0 h1 h2 N)
      exact Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => by
        rw [norm_fderiv_iteratedFDeriv, one_mul])

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Lemma 3.6** (`lem:non-smooth-high-dim`). Let `0 < s < 1` and let `U ⊆ ℝ^d` be an open
neighbourhood of the origin. If `g ∈ C^∞(U)` and `h(ξ) = |ξ|^{2s} g(ξ)` satisfies `h ∈ C^∞(U)`,
then all derivatives of `g` vanish at `0`: `D^n g(0) = 0` for every `n` (equivalently
`∂^ν g(0) = 0` for every multi-index `ν`). -/
theorem lemma_3_6 [Nontrivial V] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {U : Set V}
    (hU : IsOpen U) (h0 : (0 : V) ∈ U) {g : V → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    (hh : ContDiffOn ℝ ∞ (fun ξ => ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * g ξ) U) (n : ℕ) :
    iteratedFDeriv ℝ n g 0 = 0 := by
  -- restriction to lines through the origin, and the one-dimensional result
  have hline : ∀ θ : V, θ ≠ 0 → ∀ k : ℕ, iteratedFDeriv ℝ k g 0 (fun _ => θ) = 0 := by
    intro θ hθ k
    rw [← iteratedDeriv_comp_smul_eq_iteratedFDeriv hU h0 hg θ k]
    set Uθ : Set ℝ := (fun t : ℝ => t • θ) ⁻¹' U with hUθ
    have hcont : Continuous (fun t : ℝ => t • θ) := continuous_id.smul continuous_const
    have hUθo : IsOpen Uθ := hU.preimage hcont
    have hUθ0 : Uθ ∈ 𝓝 (0:ℝ) := hUθo.mem_nhds (by simp [hUθ, h0])
    have hsmooth : ContDiff ℝ ∞ (fun t : ℝ => t • θ) := contDiff_id.smul contDiff_const
    have hgθ : ContDiffOn ℝ ∞ (fun t : ℝ => g (t • θ)) Uθ :=
      hg.comp hsmooth.contDiffOn (fun t ht => ht)
    have hθpos : 0 < ‖θ‖ ^ (2 * s) := Real.rpow_pos_of_pos (norm_pos_iff.2 hθ) _
    have hKθ : ContDiffOn ℝ ∞ (fun t : ℝ => ((|t| ^ (2 * s) : ℝ) : ℂ) * g (t • θ)) Uθ := by
      have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => (((‖θ‖ ^ (2 * s))⁻¹ : ℝ) : ℂ) *
          (((‖t • θ‖ ^ (2 * s) : ℝ) : ℂ) * g (t • θ))) Uθ :=
        contDiffOn_const.mul (hh.comp hsmooth.contDiffOn (fun t ht => ht))
      refine h1.congr (fun t _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg t) (norm_nonneg θ)]
      have hne : ((‖θ‖ ^ (2 * s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθpos.ne'
      push_cast
      field_simp
    exact (flat_of_abs_rpow_mul_smooth hs0 hs1 hUθ0 hgθ hKθ k).1
  -- all diagonal values of the iterated derivatives vanish
  have hdiag : ∀ (k : ℕ) (θ : V), iteratedFDeriv ℝ k g 0 (fun _ => θ) = 0 := by
    intro k θ
    by_cases hθ : θ = 0
    · subst hθ
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain ⟨θ', hθ'⟩ := exists_ne (0 : V)
        have := hline θ' hθ' 0
        simpa using this
      · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        exact (iteratedFDeriv ℝ k g 0).map_zero
    · exact hline θ hθ k
  -- `g` is flat at `0`, hence so are all its iterated derivatives; in particular they vanish
  have hflat := isBigO_of_iteratedFDeriv_diag_eq_zero hU h0 hg hdiag
  obtain ⟨C, hC⟩ := ((iteratedFDeriv_isBigO_pow_of_flat hU h0 hg hflat n).2 0).bound
  have := hC.self_of_nhds
  simpa using this

end FLUP
