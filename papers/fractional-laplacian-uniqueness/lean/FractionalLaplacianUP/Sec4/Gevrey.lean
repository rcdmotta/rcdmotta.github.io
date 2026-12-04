import FractionalLaplacianUP.Fourier.Basic

/-!
# Section 4.1: Gevrey classes and sub-exponential decay (Remark 4.1)

The Gevrey class `G^r(U)` (`r > 1`, `U ⊆ ℝ^d` open) consists of `h ∈ C^∞(U)` such that on every
compact `K ⊆ U` one has `|∂^ν h| ≤ C_K A_K^{|ν|} (ν!)^r`.  Here the bound is imposed on the full
Fréchet derivatives, `‖D^n h(ξ)‖ ≤ C_K A_K^n (n!)^r`; since `|∂^ν h| ≤ ‖D^{|ν|} h‖`,
`ν! ≤ |ν|! ≤ d^{|ν|} ν!` and `‖D^n h‖ ≤ d^{n/2} max_{|ν| = n} |∂^ν h|`, both conditions define the
same class (with different constants).

Remark 4.1: if `h ∈ G^r_c(ℝ^d)` and `δ = 1/r`, then every derivative of `𝓕⁻ h` is `≲ e^{-c|x|^δ}`,
and the same holds for `m h` when `m` is real analytic near `supp h`.
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff Nat

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- §4.1: `h` belongs to the Gevrey class `G^r(U)`. -/
def IsGevrey (r : ℝ) (U : Set V) (h : V → ℂ) : Prop :=
  ContDiffOn ℝ ∞ h U ∧ ∀ K ⊆ U, IsCompact K → ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ ξ ∈ K, ∀ n : ℕ, ‖iteratedFDeriv ℝ n h ξ‖ ≤ C * A ^ n * ((n ! : ℕ) : ℝ) ^ r

/-!
## Proof outline

* `GevreyBumps`: the existence of nonnegative compactly supported Gevrey functions of every
  order `r > 1` is a cited result (Gevrey, 1918; see [Rod93, Sections 1.4–1.6]). It is not proved
  here; the theorems that use it take it as an explicit hypothesis.
* Remark 4.1: `‖x‖^N ‖D^k 𝓕 g(x)‖ ≤ C B^N (N!)^r` for all `N`
  (`Real.pow_mul_norm_iteratedFDeriv_fourier_le`), and the choice `N ≈ (‖x‖/(eB))^{1/r}` gives
  `C' e^{-c‖x‖^{1/r}}`.
* For `m h`: a real-analytic `m` satisfies `‖D^n m‖ ≤ C B^n n!` on compact subsets of `U` (power
  series recentred with `changeOrigin`), so `m h` again has global Gevrey bounds.
-/

/-! ### Elementary estimates -/

/-- A function vanishing near `x` has vanishing iterated derivatives at `x`. -/
lemma iteratedFDeriv_eq_zero_of_eventuallyEq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (h : f =ᶠ[𝓝 x] 0) (n : ℕ) : iteratedFDeriv ℝ n f x = 0 :=
  Function.notMem_support.mp fun hx =>
    (notMem_tsupport_iff_eventuallyEq.mpr h) (support_iteratedFDeriv_subset n hx)

/-- `C(n,i) (i!)^r ((n-i)!)^r ≤ (n!)^r` for `r ≥ 1`. -/
lemma choose_mul_rpow_factorial_le {r : ℝ} (hr : 1 ≤ r) {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * (((i ! : ℕ) : ℝ) ^ r * (((n - i) ! : ℕ) : ℝ) ^ r) ≤
      ((n ! : ℕ) : ℝ) ^ r := by
  set a : ℝ := ((i ! : ℕ) : ℝ) * (((n - i) ! : ℕ) : ℝ) with ha
  have h1 : (n.choose i : ℝ) * a = ((n ! : ℕ) : ℝ) := by
    rw [ha, ← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hpos : 0 < a := by positivity
  have hc : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi
  have hle : a ≤ ((n ! : ℕ) : ℝ) := by rw [← h1]; nlinarith
  have hnpos : (0 : ℝ) < ((n ! : ℕ) : ℝ) := by positivity
  rw [← Real.mul_rpow (by positivity) (by positivity), ← ha]
  have e1 : a ^ r = a * a ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]
  have e2 : ((n ! : ℕ) : ℝ) ^ r = ((n ! : ℕ) : ℝ) * ((n ! : ℕ) : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by ring]
    rw [Real.rpow_add hnpos, Real.rpow_one]
  rw [e1, e2, ← mul_assoc, h1]
  gcongr

lemma sum_choose_mul_rpow_factorial_le {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (((i ! : ℕ) : ℝ) ^ r * (((n - i) ! : ℕ) : ℝ) ^ r) ≤
      2 ^ n * ((n ! : ℕ) : ℝ) ^ r := by
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), ((n ! : ℕ) : ℝ) ^ r :=
        Finset.sum_le_sum fun i hi =>
          choose_mul_rpow_factorial_le hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (n + 1) * ((n ! : ℕ) : ℝ) ^ r := by simp
    _ ≤ 2 ^ n * ((n ! : ℕ) : ℝ) ^ r := by
        gcongr
        exact_mod_cast n.lt_two_pow_self

/-- Abstract Leibniz estimate: Gevrey-type bounds are stable under the binomial convolution. -/
lemma leibniz_gevrey_bound {r : ℝ} (hr : 1 ≤ r) {C₁ C₂ A : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hA : 0 ≤ A) (n : ℕ) (a b : ℕ → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (ha : ∀ i ≤ n, a i ≤ C₁ * A ^ i * ((i ! : ℕ) : ℝ) ^ r)
    (hb : ∀ i ≤ n, b i ≤ C₂ * A ^ i * ((i ! : ℕ) : ℝ) ^ r) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤
      C₁ * C₂ * (2 * A) ^ n * ((n ! : ℕ) : ℝ) ^ r := by
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (C₁ * C₂ * A ^ n) *
          ((n.choose i : ℝ) * (((i ! : ℕ) : ℝ) ^ r * (((n - i) ! : ℕ) : ℝ) ^ r)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := ha i hin
        have h2 := hb (n - i) (Nat.sub_le n i)
        have hAn : A ^ n = A ^ i * A ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hin]
        have hb' := hb0 (n - i)
        calc (n.choose i : ℝ) * a i * b (n - i)
            ≤ (n.choose i : ℝ) * (C₁ * A ^ i * ((i ! : ℕ) : ℝ) ^ r) *
                (C₂ * A ^ (n - i) * (((n - i) ! : ℕ) : ℝ) ^ r) := by
              apply mul_le_mul _ h2 hb' (by positivity)
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by rw [hAn]; ring
    _ = (C₁ * C₂ * A ^ n) * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (((i ! : ℕ) : ℝ) ^ r * (((n - i) ! : ℕ) : ℝ) ^ r) := by
        rw [Finset.mul_sum]
    _ ≤ (C₁ * C₂ * A ^ n) * (2 ^ n * ((n ! : ℕ) : ℝ) ^ r) := by
        gcongr
        exact sum_choose_mul_rpow_factorial_le hr n
    _ = _ := by rw [mul_pow]; ring

/-- Optimisation over `N`: from `s^N a ≤ C B^N (N!)^r` for all `N`, deduce
`a ≤ C e exp(-c s^{1/r})`. -/
lemma le_exp_of_forall_pow_mul_le {r C B s a : ℝ} (hr : 0 < r) (hB : 0 < B) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (h : ∀ N : ℕ, s ^ N * a ≤ C * B ^ N * ((N ! : ℕ) : ℝ) ^ r) :
    a ≤ C * Real.exp 1 * Real.exp (-(((Real.exp 1 * B) ^ (1 / r))⁻¹ * s ^ (1 / r))) := by
  have heB : 0 < Real.exp 1 * B := by positivity
  set y := (s / (Real.exp 1 * B)) ^ (1 / r) with hy
  have hy0 : 0 ≤ y := by positivity
  set N := ⌊y⌋₊ with hN
  have hNy : (N : ℝ) ≤ y := Nat.floor_le hy0
  have hyN : y < N + 1 := Nat.lt_floor_add_one y
  have key : a ≤ C * Real.exp (-(N : ℝ)) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · have := h 0
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
        mul_one] at this
      rw [h0]; simpa using this
    · have hy1 : (1 : ℝ) ≤ y := le_trans (by exact_mod_cast hpos) hNy
      have hs' : 0 < s := by
        rcases hs.lt_or_eq with h' | h'
        · exact h'
        · exfalso
          rw [hy, ← h', zero_div, Real.zero_rpow (by positivity)] at hy1
          linarith
      have hN_r : (N : ℝ) ^ r ≤ s / (Real.exp 1 * B) := by
        calc (N : ℝ) ^ r ≤ y ^ r := Real.rpow_le_rpow (Nat.cast_nonneg _) hNy hr.le
          _ = s / (Real.exp 1 * B) := by
            rw [hy, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
      have hfact : ((N ! : ℕ) : ℝ) ^ r ≤ ((N : ℝ) ^ r) ^ N := by
        calc ((N ! : ℕ) : ℝ) ^ r ≤ ((N : ℝ) ^ N) ^ r :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.factorial_le_pow N) hr.le
          _ = ((N : ℝ) ^ r) ^ N := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                ← Real.rpow_mul (by positivity), mul_comm]
      have h2 : s ^ N * a ≤ s ^ N * (C * Real.exp (-(N : ℝ))) := by
        calc s ^ N * a ≤ C * B ^ N * ((N ! : ℕ) : ℝ) ^ r := h N
          _ ≤ C * B ^ N * ((N : ℝ) ^ r) ^ N := by gcongr
          _ ≤ C * B ^ N * (s / (Real.exp 1 * B)) ^ N := by gcongr
          _ = s ^ N * (C * Real.exp (-(N : ℝ))) := by
            rw [div_pow, mul_pow, Real.exp_neg, ← Real.exp_nat_mul, mul_one]
            field_simp
      exact le_of_mul_le_mul_left h2 (pow_pos hs' N)
  calc a ≤ C * Real.exp (-(N : ℝ)) := key
    _ ≤ C * Real.exp (1 - y) := by gcongr; linarith
    _ = C * Real.exp 1 * Real.exp (-(((Real.exp 1 * B) ^ (1 / r))⁻¹ * s ^ (1 / r))) := by
      rw [sub_eq_add_neg, Real.exp_add, hy, Real.div_rpow hs heB.le]
      ring_nf

lemma one_le_factorial_cast (n : ℕ) : (1 : ℝ) ≤ ((n ! : ℕ) : ℝ) :=
  Nat.one_le_cast.mpr (Nat.factorial_pos n)

/-! ### Compactly supported Gevrey functions (a cited result) -/

/-- **Compactly supported Gevrey functions** (§4.1, a cited result). For every `r > 1` the Gevrey
class `G^r(V)` contains nonnegative functions supported in any prescribed ball and positive at its
centre. This classical fact (Gevrey, 1918; see [Rod93, Sections 1.4–1.6]) is not proved here: the
theorems that use it take a proof of `GevreyBumps` as an explicit hypothesis, never as an axiom. -/
def GevreyBumps : Prop :=
  ∀ ⦃r : ℝ⦄, 1 < r → ∀ (ξ₀ : V) ⦃ρ : ℝ⦄, 0 < ρ →
    ∃ h : V → ℝ, IsGevrey r univ (fun ξ => (h ξ : ℂ)) ∧ (∀ ξ, 0 ≤ h ξ) ∧ 0 < h ξ₀ ∧
      tsupport h ⊆ Metric.ball ξ₀ ρ


/-! ### Factorial bounds for real-analytic functions -/

section Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- If `f` has the power series `p` at `x`, then `‖D^n f(x)‖ ≤ n! ‖pₙ‖`. -/
lemma norm_iteratedFDeriv_le_factorial_mul_norm {f : E → F} {p : FormalMultilinearSeries ℝ E F}
    {x : E} {R : ℝ≥0∞} (h : HasFPowerSeriesOnBall f p x R) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (n ! : ℝ) * ‖p n‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace v]
  calc ‖∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i))‖
      ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i => v (σ i))‖ := norm_sum_le _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
        gcongr with σ
        calc ‖p n (fun i => v (σ i))‖ ≤ ‖p n‖ * ∏ i, ‖v (σ i)‖ := (p n).le_opNorm _
          _ = ‖p n‖ * ∏ i, ‖v i‖ := by rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = (n ! : ℝ) * ‖p n‖ * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [CompleteSpace F] in
/-- Coefficient bound for a recentred power series. -/
lemma norm_changeOrigin_le_of_bound (p : FormalMultilinearSeries ℝ E F) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ n, ‖p n‖ * R ^ n ≤ M) {y : E} (hy : ‖y‖ ≤ R / 4) (n : ℕ) :
    ‖p.changeOrigin y n‖ ≤ 2 * M * (2 / R) ^ n := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖p 0‖ * R ^ 0).trans (hM 0)
  have hterm : ∀ l, ‖p.changeOriginSeries n l (fun _ => y)‖ ≤
      M * (2 / R) ^ n * (1 / 2 : ℝ) ^ l := by
    intro l
    have h1 := p.nnNorm_changeOriginSeries_apply_le_tsum n l y
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ] at h1
    have hcard : Fintype.card {s : Finset (Fin (n + l)) // s.card = l} ≤ 2 ^ (n + l) := by
      calc Fintype.card {s : Finset (Fin (n + l)) // s.card = l}
          ≤ Fintype.card (Finset (Fin (n + l))) := Fintype.card_subtype_le _
        _ = 2 ^ (n + l) := by rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : ‖p.changeOriginSeries n l (fun _ => y)‖ ≤
        (2 : ℝ) ^ (n + l) * (‖p (n + l)‖ * ‖y‖ ^ l) := by
      have h1' : ‖p.changeOriginSeries n l (fun _ => y)‖ ≤
          (Fintype.card {s : Finset (Fin (n + l)) // s.card = l} : ℝ) *
            (‖p (n + l)‖ * ‖y‖ ^ l) := by
        have := NNReal.coe_le_coe.2 h1
        simpa [nsmul_eq_mul] using this
      refine h1'.trans ?_
      gcongr
      exact_mod_cast hcard
    have hpn : ‖p (n + l)‖ ≤ M / R ^ (n + l) := by
      rw [le_div_iff₀ (by positivity)]; exact hM _
    have hyl : ‖y‖ ^ l ≤ (R / 4) ^ l := by gcongr
    calc ‖p.changeOriginSeries n l (fun _ => y)‖ ≤ (2 : ℝ) ^ (n + l) * (‖p (n + l)‖ * ‖y‖ ^ l) := h2
      _ ≤ (2 : ℝ) ^ (n + l) * (M / R ^ (n + l) * (R / 4) ^ l) := by gcongr
      _ = M * (2 / R) ^ n * (1 / 2 : ℝ) ^ l := by
        have h4 : (4 : ℝ) ^ l = 2 ^ l * 2 ^ l := by rw [← mul_pow]; norm_num
        simp only [pow_add, div_pow, one_pow, h4]
        field_simp
  have hsum : HasSum (fun l : ℕ => M * (2 / R) ^ n * (1 / 2 : ℝ) ^ l) (M * (2 / R) ^ n * 2) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (M * (2 / R) ^ n)
    convert this using 2
    norm_num
  calc ‖p.changeOrigin y n‖ = ‖∑' l, p.changeOriginSeries n l (fun _ => y)‖ := rfl
    _ ≤ M * (2 / R) ^ n * 2 := tsum_of_norm_bounded hsum hterm
    _ = 2 * M * (2 / R) ^ n := by ring

/-- Local factorial bounds for the derivatives of an analytic function. -/
lemma analyticAt_eventually_norm_iteratedFDeriv_le {f : E → F} {ξ : E} (hf : AnalyticAt ℝ f ξ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ᶠ η in 𝓝 ξ, ∀ n : ℕ, ‖iteratedFDeriv ℝ n f η‖ ≤ C * B ^ n * (n ! : ℝ) := by
  obtain ⟨p, R₀, hp⟩ := hf
  obtain ⟨R, hR0, hRR₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hR0' : (0 : ℝ) < R := by exact_mod_cast hR0
  obtain ⟨M, hM0, hM⟩ := p.norm_mul_pow_le_of_lt_radius (hRR₀.trans_le hp.r_le)
  refine ⟨2 * M, 2 / R, by positivity, by positivity, ?_⟩
  have hball : Metric.ball ξ ((R : ℝ) / 4) ∈ 𝓝 ξ := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with η hη n
  set y := η - ξ with hy_def
  have hy : ‖y‖ < (R : ℝ) / 4 := by rw [hy_def, ← dist_eq_norm]; exact hη
  have hyR : (‖y‖₊ : ℝ≥0∞) < R₀ := by
    refine lt_of_le_of_lt ?_ hRR₀
    have : ‖y‖₊ ≤ R := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; linarith
    exact_mod_cast this
  have h' := hp.changeOrigin hyR
  have hξy : ξ + y = η := by rw [hy_def]; abel
  rw [hξy] at h'
  calc ‖iteratedFDeriv ℝ n f η‖ ≤ (n ! : ℝ) * ‖p.changeOrigin y n‖ :=
        norm_iteratedFDeriv_le_factorial_mul_norm h' n
    _ ≤ (n ! : ℝ) * (2 * M * (2 / R) ^ n) := by
        gcongr
        exact norm_changeOrigin_le_of_bound p hR0' hM hy.le n
    _ = 2 * M * (2 / R) ^ n * (n ! : ℝ) := by ring

/-- Uniform factorial bounds for the derivatives of an analytic function on a compact set. -/
lemma analyticOnNhd_exists_norm_iteratedFDeriv_le {f : E → F} {U K : Set E}
    (hf : AnalyticOnNhd ℝ f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ η ∈ K, ∀ n : ℕ, ‖iteratedFDeriv ℝ n f η‖ ≤ C * B ^ n * (n ! : ℝ) := by
  refine hK.induction_on (p := fun S => ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ η ∈ S, ∀ n : ℕ, ‖iteratedFDeriv ℝ n f η‖ ≤ C * B ^ n * (n ! : ℝ)) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, one_pos, one_pos, fun η hη => absurd hη (Set.notMem_empty η)⟩
  · rintro s t hst ⟨C, B, hC, hB, h⟩
    exact ⟨C, B, hC, hB, fun η hη => h η (hst hη)⟩
  · rintro s t ⟨C₁, B₁, hC₁, hB₁, h₁⟩ ⟨C₂, B₂, hC₂, hB₂, h₂⟩
    refine ⟨max C₁ C₂, max B₁ B₂, lt_max_of_lt_left hC₁, lt_max_of_lt_left hB₁,
      fun η hη n => ?_⟩
    rcases hη with hη | hη
    · calc ‖iteratedFDeriv ℝ n f η‖ ≤ C₁ * B₁ ^ n * (n ! : ℝ) := h₁ η hη n
        _ ≤ max C₁ C₂ * max B₁ B₂ ^ n * (n ! : ℝ) := by gcongr <;> simp
    · calc ‖iteratedFDeriv ℝ n f η‖ ≤ C₂ * B₂ ^ n * (n ! : ℝ) := h₂ η hη n
        _ ≤ max C₁ C₂ * max B₁ B₂ ^ n * (n ! : ℝ) := by gcongr <;> simp
  · intro x hx
    obtain ⟨C, B, hC, hB, hev⟩ := analyticAt_eventually_norm_iteratedFDeriv_le (hf x (hKU hx))
    exact ⟨{η | ∀ n : ℕ, ‖iteratedFDeriv ℝ n f η‖ ≤ C * B ^ n * (n ! : ℝ)},
      mem_nhdsWithin_of_mem_nhds hev, C, B, hC, hB, fun η hη => hη⟩

end Analytic

/-! ### Decay of the Fourier transform -/

/-- Sub-exponential decay of all derivatives of the Fourier transform of a compactly supported
function with global Gevrey bounds. -/
theorem norm_iteratedFDeriv_fourier_le_exp {r : ℝ} (hr : 1 ≤ r) {g : V → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {C A : ℝ} (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hb : ∀ ξ n, ‖iteratedFDeriv ℝ n g ξ‖ ≤ C * A ^ n * ((n ! : ℕ) : ℝ) ^ r) (k : ℕ) :
    ∃ C' c : ℝ, 0 < C' ∧ 0 < c ∧ ∀ x : V,
      ‖iteratedFDeriv ℝ k (𝓕 g) x‖ ≤ C' * Real.exp (-(c * ‖x‖ ^ (1 / r))) := by
  have hr0 : 0 < r := by linarith
  have hA0 : 0 < A := by linarith
  set K := tsupport g with hK_def
  have hK : IsCompact K := hc
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 1 with hR_def
  have hR1 : 1 ≤ R := le_max_right _ _
  set vol := volume.real K with hvol_def
  have hvol : 0 ≤ vol := measureReal_nonneg
  -- moments of derivatives are integrable
  have hint : ∀ p q : ℕ, Integrable (fun v : V => ‖v‖ ^ p * ‖iteratedFDeriv ℝ q g v‖) := by
    intro p q
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_norm.pow p).mul
        (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    · exact ((hc.iteratedFDeriv q).norm).mul_left
  -- bound on each moment
  have hI : ∀ p q : ℕ, p ≤ k → ∫ v, ‖v‖ ^ p * ‖iteratedFDeriv ℝ q g v‖ ≤
      vol * (R ^ k * (C * A ^ q * ((q ! : ℕ) : ℝ) ^ r)) := by
    intro p q hp
    have hpt : ∀ v, ‖v‖ ^ p * ‖iteratedFDeriv ℝ q g v‖ ≤
        K.indicator (fun _ => R ^ k * (C * A ^ q * ((q ! : ℕ) : ℝ) ^ r)) v := by
      intro v
      by_cases hv : v ∈ K
      · rw [Set.indicator_of_mem hv]
        have hvR : ‖v‖ ≤ R := by
          have := hR₀ hv
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_max_left _ _)
        gcongr
        · calc ‖v‖ ^ p ≤ R ^ p := by gcongr
            _ ≤ R ^ k := pow_le_pow_right₀ hR1 hp
        · exact hb v q
      · rw [Set.indicator_of_notMem hv]
        have : iteratedFDeriv ℝ q g v = 0 :=
          Function.notMem_support.mp fun h => hv (support_iteratedFDeriv_subset q h)
        rw [this, norm_zero, mul_zero]
    have hint2 : Integrable (K.indicator (fun _ : V => R ^ k * (C * A ^ q * ((q ! : ℕ) : ℝ) ^ r))) :=
      (integrableOn_const (hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet
    calc ∫ v, ‖v‖ ^ p * ‖iteratedFDeriv ℝ q g v‖
        ≤ ∫ v, K.indicator (fun _ => R ^ k * (C * A ^ q * ((q ! : ℕ) : ℝ) ^ r)) v :=
          integral_mono (hint p q) hint2 hpt
      _ = vol * (R ^ k * (C * A ^ q * ((q ! : ℕ) : ℝ) ^ r)) := by
          rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul]
  -- the weighted bounds `‖x‖^N ‖D^k 𝓕 g(x)‖ ≤ C₀ B^N (N!)^r`
  set C₀ := (2 * π) ^ k * ((k + 1) * (vol * (R ^ k * C))) with hC₀
  set B := 2 * (2 * k + 2) * A with hB
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hB0 : 0 < B := by positivity
  have hmain : ∀ x : V, ∀ N : ℕ, ‖x‖ ^ N * ‖iteratedFDeriv ℝ k (𝓕 g) x‖ ≤
      C₀ * B ^ N * ((N ! : ℕ) : ℝ) ^ r := by
    intro x N
    have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) hg
      (fun p q _ _ => hint p q) (k := k) (n := N) le_top le_top x
    refine h1.trans ?_
    have hsum : ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (N + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖ ≤
        ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (N + 1),
          vol * (R ^ k * (C * A ^ N * ((N ! : ℕ) : ℝ) ^ r)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine (hI p.1 p.2 (by omega)).trans ?_
      have hq : p.2 ≤ N := by omega
      gcongr
    rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
      nsmul_eq_mul] at hsum
    have hN2 : ((N : ℝ) + 1) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self
    calc (2 * π) ^ k * (2 * (k : ℝ) + 2) ^ N *
          ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (N + 1),
            ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖
        ≤ (2 * π) ^ k * (2 * (k : ℝ) + 2) ^ N *
            (((k + 1 : ℕ) * (N + 1 : ℕ) : ℕ) * (vol * (R ^ k * (C * A ^ N * ((N ! : ℕ) : ℝ) ^ r)))) := by
          gcongr
      _ = C₀ * ((2 * (k : ℝ) + 2) ^ N * ((N : ℝ) + 1) * A ^ N) * ((N ! : ℕ) : ℝ) ^ r := by
          rw [hC₀]; push_cast; ring
      _ ≤ C₀ * ((2 * (k : ℝ) + 2) ^ N * 2 ^ N * A ^ N) * ((N ! : ℕ) : ℝ) ^ r := by
          gcongr
      _ = C₀ * B ^ N * ((N ! : ℕ) : ℝ) ^ r := by
          rw [hB, mul_pow, mul_pow]; ring
  refine ⟨C₀ * Real.exp 1 + 1, ((Real.exp 1 * B) ^ (1 / r))⁻¹, by positivity, by positivity,
    fun x => ?_⟩
  have h := le_exp_of_forall_pow_mul_le hr0 hB0 hC₀0 (norm_nonneg x) (hmain x)
  refine h.trans ?_
  gcongr
  linarith

/-- The same decay for `𝓕⁻ g`. -/
theorem norm_iteratedFDeriv_fourierInv_le_exp {r : ℝ} (hr : 1 ≤ r) {g : V → ℂ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {C A : ℝ} (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hb : ∀ ξ n, ‖iteratedFDeriv ℝ n g ξ‖ ≤ C * A ^ n * ((n ! : ℕ) : ℝ) ^ r) (k : ℕ) :
    ∃ C' c : ℝ, 0 < C' ∧ 0 < c ∧ ∀ x : V,
      ‖iteratedFDeriv ℝ k (𝓕⁻ g) x‖ ≤ C' * Real.exp (-(c * ‖x‖ ^ (1 / r))) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  have e : (g ∘ fun p : V => -p) = g ∘ (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V) := rfl
  refine norm_iteratedFDeriv_fourier_le_exp hr (hg.comp contDiff_neg)
    (hc.comp_homeomorph (Homeomorph.neg V)) hC hA (fun ξ n => ?_) k
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hb _ n

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Global Gevrey bounds from `IsGevrey` on `univ` and compact support. -/
lemma IsGevrey.global_bound {r : ℝ} {h : V → ℂ} (hG : IsGevrey r univ h)
    (hc : HasCompactSupport h) :
    ContDiff ℝ ∞ h ∧ ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧
      ∀ ξ n, ‖iteratedFDeriv ℝ n h ξ‖ ≤ C * A ^ n * ((n ! : ℕ) : ℝ) ^ r := by
  obtain ⟨hcd, hb⟩ := hG
  obtain ⟨C, A, hC, hA, hbd⟩ := hb (tsupport h) (subset_univ _) hc
  refine ⟨contDiffOn_univ.1 hcd, C, max A 1, hC, le_max_right _ _, fun ξ m => ?_⟩
  by_cases hξ : ξ ∈ tsupport h
  · exact (hbd ξ hξ m).trans (by gcongr; exact le_max_left _ _)
  · have : iteratedFDeriv ℝ m h ξ = 0 :=
      Function.notMem_support.mp fun h' => hξ (support_iteratedFDeriv_subset m h')
    rw [this, norm_zero]
    positivity

/-- **Remark 4.1** (`rem:PW-Gevrey`), first part. If `r > 1` and `h ∈ G^r_c(ℝ^d)`, then for every
`n` there are `C, c > 0` with `‖D^n (𝓕⁻ h)(x)‖ ≤ C e^{-c|x|^{1/r}}`. -/
theorem remark_4_1 {r : ℝ} (hr : 1 < r) {h : V → ℂ} (hG : IsGevrey r univ h)
    (hc : HasCompactSupport h) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : V,
      ‖iteratedFDeriv ℝ n (𝓕⁻ h) x‖ ≤ C * Real.exp (-(c * ‖x‖ ^ (1 / r))) := by
  obtain ⟨hcont, C, A, hC, hA, hglob⟩ := hG.global_bound hc
  exact norm_iteratedFDeriv_fourierInv_le_exp hr.le hcont hc hC.le hA hglob n


/-- **Remark 4.1** (`rem:PW-Gevrey`), second part: the same holds for `m h` when `m` is real
analytic on an open neighbourhood `U` of `supp h`. -/
theorem remark_4_1_mul {r : ℝ} (hr : 1 < r) {h m : V → ℂ} (hG : IsGevrey r univ h)
    (hc : HasCompactSupport h) {U : Set V} (hU : IsOpen U) (hsupp : tsupport h ⊆ U)
    (hm : AnalyticOnNhd ℝ m U) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : V,
      ‖iteratedFDeriv ℝ n (𝓕⁻ (fun ξ => m ξ * h ξ)) x‖ ≤ C * Real.exp (-(c * ‖x‖ ^ (1 / r))) := by
  obtain ⟨hcont, C, A, hC, hA, hbd⟩ := hG.global_bound hc
  obtain ⟨Cm, Bm, hCm, hBm, hmb⟩ := analyticOnNhd_exists_norm_iteratedFDeriv_le hm hc hsupp
  have hmC : ContDiffOn ℝ ∞ m U := hm.contDiffOn_of_completeSpace
  have hsmooth : ContDiff ℝ ∞ (fun ξ => m ξ * h ξ) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ ∈ U
    · exact (hmC.contDiffAt (hU.mem_nhds hξ)).mul hcont.contDiffAt
    · have hξ' : ξ ∉ tsupport h := fun h' => hξ (hsupp h')
      have hev : (fun ξ => m ξ * h ξ) =ᶠ[𝓝 ξ] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hξ'] with y hy
        simp only [Pi.zero_apply] at hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hcomp : HasCompactSupport (fun ξ => m ξ * h ξ) := hc.mul_left
  set A' := max A Bm with hA'
  have hA'1 : 1 ≤ A' := le_max_of_le_left hA
  have hglob : ∀ ξ k, ‖iteratedFDeriv ℝ k (fun ξ => m ξ * h ξ) ξ‖ ≤
      (Cm * C) * (2 * A') ^ k * ((k ! : ℕ) : ℝ) ^ r := by
    intro ξ k
    by_cases hξ : ξ ∈ tsupport h
    · have hξU : ξ ∈ U := hsupp hξ
      have hL := norm_iteratedFDerivWithin_mul_le hmC hcont.contDiffOn hU.uniqueDiffOn hξU
        (n := k) (by exact_mod_cast le_top)
      rw [iteratedFDerivWithin_of_isOpen k hU hξU] at hL
      refine hL.trans ?_
      apply leibniz_gevrey_bound hr.le hCm.le hC.le (by positivity) k
        (fun i => ‖iteratedFDerivWithin ℝ i m U ξ‖) (fun i => ‖iteratedFDerivWithin ℝ i h U ξ‖)
        (fun i => norm_nonneg _)
      · intro i _
        rw [iteratedFDerivWithin_of_isOpen i hU hξU]
        calc ‖iteratedFDeriv ℝ i m ξ‖ ≤ Cm * Bm ^ i * (i ! : ℝ) := hmb ξ hξ i
          _ ≤ Cm * A' ^ i * ((i ! : ℕ) : ℝ) ^ r := by
            gcongr
            · exact le_max_right _ _
            · calc ((i ! : ℕ) : ℝ) = ((i ! : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ ((i ! : ℕ) : ℝ) ^ r :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_factorial_cast i) hr.le
      · intro i _
        rw [iteratedFDerivWithin_of_isOpen i hU hξU]
        exact (hbd ξ i).trans (by gcongr; exact le_max_left _ _)
    · have : iteratedFDeriv ℝ k (fun ξ => m ξ * h ξ) ξ = 0 := by
        apply iteratedFDeriv_eq_zero_of_eventuallyEq_zero
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hξ] with y hy
        simp only [Pi.zero_apply] at hy
        simp [hy]
      rw [this, norm_zero]
      positivity
  exact norm_iteratedFDeriv_fourierInv_le_exp hr.le hsmooth hcomp (by positivity)
    (by linarith) hglob n

end FLUP
