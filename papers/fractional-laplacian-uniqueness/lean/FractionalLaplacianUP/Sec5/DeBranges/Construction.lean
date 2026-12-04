import FractionalLaplacianUP.Sec5.DeBranges.Toolbox
import FractionalLaplacianUP.Sec5.DeBranges.Blaschke
import FractionalLaplacianUP.Sec5.DeBranges.FourierSupport
import FractionalLaplacianUP.Sec5.Densities
import FractionalLaplacianUP.Sec4.Gevrey
import FractionalLaplacianUP.Fourier.Holomorphic

/-!
# The counterexample of Theorem 1.4 (§5.4), assuming the cited results

Given `0 < α < 1`, `0 < r < 1`, and `Λ, M ⊆ ℝ` with finite upper `G_α`-density, the proof of
Theorem 1.4 constructs a nonzero real-analytic Schwartz function `h` with `supp ĥ ⊆ ℝ₊`, whose value
and derivative vanish on `Λ ∪ M`, and with `|h(x)| + |h'(x)| ≲ e^{-c|x|^r}`:

1. choose `ℓ` with `D⁺_{φ_{α,ℓ}}(Λ), D⁺_{φ_{α,ℓ}}(M) < 1/π` (Claim 1), and split `Λ` and `M` into
   finitely many uniformly `φ_{α,ℓ}`-discrete pieces `Γ_j` (Remark 5.6);
2. take `E_ℓ` with `Θ_ℓ = E_ℓ^*/E_ℓ` (`Toolbox.modelSpaceCorrespondence`); its phase is `φ_{α,ℓ}`
   up to a constant (`thetaA_ofReal`), and `φ'_{α,ℓ}(x) dx` is doubling (Example 5.3, Remark 5.4);
3. interpolate `0` on `Γ_j` and `1` at a point `λ' ∉ Λ ∪ M` in `𝓗(E_ℓ)` (Theorem A,
   `Toolbox.interpolation`), and divide by `E_ℓ` to get `f_j ∈ K²_{Θ_ℓ}` (`Toolbox.modelSpaceCorrespondence`);
4. bound the derivatives of `f_j` polynomially (Theorem B, `Toolbox.derivativeBound`, with
   `norm_iteratedDeriv_thetaA_le` and `summable_derivCond_zerosA`);
5. set `h = w ∏_j f_j²`, where `w ≠ 0` has `ŵ` a Gevrey bump supported in `(1, 2)` (Remark 4.1), and
   use `Toolbox.paleyWiener` with `boundary_of_paleyWiener` and `fourier_mul_eq_zero_of_lt` for the
   Fourier support.
-/

open MeasureTheory Filter Topology Set Complex
open scoped FourierTransform SchwartzMap Real

noncomputable section

namespace FLUP

namespace DeBranges

namespace Construction

/-!
## Auxiliary results for the proof of `exists_double_zero_function`

* `PolyBound`, `ExpDecay`: smooth functions on `ℝ` whose derivatives grow at most polynomially,
  respectively decay like `(1 + |x|)^N e^{-c|x|^r}`; the second class consists of Schwartz
  functions and is stable under multiplication by the first.
* `exists_w`: the factor `w`.
* `Good`: the factors `f_j|_ℝ` (polynomial bounds by Theorem B, real analyticity, and the
  Fourier support property obtained from the Paley–Wiener theorem).
* `exists_phase_shift`, `deBrangesNorm_kernel_pos`: the phase of `E_ℓ` and the positivity of
  `‖K_γ‖`, which are the hypotheses of Theorem A besides the density conditions.
* `exists_factors`: Theorem A on the pieces of `Λ` and of `M`.
-/

open scoped ContDiff ComplexConjugate ENNReal

/-! ### Elementary estimates -/

/-- `(1 + |x|)^N e^{-c|x|^r}` is bounded on `ℝ` when `c, r > 0`. -/
lemma one_add_abs_pow_mul_exp_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (N : ℕ) :
    ∃ B : ℝ, ∀ x : ℝ, (1 + |x|) ^ N * Real.exp (-(c * |x| ^ r)) ≤ B := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (N : ℝ) ≤ r * m := by
    obtain ⟨m, hm⟩ := exists_nat_ge ((N : ℝ) / r)
    exact ⟨m, by rwa [div_le_iff₀ hr, mul_comm] at hm⟩
  refine ⟨2 ^ N * max 1 (m.factorial / c ^ m), fun x => ?_⟩
  have ht0 : 0 ≤ |x| := abs_nonneg x
  have hpow0 : 0 ≤ |x| ^ r := Real.rpow_nonneg ht0 r
  rcases le_or_gt |x| 1 with ht1 | ht1
  · have h1 : (1 + |x|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    have h2 : Real.exp (-(c * |x| ^ r)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg hc.le hpow0
      linarith
    calc (1 + |x|) ^ N * Real.exp (-(c * |x| ^ r)) ≤ 2 ^ N * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ 2 ^ N * max 1 (m.factorial / c ^ m) := by
          gcongr
          exact le_max_left _ _
  · have h1 : (1 + |x|) ^ N ≤ 2 ^ N * (|x| ^ r) ^ m := by
      have h3 : (1 + |x|) ^ N ≤ (2 * |x|) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      rw [mul_pow] at h3
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le hm
    have h2 := Real.pow_div_factorial_le_exp (c * |x| ^ r) (by positivity) m
    have hE : (|x| ^ r) ^ m * Real.exp (-(c * |x| ^ r)) ≤ m.factorial / c ^ m := by
      rw [mul_pow, div_le_iff₀ (by positivity)] at h2
      rw [le_div_iff₀ (by positivity)]
      have hexp : Real.exp (c * |x| ^ r) * Real.exp (-(c * |x| ^ r)) = 1 := by
        rw [← Real.exp_add]; simp
      calc (|x| ^ r) ^ m * Real.exp (-(c * |x| ^ r)) * c ^ m
          = (c ^ m * (|x| ^ r) ^ m) * Real.exp (-(c * |x| ^ r)) := by ring
        _ ≤ (Real.exp (c * |x| ^ r) * m.factorial) * Real.exp (-(c * |x| ^ r)) := by
            gcongr
        _ = m.factorial * (Real.exp (c * |x| ^ r) * Real.exp (-(c * |x| ^ r))) := by ring
        _ = m.factorial := by rw [hexp, mul_one]
    calc (1 + |x|) ^ N * Real.exp (-(c * |x| ^ r))
        ≤ 2 ^ N * (|x| ^ r) ^ m * Real.exp (-(c * |x| ^ r)) := by gcongr
      _ = 2 ^ N * ((|x| ^ r) ^ m * Real.exp (-(c * |x| ^ r))) := by ring
      _ ≤ 2 ^ N * (m.factorial / c ^ m) := by gcongr
      _ ≤ 2 ^ N * max 1 (m.factorial / c ^ m) := by
          gcongr
          exact le_max_right _ _

/-- Bounds `u m x ≤ C_m (1 + |x|)^{N_m}` for each `m` give one bound valid for all `m ≤ n`. -/
lemma uniform_poly {u : ℕ → ℝ → ℝ}
    (h : ∀ m, ∃ C : ℝ, ∃ N : ℕ, ∀ x, u m x ≤ C * (1 + |x|) ^ N) (n : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x, u m x ≤ C * (1 + |x|) ^ N := by
  induction n with
  | zero =>
    obtain ⟨C, N, hC⟩ := h 0
    refine ⟨max C 0, N, le_max_right _ _, fun m hm x => ?_⟩
    rw [Nat.le_zero.mp hm]
    exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  | succ n ih =>
    obtain ⟨C, N, hC0, hC⟩ := ih
    obtain ⟨C', N', hC'⟩ := h (n + 1)
    refine ⟨max C C', max N N', le_max_of_le_left hC0, fun m hm x => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + |x| := by linarith [abs_nonneg x]
    have hM0 : 0 ≤ max C C' := le_max_of_le_left hC0
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · calc u m x ≤ C * (1 + |x|) ^ N := hC m (Nat.lt_succ_iff.mp hlt) x
        _ ≤ max C C' * (1 + |x|) ^ N :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C C' * (1 + |x|) ^ (max N N') :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hM0
    · obtain rfl : m = n + 1 := le_antisymm hm hge
      calc u (n + 1) x ≤ C' * (1 + |x|) ^ N' := hC' x
        _ ≤ max C C' * (1 + |x|) ^ N' :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ max C C' * (1 + |x|) ^ (max N N') :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hM0

/-- Bounds `u m x ≤ C_m e^{-c_m |x|^r}` for each `m` give one bound valid for all `m ≤ n`. -/
lemma uniform_exp {r : ℝ} {u : ℕ → ℝ → ℝ}
    (h : ∀ m, ∃ C c : ℝ, 0 < c ∧ ∀ x, u m x ≤ C * Real.exp (-(c * |x| ^ r))) (n : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ m ≤ n, ∀ x, u m x ≤ C * Real.exp (-(c * |x| ^ r)) := by
  have hexp_le : ∀ {c c' : ℝ}, c' ≤ c → ∀ x : ℝ,
      Real.exp (-(c * |x| ^ r)) ≤ Real.exp (-(c' * |x| ^ r)) := by
    intro c c' hcc x
    have := Real.rpow_nonneg (abs_nonneg x) r
    exact Real.exp_le_exp.mpr (by nlinarith)
  induction n with
  | zero =>
    obtain ⟨C, c, hc, hC⟩ := h 0
    refine ⟨max C 0, c, le_max_right _ _, hc, fun m hm x => ?_⟩
    rw [Nat.le_zero.mp hm]
    exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  | succ n ih =>
    obtain ⟨C, c, hC0, hc, hC⟩ := ih
    obtain ⟨C', c', hc', hC'⟩ := h (n + 1)
    refine ⟨max C C', min c c', le_max_of_le_left hC0, lt_min hc hc', fun m hm x => ?_⟩
    have hM0 : 0 ≤ max C C' := le_max_of_le_left hC0
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · calc u m x ≤ C * Real.exp (-(c * |x| ^ r)) := hC m (Nat.lt_succ_iff.mp hlt) x
        _ ≤ max C C' * Real.exp (-(c * |x| ^ r)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ max C C' * Real.exp (-(min c c' * |x| ^ r)) :=
            mul_le_mul_of_nonneg_left (hexp_le (min_le_left _ _) x) hM0
    · obtain rfl : m = n + 1 := le_antisymm hm hge
      calc u (n + 1) x ≤ C' * Real.exp (-(c' * |x| ^ r)) := hC' x
        _ ≤ max C C' * Real.exp (-(c' * |x| ^ r)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ max C C' * Real.exp (-(min c c' * |x| ^ r)) :=
            mul_le_mul_of_nonneg_left (hexp_le (min_le_right _ _) x) hM0

/-! ### Two classes of smooth functions on `ℝ` -/

/-- Smooth functions all of whose derivatives grow at most polynomially. -/
def PolyBound (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n : ℕ, ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ k ≤ n, ∀ x : ℝ,
    ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + |x|) ^ N

/-- Smooth functions all of whose derivatives are bounded by `C (1 + |x|)^N e^{-c|x|^r}`. -/
def ExpDecay (r : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n : ℕ, ∃ C c : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 0 < c ∧ ∀ k ≤ n, ∀ x : ℝ,
    ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + |x|) ^ N * Real.exp (-(c * |x| ^ r))

/-- The constant function `1` has polynomially bounded derivatives. -/
lemma polyBound_one : PolyBound (1 : ℝ → ℂ) := by
  refine ⟨contDiff_const, fun n => ⟨1, 0, zero_le_one, fun k _ x => ?_⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : iteratedFDeriv ℝ k (fun _ : ℝ => (1 : ℂ)) x = 0 := by
      rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) hk.ne' (1 : ℂ)]
      rfl
    change ‖iteratedFDeriv ℝ k (fun _ : ℝ => (1 : ℂ)) x‖ ≤ _
    rw [this, norm_zero]
    positivity

/-- The Leibniz rule for derivatives of order `k ≤ n` of a product, with uniform bounds. -/
lemma norm_iteratedFDeriv_mul_le_of_le {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {n : ℕ} {A B : ℝ → ℝ} (hA : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A x)
    (hB : ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ B x) (hA0 : ∀ x, 0 ≤ A x) :
    ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 2 ^ n * (A x * B x) := by
  intro k hk x
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := k) (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (k - i) g x‖ ≤ (k.choose i : ℝ) * (A x * B x) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have b1 := hA i (hi'.trans hk) x
    have b2 := hB (k - i) ((Nat.sub_le k i).trans hk) x
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (norm_nonneg _) (hA0 x)) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have hAB : 0 ≤ A x * B x := mul_nonneg (hA0 x) ((norm_nonneg _).trans (hB 0 (Nat.zero_le _) x))
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hAB

/-- `PolyBound` is stable under products. -/
lemma PolyBound.mul {f g : ℝ → ℂ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (f * g) := by
  refine ⟨hf.1.mul hg.1, fun n => ?_⟩
  obtain ⟨C₁, N₁, hC₁, h₁⟩ := hf.2 n
  obtain ⟨C₂, N₂, hC₂, h₂⟩ := hg.2 n
  refine ⟨2 ^ n * (C₁ * C₂), N₁ + N₂, by positivity, fun k hk x => ?_⟩
  have := norm_iteratedFDeriv_mul_le_of_le hf.1 hg.1 h₁ h₂ (fun x => by positivity) k hk x
  refine this.trans (le_of_eq ?_)
  ring

/-- The product of a function of the class `ExpDecay r` and a function with polynomially bounded
derivatives is in the class `ExpDecay r`. -/
lemma ExpDecay.mul_polyBound {r : ℝ} {f g : ℝ → ℂ} (hf : ExpDecay r f) (hg : PolyBound g) :
    ExpDecay r (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun n => ?_⟩
  obtain ⟨C₁, c, N₁, hC₁, hc, h₁⟩ := hf.2 n
  obtain ⟨C₂, N₂, hC₂, h₂⟩ := hg.2 n
  refine ⟨2 ^ n * (C₁ * C₂), c, N₁ + N₂, by positivity, hc, fun k hk x => ?_⟩
  have := norm_iteratedFDeriv_mul_le_of_le hf.1 hg.1 h₁ h₂ (fun x => by positivity) k hk x
  refine this.trans (le_of_eq ?_)
  ring

/-- A function of the class `ExpDecay r`, `r > 0`, is a Schwartz function. -/
lemma ExpDecay.exists_schwartz {r : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : ExpDecay r f) :
    ∃ s : 𝓢(ℝ, ℂ), ⇑s = f := by
  refine ⟨SchwartzMap.mk f hf.1 fun k n => ?_, rfl⟩
  obtain ⟨C, c, N, hC, hc, hb⟩ := hf.2 n
  obtain ⟨B, hB⟩ := one_add_abs_pow_mul_exp_le hr hc (N + k)
  refine ⟨C * B, fun x => ?_⟩
  have h1 := hb n le_rfl x
  rw [Real.norm_eq_abs]
  have hx : |x| ^ k ≤ (1 + |x|) ^ k := pow_le_pow_left₀ (abs_nonneg x) (by linarith) k
  calc |x| ^ k * ‖iteratedFDeriv ℝ n f x‖
      ≤ (1 + |x|) ^ k * (C * (1 + |x|) ^ N * Real.exp (-(c * |x| ^ r))) :=
        mul_le_mul hx h1 (norm_nonneg _) (by positivity)
    _ = C * ((1 + |x|) ^ (N + k) * Real.exp (-(c * |x| ^ r))) := by ring
    _ ≤ C * B := mul_le_mul_of_nonneg_left (hB x) hC

/-! ### Restrictions of holomorphic functions to the real line -/

/-- The restriction to `ℝ` of a function holomorphic at a real point is real analytic there. -/
lemma analyticAt_ofReal_comp {F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F x) :
    AnalyticAt ℝ (fun t : ℝ => F t) x := by
  have h1 : AnalyticAt ℝ F (Complex.ofRealCLM x) := hF.restrictScalars
  exact h1.comp (Complex.ofRealCLM.analyticAt x)

/-- Along `ℝ`, the derivatives of the restriction are the complex derivatives. -/
lemma iteratedDeriv_ofReal_comp {F : ℂ → ℂ} (hF : ∀ x : ℝ, AnalyticAt ℂ F x) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F t) = fun t : ℝ => iteratedDeriv n F t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hA : AnalyticAt ℂ (iteratedDeriv n F) t := by
      rw [iteratedDeriv_eq_iterate]
      exact (hF t).iterated_deriv n
    have hd : HasDerivAt (iteratedDeriv n F) (deriv (iteratedDeriv n F) t) t :=
      hA.differentiableAt.hasDerivAt
    rw [hd.comp_ofReal.deriv, iteratedDeriv_succ]

/-! ### The factor `w` -/

/-- The factor `w` of `h`: a nonzero real-analytic Schwartz function with `ŵ = 0` on `(-∞, 1)`
(`ŵ` is a Gevrey bump of order `1/r` supported in `(1, 2)`, given by the cited existence result
`G`), all of whose derivatives are bounded by `C e^{-c|x|^r}` (Remark 4.1). -/
lemma exists_w (G : GevreyBumps (V := ℝ)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ w : 𝓢(ℝ, ℂ), ⇑w ≠ 0 ∧ AnalyticOnNhd ℝ (⇑w) univ ∧
      (∀ ξ : ℝ, ξ < 1 → 𝓕 (⇑w) ξ = 0) ∧ ExpDecay r ⇑w := by
  have hr' : 1 < 1 / r := by rw [lt_div_iff₀ hr0]; linarith
  obtain ⟨b, hbG, -, hbpos, hbsupp⟩ :=
    G hr' (3 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  set bc : ℝ → ℂ := fun ξ => (b ξ : ℂ) with hbc
  have hbc_supp : tsupport bc ⊆ Metric.ball (3 / 2 : ℝ) (1 / 2) :=
    (tsupport_comp_subset Complex.ofReal_zero b).trans hbsupp
  have hcs : HasCompactSupport bc :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (3 / 2 : ℝ) (1 / 2))
      ((subset_tsupport _).trans (hbc_supp.trans Metric.ball_subset_closedBall))
  have hcd : ContDiff ℝ ∞ bc := contDiffOn_univ.1 hbG.1
  set bS : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hcd with hbS
  have hbS' : ⇑bS = bc := rfl
  set wS : 𝓢(ℝ, ℂ) := 𝓕⁻ bS with hwS
  have hw : ⇑wS = 𝓕⁻ bc := by rw [hwS, SchwartzMap.fourierInv_coe, hbS']
  have hFw : 𝓕 (⇑wS) = bc := by
    rw [← SchwartzMap.fourier_coe, hwS, FourierInvPair.fourier_fourierInv_eq, hbS']
  have hbc0 : ∀ ξ : ℝ, ξ ∉ Metric.ball (3 / 2 : ℝ) (1 / 2) → bc ξ = 0 :=
    fun ξ hξ => image_eq_zero_of_notMem_tsupport fun h => hξ (hbc_supp h)
  refine ⟨wS, ?_, ?_, ?_, ?_⟩
  · -- `w ≠ 0`, since `ŵ(3/2) = b(3/2) > 0`
    intro h0
    have h1 : 𝓕 (⇑wS) (3 / 2) = 0 := by rw [h0]; simp [Real.fourier_eq]
    rw [hFw] at h1
    have h2 : (b (3 / 2) : ℂ) = 0 := h1
    exact hbpos.ne' (by exact_mod_cast h2)
  · -- real analyticity: `w(t) = 𝓕 (b ∘ neg) (t)` extends holomorphically to a strip around `ℝ`
    have hcont : Continuous (fun x : ℝ => bc (-x)) := hcd.continuous.comp continuous_neg
    obtain ⟨M, hM⟩ := hcd.continuous.bounded_above_of_compact_support hcs
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hdec : ∀ x : ℝ, ‖bc (-x)‖ ≤ (M * Real.exp 2) * Real.exp (-(1 * ‖x‖)) := by
      intro x
      by_cases hx : -x ∈ Metric.ball (3 / 2 : ℝ) (1 / 2)
      · have hx2 : ‖x‖ ≤ 2 := by
          rw [Metric.mem_ball, Real.dist_eq] at hx
          have := abs_lt.mp hx
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        calc ‖bc (-x)‖ ≤ M := hM _
          _ = M * (Real.exp 2 * Real.exp (-2)) := by rw [← Real.exp_add]; simp
          _ ≤ M * (Real.exp 2 * Real.exp (-(1 * ‖x‖))) := by
              gcongr
              linarith
          _ = (M * Real.exp 2) * Real.exp (-(1 * ‖x‖)) := by ring
      · rw [hbc0 _ hx, norm_zero]
        positivity
    obtain ⟨F, hFd, hFeq⟩ := exists_holomorphic_fourier_line hcont one_pos hdec (1 : ℝ)
    have hS : IsOpen {z : ℂ | |z.im| * ‖(1 : ℝ)‖ < 1 / (2 * π)} :=
      isOpen_lt ((continuous_abs.comp continuous_im).mul continuous_const) continuous_const
    have hwF : ⇑wS = fun t : ℝ => F t := by
      funext t
      rw [hFeq, hw, Real.fourierInv_eq_fourier_comp_neg, smul_eq_mul, mul_one]
    intro t _
    rw [hwF]
    refine analyticAt_ofReal_comp (hFd.analyticAt (hS.mem_nhds ?_))
    simp only [Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero, zero_mul]
    positivity
  · -- `ŵ = b` vanishes outside `(1, 2)`
    intro ξ hξ
    rw [hFw]
    apply hbc0
    rw [Metric.mem_ball, Real.dist_eq, not_lt, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · -- the derivatives of `w` decay like `e^{-c|x|^r}` (Remark 4.1)
    refine ⟨wS.smooth ⊤, fun n => ?_⟩
    obtain ⟨C, c, hC0, hc, hb⟩ := uniform_exp (r := r)
      (u := fun m x => ‖iteratedFDeriv ℝ m (⇑wS) x‖) (fun m => by
        obtain ⟨C, c, -, hc, hb⟩ := remark_4_1 hr' hbG hcs m
        refine ⟨C, c, hc, fun x => ?_⟩
        have := hb x
        rwa [one_div_one_div, Real.norm_eq_abs, ← hw] at this) n
    exact ⟨C, c, 0, hC0, hc, fun k hk x => by simpa using hb k hk x⟩

/-! ### Factors of `h` -/

/-- The factors of `h`: smooth functions with polynomially bounded derivatives, real analytic,
whose product with any `a` of the class `ExpDecay r` with `â = 0` on `(-∞, 1)` still has Fourier
transform vanishing on `(-∞, 1)`. -/
structure Good (r : ℝ) (p : ℝ → ℂ) : Prop where
  poly : PolyBound p
  analytic : AnalyticOnNhd ℝ p univ
  fourier : ∀ a : ℝ → ℂ, ExpDecay r a → (∀ ξ : ℝ, ξ < 1 → 𝓕 a ξ = 0) →
    ∀ ξ : ℝ, ξ < 1 → 𝓕 (fun x => a x * p x) ξ = 0

/-- The constant function `1` is a factor. -/
lemma Good.one (r : ℝ) : Good r 1 := by
  refine ⟨polyBound_one, fun x _ => analyticAt_const, fun a _ ha ξ hξ => ?_⟩
  simpa using ha ξ hξ

/-- Products of factors are factors. -/
lemma Good.mul {r : ℝ} {p q : ℝ → ℂ} (hp : Good r p) (hq : Good r q) : Good r (p * q) := by
  refine ⟨hp.poly.mul hq.poly, fun x hx => (hp.analytic x hx).mul (hq.analytic x hx),
    fun a ha haF => ?_⟩
  have h1 : ExpDecay r (fun x => a x * p x) := ha.mul_polyBound hp.poly
  have h2 := hq.fourier _ h1 (hp.fourier a ha haF)
  intro ξ hξ
  have : (fun x => a x * (p * q) x) = fun x => (a x * p x) * q x := by
    funext x
    simp only [Pi.mul_apply]
    ring
  rw [this]
  exact h2 ξ hξ

/-- Finite products of factors are factors. -/
lemma Good.finset_prod {r : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Good r (f i)) : Good r (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Good r) (fun _ _ ha hb => ha.mul hb) (Good.one r) hf

/-- `p` has a zero of order at least two at `x`. -/
def DoubleZero (p : ℝ → ℂ) (x : ℝ) : Prop := p x = 0 ∧ HasDerivAt p 0 x

/-- `F²` has a double zero at every zero of `F` where `F` is differentiable. -/
lemma doubleZero_mul_self {F : ℝ → ℂ} {x : ℝ} (h0 : F x = 0) (hd : DifferentiableAt ℝ F x) :
    DoubleZero (F * F) x := by
  refine ⟨by simp [h0], ?_⟩
  have := hd.hasDerivAt.mul hd.hasDerivAt
  simpa [h0] using this

/-- A double zero of `p` is a double zero of `p q`. -/
lemma DoubleZero.mul_right {p q : ℝ → ℂ} {x : ℝ} (hp : DoubleZero p x)
    (hq : DifferentiableAt ℝ q x) : DoubleZero (p * q) x := by
  refine ⟨by simp [hp.1], ?_⟩
  have := hp.2.mul hq.hasDerivAt
  simpa [hp.1] using this

/-- A double zero of `q` is a double zero of `p q`. -/
lemma DoubleZero.mul_left {p q : ℝ → ℂ} {x : ℝ} (hq : DoubleZero q x)
    (hp : DifferentiableAt ℝ p x) : DoubleZero (p * q) x := by
  rw [mul_comm]
  exact hq.mul_right hp

/-- A double zero of one factor is a double zero of a finite product. -/
lemma DoubleZero.finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ → ℂ} {x : ℝ}
    {i : ι} (hi : i ∈ s) (h : DoubleZero (f i) x) (hd : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    DoubleZero (∏ j ∈ s, f j) x := by
  rw [← Finset.mul_prod_erase s f hi]
  exact h.mul_right (DifferentiableAt.finsetProd fun j hj => hd j (Finset.mem_of_mem_erase hj))

/-! ### Elements of the model space `K²_{Θ_ℓ}` -/

/-- Theorem B with the polynomial bounds for the derivatives of `Θ_ℓ`: the restriction to `ℝ` of
an element of `K²_{Θ_ℓ}` that is holomorphic near `ℝ` has polynomially bounded derivatives. -/
lemma polyBound_of_modelSpace (T : Toolbox) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ}
    {f : ℂ → ℂ} (hf : f ∈ modelSpace (thetaA α ℓ)) (hfa : ∀ x : ℝ, AnalyticAt ℂ f x) :
    PolyBound (fun x : ℝ => f x) := by
  have hA : AnalyticOnNhd ℝ (fun x : ℝ => f x) univ :=
    fun x _ => analyticAt_ofReal_comp (hfa x)
  refine ⟨hA.contDiff, uniform_poly
    (u := fun k x => ‖iteratedFDeriv ℝ k (fun x : ℝ => f x) x‖) (fun k => ?_)⟩
  obtain ⟨Cθ, Nθ, hCθ, hθ⟩ := uniform_poly
    (u := fun m x => ‖iteratedDeriv m (fun x : ℝ => thetaA α ℓ x) x‖)
    (fun m => norm_iteratedDeriv_thetaA_le hα0 hα1 ℓ m) (2 * k + 1)
  set K : ℝ := (k.factorial : ℝ) ^ 2 / (2 * π) * ((k + 1) * Cθ ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨hardy2Norm f * (1 + K), 2 * Nθ, fun x => ?_⟩
  have hB := T.derivativeBound (zerosA α) (zerosA_im_pos hα0 hα1) (tendsto_norm_zerosA hα0 hα1)
    (summable_blaschke_zerosA hα0 hα1) ℓ k x (summable_derivCond_zerosA hα0 hα1 k x) f hf f
    (hfa x) (Eventually.of_forall fun _ _ => rfl)
  show ‖iteratedFDeriv ℝ k (fun x : ℝ => f x) x‖ ≤ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_ofReal_comp hfa]
  refine hB.trans ?_
  have ht1 : (1 : ℝ) ≤ 1 + |x| := by linarith [abs_nonneg x]
  set t := (1 + |x|) ^ Nθ with htdef
  have ht : 1 ≤ t := one_le_pow₀ ht1
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ‖iteratedDeriv j (fun x : ℝ => blaschkeProduct (zerosA α) x ^ ℓ) x‖ / (j.factorial : ℝ) *
        (‖iteratedDeriv (2 * k + 1 - j) (fun x : ℝ => blaschkeProduct (zerosA α) x ^ ℓ) x‖ /
          ((2 * k + 1 - j).factorial : ℝ)) ≤ Cθ ^ 2 * t ^ 2 := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have b1 : ‖iteratedDeriv j (fun x : ℝ => blaschkeProduct (zerosA α) x ^ ℓ) x‖ ≤ Cθ * t :=
      hθ j (by omega) x
    have b2 : ‖iteratedDeriv (2 * k + 1 - j)
        (fun x : ℝ => blaschkeProduct (zerosA α) x ^ ℓ) x‖ ≤ Cθ * t := hθ _ (by omega) x
    have f1 : (1 : ℝ) ≤ (j.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos j)
    have f2 : (1 : ℝ) ≤ ((2 * k + 1 - j).factorial : ℝ) :=
      Nat.one_le_cast.mpr (Nat.factorial_pos _)
    have d1 := (div_le_self (norm_nonneg _) f1).trans b1
    have d2 := (div_le_self (norm_nonneg _) f2).trans b2
    calc _ ≤ (Cθ * t) * (Cθ * t) := mul_le_mul d1 d2 (by positivity) (by positivity)
      _ = Cθ ^ 2 * t ^ 2 := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hpow : (1 + |x|) ^ (2 * Nθ) = t ^ 2 := by rw [htdef, ← pow_mul, mul_comm]
  rw [hpow]
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have e1 : (k.factorial : ℝ) ^ 2 / (2 * π) * (((k + 1 : ℕ) : ℝ) * (Cθ ^ 2 * t ^ 2)) =
      K * t ^ 2 := by
    rw [hK]; push_cast; ring
  rw [e1]
  nlinarith

/-- Paley–Wiener: multiplying by the boundary values of an `H²(ℂ₊)` function continuous up to `ℝ`
preserves the vanishing of the Fourier transform on `(-∞, 1)`. -/
lemma fourier_mul_hardy (T : Toolbox) {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : IsHardy2 f)
    (hfc : ∀ x : ℝ, ContinuousAt f x) (a : ℝ → ℂ) (ha : ExpDecay r a)
    (haF : ∀ ξ : ℝ, ξ < 1 → 𝓕 a ξ = 0) :
    ∀ ξ : ℝ, ξ < 1 → 𝓕 (fun x : ℝ => a x * f x) ξ = 0 := by
  obtain ⟨u, hu, hu0, hF⟩ := T.paleyWiener f hf
  obtain ⟨hmem, hae⟩ := boundary_of_paleyWiener hu hu0 hF fun x => (hfc x).continuousWithinAt
  obtain ⟨s, hs⟩ := ha.exists_schwartz hr
  have hsF : ∀ ξ : ℝ, ξ < 1 → 𝓕 (⇑s) ξ = 0 := by rw [hs]; exact haF
  have key := fourier_mul_eq_zero_of_lt hsF hmem (by
    filter_upwards [hae] with ξ hξ hξ0
    rw [hξ]
    exact hu0 ξ hξ0)
  simpa only [hs] using key

/-- The restriction to `ℝ` of an element of `K²_{Θ_ℓ}` holomorphic near `ℝ` is a factor. -/
lemma good_of_modelSpace (T : Toolbox) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : 0 < r)
    {ℓ : ℕ} {f : ℂ → ℂ} (hf : f ∈ modelSpace (thetaA α ℓ)) (hfa : ∀ x : ℝ, AnalyticAt ℂ f x) :
    Good r (fun x : ℝ => f x) :=
  ⟨polyBound_of_modelSpace T hα0 hα1 hf hfa, fun x _ => analyticAt_ofReal_comp (hfa x),
    fourier_mul_hardy T hr hf.1 fun x => (hfa x).continuousAt⟩

/-! ### The phase of `E_ℓ` and the reproducing kernel on the diagonal -/

/-- On the real line `E = ±|E| e^{-iφ_{α,ℓ}}` with a constant sign, so that
`E(x) = |E(x)| e^{-i(φ_{α,ℓ}(x) + c)}` for some constant `c` (`0` or `π`). -/
lemma exists_phase_shift {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ} {E : ℂ → ℂ}
    (hEc : Continuous E) (hEr : ∀ x : ℝ, E x ≠ 0)
    (hΘ : ∀ z : ℂ, E z ≠ 0 → thetaA α ℓ z = starFn E z / E z) :
    ∃ c : ℝ, ∀ x : ℝ, E x = (‖E x‖ : ℂ) * cexp (-(((phaseA α ℓ x + c : ℝ) : ℂ) * I)) := by
  set φ := phaseA α ℓ with hφ
  have hφc : Continuous φ := (proposition_A_1_smooth hα0 hα1 ℓ).2.1.continuous
  have hnorm : ∀ x : ℝ, (‖E x‖ : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (norm_ne_zero_iff.mpr (hEr x))
  -- `σ(x) = E(x) e^{iφ(x)} / |E(x)|` satisfies `σ² = 1` and is continuous, hence constant
  set σ : ℝ → ℂ := fun x => E x * cexp ((φ x : ℂ) * I) / (‖E x‖ : ℂ) with hσ
  have hσc : Continuous σ := by
    refine Continuous.div ?_ ?_ hnorm
    · exact (hEc.comp Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hφc).mul continuous_const))
    · exact Complex.continuous_ofReal.comp (hEc.comp Complex.continuous_ofReal).norm
  have hσsq : ∀ x, σ x * σ x = 1 := by
    intro x
    have h1 : thetaA α ℓ x = cexp (2 * (φ x : ℂ) * I) := thetaA_ofReal hα0 hα1 ℓ x
    have h2 : thetaA α ℓ x = conj (E x) / E x := by
      rw [hΘ _ (hEr x)]
      simp [starFn, Complex.conj_ofReal]
    have h3 : cexp ((φ x : ℂ) * I) * cexp ((φ x : ℂ) * I) = conj (E x) / E x := by
      rw [← Complex.exp_add, ← h2, h1]
      ring_nf
    have h4 : E x * conj (E x) = (‖E x‖ : ℂ) * (‖E x‖ : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have h5 : σ x * σ x = (E x * E x) * (cexp ((φ x : ℂ) * I) * cexp ((φ x : ℂ) * I)) /
        ((‖E x‖ : ℂ) * (‖E x‖ : ℂ)) := by
      simp only [hσ]
      field_simp
    rw [h5, h3, ← h4]
    field_simp [hEr x, hnorm x]
  have hσpm : ∀ x, σ x = 1 ∨ σ x = -1 := fun x => mul_self_eq_one_iff.mp (hσsq x)
  have hre : ∀ x, (σ x).re = 1 ∨ (σ x).re = -1 :=
    fun x => (hσpm x).imp (fun h => by simp [h]) (fun h => by simp [h])
  have hsc : Continuous fun y => (σ y).re := Complex.continuous_re.comp hσc
  have hconst : ∀ x, σ x = σ 0 := by
    intro x
    by_contra hne
    have key : ∃ y, (σ y).re = 0 := by
      rcases hσpm x with hx | hx <;> rcases hσpm 0 with h0 | h0
      · exact absurd (hx.trans h0.symm) hne
      · have := intermediate_value_univ 0 x hsc
        simp only [h0, hx, Complex.neg_re, Complex.one_re] at this
        exact this ⟨by norm_num, by norm_num⟩
      · have := intermediate_value_univ x 0 hsc
        simp only [h0, hx, Complex.neg_re, Complex.one_re] at this
        exact this ⟨by norm_num, by norm_num⟩
      · exact absurd (hx.trans h0.symm) hne
    obtain ⟨y, hy⟩ := key
    rcases hre y with h | h <;> rw [h] at hy <;> norm_num at hy
  have hE : ∀ x : ℝ, E x = σ 0 * (‖E x‖ : ℂ) * cexp (-((φ x : ℂ) * I)) := by
    intro x
    rw [← hconst x]
    simp only [hσ]
    have h1 : cexp ((φ x : ℂ) * I) * cexp (-((φ x : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add]
      simp
    field_simp [hnorm x]
    rw [mul_assoc, h1, mul_one]
  rcases hσpm 0 with h0 | h0
  · refine ⟨0, fun x => (hE x).trans ?_⟩
    rw [h0, add_zero, one_mul]
  · refine ⟨π, fun x => (hE x).trans ?_⟩
    rw [h0]
    have hpi : cexp (-((π : ℂ) * I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    push_cast
    rw [add_mul, neg_add, Complex.exp_add, hpi]
    ring

/-- `e^{-ia} e^{ib} - e^{ia} e^{-ib} = -2i sin(a - b)` for real `a`, `b`. -/
lemma exp_sub_exp_eq_sin (a b : ℝ) :
    cexp (-((a : ℂ) * I)) * cexp ((b : ℂ) * I) - cexp ((a : ℂ) * I) * cexp (-((b : ℂ) * I)) =
      -2 * I * (Real.sin (a - b) : ℂ) := by
  have h1 : cexp (-((a : ℂ) * I)) * cexp ((b : ℂ) * I) = cexp (-(((a - b : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have h2 : cexp ((a : ℂ) * I) * cexp (-((b : ℂ) * I)) = cexp (((a - b : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [h1, h2, Complex.ofReal_sin, Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  ring_nf

/-- On the real line, off the diagonal, the closed formula for the kernel at a real point `γ`
equals `|E(x)| |E(γ)| sin(φ(x) - φ(γ)) / (π (x - γ))`, for any phase `φ` of `E`. -/
lemma deBrangesKernel_ofReal {E : ℂ → ℂ} {φ : ℝ → ℝ}
    (hφ : ∀ x : ℝ, E x = (‖E x‖ : ℂ) * cexp (-((φ x : ℂ) * I))) {γ x : ℝ} (hx : x ≠ γ) :
    deBrangesKernel E γ x =
      ((‖E x‖ * ‖E γ‖ * Real.sin (φ x - φ γ) / (π * (x - γ)) : ℝ) : ℂ) := by
  have hxγ : ((γ : ℂ) - x) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hx.symm
  have hden : (2 * π * I * ((γ : ℂ) - x) : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, Complex.I_ne_zero, hxγ]
  have hxγ' : (x - γ : ℝ) ≠ 0 := sub_ne_zero.mpr hx
  set ρ := ‖E x‖ with hρ
  set σ := ‖E γ‖ with hσ
  have hEx : E x = (ρ : ℂ) * cexp (-((φ x : ℂ) * I)) := hφ x
  have hEγ : E γ = (σ : ℂ) * cexp (-((φ γ : ℂ) * I)) := hφ γ
  have hconj : ∀ (u a : ℝ),
      conj ((u : ℂ) * cexp (-((a : ℂ) * I))) = (u : ℂ) * cexp ((a : ℂ) * I) := by
    intro u a
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal, Complex.conj_I]
  unfold deBrangesKernel starFn
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj, hEx, hEγ, hconj, hconj,
    div_eq_iff hden]
  have key := exp_sub_exp_eq_sin (φ x) (φ γ)
  have e1 : (ρ : ℂ) * cexp (-((φ x : ℂ) * I)) * ((σ : ℂ) * cexp ((φ γ : ℂ) * I)) -
      (ρ : ℂ) * cexp ((φ x : ℂ) * I) * ((σ : ℂ) * cexp (-((φ γ : ℂ) * I))) =
      (ρ : ℂ) * σ * (-2 * I * (Real.sin (φ x - φ γ) : ℂ)) := by
    rw [← key]
    ring
  rw [e1]
  have hxγc : (x : ℂ) - γ ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hx
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The value at `γ ∈ ℝ` of the reproducing kernel `K_γ`: `K_γ(γ) = |E(γ)|² φ'(γ)/π`. -/
lemma kernel_value {E : ℂ → ℂ} {φ : ℝ → ℝ} (hEc : Continuous E)
    (hφ : ∀ x : ℝ, E x = (‖E x‖ : ℂ) * cexp (-((φ x : ℂ) * I))) {γ φ' : ℝ}
    (hφd : HasDerivAt φ φ' γ) {K : ℂ → ℂ} (hKc : ContinuousAt K γ)
    (hK : ∀ z : ℂ, z ≠ conj (γ : ℂ) → K z = deBrangesKernel E γ z) :
    K γ = ((‖E γ‖ ^ 2 * φ' / π : ℝ) : ℂ) := by
  set k : ℝ → ℝ := fun x => ‖E x‖ * ‖E γ‖ * Real.sin (φ x - φ γ) / (π * (x - γ)) with hk
  have hsin : HasDerivAt (fun x => Real.sin (φ x - φ γ)) φ' γ := by
    have := (hφd.sub_const (φ γ)).sin
    simpa using this
  have hslope : Tendsto (fun x => Real.sin (φ x - φ γ) / (x - γ)) (𝓝[≠] γ) (𝓝 φ') := by
    refine (hasDerivAt_iff_tendsto_slope.mp hsin).congr' (Eventually.of_forall fun x => ?_)
    simp only [slope_def_field, sub_self, Real.sin_zero, sub_zero]
  have hnormc : Tendsto (fun x : ℝ => ‖E x‖) (𝓝[≠] γ) (𝓝 ‖E γ‖) :=
    ((hEc.comp Complex.continuous_ofReal).norm.tendsto γ).mono_left nhdsWithin_le_nhds
  have hk_lim : Tendsto k (𝓝[≠] γ) (𝓝 (‖E γ‖ ^ 2 * φ' / π)) := by
    have h1 := (hnormc.mul_const (‖E γ‖ / π)).mul hslope
    have h2 : ‖E γ‖ * (‖E γ‖ / π) * φ' = ‖E γ‖ ^ 2 * φ' / π := by ring
    rw [h2] at h1
    refine h1.congr' (Eventually.of_forall fun x => ?_)
    simp only [hk, div_eq_mul_inv, mul_inv]
    ring
  have hK1 : Tendsto (fun x : ℝ => K x) (𝓝[≠] γ) (𝓝 (K γ)) :=
    ((hKc.tendsto.comp (Complex.continuous_ofReal.tendsto γ))).mono_left nhdsWithin_le_nhds
  have hK2 : Tendsto (fun x : ℝ => K x) (𝓝[≠] γ) (𝓝 ((‖E γ‖ ^ 2 * φ' / π : ℝ) : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp hk_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (x : ℂ) ≠ conj (γ : ℂ) := by
      rw [Complex.conj_ofReal]
      exact_mod_cast hx
    simp only [Function.comp_apply]
    rw [hK x hx', deBrangesKernel_ofReal hφ hx]
  exact tendsto_nhds_unique hK1 hK2

/-- The hypothesis `‖K_γ‖ > 0` of Theorem A, for every real `γ`. -/
lemma deBrangesNorm_kernel_pos (T : Toolbox) {E : ℂ → ℂ} {φ : ℝ → ℝ} (hE : IsHermiteBiehler E)
    (hEr : ∀ x : ℝ, E x ≠ 0) (hφ : IsPhase E φ) (hφ' : ∀ x, 0 < deriv φ x) (γ : ℝ) :
    0 < deBrangesNorm E (deBrangesKernel E γ) := by
  obtain ⟨K, hK, hKeq, hrep⟩ := T.reproducingKernel E hE γ
  -- `K_γ(γ) = |E(γ)|² φ'(γ)/π ≠ 0`; since `K_γ(γ) = ⟨K_γ, K_γ⟩`, the integral defining `‖K_γ‖²`
  -- converges, and it equals `K_γ(γ) > 0`
  have hEc : Continuous E := hE.1.continuous
  have hφd : HasDerivAt φ (deriv φ γ) γ :=
    ((hφ.1.differentiable (by simp)) γ).hasDerivAt
  have hKγ := kernel_value hEc hφ.2.2 hφd hK.1.continuous.continuousAt hKeq
  have hval : 0 < ‖E γ‖ ^ 2 * deriv φ γ / π := by
    have := norm_pos_iff.mpr (hEr γ)
    have := hφ' γ
    positivity
  have hKne : K γ ≠ 0 := by
    rw [hKγ]
    exact_mod_cast hval.ne'
  have hrepK := hrep K hK
  have heq : (fun x : ℝ => K x * conj (K x) / ((‖E x‖ ^ 2 : ℝ) : ℂ)) =
      fun x : ℝ => ((‖K x‖ ^ 2 / ‖E x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hI : K γ = ((∫ x : ℝ, ‖K x‖ ^ 2 / ‖E x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hrepK]
    unfold deBrangesInner
    rw [heq, integral_complex_ofReal]
  have hIpos : 0 < ∫ x : ℝ, ‖K x‖ ^ 2 / ‖E x‖ ^ 2 := by
    have h0 : 0 ≤ ∫ x : ℝ, ‖K x‖ ^ 2 / ‖E x‖ ^ 2 := integral_nonneg fun x => by positivity
    have hne : (∫ x : ℝ, ‖K x‖ ^ 2 / ‖E x‖ ^ 2) ≠ 0 := by
      intro h
      apply hKne
      rw [hI, h]
      simp
    exact lt_of_le_of_ne h0 (Ne.symm hne)
  have hae : (fun x : ℝ => ‖deBrangesKernel E γ x‖ ^ 2 / ‖E x‖ ^ 2) =ᵐ[volume]
      fun x : ℝ => ‖K x‖ ^ 2 / ‖E x‖ ^ 2 := by
    filter_upwards [Measure.ae_ne volume γ] with x hx
    have hx' : (x : ℂ) ≠ conj (γ : ℂ) := by
      rw [Complex.conj_ofReal]
      exact_mod_cast hx
    rw [hKeq x hx']
  unfold deBrangesNorm
  rw [integral_congr_ae hae]
  exact Real.sqrt_pos.mpr hIpos

/-! ### Densities -/

/-- The upper density is monotone in the set. -/
lemma upperDensity_mono {F : ℝ → ℝ} {Γ Γ' : Set ℝ} (h : Γ ⊆ Γ') :
    upperDensity F Γ ≤ upperDensity F Γ' := by
  unfold upperDensity
  refine limsup_le_limsup (Eventually.of_forall fun r => ?_)
  refine sSup_le fun q hq => ?_
  obtain ⟨x, R, hR, hB, hvol, rfl⟩ := hq
  refine le_sSup_of_le ⟨x, R, hR, hB, hvol, rfl⟩ ?_
  refine ENNReal.div_le_div_right ?_ _
  exact ENat.toENNReal_le.2 (Set.encard_le_encard (inter_subset_inter_left _ (image_mono h)))

/-- Adding one point does not change the upper density. -/
lemma upperDensity_insert_le (F : ℝ → ℝ) (Γ : Set ℝ) (p : ℝ) :
    upperDensity F (insert p Γ) ≤ upperDensity F Γ := by
  unfold upperDensity
  have hle : ∀ r : ℝ, 0 < r → sSup (densityRatios F (insert p Γ) r) ≤
      sSup (densityRatios F Γ r) + 1 / ENNReal.ofReal r := by
    intro r hr
    refine sSup_le fun q hq => ?_
    obtain ⟨x, R, hR, hB, hvol, rfl⟩ := hq
    have hmem : ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) / volume (Metric.ball x R) ∈
        densityRatios F Γ r := ⟨x, R, hR, hB, hvol, rfl⟩
    rw [hvol] at hmem ⊢
    have hcount : ((F '' insert p Γ ∩ Metric.ball x R).encard : ℝ≥0∞) ≤
        ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) + 1 := by
      rw [Set.image_insert_eq]
      have hsub : insert (F p) (F '' Γ) ∩ Metric.ball x R ⊆
          insert (F p) (F '' Γ ∩ Metric.ball x R) := by
        rintro y ⟨hy | hy, hyB⟩
        · exact Or.inl hy
        · exact Or.inr ⟨hy, hyB⟩
      calc ((insert (F p) (F '' Γ) ∩ Metric.ball x R).encard : ℝ≥0∞)
          ≤ ((insert (F p) (F '' Γ ∩ Metric.ball x R)).encard : ℝ≥0∞) :=
            ENat.toENNReal_le.2 (Set.encard_le_encard hsub)
        _ ≤ (((F '' Γ ∩ Metric.ball x R).encard + 1 : ℕ∞) : ℝ≥0∞) :=
            ENat.toENNReal_le.2 (Set.encard_insert_le _ _)
        _ = ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) + 1 := by push_cast; rfl
    calc ((F '' insert p Γ ∩ Metric.ball x R).encard : ℝ≥0∞) / ENNReal.ofReal r
        ≤ (((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) + 1) / ENNReal.ofReal r :=
          ENNReal.div_le_div_right hcount _
      _ = ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) / ENNReal.ofReal r +
            1 / ENNReal.ofReal r := ENNReal.add_div
      _ ≤ sSup (densityRatios F Γ r) + 1 / ENNReal.ofReal r := by
          gcongr
          exact le_sSup hmem
  have htend : Tendsto (fun r : ℝ => 1 / ENNReal.ofReal r) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div (a := 1) ENNReal.tendsto_ofReal_atTop
      (Or.inr ENNReal.one_ne_top)
    rwa [ENNReal.div_top] at this
  calc limsup (fun r => sSup (densityRatios F (insert p Γ) r)) atTop
      ≤ limsup ((fun r => sSup (densityRatios F Γ r)) + fun r => 1 / ENNReal.ofReal r) atTop :=
        limsup_le_limsup ((eventually_gt_atTop 0).mono hle)
    _ = limsup (fun r => sSup (densityRatios F Γ r)) atTop :=
        ENNReal.limsup_add_of_right_tendsto_zero htend _

/-- Adding one point to a uniformly discrete set keeps it uniformly discrete. -/
lemma isUniformlyDiscrete_insert {S : Set ℝ} (hS : IsUniformlyDiscrete S) {p : ℝ} (hp : p ∉ S) :
    IsUniformlyDiscrete (insert p S) := by
  obtain ⟨δ, hδ, hsep⟩ := hS
  by_cases hnear : ∃ s ∈ S, |p - s| < δ / 2
  · obtain ⟨s₀, hs₀, hps₀⟩ := hnear
    have hne : p ≠ s₀ := fun h => hp (h ▸ hs₀)
    have hpos : 0 < |p - s₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have key : ∀ s ∈ S, min (δ / 2) |p - s₀| ≤ |p - s| := by
      intro s hs
      by_cases hss : s = s₀
      · rw [hss]
        exact min_le_right _ _
      · have h1 := hsep s hs s₀ hs₀ hss
        have h2 := abs_sub_le s p s₀
        rw [abs_sub_comm s p] at h2
        exact (min_le_left _ _).trans (by linarith)
    refine ⟨min (δ / 2) |p - s₀|, lt_min (by linarith) hpos, ?_⟩
    intro a ha b hb hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha]
      exact key b hb
    · rw [hb, abs_sub_comm a p]
      exact key a ha
    · exact (min_le_left _ _).trans ((by linarith : δ / 2 ≤ δ).trans (hsep a ha b hb hab))
  · simp only [not_exists, not_and, not_lt] at hnear
    refine ⟨δ / 2, by linarith, ?_⟩
    intro a ha b hb hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha]
      exact hnear b hb
    · rw [hb, abs_sub_comm a p]
      exact hnear a ha
    · exact (by linarith : δ / 2 ≤ δ).trans (hsep a ha b hb hab)

/-! ### Theorem A on the pieces of `Λ` and `M` -/

/-- Theorem A applied to the pieces of `Γ` (Remark 5.6), each with the point `p ∉ Γ` added:
a finite family of elements of `K²_{Θ_ℓ}`, holomorphic near `ℝ`, each vanishing on one piece, the
pieces covering `Γ`, and none vanishing at `p`. -/
lemma exists_factors (T : Toolbox) {α : ℝ} {ℓ : ℕ} {E : ℂ → ℂ} {φ : ℝ → ℝ}
    (hE : IsHermiteBiehler E) (hEr : ∀ x : ℝ, E x ≠ 0)
    (hcorr : ∀ F ∈ deBrangesSpace E, (fun z => F z / E z) ∈ modelSpace (thetaA α ℓ))
    (hφ : IsPhase E φ) (hdoub : IsDoubling (phaseMeasure φ))
    (hker : ∀ γ : ℝ, 0 < deBrangesNorm E (deBrangesKernel E γ))
    {Γ : Set ℝ} {p : ℝ} (hp : p ∉ Γ) (hD : upperDensity id (φ '' Γ) < ⊤)
    (hDπ : ∀ P ⊆ insert p Γ, upperDensityMeasure (phaseMeasure φ) P < ENNReal.ofReal π⁻¹) :
    ∃ (N : ℕ) (f : Fin N → ℂ → ℂ), (∀ i, f i ∈ modelSpace (thetaA α ℓ)) ∧
      (∀ i, ∀ x : ℝ, AnalyticAt ℂ (f i) x) ∧ (∀ γ ∈ Γ, ∃ i, f i γ = 0) ∧ ∀ i, f i p ≠ 0 := by
  -- the pieces `Γ ∩ φ⁻¹(Γs i)` of `Γ`, whose images `Γs i` under `φ` are uniformly discrete
  obtain ⟨-, N, Γs, hcover, -, hud⟩ := remark_5_6 hD
  have hinj : Function.Injective φ := hφ.2.1.injective
  have hPsub : ∀ i, Γs i ⊆ φ '' Γ := fun i => hcover ▸ subset_iUnion Γs i
  have himage : ∀ i, φ '' (Γ ∩ φ ⁻¹' Γs i) = Γs i := by
    intro i
    ext y
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hPsub i hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hpΓs : ∀ i, φ p ∉ Γs i := by
    intro i hpi
    obtain ⟨x, hx, hxp⟩ := hPsub i hpi
    exact hp (hinj hxp ▸ hx)
  -- Theorem A on each piece with `p` added: `g = 0` on the piece and `g(p) = 1`
  have hinterp : ∀ i : Fin N, ∃ g ∈ deBrangesSpace E, ∀ γ ∈ insert p (Γ ∩ φ ⁻¹' Γs i),
      g γ = (fun x : ℝ => if x = p then (1 : ℂ) else 0) γ := by
    intro i
    have hud' : IsUniformlyDiscrete (φ '' insert p (Γ ∩ φ ⁻¹' Γs i)) := by
      rw [image_insert_eq, himage i]
      exact isUniformlyDiscrete_insert (hud i) (hpΓs i)
    have hsub : insert p (Γ ∩ φ ⁻¹' Γs i) ⊆ insert p Γ := insert_subset_insert inter_subset_left
    refine T.interpolation E φ hE hφ hdoub _ hud' (hDπ _ hsub) (fun γ _ => hker γ) _ ?_
    refine summable_of_ne_finset_zero (s := {⟨p, mem_insert _ _⟩}) fun b hb => ?_
    have hbp : (b : ℝ) ≠ p := by
      intro h
      apply hb
      rw [Finset.mem_singleton]
      exact Subtype.ext h
    simp [hbp]
  choose g hg hgval using hinterp
  -- `f_i = g_i / E`
  refine ⟨N, fun i z => g i z / E z, fun i => hcorr _ (hg i), fun i x => ?_, ?_, fun i => ?_⟩
  · exact ((hg i).1.analyticAt x).div (hE.1.analyticAt x) (hEr x)
  · intro γ hγ
    have hmem : φ γ ∈ ⋃ i, Γs i := hcover ▸ mem_image_of_mem φ hγ
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    refine ⟨i, ?_⟩
    have hγp : γ ≠ p := fun h => hp (h ▸ hγ)
    have hval := hgval i γ (mem_insert_of_mem _ ⟨hγ, hi⟩)
    simp only [hγp, ite_false] at hval
    simp [hval]
  · have hval := hgval i p (mem_insert _ _)
    simp only [ite_true] at hval
    simp [hval, hEr p]

/-! ### Auxiliary choices -/

/-- A point `p ∉ Λ ∪ M` with `w(p) ≠ 0`. -/
lemma exists_point {Λ M : Set ℝ} (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M) {w : ℝ → ℂ}
    (hwc : Continuous w) (hw0 : w ≠ 0) : ∃ p : ℝ, w p ≠ 0 ∧ p ∉ Λ ∧ p ∉ M := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, w x₀ ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hw0 (funext h)
  have h1 : ∀ᶠ y in 𝓝[≠] x₀, w y ≠ 0 :=
    nhdsWithin_le_nhds (hwc.continuousAt.eventually_ne hx₀)
  have h2 : ∀ S : Set ℝ, IsDiscreteSet S → ∀ᶠ y in 𝓝[≠] x₀, y ∉ S := by
    intro S hS
    have h := hS x₀
    rw [accPt_iff_frequently, not_frequently] at h
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h] with y hy hyne hyS
    exact hy ⟨hyne, hyS⟩
  obtain ⟨p, hp1, hp2, hp3⟩ := (h1.and ((h2 Λ hΛ).and (h2 M hM))).exists
  exact ⟨p, hp1, hp2, hp3⟩

/-- A choice of `ℓ ≥ 1` with `(C/ℓ) D < 1/π`. -/
lemma exists_ell {Cc : ℝ} (hCc : 0 < Cc) {D : ℝ≥0∞} (hD : D < ⊤) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ENNReal.ofReal (Cc / ℓ) * D < ENNReal.ofReal π⁻¹ := by
  set d := D.toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (Cc * d * π)
  refine ⟨ℓ + 1, by omega, ?_⟩
  have hℓpos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_toReal hD.ne, ← hd, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hℓpos]
  have h1 : Cc * d * π < ((ℓ + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hπ : 0 < π := Real.pi_pos
  calc Cc * d = Cc * d * π * π⁻¹ := by field_simp
    _ < ((ℓ + 1 : ℕ) : ℝ) * π⁻¹ := by gcongr
    _ = π⁻¹ * ((ℓ + 1 : ℕ) : ℝ) := by ring

/-- A function with derivative bounded below by `κ > 0` maps `ℝ` onto `ℝ`. -/
lemma surjective_of_le_deriv {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ x, κ ≤ deriv φ x) : Function.Surjective φ := by
  have hgrow := mul_sub_le_image_sub_of_le_deriv hd h
  refine hd.continuous.surjective ?_ ?_
  · rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max 0 ((M - φ 0) / κ), fun x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : (M - φ 0) / κ ≤ x := le_trans (le_max_right _ _) hx
    have := hgrow hx0
    rw [div_le_iff₀ hκ] at hx1
    linarith
  · rw [tendsto_atBot_atBot]
    intro M
    refine ⟨min 0 ((M - φ 0) / κ), fun x hx => ?_⟩
    have hx0 : x ≤ 0 := le_trans hx (min_le_left _ _)
    have hx1 : x ≤ (M - φ 0) / κ := le_trans hx (min_le_right _ _)
    have := hgrow hx0
    rw [le_div_iff₀ hκ] at hx1
    linarith

/-- Property (P₁) makes `φ'(x) dx` doubling (Example 5.3 and Remark 5.4). -/
lemma isDoubling_of_P1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) {φ : ℝ → ℝ} (hP : PropertyP1 α ℓ c₁ C₁ φ) (hφc : Continuous (deriv φ)) :
    IsDoubling (phaseMeasure φ) := by
  have hγ : 0 < 1 / α - 1 := by
    rw [sub_pos, lt_div_iff₀ hα0]
    linarith
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hw : Continuous (fun x : ℝ => (1 + |x|) ^ (1 / α - 1)) :=
    (continuous_const.add continuous_abs).rpow_const fun x => Or.inr hγ.le
  exact remark_5_4 (c := c₁ * ℓ) (C := C₁ * ℓ) hφc hw
    (fun x => le_trans (by positivity) (hP.2 x).1) (fun x => by positivity) (by positivity)
    (fun x => hP.2 x) (example_5_3 (by linarith))

/-- The decay of `h` and `h'` from the class `ExpDecay r`. -/
lemma ExpDecay.decay_bound {r : ℝ} (hr : 0 < r) {f : ℝ → ℂ} (hf : ExpDecay r f) :
    ∃ c > 0, ∃ C : ℝ, ∀ x : ℝ,
      ‖f x‖ * Real.exp (c * |x| ^ r) ≤ C ∧ ‖deriv f x‖ * Real.exp (c * |x| ^ r) ≤ C := by
  obtain ⟨C, c, N, hC, hc, hb⟩ := hf.2 1
  obtain ⟨B, hB⟩ := one_add_abs_pow_mul_exp_le hr (half_pos hc) N
  have key : ∀ x y : ℝ, y ≤ C * (1 + |x|) ^ N * Real.exp (-(c * |x| ^ r)) →
      y * Real.exp (c / 2 * |x| ^ r) ≤ C * B := by
    intro x y hy
    have hexp : Real.exp (-(c * |x| ^ r)) * Real.exp (c / 2 * |x| ^ r) =
        Real.exp (-(c / 2 * |x| ^ r)) := by
      rw [← Real.exp_add]
      ring_nf
    calc y * Real.exp (c / 2 * |x| ^ r)
        ≤ C * (1 + |x|) ^ N * Real.exp (-(c * |x| ^ r)) * Real.exp (c / 2 * |x| ^ r) :=
          mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
      _ = C * ((1 + |x|) ^ N * Real.exp (-(c / 2 * |x| ^ r))) := by rw [mul_assoc, hexp]; ring
      _ ≤ C * B := mul_le_mul_of_nonneg_left (hB x) hC
  refine ⟨c / 2, half_pos hc, C * B, fun x => ⟨key x _ ?_, key x _ ?_⟩⟩
  · have := hb 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero] at this
  · have := hb 1 le_rfl x
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at this

end Construction

open Construction in
open scoped ContDiff in
/-- **The construction in the proof of Theorem 1.4**, assuming the cited results `T` and `G`. -/
theorem exists_double_zero_function (T : Toolbox) (G : GevreyBumps (V := ℝ)) {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hr0 : 0 < r) (hr1 : r < 1) {Λ M : Set ℝ} (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M)
    (hDΛ : upperDensity (Gfun α) Λ < ⊤) (hDM : upperDensity (Gfun α) M < ⊤) :
    ∃ h : 𝓢(ℝ, ℂ), (⇑h ≠ 0) ∧ AnalyticOnNhd ℝ (⇑h) univ ∧
      (∀ ξ : ℝ, ξ < 0 → 𝓕 (⇑h) ξ = 0) ∧
      (∀ x ∈ Λ ∪ M, h x = 0 ∧ deriv (⇑h) x = 0) ∧
      ∃ c > 0, ∃ C : ℝ, ∀ x : ℝ,
        ‖h x‖ * Real.exp (c * |x| ^ r) ≤ C ∧ ‖deriv (⇑h) x‖ * Real.exp (c * |x| ^ r) ≤ C := by
  -- the factor `w` and a point `p ∉ Λ ∪ M` with `w(p) ≠ 0`
  obtain ⟨w, hw0, hwA, hwF, hwD⟩ := exists_w G hr0 hr1
  obtain ⟨p, hpw, hpΛ, hpM⟩ := exists_point hΛ hM w.continuous hw0
  -- the choice of `ℓ` (Claim 1)
  obtain ⟨c₁, C₁, hc₁, hcC, hP1⟩ := proposition_A_1_A3 hα0 hα1
  obtain ⟨Cc, hCc, hclaim⟩ := claim_1 hα0 hα1 hc₁ hcC
  set D := max (upperDensity (Gfun α) Λ) (upperDensity (Gfun α) M) with hD
  obtain ⟨ℓ, hℓ1, hℓ⟩ := exists_ell hCc (max_lt hDΛ hDM)
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  -- the Hermite–Biehler function `E_ℓ` and its phase `φ = φ_{α,ℓ} + c`
  obtain ⟨E, hE, hEr, hΘ, hcorr⟩ :=
    T.modelSpaceCorrespondence (thetaA α ℓ) (isMeromorphicInner_thetaA hα0 hα1 ℓ)
  obtain ⟨c, hc⟩ := exists_phase_shift hα0 hα1 hE.1.continuous hEr hΘ
  set φ : ℝ → ℝ := fun x => phaseA α ℓ x + c with hφdef
  have hderiv : ∀ x, deriv φ x = deriv (phaseA α ℓ) x := fun x => deriv_add_const c
  have hP1φ : PropertyP1 α ℓ c₁ C₁ φ :=
    ⟨(hP1 ℓ hℓ1).1.add_const c, fun x => by rw [hderiv x]; exact (hP1 ℓ hℓ1).2 x⟩
  have hφlow : ∀ x, c₁ * ℓ ≤ deriv φ x := by
    intro x
    have h1 : 1 ≤ (1 + |x|) ^ (1 / α - 1) := by
      refine Real.one_le_rpow (by linarith [abs_nonneg x]) ?_
      rw [sub_nonneg, le_div_iff₀ hα0]
      linarith
    calc c₁ * ℓ = c₁ * ℓ * 1 := (mul_one _).symm
      _ ≤ c₁ * ℓ * (1 + |x|) ^ (1 / α - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ deriv φ x := (hP1φ.2 x).1
  have hφ' : ∀ x, 0 < deriv φ x := fun x => lt_of_lt_of_le (by positivity) (hφlow x)
  have hφsmooth : ContDiff ℝ ∞ φ := (proposition_A_1_smooth hα0 hα1 ℓ).2.1.add contDiff_const
  have hφmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  have hφsurj : Function.Surjective φ :=
    surjective_of_le_deriv hP1φ.1 (by positivity) hφlow
  have hphase : IsPhase E φ := ⟨hφsmooth, hφmono, hc⟩
  have hdoub : IsDoubling (phaseMeasure φ) :=
    isDoubling_of_P1 hα0 hα1 hℓ1 hc₁ hP1φ (hφsmooth.continuous_deriv (by exact_mod_cast le_top))
  have hker := deBrangesNorm_kernel_pos T hE hEr hphase hφ'
  have hcorr' : ∀ F ∈ deBrangesSpace E, (fun z => F z / E z) ∈ modelSpace (thetaA α ℓ) :=
    fun F hF => (hcorr F hF).1
  -- densities of the pieces
  have hDπ : ∀ Γ : Set ℝ, upperDensity (Gfun α) Γ ≤ D → ∀ P ⊆ insert p Γ,
      upperDensityMeasure (phaseMeasure φ) P < ENNReal.ofReal π⁻¹ := by
    intro Γ hΓ P hP
    rw [(eq_5_10 (hφsmooth.of_le (by exact_mod_cast le_top)) hφmono P).1]
    calc upperDensity φ P ≤ ENNReal.ofReal (Cc / ℓ) * upperDensity (Gfun α) P :=
          hclaim ℓ hℓ1 φ hP1φ P
      _ ≤ ENNReal.ofReal (Cc / ℓ) * D := by
          gcongr
          exact ((upperDensity_mono hP).trans (upperDensity_insert_le _ _ _)).trans hΓ
      _ < ENNReal.ofReal π⁻¹ := hℓ
  have hDid : ∀ Γ : Set ℝ, upperDensity (Gfun α) Γ < ⊤ → upperDensity id (φ '' Γ) < ⊤ := by
    intro Γ hΓ
    rw [← (eq_5_11 hφmono.injective hφsurj Γ).1]
    exact (hclaim ℓ hℓ1 φ hP1φ Γ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΓ)
  -- the factors `f_j` (Theorem A on the pieces of `Λ` and of `M`)
  obtain ⟨NΛ, fΛ, hfΛ, hfΛa, hfΛz, hfΛp⟩ := exists_factors T hE hEr hcorr' hphase hdoub hker
    hpΛ (hDid Λ hDΛ) (hDπ Λ (le_max_left _ _))
  obtain ⟨NM, fM, hfM, hfMa, hfMz, hfMp⟩ := exists_factors T hE hEr hcorr' hphase hdoub hker
    hpM (hDid M hDM) (hDπ M (le_max_right _ _))
  set FΛ : Fin NΛ → ℝ → ℂ := fun i x => fΛ i x with hFΛ
  set FM : Fin NM → ℝ → ℂ := fun i x => fM i x with hFM
  have hgΛ : ∀ i, Good r (FΛ i) := fun i => good_of_modelSpace T hα0 hα1 hr0 (hfΛ i) (hfΛa i)
  have hgM : ∀ i, Good r (FM i) := fun i => good_of_modelSpace T hα0 hα1 hr0 (hfM i) (hfMa i)
  set PΛ : ℝ → ℂ := ∏ i, FΛ i * FΛ i with hPΛ
  set PM : ℝ → ℂ := ∏ i, FM i * FM i with hPM
  have hgPΛ : Good r PΛ := Good.finset_prod _ fun i _ => (hgΛ i).mul (hgΛ i)
  have hgPM : Good r PM := Good.finset_prod _ fun i _ => (hgM i).mul (hgM i)
  have hQ : Good r (PΛ * PM) := hgPΛ.mul hgPM
  -- `h = w ∏ f_j²`
  have hhD : ExpDecay r (fun x => w x * (PΛ * PM) x) := hwD.mul_polyBound hQ.poly
  have hhF : ∀ ξ : ℝ, ξ < 1 → 𝓕 (fun x => w x * (PΛ * PM) x) ξ = 0 := hQ.fourier _ hwD hwF
  obtain ⟨h, hh⟩ := hhD.exists_schwartz hr0
  have hhfun : ⇑h = ⇑w * (PΛ * PM) := hh
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · -- `h(p) ≠ 0`
    intro h0
    have hp0 := congrFun h0 p
    rw [hhfun] at hp0
    simp only [Pi.mul_apply, Pi.zero_apply, hPΛ, hPM, Finset.prod_apply] at hp0
    rcases mul_eq_zero.mp hp0 with h1 | h1
    · exact hpw h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h2
      exact hfΛp i (mul_self_eq_zero.mp hi)
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h2
      exact hfMp i (mul_self_eq_zero.mp hi)
  · rw [hhfun]
    exact fun x _ => (hwA x trivial).mul (hQ.analytic x trivial)
  · intro ξ hξ
    rw [hh]
    exact hhF ξ (by linarith)
  · intro x hx
    have hdw : DifferentiableAt ℝ (⇑w) x := w.differentiableAt
    have hdΛ : ∀ i, DifferentiableAt ℝ (FΛ i) x :=
      fun i => ((hgΛ i).analytic x trivial).differentiableAt
    have hdM : ∀ i, DifferentiableAt ℝ (FM i) x :=
      fun i => ((hgM i).analytic x trivial).differentiableAt
    have hdz : DoubleZero (⇑w * (PΛ * PM)) x := by
      refine DoubleZero.mul_left ?_ hdw
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := hfΛz x hx
        refine DoubleZero.mul_right ?_ (hgPM.analytic x trivial).differentiableAt
        exact DoubleZero.finset_prod (Finset.mem_univ i) (doubleZero_mul_self hi (hdΛ i))
          fun j _ => (hdΛ j).mul (hdΛ j)
      · obtain ⟨i, hi⟩ := hfMz x hx
        refine DoubleZero.mul_left ?_ (hgPΛ.analytic x trivial).differentiableAt
        exact DoubleZero.finset_prod (Finset.mem_univ i) (doubleZero_mul_self hi (hdM i))
          fun j _ => (hdM j).mul (hdM j)
    rw [← hhfun] at hdz
    exact ⟨hdz.1, hdz.2.deriv⟩
  · rw [hhfun]
    exact hhD.decay_bound hr0

end DeBranges

end FLUP
