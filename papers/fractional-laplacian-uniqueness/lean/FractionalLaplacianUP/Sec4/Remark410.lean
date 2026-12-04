import FractionalLaplacianUP.Sec4.PhiPsi
import FractionalLaplacianUP.Sec3.TheoremUP

/-!
# Section 4.4: Remark 4.10 (sharpness of `0 < p, q < 1` for nontriviality of `𝒮_s^{p,q}`)

If `p ≥ 1`, `f` decays exponentially and the proof of Theorem 1.1 (i) gives `f = 0`; if `q ≥ 1`,
`(-Δ)^s f` decays exponentially, so `|ξ|^{2s} f̂` is analytic along lines while `f̂` is smooth, and
Lemma 3.5 again forces `f = 0`.  Conversely the `φ` of Proposition 4.2 is a nonzero element.

Formal route for `q ≥ 1`: with `g = (-Δ)^s f ∈ 𝒮`, one has `ĝ = |ξ|^{2s} f̂`, so the symbol
`|ξ|^{2(1-s)} ĝ = |ξ|^2 f̂` of order `1 - s ∈ (0, 1)` is `C^∞`; the core step of Theorem 1.1
(`TheoremUP.fourier_smul_eq_zero`, i.e. analyticity along lines, Lemma 3.5 and analytic
continuation) applied to `g` with exponent `1 - s` gives `ĝ ≡ 0`, hence `f̂ = 0` off the origin.
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

namespace Remark410

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `(-Δ)^s 0 = 0`. -/
lemma fracLap_zero (s : ℝ) : fracLap s (0 : V → ℂ) = 0 := by
  simpa using fracLap_smul (0 : ℂ) (0 : 𝓢(V, ℂ)) s

lemma zero_mem_GSspace (s p q : ℝ) : (0 : V → ℂ) ∈ GSspace s p q := by
  refine ⟨⟨0, rfl⟩, ?_, 1, one_pos, 0, fun x => ?_⟩
  · rw [fracLap_zero]; exact ⟨0, rfl⟩
  · rw [fracLap_zero]; simp

/-- For `p ≥ 1`, a bound `a e^{c t^p} ≤ C` gives the exponential bound `a ≤ C e^c e^{-c t}`. -/
lemma le_exp_neg_of_mul_exp_rpow_le {a c C t p : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (ht : 0 ≤ t)
    (hp : 1 ≤ p) (h : a * Real.exp (c * t ^ p) ≤ C) :
    a ≤ C * Real.exp c * Real.exp (-(c * t)) := by
  have h1 : a ≤ C * Real.exp (-(c * t ^ p)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h
  have hC : 0 ≤ C := (mul_nonneg ha (Real.exp_pos _).le).trans h
  -- `t - 1 ≤ t^p`
  have h2 : t - 1 ≤ t ^ p := by
    rcases le_total t 1 with h' | h'
    · linarith [Real.rpow_nonneg ht p]
    · have h'' := Real.rpow_le_rpow_of_exponent_le h' hp
      rw [Real.rpow_one] at h''
      linarith
  calc a ≤ C * Real.exp (-(c * t ^ p)) := h1
    _ ≤ C * Real.exp (c + -(c * t)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
    _ = C * Real.exp c * Real.exp (-(c * t)) := by rw [Real.exp_add]; ring

/-- For `0 ≤ p ≤ γ`, a bound `a e^{c t^γ} ≤ C` gives `a e^{c t^p} ≤ C e^c`. -/
lemma mul_exp_rpow_le_of_le {a c C t p γ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hpγ : p ≤ γ) (h : a * Real.exp (c * t ^ γ) ≤ C) :
    a * Real.exp (c * t ^ p) ≤ C * Real.exp c := by
  -- `t^p ≤ 1 + t^γ`
  have h1 : t ^ p ≤ 1 + t ^ γ := by
    rcases le_total t 1 with h' | h'
    · linarith [Real.rpow_le_one ht h' hp, Real.rpow_nonneg ht γ]
    · linarith [Real.rpow_le_rpow_of_exponent_le h' hpγ]
  calc a * Real.exp (c * t ^ p) ≤ a * Real.exp (c + c * t ^ γ) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
    _ = a * Real.exp (c * t ^ γ) * Real.exp c := by rw [Real.exp_add]; ring
    _ ≤ C * Real.exp c := by gcongr

/-- A bound `a ≤ C e^{-b}` gives `a e^b ≤ C`. -/
lemma mul_exp_le_of_le_exp_neg {a b C : ℝ} (h : a ≤ C * Real.exp (-b)) : a * Real.exp b ≤ C := by
  calc a * Real.exp b ≤ C * Real.exp (-b) * Real.exp b :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = C := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Case `q ≥ 1` of Remark 4.10: if `(-Δ)^s f ∈ 𝒮` decays exponentially, then `f = 0`. -/
lemma eq_zero_of_fracLap_exp_decay [Nontrivial V] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (F G : 𝓢(V, ℂ)) (hG : (⇑G : V → ℂ) = fracLap s F) {a C : ℝ} (ha : 0 < a)
    (hdec : ∀ x : V, ‖G x‖ ≤ C * Real.exp (-(a * ‖x‖))) :
    (⇑F : V → ℂ) = 0 := by
  have hint : Integrable (fracLap s F) := hG ▸ G.integrable
  -- `ĝ = |ξ|^{2s} f̂`
  have hFG : 𝓕 (⇑G) = fracSymbol s F := by
    rw [hG]
    exact fourier_fracLap F hs0.le hint
  have hFsm : ContDiff ℝ ∞ (𝓕 (⇑F)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 F).smooth ⊤
  -- the symbol of order `1 - s` of `g` is `|ξ|^2 f̂`, which is smooth
  have hsym : ContDiff ℝ ∞ (fracSymbol (1 - s) G) := by
    have heq : fracSymbol (1 - s) G = fun ξ => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (⇑F) ξ := by
      funext ξ
      have h2 : 2 * (1 - s) + 2 * s = (2 : ℝ) := by ring
      have hpow : ‖ξ‖ ^ (2 * (1 - s)) * ‖ξ‖ ^ (2 * s) = ‖ξ‖ ^ 2 := by
        rw [← Real.rpow_add' (norm_nonneg _) (by rw [h2]; norm_num), h2, Real.rpow_two]
      simp only [fracSymbol, hFG]
      rw [← mul_assoc, ← Complex.ofReal_mul, hpow]
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)).mul hFsm
  -- `f̂ = 0` off the origin
  have hFz : ∀ ξ : V, ξ ≠ 0 → 𝓕 (⇑F) ξ = 0 := by
    intro ξ hξ
    have h1 := TheoremUP.fourier_smul_eq_zero (s := 1 - s) (by linarith) (by linarith) G ha hdec
      hsym hξ 1
    rw [one_smul, hFG] at h1
    simp only [fracSymbol, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (Real.rpow_pos_of_pos (norm_pos_iff.2 hξ) _).ne'
    · exact h1
  -- and at the origin by continuity
  have hF0 : 𝓕 (⇑F) = 0 :=
    Continuous.ext_on (dense_compl_singleton 0) hFsm.continuous continuous_const
      (fun ξ hξ => hFz ξ hξ)
  exact schwartz_eq_zero_of_fourier_eq_zero F (fun ξ => by rw [hF0]; rfl)

end Remark410

/-- **Remark 4.10** (`rem:GS-nonempt`), first half. For `0 < s < 1`, if `p ≥ 1` or `q ≥ 1`
(with `p, q > 0`), then `𝒮_s^{p,q}(ℝ^d) = {0}`. -/
theorem remark_4_10_trivial {d : ℕ} (hd : 1 ≤ d) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 0 < p) (hq : 0 < q) (h : 1 ≤ p ∨ 1 ≤ q) :
    GSspace (V := EuclideanSpace ℝ (Fin d)) s p q = {0} := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 (Remark410.zero_mem_GSspace s p q))
  rintro _ ⟨⟨F, rfl⟩, ⟨G, hG⟩, c, hc, C, hC⟩
  have hG' : (⇑G : EuclideanSpace ℝ (Fin d) → ℂ) = fracLap s F := hG
  rw [Set.mem_singleton_iff]
  rcases h with hp1 | hq1
  · -- `p ≥ 1`: `f` decays exponentially and `𝓕((-Δ)^s f)` is smooth (Theorem 1.1 (i))
    have hdec : ∀ x, ‖F x‖ ≤ C * Real.exp c * Real.exp (-(c * ‖x‖)) := fun x =>
      Remark410.le_exp_neg_of_mul_exp_rpow_le (norm_nonneg _) hc (norm_nonneg x) hp1 (hC x).1
    have hint : Integrable (fracLap s F) := hG' ▸ G.integrable
    have hsmooth : ContDiff ℝ ∞ (𝓕 (fracLap s F)) := by
      rw [← hG', ← SchwartzMap.fourier_coe]
      exact (𝓕 G).smooth ⊤
    exact eq_zero_of_exp_decay_of_smooth hs0 hs1 F hc hdec hint hsmooth
  · -- `q ≥ 1`: `(-Δ)^s f` decays exponentially
    have hdec : ∀ x, ‖G x‖ ≤ C * Real.exp c * Real.exp (-(c * ‖x‖)) := fun x => by
      rw [hG']
      exact Remark410.le_exp_neg_of_mul_exp_rpow_le (norm_nonneg _) hc (norm_nonneg x) hq1
        (hC x).2
    exact Remark410.eq_zero_of_fracLap_exp_decay hs0 hs1 F G hG' hc hdec

/-- **Remark 4.10** (`rem:GS-nonempt`), second half, assuming the existence of compactly supported
Gevrey functions `G` (§4.1, cited). For `0 < s < 1` and `0 < p, q < 1`, with
`γ = max{p, q}`: `𝒮_s^{γ,γ} ⊆ 𝒮_s^{p,q}` and `𝒮_s^{γ,γ}(ℝ^d)` contains a nonzero function (the `φ`
of Proposition 4.2). -/
theorem remark_4_10_nontrivial {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d)))
    (hd : 1 ≤ d) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    GSspace (V := EuclideanSpace ℝ (Fin d)) s (max p q) (max p q) ⊆ GSspace s p q ∧
    ∃ f ∈ GSspace (V := EuclideanSpace ℝ (Fin d)) s (max p q) (max p q), f ≠ 0 := by
  have hγ0 : 0 < max p q := lt_max_of_lt_left hp0
  have hγ1 : max p q < 1 := max_lt hp1 hq1
  refine ⟨?_, ?_⟩
  · -- monotonicity in `p, q`
    rintro f ⟨hf, hLf, c, hc, C, hC⟩
    refine ⟨hf, hLf, c, hc, C * Real.exp c, fun x => ⟨?_, ?_⟩⟩
    · exact Remark410.mul_exp_rpow_le_of_le (norm_nonneg _) hc (norm_nonneg x) hp0.le
        (le_max_left p q) (hC x).1
    · exact Remark410.mul_exp_rpow_le_of_le (norm_nonneg _) hc (norm_nonneg x) hq0.le
        (le_max_right p q) (hC x).2
  · -- the `φ` of Proposition 4.2 with `δ = γ`
    obtain ⟨φ, ψ, ⟨K, -, hKU, hφK, -⟩, hφ0, -, -, -, hdec⟩ := proposition_4_2 G hd hs0 hγ0 hγ1
    obtain ⟨C, c, -, hc, hb⟩ := hdec 0
    have hb' : ∀ x, ‖φ x‖ + ‖fracLap s φ x‖ ≤ C * Real.exp (-(c * ‖x‖ ^ max p q)) := by
      intro x
      have h := hb x
      simp only [norm_iteratedFDeriv_zero] at h
      linarith [norm_nonneg (ψ x), norm_nonneg (fracLap s ψ x)]
    refine ⟨φ, ⟨⟨φ, rfl⟩, ?_, c, hc, C, fun x => ⟨?_, ?_⟩⟩, ?_⟩
    · -- `φ̂` vanishes on the unit ball, so `(-Δ)^s φ` is Schwartz
      refine fracLap_mem_schwartz_of_fourier_vanishing φ hs0.le one_pos fun ξ hξ => ?_
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have := (hKU (hφK hmem)).1
      linarith
    · exact Remark410.mul_exp_le_of_le_exp_neg
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb' x))
    · exact Remark410.mul_exp_le_of_le_exp_neg
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb' x))
    · intro h
      have h0 := congr_fun h 0
      simp [hφ0] at h0

end FLUP
