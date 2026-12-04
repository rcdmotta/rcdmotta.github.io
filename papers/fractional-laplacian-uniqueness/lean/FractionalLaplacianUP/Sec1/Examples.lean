import FractionalLaplacianUP.Sec1.ModelSets
import FractionalLaplacianUP.Sec3.TheoremUP
import FractionalLaplacianUP.Sec4.TheoremNUP

/-!
# Section 1.2: concrete pairs and the logarithmic threshold

* After Theorem 1.1: `Λ = Λ^d_1(c₁)` (logarithmic lattice) and `M = Λ^d_β(c₂)` (`β > 1`) form a
  uniqueness pair; in `d = 1`, `{±c log n}` and `{±n^α}` (`0 < α < 1`) do.
* After Theorem 1.2: for `α, β > 1`, `Λ^d_α(c₁)` and `Λ^d_β(c₂)` have positive lower densities
  `D^-_{Φ_{α,c₁}}`, `D^-_{Φ_{β,c₂}}` (both equal to `1` by (1.7)) and still form a non-uniqueness
  pair (with an infinite-dimensional solution space in every `𝒮_s^{p,q}`, `0 < p, q < 1`): the
  exponent `1` of the logarithm on the `Λ` side of Theorem 1.1 (i) cannot be replaced by any
  `α > 1` when the exponent on the `M` side is also `> 1`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

/-- The set `{±c log n : n ∈ ℕ}` (with `ℕ = {1, 2, …}`). -/
def logSet (c : ℝ) : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ (x = c * Real.log n ∨ x = -(c * Real.log n))}

/-- The set `{±n^α : n ∈ ℕ}` (with `ℕ = {1, 2, …}`). -/
def powerSet (α : ℝ) : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ (x = (n : ℝ) ^ α ∨ x = -((n : ℝ) ^ α))}

namespace Examples

/-- `Φ_{1,c}(±c log n) = ±n` for `n ≥ 2`. -/
lemma Phi_one_mul_log {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    Phi 1 c (c * Real.log n) = n ∧ Phi 1 c (-(c * Real.log n)) = -n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < c * Real.log n := mul_pos hc (Real.log_pos hn1)
  have hexp : Real.exp ((c * Real.log n / c) ^ (1 / (1 : ℝ))) = n := by
    rw [div_one, Real.rpow_one, mul_div_cancel_left₀ _ hc.ne', Real.exp_log (by linarith)]
  constructor
  · rw [Phi, ite_eq_right hpos.ne', Real.norm_eq_abs, abs_of_pos hpos, hexp, smul_eq_mul,
      div_mul_cancel₀ _ hpos.ne']
  · rw [Phi, ite_eq_right (neg_ne_zero.2 hpos.ne'), Real.norm_eq_abs, abs_neg, abs_of_pos hpos,
      hexp, smul_eq_mul, mul_neg, div_mul_cancel₀ _ hpos.ne']

/-- `G_α(±n^α) = ±n` for `n ≥ 1`. -/
lemma Gfun_rpow {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    Gfun α ((n : ℝ) ^ α) = n ∧ Gfun α (-((n : ℝ) ^ α)) = -n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  have hinv : ((n : ℝ) ^ α) ^ (1 / α) = n := by
    rw [one_div, Real.rpow_rpow_inv hn0.le hα.ne']
  constructor
  · rw [Gfun, Real.sign_of_pos hpos, abs_of_pos hpos, hinv, one_mul]
  · rw [Gfun, Real.sign_of_neg (neg_lt_zero.2 hpos), abs_neg, abs_of_pos hpos, hinv, neg_one_mul]

/-- `Φ_{α,c}` is injective on `ℝ` (`Ψ_{α,c}` is a left inverse off `0`, and `|Φ_{α,c}| > 1`
there). -/
lemma Phi_injective {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Function.Injective (Phi α c : ℝ → ℝ) := by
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

/-- The integers meet every closed ball of `ℝ` in a finite set. -/
lemma int_inter_closedBall_finite (R : ℝ) :
    (Set.range (Int.cast : ℤ → ℝ) ∩ Metric.closedBall 0 R).Finite := by
  refine ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).image (Int.cast : ℤ → ℝ)).subset ?_
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hk
  have h1 := Int.le_ceil R
  refine ⟨k, ⟨?_, ?_⟩, rfl⟩
  · have : (-(⌈R⌉ : ℝ)) ≤ k := by linarith [hk.1]
    exact_mod_cast this
  · have : (k : ℝ) ≤ ⌈R⌉ := by linarith [hk.2]
    exact_mod_cast this

/-- `{±c log n}` is discrete: `Φ_{1,c}` is injective and maps it into `ℤ`. -/
lemma isDiscreteSet_logSet {c : ℝ} (hc : 0 < c) : IsDiscreteSet (logSet c) := by
  refine TheoremUP.isDiscreteSet_of_injOn (F := Phi 1 c) (S := Set.range (Int.cast : ℤ → ℝ))
    (Phi_injective one_pos hc).injOn ?_ int_inter_closedBall_finite
    (fun R => ⟨_, fun y hy => TheoremUP.norm_Phi_le one_pos hc y hy⟩)
  rintro _ ⟨x, ⟨n, hn, hx⟩, rfl⟩
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hx0 : x = 0 := by rcases hx with rfl | rfl <;> simp
    exact ⟨0, by rw [hx0, Phi_zero, Int.cast_zero]⟩
  · rcases hx with rfl | rfl
    · exact ⟨n, by rw [(Phi_one_mul_log hc hn2).1, Int.cast_natCast]⟩
    · exact ⟨-n, by rw [(Phi_one_mul_log hc hn2).2, Int.cast_neg, Int.cast_natCast]⟩

/-- `|G_α(y)| ≤ |y|^{1/α}`. -/
lemma abs_Gfun_le (α y : ℝ) : |Gfun α y| ≤ |y| ^ (1 / α) := by
  have h0 : 0 ≤ |y| ^ (1 / α) := Real.rpow_nonneg (abs_nonneg y) _
  rw [Gfun, abs_mul, abs_of_nonneg h0]
  rcases Real.sign_apply_eq y with h | h | h <;> rw [h]
  · rw [abs_neg, abs_one, one_mul]
  · rw [abs_zero, zero_mul]
    exact h0
  · rw [abs_one, one_mul]

/-- `{±n^α}` is discrete: `G_α` is injective on it and maps it into `ℤ`. -/
lemma isDiscreteSet_powerSet {α : ℝ} (hα : 0 < α) : IsDiscreteSet (powerSet α) := by
  refine TheoremUP.isDiscreteSet_of_injOn (F := Gfun α) (S := Set.range (Int.cast : ℤ → ℝ))
    ?_ ?_ int_inter_closedBall_finite ?_
  · rintro x ⟨n, hn, hx⟩ y ⟨m, hm, hy⟩ hxy
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [(Gfun_rpow hα hn).1, (Gfun_rpow hα hm).1] at hxy
      rw [hxy]
    · rw [(Gfun_rpow hα hn).1, (Gfun_rpow hα hm).2] at hxy
      linarith
    · rw [(Gfun_rpow hα hn).2, (Gfun_rpow hα hm).1] at hxy
      linarith
    · rw [(Gfun_rpow hα hn).2, (Gfun_rpow hα hm).2, neg_inj] at hxy
      rw [hxy]
  · rintro _ ⟨x, ⟨n, hn, hx⟩, rfl⟩
    rcases hx with rfl | rfl
    · exact ⟨n, by rw [(Gfun_rpow hα hn).1, Int.cast_natCast]⟩
    · exact ⟨-n, by rw [(Gfun_rpow hα hn).2, Int.cast_neg, Int.cast_natCast]⟩
  · intro R
    refine ⟨|R| ^ (1 / α), fun y hy => ?_⟩
    rw [Real.norm_eq_abs] at hy ⊢
    exact (abs_Gfun_le α y).trans
      (Real.rpow_le_rpow (abs_nonneg y) (hy.trans (le_abs_self R)) (by positivity))

/-- On `ℝ`: if `F(Γ)` contains `±n` for every integer `n ≥ 2`, then `D^-_F(Γ) ≥ 1/2 > 0`
(an open interval of length `r` contains at least `r - 1` integers, at most `3` of them in
`[-1, 1]`). -/
lemma lowerDensity_pos_of_nat {F : ℝ → ℝ} {Γ : Set ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ∈ F '' Γ ∧ (-(n : ℝ)) ∈ F '' Γ) : 0 < lowerDensity F Γ := by
  have hint : ∀ k : ℤ, k ∉ Finset.Icc (-1 : ℤ) 1 → (k : ℝ) ∈ F '' Γ := by
    intro k hk
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · have h1 : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h3 : (k : ℝ) = -(((-k).toNat : ℕ) : ℝ) := by
        rw [← Int.cast_natCast, h1, Int.cast_neg, neg_neg]
      rw [h3]
      exact (h _ (by omega)).2
    · have h1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have h3 : (k : ℝ) = ((k.toNat : ℕ) : ℝ) := by
        rw [← Int.cast_natCast, h1]
      rw [h3]
      exact (h _ (by omega)).1
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.2 (by norm_num)
  refine hδ.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  rw [eventually_atTop]
  refine ⟨8, fun r hr => le_sInf ?_⟩
  rintro q ⟨x, R, hR, -, hvol, rfl⟩
  have hr0 : 0 ≤ r := by linarith
  have h2R : 2 * R = r := by
    rw [Real.volume_ball] at hvol
    exact (ENNReal.ofReal_eq_ofReal_iff (by linarith) hr0).1 hvol
  set S : Finset ℤ := Finset.Ioo ⌊x - R⌋ ⌈x + R⌉ \ Finset.Icc (-1) 1 with hS
  have hScard : r - 4 ≤ (S.card : ℝ) := by
    have h1 := Finset.le_card_sdiff (Finset.Icc (-1 : ℤ) 1) (Finset.Ioo ⌊x - R⌋ ⌈x + R⌉)
    rw [Int.card_Ioo, Int.card_Icc] at h1
    have h2 : (⌈x + R⌉ - ⌊x - R⌋ - 1 : ℤ) ≤ ((⌈x + R⌉ - ⌊x - R⌋ - 1).toNat : ℤ) :=
      Int.self_le_toNat _
    have h3 : (⌈x + R⌉ - ⌊x - R⌋ - 1).toNat ≤ S.card + 3 := by
      rw [← hS] at h1
      norm_num at h1
      omega
    have h4 : (((⌈x + R⌉ - ⌊x - R⌋ - 1 : ℤ)) : ℝ) ≤ (S.card : ℝ) + 3 := by
      have h5 : (⌈x + R⌉ - ⌊x - R⌋ - 1 : ℤ) ≤ (S.card : ℤ) + 3 := by omega
      exact_mod_cast h5
    push_cast at h4
    have h6 := Int.le_ceil (x + R)
    have h7 := Int.floor_le (x - R)
    linarith
  have hsub : (Int.cast '' (S : Set ℤ) : Set ℝ) ⊆ F '' Γ ∩ Metric.ball x R := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, hS, Finset.mem_sdiff, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil] at hk
    refine ⟨hint k hk.2, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hk.1.1, hk.1.2]
  have hcount : ((S.card : ℕ∞) : ℝ≥0∞) ≤ ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) := by
    rw [ENat.toENNReal_le, ← Set.encard_coe_eq_coe_finsetCard,
      ← (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ)).encard_image]
    exact Set.encard_le_encard hsub
  have hvol0 : volume (Metric.ball x R) ≠ 0 := (Metric.measure_ball_pos volume x hR).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hvol0) (Or.inl measure_ball_lt_top.ne), hvol,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine le_trans ?_ hcount
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Examples

/-- After Theorem 1.1, first example: `(Λ^d_1(c₁), Λ^d_β(c₂))`, `β > 1`, is a `UP_s` for
`𝒮(ℝ^d)`. -/
theorem example_thm_1_1_lattice {d : ℕ} (hd : 1 ≤ d) {s β c₁ c₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hβ : 1 < β) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin d))) (fracLap s)
      (LambdaSet d 1 c₁) (LambdaSet d β c₂) := by
  have hβ0 : 0 < β := by linarith
  refine theorem_1_1_i hd (α := β⁻¹) (inv_pos.2 hβ0) (inv_lt_one_of_one_lt₀ hβ) hs0 hs1
    (isDiscreteSet_LambdaSet d one_pos hc₁) (isDiscreteSet_LambdaSet d hβ0 hc₂)
    ⟨c₁, c₂, hc₁, hc₂, ?_, ?_⟩
  · rw [(eq_1_7_Phi hd one_pos hc₁).1]
    exact one_pos
  · rw [inv_inv, (eq_1_7_Phi hd hβ0 hc₂).1]
    exact one_pos

/-- After Theorem 1.1, second example: `({±c log n}, {±n^α})`, `0 < α < 1`, is a `UP_s` for
`𝒮(ℝ)`. -/
theorem example_thm_1_1_line {s α c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α)
    (hα1 : α < 1) (hc : 0 < c) :
    IsUniquenessPair (schwartzClass ℝ) (fracLap s) (logSet c) (powerSet α) := by
  refine theorem_1_1_ii hα0 hα1 hs0 hs1 (Examples.isDiscreteSet_logSet hc)
    (Examples.isDiscreteSet_powerSet hα0) ⟨c, hc, ?_, ?_⟩
  · refine Examples.lowerDensity_pos_of_nat fun n hn => ?_
    have hn1 : 1 ≤ n := by omega
    exact ⟨⟨c * Real.log n, ⟨n, hn1, Or.inl rfl⟩, (Examples.Phi_one_mul_log hc hn).1⟩,
      ⟨-(c * Real.log n), ⟨n, hn1, Or.inr rfl⟩, (Examples.Phi_one_mul_log hc hn).2⟩⟩
  · refine Examples.lowerDensity_pos_of_nat fun n hn => ?_
    have hn1 : 1 ≤ n := by omega
    exact ⟨⟨(n : ℝ) ^ α, ⟨n, hn1, Or.inl rfl⟩, (Examples.Gfun_rpow hα0 hn1).1⟩,
      ⟨-((n : ℝ) ^ α), ⟨n, hn1, Or.inr rfl⟩, (Examples.Gfun_rpow hα0 hn1).2⟩⟩

/-- After Theorem 1.2 (logarithmic threshold), assuming the existence of compactly supported
Gevrey functions `G` (§4.1, cited): for `α, β > 1`, `c₁, c₂, s > 0` and `0 < p, q < 1`,
both sets have positive lower density at their own scale, yet the solution space in
`𝒮_s^{p,q}(ℝ^d)` contains an infinite linearly independent family; in particular there is a
nonzero Schwartz `f` vanishing on `Λ^d_α(c₁)` with `(-Δ)^s f` vanishing on `Λ^d_β(c₂)`. -/
theorem log_threshold {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {α β c₁ c₂ s p q : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hs : 0 < s) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    0 < lowerDensity (Phi α c₁) (LambdaSet d α c₁) ∧
    0 < lowerDensity (Phi β c₂) (LambdaSet d β c₂) ∧
    (∃ f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ, LinearIndependent ℂ f ∧
      ∀ j, f j ∈ zeroSet (GSspace s p q) s (LambdaSet d α c₁) (LambdaSet d β c₂)) ∧
    IsNonUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin d))) (fracLap s)
      (LambdaSet d α c₁) (LambdaSet d β c₂) := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hm1 : 1 < min α β := lt_min hα hβ
  have hm0 : 0 < min α β := by linarith
  have hρ0 : 0 < 1 / min α β := by positivity
  have hρ1 : 1 / min α β < 1 := by
    rw [div_lt_one hm0]
    exact hm1
  have hΛ : IsRhoSeparated (1 / min α β) (LambdaSet d α c₁) :=
    IsRhoSeparated.mono (by positivity) (one_div_le_one_div_of_le hm0 (min_le_left α β))
      (isRhoSeparated_LambdaSet hd hα hc₁)
  have hM : IsRhoSeparated (1 / min α β) (LambdaSet d β c₂) :=
    IsRhoSeparated.mono (by positivity) (one_div_le_one_div_of_le hm0 (min_le_right α β))
      (isRhoSeparated_LambdaSet hd hβ hc₂)
  obtain ⟨-, hfam, hnup⟩ := theorem_1_2 G hd hρ0 hρ1 hs hp0 hp1 hq0 hq1 hΛ hM
  refine ⟨?_, ?_, hfam, fun hup => hnup fun f hf hfΛ hfM => hup f hf.1 hfΛ hfM⟩
  · rw [(eq_1_7_Phi hd hα0 hc₁).1]
    exact one_pos
  · rw [(eq_1_7_Phi hd hβ0 hc₂).1]
    exact one_pos

end FLUP
