import FractionalLaplacianUP.Fourier.Basic

/-!
# Fourier multipliers vanishing near the origin

If `𝓕 f` vanishes near `0`, then `(-Δ)^s f` is again a Schwartz function (used for the
constructions of Sections 4 and 5, whose Fourier supports avoid the origin).

The proof writes `(-Δ)^s f = 𝓕⁻(m · 𝓕 f)` with the smooth multiplier `m = (‖ξ‖² + ρ(ξ))^s`, where
`ρ` is a bump function equal to `1` near the origin and vanishing for `‖ξ‖ ≥ ε`; `m` has temperate
growth and agrees with `‖ξ‖^{2s}` wherever `𝓕 f` can be nonzero.
-/

open MeasureTheory Filter Topology Set Complex Real
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-- `y ↦ y ^ r` has polynomially bounded derivatives on `(δ, ∞)` for `δ > 0`, so composing it with a
function of temperate growth that stays above `δ` gives a function of temperate growth. -/
theorem hasTemperateGrowth_rpow_of_forall_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → ℝ} (hq : q.HasTemperateGrowth) {δ : ℝ} (hδ : 0 < δ) (hqδ : ∀ x, δ < q x) (r : ℝ) :
    (fun x => q x ^ r).HasTemperateGrowth := by
  set t := {y : ℝ | δ < y}
  have ht : Set.range q ⊆ t := by
    rintro - ⟨y, rfl⟩
    exact hqδ y
  have hdiff : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ r) t :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦ (lt_trans hδ hx).ne'
  have hunique : UniqueDiffOn ℝ t := (isOpen_lt' δ).uniqueDiffOn
  refine Function.HasTemperateGrowth.comp' (g := fun x : ℝ ↦ x ^ r) ht hunique hdiff ?_ hq
  intro N
  obtain ⟨k, hk⟩ := exists_nat_ge r
  refine ⟨k, ∑ j ∈ Finset.range (N + 1),
    ‖Polynomial.eval r (descPochhammer ℝ j)‖ * (1 + δ ^ (r - j)), by positivity, ?_⟩
  intro n hn x hx
  have hx' : δ < x := hx
  have hx0 : 0 < x := hδ.trans hx'
  have hcd : ContDiffAt ℝ n (fun x : ℝ ↦ x ^ r) x :=
    Real.contDiffAt_rpow_const (Or.inl hx0.ne')
  -- the `n`-th derivative of `x ^ r` is `r (r - 1) ⋯ (r - n + 1) x ^ (r - n)`
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv hunique hcd hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul]
  have hbd : ‖x ^ (r - n)‖ ≤ (1 + δ ^ (r - n)) * (1 + ‖x‖) ^ k := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by simp)
    have hδr : 0 ≤ δ ^ (r - n) := Real.rpow_nonneg hδ.le _
    rcases le_or_gt 0 (r - n) with h | h
    · calc x ^ (r - n) ≤ (1 + ‖x‖) ^ (r - n) := by
            apply Real.rpow_le_rpow hx0.le _ h
            rw [Real.norm_of_nonneg hx0.le]
            linarith
        _ ≤ (1 + ‖x‖) ^ (k : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by simp)
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
        _ = (1 + ‖x‖) ^ k := Real.rpow_natCast _ _
        _ ≤ (1 + δ ^ (r - n)) * (1 + ‖x‖) ^ k := by nlinarith
    · calc x ^ (r - n) ≤ δ ^ (r - n) := Real.rpow_le_rpow_of_nonpos hδ hx'.le h.le
        _ ≤ (1 + δ ^ (r - n)) * (1 + ‖x‖) ^ k := by nlinarith
  calc ‖Polynomial.eval r (descPochhammer ℝ n)‖ * ‖x ^ (r - n)‖
      ≤ ‖Polynomial.eval r (descPochhammer ℝ n)‖ * ((1 + δ ^ (r - n)) * (1 + ‖x‖) ^ k) := by
        gcongr
    _ = (‖Polynomial.eval r (descPochhammer ℝ n)‖ * (1 + δ ^ (r - n))) * (1 + ‖x‖) ^ k := by
        ring
    _ ≤ (∑ j ∈ Finset.range (N + 1),
          ‖Polynomial.eval r (descPochhammer ℝ j)‖ * (1 + δ ^ (r - j))) * (1 + ‖x‖) ^ k := by
        gcongr
        have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hn)
        exact Finset.single_le_sum (f := fun j : ℕ =>
          ‖Polynomial.eval r (descPochhammer ℝ j)‖ * (1 + δ ^ (r - j)))
          (fun j _ => mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one
            (Real.rpow_nonneg hδ.le _))) hmem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- If `𝓕 f` vanishes near the origin, then `(-Δ)^s f` is again a Schwartz function. -/
theorem fracLap_mem_schwartz_of_fourier_vanishing (f : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) {ε : ℝ}
    (hε : 0 < ε) (hvan : ∀ ξ : V, ‖ξ‖ < ε → 𝓕 (⇑f) ξ = 0) :
    fracLap s f ∈ schwartzClass V := by
  -- a smooth bump `ρ`, equal to `1` on `‖ξ‖ ≤ ε / 2` and vanishing for `‖ξ‖ ≥ ε`
  let ρ : ContDiffBump (0 : V) := ⟨ε / 2, ε, by linarith, by linarith⟩
  set q : V → ℝ := fun ξ => ‖ξ‖ ^ 2 + ρ ξ with hq_def
  have hq : q.HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq V).add
      (ρ.hasCompactSupport.hasTemperateGrowth (ρ.contDiff (n := ⊤)))
  -- `q` stays away from `0`
  set δ : ℝ := min 1 ((ε / 2) ^ 2) / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  have hqδ : ∀ ξ, δ < q ξ := by
    intro ξ
    have hmin : min 1 ((ε / 2) ^ 2) ≤ q ξ := by
      rcases le_or_gt ‖ξ‖ (ε / 2) with h | h
      · have hρ1 : ρ ξ = 1 := ρ.one_of_mem_closedBall (by simpa using h)
        have : 1 ≤ q ξ := by
          simp only [q, hρ1]
          nlinarith [sq_nonneg ‖ξ‖]
        exact (min_le_left _ _).trans this
      · have h0 : 0 ≤ ρ ξ := ρ.nonneg
        have : (ε / 2) ^ 2 ≤ q ξ := by
          simp only [q]
          nlinarith [norm_nonneg ξ]
        exact (min_le_right _ _).trans this
    have hpos : 0 < min 1 ((ε / 2) ^ 2) := by positivity
    simp only [δ]
    linarith
  -- the multiplier `m = q ^ s` has temperate growth and equals `‖ξ‖^{2s}` for `‖ξ‖ ≥ ε`
  set m : V → ℝ := fun ξ => q ξ ^ s with hm_def
  have hm : m.HasTemperateGrowth := hasTemperateGrowth_rpow_of_forall_lt hq hδ hqδ s
  have hmξ : ∀ ξ : V, m ξ • 𝓕 (⇑f) ξ = ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕 (⇑f) ξ := by
    intro ξ
    rcases lt_or_ge ‖ξ‖ ε with h | h
    · simp [hvan ξ h]
    · have hρ : ρ ξ = 0 := ρ.zero_of_le_dist (by simpa using h)
      have : m ξ = ‖ξ‖ ^ (2 * s) := by
        simp only [m, q, hρ, add_zero]
        rw [Real.rpow_mul (norm_nonneg ξ), Real.rpow_two]
      rw [this, Complex.real_smul]
  -- the Schwartz function `𝓕⁻ (m • 𝓕 f)` is `(-Δ)^s f`
  refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m (𝓕 f : 𝓢(V, ℂ))), ?_⟩
  change ((𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m (𝓕 f : 𝓢(V, ℂ))) : 𝓢(V, ℂ)) : V → ℂ) = fracLap s f
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.smulLeftCLM_apply hm, SchwartzMap.fourier_coe,
    fracLap]
  congr 1
  funext ξ
  exact hmξ ξ

end FLUP
