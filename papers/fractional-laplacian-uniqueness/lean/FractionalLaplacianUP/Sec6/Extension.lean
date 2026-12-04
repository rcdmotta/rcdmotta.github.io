import FractionalLaplacianUP.Sec3.TheoremUP
import FractionalLaplacianUP.Sec4.TheoremNUP

/-!
# Section 6: unique continuation revisited (Corollary 6.1), conditional form

The Caffarelli–Silvestre extension `u_f` of `f ∈ 𝒮(ℝ^d)` and the identity (2.3),
`(-Δ)^s f(x) = -C_s lim_{y→0⁺} y^{1-2s} ∂_y u_f(x, y)`, are cited results not available in Mathlib.
They enter here as the fields of `CSExtension`; Corollary 6.1 is then proved from Theorems 1.1 (i)
and 1.2 for every extension operator with these properties.  The status of this file is
therefore *conditional on (2.3)*.
-/

open MeasureTheory Filter Topology Set Complex Real
open scoped FourierTransform ENNReal NNReal SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-- The properties of the Caffarelli–Silvestre extension used in Section 6: for Schwartz data `f`,
`u f x y` (`y ≥ 0`) has boundary trace `f`, is continuous up to the boundary, has weighted normal
derivative `lim_{y→0⁺} y^{1-2s} ∂_y u_f(x,y) = -C_s⁻¹ (-Δ)^s f(x)` (2.3), and `u_0 ≡ 0`. -/
structure CSExtension (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (s : ℝ) where
  /-- The extension `u_f : ℝ^d × [0, ∞) → ℂ`. -/
  u : (V → ℂ) → V → ℝ → ℂ
  /-- The normalization constant `C_s` of (2.3). -/
  C : ℝ
  C_pos : 0 < C
  trace : ∀ f ∈ schwartzClass V, ∀ x, u f x 0 = f x
  continuous_trace : ∀ f ∈ schwartzClass V, ∀ x, Tendsto (fun y => u f x y) (𝓝[>] 0) (𝓝 (f x))
  normalDeriv : ∀ f ∈ schwartzClass V, ∀ x,
    Tendsto (fun y : ℝ => ((y ^ (1 - 2 * s) : ℝ) : ℂ) * deriv (fun y' => u f x y') y) (𝓝[>] 0)
      (𝓝 (-((C : ℂ)⁻¹) * fracLap s f x))
  zero : ∀ x y, u 0 x y = 0

namespace Extension

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- By (2.3), a vanishing weighted normal derivative at `x` means `(-Δ)^s f(x) = 0`. -/
lemma fracLap_eq_zero_of_tendsto_zero {s : ℝ} (E : CSExtension V s) {f : V → ℂ}
    (hf : f ∈ schwartzClass V) {x : V}
    (h : Tendsto (fun y : ℝ => ((y ^ (1 - 2 * s) : ℝ) : ℂ) * deriv (fun y' => E.u f x y') y)
      (𝓝[>] 0) (𝓝 0)) :
    fracLap s f x = 0 := by
  have hlim : -((E.C : ℂ)⁻¹) * fracLap s f x = 0 := tendsto_nhds_unique (E.normalDeriv f hf x) h
  have hC : (E.C : ℂ) ≠ 0 := by exact_mod_cast E.C_pos.ne'
  simpa [hC] using hlim

end Extension

/-- **Corollary 6.1 (i)** (`cor:UC-extension`), conditional on (2.3). Let `0 < α, s < 1`, `c > 0`,
`β = 1/α`, and `Λ, M ⊆ ℝ^d` discrete with `D^-_{Φ_{1,c}}(Λ) > 0` and `D^-_{Φ_{β,c}}(M) > 0`. If the
trace of `u_f` vanishes on `Λ` and its weighted normal derivative vanishes on `M`, then `u_f ≡ 0`
in `ℝ^{d+1}_+`. -/
theorem corollary_6_1_i {d : ℕ} (hd : 1 ≤ d) {α s c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (hc : 0 < c) (E : CSExtension (EuclideanSpace ℝ (Fin d)) s)
    {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsDiscreteSet Λ) (hM : IsDiscreteSet M)
    (hDΛ : 0 < lowerDensity (Phi 1 c) Λ) (hDM : 0 < lowerDensity (Phi α⁻¹ c) M)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : f ∈ schwartzClass (EuclideanSpace ℝ (Fin d)))
    (htrace : ∀ x ∈ Λ, E.u f x 0 = 0)
    (hnormal : ∀ x ∈ M, Tendsto (fun y : ℝ => ((y ^ (1 - 2 * s) : ℝ) : ℂ) *
      deriv (fun y' => E.u f x y') y) (𝓝[>] 0) (𝓝 0)) :
    ∀ (x : EuclideanSpace ℝ (Fin d)) (y : ℝ), 0 < y → E.u f x y = 0 := by
  -- the trace condition is `f|_Λ = 0`
  have hfΛ : ∀ x ∈ Λ, f x = 0 := fun x hx => by
    rw [← E.trace f hf x]
    exact htrace x hx
  -- by (2.3) and uniqueness of limits, the normal-derivative condition is `(-Δ)^s f|_M = 0`
  have hfM : ∀ x ∈ M, fracLap s f x = 0 := fun x hx =>
    Extension.fracLap_eq_zero_of_tendsto_zero E hf (hnormal x hx)
  -- Theorem 1.1 (i) with `c₁ = c₂ = c`
  have hf0 : f = 0 :=
    theorem_1_1_i hd hα0 hα1 hs0 hs1 hΛ hM ⟨c, c, hc, hc, hDΛ, hDM⟩ f hf hfΛ hfM
  intro x y _
  rw [hf0]
  exact E.zero x y

/-- **Corollary 6.1 (ii)** (`cor:UC-extension`), conditional on (2.3) and on the existence of
compactly supported Gevrey functions `G` (§4.1, cited). Let `0 < ρ, s < 1` and
`Λ, M ⊆ ℝ^d` be `ρ`-separated. There is `f ∈ 𝒮(ℝ^d)` whose extension `u_f` is nontrivial in
`ℝ^{d+1}_+`, has trace vanishing on `Λ` and weighted normal derivative vanishing on `M`. -/
theorem corollary_6_1_ii {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (E : CSExtension (EuclideanSpace ℝ (Fin d)) s)
    {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsRhoSeparated ρ Λ) (hM : IsRhoSeparated ρ M) :
    ∃ f ∈ schwartzClass (EuclideanSpace ℝ (Fin d)),
      (∃ (x : EuclideanSpace ℝ (Fin d)) (y : ℝ), 0 < y ∧ E.u f x y ≠ 0) ∧ (∀ x ∈ Λ, E.u f x 0 = 0) ∧
      ∀ x ∈ M, Tendsto (fun y : ℝ => ((y ^ (1 - 2 * s) : ℝ) : ℂ) *
        deriv (fun y' => E.u f x y') y) (𝓝[>] 0) (𝓝 0) := by
  -- Theorem 1.2 (with `p = q = 1/2`): `(Λ, M)` is a non-uniqueness pair for `𝒮_s^{1/2,1/2}`
  obtain ⟨-, -, hNUP⟩ := theorem_1_2 G hd hρ0 hρ1 hs0 (p := 1 / 2) (q := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hΛ hM
  unfold IsNonUniquenessPair IsUniquenessPair at hNUP
  push Not at hNUP
  obtain ⟨f, hfGS, hfΛ, hfM, hf0⟩ := hNUP
  have hf : f ∈ schwartzClass (EuclideanSpace ℝ (Fin d)) := hfGS.1
  refine ⟨f, hf, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- nontriviality: otherwise every trace value `f x₀` is a limit of zeros
    by_contra hcon
    push Not at hcon
    apply hf0
    funext x₀
    have h2 : Tendsto (fun y => E.u f x₀ y) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hcon x₀ y hy).symm
    exact tendsto_nhds_unique (E.continuous_trace f hf x₀) h2
  · rw [E.trace f hf x]
    exact hfΛ x hx
  · have h := E.normalDeriv f hf x
    rwa [hfM x hx, mul_zero] at h

end FLUP
