import Mathlib

/-!
# Basic objects of the paper

Reference: R. Motta, *Uniqueness and non-uniqueness pairs for the fractional Laplacian*,
arXiv:2604.12997v2 (local source `paper/UP.tex`).

This file fixes the formal counterparts of the objects introduced in Sections 1 and 2 of the
paper.  Everything is stated on a finite-dimensional real inner product space `V`, which plays the
role of `ℝ^d` (`EuclideanSpace ℝ (Fin d)`, or `ℝ` itself when `d = 1`).

* Fourier transform: Mathlib's `𝓕 f w = ∫ 𝐞(-⟪v, w⟫) • f v`, where `𝐞 t = exp(2πit)`.  This is
  the normalization of the paper, `f̂(ξ) = ∫ f(x) e^{-2πi ξ·x} dx` (Section 1.1).
* Fractional Laplacian (2.2): `𝓕((-Δ)^s f)(ξ) = |ξ|^{2s} f̂(ξ)`.  For a Schwartz function the
  right-hand side is integrable, so `(-Δ)^s f` is the continuous function `𝓕⁻(|ξ|^{2s} f̂)`; this
  is `FLUP.fracLap`.
* Densities `D_F^±` (1.5), the changes of variables `G_α`, `Φ_{α,c}` (1.6), `ρ`-separation (1.4),
  and the Gelfand–Shilov-type spaces `𝒮_s^{p,q}` (1.8).
-/

open MeasureTheory Filter Topology Set
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## Sets and function classes -/

/-- Paper §2.1: a set `S ⊆ ℝ^d` is *discrete* if it has no accumulation point in `ℝ^d`. -/
def IsDiscreteSet (S : Set V) : Prop := ∀ x : V, ¬ AccPt x (𝓟 S)

variable (V) in
/-- The Schwartz class `𝒮(ℝ^d)`, viewed as a set of functions `ℝ^d → ℂ`. -/
def schwartzClass : Set (V → ℂ) := Set.range (fun f : 𝓢(V, ℂ) => (f : V → ℂ))

/-! ## The fractional Laplacian -/

/-- The fractional Laplacian `(-Δ)^s` with the normalization (2.2) of the paper:
`𝓕((-Δ)^s f)(ξ) = |ξ|^{2s} 𝓕 f(ξ)`, that is `(-Δ)^s f = 𝓕⁻(ξ ↦ |ξ|^{2s} 𝓕 f(ξ))`.
For `f ∈ 𝒮(ℝ^d)` and `s > 0` the function `ξ ↦ |ξ|^{2s} 𝓕 f(ξ)` is integrable, so this is a
genuine continuous function and pointwise values (needed for discrete zero sets) make sense. -/
def fracLap (s : ℝ) (f : V → ℂ) : V → ℂ :=
  𝓕⁻ (fun ξ : V => ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * 𝓕 f ξ)

/-! ## Uniqueness and non-uniqueness pairs (Question A) -/

/-- Question A: `(Λ, M)` is a *uniqueness pair* for the operator `T` on the class `H` if every
`f ∈ H` with `f|_Λ = 0` and `T(f)|_M = 0` vanishes identically. -/
def IsUniquenessPair (H : Set (V → ℂ)) (T : (V → ℂ) → V → ℂ) (Λ M : Set V) : Prop :=
  ∀ f ∈ H, (∀ x ∈ Λ, f x = 0) → (∀ x ∈ M, T f x = 0) → f = 0

/-- `(Λ, M)` is a *non-uniqueness pair* for `T` on `H` if it is not a uniqueness pair. -/
def IsNonUniquenessPair (H : Set (V → ℂ)) (T : (V → ℂ) → V → ℂ) (Λ M : Set V) : Prop :=
  ¬ IsUniquenessPair H T Λ M

/-- The solution set `{f ∈ H : f|_Λ = 0 and (-Δ)^s f|_M = 0}` of Theorem 1.2. -/
def zeroSet (H : Set (V → ℂ)) (s : ℝ) (Λ M : Set V) : Set (V → ℂ) :=
  {f | f ∈ H ∧ (∀ x ∈ Λ, f x = 0) ∧ ∀ x ∈ M, fracLap s f x = 0}

/-! ## Densities after a change of variables (1.5) -/

/-- The set `M_F(Γ, r)` (display before (1.5)): the ratios `#(F(Γ) ∩ B)/|B|` over the open balls
`B ⊆ F(ℝ^d)` with Lebesgue measure `|B| = r`.  Counts are taken in `ℕ∞`, ratios in `[0, ∞]`. -/
def densityRatios (F : V → V) (Γ : Set V) (r : ℝ) : Set ℝ≥0∞ :=
  {q | ∃ (x : V) (R : ℝ), 0 < R ∧ Metric.ball x R ⊆ Set.range F ∧
      volume (Metric.ball x R) = ENNReal.ofReal r ∧
      q = ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) / volume (Metric.ball x R)}

/-- The upper density `D_F^+(Γ) = limsup_{r→∞} sup M_F(Γ, r)` of (1.5), with values in `[0, ∞]`. -/
def upperDensity (F : V → V) (Γ : Set V) : ℝ≥0∞ :=
  limsup (fun r : ℝ => sSup (densityRatios F Γ r)) atTop

/-- The lower density `D_F^-(Γ) = liminf_{r→∞} inf M_F(Γ, r)` of (1.5), with values in `[0, ∞]`. -/
def lowerDensity (F : V → V) (Γ : Set V) : ℝ≥0∞ :=
  liminf (fun r : ℝ => sInf (densityRatios F Γ r)) atTop

/-- The change of variables `G_α(y) = sgn(y) |y|^{1/α}` on `ℝ` of (1.6). -/
def Gfun (α : ℝ) (y : ℝ) : ℝ := Real.sign y * |y| ^ (1 / α)

open Classical in
/-- The change of variables `Φ_{α,c}(x) = (x/|x|) e^{(|x|/c)^{1/α}} 1_{|x|>0}` of (1.6). -/
def Phi (α c : ℝ) (x : V) : V :=
  if x = 0 then 0 else (Real.exp ((‖x‖ / c) ^ (1 / α)) / ‖x‖) • x

/-- The inverse branch `Ψ_{α,c}(u) = c (log |u|)^α u/|u|` used in the proof of Proposition 3.1. -/
def Psi (α c : ℝ) (u : V) : V := (c * Real.log ‖u‖ ^ α / ‖u‖) • u

/-! ## `ρ`-separated sets (1.4) = (4.2) -/

/-- (1.4): a discrete set `Γ` is `ρ`-separated if there are `A, B > 0` with
`dist(γ, Γ ∖ {γ}) ≥ A e^{-B|γ|^ρ}` for every `γ ∈ Γ` (the distance to `∅` being `+∞`). -/
def IsRhoSeparated (ρ : ℝ) (Γ : Set V) : Prop :=
  IsDiscreteSet Γ ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ' ≠ γ → A * Real.exp (-(B * ‖γ‖ ^ ρ)) ≤ dist γ γ'

/-! ## Gelfand–Shilov-type spaces (1.8) -/

/-- The space `𝒮_s^{p,q}(ℝ^d)` of (1.8): Schwartz functions `f` with `(-Δ)^s f ∈ 𝒮(ℝ^d)` such that
for some `c = c_f > 0`, `sup |f| e^{c|x|^p} + sup |(-Δ)^s f| e^{c|x|^q} < ∞`. -/
def GSspace (s p q : ℝ) : Set (V → ℂ) :=
  {f | f ∈ schwartzClass V ∧ fracLap s f ∈ schwartzClass V ∧
    ∃ c > 0, ∃ C : ℝ, ∀ x : V,
      ‖f x‖ * Real.exp (c * ‖x‖ ^ p) ≤ C ∧ ‖fracLap s f x‖ * Real.exp (c * ‖x‖ ^ q) ≤ C}

end FLUP
