import FractionalLaplacianUP.Sec5.Densities

/-!
# Hardy space, de Branges spaces and model spaces (§5.3)

The proof of Theorem 1.4 works in the Hardy space of the upper half-plane, in de Branges spaces and
in model spaces. Mathlib does not provide these objects, so they are defined here as in §5.3 of the
paper. The results about them that the paper cites from the literature are collected, as explicit
hypotheses, in `FractionalLaplacianUP/Sec5/DeBranges/Toolbox.lean`.

* `IsHardy2 F`: `F` belongs to `H²(ℂ₊)`, that is, `F` is holomorphic in the upper half-plane and
  `sup_{y > 0} ∫ |F(x + iy)|² dx < ∞`.
* `hardy2Norm F` and `hardy2Inner F G`: the norm of `H²(ℂ₊)`, and its inner product, defined as the
  limit, as `y → 0⁺`, of the inner products along the horizontal lines `Im z = y`.
* `starFn E`: the function `E^*(z) = conj (E (conj z))`.
* `IsHermiteBiehler E`, `deBrangesSpace E`, `deBrangesInner E`, `deBrangesNorm E`,
  `deBrangesKernel E`: Hermite–Biehler functions, the de Branges space `𝓗(E)`, its inner product,
  its norm, and the closed formula for its reproducing kernel.
* `IsPhase E φ`: `φ` is a phase function of `E`.
* `IsMeromorphicInner Θ` and `modelSpace Θ`: meromorphic inner functions and the model space
  `K²_Θ = H²(ℂ₊) ⊖ Θ H²(ℂ₊)`.
* `blaschkeFactor a` and `blaschkeProduct zs`: the factors of (5.13) and their product.
-/

open MeasureTheory Filter Topology Set Complex
open scoped ComplexConjugate Real ContDiff

noncomputable section

namespace FLUP

namespace DeBranges

/-- The open upper half-plane `ℂ₊ = {z : Im z > 0}`. -/
def upperHalfPlane : Set ℂ := {z | 0 < z.im}

/-- `F ∈ H²(ℂ₊)`: `F` is holomorphic in `ℂ₊`, each horizontal restriction `x ↦ F(x + iy)`, `y > 0`,
is square integrable, and `∫ |F(x + iy)|² dx` is bounded in `y > 0`. -/
def IsHardy2 (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F upperHalfPlane ∧
    ∃ C : ℝ, ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ => F (x + y * I)) 2 ∧ ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 ≤ C

/-- The norm of `H²(ℂ₊)`: `‖F‖ = (sup_{y > 0} ∫ |F(x + iy)|² dx)^{1/2}`. -/
def hardy2Norm (F : ℂ → ℂ) : ℝ :=
  Real.sqrt (⨆ y : Ioi (0 : ℝ), ∫ x : ℝ, ‖F (x + (y : ℝ) * I)‖ ^ 2)

/-- The inner product of `H²(ℂ₊)`: the limit, as `y → 0⁺`, of `∫ F(x + iy) conj (G(x + iy)) dx`. -/
def hardy2Inner (F G : ℂ → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun y : ℝ => ∫ x : ℝ, F (x + y * I) * conj (G (x + y * I))

/-- `E^*(z) = conj (E (conj z))`. -/
def starFn (E : ℂ → ℂ) : ℂ → ℂ := fun z => conj (E (conj z))

/-- `E` is a Hermite–Biehler function: `E` is entire and `|E^*(z)| < |E(z)|` for `z ∈ ℂ₊`. -/
def IsHermiteBiehler (E : ℂ → ℂ) : Prop :=
  Differentiable ℂ E ∧ ∀ z : ℂ, 0 < z.im → ‖starFn E z‖ < ‖E z‖

/-- The de Branges space `𝓗(E)`: entire functions `F` with `F/E ∈ H²(ℂ₊)` and `F^*/E ∈ H²(ℂ₊)`. -/
def deBrangesSpace (E : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {F | Differentiable ℂ F ∧ IsHardy2 (fun z => F z / E z) ∧ IsHardy2 (fun z => starFn F z / E z)}

/-- The inner product of `𝓗(E)`: `⟨F, G⟩ = ∫ F(x) conj (G(x)) |E(x)|⁻² dx`. -/
def deBrangesInner (E F G : ℂ → ℂ) : ℂ :=
  ∫ x : ℝ, F x * conj (G x) / ((‖E x‖ ^ 2 : ℝ) : ℂ)

/-- The norm of `𝓗(E)`: `‖F‖² = ∫ |F(x)|² |E(x)|⁻² dx`. -/
def deBrangesNorm (E F : ℂ → ℂ) : ℝ :=
  Real.sqrt (∫ x : ℝ, ‖F x‖ ^ 2 / ‖E x‖ ^ 2)

/-- The closed formula for the reproducing kernel of `𝓗(E)` at `w`:
`K_w(z) = (E(z) conj (E(w)) - E^*(z) conj (E^*(w))) / (2πi (conj w - z))`.
The formula is singular at `z = conj w`, where the kernel is defined by continuity; on the real
line this affects a single point and therefore no norm or inner product. -/
def deBrangesKernel (E : ℂ → ℂ) (w z : ℂ) : ℂ :=
  (E z * conj (E w) - starFn E z * conj (starFn E w)) / (2 * π * I * (conj w - z))

/-- `φ` is a phase function of `E`: `φ` is smooth and increasing, and
`E(x) = |E(x)| exp(-iφ(x))` for every real `x`. -/
def IsPhase (E : ℂ → ℂ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ StrictMono φ ∧ ∀ x : ℝ, E x = (‖E x‖ : ℂ) * exp (-((φ x : ℂ) * I))

/-- `Θ` is a meromorphic inner function: `Θ` is meromorphic in `ℂ`, holomorphic and bounded by `1`
in `ℂ₊`, holomorphic at every real point, and `|Θ(x)| = 1` for real `x`. -/
def IsMeromorphicInner (Θ : ℂ → ℂ) : Prop :=
  MeromorphicOn Θ univ ∧ DifferentiableOn ℂ Θ upperHalfPlane ∧
    (∀ z : ℂ, 0 < z.im → ‖Θ z‖ ≤ 1) ∧ ∀ x : ℝ, AnalyticAt ℂ Θ x ∧ ‖Θ x‖ = 1

/-- The model space `K²_Θ = H²(ℂ₊) ⊖ Θ H²(ℂ₊)`: the elements of `H²(ℂ₊)` orthogonal to every
`Θ G` with `G ∈ H²(ℂ₊)`. -/
def modelSpace (Θ : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {F | IsHardy2 F ∧ ∀ G : ℂ → ℂ, IsHardy2 G → hardy2Inner F (fun z => Θ z * G z) = 0}

/-- The Blaschke factor `(1 - z/a) / (1 - z/conj a)` of (5.13). -/
def blaschkeFactor (a z : ℂ) : ℂ := (1 - z / a) / (1 - z / conj a)

/-- The Blaschke product `∏ₙ (1 - z/zₙ) / (1 - z/conj zₙ)` of (5.13) (with multiplicity one). -/
def blaschkeProduct (zs : ℕ → ℂ) (z : ℂ) : ℂ := ∏' n : ℕ, blaschkeFactor (zs n) z

end DeBranges

end FLUP
