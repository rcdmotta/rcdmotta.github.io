import FractionalLaplacianUP.Defs

/-!
# Section 1.2: monotonicity of (non-)uniqueness pairs in the function class

"If `(Λ, M)` is a `UP_T` for `H`, then it is also a `UP_T` for every `H' ⊆ H`" and, dually,
"if `(Λ, M)` is a `NUP_T` for `H`, then it remains a `NUP_T` for every `H' ⊇ H`".
-/

namespace FLUP

variable {V : Type*}

/-- Section 1.2: uniqueness pairs pass to smaller function classes. -/
theorem IsUniquenessPair.mono {H H' : Set (V → ℂ)} (hH : H' ⊆ H) {T : (V → ℂ) → V → ℂ}
    {Λ M : Set V} (h : IsUniquenessPair H T Λ M) : IsUniquenessPair H' T Λ M :=
  fun f hf hΛ hM => h f (hH hf) hΛ hM

/-- Section 1.2: non-uniqueness pairs pass to larger function classes. -/
theorem IsNonUniquenessPair.mono {H H' : Set (V → ℂ)} (hH : H ⊆ H') {T : (V → ℂ) → V → ℂ}
    {Λ M : Set V} (h : IsNonUniquenessPair H T Λ M) : IsNonUniquenessPair H' T Λ M :=
  fun h' => h (h'.mono hH)

/-- A non-uniqueness pair is witnessed by a nonzero function with the prescribed zeros. -/
theorem isNonUniquenessPair_iff {H : Set (V → ℂ)} {T : (V → ℂ) → V → ℂ} {Λ M : Set V} :
    IsNonUniquenessPair H T Λ M ↔
      ∃ f ∈ H, (∀ x ∈ Λ, f x = 0) ∧ (∀ x ∈ M, T f x = 0) ∧ f ≠ 0 := by
  unfold IsNonUniquenessPair IsUniquenessPair
  push Not
  rfl

end FLUP
