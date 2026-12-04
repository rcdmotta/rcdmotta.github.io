import Mathlib

/-!
# Section 3.3: what two-sided frame bounds would give (functional analysis)

If the sampling map `T : H → Y` satisfies both frame inequalities (3.9) (the upper one is the
continuity of `T`), then `T` is bounded below, has closed range, and admits a bounded left inverse
`L : Y → H` with `L T = I`; consequently every `f` is reconstructed as
`f = ∑_i ⟨b_i, T f⟩ L b_i` for any Hilbert basis `(b_i)` of `Y` — with the standard weighted bases of
`Y = ℓ²(Λ, w_Λ) ⊕ ℓ²(M, w_M)` this is the interpolation formula
`f = ∑_λ f(λ) a_λ + ∑_μ (-Δ)^s f(μ) b_μ` of Section 3.3 ([KNS, Thm. 1.8, Cor. 2.2]).
-/

open scoped InnerProductSpace

noncomputable section

namespace FLUP

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Section 3.3: a bounded operator that is bounded below has closed range and a bounded left
inverse. -/
theorem frame_left_inverse (T : H →L[ℂ] Y) {C : ℝ} (hC : ∀ f, ‖f‖ ≤ C * ‖T f‖) :
    IsClosed (Set.range T) ∧ ∃ L : Y →L[ℂ] H, L.comp T = ContinuousLinearMap.id ℂ H := by
  -- `T` is antilipschitz with constant `max C 0`, hence injective with closed range
  have hC' : ∀ f, ‖f‖ ≤ ((max C 0).toNNReal : ℝ) * ‖T f‖ := by
    intro f
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hC f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hA : AntilipschitzWith (max C 0).toNNReal T := T.antilipschitz_of_bound hC'
  have hcl : IsClosed (Set.range T) := hA.isClosed_range T.uniformContinuous
  refine ⟨hcl, ?_⟩
  have hinj : Function.Injective T := hA.injective
  -- the closed range is complete, so the orthogonal projection onto it is a continuous projection
  have hcl' : IsClosed ((T.range : Submodule ℂ Y) : Set Y) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.range_toLinearMap]
    exact hcl
  have : CompleteSpace T.range := hcl'.completeSpace_coe
  have hcc : T.range.ClosedComplemented :=
    (Submodule.isTopCompl_orthogonal _).closedComplemented
  obtain ⟨L, hL⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_isClosed_range_of_closedComplement_range
      hinj hcl hcc
  exact ⟨L, ContinuousLinearMap.ext hL⟩

set_option linter.unusedSectionVars false in
/-- Section 3.3: the reconstruction formula `f = ∑_i ⟨b_i, T f⟩ L b_i` (convergence in `H`). -/
theorem frame_reconstruction {ι : Type*} (b : HilbertBasis ι ℂ Y) (T : H →L[ℂ] Y)
    (L : Y →L[ℂ] H) (hL : L.comp T = ContinuousLinearMap.id ℂ H) (f : H) :
    HasSum (fun i => ⟪b i, T f⟫_ℂ • L (b i)) f := by
  -- expand `T f` in the Hilbert basis and apply the continuous linear map `L`
  have h := L.hasSum (b.hasSum_repr (T f))
  have hf : L (T f) = f := by
    rw [← ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.id_apply]
  rw [hf] at h
  simpa only [map_smul, b.repr_apply_apply] using h

end FLUP
