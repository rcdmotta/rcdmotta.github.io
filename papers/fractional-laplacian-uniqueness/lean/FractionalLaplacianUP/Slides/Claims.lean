import FractionalLaplacianUP.Sec1.Examples
import FractionalLaplacianUP.Sec3.PowerDecay

/-!
# Exact claims of the example slides of the talk (`slides/index.html`)

The Visual Presentation of the companion shows a Lean verification label on a slide only when a
verified declaration states the slide's claim exactly.  These are the slide instances of the
general results.

* `log-lattices`: `(Λ²₁(1), Λ²₂(1))` in the plane, `(Λ¹₁(1), Λ¹₂(1))` on the line and
  `({±log n}, Z_α)` on the line are uniqueness pairs for `(-Δ)^s`, `0 < s < 1`.
* `decay-from-zeros`: logarithmic zeros give exponential decay; logarithmic-power zeros give
  decay `e^{-b|x|^{1/β}}`; zeros on `Z_α` give `|g(x)| ≲_k |x|^{-kτ}`, `τ = 1/α - 1`.
-/

open MeasureTheory Filter Topology Set Real
open scoped FourierTransform ENNReal NNReal SchwartzMap ContDiff

noncomputable section

namespace FLUP

namespace Slides

/-- Slide `log-lattices`, left panel: `(Λ²₁(1), Λ²₂(1))` is a `UP_s` for `𝒮(ℝ²)`, `0 < s < 1`. -/
theorem log_lattices_plane {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin 2))) (fracLap s)
      (LambdaSet 2 1 1) (LambdaSet 2 2 1) := by
  exact example_thm_1_1_lattice (by norm_num) hs0 hs1 one_lt_two one_pos one_pos

/-- Slide `log-lattices`, line: `(Λ¹₁(1), Λ¹₂(1))` is a `UP_s` for `𝒮(ℝ)` (`ℝ = ℝ¹`). -/
theorem log_lattices_line {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsUniquenessPair (schwartzClass (EuclideanSpace ℝ (Fin 1))) (fracLap s)
      (LambdaSet 1 1 1) (LambdaSet 1 2 1) := by
  exact example_thm_1_1_lattice le_rfl hs0 hs1 one_lt_two one_pos one_pos

/-- `{±n^α : n ≥ 1} ⊆ Z_α`. -/
lemma powerSet_subset_Zalpha (α : ℝ) : powerSet α ⊆ Zalpha α := by
  rintro x ⟨n, -, hx⟩
  exact ⟨n, hx⟩

/-- Slide `log-lattices`, last line: `({±log n}, Z_α)`, `0 < α < 1`, is a `UP_s` for `𝒮(ℝ)`. -/
theorem log_lattices_power {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    IsUniquenessPair (schwartzClass ℝ) (fracLap s) (logSet 1) (Zalpha α) := by
  intro f hf hfΛ hfM
  exact example_thm_1_1_line hs0 hs1 hα0 hα1 one_pos f hf hfΛ
    fun x hx => hfM x (powerSet_subset_Zalpha α hx)

/-- `ℝ^d` is nontrivial for `d ≥ 1`. -/
lemma nontrivial_euclidean {d : ℕ} (hd : 1 ≤ d) : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- Slide `decay-from-zeros`, first line: `f ∈ 𝒮(ℝ^d)` vanishing on `Λ^d_1(c₁)` decays
exponentially. -/
theorem decay_log_zeros {d : ℕ} (hd : 1 ≤ d) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf : ∀ x ∈ LambdaSet d 1 c₁, f x = 0) :
    ∃ a C : ℝ, 0 < a ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (-(a * ‖x‖)) := by
  have := nontrivial_euclidean hd
  have hD : 0 < lowerDensity (Phi 1 c₁) (LambdaSet d 1 c₁) := by
    rw [(eq_1_7_Phi hd one_pos hc₁).1]
    exact one_pos
  obtain ⟨C, hC⟩ :=
    TheoremUP.exp_decay_of_zeros f hc₁ (isDiscreteSet_LambdaSet d one_pos hc₁) hD hf
  exact ⟨1 / (2 * c₁), C, by positivity, hC⟩

/-- Slide `decay-from-zeros`, second line: if `g = (-Δ)^s f` (`f ∈ 𝒮`, `s > 0`) vanishes on
`Λ^d_β(c₂)`, `β > 1`, then `|g(x)| ≲ e^{-b|x|^{1/β}}`. -/
theorem decay_logpower_zeros {d : ℕ} (hd : 1 ≤ d) {s β c₂ : ℝ} (hs : 0 < s) (hβ : 1 < β)
    (hc₂ : 0 < c₂) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hg : ∀ x ∈ LambdaSet d β c₂, fracLap s f x = 0) :
    ∃ b C : ℝ, 0 < b ∧ ∀ x, ‖fracLap s f x‖ ≤ C * Real.exp (-(b * ‖x‖ ^ (1 / β))) := by
  have := nontrivial_euclidean hd
  have hβ0 : 0 < β := by linarith
  have hD : 0 < lowerDensity (Phi β c₂) (LambdaSet d β c₂) := by
    rw [(eq_1_7_Phi hd hβ0 hc₂).1]
    exact one_pos
  obtain ⟨K, hK⟩ := lipschitz_fracLap f hs.le
  obtain ⟨C, hC⟩ := proposition_3_2 hβ0 hc₂ one_pos (isDiscreteSet_LambdaSet d hβ0 hc₂) hD
    (TheoremUP.holder_one_of_lipschitz hK) hg
  have hc₂β : 0 < c₂ ^ (1 / β) := Real.rpow_pos_of_pos hc₂ _
  refine ⟨1 / (2 * c₂ ^ (1 / β)), C, by positivity, fun x => ?_⟩
  have h := hC x
  rwa [Real.div_rpow (norm_nonneg x) hc₂.le,
    show (1 : ℝ) / 2 * (‖x‖ ^ (1 / β) / c₂ ^ (1 / β)) = 1 / (2 * c₂ ^ (1 / β)) * ‖x‖ ^ (1 / β) by
      field_simp] at h

/-- Slide `decay-from-zeros`, last lines: if `g = (-Δ)^s f` (`f ∈ 𝒮(ℝ)`, `0 < s < 1`) vanishes on
`Z_α`, `0 < α < 1`, then for every `k ≥ 1`, `|g(x)| ≲_k |x|^{-kτ}` for `|x| ≥ 1`, `τ = 1/α - 1`. -/
theorem decay_power_zeros {s α : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (f : 𝓢(ℝ, ℂ)) (hg : ∀ x ∈ Zalpha α, fracLap s f x = 0) (k : ℕ) (hk : 1 ≤ k) :
    ∃ R C : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ |x| →
      ‖fracLap s f x‖ ≤ C * |x| ^ (-((k : ℝ) * (1 / α - 1))) := by
  have hD : 0 < lowerDensity (Gfun α) (Zalpha α) := by
    rw [(eq_1_7_G hα0).1]
    exact one_pos
  obtain ⟨R, hR, C, hC⟩ :=
    proposition_3_4 hα0 hα1 hs0 hs1 f (isDiscreteSet_Zalpha hα0) hD hg k hk
  refine ⟨R, C * ∫ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ * |ξ| ^ ((k : ℝ) + 2 * s), hR, fun x hx => ?_⟩
  rw [show -((k : ℝ) * (1 / α - 1)) = (k : ℝ) * (1 - 1 / α) by ring]
  exact hC x hx

end Slides

end FLUP
