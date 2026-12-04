import FractionalLaplacianUP.Sec4.PhiPsi
import FractionalLaplacianUP.Sec4.Radii
import FractionalLaplacianUP.Sec2.Scaling

/-!
# Section 4.3: the interpolation theorem (Definition 4.6, Theorem 4.7)

`X_{τ,L}(Λ, M)` is the space of pairs `(α, β)`, `α : Λ → ℂ`, `β : M → ℂ`, with
`‖(α,β)‖ = sup_λ e^{τ|λ|^η + L|λ|^ρ} |α(λ)| + sup_μ e^{τ|μ|^η} |β(μ)| < ∞`.

Theorem 4.7 produces a continuous linear `Q : X_{τ,L}(Λ, M) → 𝒮(ℝ^d)` with `Q(α,β)|_Λ = α`,
`(-Δ)^s Q(α,β)|_M = β`, `(-Δ)^s Q(α,β) ∈ 𝒮`, and sub-exponential decay of all derivatives.
Continuity into the Fréchet space `𝒮(ℝ^d)` is expressed by bounding every Schwartz seminorm by a
multiple of the norm of `X_{τ,L}`.
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The weight `e^{Ω₁(x)} = e^{τ|x|^η + L|x|^ρ}` on `Λ` (Definition 4.6). -/
def weightΛ (τ L η ρ : ℝ) (x : V) : ℝ := Real.exp (τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ)

/-- The weight `e^{Ω₀(x)} = e^{τ|x|^η}` on `M` (Definition 4.6). -/
def weightM (τ η : ℝ) (x : V) : ℝ := Real.exp (τ * ‖x‖ ^ η)

/-- **Definition 4.6**: the norm `‖(α,β)‖_{X_{τ,L}}`. -/
def xNorm (τ L η ρ : ℝ) (Λ M : Set V) (p : (Λ → ℂ) × (M → ℂ)) : ℝ :=
  (⨆ x : Λ, weightΛ τ L η ρ (x : V) * ‖p.1 x‖) + ⨆ y : M, weightM τ η (y : V) * ‖p.2 y‖

namespace Interp

lemma weightΛ_pos (τ L η ρ : ℝ) (x : V) : 0 < weightΛ τ L η ρ x := Real.exp_pos _

lemma weightM_pos (τ η : ℝ) (x : V) : 0 < weightM τ η x := Real.exp_pos _

lemma bddAbove_wsum {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f g : ι → ℂ}
    (hf : BddAbove (Set.range fun i => w i * ‖f i‖))
    (hg : BddAbove (Set.range fun i => w i * ‖g i‖)) :
    BddAbove (Set.range fun i => w i * ‖(f + g) i‖) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A + B, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 : w i * ‖f i‖ ≤ A := hA ⟨i, rfl⟩
  have h2 : w i * ‖g i‖ ≤ B := hB ⟨i, rfl⟩
  have h3 : ‖(f + g) i‖ ≤ ‖f i‖ + ‖g i‖ := norm_add_le _ _
  calc w i * ‖(f + g) i‖ ≤ w i * (‖f i‖ + ‖g i‖) := mul_le_mul_of_nonneg_left h3 (hw i)
    _ = w i * ‖f i‖ + w i * ‖g i‖ := by ring
    _ ≤ A + B := add_le_add h1 h2

lemma bddAbove_wsmul {ι : Type*} {w : ι → ℝ} (c : ℂ) {f : ι → ℂ}
    (hf : BddAbove (Set.range fun i => w i * ‖f i‖)) :
    BddAbove (Set.range fun i => w i * ‖(c • f) i‖) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨‖c‖ * A, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h1 : w i * ‖f i‖ ≤ A := hA ⟨i, rfl⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc w i * (‖c‖ * ‖f i‖) = ‖c‖ * (w i * ‖f i‖) := by ring
    _ ≤ ‖c‖ * A := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

end Interp

/-- **Definition 4.6**: the space `X_{τ,L}(Λ, M)` of pairs with finite norm. -/
def XSpace (τ L η ρ : ℝ) (Λ M : Set V) : Submodule ℂ ((Λ → ℂ) × (M → ℂ)) where
  carrier := {p | BddAbove (Set.range fun x : Λ => weightΛ τ L η ρ (x : V) * ‖p.1 x‖) ∧
    BddAbove (Set.range fun y : M => weightM τ η (y : V) * ‖p.2 y‖)}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨Interp.bddAbove_wsum (fun x => (Interp.weightΛ_pos _ _ _ _ _).le) ha1 hb1,
      Interp.bddAbove_wsum (fun y => (Interp.weightM_pos _ _ _).le) ha2 hb2⟩
  zero_mem' := by
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩ <;> simp
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨Interp.bddAbove_wsmul c ha1, Interp.bddAbove_wsmul c ha2⟩

/-! ### Basic properties of `xNorm` -/

namespace Interp

section XNormAPI

variable {τ L η ρ : ℝ} {Λ M : Set V}

lemma mem_XSpace_iff {p : (Λ → ℂ) × (M → ℂ)} :
    p ∈ XSpace τ L η ρ Λ M ↔
      BddAbove (Set.range fun x : Λ => weightΛ τ L η ρ (x : V) * ‖p.1 x‖) ∧
      BddAbove (Set.range fun y : M => weightM τ η (y : V) * ‖p.2 y‖) := Iff.rfl

lemma xNorm_nonneg (p : (Λ → ℂ) × (M → ℂ)) : 0 ≤ xNorm τ L η ρ Λ M p :=
  add_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (weightΛ_pos _ _ _ _ _).le (norm_nonneg _))
    (Real.iSup_nonneg fun _ => mul_nonneg (weightM_pos _ _ _).le (norm_nonneg _))

lemma le_iSup_fst {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M) (x : Λ) :
    weightΛ τ L η ρ (x : V) * ‖p.1 x‖ ≤ ⨆ x : Λ, weightΛ τ L η ρ (x : V) * ‖p.1 x‖ :=
  le_ciSup (f := fun x : Λ => weightΛ τ L η ρ (x : V) * ‖p.1 x‖) (mem_XSpace_iff.1 hp).1 x

lemma le_iSup_snd {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M) (y : M) :
    weightM τ η (y : V) * ‖p.2 y‖ ≤ ⨆ y : M, weightM τ η (y : V) * ‖p.2 y‖ :=
  le_ciSup (f := fun y : M => weightM τ η (y : V) * ‖p.2 y‖) (mem_XSpace_iff.1 hp).2 y

lemma iSup_fst_nonneg (p : (Λ → ℂ) × (M → ℂ)) :
    0 ≤ ⨆ x : Λ, weightΛ τ L η ρ (x : V) * ‖p.1 x‖ :=
  Real.iSup_nonneg fun _ => mul_nonneg (weightΛ_pos _ _ _ _ _).le (norm_nonneg _)

lemma iSup_snd_nonneg (p : (Λ → ℂ) × (M → ℂ)) :
    0 ≤ ⨆ y : M, weightM τ η (y : V) * ‖p.2 y‖ :=
  Real.iSup_nonneg fun _ => mul_nonneg (weightM_pos _ _ _).le (norm_nonneg _)

lemma le_xNorm_fst {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M) (x : Λ) :
    weightΛ τ L η ρ (x : V) * ‖p.1 x‖ ≤ xNorm τ L η ρ Λ M p := by
  have h1 := le_iSup_fst hp x
  have h2 := iSup_snd_nonneg (τ := τ) (η := η) p
  rw [xNorm]
  linarith

lemma le_xNorm_snd {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M) (y : M) :
    weightM τ η (y : V) * ‖p.2 y‖ ≤ xNorm τ L η ρ Λ M p := by
  have h1 := le_iSup_snd hp y
  have h2 := iSup_fst_nonneg (τ := τ) (L := L) (η := η) (ρ := ρ) p
  rw [xNorm]
  linarith

lemma xNorm_le {p : (Λ → ℂ) × (M → ℂ)} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ x : Λ, weightΛ τ L η ρ (x : V) * ‖p.1 x‖ ≤ A)
    (h2 : ∀ y : M, weightM τ η (y : V) * ‖p.2 y‖ ≤ B) :
    xNorm τ L η ρ Λ M p ≤ A + B :=
  add_le_add (Real.iSup_le h1 hA) (Real.iSup_le h2 hB)

lemma xNorm_add_le {p q : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M)
    (hq : q ∈ XSpace τ L η ρ Λ M) :
    xNorm τ L η ρ Λ M (p + q) ≤ xNorm τ L η ρ Λ M p + xNorm τ L η ρ Λ M q := by
  have e1 : xNorm τ L η ρ Λ M p = (⨆ x : Λ, weightΛ τ L η ρ (x : V) * ‖p.1 x‖) +
      ⨆ y : M, weightM τ η (y : V) * ‖p.2 y‖ := rfl
  have e2 : xNorm τ L η ρ Λ M q = (⨆ x : Λ, weightΛ τ L η ρ (x : V) * ‖q.1 x‖) +
      ⨆ y : M, weightM τ η (y : V) * ‖q.2 y‖ := rfl
  rw [e1, e2]
  refine (xNorm_le (add_nonneg (iSup_fst_nonneg p) (iSup_fst_nonneg q))
    (add_nonneg (iSup_snd_nonneg p) (iSup_snd_nonneg q)) (fun x => ?_) (fun y => ?_)).trans
    (le_of_eq (by ring))
  · have hw := (weightΛ_pos τ L η ρ (x : V)).le
    have h3 : ‖(p + q).1 x‖ ≤ ‖p.1 x‖ + ‖q.1 x‖ := norm_add_le _ _
    calc weightΛ τ L η ρ (x : V) * ‖(p + q).1 x‖
        ≤ weightΛ τ L η ρ (x : V) * (‖p.1 x‖ + ‖q.1 x‖) := mul_le_mul_of_nonneg_left h3 hw
      _ = weightΛ τ L η ρ (x : V) * ‖p.1 x‖ + weightΛ τ L η ρ (x : V) * ‖q.1 x‖ := by ring
      _ ≤ _ := add_le_add (le_iSup_fst hp x) (le_iSup_fst hq x)
  · have hw := (weightM_pos τ η (y : V)).le
    have h3 : ‖(p + q).2 y‖ ≤ ‖p.2 y‖ + ‖q.2 y‖ := norm_add_le _ _
    calc weightM τ η (y : V) * ‖(p + q).2 y‖
        ≤ weightM τ η (y : V) * (‖p.2 y‖ + ‖q.2 y‖) := mul_le_mul_of_nonneg_left h3 hw
      _ = weightM τ η (y : V) * ‖p.2 y‖ + weightM τ η (y : V) * ‖q.2 y‖ := by ring
      _ ≤ _ := add_le_add (le_iSup_snd hp y) (le_iSup_snd hq y)

lemma xNorm_neg (p : (Λ → ℂ) × (M → ℂ)) :
    xNorm τ L η ρ Λ M (-p) = xNorm τ L η ρ Λ M p := by
  simp only [xNorm, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, norm_neg]

lemma xNorm_sub_comm (p q : (Λ → ℂ) × (M → ℂ)) :
    xNorm τ L η ρ Λ M (p - q) = xNorm τ L η ρ Λ M (q - p) := by
  rw [← neg_sub, xNorm_neg]

lemma xNorm_smul_le {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M) (c : ℂ) :
    xNorm τ L η ρ Λ M (c • p) ≤ ‖c‖ * xNorm τ L η ρ Λ M p := by
  have e1 : xNorm τ L η ρ Λ M p = (⨆ x : Λ, weightΛ τ L η ρ (x : V) * ‖p.1 x‖) +
      ⨆ y : M, weightM τ η (y : V) * ‖p.2 y‖ := rfl
  rw [e1, mul_add]
  refine xNorm_le (mul_nonneg (norm_nonneg c) (iSup_fst_nonneg p))
    (mul_nonneg (norm_nonneg c) (iSup_snd_nonneg p)) (fun x => ?_) (fun y => ?_)
  · have h := le_iSup_fst hp x
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, norm_mul]
    calc weightΛ τ L η ρ (x : V) * (‖c‖ * ‖p.1 x‖)
        = ‖c‖ * (weightΛ τ L η ρ (x : V) * ‖p.1 x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg c)
  · have h := le_iSup_snd hp y
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, norm_mul]
    calc weightM τ η (y : V) * (‖c‖ * ‖p.2 y‖)
        = ‖c‖ * (weightM τ η (y : V) * ‖p.2 y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg c)

lemma xNorm_zero : xNorm τ L η ρ Λ M (0 : (Λ → ℂ) × (M → ℂ)) = 0 := by
  refine le_antisymm ?_ (xNorm_nonneg _)
  have := xNorm_le (τ := τ) (L := L) (η := η) (ρ := ρ) (p := (0 : (Λ → ℂ) × (M → ℂ)))
    le_rfl le_rfl (fun x => by simp) (fun y => by simp)
  simpa using this

lemma eq_zero_of_xNorm_le {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M)
    (h : xNorm τ L η ρ Λ M p ≤ 0) : p = 0 := by
  refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
  · have h1 := le_xNorm_fst hp x
    have hw := weightΛ_pos τ L η ρ (x : V)
    have h2 : ‖p.1 x‖ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos hw hcon
      linarith
    simpa using norm_le_zero_iff.1 h2
  · have h1 := le_xNorm_snd hp y
    have hw := weightM_pos τ η (y : V)
    have h2 : ‖p.2 y‖ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos hw hcon
      linarith
    simpa using norm_le_zero_iff.1 h2

/-- Coefficient bound on `Λ`: `|α(λ)| ≤ ‖(α,β)‖ e^{-Ω₁(λ)}`. -/
lemma norm_fst_le {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M) (x : Λ) :
    ‖p.1 x‖ ≤ xNorm τ L η ρ Λ M p * Real.exp (-(τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) := by
  have h := le_xNorm_fst hp x
  have he : Real.exp (τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) *
      Real.exp (-(τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (-(τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ))
  unfold weightΛ at h
  calc ‖p.1 x‖ = (Real.exp (τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) * ‖p.1 x‖) *
        Real.exp (-(τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) := by
        rw [mul_comm (Real.exp _) ‖p.1 x‖, mul_assoc, he, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h hpos.le

/-- Coefficient bound on `M`: `|β(μ)| ≤ ‖(α,β)‖ e^{-Ω₀(μ)}`. -/
lemma norm_snd_le {p : (Λ → ℂ) × (M → ℂ)} (hp : p ∈ XSpace τ L η ρ Λ M) (y : M) :
    ‖p.2 y‖ ≤ xNorm τ L η ρ Λ M p * Real.exp (-(τ * ‖(y : V)‖ ^ η)) := by
  have h := le_xNorm_snd hp y
  have he : Real.exp (τ * ‖(y : V)‖ ^ η) * Real.exp (-(τ * ‖(y : V)‖ ^ η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (-(τ * ‖(y : V)‖ ^ η))
  unfold weightM at h
  calc ‖p.2 y‖ = (Real.exp (τ * ‖(y : V)‖ ^ η) * ‖p.2 y‖) * Real.exp (-(τ * ‖(y : V)‖ ^ η)) := by
        rw [mul_comm (Real.exp _) ‖p.2 y‖, mul_assoc, he, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h hpos.le

end XNormAPI

end Interp

/-- Definition 4.6: `X_{τ,L}(Λ, M)` is complete for `xNorm` (it is a Banach space): every
`xNorm`-Cauchy sequence in `X_{τ,L}` converges in `xNorm` to an element of `X_{τ,L}`. -/
theorem xSpace_complete (τ L η ρ : ℝ) (Λ M : Set V) (u : ℕ → (Λ → ℂ) × (M → ℂ))
    (hu : ∀ k, u k ∈ XSpace τ L η ρ Λ M)
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, xNorm τ L η ρ Λ M (u m - u n) ≤ ε) :
    ∃ p ∈ XSpace τ L η ρ Λ M, Tendsto (fun k => xNorm τ L η ρ Λ M (u k - p)) atTop (𝓝 0) := by
  have hmem : ∀ m n, u m - u n ∈ XSpace τ L η ρ Λ M := fun m n =>
    Submodule.sub_mem _ (hu m) (hu n)
  have h1 : ∀ m n (x : Λ), weightΛ τ L η ρ (x : V) * ‖(u m).1 x - (u n).1 x‖ ≤
      xNorm τ L η ρ Λ M (u m - u n) := fun m n x => Interp.le_xNorm_fst (hmem m n) x
  have h2 : ∀ m n (y : M), weightM τ η (y : V) * ‖(u m).2 y - (u n).2 y‖ ≤
      xNorm τ L η ρ Λ M (u m - u n) := fun m n y => Interp.le_xNorm_snd (hmem m n) y
  -- pointwise Cauchy sequences
  have hc1 : ∀ x : Λ, CauchySeq (fun k => (u k).1 x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hw := Interp.weightΛ_pos τ L η ρ (x : V)
    obtain ⟨N, hN⟩ := hC (ε * weightΛ τ L η ρ (x : V) / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h3 := (h1 m n x).trans (hN m hm n hn)
    have h4 : ‖(u m).1 x - (u n).1 x‖ ≤ ε / 2 := by
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_left hcon hw
      linarith
    linarith
  have hc2 : ∀ y : M, CauchySeq (fun k => (u k).2 y) := by
    intro y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hw := Interp.weightM_pos τ η (y : V)
    obtain ⟨N, hN⟩ := hC (ε * weightM τ η (y : V) / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h3 := (h2 m n y).trans (hN m hm n hn)
    have h4 : ‖(u m).2 y - (u n).2 y‖ ≤ ε / 2 := by
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_left hcon hw
      linarith
    linarith
  choose α hα using fun x => cauchySeq_tendsto_of_complete (hc1 x)
  choose β hβ using fun y => cauchySeq_tendsto_of_complete (hc2 y)
  -- the key estimate
  have key : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (∀ x : Λ, weightΛ τ L η ρ (x : V) * ‖(u m).1 x - α x‖ ≤ ε) ∧
      (∀ y : M, weightM τ η (y : V) * ‖(u m).2 y - β y‖ ≤ ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm => ⟨fun x => ?_, fun y => ?_⟩⟩
    · have hlim : Tendsto (fun n => weightΛ τ L η ρ (x : V) * ‖(u m).1 x - (u n).1 x‖) atTop
          (𝓝 (weightΛ τ L η ρ (x : V) * ‖(u m).1 x - α x‖)) :=
        (((hα x).const_sub ((u m).1 x)).norm).const_mul _
      exact le_of_tendsto hlim
        (eventually_atTop.2 ⟨N, fun n hn => (h1 m n x).trans (hN m hm n hn)⟩)
    · have hlim : Tendsto (fun n => weightM τ η (y : V) * ‖(u m).2 y - (u n).2 y‖) atTop
          (𝓝 (weightM τ η (y : V) * ‖(u m).2 y - β y‖)) :=
        (((hβ y).const_sub ((u m).2 y)).norm).const_mul _
      exact le_of_tendsto hlim
        (eventually_atTop.2 ⟨N, fun n hn => (h2 m n y).trans (hN m hm n hn)⟩)
  refine ⟨(α, β), ?_, ?_⟩
  · obtain ⟨N, hN⟩ := key 1 one_pos
    obtain ⟨A, hA⟩ := (Interp.mem_XSpace_iff.1 (hu N)).1
    obtain ⟨B, hB⟩ := (Interp.mem_XSpace_iff.1 (hu N)).2
    refine Interp.mem_XSpace_iff.2 ⟨⟨A + 1, ?_⟩, ⟨B + 1, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      have e1 : weightΛ τ L η ρ (x : V) * ‖(u N).1 x‖ ≤ A := hA ⟨x, rfl⟩
      have e2 := (hN N le_rfl).1 x
      have e3 : ‖α x‖ ≤ ‖(u N).1 x‖ + ‖(u N).1 x - α x‖ := by
        calc ‖α x‖ = ‖(u N).1 x - ((u N).1 x - α x)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      have hw := (Interp.weightΛ_pos τ L η ρ (x : V)).le
      have e4 := mul_le_mul_of_nonneg_left e3 hw
      simp only
      nlinarith
    · rintro _ ⟨y, rfl⟩
      have e1 : weightM τ η (y : V) * ‖(u N).2 y‖ ≤ B := hB ⟨y, rfl⟩
      have e2 := (hN N le_rfl).2 y
      have e3 : ‖β y‖ ≤ ‖(u N).2 y‖ + ‖(u N).2 y - β y‖ := by
        calc ‖β y‖ = ‖(u N).2 y - ((u N).2 y - β y)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      have hw := (Interp.weightM_pos τ η (y : V)).le
      have e4 := mul_le_mul_of_nonneg_left e3 hw
      simp only
      nlinarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := key (ε / 3) (by positivity)
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Interp.xNorm_nonneg _)]
    have := Interp.xNorm_le (τ := τ) (L := L) (η := η) (ρ := ρ) (p := u m - (α, β))
      (by positivity) (by positivity) (fun x => (hN m hm).1 x) (fun y => (hN m hm).2 y)
    linarith

namespace Interp

/-! ### Elementary analytic lemmas -/

/-- `t^k e^{-c t^η}` is bounded on `[0, ∞)`. -/
lemma exists_pow_mul_exp_neg_le {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-(c * t ^ η)) ≤ B := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((k : ℝ) / η)
  refine ⟨max 1 ((m.factorial : ℝ) / c ^ m), by positivity, fun t ht => ?_⟩
  have hu : 0 ≤ c * t ^ η := mul_nonneg hc.le (Real.rpow_nonneg ht η)
  rcases le_total t 1 with h1 | h1
  · have hk : t ^ k ≤ 1 := pow_le_one₀ ht h1
    have he : Real.exp (-(c * t ^ η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc t ^ k * Real.exp (-(c * t ^ η)) ≤ 1 * 1 :=
          mul_le_mul hk he (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ _ := le_max_left _ _
  · have hkm : (k : ℝ) ≤ η * m := by
      rw [div_le_iff₀ hη] at hm
      linarith
    have htk : t ^ k ≤ (t ^ η) ^ m := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_natCast (t ^ η) m, ← Real.rpow_mul ht]
      exact Real.rpow_le_rpow_of_exponent_le h1 hkm
    have hexp := Real.pow_div_factorial_le_exp (c * t ^ η) hu m
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hcm : (0 : ℝ) < c ^ m := pow_pos hc m
    have h2 : (t ^ η) ^ m ≤ (m.factorial : ℝ) / c ^ m * Real.exp (c * t ^ η) := by
      rw [mul_pow, div_le_iff₀ hfac] at hexp
      rw [div_mul_eq_mul_div, le_div_iff₀ hcm]
      calc (t ^ η) ^ m * c ^ m = c ^ m * (t ^ η) ^ m := mul_comm _ _
        _ ≤ Real.exp (c * t ^ η) * m.factorial := hexp
        _ = _ := mul_comm _ _
    calc t ^ k * Real.exp (-(c * t ^ η))
        ≤ ((m.factorial : ℝ) / c ^ m * Real.exp (c * t ^ η)) * Real.exp (-(c * t ^ η)) :=
          mul_le_mul_of_nonneg_right (htk.trans h2) (Real.exp_pos _).le
      _ = (m.factorial : ℝ) / c ^ m := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := le_max_right _ _

/-- `∑_n e^{-b n^ρ} < ∞` for `b, ρ > 0`. -/
lemma summable_exp_neg_mul_nat_rpow {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    Summable (fun n : ℕ => Real.exp (-(b * (n : ℝ) ^ ρ))) := by
  obtain ⟨B, hB, hBt⟩ := exists_pow_mul_exp_neg_le hρ hb 2
  have hs : Summable (fun n : ℕ => B * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left B
  refine Summable.of_norm_bounded_eventually hs ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton 0).subset ?_
  intro n hn
  by_contra h0
  apply hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_one_div, le_div_iff₀ (by positivity)]
  have := hBt n hn0.le
  linarith [mul_comm ((n : ℝ) ^ 2) (Real.exp (-(b * (n : ℝ) ^ ρ)))]

/-- A `ρ`-separated set is countable. -/
lemma countable_of_isRhoSeparated {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {Γ : Set V}
    (hΓ : IsRhoSeparated ρ Γ) : Γ.Countable := by
  obtain ⟨C, K, -, hcount⟩ := proposition_4_3 hρ0 hρ1 hΓ
  have hsub : Γ ⊆ ⋃ n : ℕ, Γ ∩ Metric.closedBall (0 : V) ((n : ℝ) + 1) := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact Set.mem_iUnion.2 ⟨n, hx, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩
  exact (Set.countable_iUnion fun n : ℕ => (hcount ((n : ℝ) + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).1.countable).mono hsub

/-- Summability `∑_γ e^{-a|γ|^ρ} < ∞` for `a` large, from the counting estimate (Proposition 4.3)
by summing over the unit shells `n ≤ |γ| < n + 1`. -/
lemma summable_exp_neg_rpow_of_sep {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {Γ : Set V}
    (hΓ : IsRhoSeparated ρ Γ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ < a →
      Summable (fun γ : Γ => Real.exp (-(a * ‖(γ : V)‖ ^ ρ))) := by
  obtain ⟨C, K, hC, hcount⟩ := proposition_4_3 hρ0 hρ1 hΓ
  refine ⟨C, hC, fun a ha => ?_⟩
  have hK : 0 ≤ K := by
    have h := (hcount 1 le_rfl).2
    have h0 : (0 : ℝ) ≤ ((Γ ∩ Metric.closedBall (0 : V) 1).ncard : ℝ) := Nat.cast_nonneg _
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.exp_pos (C * 1 ^ ρ))
    linarith
  set g : ℕ → ℝ := fun n => K * (Real.exp C * Real.exp (-((a - C) * (n : ℝ) ^ ρ))) with hg_def
  have hg : Summable g := ((summable_exp_neg_mul_nat_rpow (by linarith) hρ0).mul_left
    (Real.exp C)).mul_left K
  have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
  refine summable_of_sum_le (c := ∑' n, g n) (fun γ => (Real.exp_pos _).le) (fun u => ?_)
  classical
  set fl : Γ → ℕ := fun γ => ⌊‖(γ : V)‖⌋₊ with hfl
  rw [← Finset.sum_fiberwise_of_maps_to (t := u.image fl) (g := fl)
    (fun i hi => Finset.mem_image_of_mem fl hi)]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hg.sum_le_tsum _ fun n _ => hg0 n)
  set S := u.filter (fun γ => fl γ = n) with hS
  have hterm : ∀ γ ∈ S, Real.exp (-(a * ‖(γ : V)‖ ^ ρ)) ≤ Real.exp (-(a * (n : ℝ) ^ ρ)) := by
    intro γ hγ
    have hfl' : fl γ = n := (Finset.mem_filter.1 hγ).2
    have hn : (n : ℝ) ≤ ‖(γ : V)‖ := by
      rw [← hfl']
      exact Nat.floor_le (norm_nonneg _)
    apply Real.exp_le_exp.2
    have := Real.rpow_le_rpow (Nat.cast_nonneg n) hn hρ0.le
    have ha0 : 0 < a := by linarith
    nlinarith
  have hcard : (S.card : ℝ) ≤ K * Real.exp (C * ((n : ℝ) + 1) ^ ρ) := by
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨hfin, hle⟩ := hcount ((n : ℝ) + 1) hR
    have hsub : ((S.image Subtype.val : Finset V) : Set V) ⊆
        Γ ∩ Metric.closedBall 0 ((n : ℝ) + 1) := by
      intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨γ, hγ, rfl⟩ := hx
      refine ⟨γ.2, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hfl' : fl γ = n := (Finset.mem_filter.1 hγ).2
      have := Nat.lt_floor_add_one ‖(γ : V)‖
      have h' : ((⌊‖(γ : V)‖⌋₊ : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hfl'
      linarith
    have h1 : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have h2 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, h1] at h2
    calc (S.card : ℝ) ≤ ((Γ ∩ Metric.closedBall 0 ((n : ℝ) + 1)).ncard : ℝ) := by
          exact_mod_cast h2
      _ ≤ _ := hle
  have hpow : ((n : ℝ) + 1) ^ ρ ≤ (n : ℝ) ^ ρ + 1 := by
    have := Real.rpow_add_le_add_rpow (Nat.cast_nonneg (α := ℝ) n) zero_le_one hρ0.le hρ1.le
    rwa [Real.one_rpow] at this
  calc ∑ γ ∈ S, Real.exp (-(a * ‖(γ : V)‖ ^ ρ))
      ≤ ∑ γ ∈ S, Real.exp (-(a * (n : ℝ) ^ ρ)) := Finset.sum_le_sum hterm
    _ = S.card * Real.exp (-(a * (n : ℝ) ^ ρ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * Real.exp (C * ((n : ℝ) + 1) ^ ρ) * Real.exp (-(a * (n : ℝ) ^ ρ)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ ≤ K * Real.exp (C * ((n : ℝ) ^ ρ + 1)) * Real.exp (-(a * (n : ℝ) ^ ρ)) := by
        gcongr
    _ = g n := by
        simp only [hg_def, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-! ### Rescaled functions (Remark 2.2) -/

lemma exists_schwartz_of_mem {f : V → ℂ} (h : f ∈ schwartzClass V) :
    ∃ F : 𝓢(V, ℂ), (F : V → ℂ) = f := h

/-- `(-Δ)^0` is the identity on Schwartz functions. -/
lemma fracLap_zero_schwartz (f : 𝓢(V, ℂ)) : fracLap 0 (f : V → ℂ) = f := by
  have h : (fun ξ : V => ((‖ξ‖ ^ (2 * (0 : ℝ)) : ℝ) : ℂ) * 𝓕 (f : V → ℂ) ξ) =
      𝓕 (f : V → ℂ) := by
    funext ξ
    simp
  rw [fracLap, h]
  exact f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable

lemma rescale_mem_schwartz (g : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    rescale g a r σ ∈ schwartzClass V :=
  (remark_2_2 g a hr σ (le_refl (0 : ℝ))).2.1

/-- The rescaled translate as a bundled Schwartz function (`0` for `r ≤ 0`). -/
def rescaleS (g : 𝓢(V, ℂ)) (a : V) (r σ : ℝ) : 𝓢(V, ℂ) :=
  if hr : 0 < r then Classical.choose (exists_schwartz_of_mem (rescale_mem_schwartz g a hr σ))
  else 0

lemma coe_rescaleS (g : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    (rescaleS g a r σ : V → ℂ) = rescale g a r σ := by
  rw [rescaleS]
  simp only [hr, ↓reduceDIte]
  exact Classical.choose_spec (exists_schwartz_of_mem (rescale_mem_schwartz g a hr σ))

lemma iteratedFDeriv_rescale_eq (g : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) (n : ℕ)
    (x : V) :
    iteratedFDeriv ℝ n (rescale g a r σ) x =
      ((r ^ (σ - n) : ℝ) : ℂ) • iteratedFDeriv ℝ n g (r⁻¹ • (x - a)) := by
  have h := (remark_2_2 g a hr σ (le_refl (0 : ℝ))).2.2.2 n x
  rw [← coe_rescaleS g a hr σ, fracLap_zero_schwartz, fracLap_zero_schwartz, mul_zero,
    sub_zero] at h
  rw [← coe_rescaleS g a hr σ]
  exact h

lemma iteratedFDeriv_fracLap_rescale (g : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (x : V) :
    iteratedFDeriv ℝ n (fracLap s (rescale g a r σ)) x =
      ((r ^ (σ - 2 * s - n) : ℝ) : ℂ) • iteratedFDeriv ℝ n (fracLap s g) (r⁻¹ • (x - a)) :=
  (remark_2_2 g a hr σ hs).2.2.2 n x

lemma fracLap_rescale_apply (g : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (x : V) :
    fracLap s (rescale g a r σ) x = ((r ^ (σ - 2 * s) : ℝ) : ℂ) * fracLap s g (r⁻¹ • (x - a)) := by
  have h := congrArg (fun T => T (fun _ => (0 : V)))
    (iteratedFDeriv_fracLap_rescale g a hr σ hs 0 x)
  simp only [smul_apply, iteratedFDeriv_zero_apply, Nat.cast_zero,
    sub_zero, smul_eq_mul] at h
  exact h

lemma norm_rescale_apply (g : V → ℂ) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) (x : V) :
    ‖rescale g a r σ x‖ = r ^ σ * ‖g (r⁻¹ • (x - a))‖ := by
  rw [rescale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le σ)]

lemma norm_inv_smul_sub (a x : V) {r : ℝ} (hr : 0 < r) : ‖r⁻¹ • (x - a)‖ = ‖x - a‖ / r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_eq_div]

lemma integral_norm_rescale (g : V → ℂ) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ) :
    ∫ x, ‖rescale g a r σ x‖ = r ^ σ * r ^ finrank ℝ V * ∫ x, ‖g x‖ := by
  simp_rw [norm_rescale_apply g a hr σ]
  rw [integral_const_mul]
  have h1 : ∫ x, ‖g (r⁻¹ • (x - a))‖ = ∫ x, ‖g (r⁻¹ • x)‖ :=
    integral_sub_right_eq_self (fun x => ‖g (r⁻¹ • x)‖) a
  have h2 : ∫ x : V, ‖g (r⁻¹ • x)‖ = r ^ finrank ℝ V • ∫ x, ‖g x‖ :=
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖g x‖) hr.le
  rw [h1, h2, smul_eq_mul, mul_assoc]

lemma integral_norm_fracSymbol_rescale (g : 𝓢(V, ℂ)) (a : V) {r : ℝ} (hr : 0 < r) (σ : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ ξ, ‖fracSymbol s (rescale g a r σ) ξ‖ = r ^ (σ - 2 * s) * ∫ ξ, ‖fracSymbol s g ξ‖ := by
  have hF := (remark_2_2 g a hr σ hs).1
  have hr2 : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hpt : ∀ ξ : V, ‖fracSymbol s (rescale g a r σ) ξ‖ =
      (r ^ (σ + finrank ℝ V) * (r ^ (2 * s))⁻¹) * ‖fracSymbol s g (r • ξ)‖ := by
    intro ξ
    rw [norm_fracSymbol, norm_fracSymbol, hF ξ]
    simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), norm_smul, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg ξ)]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul]
  have h2 : ∫ ξ : V, ‖fracSymbol s g (r • ξ)‖ = (r ^ finrank ℝ V)⁻¹ • ∫ ξ, ‖fracSymbol s g ξ‖ :=
    Measure.integral_comp_smul_of_nonneg volume (fun ξ => ‖fracSymbol s g ξ‖) r (hR := hr.le)
  rw [h2, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_sub hr]
  have hrd : 0 < r ^ finrank ℝ V := pow_pos hr _
  field_simp

/-! ### Exchanging the Fourier transform with a series -/

lemma fourier_tsum_eq {ι : Type*} [Countable ι] (f : ι → V → ℂ) (hf : ∀ i, Integrable (f i))
    (hsum : Summable (fun i => ∫ x, ‖f i x‖)) (ξ : V) :
    𝓕 (fun x => ∑' i, f i x) ξ = ∑' i, 𝓕 (f i) ξ := by
  simp only [Real.fourier_eq]
  have h1 : ∀ x : V, 𝐞 (-⟪x, ξ⟫) • ∑' i, f i x = ∑' i, 𝐞 (-⟪x, ξ⟫) • f i x := by
    intro x
    simp only [Circle.smul_def, smul_eq_mul]
    exact tsum_mul_left.symm
  simp_rw [h1]
  refine (integral_tsum_of_summable_integral_norm (fun i => ?_) ?_).symm
  · exact (Real.fourierIntegral_convergent_iff ξ).2 (hf i)
  · simpa only [Circle.norm_smul] using hsum

lemma fourierInv_tsum_eq {ι : Type*} [Countable ι] (f : ι → V → ℂ) (hf : ∀ i, Integrable (f i))
    (hsum : Summable (fun i => ∫ x, ‖f i x‖)) (x : V) :
    𝓕⁻ (fun ξ => ∑' i, f i ξ) x = ∑' i, 𝓕⁻ (f i) x := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_tsum_eq f hf hsum]
  simp only [Real.fourierInv_eq_fourier_neg]

/-! ### Families of rescaled profiles -/

/-- Hypotheses on a family `x ↦ R_γ^σ g((x - γ)/R_γ)`, `γ ∈ Γ`, of rescaled profiles. -/
structure FamHyp (s ρ η δ τ : ℝ) (Γ : Set V) (R : V → ℝ) (g : 𝓢(V, ℂ)) (σ : ℝ) : Prop where
  hs : 0 < s
  hρ0 : 0 < ρ
  hρη : ρ < η
  hηδ : η < δ
  hδ1 : δ < 1
  hτ : 0 < τ
  hΓ : IsRhoSeparated ρ Γ
  hR : ∀ γ ∈ Γ, 0 < R γ ∧ R γ ≤ 1
  hexc : ∃ κ > 0, ∃ F : Set V, F.Finite ∧ ∀ γ ∈ Γ \ F, R γ = Real.exp (-(κ * ‖γ‖ ^ ρ))
  hσ0 : 0 ≤ σ
  hσ1 : σ ≤ 2 * s
  hdec : ∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : V,
    ‖iteratedFDeriv ℝ n g x‖ + ‖iteratedFDeriv ℝ n (fracLap s g) x‖ ≤
      C * Real.exp (-(c * ‖x‖ ^ δ))

/-- Coefficients with `|c_γ| ≤ B e^{-τ|γ|^η}`. -/
def CoefBound (τ η : ℝ) (Γ : Set V) (cf : Γ → ℂ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ γ : Γ, ‖cf γ‖ ≤ B * Real.exp (-(τ * ‖(γ : V)‖ ^ η))

/-- The synthesis series `∑_γ c_γ R_γ^σ g((x - γ)/R_γ)`. -/
def synth (Γ : Set V) (R : V → ℝ) (g : V → ℂ) (σ : ℝ) (cf : Γ → ℂ) : V → ℂ :=
  fun x => ∑' γ : Γ, cf γ * rescale g γ (R γ) σ x

/-- The series `∑_γ c_γ (-Δ)^s [R_γ^σ g((· - γ)/R_γ)]`. -/
def synthH (s : ℝ) (Γ : Set V) (R : V → ℝ) (g : V → ℂ) (σ : ℝ) (cf : Γ → ℂ) : V → ℂ :=
  fun x => ∑' γ : Γ, cf γ * fracLap s (rescale g γ (R γ) σ) x

lemma synth_smul {Γ : Set V} {R : V → ℝ} {g : V → ℂ} {σ : ℝ} (c : ℂ) (cf : Γ → ℂ) (x : V) :
    synth Γ R g σ (c • cf) x = c * synth Γ R g σ cf x := by
  simp only [synth, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

/-- A smooth function all of whose derivatives decay like `e^{-c|x|^η}` is a Schwartz function. -/
def schwartzOfDecay {η : ℝ} (hη : 0 < η) (f : V → ℂ) (hf : ContDiff ℝ ∞ f)
    (hdec : ∀ n : ℕ, ∃ C c : ℝ, 0 < c ∧ ∀ x : V,
      ‖iteratedFDeriv ℝ n f x‖ ≤ C * Real.exp (-(c * ‖x‖ ^ η))) : 𝓢(V, ℂ) where
  toFun := f
  smooth' := hf
  decay' := by
    intro k n
    obtain ⟨C, c, hc, hC⟩ := hdec n
    obtain ⟨B, hB, hBt⟩ := exists_pow_mul_exp_neg_le hη hc k
    refine ⟨|C| * B, fun x => ?_⟩
    have h1 := hBt ‖x‖ (norm_nonneg x)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
        ≤ ‖x‖ ^ k * (|C| * Real.exp (-(c * ‖x‖ ^ η))) := by
          gcongr
          exact (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      _ = |C| * (‖x‖ ^ k * Real.exp (-(c * ‖x‖ ^ η))) := by ring
      _ ≤ |C| * B := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

lemma seminorm_le_of_decay {η : ℝ} (f : 𝓢(V, ℂ)) (k n : ℕ) {A c B : ℝ} (hA : 0 ≤ A)
    (hB0 : 0 ≤ B) (hB : ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-(c * t ^ η)) ≤ B)
    (hf : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * Real.exp (-(c * ‖x‖ ^ η))) :
    SchwartzMap.seminorm ℂ k n f ≤ A * B := by
  refine SchwartzMap.seminorm_le_bound ℂ k n f (mul_nonneg hA hB0) fun x => ?_
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ ‖x‖ ^ k * (A * Real.exp (-(c * ‖x‖ ^ η))) :=
        mul_le_mul_of_nonneg_left (hf x) (by positivity)
    _ = A * (‖x‖ ^ k * Real.exp (-(c * ‖x‖ ^ η))) := by ring
    _ ≤ A * B := mul_le_mul_of_nonneg_left (hB ‖x‖ (norm_nonneg x)) hA

namespace FamHyp

variable {s ρ η δ τ : ℝ} {Γ : Set V} {R : V → ℝ} {g : 𝓢(V, ℂ)} {σ : ℝ}

lemma ρ1 (h : FamHyp s ρ η δ τ Γ R g σ) : ρ < 1 := by
  linarith [h.hρη, h.hηδ, h.hδ1]

lemma η0 (h : FamHyp s ρ η δ τ Γ R g σ) : 0 < η := h.hρ0.trans h.hρη

lemma countable (h : FamHyp s ρ η δ τ Γ R g σ) : Countable Γ :=
  (countable_of_isRhoSeparated h.hρ0 h.ρ1 h.hΓ).to_subtype

lemma R_pos (h : FamHyp s ρ η δ τ Γ R g σ) (γ : Γ) : 0 < R γ := (h.hR γ γ.2).1

lemma R_le_one (h : FamHyp s ρ η δ τ Γ R g σ) (γ : Γ) : R γ ≤ 1 := (h.hR γ γ.2).2

lemma bound_P (h : FamHyp s ρ η δ τ Γ R g σ) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (γ : Γ) (x : V),
      ‖iteratedFDeriv ℝ n (rescale g γ (R γ) σ) x‖ ≤
        C * R γ ^ (-((n : ℝ) + 2 * s)) * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := h.hdec n
  refine ⟨C, c, hC, hc, fun γ x => ?_⟩
  have hr := h.R_pos γ
  have hr1 := h.R_le_one γ
  rw [iteratedFDeriv_rescale_eq g γ hr σ n x, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have h1 : ‖iteratedFDeriv ℝ n g ((R γ)⁻¹ • (x - γ))‖ ≤
      C * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ)) := by
    have := hb ((R γ)⁻¹ • (x - γ))
    rw [norm_inv_smul_sub _ _ hr] at this
    linarith [norm_nonneg (iteratedFDeriv ℝ n (fracLap s g) ((R γ)⁻¹ • (x - (γ : V))))]
  have h2 : R γ ^ (σ - n) ≤ R γ ^ (-((n : ℝ) + 2 * s)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [h.hσ0, h.hs])
  calc R γ ^ (σ - n) * ‖iteratedFDeriv ℝ n g ((R γ)⁻¹ • (x - γ))‖
      ≤ R γ ^ (-((n : ℝ) + 2 * s)) * (C * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ))) :=
        mul_le_mul h2 h1 (norm_nonneg _) (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

lemma bound_H (h : FamHyp s ρ η δ τ Γ R g σ) (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (γ : Γ) (x : V),
      ‖iteratedFDeriv ℝ n (fracLap s (rescale g γ (R γ) σ)) x‖ ≤
        C * R γ ^ (-((n : ℝ) + 2 * s)) * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := h.hdec n
  refine ⟨C, c, hC, hc, fun γ x => ?_⟩
  have hr := h.R_pos γ
  have hr1 := h.R_le_one γ
  rw [iteratedFDeriv_fracLap_rescale g γ hr σ h.hs.le n x, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have h1 : ‖iteratedFDeriv ℝ n (fracLap s g) ((R γ)⁻¹ • (x - γ))‖ ≤
      C * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ)) := by
    have := hb ((R γ)⁻¹ • (x - γ))
    rw [norm_inv_smul_sub _ _ hr] at this
    linarith [norm_nonneg (iteratedFDeriv ℝ n g ((R γ)⁻¹ • (x - (γ : V))))]
  have h2 : R γ ^ (σ - 2 * s - n) ≤ R γ ^ (-((n : ℝ) + 2 * s)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [h.hσ0])
  calc R γ ^ (σ - 2 * s - n) * ‖iteratedFDeriv ℝ n (fracLap s g) ((R γ)⁻¹ • (x - γ))‖
      ≤ R γ ^ (-((n : ℝ) + 2 * s)) * (C * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ))) :=
        mul_le_mul h2 h1 (norm_nonneg _) (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

lemma contDiff_P (h : FamHyp s ρ η δ τ Γ R g σ) (γ : Γ) :
    ContDiff ℝ ∞ (rescale g γ (R γ) σ) := by
  rw [← coe_rescaleS g γ (h.R_pos γ) σ]
  exact (rescaleS g γ (R γ) σ).smooth ⊤

lemma contDiff_H (h : FamHyp s ρ η δ τ Γ R g σ) (γ : Γ) :
    ContDiff ℝ ∞ (fracLap s (rescale g γ (R γ) σ)) := by
  rw [← coe_rescaleS g γ (h.R_pos γ) σ]
  exact contDiff_fracLap _ h.hs.le

lemma summable_weight (h : FamHyp s ρ η δ τ Γ R g σ) {K : ℝ} (hK : 0 ≤ K) :
    Summable (fun γ : Γ => Real.exp (-(τ * ‖(γ : V)‖ ^ η)) * R γ ^ (-K)) := by
  obtain ⟨κ, hκ, hexc⟩ := h.hexc
  obtain ⟨C, hC⟩ := (lemma_4_8 h.hρ0 h.hρη h.hηδ h.hδ1 h.hΓ h.hR hκ hexc).1 K (τ / 2) hK
    (by linarith [h.hτ])
  have hs := (proposition_4_5 h.hρ0 h.ρ1 h.hρη (by linarith [h.hτ] : (0 : ℝ) < τ / 2)
    h.hΓ).mul_left C
  refine Summable.of_nonneg_of_le (fun γ => mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (h.R_pos γ).le _)) (fun γ => ?_) hs
  have h1 := hC γ γ.2
  calc Real.exp (-(τ * ‖(γ : V)‖ ^ η)) * R γ ^ (-K)
      ≤ Real.exp (-(τ * ‖(γ : V)‖ ^ η)) * (C * Real.exp (τ / 2 * ‖(γ : V)‖ ^ η)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C * Real.exp (-(τ / 2 * ‖(γ : V)‖ ^ η)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

lemma hasSum_weight (h : FamHyp s ρ η δ τ Γ R g σ) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x : V, ∃ S : ℝ,
      HasSum (fun γ : Γ => Real.exp (-(τ * ‖(γ : V)‖ ^ η)) * R γ ^ (-K) *
        Real.exp (-(a * (‖x - γ‖ / R γ) ^ δ))) S ∧ S ≤ C * Real.exp (-(c * ‖x‖ ^ η)) := by
  obtain ⟨κ, hκ, hexc⟩ := h.hexc
  exact (lemma_4_8 h.hρ0 h.hρη h.hηδ h.hδ1 h.hΓ h.hR hκ hexc).2 K τ a hK h.hτ ha

/-- Smoothness, termwise differentiation and pointwise summability of `∑_γ c_γ T_γ`. -/
lemma series_props (h : FamHyp s ρ η δ τ Γ R g σ) (T : Γ → V → ℂ)
    (hT : ∀ γ, ContDiff ℝ ∞ (T γ))
    (hTb : ∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (γ : Γ) (x : V),
      ‖iteratedFDeriv ℝ n (T γ) x‖ ≤
        C * R γ ^ (-((n : ℝ) + 2 * s)) * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ)))
    (cf : Γ → ℂ) (hcf : CoefBound τ η Γ cf) :
    ContDiff ℝ ∞ (fun x => ∑' γ, cf γ * T γ x) ∧
      (∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n (fun x => ∑' γ, cf γ * T γ x) x =
        ∑' γ, cf γ • iteratedFDeriv ℝ n (T γ) x) ∧
      (∀ x : V, Summable (fun γ => cf γ * T γ x)) := by
  obtain ⟨B, hB, hcfB⟩ := hcf
  have hF : ∀ γ, ContDiff ℝ ∞ (fun x => cf γ * T γ x) := fun γ => contDiff_const.mul (hT γ)
  have hD : ∀ (n : ℕ) (γ : Γ) (x : V),
      iteratedFDeriv ℝ n (fun x => cf γ * T γ x) x = cf γ • iteratedFDeriv ℝ n (T γ) x := by
    intro n γ x
    have e : (fun x => cf γ * T γ x) = cf γ • T γ := rfl
    rw [e, iteratedFDeriv_const_smul_apply ((contDiff_infty.1 (hT γ) n).contDiffAt)]
  choose C c hC hc hb using hTb
  set w : ℕ → Γ → ℝ := fun n γ =>
    B * C n * (Real.exp (-(τ * ‖(γ : V)‖ ^ η)) * R γ ^ (-((n : ℝ) + 2 * s))) with hw_def
  have hw : ∀ n, Summable (w n) := fun n =>
    (h.summable_weight (add_nonneg (Nat.cast_nonneg n) (by linarith [h.hs]))).mul_left _
  have hFw : ∀ (n : ℕ) (γ : Γ) (x : V),
      ‖iteratedFDeriv ℝ n (fun x => cf γ * T γ x) x‖ ≤ w n γ := by
    intro n γ x
    have hr := h.R_pos γ
    have hCn := hC n
    rw [hD, norm_smul]
    have hexp : Real.exp (-(c n * (‖x - γ‖ / R γ) ^ δ)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (hc n).le (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hr.le) _)
    calc ‖cf γ‖ * ‖iteratedFDeriv ℝ n (T γ) x‖
        ≤ (B * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) *
          (C n * R γ ^ (-((n : ℝ) + 2 * s)) * Real.exp (-(c n * (‖x - γ‖ / R γ) ^ δ))) :=
          mul_le_mul (hcfB γ) (hb n γ x) (norm_nonneg _) (by positivity)
      _ ≤ (B * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) * (C n * R γ ^ (-((n : ℝ) + 2 * s)) * 1) := by
          gcongr
      _ = w n γ := by simp only [hw_def]; ring
  refine ⟨contDiff_tsum hF (fun k _ => hw k) (fun k γ x _ => hFw k γ x), fun n x => ?_,
    fun x => ?_⟩
  · rw [iteratedFDeriv_tsum_apply hF (fun k _ => hw k) (fun k γ x _ => hFw k γ x) le_top x]
    exact tsum_congr fun γ => hD n γ x
  · refine Summable.of_norm_bounded (hw 0) (fun γ => ?_)
    have := hFw 0 γ x
    rwa [norm_iteratedFDeriv_zero] at this

/-- Sub-exponential decay of the derivatives of `∑_γ c_γ T_γ`, uniformly in the coefficients. -/
lemma series_decay (h : FamHyp s ρ η δ τ Γ R g σ) (T : Γ → V → ℂ)
    (hT : ∀ γ, ContDiff ℝ ∞ (T γ))
    (hTb : ∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (γ : Γ) (x : V),
      ‖iteratedFDeriv ℝ n (T γ) x‖ ≤
        C * R γ ^ (-((n : ℝ) + 2 * s)) * Real.exp (-(c * (‖x - γ‖ / R γ) ^ δ)))
    (n : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (B : ℝ), 0 ≤ B → ∀ (cf : Γ → ℂ),
      (∀ γ : Γ, ‖cf γ‖ ≤ B * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) → ∀ x : V,
        ‖iteratedFDeriv ℝ n (fun x => ∑' γ, cf γ * T γ x) x‖ ≤
          C * B * Real.exp (-(c * ‖x‖ ^ η)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hb⟩ := hTb n
  obtain ⟨c, C₂, hc, hS⟩ := h.hasSum_weight (K := (n : ℝ) + 2 * s)
    (add_nonneg (Nat.cast_nonneg n) (by linarith [h.hs])) hc₁
  refine ⟨C₁ * (|C₂| + 1), c, by positivity, hc, fun B hB cf hcf x => ?_⟩
  rw [(h.series_props T hT hTb cf ⟨B, hB, hcf⟩).2.1 n x]
  obtain ⟨S, hSum, hSle⟩ := hS x
  have hbound : ∀ γ : Γ, ‖cf γ • iteratedFDeriv ℝ n (T γ) x‖ ≤
      (B * C₁) * (Real.exp (-(τ * ‖(γ : V)‖ ^ η)) * R γ ^ (-((n : ℝ) + 2 * s)) *
        Real.exp (-(c₁ * (‖x - γ‖ / R γ) ^ δ))) := by
    intro γ
    have hr := h.R_pos γ
    rw [norm_smul]
    calc ‖cf γ‖ * ‖iteratedFDeriv ℝ n (T γ) x‖
        ≤ (B * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) *
          (C₁ * R γ ^ (-((n : ℝ) + 2 * s)) * Real.exp (-(c₁ * (‖x - γ‖ / R γ) ^ δ))) :=
          mul_le_mul (hcf γ) (hb γ x) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h1 := tsum_of_norm_bounded (hSum.mul_left (B * C₁)) hbound
  calc ‖∑' γ, cf γ • iteratedFDeriv ℝ n (T γ) x‖ ≤ B * C₁ * S := h1
    _ ≤ B * C₁ * (C₂ * Real.exp (-(c * ‖x‖ ^ η))) :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
    _ ≤ B * C₁ * ((|C₂| + 1) * Real.exp (-(c * ‖x‖ ^ η))) := by
        gcongr
        linarith [le_abs_self C₂]
    _ = C₁ * (|C₂| + 1) * B * Real.exp (-(c * ‖x‖ ^ η)) := by ring

lemma synth_add (h : FamHyp s ρ η δ τ Γ R g σ) {cf₁ cf₂ : Γ → ℂ} (h₁ : CoefBound τ η Γ cf₁)
    (h₂ : CoefBound τ η Γ cf₂) (x : V) :
    synth Γ R g σ (cf₁ + cf₂) x = synth Γ R g σ cf₁ x + synth Γ R g σ cf₂ x := by
  simp only [synth, Pi.add_apply, add_mul]
  exact ((h.series_props _ h.contDiff_P h.bound_P cf₁ h₁).2.2 x).tsum_add
    ((h.series_props _ h.contDiff_P h.bound_P cf₂ h₂).2.2 x)

/-- `(-Δ)^s` commutes with the synthesis series. -/
lemma fracLap_synth (h : FamHyp s ρ η δ τ Γ R g σ) (cf : Γ → ℂ) (hcf : CoefBound τ η Γ cf) :
    fracLap s (synth Γ R g σ cf) = synthH s Γ R g σ cf := by
  have := h.countable
  obtain ⟨B, hB, hcfB⟩ := hcf
  have hint : ∀ γ : Γ, Integrable (fun x => cf γ * rescale g γ (R γ) σ x) := by
    intro γ
    rw [← coe_rescaleS g γ (h.R_pos γ) σ]
    exact (rescaleS g γ (R γ) σ).integrable.const_mul (cf γ)
  have hI0 : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun x => norm_nonneg _
  have hsum1 : Summable (fun γ : Γ => ∫ x, ‖cf γ * rescale g γ (R γ) σ x‖) := by
    have hw := (h.summable_weight (K := 0) le_rfl).mul_left (B * ∫ x, ‖g x‖)
    refine Summable.of_nonneg_of_le (fun γ => integral_nonneg fun x => norm_nonneg _)
      (fun γ => ?_) hw
    have hr := h.R_pos γ
    have hr1 := h.R_le_one γ
    simp_rw [norm_mul]
    rw [integral_const_mul, integral_norm_rescale g γ hr σ, neg_zero, Real.rpow_zero, mul_one]
    have hRσ : R γ ^ σ ≤ 1 := Real.rpow_le_one hr.le hr1 h.hσ0
    have hRd : R γ ^ finrank ℝ V ≤ 1 := pow_le_one₀ hr.le hr1
    have hRR : R γ ^ σ * R γ ^ finrank ℝ V * ∫ x, ‖g x‖ ≤ ∫ x, ‖g x‖ := by
      have : R γ ^ σ * R γ ^ finrank ℝ V ≤ 1 := by
        calc R γ ^ σ * R γ ^ finrank ℝ V ≤ 1 * 1 :=
              mul_le_mul hRσ hRd (pow_nonneg hr.le _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le σ) (pow_nonneg hr.le
        (finrank ℝ V))) hI0]
    calc ‖cf γ‖ * (R γ ^ σ * R γ ^ finrank ℝ V * ∫ x, ‖g x‖)
        ≤ (B * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) * ∫ x, ‖g x‖ :=
          mul_le_mul (hcfB γ) hRR (by positivity) (by positivity)
      _ = B * (∫ x, ‖g x‖) * Real.exp (-(τ * ‖(γ : V)‖ ^ η)) := by ring
  have hfour : ∀ ξ, 𝓕 (synth Γ R g σ cf) ξ = ∑' γ, cf γ * 𝓕 (rescale g γ (R γ) σ) ξ := by
    intro ξ
    show 𝓕 (fun x => ∑' γ : Γ, cf γ * rescale g γ (R γ) σ x) ξ = _
    rw [fourier_tsum_eq _ hint hsum1]
    refine tsum_congr fun γ => ?_
    exact congrFun (fourier_smul_fun (cf γ) (rescale g γ (R γ) σ)) ξ
  have hsym : fracSymbol s (synth Γ R g σ cf) =
      fun ξ => ∑' γ, cf γ * fracSymbol s (rescale g γ (R γ) σ) ξ := by
    funext ξ
    simp only [fracSymbol]
    rw [hfour ξ, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    ring
  have hint2 : ∀ γ : Γ, Integrable (fun ξ => cf γ * fracSymbol s (rescale g γ (R γ) σ) ξ) := by
    intro γ
    rw [← coe_rescaleS g γ (h.R_pos γ) σ]
    exact (integrable_fracSymbol _ h.hs.le).const_mul (cf γ)
  have hJ0 : 0 ≤ ∫ ξ, ‖fracSymbol s g ξ‖ := integral_nonneg fun x => norm_nonneg _
  have hsum2 : Summable (fun γ : Γ => ∫ ξ, ‖cf γ * fracSymbol s (rescale g γ (R γ) σ) ξ‖) := by
    have hw := (h.summable_weight (K := 2 * s) (by linarith [h.hs])).mul_left
      (B * ∫ ξ, ‖fracSymbol s g ξ‖)
    refine Summable.of_nonneg_of_le (fun γ => integral_nonneg fun x => norm_nonneg _)
      (fun γ => ?_) hw
    have hr := h.R_pos γ
    have hr1 := h.R_le_one γ
    simp_rw [norm_mul]
    rw [integral_const_mul, integral_norm_fracSymbol_rescale g γ hr σ h.hs.le]
    have hR : R γ ^ (σ - 2 * s) ≤ R γ ^ (-(2 * s)) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [h.hσ0])
    calc ‖cf γ‖ * (R γ ^ (σ - 2 * s) * ∫ ξ, ‖fracSymbol s g ξ‖)
        ≤ (B * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) * (R γ ^ (-(2 * s)) * ∫ ξ, ‖fracSymbol s g ξ‖) :=
          mul_le_mul (hcfB γ) (mul_le_mul_of_nonneg_right hR hJ0) (by positivity) (by positivity)
      _ = B * (∫ ξ, ‖fracSymbol s g ξ‖) *
            (Real.exp (-(τ * ‖(γ : V)‖ ^ η)) * R γ ^ (-(2 * s))) := by ring
  funext x
  show fracLap s (synth Γ R g σ cf) x = ∑' γ : Γ, cf γ * fracLap s (rescale g γ (R γ) σ) x
  rw [fracLap_eq_fourierInv, hsym, fourierInv_tsum_eq _ hint2 hsum2]
  refine tsum_congr fun γ => ?_
  rw [fracLap_eq_fourierInv]
  exact congrFun (fourierInv_smul_fun (cf γ) (fracSymbol s (rescale g γ (R γ) σ))) x

/-- The synthesis series as a Schwartz function. -/
def famS (h : FamHyp s ρ η δ τ Γ R g σ) (cf : Γ → ℂ) (hcf : CoefBound τ η Γ cf) : 𝓢(V, ℂ) :=
  schwartzOfDecay h.η0 (synth Γ R g σ cf) (h.series_props _ h.contDiff_P h.bound_P cf hcf).1
    (fun n => by
      obtain ⟨C, c, -, hc, hdec⟩ := h.series_decay _ h.contDiff_P h.bound_P n
      obtain ⟨B, hB, hcfB⟩ := hcf
      exact ⟨C * B, c, hc, fun x => hdec B hB cf hcfB x⟩)

lemma coe_famS (h : FamHyp s ρ η δ τ Γ R g σ) (cf : Γ → ℂ) (hcf : CoefBound τ η Γ cf) :
    (h.famS cf hcf : V → ℂ) = synth Γ R g σ cf := rfl

end FamHyp

/-! ### Off-diagonal sums -/

lemma exp_mul_mul_exp_neg (a A : ℝ) : Real.exp a * (A * Real.exp (-a)) = A := by
  rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma norm_tsum_le_offdiag {Γ : Set V} (z : V) (u : Γ → ℂ) (W : V → ℝ) (K : ℝ)
    (hW : ∀ γ : Γ, (γ : V) ≠ z → ‖u γ‖ ≤ K * W γ) (hz : ∀ γ : Γ, (γ : V) = z → u γ = 0)
    {S : ℝ} (hS : HasSum (fun x : {x : V // x ∈ Γ ∧ x ≠ z} => W x) S) :
    ‖∑' γ, u γ‖ ≤ K * S := by
  set j : {x : V // x ∈ Γ ∧ x ≠ z} → Γ := fun x => ⟨x.1, x.2.1⟩ with hj_def
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simpa [hj_def] using this
  have hsupp : Function.support u ⊆ Set.range j := by
    intro γ hγ
    have hne : (γ : V) ≠ z := fun hc => hγ (hz γ hc)
    exact ⟨⟨γ, γ.2, hne⟩, rfl⟩
  rw [← hj.tsum_eq hsupp]
  exact tsum_of_norm_bounded (hS.mul_left K) (fun x => hW (j x) x.2.2)

lemma norm_tsum_sub_le_offdiag {Γ : Set V} (z : V) (hz : z ∈ Γ) (u : Γ → ℂ) (hu : Summable u)
    (a : ℂ) (hdiag : u ⟨z, hz⟩ = a) (W : V → ℝ) (K : ℝ)
    (hW : ∀ γ : Γ, (γ : V) ≠ z → ‖u γ‖ ≤ K * W γ)
    {S : ℝ} (hS : HasSum (fun x : {x : V // x ∈ Γ ∧ x ≠ z} => W x) S) :
    ‖∑' γ, u γ - a‖ ≤ K * S := by
  classical
  rw [hu.tsum_eq_add_tsum_ite ⟨z, hz⟩, hdiag, add_sub_cancel_left]
  refine norm_tsum_le_offdiag z _ W K (fun γ hγ => ?_) (fun γ hγ => ?_) hS
  · have : γ ≠ ⟨z, hz⟩ := fun hc => hγ (by rw [hc])
    simp only [this, ↓reduceIte]
    exact hW γ hγ
  · have : γ = ⟨z, hz⟩ := Subtype.ext hγ
    simp only [this, ↓reduceIte]

/-! ### Coefficient bounds for elements of `X_{τ,L}` -/

section Coef

variable {τ L η ρ : ℝ} {Λ M : Set V}

lemma coefΛ (hL : 0 ≤ L) {P : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M) (x : Λ) :
    ‖P.1 x‖ ≤ xNorm τ L η ρ Λ M P * Real.exp (-(τ * ‖(x : V)‖ ^ η)) := by
  refine (norm_fst_le hP x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (xNorm_nonneg _))
  have : 0 ≤ L * ‖(x : V)‖ ^ ρ := mul_nonneg hL (Real.rpow_nonneg (norm_nonneg _) _)
  linarith

lemma cbΛ (hL : 0 ≤ L) {P : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M) :
    CoefBound τ η Λ P.1 :=
  ⟨_, xNorm_nonneg _, coefΛ hL hP⟩

lemma cbM {P : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M) : CoefBound τ η M P.2 :=
  ⟨_, xNorm_nonneg _, norm_snd_le hP⟩

lemma xNorm_sub_le {P Q : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M)
    (hQ : Q ∈ XSpace τ L η ρ Λ M) :
    xNorm τ L η ρ Λ M (P - Q) ≤ xNorm τ L η ρ Λ M P + xNorm τ L η ρ Λ M Q := by
  rw [sub_eq_add_neg, ← xNorm_neg (τ := τ) (L := L) (η := η) (ρ := ρ) Q]
  exact xNorm_add_le hP (Submodule.neg_mem _ hQ)

end Coef

/-! ### The data of the proof of Theorem 4.7 -/

/-- The objects fixed in the proof of Theorem 4.7: the profiles `φ, ψ` of Proposition 4.2, the
radii `r_λ, t_μ` of Lemma 4.9 (with `a = c₀`), and the constants. -/
structure IData (s ρ η τ L : ℝ) (Λ M : Set V) where
  δ : ℝ
  φ : 𝓢(V, ℂ)
  ψ : 𝓢(V, ℂ)
  r : V → ℝ
  t : V → ℝ
  C₀ : ℝ
  c₀ : ℝ
  ε : ℝ
  hs : 0 < s
  hρ0 : 0 < ρ
  hρη : ρ < η
  hηδ : η < δ
  hδ1 : δ < 1
  hτ : 0 < τ
  hL : 0 < L
  hΛ : IsRhoSeparated ρ Λ
  hM : IsRhoSeparated ρ M
  hφ0 : φ 0 = 1
  hLφ0 : fracLap s φ 0 = 0
  hψ0 : ψ 0 = 0
  hLψ0 : fracLap s ψ 0 = 1
  hdec : ∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : V,
    ‖iteratedFDeriv ℝ n φ x‖ + ‖iteratedFDeriv ℝ n ψ x‖ +
      ‖iteratedFDeriv ℝ n (fracLap s φ) x‖ + ‖iteratedFDeriv ℝ n (fracLap s ψ) x‖ ≤
        C * Real.exp (-(c * ‖x‖ ^ δ))
  hC₀ : 0 < C₀
  hc₀ : 0 < c₀
  h0 : ∀ x : V, ‖φ x‖ + ‖ψ x‖ + ‖fracLap s φ x‖ + ‖fracLap s ψ x‖ ≤
    C₀ * Real.exp (-(c₀ * ‖x‖ ^ δ))
  hr : ∀ x ∈ Λ, 0 < r x ∧ r x ≤ 1
  ht : ∀ x ∈ M, 0 < t x ∧ t x ≤ 1
  hrexc : ∃ κ > 0, ∃ F : Set V, F.Finite ∧ ∀ x ∈ Λ \ F, r x = Real.exp (-(κ * ‖x‖ ^ ρ))
  htexc : ∃ κ > 0, ∃ F : Set V, F.Finite ∧ ∀ x ∈ M \ F, t x = Real.exp (-(κ * ‖x‖ ^ ρ))
  hε0 : 0 ≤ ε
  hεC : 8 * C₀ * ε ≤ 1
  h410 : ∀ x' ∈ Λ, ∃ S : ℝ,
    HasSum (fun x : {x : V // x ∈ Λ ∧ x ≠ x'} =>
      Real.exp ((τ * ‖x'‖ ^ η + L * ‖x'‖ ^ ρ) - (τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) *
        r x ^ (-(2 * s)) * Real.exp (-(c₀ * (‖x' - x‖ / r x) ^ δ))) S ∧ S ≤ ε
  h411 : ∀ y' ∈ M, ∃ S : ℝ,
    HasSum (fun y : {y : V // y ∈ M ∧ y ≠ y'} =>
      Real.exp (τ * ‖y'‖ ^ η - τ * ‖(y : V)‖ ^ η) *
        Real.exp (-(c₀ * (‖y' - y‖ / t y) ^ δ))) S ∧ S ≤ ε
  h412 : ∀ y ∈ M, ∃ S : ℝ,
    HasSum (fun x : {x : V // x ∈ Λ ∧ x ≠ y} =>
      Real.exp (τ * ‖y‖ ^ η - (τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) *
        r x ^ (-(2 * s)) * Real.exp (-(c₀ * (‖y - x‖ / r x) ^ δ))) S ∧ S ≤ ε
  h413 : ∀ x ∈ Λ, ∃ S : ℝ,
    HasSum (fun y : {y : V // y ∈ M ∧ y ≠ x} =>
      Real.exp ((τ * ‖x‖ ^ η + L * ‖x‖ ^ ρ) - τ * ‖(y : V)‖ ^ η) *
        t y ^ (2 * s) * Real.exp (-(c₀ * (‖x - y‖ / t y) ^ δ))) S ∧ S ≤ ε

namespace IData

variable {s ρ η τ L : ℝ} {Λ M : Set V} (D : IData s ρ η τ L Λ M)

lemma famΛ : FamHyp s ρ η D.δ τ Λ D.r D.φ 0 :=
  { hs := D.hs, hρ0 := D.hρ0, hρη := D.hρη, hηδ := D.hηδ, hδ1 := D.hδ1, hτ := D.hτ,
    hΓ := D.hΛ, hR := D.hr, hexc := D.hrexc, hσ0 := le_rfl, hσ1 := by linarith [D.hs],
    hdec := fun n => by
      obtain ⟨C, c, hC, hc, hb⟩ := D.hdec n
      refine ⟨C, c, hC, hc, fun x => ?_⟩
      have := hb x
      linarith [norm_nonneg (iteratedFDeriv ℝ n D.ψ x),
        norm_nonneg (iteratedFDeriv ℝ n (fracLap s D.ψ) x)] }

lemma famM : FamHyp s ρ η D.δ τ M D.t D.ψ (2 * s) :=
  { hs := D.hs, hρ0 := D.hρ0, hρη := D.hρη, hηδ := D.hηδ, hδ1 := D.hδ1, hτ := D.hτ,
    hΓ := D.hM, hR := D.ht, hexc := D.htexc, hσ0 := by linarith [D.hs], hσ1 := le_rfl,
    hdec := fun n => by
      obtain ⟨C, c, hC, hc, hb⟩ := D.hdec n
      refine ⟨C, c, hC, hc, fun x => ?_⟩
      have := hb x
      linarith [norm_nonneg (iteratedFDeriv ℝ n D.φ x),
        norm_nonneg (iteratedFDeriv ℝ n (fracLap s D.φ) x)] }

/-- The `Λ`-part of the synthesis operator, `∑_λ α(λ) φ_λ`. -/
def SΛ (p : XSpace τ L η ρ Λ M) : 𝓢(V, ℂ) := D.famΛ.famS _ (cbΛ D.hL.le p.2)

/-- The `M`-part of the synthesis operator, `∑_μ β(μ) ψ_μ`. -/
def SM (p : XSpace τ L η ρ Λ M) : 𝓢(V, ℂ) := D.famM.famS _ (cbM p.2)

/-- The synthesis operator `P(α,β) = ∑_λ α(λ) φ_λ + ∑_μ β(μ) ψ_μ`. -/
def Psch (p : XSpace τ L η ρ Λ M) : 𝓢(V, ℂ) := D.SΛ p + D.SM p

lemma Psch_apply (p : XSpace τ L η ρ Λ M) (x : V) :
    D.Psch p x = synth Λ D.r D.φ 0 (p : (Λ → ℂ) × (M → ℂ)).1 x +
      synth M D.t D.ψ (2 * s) (p : (Λ → ℂ) × (M → ℂ)).2 x := rfl

/-- The synthesis operator as a linear map. -/
def PLin : XSpace τ L η ρ Λ M →ₗ[ℂ] 𝓢(V, ℂ) where
  toFun := D.Psch
  map_add' p q := by
    ext x
    show D.Psch (p + q) x = D.Psch p x + D.Psch q x
    rw [D.Psch_apply, D.Psch_apply, D.Psch_apply]
    have e1 : ((p + q : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)).1 =
        (p : (Λ → ℂ) × (M → ℂ)).1 + (q : (Λ → ℂ) × (M → ℂ)).1 := rfl
    have e2 : ((p + q : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)).2 =
        (p : (Λ → ℂ) × (M → ℂ)).2 + (q : (Λ → ℂ) × (M → ℂ)).2 := rfl
    rw [e1, e2, D.famΛ.synth_add (cbΛ D.hL.le p.2) (cbΛ D.hL.le q.2),
      D.famM.synth_add (cbM p.2) (cbM q.2)]
    ring
  map_smul' c p := by
    ext x
    show D.Psch (c • p) x = c • D.Psch p x
    rw [D.Psch_apply, D.Psch_apply]
    have e1 : ((c • p : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)).1 =
        c • (p : (Λ → ℂ) × (M → ℂ)).1 := rfl
    have e2 : ((c • p : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)).2 =
        c • (p : (Λ → ℂ) × (M → ℂ)).2 := rfl
    rw [e1, e2, synth_smul, synth_smul, smul_eq_mul]
    ring

lemma coe_PLin (p : XSpace τ L η ρ Λ M) :
    (D.PLin p : V → ℂ) = synth Λ D.r D.φ 0 (p : (Λ → ℂ) × (M → ℂ)).1 +
      synth M D.t D.ψ (2 * s) (p : (Λ → ℂ) × (M → ℂ)).2 := rfl

lemma fracLap_PLin (p : XSpace τ L η ρ Λ M) :
    fracLap s (D.PLin p) = synthH s Λ D.r D.φ 0 (p : (Λ → ℂ) × (M → ℂ)).1 +
      synthH s M D.t D.ψ (2 * s) (p : (Λ → ℂ) × (M → ℂ)).2 := by
  have e : (D.PLin p : V → ℂ) = (D.SΛ p : V → ℂ) + (D.SM p : V → ℂ) := rfl
  rw [e, fracLap_add _ _ D.hs.le]
  have e1 : (D.SΛ p : V → ℂ) = synth Λ D.r D.φ 0 (p : (Λ → ℂ) × (M → ℂ)).1 := rfl
  have e2 : (D.SM p : V → ℂ) = synth M D.t D.ψ (2 * s) (p : (Λ → ℂ) × (M → ℂ)).2 := rfl
  rw [e1, e2, D.famΛ.fracLap_synth _ (cbΛ D.hL.le p.2), D.famM.fracLap_synth _ (cbM p.2)]

/-! #### The trace estimates (the error operator `E`) -/

lemma trace_fst {P : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M) (x : Λ) :
    ‖synth Λ D.r D.φ 0 P.1 x + synth M D.t D.ψ (2 * s) P.2 x - P.1 x‖ ≤
      2 * D.C₀ * D.ε * xNorm τ L η ρ Λ M P *
        Real.exp (-(τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) := by
  set N := xNorm τ L η ρ Λ M P with hN_def
  have hN : 0 ≤ N := xNorm_nonneg _
  have hC₀ := D.hC₀
  set Ex := Real.exp (-(τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ)) with hEx
  have hEx0 : 0 < Ex := Real.exp_pos _
  obtain ⟨S1, hS1, hS1le⟩ := D.h410 x x.2
  obtain ⟨S2, hS2, hS2le⟩ := D.h413 x x.2
  -- from `Λ` to `Λ`
  have hA : ‖(∑' γ : Λ, P.1 γ * rescale D.φ γ (D.r γ) 0 x) - P.1 x‖ ≤ (N * D.C₀ * Ex) * S1 := by
    have hsum := (D.famΛ.series_props _ D.famΛ.contDiff_P D.famΛ.bound_P P.1
      (cbΛ D.hL.le hP)).2.2 x
    refine norm_tsum_sub_le_offdiag (x : V) x.2 _ hsum (P.1 x) ?_
      (fun v => Real.exp ((τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) - (τ * ‖v‖ ^ η + L * ‖v‖ ^ ρ)) *
        D.r v ^ (-(2 * s)) * Real.exp (-(D.c₀ * (‖(x : V) - v‖ / D.r v) ^ D.δ)))
      (N * D.C₀ * Ex) ?_ hS1
    · show P.1 x * rescale D.φ (x : V) (D.r x) 0 x = P.1 x
      simp only [rescale, sub_self, smul_zero, Real.rpow_zero, D.hφ0, Complex.ofReal_one,
        mul_one]
    · intro γ hγ
      have hr := (D.hr γ γ.2).1
      have hr1 := (D.hr γ γ.2).2
      have hc := norm_fst_le hP γ
      have hφb : ‖rescale D.φ γ (D.r γ) 0 x‖ ≤
          D.C₀ * Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.r γ) ^ D.δ)) := by
        rw [norm_rescale_apply _ _ hr, Real.rpow_zero, one_mul]
        have := D.h0 ((D.r γ)⁻¹ • ((x : V) - γ))
        rw [norm_inv_smul_sub _ _ hr] at this
        linarith [norm_nonneg (D.ψ ((D.r γ)⁻¹ • ((x : V) - γ))),
          norm_nonneg (fracLap s D.φ ((D.r γ)⁻¹ • ((x : V) - γ))),
          norm_nonneg (fracLap s D.ψ ((D.r γ)⁻¹ • ((x : V) - γ)))]
      have hrs : 1 ≤ D.r γ ^ (-(2 * s)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by linarith [D.hs])
      have hexp : Ex * Real.exp ((τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) -
          (τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ)) =
          Real.exp (-(τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ)) := by
        rw [hEx, ← Real.exp_add]
        congr 1
        ring
      rw [norm_mul]
      calc ‖P.1 γ‖ * ‖rescale D.φ γ (D.r γ) 0 x‖
          ≤ (N * Real.exp (-(τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ))) *
            (D.C₀ * Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.r γ) ^ D.δ))) :=
            mul_le_mul hc hφb (norm_nonneg _) (by positivity)
        _ ≤ (N * Real.exp (-(τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ))) *
            (D.C₀ * Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.r γ) ^ D.δ))) *
              D.r γ ^ (-(2 * s)) :=
            le_mul_of_one_le_right (by positivity) hrs
        _ = (N * D.C₀ * Ex) * (Real.exp ((τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) -
              (τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ)) * D.r γ ^ (-(2 * s)) *
              Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.r γ) ^ D.δ))) := by
            rw [← hexp]
            ring
  -- from `M` to `Λ`
  have hB : ‖∑' γ : M, P.2 γ * rescale D.ψ γ (D.t γ) (2 * s) x‖ ≤ (N * D.C₀ * Ex) * S2 := by
    refine norm_tsum_le_offdiag (x : V) _
      (fun v => Real.exp ((τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) - τ * ‖v‖ ^ η) *
        D.t v ^ (2 * s) * Real.exp (-(D.c₀ * (‖(x : V) - v‖ / D.t v) ^ D.δ)))
      (N * D.C₀ * Ex) ?_ ?_ hS2
    · intro γ hγ
      have ht := (D.ht γ γ.2).1
      have hc := norm_snd_le hP γ
      have hψb : ‖rescale D.ψ γ (D.t γ) (2 * s) x‖ ≤
          D.t γ ^ (2 * s) * (D.C₀ * Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.t γ) ^ D.δ))) := by
        rw [norm_rescale_apply _ _ ht]
        have := D.h0 ((D.t γ)⁻¹ • ((x : V) - γ))
        rw [norm_inv_smul_sub _ _ ht] at this
        have hle : ‖D.ψ ((D.t γ)⁻¹ • ((x : V) - γ))‖ ≤
            D.C₀ * Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.t γ) ^ D.δ)) := by
          linarith [norm_nonneg (D.φ ((D.t γ)⁻¹ • ((x : V) - γ))),
            norm_nonneg (fracLap s D.φ ((D.t γ)⁻¹ • ((x : V) - γ))),
            norm_nonneg (fracLap s D.ψ ((D.t γ)⁻¹ • ((x : V) - γ)))]
        exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le _)
      have hexp : Ex * Real.exp ((τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) - τ * ‖(γ : V)‖ ^ η) =
          Real.exp (-(τ * ‖(γ : V)‖ ^ η)) := by
        rw [hEx, ← Real.exp_add]
        congr 1
        ring
      rw [norm_mul]
      calc ‖P.2 γ‖ * ‖rescale D.ψ γ (D.t γ) (2 * s) x‖
          ≤ (N * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) *
            (D.t γ ^ (2 * s) * (D.C₀ * Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.t γ) ^ D.δ)))) :=
            mul_le_mul hc hψb (norm_nonneg _) (by positivity)
        _ = (N * D.C₀ * Ex) * (Real.exp ((τ * ‖(x : V)‖ ^ η + L * ‖(x : V)‖ ^ ρ) -
              τ * ‖(γ : V)‖ ^ η) * D.t γ ^ (2 * s) *
              Real.exp (-(D.c₀ * (‖(x : V) - γ‖ / D.t γ) ^ D.δ))) := by
            rw [← hexp]
            ring
    · intro γ hγ
      show P.2 γ * rescale D.ψ γ (D.t γ) (2 * s) x = 0
      simp only [rescale, hγ, sub_self, smul_zero, D.hψ0, mul_zero]
  have e : synth Λ D.r D.φ 0 P.1 x + synth M D.t D.ψ (2 * s) P.2 x - P.1 x =
      ((∑' γ : Λ, P.1 γ * rescale D.φ γ (D.r γ) 0 x) - P.1 x) +
        ∑' γ : M, P.2 γ * rescale D.ψ γ (D.t γ) (2 * s) x := by
    simp only [synth]
    ring
  rw [e]
  calc _ ≤ (N * D.C₀ * Ex) * S1 + (N * D.C₀ * Ex) * S2 :=
        (norm_add_le _ _).trans (add_le_add hA hB)
    _ ≤ (N * D.C₀ * Ex) * D.ε + (N * D.C₀ * Ex) * D.ε := by gcongr
    _ = 2 * D.C₀ * D.ε * N * Ex := by ring

lemma trace_snd {P : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M) (y : M) :
    ‖synthH s Λ D.r D.φ 0 P.1 y + synthH s M D.t D.ψ (2 * s) P.2 y - P.2 y‖ ≤
      2 * D.C₀ * D.ε * xNorm τ L η ρ Λ M P * Real.exp (-(τ * ‖(y : V)‖ ^ η)) := by
  set N := xNorm τ L η ρ Λ M P with hN_def
  have hN : 0 ≤ N := xNorm_nonneg _
  have hC₀ := D.hC₀
  set Ey := Real.exp (-(τ * ‖(y : V)‖ ^ η)) with hEy
  have hEy0 : 0 < Ey := Real.exp_pos _
  obtain ⟨S1, hS1, hS1le⟩ := D.h412 y y.2
  obtain ⟨S2, hS2, hS2le⟩ := D.h411 y y.2
  -- from `Λ` to `M`
  have hA : ‖∑' γ : Λ, P.1 γ * fracLap s (rescale D.φ γ (D.r γ) 0) y‖ ≤
      (N * D.C₀ * Ey) * S1 := by
    refine norm_tsum_le_offdiag (y : V) _
      (fun v => Real.exp (τ * ‖(y : V)‖ ^ η - (τ * ‖v‖ ^ η + L * ‖v‖ ^ ρ)) *
        D.r v ^ (-(2 * s)) * Real.exp (-(D.c₀ * (‖(y : V) - v‖ / D.r v) ^ D.δ)))
      (N * D.C₀ * Ey) ?_ ?_ hS1
    · intro γ hγ
      have hr := (D.hr γ γ.2).1
      have hc := norm_fst_le hP γ
      have hb : ‖fracLap s (rescale D.φ γ (D.r γ) 0) y‖ ≤
          D.r γ ^ (-(2 * s)) * (D.C₀ * Real.exp (-(D.c₀ * (‖(y : V) - γ‖ / D.r γ) ^ D.δ))) := by
        rw [fracLap_rescale_apply _ _ hr _ D.hs.le, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), zero_sub]
        have := D.h0 ((D.r γ)⁻¹ • ((y : V) - γ))
        rw [norm_inv_smul_sub _ _ hr] at this
        have hle : ‖fracLap s D.φ ((D.r γ)⁻¹ • ((y : V) - γ))‖ ≤
            D.C₀ * Real.exp (-(D.c₀ * (‖(y : V) - γ‖ / D.r γ) ^ D.δ)) := by
          linarith [norm_nonneg (D.φ ((D.r γ)⁻¹ • ((y : V) - γ))),
            norm_nonneg (D.ψ ((D.r γ)⁻¹ • ((y : V) - γ))),
            norm_nonneg (fracLap s D.ψ ((D.r γ)⁻¹ • ((y : V) - γ)))]
        exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr.le _)
      have hexp : Ey * Real.exp (τ * ‖(y : V)‖ ^ η - (τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ)) =
          Real.exp (-(τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ)) := by
        rw [hEy, ← Real.exp_add]
        congr 1
        ring
      rw [norm_mul]
      calc ‖P.1 γ‖ * ‖fracLap s (rescale D.φ γ (D.r γ) 0) y‖
          ≤ (N * Real.exp (-(τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ))) *
            (D.r γ ^ (-(2 * s)) *
              (D.C₀ * Real.exp (-(D.c₀ * (‖(y : V) - γ‖ / D.r γ) ^ D.δ)))) :=
            mul_le_mul hc hb (norm_nonneg _) (by positivity)
        _ = (N * D.C₀ * Ey) * (Real.exp (τ * ‖(y : V)‖ ^ η -
              (τ * ‖(γ : V)‖ ^ η + L * ‖(γ : V)‖ ^ ρ)) * D.r γ ^ (-(2 * s)) *
              Real.exp (-(D.c₀ * (‖(y : V) - γ‖ / D.r γ) ^ D.δ))) := by
            rw [← hexp]
            ring
    · intro γ hγ
      have hr := (D.hr γ γ.2).1
      show P.1 γ * fracLap s (rescale D.φ γ (D.r γ) 0) y = 0
      rw [fracLap_rescale_apply _ _ hr _ D.hs.le, hγ, sub_self, smul_zero, D.hLφ0, mul_zero,
        mul_zero]
  -- from `M` to `M`
  have hB : ‖(∑' γ : M, P.2 γ * fracLap s (rescale D.ψ γ (D.t γ) (2 * s)) y) - P.2 y‖ ≤
      (N * D.C₀ * Ey) * S2 := by
    have hsum := (D.famM.series_props _ D.famM.contDiff_H D.famM.bound_H P.2 (cbM hP)).2.2 y
    refine norm_tsum_sub_le_offdiag (y : V) y.2 _ hsum (P.2 y) ?_
      (fun v => Real.exp (τ * ‖(y : V)‖ ^ η - τ * ‖v‖ ^ η) *
        Real.exp (-(D.c₀ * (‖(y : V) - v‖ / D.t v) ^ D.δ)))
      (N * D.C₀ * Ey) ?_ hS2
    · have ht := (D.ht y y.2).1
      show P.2 y * fracLap s (rescale D.ψ (y : V) (D.t y) (2 * s)) y = P.2 y
      rw [fracLap_rescale_apply _ _ ht _ D.hs.le, sub_self, sub_self, smul_zero, D.hLψ0,
        Real.rpow_zero]
      simp
    · intro γ hγ
      have ht := (D.ht γ γ.2).1
      have hc := norm_snd_le hP γ
      have hb : ‖fracLap s (rescale D.ψ γ (D.t γ) (2 * s)) y‖ ≤
          D.C₀ * Real.exp (-(D.c₀ * (‖(y : V) - γ‖ / D.t γ) ^ D.δ)) := by
        rw [fracLap_rescale_apply _ _ ht _ D.hs.le, sub_self, Real.rpow_zero,
          Complex.ofReal_one, one_mul]
        have := D.h0 ((D.t γ)⁻¹ • ((y : V) - γ))
        rw [norm_inv_smul_sub _ _ ht] at this
        linarith [norm_nonneg (D.φ ((D.t γ)⁻¹ • ((y : V) - γ))),
          norm_nonneg (D.ψ ((D.t γ)⁻¹ • ((y : V) - γ))),
          norm_nonneg (fracLap s D.φ ((D.t γ)⁻¹ • ((y : V) - γ)))]
      have hexp : Ey * Real.exp (τ * ‖(y : V)‖ ^ η - τ * ‖(γ : V)‖ ^ η) =
          Real.exp (-(τ * ‖(γ : V)‖ ^ η)) := by
        rw [hEy, ← Real.exp_add]
        congr 1
        ring
      rw [norm_mul]
      calc ‖P.2 γ‖ * ‖fracLap s (rescale D.ψ γ (D.t γ) (2 * s)) y‖
          ≤ (N * Real.exp (-(τ * ‖(γ : V)‖ ^ η))) *
            (D.C₀ * Real.exp (-(D.c₀ * (‖(y : V) - γ‖ / D.t γ) ^ D.δ))) :=
            mul_le_mul hc hb (norm_nonneg _) (by positivity)
        _ = (N * D.C₀ * Ey) * (Real.exp (τ * ‖(y : V)‖ ^ η - τ * ‖(γ : V)‖ ^ η) *
              Real.exp (-(D.c₀ * (‖(y : V) - γ‖ / D.t γ) ^ D.δ))) := by
            rw [← hexp]
            ring
  have e : synthH s Λ D.r D.φ 0 P.1 y + synthH s M D.t D.ψ (2 * s) P.2 y - P.2 y =
      (∑' γ : Λ, P.1 γ * fracLap s (rescale D.φ γ (D.r γ) 0) y) +
        ((∑' γ : M, P.2 γ * fracLap s (rescale D.ψ γ (D.t γ) (2 * s)) y) - P.2 y) := by
    simp only [synthH]
    ring
  rw [e]
  calc _ ≤ (N * D.C₀ * Ey) * S1 + (N * D.C₀ * Ey) * S2 :=
        (norm_add_le _ _).trans (add_le_add hA hB)
    _ ≤ (N * D.C₀ * Ey) * D.ε + (N * D.C₀ * Ey) * D.ε := by gcongr
    _ = 2 * D.C₀ * D.ε * N * Ey := by ring

/-- The error operator `E = 𝒯 P - I`, `𝒯 f = (f|_Λ, (-Δ)^s f|_M)`. -/
def Emap (p : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ) :=
  (fun x => D.PLin p x - (p : (Λ → ℂ) × (M → ℂ)).1 x,
    fun y => fracLap s (D.PLin p) y - (p : (Λ → ℂ) × (M → ℂ)).2 y)

lemma Emap_fst_bound (p : XSpace τ L η ρ Λ M) (x : Λ) :
    weightΛ τ L η ρ (x : V) * ‖(D.Emap p).1 x‖ ≤ 2 * D.C₀ * D.ε * xNorm τ L η ρ Λ M p := by
  have h := D.trace_fst p.2 x
  have e : (D.Emap p).1 x = synth Λ D.r D.φ 0 (p : (Λ → ℂ) × (M → ℂ)).1 x +
      synth M D.t D.ψ (2 * s) (p : (Λ → ℂ) × (M → ℂ)).2 x - (p : (Λ → ℂ) × (M → ℂ)).1 x := rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (weightΛ_pos _ _ _ _ _).le).trans (le_of_eq ?_)
  rw [weightΛ]
  exact exp_mul_mul_exp_neg _ _

lemma Emap_snd_bound (p : XSpace τ L η ρ Λ M) (y : M) :
    weightM τ η (y : V) * ‖(D.Emap p).2 y‖ ≤ 2 * D.C₀ * D.ε * xNorm τ L η ρ Λ M p := by
  have h := D.trace_snd p.2 y
  have e : (D.Emap p).2 y = synthH s Λ D.r D.φ 0 (p : (Λ → ℂ) × (M → ℂ)).1 y +
      synthH s M D.t D.ψ (2 * s) (p : (Λ → ℂ) × (M → ℂ)).2 y - (p : (Λ → ℂ) × (M → ℂ)).2 y := by
    show fracLap s (D.PLin p) y - _ = _
    rw [D.fracLap_PLin p]
    rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (weightM_pos _ _ _).le).trans (le_of_eq ?_)
  rw [weightM]
  exact exp_mul_mul_exp_neg _ _

lemma Emap_mem (p : XSpace τ L η ρ Λ M) : D.Emap p ∈ XSpace τ L η ρ Λ M :=
  mem_XSpace_iff.2 ⟨⟨_, by rintro _ ⟨x, rfl⟩; exact D.Emap_fst_bound p x⟩,
    ⟨_, by rintro _ ⟨y, rfl⟩; exact D.Emap_snd_bound p y⟩⟩

lemma xNorm_Emap_le (p : XSpace τ L η ρ Λ M) :
    xNorm τ L η ρ Λ M (D.Emap p) ≤ (1 / 2) * xNorm τ L η ρ Λ M p := by
  have hN := xNorm_nonneg (τ := τ) (L := L) (η := η) (ρ := ρ) (p : (Λ → ℂ) × (M → ℂ))
  have hC₀ := D.hC₀
  have hε0 := D.hε0
  have hA : 0 ≤ 2 * D.C₀ * D.ε * xNorm τ L η ρ Λ M p := by positivity
  calc xNorm τ L η ρ Λ M (D.Emap p)
      ≤ 2 * D.C₀ * D.ε * xNorm τ L η ρ Λ M p + 2 * D.C₀ * D.ε * xNorm τ L η ρ Λ M p :=
        xNorm_le hA hA (D.Emap_fst_bound p) (D.Emap_snd_bound p)
    _ ≤ (1 / 2) * xNorm τ L η ρ Λ M p := by
        nlinarith [mul_nonneg (sub_nonneg.2 D.hεC) hN]

/-- The error operator as a linear map on `X_{τ,L}`. -/
def ELin : XSpace τ L η ρ Λ M →ₗ[ℂ] XSpace τ L η ρ Λ M where
  toFun p := ⟨D.Emap p, D.Emap_mem p⟩
  map_add' p q := by
    apply Subtype.ext
    have h1 : ∀ x, D.PLin (p + q) x = D.PLin p x + D.PLin q x := fun x => by
      rw [map_add]
      rfl
    have h2 : ∀ y, fracLap s (D.PLin (p + q)) y =
        fracLap s (D.PLin p) y + fracLap s (D.PLin q) y := by
      intro y
      have : (D.PLin (p + q) : V → ℂ) = (D.PLin p : V → ℂ) + D.PLin q := funext h1
      rw [this, fracLap_add _ _ D.hs.le]
      rfl
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · change D.PLin (p + q) x - ((p : (Λ → ℂ) × (M → ℂ)).1 x + (q : (Λ → ℂ) × (M → ℂ)).1 x) =
        (D.PLin p x - (p : (Λ → ℂ) × (M → ℂ)).1 x) + (D.PLin q x - (q : (Λ → ℂ) × (M → ℂ)).1 x)
      rw [h1]
      ring
    · change fracLap s (D.PLin (p + q)) y -
          ((p : (Λ → ℂ) × (M → ℂ)).2 y + (q : (Λ → ℂ) × (M → ℂ)).2 y) =
        (fracLap s (D.PLin p) y - (p : (Λ → ℂ) × (M → ℂ)).2 y) +
          (fracLap s (D.PLin q) y - (q : (Λ → ℂ) × (M → ℂ)).2 y)
      rw [h2]
      ring
  map_smul' c p := by
    apply Subtype.ext
    have h1 : ∀ x, D.PLin (c • p) x = c * D.PLin p x := fun x => by
      rw [map_smul]
      rfl
    have h2 : ∀ y, fracLap s (D.PLin (c • p)) y = c * fracLap s (D.PLin p) y := by
      intro y
      have : (D.PLin (c • p) : V → ℂ) = c • (D.PLin p : V → ℂ) := funext h1
      rw [this, fracLap_smul]
      rfl
    refine Prod.ext (funext fun x => ?_) (funext fun y => ?_)
    · change D.PLin (c • p) x - c * (p : (Λ → ℂ) × (M → ℂ)).1 x =
        c * (D.PLin p x - (p : (Λ → ℂ) × (M → ℂ)).1 x)
      rw [h1]
      ring
    · change fracLap s (D.PLin (c • p)) y - c * (p : (Λ → ℂ) × (M → ℂ)).2 y =
        c * (fracLap s (D.PLin p) y - (p : (Λ → ℂ) × (M → ℂ)).2 y)
      rw [h2]
      ring

lemma xNorm_ELin (q : XSpace τ L η ρ Λ M) :
    xNorm τ L η ρ Λ M (D.ELin q : (Λ → ℂ) × (M → ℂ)) ≤
      (1 / 2) * xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)) :=
  D.xNorm_Emap_le q

/-- `I + E` on `X_{τ,L}`. -/
def Aop : XSpace τ L η ρ Λ M →ₗ[ℂ] XSpace τ L η ρ Λ M := LinearMap.id + D.ELin

lemma Aop_injective : Function.Injective D.Aop := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  have h0 : q + D.ELin q = 0 := hq
  have h1 : q = -(D.ELin q) := eq_neg_of_add_eq_zero_left h0
  have h2 : xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)) ≤
      (1 / 2) * xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)) := by
    calc xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ))
        = xNorm τ L η ρ Λ M ((-(D.ELin q) : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)) := by
          rw [← h1]
      _ = xNorm τ L η ρ Λ M (-((D.ELin q : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ))) := rfl
      _ = xNorm τ L η ρ Λ M ((D.ELin q : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)) :=
          xNorm_neg _
      _ ≤ _ := D.xNorm_ELin q
  have h3 : xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)) ≤ 0 := by
    linarith [xNorm_nonneg (τ := τ) (L := L) (η := η) (ρ := ρ) (q : (Λ → ℂ) × (M → ℂ))]
  exact Subtype.ext (eq_zero_of_xNorm_le q.2 h3)

lemma Aop_surjective : Function.Surjective D.Aop := by
  intro p
  set T : Module.End ℂ (XSpace τ L η ρ Λ M) := -D.ELin with hT
  set xn : XSpace τ L η ρ Λ M → ℝ := fun q => xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ))
    with hxn
  have xn_nonneg : ∀ q, 0 ≤ xn q := fun q => xNorm_nonneg _
  have xn_add : ∀ a b, xn (a + b) ≤ xn a + xn b := fun a b => xNorm_add_le a.2 b.2
  have xn_neg : ∀ a, xn (-a) = xn a := fun a => xNorm_neg _
  have xn_sub : ∀ a b, xn (a - b) ≤ xn a + xn b := fun a b => xNorm_sub_le a.2 b.2
  have xn_zero : xn 0 = 0 := xNorm_zero
  have hTq : ∀ q, xn (T q) ≤ (1 / 2) * xn q := by
    intro q
    have : T q = -(D.ELin q) := rfl
    rw [this, xn_neg]
    exact D.xNorm_ELin q
  have hTk : ∀ k : ℕ, xn ((T ^ k) p) ≤ (1 / 2) ^ k * xn p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc xn (T ((T ^ k) p)) ≤ (1 / 2) * xn ((T ^ k) p) := hTq _
        _ ≤ (1 / 2) * ((1 / 2) ^ k * xn p) := by gcongr
        _ = (1 / 2) ^ (k + 1) * xn p := by ring
  set u : ℕ → XSpace τ L η ρ Λ M := fun N => ∑ k ∈ Finset.range N, (T ^ k) p with hu
  have hAq : ∀ q, D.Aop q = q + D.ELin q := fun q => rfl
  have hTapp : ∀ q, T q = -(D.ELin q) := fun q => rfl
  have htel : ∀ N, D.Aop (u N) = p - (T ^ N) p := by
    intro N
    induction N with
    | zero => simp [hu]
    | succ N ih =>
      have e : u (N + 1) = u N + (T ^ N) p := by
        simp only [hu]
        rw [Finset.sum_range_succ]
      rw [e, map_add, ih, hAq ((T ^ N) p), pow_succ', mul_apply_eq_comp, hTapp]
      abel
  have hgeom : ∀ n m, n ≤ m → xn (u m - u n) ≤ 2 * (1 / 2) ^ n * xn p := by
    intro n m hnm
    have e : u m - u n = ∑ k ∈ Finset.Ico n m, (T ^ k) p := by
      simp only [hu]
      rw [Finset.sum_Ico_eq_sub _ hnm]
    rw [e]
    calc xn (∑ k ∈ Finset.Ico n m, (T ^ k) p) ≤ ∑ k ∈ Finset.Ico n m, xn ((T ^ k) p) :=
          Finset.le_sum_of_subadditive xn xn_zero.le xn_add _ _
      _ ≤ ∑ k ∈ Finset.Ico n m, (1 / 2) ^ k * xn p := Finset.sum_le_sum fun k _ => hTk k
      _ = (∑ k ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ k) * xn p := by rw [Finset.sum_mul]
      _ ≤ ((1 / 2) ^ n / (1 - 1 / 2)) * xn p := by
          gcongr
          · exact xn_nonneg p
          · exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = 2 * (1 / 2) ^ n * xn p := by ring
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      xNorm τ L η ρ Λ M ((u m : (Λ → ℂ) × (M → ℂ)) - (u n : (Λ → ℂ) × (M → ℂ))) ≤ ε := by
    intro ε hε
    have hp0 := xn_nonneg p
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * xn p + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have key : ∀ a b, N ≤ a → a ≤ b → xn (u b - u a) ≤ ε := by
      intro a b ha hab
      calc xn (u b - u a) ≤ 2 * (1 / 2) ^ a * xn p := hgeom a b hab
        _ ≤ 2 * (1 / 2) ^ N * xn p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ha)
              (by norm_num)) hp0
        _ ≤ 2 * (ε / (2 * xn p + 1)) * xn p := by gcongr
        _ = ε * (2 * xn p / (2 * xn p + 1)) := by ring
        _ ≤ ε * 1 := by
            gcongr
            rw [div_le_one (by positivity)]
            linarith
        _ = ε := mul_one ε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total n m with h | h
    · exact key n m hn h
    · rw [xNorm_sub_comm]
      exact key m n hm h
  obtain ⟨q₀, hq₀, hlim⟩ := xSpace_complete τ L η ρ Λ M (fun k => (u k : (Λ → ℂ) × (M → ℂ)))
    (fun k => (u k).2) hcauchy
  set q : XSpace τ L η ρ Λ M := ⟨q₀, hq₀⟩ with hq
  refine ⟨q, ?_⟩
  have hAw : ∀ w, xn (D.Aop w) ≤ (3 / 2) * xn w := by
    intro w
    calc xn (D.Aop w) = xn (w + D.ELin w) := rfl
      _ ≤ xn w + xn (D.ELin w) := xn_add _ _
      _ ≤ xn w + (1 / 2) * xn w := by
          gcongr
          exact D.xNorm_ELin w
      _ = (3 / 2) * xn w := by ring
  have hbound : ∀ N, xn (D.Aop q - p) ≤ (3 / 2) * xn (q - u N) + (1 / 2) ^ N * xn p := by
    intro N
    have e1 : D.Aop q - p = D.Aop (q - u N) - (T ^ N) p := by
      rw [map_sub, htel N]
      abel
    rw [e1]
    calc xn (D.Aop (q - u N) - (T ^ N) p) ≤ xn (D.Aop (q - u N)) + xn ((T ^ N) p) := xn_sub _ _
      _ ≤ (3 / 2) * xn (q - u N) + (1 / 2) ^ N * xn p := add_le_add (hAw _) (hTk N)
  have hlim2 : Tendsto (fun N => (3 / 2) * xn (q - u N) + (1 / 2 : ℝ) ^ N * xn p) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => xn (q - u N)) atTop (𝓝 0) := by
      refine Tendsto.congr (fun k => ?_) hlim
      show xNorm τ L η ρ Λ M ((u k : (Λ → ℂ) × (M → ℂ)) - q₀) =
        xNorm τ L η ρ Λ M (q₀ - (u k : (Λ → ℂ) × (M → ℂ)))
      exact xNorm_sub_comm _ _
    have h2 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have := (h1.const_mul (3 / 2)).add (h2.mul_const (xn p))
    rwa [mul_zero, zero_mul, add_zero] at this
  have h0 : xn (D.Aop q - p) ≤ 0 := ge_of_tendsto' hlim2 hbound
  have h3 : ((D.Aop q - p : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)) = 0 :=
    eq_zero_of_xNorm_le (D.Aop q - p).2 h0
  exact sub_eq_zero.1 (Subtype.ext h3)

lemma Aop_bijective : Function.Bijective D.Aop := ⟨D.Aop_injective, D.Aop_surjective⟩

/-- `(I + E)⁻¹` on `X_{τ,L}`. -/
def Ainv : XSpace τ L η ρ Λ M ≃ₗ[ℂ] XSpace τ L η ρ Λ M :=
  LinearEquiv.ofBijective D.Aop D.Aop_bijective

lemma Aop_Ainv_symm (p : XSpace τ L η ρ Λ M) : D.Aop (D.Ainv.symm p) = p := by
  have h := D.Ainv.apply_symm_apply p
  rw [Ainv, LinearEquiv.ofBijective_apply] at h
  exact h

lemma xNorm_Ainv_symm_le (p : XSpace τ L η ρ Λ M) :
    xNorm τ L η ρ Λ M (D.Ainv.symm p : (Λ → ℂ) × (M → ℂ)) ≤
      2 * xNorm τ L η ρ Λ M (p : (Λ → ℂ) × (M → ℂ)) := by
  set q := D.Ainv.symm p with hq_def
  have hq : q + D.ELin q = p := D.Aop_Ainv_symm p
  have h1 : q = p - D.ELin q := eq_sub_of_add_eq hq
  have h2 : xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)) ≤
      xNorm τ L η ρ Λ M (p : (Λ → ℂ) × (M → ℂ)) +
        (1 / 2) * xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)) := by
    calc xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ))
        = xNorm τ L η ρ Λ M ((p - D.ELin q : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)) := by
          rw [← h1]
      _ ≤ xNorm τ L η ρ Λ M (p : (Λ → ℂ) × (M → ℂ)) +
            xNorm τ L η ρ Λ M ((D.ELin q : XSpace τ L η ρ Λ M) : (Λ → ℂ) × (M → ℂ)) :=
          xNorm_sub_le p.2 (D.ELin q).2
      _ ≤ _ := by
          gcongr
          exact D.xNorm_ELin q
  linarith

/-! #### Decay of `P(α,β)` and `H(α,β) = (-Δ)^s P(α,β)` -/

lemma contDiff_synthP {P : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M) :
    ContDiff ℝ ∞ (synth Λ D.r D.φ 0 P.1) ∧ ContDiff ℝ ∞ (synth M D.t D.ψ (2 * s) P.2) :=
  ⟨(D.famΛ.series_props _ D.famΛ.contDiff_P D.famΛ.bound_P P.1 (cbΛ D.hL.le hP)).1,
    (D.famM.series_props _ D.famM.contDiff_P D.famM.bound_P P.2 (cbM hP)).1⟩

lemma contDiff_synthH {P : (Λ → ℂ) × (M → ℂ)} (hP : P ∈ XSpace τ L η ρ Λ M) :
    ContDiff ℝ ∞ (synthH s Λ D.r D.φ 0 P.1) ∧ ContDiff ℝ ∞ (synthH s M D.t D.ψ (2 * s) P.2) :=
  ⟨(D.famΛ.series_props _ D.famΛ.contDiff_H D.famΛ.bound_H P.1 (cbΛ D.hL.le hP)).1,
    (D.famM.series_props _ D.famM.contDiff_H D.famM.bound_H P.2 (cbM hP)).1⟩

lemma sum_decay_aux {C₁ C₂ c₁ c₂ N : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hN : 0 ≤ N) {x : V}
    {a b : ℝ} (ha : a ≤ C₁ * N * Real.exp (-(c₁ * ‖x‖ ^ η)))
    (hb : b ≤ C₂ * N * Real.exp (-(c₂ * ‖x‖ ^ η))) :
    a + b ≤ (C₁ + C₂) * N * Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) := by
  have hx : 0 ≤ ‖x‖ ^ η := Real.rpow_nonneg (norm_nonneg x) η
  have e1 : Real.exp (-(c₁ * ‖x‖ ^ η)) ≤ Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hx))
  have e2 : Real.exp (-(c₂ * ‖x‖ ^ η)) ≤ Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hx))
  calc a + b ≤ C₁ * N * Real.exp (-(c₁ * ‖x‖ ^ η)) + C₂ * N * Real.exp (-(c₂ * ‖x‖ ^ η)) :=
        add_le_add ha hb
    _ ≤ C₁ * N * Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) +
          C₂ * N * Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (by positivity))
          (mul_le_mul_of_nonneg_left e2 (by positivity))
    _ = (C₁ + C₂) * N * Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) := by ring

lemma decayP (n : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (P : (Λ → ℂ) × (M → ℂ)),
    P ∈ XSpace τ L η ρ Λ M → ∀ x : V,
      ‖iteratedFDeriv ℝ n (synth Λ D.r D.φ 0 P.1 + synth M D.t D.ψ (2 * s) P.2) x‖ ≤
        C * xNorm τ L η ρ Λ M P * Real.exp (-(c * ‖x‖ ^ η)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := D.famΛ.series_decay _ D.famΛ.contDiff_P D.famΛ.bound_P n
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := D.famM.series_decay _ D.famM.contDiff_P D.famM.bound_P n
  refine ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun P hP x => ?_⟩
  obtain ⟨hs1, hs2⟩ := D.contDiff_synthP hP
  rw [iteratedFDeriv_add_apply (contDiff_infty.1 hs1 n).contDiffAt
    (contDiff_infty.1 hs2 n).contDiffAt]
  have hN := xNorm_nonneg (τ := τ) (L := L) (η := η) (ρ := ρ) P
  exact (norm_add_le _ _).trans (sum_decay_aux hC₁ hC₂ hN
    (h1 _ hN P.1 (coefΛ D.hL.le hP) x) (h2 _ hN P.2 (norm_snd_le hP) x))

lemma decayH (n : ℕ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (P : (Λ → ℂ) × (M → ℂ)),
    P ∈ XSpace τ L η ρ Λ M → ∀ x : V,
      ‖iteratedFDeriv ℝ n (synthH s Λ D.r D.φ 0 P.1 + synthH s M D.t D.ψ (2 * s) P.2) x‖ ≤
        C * xNorm τ L η ρ Λ M P * Real.exp (-(c * ‖x‖ ^ η)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := D.famΛ.series_decay _ D.famΛ.contDiff_H D.famΛ.bound_H n
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := D.famM.series_decay _ D.famM.contDiff_H D.famM.bound_H n
  refine ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun P hP x => ?_⟩
  obtain ⟨hs1, hs2⟩ := D.contDiff_synthH hP
  rw [iteratedFDeriv_add_apply (contDiff_infty.1 hs1 n).contDiffAt
    (contDiff_infty.1 hs2 n).contDiffAt]
  have hN := xNorm_nonneg (τ := τ) (L := L) (η := η) (ρ := ρ) P
  exact (norm_add_le _ _).trans (sum_decay_aux hC₁ hC₂ hN
    (h1 _ hN P.1 (coefΛ D.hL.le hP) x) (h2 _ hN P.2 (norm_snd_le hP) x))

end IData

/-- Theorem 4.7 for fixed data. -/
theorem IData.main {s ρ η τ L : ℝ} {Λ M : Set V} (D : IData s ρ η τ L Λ M) :
    ∃ Q : XSpace τ L η ρ Λ M →ₗ[ℂ] 𝓢(V, ℂ),
      (∀ k n : ℕ, ∃ C : ℝ, ∀ p, SchwartzMap.seminorm ℂ k n (Q p) ≤ C * xNorm τ L η ρ Λ M p) ∧
      (∀ p, fracLap s (Q p) ∈ schwartzClass V ∧
        (∀ x : Λ, Q p x = (p : (Λ → ℂ) × (M → ℂ)).1 x) ∧
        (∀ y : M, fracLap s (Q p) y = (p : (Λ → ℂ) × (M → ℂ)).2 y)) ∧
      (∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ p (x : V),
        ‖iteratedFDeriv ℝ n (Q p) x‖ + ‖iteratedFDeriv ℝ n (fracLap s (Q p)) x‖ ≤
          C * xNorm τ L η ρ Λ M p * Real.exp (-(c * ‖x‖ ^ η))) := by
  refine ⟨D.PLin ∘ₗ D.Ainv.symm.toLinearMap, ?_, ?_, ?_⟩
  · intro k n
    obtain ⟨C, c, hC, hc, hdec⟩ := D.decayP n
    obtain ⟨B, hB, hBt⟩ := exists_pow_mul_exp_neg_le D.famΛ.η0 hc k
    refine ⟨C * B * 2, fun p => ?_⟩
    set q := D.Ainv.symm p with hq_def
    have hq := D.xNorm_Ainv_symm_le p
    have hNq := xNorm_nonneg (τ := τ) (L := L) (η := η) (ρ := ρ) (q : (Λ → ℂ) × (M → ℂ))
    have h1 : SchwartzMap.seminorm ℂ k n (D.PLin q) ≤
        (C * xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ))) * B := by
      refine seminorm_le_of_decay _ k n (by positivity) hB.le hBt (fun x => ?_)
      rw [D.coe_PLin q]
      exact hdec _ q.2 x
    calc SchwartzMap.seminorm ℂ k n ((D.PLin ∘ₗ D.Ainv.symm.toLinearMap) p)
        = SchwartzMap.seminorm ℂ k n (D.PLin q) := rfl
      _ ≤ (C * xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ))) * B := h1
      _ ≤ (C * (2 * xNorm τ L η ρ Λ M (p : (Λ → ℂ) × (M → ℂ)))) * B := by gcongr
      _ = C * B * 2 * xNorm τ L η ρ Λ M p := by ring
  · intro p
    set q := D.Ainv.symm p with hq_def
    have hq : q + D.ELin q = p := D.Aop_Ainv_symm p
    have hq' : (q : (Λ → ℂ) × (M → ℂ)) + D.Emap q = (p : (Λ → ℂ) × (M → ℂ)) :=
      congrArg Subtype.val hq
    refine ⟨?_, fun x => ?_, fun y => ?_⟩
    · show fracLap s (D.PLin q) ∈ schwartzClass V
      rw [D.fracLap_PLin q]
      obtain ⟨hs1, hs2⟩ := D.contDiff_synthH q.2
      refine ⟨schwartzOfDecay D.famΛ.η0 _ (hs1.add hs2) (fun n => ?_), rfl⟩
      obtain ⟨C, c, -, hc, hdec⟩ := D.decayH n
      exact ⟨C * xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)), c, hc, hdec _ q.2⟩
    · have h := congrFun (congrArg Prod.fst hq') x
      show D.PLin q x = (p : (Λ → ℂ) × (M → ℂ)).1 x
      rw [← h]
      show D.PLin q x = (q : (Λ → ℂ) × (M → ℂ)).1 x + (D.PLin q x - (q : (Λ → ℂ) × (M → ℂ)).1 x)
      ring
    · have h := congrFun (congrArg Prod.snd hq') y
      show fracLap s (D.PLin q) y = (p : (Λ → ℂ) × (M → ℂ)).2 y
      rw [← h]
      show fracLap s (D.PLin q) y =
        (q : (Λ → ℂ) × (M → ℂ)).2 y + (fracLap s (D.PLin q) y - (q : (Λ → ℂ) × (M → ℂ)).2 y)
      ring
  · intro n
    obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := D.decayP n
    obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := D.decayH n
    refine ⟨2 * (C₁ + C₂), min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun p x => ?_⟩
    set q := D.Ainv.symm p with hq_def
    have hq := D.xNorm_Ainv_symm_le p
    have hNq := xNorm_nonneg (τ := τ) (L := L) (η := η) (ρ := ρ) (q : (Λ → ℂ) × (M → ℂ))
    have eQ : (((D.PLin ∘ₗ D.Ainv.symm.toLinearMap) p : 𝓢(V, ℂ)) : V → ℂ) =
        synth Λ D.r D.φ 0 (q : (Λ → ℂ) × (M → ℂ)).1 +
          synth M D.t D.ψ (2 * s) (q : (Λ → ℂ) × (M → ℂ)).2 := rfl
    have eH : fracLap s ((D.PLin ∘ₗ D.Ainv.symm.toLinearMap) p) =
        synthH s Λ D.r D.φ 0 (q : (Λ → ℂ) × (M → ℂ)).1 +
          synthH s M D.t D.ψ (2 * s) (q : (Λ → ℂ) × (M → ℂ)).2 := D.fracLap_PLin q
    rw [eH, eQ]
    have hsum := IData.sum_decay_aux hC₁ hC₂ hNq (h1 _ q.2 x) (h2 _ q.2 x)
    have hexp := Real.exp_pos (-(min c₁ c₂ * ‖x‖ ^ η))
    calc _ ≤ (C₁ + C₂) * xNorm τ L η ρ Λ M (q : (Λ → ℂ) × (M → ℂ)) *
          Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) := hsum
      _ ≤ (C₁ + C₂) * (2 * xNorm τ L η ρ Λ M (p : (Λ → ℂ) × (M → ℂ))) *
          Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) := by gcongr
      _ = 2 * (C₁ + C₂) * xNorm τ L η ρ Λ M p * Real.exp (-(min c₁ c₂ * ‖x‖ ^ η)) := by ring

end Interp

/-- **Theorem 4.7** (`thm:interpol-NUP`), assuming the existence of compactly supported Gevrey
functions `G` (§4.1, cited). Let `0 < ρ < η < 1`, `s > 0`, `Λ, M ⊆ ℝ^d`
`ρ`-separated. For every `τ > 0` there are `L > 0` and a continuous linear map
`Q_{τ,L} : X_{τ,L}(Λ, M) → 𝒮(ℝ^d)` such that, for `f = Q_{τ,L}(α,β)`: `(-Δ)^s f ∈ 𝒮(ℝ^d)`,
`f(λ) = α(λ)` on `Λ`, `(-Δ)^s f(μ) = β(μ)` on `M` (4.6), and for every `n` there are
`C_n, c_n > 0` with `|D^n f(x)| + |D^n (-Δ)^s f(x)| ≤ C_n ‖(α,β)‖ e^{-c_n|x|^η}` (4.7). -/
theorem theorem_4_7 {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {ρ η s : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hη1 : η < 1)
    (hs : 0 < s) {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsRhoSeparated ρ Λ)
    (hM : IsRhoSeparated ρ M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ L > 0, ∃ Q : XSpace τ L η ρ Λ M →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      -- continuity: every Schwartz seminorm is bounded by the norm of `X_{τ,L}`
      (∀ k n : ℕ, ∃ C : ℝ, ∀ p, SchwartzMap.seminorm ℂ k n (Q p) ≤ C * xNorm τ L η ρ Λ M p) ∧
      -- `(-Δ)^s f ∈ 𝒮` and the interpolation identities (4.6)
      (∀ p, fracLap s (Q p) ∈ schwartzClass (EuclideanSpace ℝ (Fin d)) ∧
        (∀ x : Λ, Q p x = (p : (Λ → ℂ) × (M → ℂ)).1 x) ∧
        (∀ y : M, fracLap s (Q p) y = (p : (Λ → ℂ) × (M → ℂ)).2 y)) ∧
      -- the decay estimate (4.7)
      (∀ n : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ p (x : EuclideanSpace ℝ (Fin d)),
        ‖iteratedFDeriv ℝ n (Q p) x‖ + ‖iteratedFDeriv ℝ n (fracLap s (Q p)) x‖ ≤
          C * xNorm τ L η ρ Λ M p * Real.exp (-(c * ‖x‖ ^ η))) := by
  have hρ1 : ρ < 1 := hρη.trans hη1
  -- the exponent `δ ∈ (η, 1)` and the profiles of Proposition 4.2
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = (η + 1) / 2 := ⟨_, rfl⟩
  have hηδ : η < δ := by rw [hδ_def]; linarith
  have hδ1 : δ < 1 := by rw [hδ_def]; linarith
  have hδ0 : 0 < δ := by linarith
  obtain ⟨φ, ψ, -, hφ0, hLφ0, hψ0, hLψ0, hdec⟩ := proposition_4_2 G hd hs hδ0 hδ1
  obtain ⟨C₀, c₀, hC₀, hc₀, h0'⟩ := hdec 0
  have h0 : ∀ x : EuclideanSpace ℝ (Fin d), ‖φ x‖ + ‖ψ x‖ + ‖fracLap s φ x‖ + ‖fracLap s ψ x‖ ≤
      C₀ * Real.exp (-(c₀ * ‖x‖ ^ δ)) := by
    intro x
    have h := h0' x
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  -- separation constants and the summability thresholds (from Proposition 4.3)
  obtain ⟨hΛd, AΛ, BΛ, hAΛ, hBΛ, hΛsep⟩ := id hΛ
  obtain ⟨hMd, AM, BM, hAM, hBM, hMsep⟩ := id hM
  obtain ⟨aΛ, haΛ, hsumΛ⟩ := Interp.summable_exp_neg_rpow_of_sep hρ0 hρ1 hΛ
  obtain ⟨aM, haM, hsumM⟩ := Interp.summable_exp_neg_rpow_of_sep hρ0 hρ1 hM
  -- the parameters `κ₀ > B_Λ`, `L`, `κ₁ > B_M`
  obtain ⟨κ₀, hκ₀_def⟩ : ∃ κ₀ : ℝ, κ₀ = BΛ + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = 2 * s * κ₀ + aΛ + 1 := ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁_def⟩ : ∃ κ₁ : ℝ, κ₁ = max (BM + 1) ((L + aM + 1) / (2 * s)) := ⟨_, rfl⟩
  have hκ₀pos : 0 < κ₀ := by rw [hκ₀_def]; linarith
  have hκ₀B : BΛ < κ₀ := by rw [hκ₀_def]; linarith
  have hL : 0 < L := by
    have : 0 < 2 * s * κ₀ := by positivity
    rw [hL_def]
    linarith
  have hκ₁B : BM < κ₁ := by
    rw [hκ₁_def]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hκ₁pos : 0 < κ₁ := by linarith
  have hκ₁L : aM < 2 * s * κ₁ - L := by
    have h1 : (L + aM + 1) / (2 * s) ≤ κ₁ := by
      rw [hκ₁_def]
      exact le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hsΛ := hsumΛ (L - 2 * s * κ₀) (by rw [hL_def]; linarith)
  have hsM := hsumM (2 * s * κ₁ - L) hκ₁L
  -- the radii of Lemma 4.9 with `a = c₀` and `ε = 1/(8 C₀)`
  have hε : (0 : ℝ) < 1 / (8 * C₀) := by positivity
  obtain ⟨FΛ, FM, r, t, hFΛ, -, hFM, -, hr, ht, hrdef, htdef, ⟨ε₁, hε₁, h410⟩, ⟨ε₂, hε₂, h411⟩,
    ⟨ε₃, hε₃, h412⟩, ⟨ε₄, hε₄, h413⟩⟩ :=
    lemma_4_9 hs hρ0 hρη hηδ hδ1 hΛd hMd hAΛ hBΛ hAM hBM hΛsep hMsep hτ hL hκ₀B hκ₁B hsΛ hsM
      hc₀ hε
  let D : Interp.IData s ρ η τ L Λ M :=
    { δ := δ, φ := φ, ψ := ψ, r := r, t := t, C₀ := C₀, c₀ := c₀, ε := 1 / (8 * C₀),
      hs := hs, hρ0 := hρ0, hρη := hρη, hηδ := hηδ, hδ1 := hδ1, hτ := hτ, hL := hL,
      hΛ := hΛ, hM := hM, hφ0 := hφ0, hLφ0 := hLφ0, hψ0 := hψ0, hLψ0 := hLψ0, hdec := hdec,
      hC₀ := hC₀, hc₀ := hc₀, h0 := h0, hr := hr, ht := ht,
      hrexc := ⟨κ₀, hκ₀pos, FΛ, hFΛ, hrdef⟩, htexc := ⟨κ₁, hκ₁pos, FM, hFM, htdef⟩,
      hε0 := hε.le,
      hεC := (mul_one_div_cancel (by positivity : (8 * C₀) ≠ 0)).le,
      h410 := fun x hx => by
        obtain ⟨S, hS, hSle⟩ := h410 x hx
        exact ⟨S, hS, hSle.trans hε₁.le⟩,
      h411 := fun x hx => by
        obtain ⟨S, hS, hSle⟩ := h411 x hx
        exact ⟨S, hS, hSle.trans hε₂.le⟩,
      h412 := fun x hx => by
        obtain ⟨S, hS, hSle⟩ := h412 x hx
        exact ⟨S, hS, hSle.trans hε₃.le⟩,
      h413 := fun x hx => by
        obtain ⟨S, hS, hSle⟩ := h413 x hx
        exact ⟨S, hS, hSle.trans hε₄.le⟩ }
  exact ⟨L, hL, D.main⟩

end FLUP
