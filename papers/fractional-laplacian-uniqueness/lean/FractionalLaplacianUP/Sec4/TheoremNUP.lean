import FractionalLaplacianUP.Sec4.Interpolation

/-!
# Section 4.4: proof of Theorem 1.2

Theorem 1.2: for `ρ`-separated `Λ, M`, the space of `f ∈ 𝒮_s^{p,q}(ℝ^d)` with `f|_Λ = 0` and
`(-Δ)^s f|_M = 0` is infinite-dimensional.  Proof: enlarge `Λ` by an infinite `Y`
(Proposition 4.4), interpolate the indicator of each `y_j` on `Λ ∪ Y` and `0` on `M`
(Theorem 4.7); the resulting `f_j` satisfy `f_j(y_i) = δ_{ij}`, hence are linearly independent,
and their decay `e^{-c|x|^η}` with `η > max(p, q)` puts them in `𝒮_s^{p,q}`.
-/

open MeasureTheory Filter Topology Set Complex Real Module
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

namespace FLUP

section ZeroSubmoduleAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `(-Δ)^s 0 = 0`. -/
private lemma nup_fracLap_zero (s : ℝ) : fracLap s (0 : V → ℂ) = 0 := by
  simpa using fracLap_smul (0 : ℂ) (0 : 𝓢(V, ℂ)) s

/-- The weighted bound of (1.8) for a sum, with the smaller of the two constants `c`. -/
private lemma nup_norm_add_mul_exp_le {a b : ℂ} {c₁ c₂ t C₁ C₂ : ℝ} (ht : 0 ≤ t)
    (h₁ : ‖a‖ * Real.exp (c₁ * t) ≤ C₁) (h₂ : ‖b‖ * Real.exp (c₂ * t) ≤ C₂) :
    ‖a + b‖ * Real.exp (min c₁ c₂ * t) ≤ C₁ + C₂ := by
  have e₁ : Real.exp (min c₁ c₂ * t) ≤ Real.exp (c₁ * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) ht)
  have e₂ : Real.exp (min c₁ c₂ * t) ≤ Real.exp (c₂ * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) ht)
  calc ‖a + b‖ * Real.exp (min c₁ c₂ * t)
      ≤ (‖a‖ + ‖b‖) * Real.exp (min c₁ c₂ * t) := by gcongr; exact norm_add_le a b
    _ = ‖a‖ * Real.exp (min c₁ c₂ * t) + ‖b‖ * Real.exp (min c₁ c₂ * t) := add_mul _ _ _
    _ ≤ ‖a‖ * Real.exp (c₁ * t) + ‖b‖ * Real.exp (c₂ * t) := by gcongr
    _ ≤ C₁ + C₂ := add_le_add h₁ h₂

private lemma nup_zero_mem_GSspace (s p q : ℝ) : (0 : V → ℂ) ∈ GSspace s p q := by
  refine ⟨⟨0, rfl⟩, ?_, 1, one_pos, 0, fun x => ?_⟩
  · rw [nup_fracLap_zero]; exact ⟨0, rfl⟩
  · rw [nup_fracLap_zero]; simp

private lemma nup_add_mem_GSspace {s p q : ℝ} (hs : 0 ≤ s) {f g : V → ℂ} (hf : f ∈ GSspace s p q)
    (hg : g ∈ GSspace s p q) : f + g ∈ GSspace s p q := by
  obtain ⟨⟨F, rfl⟩, ⟨F', hF'⟩, c₁, hc₁, C₁, hC₁⟩ := hf
  obtain ⟨⟨G, rfl⟩, ⟨G', hG'⟩, c₂, hc₂, C₂, hC₂⟩ := hg
  have hlap : fracLap s (⇑F + ⇑G) = fracLap s F + fracLap s G := fracLap_add F G hs
  refine ⟨⟨F + G, rfl⟩, ⟨F' + G', ?_⟩, min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, fun x => ⟨?_, ?_⟩⟩
  · rw [hlap, ← hF', ← hG']; rfl
  · exact nup_norm_add_mul_exp_le (Real.rpow_nonneg (norm_nonneg x) p) (hC₁ x).1 (hC₂ x).1
  · rw [hlap]
    exact nup_norm_add_mul_exp_le (Real.rpow_nonneg (norm_nonneg x) q) (hC₁ x).2 (hC₂ x).2

private lemma nup_smul_mem_GSspace {s p q : ℝ} (a : ℂ) {f : V → ℂ} (hf : f ∈ GSspace s p q) :
    a • f ∈ GSspace s p q := by
  obtain ⟨⟨F, rfl⟩, ⟨F', hF'⟩, c, hc, C, hC⟩ := hf
  have hlap : fracLap s (a • ⇑F) = a • fracLap s F := fracLap_smul a F s
  refine ⟨⟨a • F, rfl⟩, ⟨a • F', ?_⟩, c, hc, ‖a‖ * C, fun x => ⟨?_, ?_⟩⟩
  · rw [hlap, ← hF']; rfl
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x).1 (norm_nonneg a)
  · rw [hlap, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x).2 (norm_nonneg a)

private lemma nup_zero_mem_zeroSet (s p q : ℝ) (Λ M : Set V) :
    (0 : V → ℂ) ∈ zeroSet (GSspace s p q) s Λ M :=
  ⟨nup_zero_mem_GSspace s p q, fun _ _ => rfl, fun x _ => by rw [nup_fracLap_zero]; rfl⟩

private lemma nup_add_mem_zeroSet {s p q : ℝ} (hs : 0 ≤ s) {Λ M : Set V} {f g : V → ℂ}
    (hf : f ∈ zeroSet (GSspace s p q) s Λ M) (hg : g ∈ zeroSet (GSspace s p q) s Λ M) :
    f + g ∈ zeroSet (GSspace s p q) s Λ M := by
  obtain ⟨hfGS, hfΛ, hfM⟩ := hf
  obtain ⟨hgGS, hgΛ, hgM⟩ := hg
  refine ⟨nup_add_mem_GSspace hs hfGS hgGS, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Pi.add_apply, hfΛ x hx, hgΛ x hx, add_zero]
  · obtain ⟨⟨F, rfl⟩, -⟩ := hfGS
    obtain ⟨⟨G, rfl⟩, -⟩ := hgGS
    rw [fracLap_add F G hs, Pi.add_apply, hfM x hx, hgM x hx, add_zero]

private lemma nup_smul_mem_zeroSet {s p q : ℝ} {Λ M : Set V} (a : ℂ) {f : V → ℂ}
    (hf : f ∈ zeroSet (GSspace s p q) s Λ M) :
    a • f ∈ zeroSet (GSspace s p q) s Λ M := by
  obtain ⟨hfGS, hfΛ, hfM⟩ := hf
  refine ⟨nup_smul_mem_GSspace a hfGS, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Pi.smul_apply, hfΛ x hx, smul_zero]
  · obtain ⟨⟨F, rfl⟩, -⟩ := hfGS
    rw [fracLap_smul a F s, Pi.smul_apply, hfM x hx, smul_zero]

end ZeroSubmoduleAux

/-- The solution set of Theorem 1.2 is a complex vector space. -/
def zeroSubmodule {d : ℕ} (s p q : ℝ) (hs : 0 < s) (Λ M : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℂ (EuclideanSpace ℝ (Fin d) → ℂ) where
  carrier := zeroSet (GSspace s p q) s Λ M
  add_mem' := by
    intro f g hf hg
    exact nup_add_mem_zeroSet hs.le hf hg
  zero_mem' := by
    exact nup_zero_mem_zeroSet s p q Λ M
  smul_mem' := by
    intro a f hf
    exact nup_smul_mem_zeroSet a hf

/-- `t^a - t^b ≤ 1` for `t ≥ 0` and `0 ≤ a ≤ b`. -/
private lemma nup_rpow_sub_rpow_le_one {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    t ^ a - t ^ b ≤ 1 := by
  rcases le_total t 1 with h | h
  · have h₁ := Real.rpow_le_one ht h ha
    have h₂ := Real.rpow_nonneg ht b
    linarith
  · have h₁ := Real.rpow_le_rpow_of_exponent_le h hab
    linarith

/-- A bound `a ≤ K e^{-c t^η}` gives `a e^{c t^r} ≤ K e^c` for `0 ≤ r ≤ η`. -/
private lemma nup_mul_exp_le_of_le_exp_neg {a K c t r η : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hrη : r ≤ η) (h : a ≤ K * Real.exp (-(c * t ^ η))) :
    a * Real.exp (c * t ^ r) ≤ K * Real.exp c := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (ha.trans h) (Real.exp_pos _)
  calc a * Real.exp (c * t ^ r) ≤ K * Real.exp (-(c * t ^ η)) * Real.exp (c * t ^ r) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = K * Real.exp (c * (t ^ r - t ^ η)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ K * Real.exp c := by
        gcongr
        calc c * (t ^ r - t ^ η) ≤ c * 1 :=
              mul_le_mul_of_nonneg_left (nup_rpow_sub_rpow_le_one ht hr hrη) hc.le
          _ = c := mul_one c

/-- **Theorem 1.2** (`thm:nup-strong`), assuming the existence of compactly supported Gevrey
functions `G` (§4.1, cited). Let `0 < ρ < 1`, `s > 0`, `0 < p, q < 1`, and let
`Λ, M ⊆ ℝ^d` (`d ≥ 1`) be `ρ`-separated. Then
`{f ∈ 𝒮_s^{p,q}(ℝ^d) : f|_Λ = 0 and (-Δ)^s f|_M = 0}` is infinite-dimensional; it contains an
infinite linearly independent family; in particular `(Λ, M)` is a `NUP_s` for `𝒮_s^{p,q}(ℝ^d)`. -/
theorem theorem_1_2 {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {ρ s p q : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : 0 < s)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {Λ M : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsRhoSeparated ρ Λ) (hM : IsRhoSeparated ρ M) :
    ¬ FiniteDimensional ℂ (zeroSubmodule s p q hs Λ M) ∧
    (∃ f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ, LinearIndependent ℂ f ∧
      ∀ j, f j ∈ zeroSet (GSspace s p q) s Λ M) ∧
    IsNonUniquenessPair (GSspace s p q) (fracLap s) Λ M := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  -- Proposition 4.4: an infinite `Y` off `Λ ∪ M` with `Λ ∪ Y` still `ρ`-separated
  obtain ⟨Y, hYinf, hYsub, hΓ⟩ := proposition_4_4 hρ0 hρ1 hΛ hM
  -- an exponent `η` with `max(ρ, p, q) < η < 1`
  set η : ℝ := (max (max ρ p) q + 1) / 2 with hη_def
  have hmax : max (max ρ p) q < 1 := max_lt (max_lt hρ1 hp1) hq1
  have hρη : ρ < η := by
    have := le_max_left ρ p; have := le_max_left (max ρ p) q
    rw [hη_def]; linarith
  have hpη : p < η := by
    have := le_max_right ρ p; have := le_max_left (max ρ p) q
    rw [hη_def]; linarith
  have hqη : q < η := by
    have := le_max_right (max ρ p) q
    rw [hη_def]; linarith
  have hη1 : η < 1 := by
    rw [hη_def]; linarith
  -- Theorem 4.7 for the pair `(Λ ∪ Y, M)` with `τ = 1`
  obtain ⟨L, -, Q, -, hinterp, hdecay⟩ := theorem_4_7 G hd hρ0 hρη hη1 hs hΓ hM one_pos
  let y : ℕ ↪ Y := Set.Infinite.natEmbedding Y hYinf
  have hy_inj : ∀ i j, ((y i : Y) : EuclideanSpace ℝ (Fin d)) = (y j : Y) → i = j :=
    fun i j h => y.injective (Subtype.ext h)
  have hyΛ : ∀ j, ((y j : Y) : EuclideanSpace ℝ (Fin d)) ∉ Λ := fun j h =>
    hYsub (y j).2 (Or.inl h)
  -- the data `(α_j, β_j) = (1_{γ = y_j}, 0)`
  let P : ℕ → (↥(Λ ∪ Y) → ℂ) × (↥M → ℂ) := fun j =>
    (fun x => if (x : EuclideanSpace ℝ (Fin d)) = (y j : Y) then 1 else 0, 0)
  have hP : ∀ j, P j ∈ XSpace 1 L η ρ (Λ ∪ Y) M := by
    intro j
    show BddAbove _ ∧ BddAbove _
    refine ⟨⟨weightΛ 1 L η ρ ((y j : Y) : EuclideanSpace ℝ (Fin d)), ?_⟩, ⟨0, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only [P]
      split_ifs with h
      · rw [h, norm_one, mul_one]
      · rw [norm_zero, mul_zero]; exact (Real.exp_pos _).le
    · rintro _ ⟨x, rfl⟩
      simp [P]
  -- `f_j = Q(α_j, β_j)`
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun j => ⇑(Q ⟨P j, hP j⟩)
  have hfΛ : ∀ j, ∀ x ∈ Λ, f j x = 0 := by
    intro j x hx
    have h := (hinterp ⟨P j, hP j⟩).2.1 ⟨x, Or.inl hx⟩
    refine h.trans ?_
    show (if x = ((y j : Y) : EuclideanSpace ℝ (Fin d)) then (1 : ℂ) else 0) = 0
    refine ite_eq_right ?_
    rintro rfl
    exact hyΛ j hx
  have hfM : ∀ j, ∀ x ∈ M, fracLap s (f j) x = 0 := by
    intro j x hx
    exact (hinterp ⟨P j, hP j⟩).2.2 ⟨x, hx⟩
  have hfy : ∀ i j, f j ((y i : Y) : EuclideanSpace ℝ (Fin d)) = if i = j then 1 else 0 := by
    intro i j
    have h := (hinterp ⟨P j, hP j⟩).2.1 ⟨(y i : Y), Or.inr (y i).2⟩
    refine h.trans ?_
    show (if ((y i : Y) : EuclideanSpace ℝ (Fin d)) = ((y j : Y) : EuclideanSpace ℝ (Fin d))
      then (1 : ℂ) else 0) = if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (fun h => hij (hy_inj i j h))]
  -- membership in `𝒮_s^{p,q}`, from the decay estimate (4.7) with `n = 0`
  obtain ⟨C, c, -, hc, hbound⟩ := hdecay 0
  have hfGS : ∀ j, f j ∈ GSspace s p q := by
    intro j
    set K : ℝ := C * xNorm 1 L η ρ (Λ ∪ Y) M (P j) with hK
    have hb : ∀ x, ‖f j x‖ + ‖fracLap s (f j) x‖ ≤ K * Real.exp (-(c * ‖x‖ ^ η)) := by
      intro x
      have := hbound ⟨P j, hP j⟩ x
      simpa only [norm_iteratedFDeriv_zero] using this
    refine ⟨⟨Q ⟨P j, hP j⟩, rfl⟩, (hinterp ⟨P j, hP j⟩).1, c, hc, K * Real.exp c,
      fun x => ⟨?_, ?_⟩⟩
    · exact nup_mul_exp_le_of_le_exp_neg (norm_nonneg _) hc (norm_nonneg x) hp0.le hpη.le
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb x))
    · exact nup_mul_exp_le_of_le_exp_neg (norm_nonneg _) hc (norm_nonneg x) hq0.le hqη.le
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb x))
  have hfZ : ∀ j, f j ∈ zeroSet (GSspace s p q) s Λ M := fun j => ⟨hfGS j, hfΛ j, hfM j⟩
  -- linear independence: evaluate at the points `y_i`
  have hLI : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro S g hsum i hi
    have h := congr_fun hsum ((y i : Y) : EuclideanSpace ℝ (Fin d))
    rw [Finset.sum_apply] at h
    simp only [Pi.smul_apply, smul_eq_mul, hfy, Pi.zero_apply] at h
    simpa [hi] using h
  refine ⟨?_, ⟨f, hLI, hfZ⟩, ?_⟩
  · intro hfin
    let F : ℕ → zeroSubmodule s p q hs Λ M := fun j => ⟨f j, hfZ j⟩
    have hLI' : LinearIndependent ℂ F :=
      LinearIndependent.of_comp (zeroSubmodule s p q hs Λ M).subtype hLI
    exact Module.Finite.not_linearIndependent_of_infinite F hLI'
  · intro hUP
    have h0 : f 0 = 0 := hUP (f 0) (hfGS 0) (hfΛ 0) (hfM 0)
    have h1 := hfy 0 0
    rw [h0] at h1
    simp at h1

end FLUP
