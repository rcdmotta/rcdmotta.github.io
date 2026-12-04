import FractionalLaplacianUP.Fourier.Basic

/-!
# Section 3.1: the power-scale decay (Proposition 3.4)

In dimension one, zeros of `(-Δ)^s f` on a set of positive lower `G_α`-density force decay like
`|x|^{j(1-1/α)}` for every `j`.  The paper states this as a generalization of
[Ramos–Sousa, Lemma 4.1] and omits the proof; the argument formalized here is the iterated Rolle
estimate: `j` zeros of a real `C^j` function in an interval `I ∋ x` of length
`≲ |x|^{1-1/α}` give `|u(x)| ≤ |I|^j sup_I |u^{(j)}|`, applied to the real and imaginary parts of
`(-Δ)^s f`, together with `sup |((-Δ)^s f)^{(j)}| ≤ (2π)^j ∫ |𝓕 f(ξ)| |ξ|^{j+2s} dξ`.
-/

open MeasureTheory Filter Topology Set Real
open scoped FourierTransform ENNReal NNReal SchwartzMap ContDiff

noncomputable section

namespace FLUP

/-! ### Rolle's theorem for finitely many zeros -/

/-- Rolle step: `j + 1` distinct zeros of a differentiable `u` in `[a, b]` give `j` distinct zeros
of `u'` in `[a, b]` (one strictly between any two consecutive zeros of `u`). -/
lemma exists_finset_deriv_zeros {u : ℝ → ℝ} {a b : ℝ} (hu : Continuous u) (j : ℕ)
    (S : Finset ℝ) (hS : S.card = j + 1) (hSz : ∀ z ∈ S, z ∈ Icc a b ∧ u z = 0) :
    ∃ T : Finset ℝ, T.card = j ∧ ∀ z ∈ T, z ∈ Icc a b ∧ deriv u z = 0 := by
  set e := S.orderEmbOfFin hS
  have hmem : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem hS i
  have hR : ∀ i : Fin j, ∃ c ∈ Ioo (e i.castSucc) (e i.succ), deriv u c = 0 := by
    intro i
    apply exists_deriv_eq_zero (e.strictMono Fin.castSucc_lt_succ) hu.continuousOn
    rw [(hSz _ (hmem _)).2, (hSz _ (hmem _)).2]
  choose w hw hw0 using hR
  have hwmono : StrictMono w := by
    intro i i' hii'
    exact ((hw i).2.trans_le (e.monotone (Fin.succ_le_castSucc_iff.mpr hii'))).trans (hw i').1
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hwmono.injective, Finset.card_univ, Fintype.card_fin]
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨⟨?_, ?_⟩, hw0 i⟩
    · exact (hSz _ (hmem _)).1.1.trans (hw i).1.le
    · exact (hw i).2.le.trans (hSz _ (hmem _)).1.2

/-- Iterated Rolle estimate: if a real `C^j` function vanishes at `j` distinct points of `[a, b]`
and `|u^{(j)}| ≤ M` on `[a, b]`, then `|u(y)| ≤ M (b - a)^j` for all `y ∈ [a, b]`. -/
theorem abs_le_of_card_zeros {u : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (j : ℕ)
    (hu : ContDiff ℝ j u)
    (hz : ∃ S : Finset ℝ, S.card = j ∧ ∀ z ∈ S, z ∈ Icc a b ∧ u z = 0)
    (hM : ∀ y ∈ Icc a b, |iteratedDeriv j u y| ≤ M) :
    ∀ y ∈ Icc a b, |u y| ≤ M * (b - a) ^ j := by
  induction j generalizing u with
  | zero =>
    intro y hy
    simpa using hM y hy
  | succ j ih =>
    obtain ⟨S, hS, hSz⟩ := hz
    have hu1 : ContDiff ℝ ((j : ℕ∞ω) + 1) u := by exact_mod_cast hu
    have hdiff : Differentiable ℝ u := hu1.differentiable (by simp)
    have hu' : ContDiff ℝ j (deriv u) := (contDiff_succ_iff_deriv.mp hu1).2.2
    -- the derivative has `j` zeros, so the induction hypothesis bounds it
    have hderiv : ∀ y ∈ Icc a b, |deriv u y| ≤ M * (b - a) ^ j :=
      ih hu' (exists_finset_deriv_zeros hdiff.continuous j S hS hSz)
        (fun y hy => by rw [← iteratedDeriv_succ']; exact hM y hy)
    -- mean value inequality from a zero `z₀` of `u`
    obtain ⟨z₀, hz₀⟩ : S.Nonempty := by rw [← Finset.card_pos, hS]; omega
    intro y hy
    have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hderiv x hx) (hSz z₀ hz₀).1 hy
    rw [(hSz z₀ hz₀).2, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hM0 : 0 ≤ M * (b - a) ^ j := (abs_nonneg _).trans (hderiv a ⟨le_rfl, hab⟩)
    have hdist : |y - z₀| ≤ b - a := by
      rw [← Real.dist_eq]; exact Real.dist_le_of_mem_Icc hy (hSz z₀ hz₀).1
    calc |u y| ≤ M * (b - a) ^ j * |y - z₀| := hmv
      _ ≤ M * (b - a) ^ j * (b - a) := mul_le_mul_of_nonneg_left hdist hM0
      _ = M * (b - a) ^ (j + 1) := by ring

/-! ### The change of variables `G_α` -/

lemma Gfun_of_pos {α y : ℝ} (hy : 0 < y) : Gfun α y = y ^ (1 / α) := by
  simp [Gfun, Real.sign_of_pos hy, abs_of_pos hy]

lemma Gfun_neg (α y : ℝ) : Gfun α (-y) = -Gfun α y := by
  simp [Gfun, Real.sign_neg, abs_neg]

lemma Gfun_monotone {α : ℝ} (hα : 0 < α) : Monotone (Gfun α) := by
  intro x y hxy
  have hp : 0 < 1 / α := by positivity
  have hx' := Real.rpow_nonneg (abs_nonneg x) (1 / α)
  have hy' := Real.rpow_nonneg (abs_nonneg y) (1 / α)
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp only [Gfun, Real.sign_of_neg hx, Real.sign_of_neg hy]
    have : |y| ≤ |x| := by rw [abs_of_neg hx, abs_of_neg hy]; linarith
    have := Real.rpow_le_rpow (abs_nonneg y) this hp.le
    linarith
  · simp only [Gfun, Real.sign_of_neg hx, Real.sign_zero]
    linarith
  · simp only [Gfun, Real.sign_of_neg hx, Real.sign_of_pos hy]
    linarith
  · linarith
  · exact le_rfl
  · simp only [Gfun, Real.sign_zero, Real.sign_of_pos hy]
    linarith
  · linarith
  · linarith
  · simp only [Gfun, Real.sign_of_pos hx, Real.sign_of_pos hy, one_mul]
    exact Real.rpow_le_rpow (abs_nonneg x) (by rw [abs_of_pos hx, abs_of_pos hy]; exact hxy) hp.le

lemma Gfun_surjective {α : ℝ} (hα : 0 < α) : Function.Surjective (Gfun α) := by
  intro y
  refine ⟨Real.sign y * |y| ^ α, ?_⟩
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hy, neg_one_mul, Gfun_neg,
      Gfun_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne) α), ← Real.rpow_mul (abs_nonneg y),
      mul_one_div_cancel hα.ne', Real.rpow_one, abs_of_neg hy, neg_neg]
  · simp [Gfun]
  · rw [Real.sign_of_pos hy, one_mul, Gfun_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy.ne') α),
      ← Real.rpow_mul (abs_nonneg y), mul_one_div_cancel hα.ne', Real.rpow_one, abs_of_pos hy]

/-- Bernoulli's inequality for `G_α`: for `y > 0`, `G_α(y) + r ≤ G_α(y + α r y^{1 - 1/α})`, i.e.
the `G_α`-preimage of an interval of length `r` starting at `G_α(y)` has length
`≤ α r y^{1-1/α}`. -/
lemma Gfun_add_le {α r y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 ≤ r) (hy : 0 < y) :
    Gfun α y + r ≤ Gfun α (y + α * r * y ^ (1 - 1 / α)) := by
  set p := 1 / α with hp_def
  have hp : 1 ≤ p := by rw [hp_def, le_div_iff₀ hα0]; linarith
  have hpα : p * α = 1 := by rw [hp_def]; field_simp
  set L := α * r * y ^ (1 - p) with hL_def
  have hL : 0 ≤ L := by positivity
  have hyL : 0 < y + L := by linarith
  rw [Gfun_of_pos hy, Gfun_of_pos hyL]
  have key : y ^ (1 - p) * y ^ p = y := by rw [← Real.rpow_add hy]; simp
  have hB := one_add_mul_self_le_rpow_one_add (s := L / y)
    (by have : 0 ≤ L / y := by positivity
        linarith) hp
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy.le p
  calc y ^ p + r = y ^ p * (1 + p * (L / y)) := by
        have : y ^ p * (1 + p * (L / y)) = y ^ p + (p * α) * r * (y ^ (1 - p) * y ^ p) / y := by
          rw [hL_def]; ring
        rw [this, hpα, key]; field_simp
    _ ≤ y ^ p * (1 + L / y) ^ p := by gcongr
    _ = (y * (1 + L / y)) ^ p := by rw [Real.mul_rpow hy.le (by positivity)]
    _ = (y + L) ^ p := by congr 1; field_simp

/-- If every density ratio at scale `r` exceeds `b` and `j ≤ b r`, then every open interval of
length `r` contains the images `G_α(z)` of `j` distinct points `z ∈ Γ`. -/
lemma exists_finset_Ioo {α : ℝ} (hα : 0 < α) {Γ : Set ℝ} {r : ℝ} (hr : 0 < r) {b : ℝ≥0∞}
    (hb : ∀ q ∈ densityRatios (Gfun α) Γ r, b < q) {j : ℕ}
    (hj : (j : ℝ≥0∞) ≤ b * ENNReal.ofReal r) (c : ℝ) :
    ∃ S : Finset ℝ, S.card = j ∧ ∀ z ∈ S, z ∈ Γ ∧ Gfun α z ∈ Ioo c (c + r) := by
  set B := Metric.ball (c + r / 2) (r / 2) with hB_def
  have hB : B = Ioo c (c + r) := by rw [hB_def, Real.ball_eq_Ioo]; congr 1 <;> ring
  have hvol : volume B = ENNReal.ofReal r := by rw [hB_def, Real.volume_ball]; congr 1; ring
  have hmem : ((Gfun α '' Γ ∩ B).encard : ℝ≥0∞) / volume B ∈ densityRatios (Gfun α) Γ r :=
    ⟨c + r / 2, r / 2, by positivity, by rw [(Gfun_surjective hα).range_eq]; exact subset_univ _,
      hvol, rfl⟩
  have h1 := hb _ hmem
  rw [hvol, ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hr)) (Or.inl ENNReal.ofReal_ne_top)]
    at h1
  have h2 : ((j : ℕ∞) : ℝ≥0∞) < ((Gfun α '' Γ ∩ B).encard : ℝ≥0∞) := by
    rw [ENat.toENNReal_coe]; exact hj.trans_lt h1
  have h3 : (j : ℕ∞) ≤ (Γ ∩ Gfun α ⁻¹' B).encard := by
    rw [ENat.toENNReal_lt] at h2
    calc (j : ℕ∞) ≤ (Gfun α '' Γ ∩ B).encard := h2.le
      _ = (Gfun α '' (Γ ∩ Gfun α ⁻¹' B)).encard := by rw [Set.image_inter_preimage]
      _ ≤ (Γ ∩ Gfun α ⁻¹' B).encard := Set.encard_image_le _ _
  obtain ⟨t, ht, htj⟩ := Set.exists_subset_encard_eq h3
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htj
  refine ⟨htfin.toFinset, ?_, ?_⟩
  · have := htfin.encard_eq_coe_toFinset_card
    rw [htj] at this
    exact_mod_cast this.symm
  · intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨hzΓ, hzB⟩ := ht hz
    exact ⟨hzΓ, hB ▸ hzB⟩

/-! ### Proposition 3.4 -/

/-- **Proposition 3.4** (`prop:JM-decay`). Let `f ∈ 𝒮(ℝ)`, `0 < α, s < 1`, and `Γ ⊆ ℝ` discrete with
`D^-_{G_α}(Γ) > 0`. If `(-Δ)^s f` vanishes on `Γ`, then for every `j ∈ ℕ` (`j ≥ 1`) there is
`R_j > 0` such that for `|x| ≥ R_j`,
`|(-Δ)^s f(x)| ≲ (∫ |𝓕 f(ξ)| |ξ|^{j+2s} dξ) |x|^{j(1-1/α)}`,
with an implicit constant independent of `x`. -/
theorem proposition_3_4 {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (f : 𝓢(ℝ, ℂ)) {Γ : Set ℝ} (hΓ : IsDiscreteSet Γ) (hD : 0 < lowerDensity (Gfun α) Γ)
    (hzero : ∀ γ ∈ Γ, fracLap s f γ = 0) (j : ℕ) (hj : 1 ≤ j) :
    ∃ R > 0, ∃ C : ℝ, ∀ x : ℝ, R ≤ |x| →
      ‖fracLap s f x‖ ≤
        C * (∫ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ * |ξ| ^ ((j : ℝ) + 2 * s)) * |x| ^ ((j : ℝ) * (1 - 1 / α)) := by
  -- a uniform lower bound `b` for the density ratios at all scales `r ≥ r₀`
  obtain ⟨b, hb0, hbD⟩ := exists_between hD
  have hbtop : b ≠ ⊤ := ne_top_of_lt hbD
  have hbD' : b < liminf (fun r : ℝ => sInf (densityRatios (Gfun α) Γ r)) atTop := hbD
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hbD')
  have hbreal : 0 < b.toReal := ENNReal.toReal_pos hb0.ne' hbtop
  -- a fixed scale `r` at which every interval of length `r` carries `j` points of `G_α(Γ)`
  set r := max (max r₀ 1) ((j : ℝ) / b.toReal) with hr_def
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hrr₀ : r₀ ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hjr : (j : ℝ≥0∞) ≤ b * ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hbtop, ← ENNReal.ofReal_mul hbreal.le, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have : (j : ℝ) / b.toReal ≤ r := le_max_right _ _
    rw [div_le_iff₀ hbreal] at this
    linarith
  have hb : ∀ q ∈ densityRatios (Gfun α) Γ r, b < q := fun q hq =>
    (hr₀ r hrr₀).trans_le (sInf_le hq)
  -- `j` zeros within distance `L x = α r |x|^{1 - 1/α}` of every `x ≠ 0`
  set L : ℝ → ℝ := fun x => α * r * |x| ^ (1 - 1 / α) with hL_def
  have hL0 : ∀ x, 0 ≤ L x := fun x => by positivity
  have hzeros : ∀ x : ℝ, x ≠ 0 → ∃ S : Finset ℝ, S.card = j ∧
      ∀ z ∈ S, z ∈ Icc (x - L x) (x + L x) ∧ fracLap s f z = 0 := by
    intro x hx
    rcases hx.lt_or_gt with hneg | hpos
    · -- `x < 0`: use the interval `(G_α(x) - r, G_α(x))`
      obtain ⟨S, hS, hSz⟩ := exists_finset_Ioo hα0 hr0 hb hjr (Gfun α x - r)
      refine ⟨S, hS, fun z hz => ?_⟩
      obtain ⟨hzΓ, hz1, hz2⟩ := hSz z hz
      have hzx : z < x := (Gfun_monotone hα0).reflect_lt (by linarith)
      have hxz : x - L x < z := by
        apply (Gfun_monotone hα0).reflect_lt
        have h1 := Gfun_add_le hα0 hα1 hr0.le (abs_pos.mpr hx)
        have h2 : x - L x = -(|x| + α * r * |x| ^ (1 - 1 / α)) := by
          simp only [hL_def, abs_of_neg hneg]; ring
        have h3 : Gfun α x = -Gfun α |x| := by rw [abs_of_neg hneg, Gfun_neg, neg_neg]
        rw [h2, Gfun_neg]
        linarith
      exact ⟨⟨hxz.le, by linarith [hL0 x]⟩, hzero z hzΓ⟩
    · -- `x > 0`: use the interval `(G_α(x), G_α(x) + r)`
      obtain ⟨S, hS, hSz⟩ := exists_finset_Ioo hα0 hr0 hb hjr (Gfun α x)
      refine ⟨S, hS, fun z hz => ?_⟩
      obtain ⟨hzΓ, hz1, hz2⟩ := hSz z hz
      have hxz : x < z := (Gfun_monotone hα0).reflect_lt hz1
      have hzx : z < x + L x := by
        apply (Gfun_monotone hα0).reflect_lt
        have h1 := Gfun_add_le hα0 hα1 hr0.le hpos
        have h2 : x + L x = x + α * r * x ^ (1 - 1 / α) := by simp only [hL_def, abs_of_pos hpos]
        rw [h2]
        linarith
      exact ⟨⟨by linarith [hL0 x], hzx.le⟩, hzero z hzΓ⟩
  -- the bound `‖D^j (-Δ)^s f‖ ≤ (2π)^j ∫ |𝓕 f(ξ)| |ξ|^{j+2s} dξ`
  set g := fracLap s ⇑f with hg_def
  set I := ∫ ξ : ℝ, ‖𝓕 (⇑f) ξ‖ * |ξ| ^ ((j : ℝ) + 2 * s) with hI_def
  have hgj : ContDiff ℝ j g := (contDiff_fracLap f hs0.le).of_le (by exact_mod_cast le_top)
  have hIeq : ∫ ξ : ℝ, ‖ξ‖ ^ j * ‖fracSymbol s f ξ‖ = I := by
    rw [hI_def]
    congr 1
    ext ξ
    simp only [fracSymbol, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Real.rpow_add' (abs_nonneg ξ) (by positivity), Real.rpow_natCast,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
    ring
  have hbound : ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ (2 * π) ^ j * I := fun y =>
    hIeq ▸ norm_iteratedFDeriv_fracLap_le f hs0.le j y
  -- the iterated Rolle estimate for the real and imaginary parts on `[x - L x, x + L x]`
  have hpart : ∀ (P : ℂ →L[ℝ] ℝ), ‖P‖ = 1 → ∀ x : ℝ, x ≠ 0 →
      |(P ∘ g) x| ≤ (2 * π) ^ j * I * ((x + L x) - (x - L x)) ^ j := by
    intro P hP x hx
    obtain ⟨S, hS, hSz⟩ := hzeros x hx
    refine abs_le_of_card_zeros (by linarith [hL0 x]) j (P.contDiff.comp hgj)
      ⟨S, hS, fun z hz => ⟨(hSz z hz).1, by simp [(hSz z hz).2]⟩⟩ (fun y _ => ?_) x
      ⟨by linarith [hL0 x], by linarith [hL0 x]⟩
    have := P.norm_iteratedFDeriv_comp_left (x := y) hgj.contDiffAt (n := j) le_rfl
    rw [hP, one_mul] at this
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact this.trans (hbound y)
  refine ⟨1, one_pos, 2 * (2 * π) ^ j * (2 * α * r) ^ j, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hRe := hpart Complex.reCLM Complex.reCLM_norm x hx0
  have hIm := hpart Complex.imCLM Complex.imCLM_norm x hx0
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hRe hIm
  have hpow : |x| ^ ((j : ℝ) * (1 - 1 / α)) = (|x| ^ (1 - 1 / α)) ^ j := by
    rw [mul_comm, Real.rpow_mul (abs_nonneg x), Real.rpow_natCast]
  calc ‖g x‖ ≤ |(g x).re| + |(g x).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (2 * π) ^ j * I * ((x + L x) - (x - L x)) ^ j +
        (2 * π) ^ j * I * ((x + L x) - (x - L x)) ^ j := add_le_add hRe hIm
    _ = 2 * (2 * π) ^ j * (2 * α * r) ^ j * I * |x| ^ ((j : ℝ) * (1 - 1 / α)) := by
      rw [hpow]; simp only [hL_def]; ring

end FLUP
