# Lean source change: the existence of Gevrey bump functions becomes a cited result

The companion `papers/fractional-laplacian-uniqueness/` was edited directly on 2026-12-04: its Lean data
(`assets/lean-data.js`) now shows the formalization below, in which the explicit construction of compactly
supported Gevrey functions is replaced by the cited result `FLUP.GevreyBumps`, taken as an explicit hypothesis.
The Lean project itself (folder `lean` of `Projects/fractional-laplacain-UP`, with `companion/build.py`) was not
on this computer, and no Lean toolchain was installed, so **these edits have not been compiled**.

To make the source match the site:

1. apply the edits below to the Lean project (they are mechanical: one new definition, 38 declarations
   removed, and a hypothesis `G` threaded through the 11 declarations that used the construction);
2. run `lake build`, then `lake env lean scripts/ExtractDecls.lean`, and check that `#print axioms` still lists
   only `propext`, `Classical.choice` and `Quot.sound`;
3. rebuild the companion with `companion/build.py`; the hand-written texts changed on the site (the Extended
   details of every step, the Gevrey step, the statuses and the chapter on the formalization) must be carried
   into the builder's sources first, since the build replaces the whole folder;
4. update the footer of `index.html` (source digest and date of the check), which still describe the last
   compiled version.

Line numbers refer to the files as they were extracted on 2026-11-27.

## 1. `FractionalLaplacianUP/Sec4/Gevrey.lean`

Delete lines 177–619, from `def GevreyBd` to the end of `exists_gevrey_bump` (the explicit
construction: `GevreyBd` and its API, `psiK`, `GK`, `AK`, `phiK`, `bumpFn` and their lemmas,
38 declarations in all, none used elsewhere). Put in their place:

```lean
/-- **Compactly supported Gevrey functions** (§4.1, a cited result). For every `r > 1` the Gevrey
class `G^r(V)` contains nonnegative functions supported in any prescribed ball and positive at its
centre. This classical fact (Gevrey, 1918; see [Rod93, Sections 1.4–1.6]) is not proved here: the
theorems that use it take a proof of `GevreyBumps` as an explicit hypothesis, never as an axiom. -/
def GevreyBumps : Prop :=
  ∀ ⦃r : ℝ⦄, 1 < r → ∀ (ξ₀ : V) ⦃ρ : ℝ⦄, 0 < ρ →
    ∃ h : V → ℝ, IsGevrey r univ (fun ξ => (h ξ : ℂ)) ∧ (∀ ξ, 0 ≤ h ξ) ∧ 0 < h ξ₀ ∧
      tsupport h ⊆ Metric.ball ξ₀ ρ
```

If the module docstring of this file describes the construction, replace that sentence by a
reference to the cited result `GevreyBumps`.

## 2. `FLUP.proposition_4_2_of_unit` in `FractionalLaplacianUP/Sec4/PhiPsi.lean`

Replace

```lean
/-- Proposition 4.2 on a finite-dimensional real inner product space containing a unit
vector `e`. -/
theorem proposition_4_2_of_unit (e : V) (he : ‖e‖ = 1) {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
```

by

```lean
/-- Proposition 4.2 on a finite-dimensional real inner product space containing a unit
vector `e`, assuming the existence of compactly supported Gevrey functions `G` (§4.1, cited). -/
theorem proposition_4_2_of_unit (G : GevreyBumps (V := V)) (e : V) (he : ‖e‖ = 1) {s δ : ℝ}
    (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
```

Replace

```lean
  -- two bumps, supported near `(5/4) e` and `(7/4) e`
```

by

```lean
  -- two Gevrey bumps, given by `G`, supported near `(5/4) e` and `(7/4) e`
```

Replace

```lean
:= exists_gevrey_bump hr ξ₁ hρ
```

by

```lean
:= G hr ξ₁ hρ
```

Replace

```lean
:= exists_gevrey_bump hr ξ₂ hρ
```

by

```lean
:= G hr ξ₂ hρ
```

## 3. `FLUP.proposition_4_2` in `FractionalLaplacianUP/Sec4/PhiPsi.lean`

Replace

```lean
/-- **Proposition 4.2** (`prop:phi-psi`). Let `s > 0`, `U = {ξ ∈ ℝ^d : 1 < |ξ| < 2}`, `0 < δ < 1`.
```

by

```lean
/-- **Proposition 4.2** (`prop:phi-psi`), assuming the existence of compactly supported Gevrey
functions `G` (§4.1, cited). Let `s > 0`, `U = {ξ ∈ ℝ^d : 1 < |ξ| < 2}`, `0 < δ < 1`.
```

Replace

```lean
theorem proposition_4_2 {d : ℕ} (hd : 1 ≤ d) {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
```

by

```lean
theorem proposition_4_2 {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d)))
    (hd : 1 ≤ d) {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
```

Replace

```lean
  exact proposition_4_2_of_unit (EuclideanSpace.single
```

by

```lean
  exact proposition_4_2_of_unit G (EuclideanSpace.single
```

## 4. `FLUP.theorem_4_7` in `FractionalLaplacianUP/Sec4/Interpolation.lean`

Replace

```lean
/-- **Theorem 4.7** (`thm:interpol-NUP`). Let `0 < ρ < η < 1`, `s > 0`, `Λ, M ⊆ ℝ^d`
```

by

```lean
/-- **Theorem 4.7** (`thm:interpol-NUP`), assuming the existence of compactly supported Gevrey
functions `G` (§4.1, cited). Let `0 < ρ < η < 1`, `s > 0`, `Λ, M ⊆ ℝ^d`
```

Replace

```lean
theorem theorem_4_7 {d : ℕ} (hd : 1 ≤ d) {ρ η s : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hη1 : η < 1)
```

by

```lean
theorem theorem_4_7 {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {ρ η s : ℝ} (hρ0 : 0 < ρ) (hρη : ρ < η) (hη1 : η < 1)
```

Replace

```lean
:= proposition_4_2 hd hs hδ0 hδ1
```

by

```lean
:= proposition_4_2 G hd hs hδ0 hδ1
```

## 5. `FLUP.theorem_1_2` in `FractionalLaplacianUP/Sec4/TheoremNUP.lean`

Replace

```lean
/-- **Theorem 1.2** (`thm:nup-strong`). Let `0 < ρ < 1`, `s > 0`, `0 < p, q < 1`, and let
```

by

```lean
/-- **Theorem 1.2** (`thm:nup-strong`), assuming the existence of compactly supported Gevrey
functions `G` (§4.1, cited). Let `0 < ρ < 1`, `s > 0`, `0 < p, q < 1`, and let
```

Replace

```lean
theorem theorem_1_2 {d : ℕ} (hd : 1 ≤ d) {ρ s p q : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : 0 < s)
```

by

```lean
theorem theorem_1_2 {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {ρ s p q : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hs : 0 < s)
```

Replace

```lean
:= theorem_4_7 hd hρ0 hρη hη1 hs hΓ hM one_pos
```

by

```lean
:= theorem_4_7 G hd hρ0 hρη hη1 hs hΓ hM one_pos
```

## 6. `FLUP.log_threshold` in `FractionalLaplacianUP/Sec1/Examples.lean`

Replace

```lean
/-- After Theorem 1.2 (logarithmic threshold): for `α, β > 1`, `c₁, c₂, s > 0` and `0 < p, q < 1`,
```

by

```lean
/-- After Theorem 1.2 (logarithmic threshold), assuming the existence of compactly supported
Gevrey functions `G` (§4.1, cited): for `α, β > 1`, `c₁, c₂, s > 0` and `0 < p, q < 1`,
```

Replace

```lean
theorem log_threshold {d : ℕ} (hd : 1 ≤ d) {α β c₁ c₂ s p q : ℝ} (hα : 1 < α) (hβ : 1 < β)
```

by

```lean
theorem log_threshold {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {α β c₁ c₂ s p q : ℝ} (hα : 1 < α) (hβ : 1 < β)
```

Replace

```lean
:= theorem_1_2 hd hρ0 hρ1 hs hp0 hp1 hq0 hq1 hΛ hM
```

by

```lean
:= theorem_1_2 G hd hρ0 hρ1 hs hp0 hp1 hq0 hq1 hΛ hM
```

## 7. `FLUP.remark_4_10_nontrivial` in `FractionalLaplacianUP/Sec4/Remark410.lean`

Replace

```lean
/-- **Remark 4.10** (`rem:GS-nonempt`), second half. For `0 < s < 1` and `0 < p, q < 1`, with
```

by

```lean
/-- **Remark 4.10** (`rem:GS-nonempt`), second half, assuming the existence of compactly supported
Gevrey functions `G` (§4.1, cited). For `0 < s < 1` and `0 < p, q < 1`, with
```

Replace

```lean
theorem remark_4_10_nontrivial {d : ℕ} (hd : 1 ≤ d) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
```

by

```lean
theorem remark_4_10_nontrivial {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d)))
    (hd : 1 ≤ d) {s p q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
```

Replace

```lean
:= proposition_4_2 hd hs0 hγ0 hγ1
```

by

```lean
:= proposition_4_2 G hd hs0 hγ0 hγ1
```

## 8. `FLUP.corollary_6_1_ii` in `FractionalLaplacianUP/Sec6/Extension.lean`

Replace

```lean
/-- **Corollary 6.1 (ii)** (`cor:UC-extension`), conditional on (2.3). Let `0 < ρ, s < 1` and
```

by

```lean
/-- **Corollary 6.1 (ii)** (`cor:UC-extension`), conditional on (2.3) and on the existence of
compactly supported Gevrey functions `G` (§4.1, cited). Let `0 < ρ, s < 1` and
```

Replace

```lean
theorem corollary_6_1_ii {d : ℕ} (hd : 1 ≤ d) {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
```

by

```lean
theorem corollary_6_1_ii {d : ℕ} (G : GevreyBumps (V := EuclideanSpace ℝ (Fin d))) (hd : 1 ≤ d)
    {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
```

Replace

```lean
:= theorem_1_2 hd hρ0 hρ1 hs0 (p := 1 / 2)
```

by

```lean
:= theorem_1_2 G hd hρ0 hρ1 hs0 (p := 1 / 2)
```

## 9. `FLUP.DeBranges.Construction.exists_w` in `FractionalLaplacianUP/Sec5/DeBranges/Construction.lean`

Replace

```lean
(`ŵ` is a Gevrey bump of order `1/r` supported in `(1, 2)`), all of whose derivatives are bounded
by `C e^{-c|x|^r}` (Remark 4.1). -/
lemma exists_w {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
```

by

```lean
(`ŵ` is a Gevrey bump of order `1/r` supported in `(1, 2)`, given by the cited existence result
`G`), all of whose derivatives are bounded by `C e^{-c|x|^r}` (Remark 4.1). -/
lemma exists_w (G : GevreyBumps (V := ℝ)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
```

Replace

```lean
    exists_gevrey_bump hr' (3 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
```

by

```lean
    G hr' (3 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
```

## 10. `FLUP.DeBranges.exists_double_zero_function` in `FractionalLaplacianUP/Sec5/DeBranges/Construction.lean`

Replace

```lean
/-- **The construction in the proof of Theorem 1.4**, assuming the cited results `T`. -/
```

by

```lean
/-- **The construction in the proof of Theorem 1.4**, assuming the cited results `T` and `G`. -/
```

Replace

```lean
theorem exists_double_zero_function (T : Toolbox) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
```

by

```lean
theorem exists_double_zero_function (T : Toolbox) (G : GevreyBumps (V := ℝ)) {α r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
```

Replace

```lean
:= exists_w hr0 hr1
```

by

```lean
:= exists_w G hr0 hr1
```

## 11. `FLUP.theorem_1_4` in `FractionalLaplacianUP/Sec5/TheoremDeBranges.lean`

Replace

```lean
/-- **Theorem 1.4** (`thm:debranges-nup`), assuming the cited results `T`. Let `0 < α, p, q < 1` and
`Λ, M ⊆ ℝ` discrete with `D^+_{G_α}(Λ), D^+_{G_α}(M) < ∞`. Then `(Λ, M)` is a `NUP_{1/2}` for
`𝒮_{1/2}^{p,q}(ℝ) ∩ 𝓗(ℝ)`. -/
```

by

```lean
/-- **Theorem 1.4** (`thm:debranges-nup`), assuming the cited results `T` and `G`. Let
`0 < α, p, q < 1` and `Λ, M ⊆ ℝ` discrete with `D^+_{G_α}(Λ), D^+_{G_α}(M) < ∞`. Then `(Λ, M)` is
a `NUP_{1/2}` for `𝒮_{1/2}^{p,q}(ℝ) ∩ 𝓗(ℝ)`. -/
```

Replace

```lean
theorem theorem_1_4 (T : DeBranges.Toolbox) {α p q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
```

by

```lean
theorem theorem_1_4 (T : DeBranges.Toolbox) (G : GevreyBumps (V := ℝ)) {α p q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
```

Replace

```lean
DeBranges.exists_double_zero_function T hα0 hα1
```

by

```lean
DeBranges.exists_double_zero_function T G hα0 hα1
```

## 12. `FLUP.corollary_1_5_ii` in `FractionalLaplacianUP/Sec5/TheoremDeBranges.lean`

Replace

```lean
/-- **Corollary 1.5 (ii)** (`cor:HT`, item `item:2-HT`), assuming the cited results `T`. Under the
hypotheses of Theorem 1.4,
```

by

```lean
/-- **Corollary 1.5 (ii)** (`cor:HT`, item `item:2-HT`), assuming the cited results `T` and `G`.
Under the hypotheses of Theorem 1.4,
```

Replace

```lean
theorem corollary_1_5_ii (T : DeBranges.Toolbox) {α p q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
```

by

```lean
theorem corollary_1_5_ii (T : DeBranges.Toolbox) (G : GevreyBumps (V := ℝ)) {α p q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
```

Replace

```lean
DeBranges.exists_double_zero_function T hα0 hα1
```

by

```lean
DeBranges.exists_double_zero_function T G hα0 hα1
```
