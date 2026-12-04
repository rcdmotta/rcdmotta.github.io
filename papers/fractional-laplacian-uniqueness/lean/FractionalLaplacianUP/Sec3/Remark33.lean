import FractionalLaplacianUP.Defs

/-!
# Remark 3.3: a gap criterion for `D_F^- > 0` in dimension one

Let `Γ = {γ_j}_{j ∈ ℤ}` be strictly increasing with `γ_j → ±∞` as `j → ±∞`, and `F` one of the
changes of variables (1.6) in dimension one.  Then `D_F^-(Γ) > 0` iff
`limsup_{j → ±∞} F'(γ_j)(γ_{j+1} - γ_j) < ∞` (3.5); the condition
`liminf_{j → ±∞} F'(γ_j)(γ_{j+1} - γ_j) > 0` implies `D_F^+(Γ) < ∞`; the converse of the last
implication fails in general.  Stated here for `F = G_α` (`0 < α < 1`) and `F = Φ_{α,c}`
(`α, c > 0`), the cases used in the paper.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

/-- `limsup_{j → +∞} a_j < ∞` and `limsup_{j → -∞} a_j < ∞`. -/
def BoundedAtBothEnds (a : ℤ → ℝ) : Prop :=
  (∃ C, ∀ᶠ j in atTop, a j ≤ C) ∧ (∃ C, ∀ᶠ j in atBot, a j ≤ C)

/-- `liminf_{j → +∞} a_j > 0` and `liminf_{j → -∞} a_j > 0`. -/
def PositiveAtBothEnds (a : ℤ → ℝ) : Prop :=
  (∃ c > 0, ∀ᶠ j in atTop, c ≤ a j) ∧ (∃ c > 0, ∀ᶠ j in atBot, c ≤ a j)

namespace Remark33

/-! ### Density ratios in dimension one -/

lemma ball_half (p r : ℝ) : Metric.ball (p + r / 2) (r / 2) = Ioo p (p + r) := by
  rw [Real.ball_eq_Ioo]; congr 1 <;> ring

lemma two_mul_eq_of_volume {x R r : ℝ} (hR : 0 < R)
    (h : volume (Metric.ball x R) = ENNReal.ofReal r) : 2 * R = r := by
  rw [Real.volume_ball] at h
  by_cases hr : 0 ≤ r
  · exact (ENNReal.ofReal_eq_ofReal_iff (by linarith) hr).1 h
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hr).le, ENNReal.ofReal_eq_zero] at h
    linarith

/-- A uniform lower bound `#(F(Γ) ∩ B) ≥ δ |B|` for all admissible balls of large measure gives
`D_F^-(Γ) > 0`. -/
lemma lowerDensity_pos_of {F : ℝ → ℝ} {Γ : Set ℝ} {δ r₀ : ℝ} (hδ : 0 < δ)
    (h : ∀ r, r₀ ≤ r → ∀ x R, 0 < R → 2 * R = r →
      ENNReal.ofReal (δ * r) ≤ ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞)) :
    0 < lowerDensity F Γ := by
  have hev : ∀ᶠ r in atTop, ENNReal.ofReal δ ≤ sInf (densityRatios F Γ r) := by
    filter_upwards [eventually_ge_atTop r₀] with r hr
    refine le_sInf ?_
    rintro q ⟨x, R, hR, -, hvol, rfl⟩
    have h2R := two_mul_eq_of_volume hR hvol
    have hr0 : 0 < r := by linarith
    rw [hvol, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hr0))
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hδ.le]
    exact h r hr x R hR h2R
  exact (ENNReal.ofReal_pos.2 hδ).trans_le (le_liminf_of_le (by isBoundedDefault) hev)

/-- A uniform upper bound `#(F(Γ) ∩ B) ≤ C |B|` for all balls of large measure gives
`D_F^+(Γ) < ∞`. -/
lemma upperDensity_lt_top_of {F : ℝ → ℝ} {Γ : Set ℝ} {C r₀ : ℝ}
    (h : ∀ r, r₀ ≤ r → ∀ x R, 0 < R → 2 * R = r →
      ((F '' Γ ∩ Metric.ball x R).encard : ℝ≥0∞) ≤ ENNReal.ofReal (C * r)) :
    upperDensity F Γ < ⊤ := by
  have hev : ∀ᶠ r in atTop, sSup (densityRatios F Γ r) ≤ ENNReal.ofReal C := by
    filter_upwards [eventually_ge_atTop r₀] with r hr
    refine sSup_le ?_
    rintro q ⟨x, R, hR, -, hvol, rfl⟩
    have h2R := two_mul_eq_of_volume hR hvol
    have hr0 : 0 < r := by linarith
    rw [hvol, ENNReal.div_le_iff (by simpa using hr0) ENNReal.ofReal_ne_top]
    calc _ ≤ ENNReal.ofReal (C * r) := h r hr x R hR h2R
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal r := by
          by_cases hC : 0 ≤ C
          · rw [ENNReal.ofReal_mul hC]
          · rw [ENNReal.ofReal_of_nonpos (by nlinarith)]; exact zero_le
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top

/-- Empty admissible intervals of every length force `D_F^-(Γ) = 0`. -/
lemma lowerDensity_eq_zero_of {F : ℝ → ℝ} {Γ : Set ℝ}
    (h : ∀ r, 0 < r → ∃ p, Ioo p (p + r) ⊆ range F ∧ F '' Γ ∩ Ioo p (p + r) = ∅) :
    lowerDensity F Γ = 0 := by
  have hev : ∀ᶠ r in atTop, sInf (densityRatios F Γ r) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    obtain ⟨p, hsub, hemp⟩ := h r hr
    refine le_antisymm (sInf_le_of_le ⟨p + r / 2, r / 2, by positivity,
      by rw [ball_half]; exact hsub, by rw [Real.volume_ball]; congr 1; ring, rfl⟩ ?_) zero_le
    rw [ball_half, hemp]
    simp
  rw [lowerDensity, liminf_congr hev, liminf_const]

/-! ### Counting the points of an increasing sequence in an interval -/

/-- If the gaps of `a` after the index `i₀` (with `a i₀ ≤ p`) are at most `L` below `q`, then
`(p, q)` contains at least `n` points of `a` as soon as `p + (n + 1) L ≤ q`. -/
lemma count_lower {a : ℤ → ℝ} (ha : StrictMono a) (htop : Tendsto a atTop atTop)
    {i₀ : ℤ} {p q L : ℝ} (hL : 0 < L) (hi₀ : a i₀ ≤ p)
    (hgap : ∀ j, i₀ ≤ j → a j < q → a (j + 1) ≤ a j + L) (n : ℕ)
    (hn : p + (n + 1) * L ≤ q) :
    (n : ℕ∞) ≤ (range a ∩ Ioo p q).encard := by
  classical
  have hex : ∃ k : ℕ, p < a (i₀ + k) := by
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (htop.eventually_gt_atTop p)
    exact ⟨(J - i₀).toNat, hJ _ (by omega)⟩
  have hk₀ : p < a (i₀ + (Nat.find hex : ℕ)) := Nat.find_spec hex
  have hk₀0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk₀
    simp only [CharP.cast_eq_zero, add_zero] at hk₀
    linarith
  have hprev : a (i₀ + ((Nat.find hex - 1 : ℕ) : ℤ)) ≤ p :=
    not_lt.1 (Nat.find_min hex (by omega))
  have hpq : p < q := by
    have : 0 < ((n : ℝ) + 1) * L := by positivity
    linarith
  obtain ⟨j₀, hj₀def⟩ : ∃ j₀ : ℤ, j₀ = i₀ + (Nat.find hex : ℕ) := ⟨_, rfl⟩
  rw [← hj₀def] at hk₀
  have hj₀ : a j₀ ≤ p + L := by
    have h1 := hgap (i₀ + ((Nat.find hex - 1 : ℕ) : ℤ)) (by omega) (by linarith)
    have h2 : i₀ + ((Nat.find hex - 1 : ℕ) : ℤ) + 1 = j₀ := by omega
    rw [h2] at h1
    linarith
  have hbound : ∀ k : ℕ, k < n → a (j₀ + k) ≤ p + (k + 1) * L := by
    intro k
    induction k with
    | zero => intro _; simpa using hj₀
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hk' : ((k : ℝ) + 1) + 1 ≤ n := by exact_mod_cast hk
      have hlt : a (j₀ + k) < q := by nlinarith [mul_le_mul_of_nonneg_right hk' hL.le]
      have h2 := hgap (j₀ + k) (by omega) hlt
      have h3 : j₀ + ((k + 1 : ℕ) : ℤ) = j₀ + k + 1 := by push_cast; ring
      have h4 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [h3, h4]
      linarith
  have hsub : (fun k : ℕ => a (j₀ + k)) '' (Iio n) ⊆ range a ∩ Ioo p q := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨⟨_, rfl⟩, hk₀.trans_le (ha.monotone (by omega)), ?_⟩
    have h1 := hbound k hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right hk' hL.le]
  have hinj : InjOn (fun k : ℕ => a (j₀ + k)) (Iio n) := by
    intro k₁ _ k₂ _ h
    have := ha.injective h
    omega
  calc (n : ℕ∞) = (Iio n).encard := by
        rw [← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
    _ = _ := hinj.encard_image.symm
    _ ≤ _ := Set.encard_le_encard hsub

/-- If `a` grows at least linearly up to an additive constant, every interval of length `ℓ`
contains at most `2 (ℓ + C)/m + 1` of its points. -/
lemma count_upper {a : ℤ → ℝ} {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hgrow : ∀ i (n : ℕ), m * n ≤ a (i + n) - a i + C) {p q : ℝ} (hpq : p ≤ q) :
    ((range a ∩ Ioo p q).encard : ℝ≥0∞) ≤ ENNReal.ofReal (2 * ((q - p + C) / m) + 1) := by
  rcases (range a ∩ Ioo p q).eq_empty_or_nonempty with hemp | ⟨_, ⟨i, rfl⟩, hi⟩
  · rw [hemp]; simp
  set N := ⌊(q - p + C) / m⌋₊ with hN
  have key : ∀ i' (n : ℕ), a i' ∈ Ioo p q → a (i' + n) ∈ Ioo p q → n ≤ N := by
    intro i' n h1 h2
    have := hgrow i' n
    apply Nat.le_floor
    rw [le_div_iff₀ hm]
    linarith [h1.1, h2.2]
  have hsub : range a ∩ Ioo p q ⊆ a '' ((Finset.Icc (i - N) (i + N) : Finset ℤ) : Set ℤ) := by
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    refine ⟨j, ?_, rfl⟩
    rw [Finset.coe_Icc, Set.mem_Icc]
    rcases le_total i j with hij | hij
    · obtain ⟨n, rfl⟩ := Int.le.dest hij
      have := key i n hi hj
      omega
    · obtain ⟨n, rfl⟩ := Int.le.dest hij
      have := key j n hj hi
      omega
  have hcard : (((Finset.Icc (i - N) (i + N) : Finset ℤ) : Set ℤ).encard) = ((2 * N + 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]
    congr 1
    omega
  calc ((range a ∩ Ioo p q).encard : ℝ≥0∞)
      ≤ ((a '' ((Finset.Icc (i - N) (i + N) : Finset ℤ) : Set ℤ)).encard : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (Set.encard_le_encard hsub)
    _ ≤ ((((Finset.Icc (i - N) (i + N) : Finset ℤ) : Set ℤ).encard : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (Set.encard_image_le _ _)
    _ = ((2 * N + 1 : ℕ) : ℝ≥0∞) := by rw [hcard, ENat.toENNReal_coe]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast]
        apply ENNReal.ofReal_le_ofReal
        have := Nat.floor_le (div_nonneg (by linarith) hm.le : 0 ≤ (q - p + C) / m)
        push_cast
        linarith

/-- Gaps bounded below by `m` give linear growth. -/
lemma grow_of_gap {a : ℤ → ℝ} {m : ℝ} (h : ∀ j, m ≤ a (j + 1) - a j) (i : ℤ) (n : ℕ) :
    m * n ≤ a (i + n) - a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h (i + n)
    have h2 : i + ((n + 1 : ℕ) : ℤ) = i + n + 1 := by push_cast; ring
    rw [h2]
    push_cast
    linarith

/-- Eventual upper bounds at both ends give a global upper bound. -/
lemma exists_global_upper {g : ℤ → ℝ} {C₁ C₂ : ℝ} (h₁ : ∀ᶠ j in atTop, g j ≤ C₁)
    (h₂ : ∀ᶠ j in atBot, g j ≤ C₂) : ∃ L > 0, ∀ j, g j ≤ L := by
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 h₁
  obtain ⟨J₂, hJ₂⟩ := eventually_atBot.1 h₂
  have hS : 0 ≤ ∑ i ∈ Finset.Icc J₂ J₁, |g i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨|C₁| + |C₂| + ∑ i ∈ Finset.Icc J₂ J₁, |g i| + 1, by positivity, fun j => ?_⟩
  by_cases hj₁ : J₁ ≤ j
  · linarith [hJ₁ j hj₁, le_abs_self C₁, abs_nonneg C₂]
  by_cases hj₂ : j ≤ J₂
  · linarith [hJ₂ j hj₂, le_abs_self C₂, abs_nonneg C₁]
  have : |g j| ≤ ∑ i ∈ Finset.Icc J₂ J₁, |g i| :=
    Finset.single_le_sum (f := fun i => |g i|) (fun i _ => abs_nonneg _)
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  linarith [le_abs_self (g j), abs_nonneg C₁, abs_nonneg C₂]

/-- Eventual positive lower bounds at both ends of a positive sequence give a global one. -/
lemma exists_global_lower {g : ℤ → ℝ} (hpos : ∀ j, 0 < g j) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (h₁ : ∀ᶠ j in atTop, c₁ ≤ g j) (h₂ : ∀ᶠ j in atBot, c₂ ≤ g j) :
    ∃ m > 0, ∀ j, m ≤ g j := by
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 h₁
  obtain ⟨J₂, hJ₂⟩ := eventually_atBot.1 h₂
  obtain ⟨j₀, -, hj₀⟩ := (Finset.Icc (min J₁ J₂) (max J₁ J₂)).exists_min_image g
    ⟨min J₁ J₂, Finset.mem_Icc.2 ⟨le_rfl, min_le_max⟩⟩
  refine ⟨min (min c₁ c₂) (g j₀), lt_min (lt_min hc₁ hc₂) (hpos j₀), fun j => ?_⟩
  by_cases hj₁ : J₁ ≤ j
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (hJ₁ j hj₁))
  by_cases hj₂ : j ≤ J₂
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (hJ₂ j hj₂))
  exact (min_le_right _ _).trans (hj₀ j (Finset.mem_Icc.2 ⟨by omega, by omega⟩))

/-- If `F(Γ)` is the range of an increasing sequence `a` with `a_j → ±∞` and `range F` contains
`{|t| > A}`, then `D_F^-(Γ) > 0` iff the gaps `a_{j+1} - a_j` are bounded at both ends. -/
lemma lowerDensity_pos_iff {F : ℝ → ℝ} {Γ : Set ℝ} {a : ℤ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (himg : F '' Γ = range a) (ha : StrictMono a) (hatop : Tendsto a atTop atTop)
    (habot : Tendsto a atBot atBot) (hrange : ∀ t, A < |t| → t ∈ range F) :
    0 < lowerDensity F Γ ↔
      (∃ C, ∀ᶠ j in atTop, a (j + 1) - a j ≤ C) ∧ (∃ C, ∀ᶠ j in atBot, a (j + 1) - a j ≤ C) := by
  constructor
  · intro hpos
    by_contra hcon
    refine hpos.ne' (lowerDensity_eq_zero_of fun r hr => ?_)
    rw [himg]
    rcases not_and_or.1 hcon with h | h
    · simp only [not_exists, not_eventually, not_le] at h
      obtain ⟨j, hj, hjA⟩ := ((h r).and_eventually (hatop.eventually_ge_atTop A)).exists
      refine ⟨a j, fun t ht => hrange t ?_, ?_⟩
      · rw [abs_of_pos (by linarith [ht.1])]
        linarith [ht.1]
      · ext t
        simp only [mem_inter_iff, mem_range, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨k, rfl⟩ h1 h2
        rcases le_or_gt k j with hk | hk
        · exact absurd (ha.monotone hk) (not_le.2 h1)
        · have : a (j + 1) ≤ a k := ha.monotone (by omega)
          linarith
    · simp only [not_exists, not_eventually, not_le] at h
      have hbot' : Tendsto (fun j => a (j + 1)) atBot atBot :=
        habot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)
      obtain ⟨j, hj, hjA⟩ := ((h r).and_eventually (hbot'.eventually_le_atBot (-A))).exists
      refine ⟨a (j + 1) - r, fun t ht => hrange t ?_, ?_⟩
      · have : t < -A := by linarith [ht.2]
        rw [abs_of_neg (by linarith)]
        linarith
      · ext t
        simp only [mem_inter_iff, mem_range, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨k, rfl⟩ h1 h2
        rcases le_or_gt k j with hk | hk
        · have : a k ≤ a j := ha.monotone hk
          linarith
        · have : a (j + 1) ≤ a k := ha.monotone (by omega)
          linarith
  · rintro ⟨⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩
    obtain ⟨L, hL, hLj⟩ := exists_global_upper h₁ h₂
    refine lowerDensity_pos_of (δ := 1 / (2 * L)) (r₀ := 4 * L) (by positivity) ?_
    intro r hr x R hR h2R
    rw [himg, Real.ball_eq_Ioo]
    obtain ⟨i₀, hi₀⟩ := (habot.eventually_le_atBot (x - R)).exists
    have hr0 : 0 ≤ r / (2 * L) := by
      have : 0 ≤ r := by linarith
      positivity
    have hn1 : (⌈r / (2 * L)⌉₊ : ℝ) < r / (2 * L) + 1 := Nat.ceil_lt_add_one hr0
    have hcount := count_lower ha hatop hL hi₀ (q := x + R)
      (fun j _ _ => by linarith [hLj j]) ⌈r / (2 * L)⌉₊ (by
        have e1 : (r / (2 * L) + 2) * L = r / 2 + 2 * L := by field_simp
        have e2 : ((⌈r / (2 * L)⌉₊ : ℝ) + 1) * L < (r / (2 * L) + 2) * L := by nlinarith
        linarith)
    calc ENNReal.ofReal (1 / (2 * L) * r) ≤ ENNReal.ofReal (⌈r / (2 * L)⌉₊ : ℝ) :=
          ENNReal.ofReal_le_ofReal (by rw [one_div_mul_eq_div]; exact Nat.le_ceil _)
      _ = ((⌈r / (2 * L)⌉₊ : ℕ∞) : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
      _ ≤ _ := ENat.toENNReal_le.2 hcount

/-- Linear growth of the image sequence gives `D_F^+(Γ) < ∞`. -/
lemma upperDensity_lt_top_of_grow {F : ℝ → ℝ} {Γ : Set ℝ} {a : ℤ → ℝ} {m C : ℝ}
    (himg : F '' Γ = range a) (hm : 0 < m) (hC : 0 ≤ C)
    (hgrow : ∀ i (n : ℕ), m * n ≤ a (i + n) - a i + C) :
    upperDensity F Γ < ⊤ := by
  refine upperDensity_lt_top_of (C := 2 / m + 2 * C / m + 1) (r₀ := 1) ?_
  intro r hr x R hR h2R
  rw [himg, Real.ball_eq_Ioo]
  refine (count_upper hm hC hgrow (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : x + R - (x - R) = r := by linarith
  rw [e1]
  have e2 : 2 * ((r + C) / m) + 1 = 2 / m * r + 2 * C / m + 1 := by ring
  rw [e2]
  have h2 : 2 * C / m ≤ 2 * C / m * r := le_mul_of_one_le_right (by positivity) hr
  nlinarith

/-! ### Mean value comparisons for a profile `F'(y) = P(|y|)`

`F` is differentiable off `0` with `F'(y) = P(|y|)`, and `P` is nondecreasing on `[y₀, ∞)`.  The
growth hypothesis `hG` says that `P(u)(v - u) ≤ M` forces `P(v) ≤ K P(u)` for large `u`. -/

section Profile

variable {F P : ℝ → ℝ} {y₀ : ℝ}

/-- Mean value theorem on `[u, v] ⊆ [y₀, ∞)`. -/
lemma mvt_top (hy₀ : 0 < y₀) (hF : ∀ y, y ≠ 0 → HasDerivAt F (P |y|) y)
    (hP : MonotoneOn P (Ici y₀)) {u v : ℝ} (hu : y₀ ≤ u) (huv : u < v) :
    P u * (v - u) ≤ F v - F u ∧ F v - F u ≤ P v * (v - u) := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope F (fun y => P |y|) huv
    (fun x hx => (hF x (by linarith [hx.1] : (0 : ℝ) < x).ne').continuousAt.continuousWithinAt)
    (fun x hx => hF x (by linarith [hx.1] : (0 : ℝ) < x).ne')
  have hvu : 0 < v - u := sub_pos.2 huv
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  simp only [abs_of_pos hξ0] at hξeq
  have hFeq : F v - F u = P ξ * (v - u) := by rw [hξeq, div_mul_cancel₀ _ hvu.ne']
  have h1 : P u ≤ P ξ := hP hu (show y₀ ≤ ξ by linarith [hξ.1]) hξ.1.le
  have h2 : P ξ ≤ P v := hP (show y₀ ≤ ξ by linarith [hξ.1]) (show y₀ ≤ v by linarith) hξ.2.le
  rw [hFeq]
  exact ⟨mul_le_mul_of_nonneg_right h1 hvu.le, mul_le_mul_of_nonneg_right h2 hvu.le⟩

/-- Mean value theorem on `[u, v] ⊆ (-∞, -y₀]`. -/
lemma mvt_bot (hy₀ : 0 < y₀) (hF : ∀ y, y ≠ 0 → HasDerivAt F (P |y|) y)
    (hP : MonotoneOn P (Ici y₀)) {u v : ℝ} (huv : u < v) (hv : v ≤ -y₀) :
    P (-v) * (v - u) ≤ F v - F u ∧ F v - F u ≤ P (-u) * (v - u) := by
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope F (fun y => P |y|) huv
    (fun x hx => (hF x (by linarith [hx.2] : x < 0).ne).continuousAt.continuousWithinAt)
    (fun x hx => hF x (by linarith [hx.2] : x < 0).ne)
  have hvu : 0 < v - u := sub_pos.2 huv
  have hξ0 : ξ < 0 := by linarith [hξ.2]
  simp only [abs_of_neg hξ0] at hξeq
  have hFeq : F v - F u = P (-ξ) * (v - u) := by rw [hξeq, div_mul_cancel₀ _ hvu.ne']
  have h1 : P (-v) ≤ P (-ξ) :=
    hP (show y₀ ≤ -v by linarith) (show y₀ ≤ -ξ by linarith [hξ.2]) (by linarith [hξ.2])
  have h2 : P (-ξ) ≤ P (-u) :=
    hP (show y₀ ≤ -ξ by linarith [hξ.2]) (show y₀ ≤ -u by linarith [hξ.1]) (by linarith [hξ.1])
  rw [hFeq]
  exact ⟨mul_le_mul_of_nonneg_right h1 hvu.le, mul_le_mul_of_nonneg_right h2 hvu.le⟩

lemma top_facts (hy₀ : 0 < y₀) (hF : ∀ y, y ≠ 0 → HasDerivAt F (P |y|) y)
    (hP : MonotoneOn P (Ici y₀)) {γ : ℤ → ℝ} (hγ : StrictMono γ)
    (htop : Tendsto γ atTop atTop) :
    ∀ᶠ j in atTop, y₀ ≤ γ j ∧ deriv F (γ j) = P (γ j) ∧
      P (γ j) * (γ (j + 1) - γ j) ≤ F (γ (j + 1)) - F (γ j) ∧
      F (γ (j + 1)) - F (γ j) ≤ P (γ (j + 1)) * (γ (j + 1) - γ j) := by
  filter_upwards [htop.eventually_ge_atTop y₀] with j hj
  have hpos : 0 < γ j := lt_of_lt_of_le hy₀ hj
  exact ⟨hj, by rw [(hF _ hpos.ne').deriv, abs_of_pos hpos],
    mvt_top hy₀ hF hP hj (hγ (lt_add_one j))⟩

lemma tendsto_shift_bot {γ : ℤ → ℝ} (hbot : Tendsto γ atBot atBot) :
    Tendsto (fun j => γ (j + 1)) atBot atBot :=
  hbot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)

lemma bot_facts (hy₀ : 0 < y₀) (hF : ∀ y, y ≠ 0 → HasDerivAt F (P |y|) y)
    (hP : MonotoneOn P (Ici y₀)) {γ : ℤ → ℝ} (hγ : StrictMono γ)
    (hbot : Tendsto γ atBot atBot) :
    ∀ᶠ j in atBot, γ (j + 1) ≤ -y₀ ∧ deriv F (γ j) = P (-γ j) ∧
      P (-γ (j + 1)) * (γ (j + 1) - γ j) ≤ F (γ (j + 1)) - F (γ j) ∧
      F (γ (j + 1)) - F (γ j) ≤ P (-γ j) * (γ (j + 1) - γ j) := by
  filter_upwards [(tendsto_shift_bot hbot).eventually_le_atBot (-y₀)] with j hj
  have hlt : γ j < γ (j + 1) := hγ (lt_add_one j)
  have hneg : γ j < 0 := by linarith
  exact ⟨hj, by rw [(hF _ hneg.ne).deriv, abs_of_neg hneg], mvt_bot hy₀ hF hP hlt hj⟩

variable (hy₀ : 0 < y₀) (hF : ∀ y, y ≠ 0 → HasDerivAt F (P |y|) y)
  (hP : MonotoneOn P (Ici y₀)) {γ : ℤ → ℝ} (hγ : StrictMono γ)
include hy₀ hF hP hγ

lemma top_equiv (hG : ∀ M : ℝ, 0 < M → ∃ y₁ K : ℝ, 0 < K ∧
      ∀ u v : ℝ, y₁ ≤ u → u ≤ v → P u * (v - u) ≤ M → P v ≤ K * P u)
    (htop : Tendsto γ atTop atTop) :
    (∃ C, ∀ᶠ j in atTop, F (γ (j + 1)) - F (γ j) ≤ C) ↔
      (∃ C, ∀ᶠ j in atTop, deriv F (γ j) * (γ (j + 1) - γ j) ≤ C) := by
  have hT := top_facts hy₀ hF hP hγ htop
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hT, hC] with j hj hCj
    obtain ⟨-, hd, h1, -⟩ := hj
    rw [hd]
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨y₁, K, hK, hKP⟩ := hG (max C 1) (lt_max_of_lt_right one_pos)
    refine ⟨K * max C 1, ?_⟩
    filter_upwards [hT, hC, htop.eventually_ge_atTop y₁] with j hj hCj hy₁
    obtain ⟨-, hd, -, h2⟩ := hj
    rw [hd] at hCj
    have hlt : γ j < γ (j + 1) := hγ (lt_add_one j)
    have hΔ : 0 ≤ γ (j + 1) - γ j := by linarith
    have hM : P (γ j) * (γ (j + 1) - γ j) ≤ max C 1 := hCj.trans (le_max_left _ _)
    have hPv := hKP _ _ hy₁ hlt.le hM
    calc F (γ (j + 1)) - F (γ j) ≤ P (γ (j + 1)) * (γ (j + 1) - γ j) := h2
      _ ≤ K * P (γ j) * (γ (j + 1) - γ j) := mul_le_mul_of_nonneg_right hPv hΔ
      _ = K * (P (γ j) * (γ (j + 1) - γ j)) := by ring
      _ ≤ K * max C 1 := mul_le_mul_of_nonneg_left hM hK.le

lemma bot_equiv (hG : ∀ M : ℝ, 0 < M → ∃ y₁ K : ℝ, 0 < K ∧
      ∀ u v : ℝ, y₁ ≤ u → u ≤ v → P u * (v - u) ≤ M → P v ≤ K * P u)
    (hbot : Tendsto γ atBot atBot) :
    (∃ C, ∀ᶠ j in atBot, F (γ (j + 1)) - F (γ j) ≤ C) ↔
      (∃ C, ∀ᶠ j in atBot, deriv F (γ j) * (γ (j + 1) - γ j) ≤ C) := by
  have hB := bot_facts hy₀ hF hP hγ hbot
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨y₁, K, hK, hKP⟩ := hG (max C 1) (lt_max_of_lt_right one_pos)
    refine ⟨K * max C 1, ?_⟩
    filter_upwards [hB, hC, (tendsto_shift_bot hbot).eventually_le_atBot (-y₁)]
      with j hj hCj hy₁
    obtain ⟨-, hd, h1, -⟩ := hj
    rw [hd]
    have hlt : γ j < γ (j + 1) := hγ (lt_add_one j)
    have hΔ : 0 ≤ γ (j + 1) - γ j := by linarith
    have hM : P (-γ (j + 1)) * (-γ j - -γ (j + 1)) ≤ max C 1 := by
      rw [show -γ j - -γ (j + 1) = γ (j + 1) - γ j by ring]
      linarith [le_max_left C 1]
    have hPv := hKP _ _ (by linarith) (by linarith) hM
    calc P (-γ j) * (γ (j + 1) - γ j) ≤ K * P (-γ (j + 1)) * (γ (j + 1) - γ j) :=
          mul_le_mul_of_nonneg_right hPv hΔ
      _ = K * (P (-γ (j + 1)) * (γ (j + 1) - γ j)) := by ring
      _ ≤ K * max C 1 := mul_le_mul_of_nonneg_left (by linarith [le_max_left C 1]) hK.le
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hB, hC] with j hj hCj
    obtain ⟨-, hd, -, h2⟩ := hj
    rw [hd] at hCj
    linarith

lemma top_pos (htop : Tendsto γ atTop atTop) {c : ℝ}
    (hc : ∀ᶠ j in atTop, c ≤ deriv F (γ j) * (γ (j + 1) - γ j)) :
    ∀ᶠ j in atTop, c ≤ F (γ (j + 1)) - F (γ j) := by
  filter_upwards [top_facts hy₀ hF hP hγ htop, hc] with j hj hcj
  obtain ⟨-, hd, h1, -⟩ := hj
  rw [hd] at hcj
  linarith

lemma bot_pos (hG : ∀ M : ℝ, 0 < M → ∃ y₁ K : ℝ, 0 < K ∧
      ∀ u v : ℝ, y₁ ≤ u → u ≤ v → P u * (v - u) ≤ M → P v ≤ K * P u)
    (hbot : Tendsto γ atBot atBot) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ᶠ j in atBot, c ≤ deriv F (γ j) * (γ (j + 1) - γ j)) :
    ∃ c' > 0, ∀ᶠ j in atBot, c' ≤ F (γ (j + 1)) - F (γ j) := by
  obtain ⟨y₁, K, hK, hKP⟩ := hG 1 one_pos
  refine ⟨min 1 (c / K), lt_min one_pos (div_pos hc0 hK), ?_⟩
  filter_upwards [bot_facts hy₀ hF hP hγ hbot, hc,
    (tendsto_shift_bot hbot).eventually_le_atBot (-y₁)] with j hj hcj hy₁
  obtain ⟨-, hd, h1, -⟩ := hj
  rw [hd] at hcj
  have hlt : γ j < γ (j + 1) := hγ (lt_add_one j)
  have hΔ : 0 ≤ γ (j + 1) - γ j := by linarith
  by_cases hsmall : P (-γ (j + 1)) * (γ (j + 1) - γ j) ≤ 1
  · have hPv := hKP (-γ (j + 1)) (-γ j) (by linarith) (by linarith)
      (by rw [show -γ j - -γ (j + 1) = γ (j + 1) - γ j by ring]; exact hsmall)
    have h3 : c ≤ K * (F (γ (j + 1)) - F (γ j)) := by
      calc c ≤ P (-γ j) * (γ (j + 1) - γ j) := hcj
        _ ≤ K * P (-γ (j + 1)) * (γ (j + 1) - γ j) := mul_le_mul_of_nonneg_right hPv hΔ
        _ = K * (P (-γ (j + 1)) * (γ (j + 1) - γ j)) := by ring
        _ ≤ K * (F (γ (j + 1)) - F (γ j)) := mul_le_mul_of_nonneg_left h1 hK.le
    have h4 : c / K ≤ F (γ (j + 1)) - F (γ j) := by
      rw [div_le_iff₀ hK]
      linarith
    exact (min_le_right _ _).trans h4
  · exact (min_le_left _ _).trans (by linarith [not_le.1 hsmall])

/-- Generic form of the equivalence (3.5). -/
theorem iff_generic (hG : ∀ M : ℝ, 0 < M → ∃ y₁ K : ℝ, 0 < K ∧
      ∀ u v : ℝ, y₁ ≤ u → u ≤ v → P u * (v - u) ≤ M → P v ≤ K * P u)
    {A : ℝ} (hA : 0 ≤ A) (hFmono : StrictMono F) (hFtop : Tendsto F atTop atTop)
    (hFbot : Tendsto F atBot atBot) (hrange : ∀ t, A < |t| → t ∈ range F)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    0 < lowerDensity F (range γ) ↔
      BoundedAtBothEnds (fun j => deriv F (γ j) * (γ (j + 1) - γ j)) :=
  (lowerDensity_pos_iff (a := fun j => F (γ j)) hA (by rw [← Set.range_comp]; rfl)
    (hFmono.comp hγ) (hFtop.comp htop) (hFbot.comp hbot) hrange).trans
    (and_congr (top_equiv hy₀ hF hP hγ hG htop) (bot_equiv hy₀ hF hP hγ hG hbot))

/-- Generic form of the implication `liminf F'(γ_j)(γ_{j+1} - γ_j) > 0 ⇒ D_F^+ < ∞`. -/
theorem upper_generic (hG : ∀ M : ℝ, 0 < M → ∃ y₁ K : ℝ, 0 < K ∧
      ∀ u v : ℝ, y₁ ≤ u → u ≤ v → P u * (v - u) ≤ M → P v ≤ K * P u)
    (hFmono : StrictMono F) (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot)
    (hpos : PositiveAtBothEnds (fun j => deriv F (γ j) * (γ (j + 1) - γ j))) :
    upperDensity F (range γ) < ⊤ := by
  obtain ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩ := hpos
  obtain ⟨c₂', hc₂', h₂'⟩ := bot_pos hy₀ hF hP hγ hG hbot hc₂ h₂
  obtain ⟨m, hm, hmj⟩ := exists_global_lower (g := fun j => F (γ (j + 1)) - F (γ j))
    (fun j => sub_pos.2 (hFmono (hγ (lt_add_one j)))) hc₁ hc₂'
    (top_pos hy₀ hF hP hγ htop h₁) h₂'
  refine upperDensity_lt_top_of_grow (a := fun j => F (γ j)) (C := 0)
    (by rw [← Set.range_comp]; rfl) hm le_rfl (fun i n => ?_)
  have := grow_of_gap (a := fun j => F (γ j)) hmj i n
  linarith

end Profile

/-! ### A two-sided power bound -/

/-- `y^e ≤ 2^{|e|} x^e` for `0 < x ≤ y ≤ 2x` and any real exponent `e`. -/
lemma rpow_le_of_le_two_mul {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    y ^ e ≤ 2 ^ |e| * x ^ e := by
  have h1 : 1 ≤ y / x := by rw [le_div_iff₀ hx]; linarith
  have h2 : y / x ≤ 2 := by rw [div_le_iff₀ hx]; linarith
  have hxy' : x * (y / x) = y := by field_simp
  calc y ^ e = (x * (y / x)) ^ e := by rw [hxy']
    _ = x ^ e * (y / x) ^ e := Real.mul_rpow hx.le (by linarith)
    _ ≤ x ^ e * 2 ^ |e| := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
        calc (y / x) ^ e ≤ (y / x) ^ |e| := Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self e)
          _ ≤ 2 ^ |e| := Real.rpow_le_rpow (by linarith) h2 (abs_nonneg e)
    _ = 2 ^ |e| * x ^ e := mul_comm _ _

/-! ### The change of variables `G_α` -/

lemma G_pos {α y : ℝ} (hy : 0 < y) : Gfun α y = y ^ (1 / α) := by
  simp [Gfun, Real.sign_of_pos hy, abs_of_pos hy]

lemma G_neg (α y : ℝ) : Gfun α (-y) = -Gfun α y := by
  simp [Gfun, Real.sign_neg, abs_neg]

lemma G_of_neg {α y : ℝ} (hy : y < 0) : Gfun α y = -(-y) ^ (1 / α) := by
  have h := G_neg α (-y)
  rw [neg_neg] at h
  rw [h, G_pos (neg_pos.2 hy)]

lemma G_zero (α : ℝ) : Gfun α 0 = 0 := by
  simp [Gfun]

lemma G_Ginv {α : ℝ} (hα : 0 < α) (t : ℝ) : Gfun α (Real.sign t * |t| ^ α) = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, neg_one_mul, G_neg,
      G_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) α), ← Real.rpow_mul (abs_nonneg t),
      mul_one_div_cancel hα.ne', Real.rpow_one, abs_of_neg ht, neg_neg]
  · simp [Gfun]
  · rw [Real.sign_of_pos ht, one_mul, G_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') α),
      ← Real.rpow_mul (abs_nonneg t), mul_one_div_cancel hα.ne', Real.rpow_one, abs_of_pos ht]

lemma G_strictMono {α : ℝ} (hα : 0 < α) : StrictMono (Gfun α) := by
  intro x y hxy
  have hp : 0 < 1 / α := by positivity
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [G_of_neg hx, G_of_neg hy]
      have := Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ -y) (by linarith : -y < -x) hp
      linarith
    · rw [G_of_neg hx, G_zero]
      have := Real.rpow_pos_of_pos (neg_pos.2 hx) (1 / α)
      linarith
    · rw [G_of_neg hx, G_pos hy]
      have := Real.rpow_pos_of_pos (neg_pos.2 hx) (1 / α)
      have := Real.rpow_pos_of_pos hy (1 / α)
      linarith
  · rw [G_zero, G_pos hxy]
    exact Real.rpow_pos_of_pos hxy _
  · rw [G_pos hx, G_pos (hx.trans hxy)]
    exact Real.rpow_lt_rpow hx.le hxy hp

lemma G_tendsto_top {α : ℝ} (hα : 0 < α) : Tendsto (Gfun α) atTop atTop := by
  refine (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [G_pos hy]

lemma G_tendsto_bot {α : ℝ} (hα : 0 < α) : Tendsto (Gfun α) atBot atBot := by
  have h : Tendsto (fun y : ℝ => -(-y) ^ (1 / α)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)).comp tendsto_neg_atBot_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with y hy
  rw [G_of_neg hy]

lemma G_hasDerivAt {α y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (Gfun α) (1 / α * |y| ^ (1 / α - 1)) y := by
  rcases hy.lt_or_gt with hy | hy
  · have h := ((hasDerivAt_neg y).rpow_const (p := 1 / α)
      (Or.inl (neg_ne_zero.2 hy.ne))).neg
    have heq : Gfun α =ᶠ[𝓝 y] fun x => -(-x) ^ (1 / α) := by
      filter_upwards [gt_mem_nhds hy] with x hx
      exact G_of_neg hx
    rw [abs_of_neg hy]
    exact (h.congr_of_eventuallyEq heq).congr_deriv (by ring)
  · have h := Real.hasDerivAt_rpow_const (x := y) (p := 1 / α) (Or.inl hy.ne')
    have heq : Gfun α =ᶠ[𝓝 y] fun x => x ^ (1 / α) := by
      filter_upwards [lt_mem_nhds hy] with x hx
      exact G_pos hx
    rw [abs_of_pos hy]
    exact h.congr_of_eventuallyEq heq

lemma PG_mono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MonotoneOn (fun s : ℝ => 1 / α * s ^ (1 / α - 1)) (Ici 1) := by
  intro s hs t ht hst
  have hs' : (1 : ℝ) ≤ s := hs
  have he : 0 ≤ 1 / α - 1 := by
    rw [sub_nonneg, le_div_iff₀ hα0]
    linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hst he) (by positivity)

/-- Growth hypothesis for the profile `P(s) = α⁻¹ s^{1/α - 1}` of `G_α'`. -/
lemma PG_growth {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (M : ℝ) (_hM : 0 < M) :
    ∃ y₁ K : ℝ, 0 < K ∧ ∀ u v : ℝ, y₁ ≤ u → u ≤ v →
      1 / α * u ^ (1 / α - 1) * (v - u) ≤ M →
        1 / α * v ^ (1 / α - 1) ≤ K * (1 / α * u ^ (1 / α - 1)) := by
  have hβ1 : 1 ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    linarith
  have he : 0 ≤ 1 / α - 1 := by linarith
  have hβpos : 0 < 1 / α := by linarith
  refine ⟨max 1 (M / (1 / α)), 2 ^ (1 / α - 1), by positivity, fun u v hu huv h => ?_⟩
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have huM : M / (1 / α) ≤ u := le_trans (le_max_right _ _) hu
  have hPu : 1 / α ≤ 1 / α * u ^ (1 / α - 1) :=
    le_mul_of_one_le_right hβpos.le (Real.one_le_rpow hu1 he)
  have hvu : v - u ≤ u := by
    have h1 : 1 / α * (v - u) ≤ M :=
      (mul_le_mul_of_nonneg_right hPu (by linarith)).trans h
    have h2 : v - u ≤ M / (1 / α) := by
      rw [le_div_iff₀ hβpos]
      linarith
    linarith
  have h3 : v ^ (1 / α - 1) ≤ (2 * u) ^ (1 / α - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) he
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h3
  calc 1 / α * v ^ (1 / α - 1) ≤ 1 / α * (2 ^ (1 / α - 1) * u ^ (1 / α - 1)) :=
        mul_le_mul_of_nonneg_left h3 hβpos.le
    _ = 2 ^ (1 / α - 1) * (1 / α * u ^ (1 / α - 1)) := by ring

/-! ### The change of variables `Φ_{α,c}` on `ℝ` -/

lemma Phi_of_pos {α c y : ℝ} (hy : 0 < y) : Phi α c y = Real.exp ((y / c) ^ (1 / α)) := by
  rw [Phi, ite_eq_right hy.ne', Real.norm_eq_abs, abs_of_pos hy, smul_eq_mul,
    div_mul_cancel₀ _ hy.ne']

lemma Phi_of_neg {α c y : ℝ} (hy : y < 0) : Phi α c y = -Real.exp ((-y / c) ^ (1 / α)) := by
  rw [Phi, ite_eq_right hy.ne, Real.norm_eq_abs, abs_of_neg hy, smul_eq_mul, div_mul_eq_mul_div,
    div_neg, mul_div_assoc, div_self hy.ne, mul_one]

lemma Phi_zero' (α c : ℝ) : Phi α c (0 : ℝ) = 0 := by
  simp [Phi]

lemma Phi_strictMono {α c : ℝ} (hα : 0 < α) (hc : 0 < c) : StrictMono (Phi α c : ℝ → ℝ) := by
  have hp : 0 < 1 / α := by positivity
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Phi_of_neg hx, Phi_of_neg hy, neg_lt_neg_iff, Real.exp_lt_exp]
      exact Real.rpow_lt_rpow (div_nonneg (by linarith) hc.le)
        (div_lt_div_of_pos_right (by linarith) hc) hp
    · rw [Phi_of_neg hx, Phi_zero']
      have := Real.exp_pos ((-x / c) ^ (1 / α))
      linarith
    · rw [Phi_of_neg hx, Phi_of_pos hy]
      have := Real.exp_pos ((-x / c) ^ (1 / α))
      have := Real.exp_pos ((y / c) ^ (1 / α))
      linarith
  · rw [Phi_zero', Phi_of_pos hxy]
    exact Real.exp_pos _
  · rw [Phi_of_pos hx, Phi_of_pos (hx.trans hxy), Real.exp_lt_exp]
    exact Real.rpow_lt_rpow (div_nonneg hx.le hc.le) (div_lt_div_of_pos_right hxy hc) hp

lemma Phi_tendsto_top {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Tendsto (Phi α c : ℝ → ℝ) atTop atTop := by
  have h : Tendsto (fun y : ℝ => Real.exp ((y / c) ^ (1 / α))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)).comp
        (tendsto_id.atTop_div_const hc))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [Phi_of_pos hy]

lemma Phi_tendsto_bot {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Tendsto (Phi α c : ℝ → ℝ) atBot atBot := by
  have h : Tendsto (fun y : ℝ => -Real.exp ((-y / c) ^ (1 / α))) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)).comp
        (tendsto_neg_atBot_atTop.atTop_div_const hc)))
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with y hy
  rw [Phi_of_neg hy]

lemma Phi_range {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (t : ℝ) (ht : 1 < |t|) :
    t ∈ range (Phi α c : ℝ → ℝ) := by
  have hl : 0 < Real.log |t| := Real.log_pos ht
  have key : (c * Real.log |t| ^ α / c) ^ (1 / α) = Real.log |t| := by
    rw [mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_mul hl.le, mul_one_div_cancel hα.ne',
      Real.rpow_one]
  have hpos : 0 < c * Real.log |t| ^ α := by positivity
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at ht
  rcases ht0.lt_or_gt with h | h
  · refine ⟨-(c * Real.log |t| ^ α), ?_⟩
    rw [Phi_of_neg (by linarith), neg_neg, key, Real.exp_log (by linarith), abs_of_neg h,
      neg_neg]
  · refine ⟨c * Real.log |t| ^ α, ?_⟩
    rw [Phi_of_pos hpos, key, Real.exp_log (by linarith), abs_of_pos h]

lemma Phi_hasDerivAt {α c : ℝ} (hc : 0 < c) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (Phi α c : ℝ → ℝ)
      (1 / α / c * (|y| / c) ^ (1 / α - 1) * Real.exp ((|y| / c) ^ (1 / α))) y := by
  rcases hy.lt_or_gt with hy | hy
  · have h := ((((hasDerivAt_neg y).div_const c).rpow_const (p := 1 / α)
      (Or.inl (div_ne_zero (neg_ne_zero.2 hy.ne) hc.ne'))).exp).neg
    have heq : (Phi α c : ℝ → ℝ) =ᶠ[𝓝 y] fun x => -Real.exp ((-x / c) ^ (1 / α)) := by
      filter_upwards [gt_mem_nhds hy] with x hx
      exact Phi_of_neg hx
    rw [abs_of_neg hy]
    exact (h.congr_of_eventuallyEq heq).congr_deriv (by ring)
  · have h := (((hasDerivAt_id y).div_const c).rpow_const (p := 1 / α)
      (Or.inl (div_ne_zero hy.ne' hc.ne'))).exp
    have heq : (Phi α c : ℝ → ℝ) =ᶠ[𝓝 y] fun x => Real.exp ((id x / c) ^ (1 / α)) := by
      filter_upwards [lt_mem_nhds hy] with x hx
      exact Phi_of_pos hx
    rw [abs_of_pos hy]
    exact (h.congr_of_eventuallyEq heq).congr_deriv (by simp only [id]; ring)

/-- The profile `P(s) = (β/c)(s/c)^{β-1} e^{(s/c)^β}` of `Φ'` is nondecreasing once
`β (s/c)^β ≥ 1`. -/
lemma PPhi_mono {β c y₀ : ℝ} (hβ : 0 < β) (hc : 0 < c) (hy₀ : 0 < y₀)
    (hy₀' : 1 ≤ β * (y₀ / c) ^ β) :
    MonotoneOn (fun s : ℝ => β / c * (s / c) ^ (β - 1) * Real.exp ((s / c) ^ β)) (Ici y₀) := by
  intro s hs t ht hst
  have hs' : y₀ ≤ s := hs
  have hx : 0 < s / c := div_pos (by linarith) hc
  have hz : 0 < t / c := div_pos (by linarith) hc
  have hkey : 1 ≤ β * (s / c) ^ β := hy₀'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hy₀.le hc.le) (div_le_div_of_nonneg_right hs' hc.le) hβ.le)
    hβ.le)
  have hab : Real.log (s / c) ≤ Real.log (t / c) :=
    Real.log_le_log hx (div_le_div_of_nonneg_right hst hc.le)
  dsimp only
  rw [Real.rpow_def_of_pos hx] at hkey
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hz,
    Real.rpow_def_of_pos hz, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (div_pos hβ hc).le
  set a := Real.log (s / c)
  set b := Real.log (t / c)
  have h1 : Real.exp (a * β) * (1 + β * (b - a)) ≤ Real.exp (b * β) := by
    calc Real.exp (a * β) * (1 + β * (b - a)) ≤ Real.exp (a * β) * Real.exp (β * (b - a)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (β * (b - a))])
            (Real.exp_pos _).le
      _ = Real.exp (b * β) := by rw [← Real.exp_add]; ring_nf
  have h2 : 1 * (b - a) ≤ β * Real.exp (a * β) * (b - a) :=
    mul_le_mul_of_nonneg_right hkey (sub_nonneg.2 hab)
  have h3 : 0 ≤ β * (b - a) := mul_nonneg hβ.le (sub_nonneg.2 hab)
  nlinarith

/-- Growth hypothesis for the profile of `Φ'`. -/
lemma PPhi_growth {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (M : ℝ) (hM : 0 < M) :
    ∃ y₁ K : ℝ, 0 < K ∧ ∀ u v : ℝ, y₁ ≤ u → u ≤ v →
      β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β) * (v - u) ≤ M →
        β / c * (v / c) ^ (β - 1) * Real.exp ((v / c) ^ β) ≤
          K * (β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β)) := by
  have hE0 : (0 : ℝ) < 2 ^ |β - 1| := by positivity
  have hh : Tendsto (fun s : ℝ => (s / c) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp (tendsto_id.atTop_div_const hc)
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 ((hh.eventually_ge_atTop (max 1 (M / β))).and
    ((Real.tendsto_exp_atTop.comp hh).eventually_ge_atTop (2 ^ |β - 1| * M)))
  refine ⟨max y₁ 1, 2 ^ |β - 1| * Real.exp 1, by positivity, fun u v hu huv hPM => ?_⟩
  obtain ⟨hu1, hu2⟩ := hy₁ u (le_trans (le_max_left _ _) hu)
  simp only [Function.comp] at hu1 hu2
  have hu0 : 0 < u := by linarith [le_max_right y₁ 1]
  have hx : 0 < u / c := div_pos hu0 hc
  have hhu1 : 1 ≤ (u / c) ^ β := le_trans (le_max_left _ _) hu1
  have hhuM : M / β ≤ (u / c) ^ β := le_trans (le_max_right _ _) hu1
  have hdu : 0 < β / c * (u / c) ^ (β - 1) := by positivity
  have hPu : 0 < β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β) := by positivity
  have h3 : u * (β / c * (u / c) ^ (β - 1)) = β * (u / c) ^ β := by
    rw [Real.rpow_sub_one hx.ne']
    field_simp
  -- `v ≤ 2 u`
  have h4 : v - u ≤ u := by
    by_contra hcon
    have h5 : β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β) * u <
        β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β) * (v - u) :=
      mul_lt_mul_of_pos_left (not_le.1 hcon) hPu
    have h6 : M ≤ β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β) * u := by
      have e1 : β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β) * u =
          β * (u / c) ^ β * Real.exp ((u / c) ^ β) := by
        rw [← h3]
        ring
      rw [e1]
      have h7 : M ≤ β * (u / c) ^ β := by
        rw [div_le_iff₀ hβ] at hhuM
        linarith
      have h8 : 1 ≤ Real.exp ((u / c) ^ β) := Real.one_le_exp (by linarith)
      have h9 : 0 ≤ β * (u / c) ^ β := by positivity
      nlinarith
    linarith
  have hv2 : v / c ≤ 2 * (u / c) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  -- `h(v) - h(u) ≤ 1`
  have h6 : (v / c) ^ β - (u / c) ^ β ≤ 1 := by
    rcases huv.lt_or_eq with huv' | rfl
    · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => (s / c) ^ β)
        (fun s => 1 / c * β * (s / c) ^ (β - 1)) huv'
        (fun x hx => (((hasDerivAt_id' x).div_const c).rpow_const (p := β)
          (Or.inl (div_ne_zero (by linarith [hx.1] : (0 : ℝ) < x).ne'
            hc.ne'))).continuousAt.continuousWithinAt)
        (fun x hx => ((hasDerivAt_id' x).div_const c).rpow_const (p := β)
          (Or.inl (div_ne_zero (by linarith [hx.1] : (0 : ℝ) < x).ne' hc.ne')))
      have hvu : 0 < v - u := sub_pos.2 huv'
      have hξu : u / c ≤ ξ / c := div_le_div_of_nonneg_right hξ.1.le hc.le
      have hξ2 : ξ / c ≤ 2 * (u / c) := (div_le_div_of_nonneg_right hξ.2.le hc.le).trans hv2
      have hratio := rpow_le_of_le_two_mul (e := β - 1) hx hξu hξ2
      have hdiff : (v / c) ^ β - (u / c) ^ β = 1 / c * β * (ξ / c) ^ (β - 1) * (v - u) := by
        rw [hξeq, div_mul_cancel₀ _ hvu.ne']
      have hb0 : 1 / c * β * (ξ / c) ^ (β - 1) ≤ 2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1)) := by
        calc 1 / c * β * (ξ / c) ^ (β - 1) = β / c * (ξ / c) ^ (β - 1) := by ring
          _ ≤ β / c * (2 ^ |β - 1| * (u / c) ^ (β - 1)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1)) := by ring
      have hb1 : (v / c) ^ β - (u / c) ^ β ≤
          2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1) * (v - u)) := by
        rw [hdiff]
        calc 1 / c * β * (ξ / c) ^ (β - 1) * (v - u) ≤
            2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1)) * (v - u) :=
              mul_le_mul_of_nonneg_right hb0 hvu.le
          _ = 2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1) * (v - u)) := by ring
      have hb2 : 2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1) * (v - u)) *
          Real.exp ((u / c) ^ β) ≤ 2 ^ |β - 1| * M := by
        calc 2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1) * (v - u)) * Real.exp ((u / c) ^ β) =
            2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β) * (v - u)) := by
              ring
          _ ≤ 2 ^ |β - 1| * M := mul_le_mul_of_nonneg_left hPM hE0.le
      have hexp := Real.exp_pos ((u / c) ^ β)
      have hb3 : 2 ^ |β - 1| * (β / c * (u / c) ^ (β - 1) * (v - u)) ≤ 1 := by
        by_contra hcon
        have h' := mul_lt_mul_of_pos_right (not_le.1 hcon) hexp
        linarith
      linarith
    · simp
  have h7 : (v / c) ^ (β - 1) ≤ 2 ^ |β - 1| * (u / c) ^ (β - 1) :=
    rpow_le_of_le_two_mul hx (div_le_div_of_nonneg_right huv hc.le) hv2
  have h8 : Real.exp ((v / c) ^ β) ≤ Real.exp ((u / c) ^ β) * Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc β / c * (v / c) ^ (β - 1) * Real.exp ((v / c) ^ β)
      ≤ β / c * (2 ^ |β - 1| * (u / c) ^ (β - 1)) *
          (Real.exp ((u / c) ^ β) * Real.exp 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h7 (by positivity)) h8 (Real.exp_pos _).le
        positivity
    _ = 2 ^ |β - 1| * Real.exp 1 * (β / c * (u / c) ^ (β - 1) * Real.exp ((u / c) ^ β)) := by
        ring

lemma exists_y₀ {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ 1 ≤ β * (y₀ / c) ^ β := by
  have hh : Tendsto (fun s : ℝ => (s / c) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp (tendsto_id.atTop_div_const hc)
  obtain ⟨y₀, h1, h2⟩ := ((eventually_gt_atTop 0).and (hh.eventually_ge_atTop (1 / β))).exists
  refine ⟨y₀, h1, ?_⟩
  have h3 : 1 / β ≤ (y₀ / c) ^ β := h2
  rw [div_le_iff₀ hβ] at h3
  linarith

end Remark33

/-- **Remark 3.3**, equivalence (3.5), for `F = G_α`. -/
theorem remark_3_3_iff_G {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {γ : ℤ → ℝ} (hγ : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    0 < lowerDensity (Gfun α) (Set.range γ) ↔
      BoundedAtBothEnds (fun j => deriv (Gfun α) (γ j) * (γ (j + 1) - γ j)) := by
  exact Remark33.iff_generic (P := fun s => 1 / α * s ^ (1 / α - 1)) one_pos
    (fun y hy => Remark33.G_hasDerivAt hy) (Remark33.PG_mono hα0 hα1) hγ
    (Remark33.PG_growth hα0 hα1) (A := 0) le_rfl (Remark33.G_strictMono hα0)
    (Remark33.G_tendsto_top hα0) (Remark33.G_tendsto_bot hα0)
    (fun t _ => ⟨_, Remark33.G_Ginv hα0 t⟩) htop hbot

/-- **Remark 3.3**, equivalence (3.5), for `F = Φ_{α,c}` on `ℝ`. -/
theorem remark_3_3_iff_Phi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {γ : ℤ → ℝ} (hγ : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot) :
    0 < lowerDensity (Phi α c) (Set.range γ) ↔
      BoundedAtBothEnds (fun j => deriv (Phi α c) (γ j) * (γ (j + 1) - γ j)) := by
  have hβ : 0 < 1 / α := by positivity
  obtain ⟨y₀, hy₀, hy₀'⟩ := Remark33.exists_y₀ hβ hc
  exact Remark33.iff_generic
    (P := fun s => 1 / α / c * (s / c) ^ (1 / α - 1) * Real.exp ((s / c) ^ (1 / α))) hy₀
    (fun y hy => Remark33.Phi_hasDerivAt hc hy) (Remark33.PPhi_mono hβ hc hy₀ hy₀') hγ
    (Remark33.PPhi_growth hβ hc) (A := 1) zero_le_one (Remark33.Phi_strictMono hα hc)
    (Remark33.Phi_tendsto_top hα hc) (Remark33.Phi_tendsto_bot hα hc)
    (Remark33.Phi_range hα hc) htop hbot

/-- **Remark 3.3**: `liminf_{j→±∞} F'(γ_j)(γ_{j+1} - γ_j) > 0` implies `D_F^+(Γ) < ∞` (`F = G_α`). -/
theorem remark_3_3_upper_G {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {γ : ℤ → ℝ} (hγ : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot)
    (hpos : PositiveAtBothEnds (fun j => deriv (Gfun α) (γ j) * (γ (j + 1) - γ j))) :
    upperDensity (Gfun α) (Set.range γ) < ⊤ := by
  exact Remark33.upper_generic (P := fun s => 1 / α * s ^ (1 / α - 1)) one_pos
    (fun y hy => Remark33.G_hasDerivAt hy) (Remark33.PG_mono hα0 hα1) hγ
    (Remark33.PG_growth hα0 hα1) (Remark33.G_strictMono hα0) htop hbot hpos

/-- **Remark 3.3**: the same implication for `F = Φ_{α,c}`. -/
theorem remark_3_3_upper_Phi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {γ : ℤ → ℝ} (hγ : StrictMono γ)
    (htop : Tendsto γ atTop atTop) (hbot : Tendsto γ atBot atBot)
    (hpos : PositiveAtBothEnds (fun j => deriv (Phi α c) (γ j) * (γ (j + 1) - γ j))) :
    upperDensity (Phi α c) (Set.range γ) < ⊤ := by
  have hβ : 0 < 1 / α := by positivity
  obtain ⟨y₀, hy₀, hy₀'⟩ := Remark33.exists_y₀ hβ hc
  exact Remark33.upper_generic
    (P := fun s => 1 / α / c * (s / c) ^ (1 / α - 1) * Real.exp ((s / c) ^ (1 / α))) hy₀
    (fun y hy => Remark33.Phi_hasDerivAt hc hy) (Remark33.PPhi_mono hβ hc hy₀ hy₀') hγ
    (Remark33.PPhi_growth hβ hc) (Remark33.Phi_strictMono hα hc) htop hbot hpos

/-- **Remark 3.3**: the converse fails in general (example for `F = G_α`). -/
theorem remark_3_3_converse_fails {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ γ : ℤ → ℝ, StrictMono γ ∧ Tendsto γ atTop atTop ∧ Tendsto γ atBot atBot ∧
      upperDensity (Gfun α) (Set.range γ) < ⊤ ∧
      ¬ PositiveAtBothEnds (fun j => deriv (Gfun α) (γ j) * (γ (j + 1) - γ j)) := by
  classical
  -- the image sequence `G_α(γ_j)`: the even integers, each followed by a point at distance
  -- `1/((2k+1)^2 + 1)`
  obtain ⟨b, hb⟩ : ∃ b : ℤ → ℝ, ∀ j, b j =
      if Even j then (j : ℝ) else (j : ℝ) - 1 + 1 / ((j : ℝ) ^ 2 + 1) := ⟨_, fun _ => rfl⟩
  have hb_le : ∀ j : ℤ, b j ≤ j := by
    intro j
    rw [hb]
    split_ifs
    · exact le_rfl
    · have : 1 / ((j : ℝ) ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (j : ℝ)]
      linarith
  have hb_ge : ∀ j : ℤ, (j : ℝ) - 1 ≤ b j := by
    intro j
    rw [hb]
    split_ifs
    · linarith
    · have : 0 < 1 / ((j : ℝ) ^ 2 + 1) := by positivity
      linarith
  have hb_mono : StrictMono b := by
    refine strictMono_int_of_lt_succ fun j => ?_
    by_cases hj : Even j
    · have hj1 : ¬Even (j + 1) := fun h => (Int.even_add_one.1 h) hj
      rw [hb j, hb (j + 1), ite_eq_left hj, ite_eq_right hj1]
      have : 0 < 1 / (((j + 1 : ℤ) : ℝ) ^ 2 + 1) := by positivity
      push_cast at this ⊢
      linarith
    · have hj1 : Even (j + 1) := Int.even_add_one.2 hj
      rw [hb (j + 1), ite_eq_left hj1]
      have := hb_le j
      push_cast
      linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ, ∀ j, γ j = Real.sign (b j) * |b j| ^ α := ⟨_, fun _ => rfl⟩
  have hGγ : ∀ j, Gfun α (γ j) = b j := fun j => by
    rw [hγ]
    exact Remark33.G_Ginv hα0 (b j)
  have hGmono := Remark33.G_strictMono hα0
  have hγmono : StrictMono γ := fun i j hij => not_le.1 fun h =>
    (hb_mono hij).not_ge (by rw [← hGγ, ← hGγ]; exact hGmono.monotone h)
  have htop : Tendsto γ atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_ge_atTop (⌈Gfun α K⌉ + 1)] with j hj
    by_contra hlt
    have h1 := hGmono (not_le.1 hlt)
    rw [hGγ] at h1
    have h2 : ((⌈Gfun α K⌉ + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast hj
    push_cast at h2
    linarith [Int.le_ceil (Gfun α K), hb_ge j]
  have hbot : Tendsto γ atBot atBot := by
    refine tendsto_atBot.2 fun K => ?_
    filter_upwards [eventually_le_atBot ⌊Gfun α K⌋] with j hj
    by_contra hlt
    have h1 := hGmono (not_le.1 hlt)
    rw [hGγ] at h1
    have h2 : (j : ℝ) ≤ ((⌊Gfun α K⌋ : ℤ) : ℝ) := by exact_mod_cast hj
    linarith [Int.floor_le (Gfun α K), hb_le j]
  have hupper : upperDensity (Gfun α) (Set.range γ) < ⊤ := by
    refine Remark33.upperDensity_lt_top_of_grow (a := b) (m := 1) (C := 1) ?_ one_pos
      zero_le_one ?_
    · rw [← Set.range_comp]
      congr 1
      funext j
      exact hGγ j
    · intro i n
      have h1 := hb_ge (i + n)
      have h2 := hb_le i
      push_cast at h1
      linarith
  refine ⟨γ, hγmono, htop, hbot, hupper, ?_⟩
  rintro ⟨⟨c, hc, hcev⟩, -⟩
  have hT := Remark33.top_facts (P := fun s => 1 / α * s ^ (1 / α - 1)) one_pos
    (fun y hy => Remark33.G_hasDerivAt hy) (Remark33.PG_mono hα0 hα1) hγmono htop
  have hg : ∀ᶠ j in atTop, c ≤ b (j + 1) - b j := by
    filter_upwards [hT, hcev] with j hj hcj
    obtain ⟨-, hd, h1, -⟩ := hj
    rw [hd] at hcj
    rw [← hGγ, ← hGγ]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hg
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = N.toNat + ⌈1 / c⌉₊ + 1 := ⟨_, rfl⟩
  have hj := hN (2 * (k : ℤ)) (by omega)
  have hev : Even (2 * (k : ℤ)) := even_two_mul _
  have hodd : ¬Even (2 * (k : ℤ) + 1) := Int.not_even_two_mul_add_one _
  rw [hb, hb, ite_eq_left hev, ite_eq_right hodd] at hj
  push_cast at hj
  have hk1 : 1 / c < (k : ℝ) := by
    have h1 := Nat.le_ceil (1 / c)
    have h2 : (k : ℝ) = N.toNat + ⌈1 / c⌉₊ + 1 := by rw [hk]; push_cast; ring
    have h3 : (0 : ℝ) ≤ N.toNat := Nat.cast_nonneg _
    linarith
  have hk2 : (k : ℝ) ≤ (2 * k + 1) ^ 2 + 1 := by nlinarith
  have hsmall : 1 / ((2 * (k : ℝ) + 1) ^ 2 + 1) < c := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hc).1 (hk1.trans_le hk2)
    linarith
  linarith

end FLUP
