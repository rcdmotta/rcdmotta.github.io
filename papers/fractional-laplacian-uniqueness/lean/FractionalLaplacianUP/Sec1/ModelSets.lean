import FractionalLaplacianUP.Sec4.Separated

/-!
# Section 1: the model sets `Z_α` (1.1) and `Λ^d_α(c)` (1.3)

* (1.7): `D^±_{Φ_{α,c}}(Λ^d_α(c)) = 1 = D^±_{G_α}(Z_α)`.  Indeed `Φ_{α,c}(Λ^d_α(c))` consists of `0`
  and the lattice points `k` with `|k| > 1`, `G_α(Z_α) = ℤ`, and lattice points have density one in
  large balls.
* For `α > 1`, `Λ^d_α(c)` is `(1/α)`-separated; `ρ`-separation is monotone in `ρ`.  These are the
  facts behind the logarithmic-threshold discussion after Theorem 1.2.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace FLUP

/-- (1.1): `Z_α = {±n^α : n ∈ ℤ₊}` (with `ℤ₊ = {0, 1, 2, …}`). -/
def Zalpha (α : ℝ) : Set ℝ := {x | ∃ n : ℕ, x = (n : ℝ) ^ α ∨ x = -((n : ℝ) ^ α)}

/-- The lattice point `k ∈ ℤ^d` as a point of `ℝ^d`. -/
def latticePoint {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

/-- (1.3): `Λ^d_α(c) = {c (log|k|)^α k/|k| : k ∈ ℤ^d, k ≠ 0}`. -/
def LambdaSet (d : ℕ) (α c : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ k : Fin d → ℤ, k ≠ 0 ∧
    x = (c * Real.log ‖latticePoint k‖ ^ α / ‖latticePoint k‖) • latticePoint k}

namespace ModelSets

/-! ### Discreteness from finiteness in bounded sets -/

section Normed

variable {V : Type*} [NormedAddCommGroup V]

/-- A set meeting every closed ball about the origin in a finite set has no accumulation point. -/
lemma isDiscreteSet_of_finite_inter_closedBall {S : Set V}
    (h : ∀ R : ℝ, (S ∩ Metric.closedBall (0 : V) R).Finite) : IsDiscreteSet S := by
  intro x hx
  set F := (S ∩ Metric.closedBall (0 : V) (‖x‖ + 1)) \ {x} with hF
  have hFfin : F.Finite := (h _).sdiff
  have hU : Metric.ball x 1 ∩ Fᶜ ∈ 𝓝 x :=
    Filter.inter_mem (Metric.ball_mem_nhds x one_pos)
      (hFfin.isClosed.isOpen_compl.mem_nhds fun hxF => hxF.2 (Set.mem_singleton x))
  rw [accPt_iff_nhds] at hx
  obtain ⟨y, ⟨⟨hy1, hy2⟩, hyS⟩, hyx⟩ := hx _ hU
  apply hy2
  refine ⟨⟨hyS, ?_⟩, hyx⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Metric.mem_ball, dist_eq_norm] at hy1
  have := norm_sub_norm_le y x
  linarith

end Normed

/-! ### The maps `Φ_{α,c}`, `Ψ_{α,c}` and the separation estimate for `Ψ_{α,c}` -/

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma norm_Phi_of_ne {α c : ℝ} {x : V} (hx : x ≠ 0) :
    ‖Phi α c x‖ = Real.exp ((‖x‖ / c) ^ (1 / α)) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Phi, ite_eq_right hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.exp_pos _) hx'), div_mul_cancel₀ _ hx'.ne']

lemma Phi_zero {α c : ℝ} : Phi α c (0 : V) = 0 := by
  simp [Phi]

lemma norm_Psi {α c : ℝ} (hc : 0 < c) {u : V} (hu : 1 < ‖u‖) :
    ‖Psi α c u‖ = c * Real.log ‖u‖ ^ α := by
  have hu0 : 0 < ‖u‖ := one_pos.trans hu
  have hlog : 0 < Real.log ‖u‖ := Real.log_pos hu
  have hcoef : 0 < c * Real.log ‖u‖ ^ α / ‖u‖ := by positivity
  rw [Psi, norm_smul, Real.norm_eq_abs, abs_of_pos hcoef, div_mul_cancel₀ _ hu0.ne']

lemma Phi_Psi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {u : V} (hu : 1 < ‖u‖) :
    Phi α c (Psi α c u) = u := by
  have hu0 : 0 < ‖u‖ := one_pos.trans hu
  have hlog : 0 < Real.log ‖u‖ := Real.log_pos hu
  have hnorm := norm_Psi (α := α) hc hu
  have hpos : 0 < c * Real.log ‖u‖ ^ α := by positivity
  have hne : Psi α c u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    linarith
  have h1 : (c * Real.log ‖u‖ ^ α / c) ^ (1 / α) = Real.log ‖u‖ := by
    rw [mul_div_cancel_left₀ _ hc.ne', one_div, Real.rpow_rpow_inv hlog.le hα.ne']
  rw [Phi, ite_eq_right hne, hnorm, h1, Real.exp_log hu0, Psi, smul_smul]
  have : ‖u‖ / (c * Real.log ‖u‖ ^ α) * (c * Real.log ‖u‖ ^ α / ‖u‖) = 1 := by
    field_simp
  rw [this, one_smul]

lemma Psi_of_norm_eq_one {α c : ℝ} (hα : 0 < α) {u : V} (hu : ‖u‖ = 1) : Psi α c u = 0 := by
  rw [Psi, hu, Real.log_one, Real.zero_rpow hα.ne', mul_zero, zero_div, zero_smul]

lemma ball_subset_range_Phi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {u : V} {R : ℝ}
    (hu : R + 1 ≤ ‖u‖) : Metric.ball u R ⊆ Set.range (Phi α c) := by
  intro w hw
  have h1 : 1 < ‖w‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le u w
    rw [norm_sub_rev] at hw
    linarith
  exact ⟨Psi α c w, Phi_Psi hα hc h1⟩

lemma one_lt_norm_of_mem_range_Phi {α c : ℝ} (hc : 0 < c) {v : V}
    (hv : v ∈ Set.range (Phi α c)) (hv0 : v ≠ 0) : 1 < ‖v‖ := by
  obtain ⟨y, rfl⟩ := hv
  have hy : y ≠ 0 := by
    rintro rfl
    exact hv0 Phi_zero
  rw [norm_Phi_of_ne hy, ← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  exact Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr hy) hc) _

/-- A ball inside `Φ_{α,c}(ℝ^d) = {0} ∪ {|u| > 1}` lies in `{|u| > 1}`. -/
lemma one_lt_norm_of_ball_subset [Nontrivial V] {α c : ℝ} (hc : 0 < c) {x : V} {R : ℝ}
    (hsub : Metric.ball x R ⊆ Set.range (Phi α c)) {v : V} (hv : v ∈ Metric.ball x R) :
    1 < ‖v‖ := by
  have h0 : (0 : V) ∉ Metric.ball x R := by
    intro h0
    rw [Metric.mem_ball, dist_comm, dist_zero_right] at h0
    obtain ⟨e, he⟩ := exists_norm_eq V (zero_le_one (α := ℝ))
    set t : ℝ := min (1 / 2) ((R - ‖x‖) / 2) with ht
    have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
    have ht1 : t ≤ 1 / 2 := min_le_left _ _
    have ht2 : t ≤ (R - ‖x‖) / 2 := min_le_right _ _
    have hw : ‖t • e‖ = t := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
    have hmem : t • e ∈ Metric.ball x R := by
      rw [Metric.mem_ball, dist_eq_norm]
      have := norm_sub_le (t • e) x
      linarith
    have hne : t • e ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      linarith
    have := one_lt_norm_of_mem_range_Phi hc (hsub hmem) hne
    linarith
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact h0 hv
  exact one_lt_norm_of_mem_range_Phi hc (hsub hv) hv0

/-- `|pu - qv|² = (p|u| - q|v|)² + pq (|u - v|² - (|u| - |v|)²)`. -/
lemma norm_smul_sub_smul_sq (p q : ℝ) (u v : V) :
    ‖p • u - q • v‖ ^ 2 =
      (p * ‖u‖ - q * ‖v‖) ^ 2 + p * q * (‖u - v‖ ^ 2 - (‖u‖ - ‖v‖) ^ 2) := by
  rw [norm_sub_sq_real, norm_sub_sq_real u v, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

lemma log_two_half_le_log {r : ℝ} (h2 : 2 ≤ r ^ 2) : Real.log 2 / 2 ≤ Real.log r := by
  have h := Real.log_le_log (by norm_num) h2
  rw [Real.log_pow] at h
  push_cast at h
  linarith

lemma log_two_half_pos : 0 < Real.log 2 / 2 := by
  have := Real.log_pos one_lt_two
  positivity

/-- Radial gap for `φ(r) = c (log r)^α`, `α > 1`: `κ (y - x) ≤ (φ(y) - φ(x)) y` for
`√2 ≤ x ≤ y`, with `κ = c ((log 2)/2)^{α-1}`. -/
lemma radial_gap {α c x y : ℝ} (hα : 1 < α) (hc : 0 < c) (hx : 2 ≤ x ^ 2) (hx0 : 0 < x)
    (hxy : x ≤ y) :
    c * (Real.log 2 / 2) ^ (α - 1) * (y - x) ≤ (c * Real.log y ^ α - c * Real.log x ^ α) * y := by
  set L := Real.log 2 / 2 with hL_def
  have hL : 0 < L := log_two_half_pos
  have hlogx : L ≤ Real.log x := log_two_half_le_log hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hX : 0 < Real.log x := lt_of_lt_of_le hL hlogx
  have hXY : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hY : 0 < Real.log y := lt_of_lt_of_le hX hXY
  have h1 : Real.log x ^ (α - 1) * (Real.log y - Real.log x) ≤
      Real.log y ^ α - Real.log x ^ α := by
    have e1 : Real.log y ^ α = Real.log y ^ (α - 1) * Real.log y := by
      rw [← Real.rpow_add_one hY.ne']
      ring_nf
    have e2 : Real.log x ^ α = Real.log x ^ (α - 1) * Real.log x := by
      rw [← Real.rpow_add_one hX.ne']
      ring_nf
    have m : Real.log x ^ (α - 1) ≤ Real.log y ^ (α - 1) :=
      Real.rpow_le_rpow hX.le hXY (by linarith)
    rw [e1, e2]
    nlinarith
  have h2 : L ^ (α - 1) ≤ Real.log x ^ (α - 1) := Real.rpow_le_rpow hL.le hlogx (by linarith)
  have h3 : y - x ≤ (Real.log y - Real.log x) * y := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne', inv_div] at h
    have e : 1 - x / y = (y - x) / y := by field_simp
    rw [e, div_le_iff₀ hy0] at h
    linarith
  have hLp : 0 ≤ L ^ (α - 1) := Real.rpow_nonneg hL.le _
  have hd : 0 ≤ Real.log y - Real.log x := by linarith
  calc c * L ^ (α - 1) * (y - x) ≤ c * L ^ (α - 1) * ((Real.log y - Real.log x) * y) := by
        gcongr
    _ = c * (L ^ (α - 1) * (Real.log y - Real.log x)) * y := by ring
    _ ≤ c * (Real.log x ^ (α - 1) * (Real.log y - Real.log x)) * y := by gcongr
    _ ≤ c * (Real.log y ^ α - Real.log x ^ α) * y := by gcongr
    _ = (c * Real.log y ^ α - c * Real.log x ^ α) * y := by ring

/-- The separation estimate for `Ψ_{α,c}`, `α > 1`, on points of norm `≥ √2` at mutual distance
`≥ 1`: `|Ψ(u) - Ψ(v)| ≥ A / |u|`. -/
lemma key_sep {α c : ℝ} (hα : 1 < α) (hc : 0 < c) {u v : V}
    (hu : 2 ≤ ‖u‖ ^ 2) (hv : 2 ≤ ‖v‖ ^ 2) (huv : 1 ≤ ‖u - v‖) :
    min (c * (Real.log 2 / 2) ^ (α - 1)) (c * (Real.log 2 / 2) ^ α) / 2 / ‖u‖ ≤
      dist (Psi α c u) (Psi α c v) := by
  set L := Real.log 2 / 2 with hL_def
  set κ := c * L ^ (α - 1) with hκ
  set η := min κ (c * L ^ α) with hη
  set a := ‖u‖ with ha
  set b := ‖v‖ with hb
  have hL : 0 < L := log_two_half_pos
  have ha0 : 0 < a := by nlinarith [norm_nonneg u]
  have hb0 : 0 < b := by nlinarith [norm_nonneg v]
  have hla : L ≤ Real.log a := log_two_half_le_log hu
  have hlb : L ≤ Real.log b := log_two_half_le_log hv
  have hκ0 : 0 < κ := by positivity
  have hcL : 0 < c * L ^ α := by positivity
  have hη0 : 0 < η := lt_min hκ0 hcL
  have hηκ : η ≤ κ := min_le_left _ _
  have hηc : η ≤ c * L ^ α := min_le_right _ _
  set φa := c * Real.log a ^ α with hφa_def
  set φb := c * Real.log b ^ α with hφb_def
  have hφa : c * L ^ α ≤ φa :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hla (by linarith)) hc.le
  have hφb : c * L ^ α ≤ φb :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hlb (by linarith)) hc.le
  have hφa0 : 0 < φa := lt_of_lt_of_le hcL hφa
  have hφb0 : 0 < φb := lt_of_lt_of_le hcL hφb
  set p := φa / a with hp_def
  set q := φb / b with hq_def
  have hp0 : 0 < p := div_pos hφa0 ha0
  have hq0 : 0 < q := div_pos hφb0 hb0
  have hPu : Psi α c u = p • u := rfl
  have hPv : Psi α c v = q • v := rfl
  have hpa : p * a = φa := div_mul_cancel₀ _ ha0.ne'
  have hqb : q * b = φb := div_mul_cancel₀ _ hb0.ne'
  have hnu : ‖p • u‖ = φa := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hpa]
  have hnv : ‖q • v‖ = φb := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq0, hqb]
  rw [hPu, hPv, dist_eq_norm]
  by_cases hcase : 2 * a ≤ b
  · have hg : κ * (b - a) ≤ (φb - φa) * b := radial_gap hα hc hu ha0 (by linarith)
    have h4 : κ / 2 * b ≤ κ * (b - a) := by
      have : 0 ≤ κ * (b - 2 * a) := mul_nonneg hκ0.le (by linarith)
      linarith
    have h1 : κ / 2 ≤ φb - φa := le_of_mul_le_mul_right (h4.trans hg) hb0
    have h2 : φb - φa ≤ ‖p • u - q • v‖ := by
      have := abs_norm_sub_norm_le (q • v) (p • u)
      rw [hnu, hnv, norm_sub_rev] at this
      exact (le_abs_self _).trans this
    have h3 : η / 2 / a ≤ κ / 2 := by
      rw [div_le_iff₀ ha0]
      have : κ / 2 * 1 ≤ κ / 2 * a :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    linarith
  · push Not at hcase
    set t := η / (2 * a) with ht_def
    have h2a : 0 < 2 * a := by linarith
    have ht : 0 < t := div_pos hη0 h2a
    have hgoal : η / 2 / a = t := by rw [ht_def, div_div]
    rw [hgoal]
    have hrad : t * |a - b| ≤ |φa - φb| := by
      rcases le_total a b with hab | hab
      · have hg : κ * (b - a) ≤ (φb - φa) * b := radial_gap hα hc hu ha0 hab
        have hφ : 0 ≤ φb - φa := by
          by_contra hneg
          push Not at hneg
          have : (φb - φa) * b < 0 := mul_neg_of_neg_of_pos hneg hb0
          have : 0 ≤ κ * (b - a) := mul_nonneg hκ0.le (by linarith)
          linarith
        rw [abs_of_nonpos (by linarith : a - b ≤ 0), abs_of_nonpos (by linarith : φa - φb ≤ 0),
          neg_sub, neg_sub]
        have e : t * (b - a) = η * (b - a) / (2 * a) := by rw [ht_def]; ring
        rw [e, div_le_iff₀ h2a]
        calc η * (b - a) ≤ κ * (b - a) := mul_le_mul_of_nonneg_right hηκ (by linarith)
          _ ≤ (φb - φa) * b := hg
          _ ≤ (φb - φa) * (2 * a) := mul_le_mul_of_nonneg_left hcase.le hφ
      · have hg : κ * (a - b) ≤ (φa - φb) * a := radial_gap hα hc hv hb0 hab
        have hφ : 0 ≤ φa - φb := by
          by_contra hneg
          push Not at hneg
          have : (φa - φb) * a < 0 := mul_neg_of_neg_of_pos hneg ha0
          have : 0 ≤ κ * (a - b) := mul_nonneg hκ0.le (by linarith)
          linarith
        rw [abs_of_nonneg (by linarith : 0 ≤ a - b), abs_of_nonneg hφ]
        have e : t * (a - b) = η * (a - b) / (2 * a) := by rw [ht_def]; ring
        rw [e, div_le_iff₀ h2a]
        calc η * (a - b) ≤ κ * (a - b) := mul_le_mul_of_nonneg_right hηκ (by linarith)
          _ ≤ (φa - φb) * a := hg
          _ ≤ (φa - φb) * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) hφ
    have hsq1 : t ^ 2 * (a - b) ^ 2 ≤ (φa - φb) ^ 2 := by
      have h := mul_le_mul hrad hrad (by positivity) (abs_nonneg _)
      calc t ^ 2 * (a - b) ^ 2 = (t * |a - b|) * (t * |a - b|) := by
            rw [← sq_abs (a - b)]
            ring
        _ ≤ |φa - φb| * |φa - φb| := h
        _ = (φa - φb) ^ 2 := by rw [← sq, sq_abs]
    have hp : t ≤ p := by
      rw [ht_def, hp_def, div_le_div_iff₀ h2a ha0]
      calc η * a ≤ φa * a := mul_le_mul_of_nonneg_right (hηc.trans hφa) ha0.le
        _ ≤ φa * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) hφa0.le
    have hq : t ≤ q := by
      rw [ht_def, hq_def, div_le_div_iff₀ h2a hb0]
      calc η * b ≤ φb * b := mul_le_mul_of_nonneg_right (hηc.trans hφb) hb0.le
        _ ≤ φb * (2 * a) := mul_le_mul_of_nonneg_left hcase.le hφb0.le
    have hW : 0 ≤ ‖u - v‖ ^ 2 - (a - b) ^ 2 := by
      have h := abs_norm_sub_norm_le u v
      have h' : (a - b) ^ 2 ≤ ‖u - v‖ ^ 2 := by
        rw [← sq_abs (a - b)]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      linarith
    have hid := norm_smul_sub_smul_sq p q u v
    rw [hpa, hqb] at hid
    have hpq : t ^ 2 ≤ p * q := by
      rw [sq]
      exact mul_le_mul hp hq ht.le hp0.le
    have h1 : 1 ≤ ‖u - v‖ ^ 2 := by
      have := mul_le_mul huv huv zero_le_one (by linarith)
      rw [one_mul, ← sq] at this
      exact this
    have hsq : t ^ 2 ≤ ‖p • u - q • v‖ ^ 2 := by
      rw [hid]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      calc t ^ 2 = t ^ 2 * 1 := (mul_one _).symm
        _ ≤ t ^ 2 * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_left h1 ht2
        _ = t ^ 2 * (a - b) ^ 2 + t ^ 2 * (‖u - v‖ ^ 2 - (a - b) ^ 2) := by ring
        _ ≤ (φa - φb) ^ 2 + p * q * (‖u - v‖ ^ 2 - (a - b) ^ 2) :=
            add_le_add hsq1 (mul_le_mul_of_nonneg_right hpq hW)
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

end Inner

/-! ### Counting by tiles and densities -/

section Haar

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Counting points of `L` in balls with disjoint unit-volume tiles `Q k ∋ k` of radius `≤ s`. -/
lemma count_bounds_of_tiles {L : Set V} (hL : L.Countable) (Q : V → Set V)
    (hmeas : ∀ k ∈ L, MeasurableSet (Q k)) (hvol : ∀ k ∈ L, volume (Q k) = 1)
    (hdisj : L.PairwiseDisjoint Q) {s : ℝ} (hsmall : ∀ k ∈ L, ∀ y ∈ Q k, dist y k ≤ s)
    (hcover : ∀ y, ∃ k ∈ L, y ∈ Q k) (x : V) (R : ℝ) :
    volume (Metric.ball x (R - s)) ≤ ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ∧
      ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ≤ volume (Metric.ball x (R + s)) := by
  set K := L ∩ Metric.ball x R with hK
  have hKc : K.Countable := hL.mono Set.inter_subset_left
  have hU : volume (⋃ k ∈ K, Q k) = (K.encard : ℝ≥0∞) := by
    rw [measure_biUnion hKc (hdisj.subset Set.inter_subset_left)
      (fun k hk => hmeas k hk.1)]
    rw [← ENNReal.tsum_set_one]
    exact tsum_congr fun k => hvol k k.2.1
  constructor
  · rw [← hU]
    apply measure_mono
    intro y hy
    obtain ⟨k, hkL, hyk⟩ := hcover y
    refine Set.mem_biUnion (x := k) ⟨hkL, ?_⟩ hyk
    rw [Metric.mem_ball] at hy ⊢
    have h1 := hsmall k hkL y hyk
    calc dist k x ≤ dist k y + dist y x := dist_triangle k y x
      _ = dist y k + dist y x := by rw [dist_comm k y]
      _ < s + (R - s) := by linarith
      _ = R := by ring
  · rw [← hU]
    apply measure_mono
    intro y hy
    obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp hy
    rw [Metric.mem_ball]
    have h1 := hsmall k hk.1 y hyk
    have h2 := Metric.mem_ball.mp hk.2
    calc dist y x ≤ dist y k + dist k x := dist_triangle y k x
      _ < s + R := by linarith
      _ = R + s := by ring

/-- From two-sided tile bounds to the ratio bound of `latticePoint_count_ratio`. -/
lemma count_ratio_of_bounds {L : Set V} {s : ℝ} (hs : 0 ≤ s)
    (hb : ∀ (x : V) (R : ℝ),
      volume (Metric.ball x (R - s)) ≤ ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ∧
      ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ≤ volume (Metric.ball x (R + s)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ (x : V) (R : ℝ), R₀ ≤ R →
      ENNReal.ofReal (1 - ε) * volume (Metric.ball x R) ≤
        ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ∧
      ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (1 + ε) * volume (Metric.ball x R) := by
  set n := Module.finrank ℝ V with hn
  have hlim : ∀ t : ℝ, Tendsto (fun R : ℝ => (1 + t / R) ^ n) atTop (𝓝 1) := by
    intro t
    have h1 : Tendsto (fun R : ℝ => 1 + t / R) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    simpa using h1.pow n
  have e1 := (hlim s).eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))
  have e2 := (hlim (-s)).eventually (lt_mem_nhds (show 1 - ε < (1 : ℝ) by linarith))
  have e3 := eventually_ge_atTop (s + 1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (e1.and (e2.and e3))
  refine ⟨R₀, fun x R hR => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR₀ R hR
  have hRpos : 0 < R := by linarith
  have hRs : 0 < R - s := by linarith
  set ω := volume (Metric.ball (0 : V) 1) with hω
  have hball : ∀ r : ℝ, 0 < r → volume (Metric.ball x r) = ENNReal.ofReal (r ^ n) * ω :=
    fun r hr => Measure.addHaar_ball_of_pos volume x hr
  have hp : (R + s) ^ n = (1 + s / R) ^ n * R ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hm : (R - s) ^ n = (1 + -s / R) ^ n * R ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have hRn : 0 ≤ R ^ n := pow_nonneg hRpos.le n
  obtain ⟨hlow, hup⟩ := hb x R
  constructor
  · refine le_trans ?_ hlow
    rw [hball R hRpos, hball (R - s) hRs, ← mul_assoc, ← ENNReal.ofReal_mul' hRn]
    gcongr
    rw [hm]
    exact mul_le_mul_of_nonneg_right h2.le hRn
  · refine le_trans hup ?_
    rw [hball R (by linarith), hball (R + s) (by linarith), ← mul_assoc,
      ← ENNReal.ofReal_mul' hRn]
    gcongr
    rw [hp]
    exact mul_le_mul_of_nonneg_right h1.le hRn

lemma tendsto_one_of_bounds {f : ℝ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop,
      ENNReal.ofReal (1 - ε) ≤ f r ∧ f r ≤ ENNReal.ofReal (1 + ε)) :
    Tendsto f atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha' : a ≠ ⊤ := ne_top_of_lt ha
    have hat : a.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal ha' ENNReal.one_ne_top).mpr ha
      simpa using this
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    filter_upwards [h ((1 - a.toReal) / 2) (by linarith)] with r hr
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha').symm
      _ < ENNReal.ofReal (1 - (1 - a.toReal) / 2) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
          linarith
      _ ≤ f r := hr.1
  · intro b hb
    by_cases hbt : b = ⊤
    · filter_upwards [h 1 one_pos] with r hr
      rw [hbt]
      exact lt_of_le_of_lt hr.2 ENNReal.ofReal_lt_top
    · have hbr : 1 < b.toReal := by
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hbt).mpr hb
        simpa using this
      filter_upwards [h ((b.toReal - 1) / 2) (by linarith)] with r hr
      calc f r ≤ ENNReal.ofReal (1 + (b.toReal - 1) / 2) := hr.2
        _ < ENNReal.ofReal b.toReal := by
            rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
            linarith
        _ = b := ENNReal.ofReal_toReal hbt

/-- Generic form of (1.7): if `F(Γ)` agrees with a set `L` of density one on every ball inside
`F(ℝ^d)`, and `F(ℝ^d)` contains arbitrarily large balls, then `D^±_F(Γ) = 1`. -/
lemma density_one_of_count [Nontrivial V] {F : V → V} {Γ L : Set V}
    (hball : ∀ (x : V) (R : ℝ), 0 < R → Metric.ball x R ⊆ Set.range F →
      F '' Γ ∩ Metric.ball x R = L ∩ Metric.ball x R)
    (hlarge : ∀ R : ℝ, 0 < R → ∃ x : V, Metric.ball x R ⊆ Set.range F)
    (hcount : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ (x : V) (R : ℝ), R₀ ≤ R →
      ENNReal.ofReal (1 - ε) * volume (Metric.ball x R) ≤
        ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ∧
      ((L ∩ Metric.ball x R).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (1 + ε) * volume (Metric.ball x R)) :
    lowerDensity F Γ = 1 ∧ upperDensity F Γ = 1 := by
  set n := Module.finrank ℝ V with hn
  have hn0 : n ≠ 0 := Module.finrank_pos.ne'
  set ω := volume (Metric.ball (0 : V) 1) with hω
  have hω0 : ω ≠ 0 := (Metric.measure_ball_pos volume (0 : V) one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hωr : 0 < ω.toReal := ENNReal.toReal_pos hω0 hωt
  have hball' : ∀ (x : V) (r : ℝ), 0 < r →
      volume (Metric.ball x r) = ENNReal.ofReal (r ^ n) * ω :=
    fun x r hr => Measure.addHaar_ball_of_pos volume x hr
  have hne : ∀ r : ℝ, 0 < r → (densityRatios F Γ r).Nonempty := by
    intro r hr
    set R : ℝ := (r / ω.toReal) ^ ((n : ℝ)⁻¹) with hR
    have hRpos : 0 < R := Real.rpow_pos_of_pos (div_pos hr hωr) _
    have hRn : R ^ n = r / ω.toReal :=
      Real.rpow_inv_natCast_pow (div_pos hr hωr).le hn0
    obtain ⟨x, hx⟩ := hlarge R hRpos
    have hvol : volume (Metric.ball x R) = ENNReal.ofReal r := by
      have h1 : ENNReal.ofReal (r / ω.toReal) * ω =
          ENNReal.ofReal (r / ω.toReal) * ENNReal.ofReal ω.toReal := by
        rw [ENNReal.ofReal_toReal hωt]
      rw [hball' x R hRpos, hRn, h1, ← ENNReal.ofReal_mul (div_pos hr hωr).le,
        div_mul_cancel₀ _ hωr.ne']
    exact ⟨_, x, R, hRpos, hx, hvol, rfl⟩
  have hbd : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in atTop, (densityRatios F Γ r).Nonempty ∧
      ∀ q ∈ densityRatios F Γ r, ENNReal.ofReal (1 - ε) ≤ q ∧ q ≤ ENNReal.ofReal (1 + ε) := by
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := hcount ε hε
    set R₁ := max R₀ 1 with hR₁
    have hR₁pos : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    set r₀ := R₁ ^ n * ω.toReal with hr₀
    have hr₀pos : 0 < r₀ := mul_pos (pow_pos hR₁pos n) hωr
    filter_upwards [eventually_ge_atTop r₀] with r hr
    refine ⟨hne r (lt_of_lt_of_le hr₀pos hr), ?_⟩
    rintro q ⟨x, R, hRpos, hsub, hvol, rfl⟩
    have hRR : R₀ ≤ R := by
      by_contra hcon
      push Not at hcon
      have hlt : R < R₁ := lt_of_lt_of_le hcon (le_max_left _ _)
      have h1 : ENNReal.ofReal (R ^ n) * ω < ENNReal.ofReal (R₁ ^ n) * ω := by
        apply ENNReal.mul_lt_mul_left hω0 hωt
        rw [ENNReal.ofReal_lt_ofReal_iff (pow_pos hR₁pos n)]
        exact pow_lt_pow_left₀ hlt hRpos.le hn0
      have h2 : ENNReal.ofReal (R₁ ^ n) * ω = ENNReal.ofReal r₀ := by
        rw [hr₀, ENNReal.ofReal_mul (pow_pos hR₁pos n).le, ENNReal.ofReal_toReal hωt]
      rw [← hball' x R hRpos, hvol, h2, ENNReal.ofReal_lt_ofReal_iff hr₀pos] at h1
      linarith
    obtain ⟨hlow, hup⟩ := hR₀ x R hRR
    rw [hball x R hRpos hsub]
    have hv0 : volume (Metric.ball x R) ≠ 0 := (Metric.measure_ball_pos volume x hRpos).ne'
    have hvt : volume (Metric.ball x R) ≠ ⊤ := measure_ball_lt_top.ne
    constructor
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hvt)]
      exact hlow
    · rw [ENNReal.div_le_iff hv0 hvt]
      exact hup
  have hinf : Tendsto (fun r => sInf (densityRatios F Γ r)) atTop (𝓝 1) := by
    apply tendsto_one_of_bounds
    intro ε hε
    filter_upwards [hbd ε hε] with r ⟨hne', hq⟩
    obtain ⟨q₀, hq₀⟩ := hne'
    exact ⟨le_sInf fun q hq' => (hq q hq').1, (sInf_le hq₀).trans (hq q₀ hq₀).2⟩
  have hsup : Tendsto (fun r => sSup (densityRatios F Γ r)) atTop (𝓝 1) := by
    apply tendsto_one_of_bounds
    intro ε hε
    filter_upwards [hbd ε hε] with r ⟨hne', hq⟩
    obtain ⟨q₀, hq₀⟩ := hne'
    exact ⟨(hq q₀ hq₀).1.trans (le_sSup hq₀), sSup_le fun q hq' => (hq q hq').2⟩
  exact ⟨hinf.liminf_eq, hsup.limsup_eq⟩

end Haar

/-! ### Lattice points and unit cubes -/

lemma latticePoint_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    latticePoint k i = (k i : ℝ) := rfl

lemma latticePoint_sub {d : ℕ} (k k' : Fin d → ℤ) :
    latticePoint k - latticePoint k' = latticePoint (k - k') := by
  unfold latticePoint
  rw [← WithLp.toLp_sub]
  congr 1
  funext i
  simp

lemma latticePoint_zero {d : ℕ} : latticePoint (0 : Fin d → ℤ) = 0 := by
  unfold latticePoint
  simp
  rfl

lemma norm_sq_latticePoint {d : ℕ} (k : Fin d → ℤ) :
    ‖latticePoint k‖ ^ 2 = ((∑ i, (k i) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rfl

lemma one_le_norm_latticePoint {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ ‖latticePoint k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : (1 : ℤ) ≤ ∑ j, (k j) ^ 2 := by
    have : (k i) ^ 2 ≤ ∑ j, (k j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (k j) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have h2 : 0 < (k i) ^ 2 := by positivity
    omega
  have h3 : (1 : ℝ) ≤ ‖latticePoint k‖ ^ 2 := by
    rw [norm_sq_latticePoint]
    exact_mod_cast h1
  nlinarith [norm_nonneg (latticePoint k)]

lemma two_le_norm_sq_latticePoint {d : ℕ} {k : Fin d → ℤ} (hk : 1 < ‖latticePoint k‖) :
    2 ≤ ‖latticePoint k‖ ^ 2 := by
  have h1 : (1 : ℝ) < ((∑ i, (k i) ^ 2 : ℤ) : ℝ) := by
    rw [← norm_sq_latticePoint]
    nlinarith
  have h2 : (1 : ℤ) < ∑ i, (k i) ^ 2 := by exact_mod_cast h1
  rw [norm_sq_latticePoint]
  have h3 : (2 : ℤ) ≤ ∑ i, (k i) ^ 2 := h2
  exact_mod_cast h3

lemma one_le_dist_latticePoint {d : ℕ} {k k' : Fin d → ℤ}
    (h : latticePoint k ≠ latticePoint k') : 1 ≤ dist (latticePoint k) (latticePoint k') := by
  rw [dist_eq_norm, latticePoint_sub]
  apply one_le_norm_latticePoint
  intro h0
  apply h
  rw [sub_eq_zero.mp h0]

/-- The half-open unit cube `y + [-1/2, 1/2)^d`. -/
def cube {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  (WithLp.ofLp) ⁻¹' (Set.univ.pi fun i => Set.Ico (y i - 1 / 2) (y i + 1 / 2))

lemma mem_cube {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)} :
    z ∈ cube y ↔ ∀ i, z i ∈ Set.Ico (y i - 1 / 2) (y i + 1 / 2) := by
  simp [cube]

lemma measurableSet_cube {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : MeasurableSet (cube y) := by
  unfold cube
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage (by fun_prop)

lemma volume_cube {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : volume (cube y) = 1 := by
  unfold cube
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet]
  rw [Real.volume_pi_Ico]
  norm_num

lemma dist_le_of_mem_cube {d : ℕ} {y z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ cube y) :
    dist z y ≤ Real.sqrt d := by
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  rw [mem_cube] at hz
  calc ∑ i, dist (z i) (y i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨h1, h2⟩ := hz i
        rw [Real.dist_eq]
        have h3 : |z i - y i| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        have h4 : 0 ≤ |z i - y i| := abs_nonneg _
        nlinarith
    _ = d := by simp

lemma mem_cube_floor {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ cube (latticePoint (fun i => ⌊z i + 1 / 2⌋)) := by
  rw [mem_cube]
  intro i
  rw [latticePoint_apply]
  have h1 := Int.floor_le (z i + 1 / 2)
  have h2 := Int.lt_floor_add_one (z i + 1 / 2)
  constructor <;> linarith

lemma pairwiseDisjoint_cube {d : ℕ} :
    (Set.range (latticePoint (d := d))).PairwiseDisjoint cube := by
  rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz hz'
  apply hne
  congr 1
  funext i
  rw [mem_cube] at hz hz'
  obtain ⟨h1, h2⟩ := hz i
  obtain ⟨h3, h4⟩ := hz' i
  rw [latticePoint_apply] at h1 h2 h3 h4
  have h5 : (k i : ℝ) < k' i + 1 := by linarith
  have h6 : (k' i : ℝ) < k i + 1 := by linarith
  have h7 : k i < k' i + 1 := by exact_mod_cast h5
  have h8 : k' i < k i + 1 := by exact_mod_cast h6
  omega

/-- `|B(x, R - √d)| ≤ #(ℤ^d ∩ B(x, R)) ≤ |B(x, R + √d)|`. -/
lemma lattice_count_bounds {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume (Metric.ball x (R - Real.sqrt d)) ≤
        ((Set.range (latticePoint (d := d)) ∩ Metric.ball x R).encard : ℝ≥0∞) ∧
      ((Set.range (latticePoint (d := d)) ∩ Metric.ball x R).encard : ℝ≥0∞) ≤
        volume (Metric.ball x (R + Real.sqrt d)) :=
  count_bounds_of_tiles (Set.countable_range _) cube (fun k _ => measurableSet_cube k)
    (fun k _ => volume_cube k) pairwiseDisjoint_cube (fun _ _ _ hy => dist_le_of_mem_cube hy)
    (fun y => ⟨_, Set.mem_range_self _, mem_cube_floor y⟩) x R

lemma finite_lattice_inter_closedBall {d : ℕ} (K : ℝ) :
    (Set.range (latticePoint (d := d)) ∩ Metric.closedBall 0 K).Finite := by
  have h := (lattice_count_bounds (0 : EuclideanSpace ℝ (Fin d)) (K + 1)).2
  have hfin : (Set.range (latticePoint (d := d)) ∩ Metric.ball 0 (K + 1)).Finite := by
    by_contra hinf
    rw [Set.Infinite.encard_eq hinf, ENat.toENNReal_top] at h
    exact (measure_ball_lt_top (μ := volume)).ne (top_le_iff.mp h)
  exact hfin.subset (Set.inter_subset_inter_right _ (Metric.closedBall_subset_ball (by linarith)))

/-- `Φ_{α,c}(Λ^d_α(c)) ∩ B = ℤ^d ∩ B` for every ball `B ⊆ Φ_{α,c}(ℝ^d)`. -/
lemma image_Phi_LambdaSet_inter_ball {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {x : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hsub : Metric.ball x R ⊆ Set.range (Phi α c)) :
    Phi α c '' LambdaSet d α c ∩ Metric.ball x R =
      Set.range (latticePoint (d := d)) ∩ Metric.ball x R := by
  ext v
  constructor
  · rintro ⟨⟨γ, ⟨k, hk, rfl⟩, rfl⟩, hv⟩
    refine ⟨?_, hv⟩
    have h1 := one_lt_norm_of_ball_subset hc hsub hv
    rcases (one_le_norm_latticePoint hk).lt_or_eq with h | h
    · exact ⟨k, (Phi_Psi hα hc h).symm⟩
    · exfalso
      have h0 : Psi α c (latticePoint k) = 0 := Psi_of_norm_eq_one hα h.symm
      change 1 < ‖Phi α c (Psi α c (latticePoint k))‖ at h1
      rw [h0, Phi_zero, norm_zero] at h1
      linarith
  · rintro ⟨⟨k, rfl⟩, hv⟩
    have h1 := one_lt_norm_of_ball_subset hc hsub hv
    refine ⟨⟨Psi α c (latticePoint k), ⟨k, ?_, rfl⟩, Phi_Psi hα hc h1⟩, hv⟩
    rintro rfl
    rw [latticePoint_zero, norm_zero] at h1
    linarith

lemma finite_LambdaSet_inter_closedBall (d : ℕ) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (R : ℝ) :
    (LambdaSet d α c ∩ Metric.closedBall 0 R).Finite := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [Metric.closedBall_eq_empty.mpr hR, Set.inter_empty]
    exact Set.finite_empty
  set K := Real.exp ((R / c) ^ (1 / α)) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (Real.rpow_nonneg (div_nonneg hR hc.le) _)
  refine ((finite_lattice_inter_closedBall (d := d) K).image (Psi α c)).subset ?_
  rintro γ ⟨⟨k, hk, rfl⟩, hγR⟩
  refine ⟨latticePoint k, ⟨⟨k, rfl⟩, ?_⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases (one_le_norm_latticePoint hk).eq_or_lt with h | h
  · rw [← h]
    exact hK1
  · rw [Metric.mem_closedBall, dist_zero_right] at hγR
    change ‖Psi α c (latticePoint k)‖ ≤ R at hγR
    rw [norm_Psi hc h] at hγR
    have hlog : 0 < Real.log ‖latticePoint k‖ := Real.log_pos h
    have h1 : Real.log ‖latticePoint k‖ ^ α ≤ R / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h2 : Real.log ‖latticePoint k‖ ≤ (R / c) ^ (1 / α) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hlog.le α) h1 (by positivity : (0 : ℝ) ≤ 1 / α)
      rw [one_div] at this ⊢
      rwa [Real.rpow_rpow_inv hlog.le hα.ne'] at this
    calc ‖latticePoint k‖ = Real.exp (Real.log ‖latticePoint k‖) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ K := Real.exp_le_exp.mpr h2

/-! ### The one-dimensional model `Z_α` -/

lemma Gfun_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) : Gfun α (t ^ α) = t := by
  unfold Gfun
  rw [abs_of_nonneg (Real.rpow_nonneg ht α), one_div, Real.rpow_rpow_inv ht hα.ne']
  rcases ht.eq_or_lt with h | h
  · rw [← h, mul_zero]
  · rw [Real.sign_of_pos (Real.rpow_pos_of_pos h α), one_mul]

lemma Gfun_neg_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) : Gfun α (-(t ^ α)) = -t := by
  unfold Gfun
  rw [abs_neg, Real.sign_neg, abs_of_nonneg (Real.rpow_nonneg ht α), one_div,
    Real.rpow_rpow_inv ht hα.ne']
  rcases ht.eq_or_lt with h | h
  · rw [← h, mul_zero, neg_zero]
  · rw [Real.sign_of_pos (Real.rpow_pos_of_pos h α), neg_one_mul]

lemma Gfun_image_Zalpha {α : ℝ} (hα : 0 < α) :
    Gfun α '' Zalpha α = Set.range (Int.cast : ℤ → ℝ) := by
  ext y
  constructor
  · rintro ⟨x, ⟨n, hn | hn⟩, rfl⟩
    · exact ⟨n, by rw [hn, Gfun_rpow hα (Nat.cast_nonneg n)]; simp⟩
    · exact ⟨-n, by rw [hn, Gfun_neg_rpow hα (Nat.cast_nonneg n)]; simp⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg m
    · exact ⟨(n : ℝ) ^ α, ⟨n, Or.inl rfl⟩, by rw [Gfun_rpow hα (Nat.cast_nonneg n), hn]; simp⟩
    · exact ⟨-((n : ℝ) ^ α), ⟨n, Or.inr rfl⟩, by
        rw [Gfun_neg_rpow hα (Nat.cast_nonneg n), hn]; simp⟩

lemma Gfun_surjective {α : ℝ} (hα : 0 < α) : Function.Surjective (Gfun α) := by
  intro y
  rcases le_or_gt 0 y with hy | hy
  · exact ⟨y ^ α, Gfun_rpow hα hy⟩
  · refine ⟨-((-y) ^ α), ?_⟩
    rw [Gfun_neg_rpow hα (by linarith), neg_neg]

/-- `|B(x, R - 1/2)| ≤ #(ℤ ∩ B(x, R)) ≤ |B(x, R + 1/2)|` on the line. -/
lemma int_count_bounds (x R : ℝ) :
    volume (Metric.ball x (R - 1 / 2)) ≤
        ((Set.range (Int.cast : ℤ → ℝ) ∩ Metric.ball x R).encard : ℝ≥0∞) ∧
      ((Set.range (Int.cast : ℤ → ℝ) ∩ Metric.ball x R).encard : ℝ≥0∞) ≤
        volume (Metric.ball x (R + 1 / 2)) := by
  apply count_bounds_of_tiles (Set.countable_range _) (fun y => Set.Ico (y - 1 / 2) (y + 1 / 2))
  · intro k _
    exact measurableSet_Ico
  · intro k _
    rw [Real.volume_Ico]
    norm_num
  · rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
    apply hne
    have h5 : (m : ℝ) < m' + 1 := by linarith
    have h6 : (m' : ℝ) < m + 1 := by linarith
    have h7 : m < m' + 1 := by exact_mod_cast h5
    have h8 : m' < m + 1 := by exact_mod_cast h6
    have : m = m' := by omega
    rw [this]
  · rintro k _ y ⟨h1, h2⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · intro y
    refine ⟨((⌊y + 1 / 2⌋ : ℤ) : ℝ), ⟨_, rfl⟩, ?_, ?_⟩
    · linarith [Int.floor_le (y + 1 / 2)]
    · linarith [Int.lt_floor_add_one (y + 1 / 2)]

lemma finite_Zalpha_inter_closedBall {α : ℝ} (hα : 0 < α) (R : ℝ) :
    (Zalpha α ∩ Metric.closedBall 0 R).Finite := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [Metric.closedBall_eq_empty.mpr hR, Set.inter_empty]
    exact Set.finite_empty
  set N := ⌈R ^ (1 / α)⌉₊ with hN
  have hfin : ((fun n : ℕ => (n : ℝ) ^ α) '' Set.Iic N ∪
      (fun n : ℕ => -((n : ℝ) ^ α)) '' Set.Iic N).Finite :=
    ((Set.finite_Iic N).image _).union ((Set.finite_Iic N).image _)
  refine hfin.subset ?_
  rintro y ⟨⟨n, hn⟩, hyR⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hyR
  have h1 : (n : ℝ) ^ α ≤ R := by
    rcases hn with rfl | rfl
    · rwa [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)] at hyR
    · rwa [abs_neg, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)] at hyR
  have h2 : (n : ℝ) ≤ R ^ (1 / α) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) α) h1
      (by positivity : (0 : ℝ) ≤ 1 / α)
    rw [one_div] at this ⊢
    rwa [Real.rpow_rpow_inv (Nat.cast_nonneg n) hα.ne'] at this
  have hnN : n ≤ N := by exact_mod_cast h2.trans (Nat.le_ceil _)
  rcases hn with rfl | rfl
  · exact Or.inl ⟨n, hnN, rfl⟩
  · exact Or.inr ⟨n, hnN, rfl⟩

end ModelSets

/-- Lattice points have density one: `|#(ℤ^d ∩ B(x,R)) - |B(x,R)|| = o(|B(x,R)|)` uniformly in the
centre, in the form of a two-sided ratio bound for large radii. -/
theorem latticePoint_count_ratio {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), R₀ ≤ R →
      ENNReal.ofReal (1 - ε) * volume (Metric.ball x R) ≤
        ((Set.range (latticePoint (d := d)) ∩ Metric.ball x R).encard : ℝ≥0∞) ∧
      ((Set.range (latticePoint (d := d)) ∩ Metric.ball x R).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (1 + ε) * volume (Metric.ball x R) := by
  exact ModelSets.count_ratio_of_bounds (Real.sqrt_nonneg d) ModelSets.lattice_count_bounds hε

/-- **(1.7)**, first identity: `D^-_{Φ_{α,c}}(Λ^d_α(c)) = D^+_{Φ_{α,c}}(Λ^d_α(c)) = 1`. -/
theorem eq_1_7_Phi {d : ℕ} (hd : 1 ≤ d) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    lowerDensity (Phi α c) (LambdaSet d α c) = 1 ∧
      upperDensity (Phi α c) (LambdaSet d α c) = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ModelSets.density_one_of_count (L := Set.range (latticePoint (d := d))) ?_ ?_ ?_
  · intro x R _ hsub
    exact ModelSets.image_Phi_LambdaSet_inter_ball hα hc hsub
  · intro R hR
    obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) (show (0 : ℝ) ≤ R + 1 by linarith)
    exact ⟨x, ModelSets.ball_subset_range_Phi hα hc hx.ge⟩
  · intro ε hε
    exact latticePoint_count_ratio hd hε

/-- **(1.7)**, second identity: `D^-_{G_α}(Z_α) = D^+_{G_α}(Z_α) = 1`. -/
theorem eq_1_7_G {α : ℝ} (hα : 0 < α) :
    lowerDensity (Gfun α) (Zalpha α) = 1 ∧ upperDensity (Gfun α) (Zalpha α) = 1 := by
  refine ModelSets.density_one_of_count (L := Set.range (Int.cast : ℤ → ℝ)) ?_ ?_ ?_
  · intro x R _ _
    rw [ModelSets.Gfun_image_Zalpha hα]
  · intro R _
    refine ⟨0, ?_⟩
    rw [(ModelSets.Gfun_surjective hα).range_eq]
    exact Set.subset_univ _
  · intro ε hε
    exact ModelSets.count_ratio_of_bounds (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ModelSets.int_count_bounds hε

/-- The model sets are discrete. -/
theorem isDiscreteSet_LambdaSet (d : ℕ) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IsDiscreteSet (LambdaSet d α c) := by
  exact ModelSets.isDiscreteSet_of_finite_inter_closedBall
    (ModelSets.finite_LambdaSet_inter_closedBall d hα hc)

theorem isDiscreteSet_Zalpha {α : ℝ} (hα : 0 < α) : IsDiscreteSet (Zalpha α) := by
  exact ModelSets.isDiscreteSet_of_finite_inter_closedBall
    (ModelSets.finite_Zalpha_inter_closedBall hα)

/-- `ρ`-separation is monotone in `ρ` (for `0 ≤ ρ ≤ ρ'`). -/
theorem IsRhoSeparated.mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ') {Γ : Set V} (h : IsRhoSeparated ρ Γ) :
    IsRhoSeparated ρ' Γ := by
  obtain ⟨hdisc, A, B, hA, hB, hsep⟩ := h
  refine ⟨hdisc, A * Real.exp (-B), B, by positivity, hB, fun γ hγ γ' hγ' hne => ?_⟩
  refine le_trans ?_ (hsep γ hγ γ' hγ' hne)
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Real.exp_le_exp.mpr
  have key : ‖γ‖ ^ ρ ≤ 1 + ‖γ‖ ^ ρ' := by
    rcases le_total ‖γ‖ 1 with h1 | h1
    · have h2 := Real.rpow_le_one (norm_nonneg γ) h1 hρ
      have h3 := Real.rpow_nonneg (norm_nonneg γ) ρ'
      linarith
    · have h2 := Real.rpow_le_rpow_of_exponent_le h1 hρρ'
      linarith
  have := mul_le_mul_of_nonneg_left key hB.le
  linarith

/-- For `α > 1` the logarithmic set `Λ^d_α(c)` is `(1/α)`-separated (used with
`ρ = 1/min{α, β}` after Theorem 1.2). -/
theorem isRhoSeparated_LambdaSet {d : ℕ} (hd : 1 ≤ d) {α c : ℝ} (hα : 1 < α) (hc : 0 < c) :
    IsRhoSeparated (1 / α) (LambdaSet d α c) := by
  have hα0 : 0 < α := by linarith
  refine ⟨isDiscreteSet_LambdaSet d hα0 hc, ?_⟩
  set L := Real.log 2 / 2 with hL_def
  set A := min (c * L ^ (α - 1)) (c * L ^ α) / 2 with hA_def
  have hL : 0 < L := ModelSets.log_two_half_pos
  have hcL : 0 < c * L ^ α := by positivity
  have hA : 0 < A := by
    rw [hA_def]
    exact half_pos (lt_min (by positivity) hcL)
  have hAc : A ≤ c * L ^ α := by
    rw [hA_def]
    have := min_le_right (c * L ^ (α - 1)) (c * L ^ α)
    linarith
  have hbig : ∀ k : Fin d → ℤ, 1 < ‖latticePoint k‖ →
      A ≤ ‖Psi α c (latticePoint k)‖ := by
    intro k hk
    rw [ModelSets.norm_Psi hc hk]
    have := ModelSets.log_two_half_le_log (ModelSets.two_le_norm_sq_latticePoint hk)
    exact hAc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le this hα0.le) hc.le)
  refine ⟨A, (c ^ (1 / α))⁻¹, hA, by positivity, ?_⟩
  rintro γ ⟨k, hk, rfl⟩ γ' ⟨k', hk', rfl⟩ hne
  change Psi α c (latticePoint k') ≠ Psi α c (latticePoint k) at hne
  change A * Real.exp (-((c ^ (1 / α))⁻¹ * ‖Psi α c (latticePoint k)‖ ^ (1 / α))) ≤
    dist (Psi α c (latticePoint k)) (Psi α c (latticePoint k'))
  rcases (ModelSets.one_le_norm_latticePoint hk).eq_or_lt with h1 | h1
  · have hγ0 : Psi α c (latticePoint k) = 0 := ModelSets.Psi_of_norm_eq_one hα0 h1.symm
    rcases (ModelSets.one_le_norm_latticePoint hk').eq_or_lt with h2 | h2
    · exfalso
      apply hne
      rw [hγ0, ModelSets.Psi_of_norm_eq_one hα0 h2.symm]
    · rw [hγ0, norm_zero, Real.zero_rpow (by positivity), mul_zero, neg_zero, Real.exp_zero,
        mul_one, dist_comm, dist_zero_right]
      exact hbig k' h2
  · have hnorm := ModelSets.norm_Psi (α := α) hc h1
    have hlog : 0 < Real.log ‖latticePoint k‖ := Real.log_pos h1
    have hexp : Real.exp (-((c ^ (1 / α))⁻¹ * ‖Psi α c (latticePoint k)‖ ^ (1 / α))) =
        ‖latticePoint k‖⁻¹ := by
      have hc' : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc _
      rw [hnorm, Real.mul_rpow hc.le (Real.rpow_nonneg hlog.le α), ← mul_assoc,
        inv_mul_cancel₀ hc'.ne', one_mul, one_div, Real.rpow_rpow_inv hlog.le hα0.ne',
        Real.exp_neg, Real.exp_log (by linarith)]
    rw [hexp]
    rcases (ModelSets.one_le_norm_latticePoint hk').eq_or_lt with h2 | h2
    · rw [ModelSets.Psi_of_norm_eq_one hα0 h2.symm, dist_zero_right]
      have hinv : ‖latticePoint k‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
      calc A * ‖latticePoint k‖⁻¹ ≤ A * 1 := mul_le_mul_of_nonneg_left hinv hA.le
        _ = A := mul_one A
        _ ≤ ‖Psi α c (latticePoint k)‖ := hbig k h1
    · have hkk' : latticePoint k ≠ latticePoint k' := by
        intro h
        apply hne
        rw [h]
      have huv := ModelSets.one_le_dist_latticePoint hkk'
      rw [dist_eq_norm] at huv
      have := ModelSets.key_sep hα hc (ModelSets.two_le_norm_sq_latticePoint h1)
        (ModelSets.two_le_norm_sq_latticePoint h2) huv
      rw [← div_eq_mul_inv]
      exact this

end FLUP
