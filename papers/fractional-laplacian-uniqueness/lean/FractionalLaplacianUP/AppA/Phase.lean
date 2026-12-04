import FractionalLaplacianUP.Sec5.Densities

/-!
# Appendix A: proof of property (P)

Zeros `z_{2n-1} = x_n + i y_n`, `z_{2n} = -x_n + i y_n` with `x_n = n^α` and `y_n = n^{α-1}`
(`0 < α ≤ 1/2`) or `y_n = 1` (`1/2 < α < 1`).  By (5.15)/(A.7) the phase of `E_ℓ` satisfies
`φ_{α,ℓ}' = ℓ S`, `S(x) = ∑_n (P_{y_n}(x - x_n) + P_{y_n}(x + x_n))`, `P_v(u) = v/(u² + v²)`.

Formal scope: `phaseA α ℓ x = ℓ ∫₀ˣ S` is the function with `φ' = ℓ S` and `φ(0) = 0`; the
estimates (A.2), (A.3), the Blaschke condition (5.12) and condition (5.17) are proved for it.  The
identification of `phaseA` with the phase of the Hermite–Biehler function `E_ℓ` is (5.14)–(5.15),
which rests on the cited de Branges correspondence.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section

namespace FLUP

/-- `x_n = n^α` (A.1). -/
def xA (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ α

/-- `y_n = n^{α-1}` for `0 < α ≤ 1/2`, `y_n = 1` for `1/2 < α < 1` (A.1). -/
def yA (α : ℝ) (n : ℕ) : ℝ := if α ≤ 1 / 2 then (n : ℝ) ^ (α - 1) else 1

/-- The (non-normalized) Poisson kernel `P_v(u) = v/(u² + v²)`. -/
def poissonKernel (v u : ℝ) : ℝ := v / (u ^ 2 + v ^ 2)

/-- `S(x) = ∑_{n ≥ 1} (P_{y_n}(x - x_n) + P_{y_n}(x + x_n))` (5.15), (A.7). -/
def phaseDensity (α : ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) +
    poissonKernel (yA α (n + 1)) (x + xA α (n + 1)))

/-- The phase `φ_{α,ℓ}(x) = ℓ ∫₀ˣ S`, normalized by `φ(0) = 0`. -/
def phaseA (α : ℝ) (ℓ : ℕ) (x : ℝ) : ℝ := ℓ * ∫ t in (0 : ℝ)..x, phaseDensity α t

namespace AppA

variable {α : ℝ}

lemma natSucc_pos (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity

lemma one_le_natSucc (n : ℕ) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_pos n

lemma xA_pos (n : ℕ) : 0 < xA α (n + 1) := Real.rpow_pos_of_pos (natSucc_pos n) _

lemma one_le_xA (hα0 : 0 < α) (n : ℕ) : 1 ≤ xA α (n + 1) :=
  Real.one_le_rpow (one_le_natSucc n) hα0.le

lemma yA_pos (n : ℕ) : 0 < yA α (n + 1) := by
  unfold yA
  split_ifs
  · exact Real.rpow_pos_of_pos (natSucc_pos n) _
  · exact one_pos

/-- `y_n = x_n^{1-β}` when `α ≤ 1/2`. -/
lemma yA_eq_rpow (hα0 : 0 < α) (hα : α ≤ 1 / 2) (n : ℕ) :
    yA α (n + 1) = xA α (n + 1) ^ (1 - 1 / α) := by
  unfold yA xA
  rw [ite_eq_left hα, ← Real.rpow_mul (natSucc_pos n).le]
  congr 1
  field_simp

lemma rpow_xA_le_yA (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    xA α (n + 1) ^ (1 - 1 / α) ≤ yA α (n + 1) := by
  by_cases hα : α ≤ 1 / 2
  · exact (yA_eq_rpow hα0 hα n).ge
  · unfold yA
    rw [ite_eq_right hα]
    apply Real.rpow_le_one_of_one_le_of_nonpos (one_le_xA hα0 n)
    have : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith [hα1]
    linarith

lemma summable_yx2 (hα0 : 0 < α) :
    Summable (fun n : ℕ => yA α (n + 1) / xA α (n + 1) ^ 2) := by
  have hsq : ∀ n : ℕ, xA α (n + 1) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (2 * α) := by
    intro n
    unfold xA
    rw [← Real.rpow_natCast, ← Real.rpow_mul (natSucc_pos n).le]
    norm_num [mul_comm]
  by_cases hα : α ≤ 1 / 2
  · have key : ∀ n : ℕ, yA α (n + 1) / xA α (n + 1) ^ 2 = (((n + 1 : ℕ) : ℝ) ^ (1 + α))⁻¹ := by
      intro n
      rw [hsq, ← Real.rpow_neg (natSucc_pos n).le]
      unfold yA
      rw [ite_eq_left hα, ← Real.rpow_sub (natSucc_pos n)]
      congr 1
      ring
    simp_rw [key]
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))
  · have key : ∀ n : ℕ, yA α (n + 1) / xA α (n + 1) ^ 2 = (((n + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ := by
      intro n
      rw [hsq]
      unfold yA
      rw [ite_eq_right hα, one_div]
    simp_rw [key]
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))

end AppA

namespace AppA

/-- `dK m z x = (-1)^m m! Im (((x - z)^{m+1})⁻¹)`, the `m`-th derivative of
`x ↦ Im (x - z)⁻¹`. -/
def dK (m : ℕ) (z : ℂ) (x : ℝ) : ℝ :=
  (-1) ^ m * (m.factorial : ℝ) * ((((x : ℂ) - z) ^ (m + 1))⁻¹).im

lemma sub_ne_zero_of_im (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
  exact hz this

lemma hasDerivAt_inv_pow (m : ℕ) (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (((t : ℂ) - z) ^ (m + 1))⁻¹)
      (-((m : ℂ) + 1) * (((x : ℂ) - z) ^ (m + 1 + 1))⁻¹) x := by
  have hw := sub_ne_zero_of_im z hz x
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) - z) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).sub_const z
  have h2 := (hasDerivAt_zpow (-((m : ℤ) + 1)) ((x : ℂ) - z) (Or.inl hw)).comp x h1
  convert h2 using 1
  · ext t
    simp only [Function.comp, zpow_neg]
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  · rw [mul_one, show (-((m : ℤ) + 1) - 1) = -((m + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    push_cast
    ring

lemma hasDerivAt_dK (m : ℕ) (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) :
    HasDerivAt (dK m z) (dK (m + 1) z x) x := by
  have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_inv_pow m z hz x)).const_mul ((-1) ^ m * (m.factorial : ℝ))
  have hf : dK m z = fun y => (-1) ^ m * (m.factorial : ℝ) *
      (Complex.imCLM ∘ fun t : ℝ => (((t : ℂ) - z) ^ (m + 1))⁻¹) y := by
    funext y; rfl
  rw [hf]
  convert h using 1
  simp only [dK, Complex.imCLM_apply, Complex.mul_im, Complex.neg_re,
    Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.add_im,
    Complex.natCast_im, Complex.one_im, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring

lemma abs_im_pow_succ_le (w : ℂ) (p : ℕ) :
    |(w ^ (p + 1)).im| ≤ ((p : ℝ) + 1) * |w.im| * ‖w‖ ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, Complex.mul_im]
    have h1 : |(w ^ (p + 1)).re| ≤ ‖w‖ ^ (p + 1) := by
      simpa [norm_pow] using Complex.abs_re_le_norm (w ^ (p + 1))
    have h2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    calc |(w ^ (p + 1)).re * w.im + (w ^ (p + 1)).im * w.re|
        ≤ |(w ^ (p + 1)).re| * |w.im| + |(w ^ (p + 1)).im| * |w.re| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖w‖ ^ (p + 1) * |w.im| + (((p : ℝ) + 1) * |w.im| * ‖w‖ ^ p) * ‖w‖ := by
          gcongr
      _ = (((p + 1 : ℕ) : ℝ) + 1) * |w.im| * ‖w‖ ^ (p + 1) := by push_cast; ring

lemma abs_dK_le (m : ℕ) (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) :
    |dK m z x| ≤ ((m + 1).factorial : ℝ) * |z.im| / ‖(x : ℂ) - z‖ ^ (m + 2) := by
  set w : ℂ := (x : ℂ) - z with hw_def
  have hw : w ≠ 0 := sub_ne_zero_of_im z hz x
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwim : |w.im| = |z.im| := by
    simp [hw_def, Complex.sub_im, abs_neg]
  have hinv : ((w ^ (m + 1))⁻¹).im = -(w ^ (m + 1)).im / ‖w‖ ^ (2 * (m + 1)) := by
    rw [Complex.inv_im, ← Complex.sq_norm, norm_pow, ← pow_mul, mul_comm (m + 1) 2]
  have hb := abs_im_pow_succ_le w m
  unfold dK
  rw [← hw_def, hinv, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_div, abs_neg, abs_of_pos (pow_pos hwn _)]
  rw [Nat.factorial_succ, Nat.cast_mul, ← hwim]
  have hpow : ‖w‖ ^ (2 * (m + 1)) = ‖w‖ ^ m * ‖w‖ ^ (m + 2) := by
    rw [← pow_add]; ring_nf
  rw [hpow, mul_div_assoc]
  have hm : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
  calc (m.factorial : ℝ) * (|(w ^ (m + 1)).im| / (‖w‖ ^ m * ‖w‖ ^ (m + 2)))
      ≤ (m.factorial : ℝ) * ((((m : ℝ) + 1) * |w.im| * ‖w‖ ^ m) / (‖w‖ ^ m * ‖w‖ ^ (m + 2))) := by
        gcongr
    _ = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * (|w.im| / ‖w‖ ^ (m + 2)) := by
        have : ‖w‖ ^ m ≠ 0 := pow_ne_zero _ hwn.ne'
        field_simp
        push_cast
        ring

lemma norm_ofReal_sub_sq (z : ℂ) (x : ℝ) : ‖(x : ℂ) - z‖ ^ 2 = (x - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
  ring

lemma dK_zero (z : ℂ) (x : ℝ) : dK 0 z x = poissonKernel z.im (x - z.re) := by
  simp only [dK, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, poissonKernel]
  ring

end AppA

namespace AppA

variable {α : ℝ}

/-- The zero `x_n + i y_n` (index shifted by one). -/
def zA (α : ℝ) (n : ℕ) : ℂ := ⟨xA α (n + 1), yA α (n + 1)⟩

/-- The zero `-x_n + i y_n` (index shifted by one). -/
def zA' (α : ℝ) (n : ℕ) : ℂ := ⟨-xA α (n + 1), yA α (n + 1)⟩

/-- The `m`-th derivative of the `n`-th summand of `S`. -/
def termF (α : ℝ) (m n : ℕ) (x : ℝ) : ℝ := dK m (zA α n) x + dK m (zA' α n) x

/-- The termwise differentiated series `∑_n (P_{y_n}^{(m)}(x - x_n) + P_{y_n}^{(m)}(x + x_n))`. -/
def serF (α : ℝ) (m : ℕ) (x : ℝ) : ℝ := ∑' n, termF α m n x

lemma zA_im_ne (n : ℕ) : (zA α n).im ≠ 0 := (yA_pos n).ne'
lemma zA'_im_ne (n : ℕ) : (zA' α n).im ≠ 0 := (yA_pos n).ne'

lemma termF_zero (n : ℕ) (x : ℝ) :
    termF α 0 n x = poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) +
      poissonKernel (yA α (n + 1)) (x + xA α (n + 1)) := by
  rw [termF, dK_zero, dK_zero]
  simp only [zA, zA', sub_neg_eq_add]

lemma serF_zero : serF α 0 = phaseDensity α := by
  funext x
  simp only [serF, phaseDensity, termF_zero]

lemma poissonKernel_nonneg {v : ℝ} (hv : 0 ≤ v) (u : ℝ) : 0 ≤ poissonKernel v u := by
  unfold poissonKernel; positivity

/-- Geometric lower bounds for `|x - z_n|`, `R = 2(1+|x|)`, `β = 1/α`:
`|x - z| ≥ R^{1-β}` and `|x - z| ≥ R^{-β} x_n` for `z = ±x_n + i y_n`. -/
lemma norm_sub_ge (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) (x a : ℝ) (ha : |a| = xA α (n + 1)) :
    (2 * (1 + |x|)) ^ (1 - 1 / α) ≤ ‖(x : ℂ) - ⟨a, yA α (n + 1)⟩‖ ∧
    (2 * (1 + |x|)) ^ (-(1 / α)) * xA α (n + 1) ≤ ‖(x : ℂ) - ⟨a, yA α (n + 1)⟩‖ := by
  set X := xA α (n + 1) with hX
  set y := yA α (n + 1) with hy
  set R := 2 * (1 + |x|) with hR
  have hX1 : 1 ≤ X := one_le_xA hα0 n
  have hy0 : 0 < y := yA_pos n
  have hyX : X ^ (1 - 1 / α) ≤ y := rpow_xA_le_yA hα0 hα1 n
  have hR2 : 2 ≤ R := by have := abs_nonneg x; linarith
  have hβ : 1 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
  have hre : |x - a| ≤ ‖(x : ℂ) - ⟨a, y⟩‖ := by
    have := Complex.abs_re_le_norm ((x : ℂ) - ⟨a, y⟩)
    simpa using this
  have him : y ≤ ‖(x : ℂ) - ⟨a, y⟩‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) - ⟨a, y⟩)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at this
    rwa [abs_of_pos hy0] at this
  rcases le_or_gt X R with hXR | hXR
  · have h1 : R ^ (1 - 1 / α) ≤ X ^ (1 - 1 / α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hXR (by linarith)
    constructor
    · linarith
    · have h2 : R ^ (-(1 / α)) ≤ X ^ (-(1 / α)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hXR (by linarith)
      have h3 : X ^ (1 - 1 / α) = X * X ^ (-(1 / α)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith), Real.rpow_one]
      calc R ^ (-(1 / α)) * X ≤ X ^ (-(1 / α)) * X := by gcongr
        _ = X ^ (1 - 1 / α) := by rw [h3, mul_comm]
        _ ≤ y := hyX
        _ ≤ _ := him
  · have hxa : X / 2 ≤ |x - a| := by
      have := abs_sub_abs_le_abs_sub a x
      rw [abs_sub_comm, ha] at this
      linarith
    constructor
    · have h1 : R ^ (1 - 1 / α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      linarith
    · have h1 : R ^ (-(1 / α)) ≤ R ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : R ^ (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ (by norm_num) hR2
      calc R ^ (-(1 / α)) * X ≤ (1 / 2) * X := by gcongr; linarith
        _ = X / 2 := by ring
        _ ≤ |x - a| := hxa
        _ ≤ _ := hre

lemma norm_sub_zA_ge (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) (x : ℝ) :
    (2 * (1 + |x|)) ^ (1 - 1 / α) ≤ ‖(x : ℂ) - zA α n‖ ∧
    (2 * (1 + |x|)) ^ (-(1 / α)) * xA α (n + 1) ≤ ‖(x : ℂ) - zA α n‖ :=
  norm_sub_ge hα0 hα1 n x _ (abs_of_pos (xA_pos n))

lemma norm_sub_zA'_ge (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) (x : ℝ) :
    (2 * (1 + |x|)) ^ (1 - 1 / α) ≤ ‖(x : ℂ) - zA' α n‖ ∧
    (2 * (1 + |x|)) ^ (-(1 / α)) * xA α (n + 1) ≤ ‖(x : ℂ) - zA' α n‖ :=
  norm_sub_ge hα0 hα1 n x _ (by rw [abs_neg, abs_of_pos (xA_pos n)])

/-- Bound used for the Weierstrass test: `|D_m(z, x)| ≤ (m+1)! (R^β)^{m+2} y_n / x_n²`. -/
lemma abs_dK_le_summable (hα0 : 0 < α) (m n : ℕ) (x : ℝ) (z : ℂ) (hz : z.im = yA α (n + 1))
    (hlow : (2 * (1 + |x|)) ^ (-(1 / α)) * xA α (n + 1) ≤ ‖(x : ℂ) - z‖) :
    |dK m z x| ≤ ((m + 1).factorial : ℝ) * ((2 * (1 + |x|)) ^ (1 / α)) ^ (m + 2) *
      (yA α (n + 1) / xA α (n + 1) ^ 2) := by
  set X := xA α (n + 1)
  set y := yA α (n + 1)
  set R := 2 * (1 + |x|)
  set ρ := ‖(x : ℂ) - z‖
  have hX1 : 1 ≤ X := one_le_xA hα0 n
  have hy0 : 0 < y := yA_pos n
  have hR0 : 0 < R := by positivity
  have hRb : 0 < R ^ (1 / α) := Real.rpow_pos_of_pos hR0 _
  have hzim : z.im ≠ 0 := by rw [hz]; exact hy0.ne'
  have hb := abs_dK_le m z hzim x
  rw [hz, abs_of_pos hy0] at hb
  have hXρ : X ≤ R ^ (1 / α) * ρ := by
    have h := mul_le_mul_of_nonneg_left hlow hRb.le
    rwa [← mul_assoc, Real.rpow_neg hR0.le, mul_inv_cancel₀ hRb.ne', one_mul] at h
  have hρ0 : 0 < ρ := by
    have : 0 < R ^ (1 / α) * ρ := by linarith
    exact pos_of_mul_pos_right this hRb.le
  have key : X ^ 2 ≤ (R ^ (1 / α)) ^ (m + 2) * ρ ^ (m + 2) := by
    rw [← mul_pow]
    calc X ^ 2 ≤ X ^ (m + 2) := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ (R ^ (1 / α) * ρ) ^ (m + 2) := pow_le_pow_left₀ (by linarith) hXρ _
  calc |dK m z x| ≤ ((m + 1).factorial : ℝ) * y / ρ ^ (m + 2) := hb
    _ ≤ ((m + 1).factorial : ℝ) * (R ^ (1 / α)) ^ (m + 2) * (y / X ^ 2) := by
      have hX2 : 0 < X ^ 2 := by positivity
      have hρm : 0 < ρ ^ (m + 2) := pow_pos hρ0 _
      rw [mul_div_assoc, mul_assoc]
      gcongr ((m + 1).factorial : ℝ) * ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hρm hX2]
      calc y * X ^ 2 ≤ y * ((R ^ (1 / α)) ^ (m + 2) * ρ ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left key hy0.le
        _ = (R ^ (1 / α)) ^ (m + 2) * y * ρ ^ (m + 2) := by ring

/-- Bound used to reduce `(A.2)` to `k = 1`: `|D_m(z, x)| ≤ (m+1)! (R^{β-1})^m P`. -/
lemma abs_dK_le_poisson (m n : ℕ) (x : ℝ) (z : ℂ) (hz : z.im = yA α (n + 1))
    (hlow : (2 * (1 + |x|)) ^ (1 - 1 / α) ≤ ‖(x : ℂ) - z‖) :
    |dK m z x| ≤ ((m + 1).factorial : ℝ) * ((2 * (1 + |x|)) ^ (1 / α - 1)) ^ m *
      (yA α (n + 1) / ‖(x : ℂ) - z‖ ^ 2) := by
  set y := yA α (n + 1)
  set R := 2 * (1 + |x|)
  set ρ := ‖(x : ℂ) - z‖
  have hy0 : 0 < y := yA_pos n
  have hR0 : 0 < R := by positivity
  have hzim : z.im ≠ 0 := by rw [hz]; exact hy0.ne'
  have hb := abs_dK_le m z hzim x
  rw [hz, abs_of_pos hy0] at hb
  have hRb : 0 < R ^ (1 - 1 / α) := Real.rpow_pos_of_pos hR0 _
  have hρ0 : 0 < ρ := lt_of_lt_of_le hRb hlow
  have hinv : 1 / ρ ≤ R ^ (1 / α - 1) := by
    rw [div_le_iff₀ hρ0]
    have : R ^ (1 / α - 1) * R ^ (1 - 1 / α) = 1 := by
      rw [← Real.rpow_add hR0]; norm_num
    nlinarith [Real.rpow_pos_of_pos hR0 (1 / α - 1)]
  calc |dK m z x| ≤ ((m + 1).factorial : ℝ) * y / ρ ^ (m + 2) := hb
    _ = ((m + 1).factorial : ℝ) * (1 / ρ) ^ m * (y / ρ ^ 2) := by
      rw [one_div_pow, pow_add]
      field_simp
    _ ≤ ((m + 1).factorial : ℝ) * (R ^ (1 / α - 1)) ^ m * (y / ρ ^ 2) := by
      gcongr

lemma poisson_eq_div_norm_sq (n : ℕ) (x : ℝ) :
    yA α (n + 1) / ‖(x : ℂ) - zA α n‖ ^ 2 = poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) := by
  rw [norm_ofReal_sub_sq]; rfl

lemma poisson_eq_div_norm_sq' (n : ℕ) (x : ℝ) :
    yA α (n + 1) / ‖(x : ℂ) - zA' α n‖ ^ 2 =
      poissonKernel (yA α (n + 1)) (x + xA α (n + 1)) := by
  rw [norm_ofReal_sub_sq]
  simp only [zA', poissonKernel, sub_neg_eq_add]

lemma abs_termF_le_summable (hα0 : 0 < α) (hα1 : α < 1) (m n : ℕ) (x : ℝ) :
    |termF α m n x| ≤ 2 * ((m + 1).factorial : ℝ) * ((2 * (1 + |x|)) ^ (1 / α)) ^ (m + 2) *
      (yA α (n + 1) / xA α (n + 1) ^ 2) := by
  have h1 := abs_dK_le_summable hα0 m n x (zA α n) rfl (norm_sub_zA_ge hα0 hα1 n x).2
  have h2 := abs_dK_le_summable hα0 m n x (zA' α n) rfl (norm_sub_zA'_ge hα0 hα1 n x).2
  calc |termF α m n x| ≤ |dK m (zA α n) x| + |dK m (zA' α n) x| := abs_add_le _ _
    _ ≤ _ := by linarith

lemma abs_termF_le_poisson (hα0 : 0 < α) (hα1 : α < 1) (m n : ℕ) (x : ℝ) :
    |termF α m n x| ≤ ((m + 1).factorial : ℝ) * ((2 * (1 + |x|)) ^ (1 / α - 1)) ^ m *
      termF α 0 n x := by
  have h1 := abs_dK_le_poisson m n x (zA α n) rfl (norm_sub_zA_ge hα0 hα1 n x).1
  have h2 := abs_dK_le_poisson m n x (zA' α n) rfl (norm_sub_zA'_ge hα0 hα1 n x).1
  rw [poisson_eq_div_norm_sq] at h1
  rw [poisson_eq_div_norm_sq'] at h2
  rw [termF_zero]
  calc |termF α m n x| ≤ |dK m (zA α n) x| + |dK m (zA' α n) x| := abs_add_le _ _
    _ ≤ _ := by linarith

lemma summable_termF (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) (x : ℝ) :
    Summable (fun n => termF α m n x) :=
  Summable.of_norm_bounded ((summable_yx2 hα0).mul_left
    (2 * ((m + 1).factorial : ℝ) * ((2 * (1 + |x|)) ^ (1 / α)) ^ (m + 2)))
    (fun n => by rw [Real.norm_eq_abs]; exact abs_termF_le_summable hα0 hα1 m n x)

lemma hasDerivAt_serF (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) (x₀ : ℝ) :
    HasDerivAt (serF α m) (serF α (m + 1) x₀) x₀ := by
  set R₀ : ℝ := 2 * (2 + |x₀|)
  set u : ℕ → ℝ := fun n => 2 * ((m + 1 + 1).factorial : ℝ) * (R₀ ^ (1 / α)) ^ (m + 1 + 2) *
    (yA α (n + 1) / xA α (n + 1) ^ 2)
  have hu : Summable u := (summable_yx2 hα0).mul_left _
  have hball : ∀ y ∈ Metric.ball x₀ 1, 2 * (1 + |y|) ≤ R₀ := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub y x₀
    have h1 : |y| ≤ |x₀| + 1 := by linarith
    simp only [R₀]
    linarith
  unfold serF
  refine hasDerivAt_tsum_of_isPreconnected (g' := fun n y => termF α (m + 1) n y) hu
    Metric.isOpen_ball (convex_ball x₀ 1).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_)
    (Metric.mem_ball_self one_pos) (summable_termF hα0 hα1 m x₀) (Metric.mem_ball_self one_pos)
  · exact (hasDerivAt_dK m _ (zA_im_ne n) y).add (hasDerivAt_dK m _ (zA'_im_ne n) y)
  · rw [Real.norm_eq_abs]
    refine (abs_termF_le_summable hα0 hα1 (m + 1) n y).trans ?_
    have hR : 2 * (1 + |y|) ≤ R₀ := hball y hy
    have h0 : 0 ≤ yA α (n + 1) / xA α (n + 1) ^ 2 :=
      div_nonneg (yA_pos n).le (pow_nonneg (xA_pos n).le _)
    simp only [u]
    gcongr

lemma deriv_serF (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) : deriv (serF α m) = serF α (m + 1) :=
  funext fun x => (hasDerivAt_serF hα0 hα1 m x).deriv

lemma iteratedDeriv_serF (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    iteratedDeriv m (serF α 0) = serF α m := by
  induction m with
  | zero => simp
  | succ m ih => rw [iteratedDeriv_succ, ih, deriv_serF hα0 hα1]

lemma contDiff_phaseDensity (hα0 : 0 < α) (hα1 : α < 1) : ContDiff ℝ ∞ (phaseDensity α) := by
  rw [← serF_zero]
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_serF hα0 hα1]
  exact fun x => (hasDerivAt_serF hα0 hα1 m x).differentiableAt

lemma hasDerivAt_phaseA (hα0 : 0 < α) (hα1 : α < 1) (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (phaseA α ℓ) (ℓ * phaseDensity α x) x := by
  have hc : Continuous (phaseDensity α) := (contDiff_phaseDensity hα0 hα1).continuous
  exact ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (ℓ : ℝ)

lemma deriv_phaseA (hα0 : 0 < α) (hα1 : α < 1) (ℓ : ℕ) :
    deriv (phaseA α ℓ) = fun x => (ℓ : ℝ) * phaseDensity α x :=
  funext fun x => (hasDerivAt_phaseA hα0 hα1 ℓ x).deriv

lemma contDiff_phaseA (hα0 : 0 < α) (hα1 : α < 1) (ℓ : ℕ) : ContDiff ℝ ∞ (phaseA α ℓ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_phaseA hα0 hα1 ℓ x).differentiableAt, ?_⟩
  rw [deriv_phaseA hα0 hα1]
  exact contDiff_const.mul (contDiff_phaseDensity hα0 hα1)

end AppA

namespace AppA

variable {α : ℝ}

lemma div_pow_succ_le (y X D c : ℝ) (k : ℕ) (hy : 0 ≤ y) (hX : 1 ≤ X) (hc : 0 < c)
    (hD : X ^ 2 ≤ c * D) : y / D ^ (k + 1) ≤ c ^ (k + 1) * (y / X ^ 2) := by
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have hcD : 1 ≤ c * D := le_trans hX2 hD
  have hD0 : 0 < D := by
    by_contra h
    have h' : D ≤ 0 := not_lt.mp h
    nlinarith
  have h1 : X ^ 2 ≤ (c * D) ^ (k + 1) := le_trans hD (le_self_pow₀ hcD (by omega))
  rw [mul_pow] at h1
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hD0 _) (by positivity)]
  calc y * X ^ 2 ≤ y * (c ^ (k + 1) * D ^ (k + 1)) := mul_le_mul_of_nonneg_left h1 hy
    _ = c ^ (k + 1) * y * D ^ (k + 1) := by ring

/-- `X² ≤ (R^β)² ((x - a)² + y²)` for `a = ±x_n`. -/
lemma sq_le_mul_dist (n : ℕ) (x : ℝ) (z : ℂ)
    (hlow : (2 * (1 + |x|)) ^ (-(1 / α)) * xA α (n + 1) ≤ ‖(x : ℂ) - z‖) :
    xA α (n + 1) ^ 2 ≤ ((2 * (1 + |x|)) ^ (1 / α)) ^ 2 * ((x - z.re) ^ 2 + z.im ^ 2) := by
  set R := 2 * (1 + |x|)
  have hR0 : 0 < R := by positivity
  have hRb : 0 < R ^ (1 / α) := Real.rpow_pos_of_pos hR0 _
  have hXρ : xA α (n + 1) ≤ R ^ (1 / α) * ‖(x : ℂ) - z‖ := by
    have h := mul_le_mul_of_nonneg_left hlow hRb.le
    rwa [← mul_assoc, Real.rpow_neg hR0.le, mul_inv_cancel₀ hRb.ne', one_mul] at h
  rw [← norm_ofReal_sub_sq, ← mul_pow]
  exact pow_le_pow_left₀ (xA_pos n).le hXρ 2

end AppA

namespace AppA

variable {α : ℝ}

/-- Tangent line inequality for the concave function `t ↦ t^α`. -/
lemma tangent_le (hα0 : 0 < α) (hα1 : α ≤ 1) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    t ^ α ≤ s ^ α + α * s ^ (α - 1) * (t - s) := by
  have hu : -1 ≤ t / s - 1 := by
    have : 0 ≤ t / s := div_nonneg ht hs.le
    linarith
  have h := rpow_one_add_le_one_add_mul_self hu hα0.le hα1
  rw [show 1 + (t / s - 1) = t / s by ring, Real.div_rpow ht hs.le] at h
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  rw [div_le_iff₀ hsα] at h
  rw [Real.rpow_sub_one hs.ne']
  calc t ^ α ≤ (1 + α * (t / s - 1)) * s ^ α := h
    _ = s ^ α + α * (s ^ α / s) * (t - s) := by field_simp

lemma poissonKernel_neg (v u : ℝ) : poissonKernel v (-u) = poissonKernel v u := by
  simp [poissonKernel]

lemma phaseDensity_neg (x : ℝ) : phaseDensity α (-x) = phaseDensity α x := by
  unfold phaseDensity
  congr 1
  funext n
  rw [add_comm, show -x + xA α (n + 1) = -(x - xA α (n + 1)) by ring,
    show -x - xA α (n + 1) = -(x + xA α (n + 1)) by ring, poissonKernel_neg, poissonKernel_neg]

lemma phaseDensity_abs (x : ℝ) : phaseDensity α |x| = phaseDensity α x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, phaseDensity_neg]

lemma summable_phaseDensity (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    Summable (fun n : ℕ => poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) +
      poissonKernel (yA α (n + 1)) (x + xA α (n + 1))) := by
  have h := summable_termF hα0 hα1 0 x
  simp only [termF_zero] at h
  exact h

/-- Sum over `n` of `h(dist(n, {N, N+1}))` is at most `2 ∑ h`. -/
lemma tsum_comp_dist_le {h : ℕ → ℝ} (hh : ∀ j, 0 ≤ h j) (hs : Summable h) (N : ℕ) :
    Summable (fun n => h ((N - (n + 1)) + (n - N))) ∧
      ∑' n, h ((N - (n + 1)) + (n - N)) ≤ 2 * ∑' j, h j := by
  set f : ℕ → ℝ := fun n => h ((N - (n + 1)) + (n - N)) with hf
  have hshift : (fun i => f (i + N)) = h := by
    funext i
    simp only [hf]
    congr 1
    omega
  have hsf : Summable f := (summable_nat_add_iff N).mp (by rw [hshift]; exact hs)
  refine ⟨hsf, ?_⟩
  rw [← hsf.sum_add_tsum_nat_add N, hshift]
  have hfin : ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range N, h i := by
    rw [← Finset.sum_range_reflect h N]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hf]
    congr 1
    omega
  rw [hfin]
  have := hs.sum_le_tsum (Finset.range N) (fun i _ => hh i)
  linarith

lemma sum_range_inv_sq_le {a : ℝ} (ha : 0 < a) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), 1 / ((j : ℝ) * a + 1) ^ 2 ≤
      1 + 1 / a - 1 / (a * ((J : ℝ) * a + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have e : 1 / (a * ((J : ℝ) * a + 1)) - 1 / (a * (((J : ℝ) + 1) * a + 1)) =
        1 / (((J : ℝ) * a + 1) * (((J : ℝ) + 1) * a + 1)) := by
      field_simp
      ring
    have le : 1 / (((J : ℝ) + 1) * a + 1) ^ 2 ≤
        1 / (((J : ℝ) * a + 1) * (((J : ℝ) + 1) * a + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    push_cast
    linarith

lemma tsum_inv_sq_le {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => 1 / ((j : ℝ) * a + 1) ^ 2) ∧
      ∑' j : ℕ, 1 / ((j : ℝ) * a + 1) ^ 2 ≤ 1 + 1 / a := by
  have hnn : ∀ j : ℕ, 0 ≤ 1 / ((j : ℝ) * a + 1) ^ 2 := fun j => by positivity
  have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / ((i : ℝ) * a + 1) ^ 2 ≤ 1 + 1 / a := by
    intro n
    rcases n with _ | J
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    · have h1 := sum_range_inv_sq_le ha J
      have h2 : 0 ≤ 1 / (a * ((J : ℝ) * a + 1)) := by positivity
      linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

lemma tsum_inv_dist_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Summable (fun j : ℕ => 1 / (δ ^ 2 * (j : ℝ) ^ 2 + η ^ 2)) ∧
      ∑' j : ℕ, 1 / (δ ^ 2 * (j : ℝ) ^ 2 + η ^ 2) ≤ 2 / η ^ 2 * (1 + η / δ) := by
  have ha : 0 < δ / η := div_pos hδ hη
  obtain ⟨hs, ht⟩ := tsum_inv_sq_le ha
  have hb : ∀ j : ℕ, 1 / (δ ^ 2 * (j : ℝ) ^ 2 + η ^ 2) ≤
      2 / η ^ 2 * (1 / ((j : ℝ) * (δ / η) + 1) ^ 2) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : 2 / η ^ 2 * (1 / ((j : ℝ) * (δ / η) + 1) ^ 2) = 2 / ((j : ℝ) * δ + η) ^ 2 := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((j : ℝ) * δ - η)]
  have hnn : ∀ j : ℕ, 0 ≤ 1 / (δ ^ 2 * (j : ℝ) ^ 2 + η ^ 2) := fun j => by positivity
  have hs2 : Summable (fun j : ℕ => 2 / η ^ 2 * (1 / ((j : ℝ) * (δ / η) + 1) ^ 2)) :=
    hs.mul_left _
  refine ⟨Summable.of_nonneg_of_le hnn hb hs2, ?_⟩
  calc ∑' j : ℕ, 1 / (δ ^ 2 * (j : ℝ) ^ 2 + η ^ 2)
      ≤ ∑' j : ℕ, 2 / η ^ 2 * (1 / ((j : ℝ) * (δ / η) + 1) ^ 2) :=
        (Summable.of_nonneg_of_le hnn hb hs2).tsum_le_tsum hb hs2
    _ = 2 / η ^ 2 * ∑' j : ℕ, 1 / ((j : ℝ) * (δ / η) + 1) ^ 2 := hs.tsum_mul_left _
    _ ≤ 2 / η ^ 2 * (1 + 1 / (δ / η)) := by gcongr
    _ = 2 / η ^ 2 * (1 + η / δ) := by rw [one_div_div]

end AppA

namespace AppA

variable {α : ℝ}

lemma floor_facts (hα0 : 0 < α) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ ⌊x ^ (1 / α)⌋₊ ∧ ((⌊x ^ (1 / α)⌋₊ : ℕ) : ℝ) ≤ x ^ (1 / α) ∧
      ((⌊x ^ (1 / α)⌋₊ : ℕ) : ℝ) ^ α ≤ x ∧ x < ((⌊x ^ (1 / α)⌋₊ : ℝ) + 1) ^ α := by
  set N := ⌊x ^ (1 / α)⌋₊
  have hx0 : 0 < x := by linarith
  have hβα : 1 / α * α = 1 := by field_simp
  have hxβ : 1 ≤ x ^ (1 / α) := Real.one_le_rpow hx (by positivity)
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hxβ)
  have hNle : (N : ℝ) ≤ x ^ (1 / α) := Nat.floor_le (by positivity)
  have hNlt : x ^ (1 / α) < N + 1 := Nat.lt_floor_add_one _
  refine ⟨hN1, hNle, ?_, ?_⟩
  · calc (N : ℝ) ^ α ≤ (x ^ (1 / α)) ^ α := Real.rpow_le_rpow (by positivity) hNle hα0.le
      _ = x := by rw [← Real.rpow_mul hx0.le, hβα, Real.rpow_one]
  · calc x = (x ^ (1 / α)) ^ α := by rw [← Real.rpow_mul hx0.le, hβα, Real.rpow_one]
      _ < ((N : ℝ) + 1) ^ α := Real.rpow_lt_rpow (by positivity) hNlt hα0

/-- For `0 < t ≤ (2x)^β`: `t^{α-1} ≥ (2x)^{1-β}`. -/
lemma rpow_sub_one_ge (hα0 : 0 < α) (hα1 : α < 1) {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (htx : t ≤ (2 * x) ^ (1 / α)) : (2 * x) ^ (1 - 1 / α) ≤ t ^ (α - 1) := by
  calc (2 * x) ^ (1 - 1 / α) = ((2 * x) ^ (1 / α)) ^ (α - 1) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ t ^ (α - 1) := Real.rpow_le_rpow_of_nonpos ht htx (by linarith)

/-- Separation of the points `x_n` near `x`: `|x - x_n| ≥ δ · dist(n, {N, N+1})`,
`δ = α (2x)^{1-β}`, `N = ⌊x^β⌋`. -/
lemma gap_bound (hα0 : 0 < α) (hα1 : α < 1) {x : ℝ} (hx : 1 ≤ x) (n : ℕ)
    (hX : xA α (n + 1) < 2 * x) :
    α * (2 * x) ^ (1 - 1 / α) *
        (((⌊x ^ (1 / α)⌋₊ - (n + 1)) + (n - ⌊x ^ (1 / α)⌋₊) : ℕ) : ℝ) ≤
      |x - xA α (n + 1)| := by
  obtain ⟨hN1, hNle, hNα, hxN1⟩ := floor_facts hα0 hx
  set N := ⌊x ^ (1 / α)⌋₊ with hN
  have hx0 : 0 < x := by linarith
  set a : ℝ := ((n + 1 : ℕ) : ℝ) with ha
  have ha0 : 0 < a := natSucc_pos n
  have hXa : xA α (n + 1) = a ^ α := rfl
  rw [hXa] at hX ⊢
  rcases Nat.lt_or_ge n N with hnN | hnN
  · have hj : (((N - (n + 1)) + (n - N) : ℕ) : ℝ) = (N : ℝ) - a := by
      rw [show (N - (n + 1)) + (n - N) = N - (n + 1) by omega, Nat.cast_sub (by omega)]
    rw [hj]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNx : (N : ℝ) ≤ (2 * x) ^ (1 / α) :=
      hNle.trans (Real.rpow_le_rpow hx0.le (by linarith) (by positivity))
    have hpow := rpow_sub_one_ge hα0 hα1 hx0 hNpos hNx
    have htan := tangent_le hα0 hα1.le hNpos ha0.le
    have haN : a ≤ N := by rw [ha]; exact_mod_cast hnN
    have h1 : α * (2 * x) ^ (1 - 1 / α) * ((N : ℝ) - a) ≤
        α * (N : ℝ) ^ (α - 1) * ((N : ℝ) - a) := by
      gcongr
    calc α * (2 * x) ^ (1 - 1 / α) * ((N : ℝ) - a)
        ≤ α * (N : ℝ) ^ (α - 1) * ((N : ℝ) - a) := h1
      _ ≤ x - a ^ α := by linarith
      _ ≤ |x - a ^ α| := le_abs_self _
  · have hj : (((N - (n + 1)) + (n - N) : ℕ) : ℝ) = a - ((N : ℝ) + 1) := by
      rw [show (N - (n + 1)) + (n - N) = n - N by omega, Nat.cast_sub hnN, ha]
      push_cast
      ring
    rw [hj]
    have ha2x : a ≤ (2 * x) ^ (1 / α) := by
      calc a = (a ^ α) ^ (1 / α) := by
            rw [← Real.rpow_mul ha0.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
        _ ≤ (2 * x) ^ (1 / α) := Real.rpow_le_rpow (by positivity) hX.le (by positivity)
    have hpow := rpow_sub_one_ge hα0 hα1 hx0 ha0 ha2x
    have htan := tangent_le hα0 hα1.le ha0 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    have haN : (N : ℝ) + 1 ≤ a := by
      rw [ha]
      exact_mod_cast (by omega : N + 1 ≤ n + 1)
    have h1 : α * (2 * x) ^ (1 - 1 / α) * (a - ((N : ℝ) + 1)) ≤
        α * a ^ (α - 1) * (a - ((N : ℝ) + 1)) := by
      gcongr
    calc α * (2 * x) ^ (1 - 1 / α) * (a - ((N : ℝ) + 1))
        ≤ α * a ^ (α - 1) * (a - ((N : ℝ) + 1)) := h1
      _ ≤ a ^ α - x := by linarith
      _ ≤ |x - a ^ α| := by rw [abs_sub_comm]; exact le_abs_self _

lemma yA_mid (hα0 : 0 < α) (hα : α ≤ 1 / 2) {x : ℝ} (hx : 0 < x) (n : ℕ)
    (h1 : x / 2 < xA α (n + 1)) (h2 : xA α (n + 1) < 2 * x) :
    (2 * x) ^ (1 - 1 / α) ≤ yA α (n + 1) ∧ yA α (n + 1) ≤ (x / 2) ^ (1 - 1 / α) := by
  rw [yA_eq_rpow hα0 hα n]
  have hβ : 1 - 1 / α ≤ 0 := by
    have : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
    linarith
  exact ⟨Real.rpow_le_rpow_of_nonpos (xA_pos n) h2.le hβ,
    Real.rpow_le_rpow_of_nonpos (by positivity) h1.le hβ⟩

/-- Core of the upper bound in (A.3): splitting into `x_n ≤ x/2`, `x_n ≥ 2x` and the middle
range, where `η ≤ y_n ≤ Y`. -/
lemma phaseDensity_le_core (hα0 : 0 < α) (hα1 : α < 1) {x : ℝ} (hx : 1 ≤ x) {η Y : ℝ}
    (hη : 0 < η) (hY : 0 ≤ Y)
    (hmid : ∀ n, x / 2 < xA α (n + 1) → xA α (n + 1) < 2 * x →
      η ≤ yA α (n + 1) ∧ yA α (n + 1) ≤ Y) :
    phaseDensity α x ≤ 5 * (∑' n, yA α (n + 1) / xA α (n + 1) ^ 2) +
      2 * (Y * (2 / η ^ 2 * (1 + η / (α * (2 * x) ^ (1 - 1 / α))))) := by
  set N := ⌊x ^ (1 / α)⌋₊ with hN
  set δ := α * (2 * x) ^ (1 - 1 / α) with hδ
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := by positivity
  obtain ⟨hs1, ht1⟩ := tsum_inv_dist_le hδ0 hη
  set h : ℕ → ℝ := fun j => Y * (1 / (δ ^ 2 * (j : ℝ) ^ 2 + η ^ 2)) with hh
  have hhnn : ∀ j, 0 ≤ h j := fun j => by positivity
  have hhs : Summable h := hs1.mul_left Y
  have hht : ∑' j, h j ≤ Y * (2 / η ^ 2 * (1 + η / δ)) := by
    rw [hs1.tsum_mul_left Y]
    exact mul_le_mul_of_nonneg_left ht1 hY
  obtain ⟨hms, hmt⟩ := tsum_comp_dist_le hhnn hhs N
  have hB := summable_yx2 hα0 (α := α)
  have hpt : ∀ n : ℕ, poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) +
      poissonKernel (yA α (n + 1)) (x + xA α (n + 1)) ≤
      5 * (yA α (n + 1) / xA α (n + 1) ^ 2) + h ((N - (n + 1)) + (n - N)) := by
    intro n
    set X := xA α (n + 1) with hXdef
    set y := yA α (n + 1) with hydef
    have hX0 : 0 < X := xA_pos n
    have hy0 : 0 < y := yA_pos n
    have hX2 : 0 < X ^ 2 := by positivity
    have hyX : 0 ≤ y / X ^ 2 := by positivity
    have hplus : poissonKernel y (x + X) ≤ y / X ^ 2 := by
      unfold poissonKernel
      apply div_le_div_of_nonneg_left hy0.le hX2
      nlinarith
    have hmidnn : 0 ≤ h ((N - (n + 1)) + (n - N)) := hhnn _
    have hminus : poissonKernel y (x - X) ≤ 4 * (y / X ^ 2) + h ((N - (n + 1)) + (n - N)) := by
      by_cases hc1 : X ≤ x / 2
      · have : poissonKernel y (x - X) ≤ y / X ^ 2 := by
          unfold poissonKernel
          apply div_le_div_of_nonneg_left hy0.le hX2
          nlinarith
        linarith
      · by_cases hc2 : 2 * x ≤ X
        · have h4 : X ^ 2 / 4 ≤ (x - X) ^ 2 + y ^ 2 := by nlinarith
          have : poissonKernel y (x - X) ≤ 4 * (y / X ^ 2) := by
            unfold poissonKernel
            calc y / ((x - X) ^ 2 + y ^ 2) ≤ y / (X ^ 2 / 4) :=
                  div_le_div_of_nonneg_left hy0.le (by positivity) h4
              _ = 4 * (y / X ^ 2) := by field_simp
          linarith
        · have hc1' : x / 2 < X := not_le.mp hc1
          have hc2' : X < 2 * x := not_le.mp hc2
          obtain ⟨hηy, hyY⟩ := hmid n hc1' hc2'
          have hgap := gap_bound hα0 hα1 hx n hc2'
          have hj0 : 0 ≤ δ * (((N - (n + 1)) + (n - N) : ℕ) : ℝ) := by positivity
          have : poissonKernel y (x - X) ≤ h ((N - (n + 1)) + (n - N)) := by
            simp only [hh]
            unfold poissonKernel
            rw [mul_one_div]
            apply div_le_div₀ hY hyY (by positivity)
            have e1 : δ ^ 2 * ((((N - (n + 1)) + (n - N) : ℕ) : ℝ)) ^ 2 ≤ (x - X) ^ 2 := by
              rw [← mul_pow, ← sq_abs (x - X)]
              exact pow_le_pow_left₀ hj0 hgap 2
            have e2 : η ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hη.le hηy 2
            linarith
          linarith
    linarith
  have hsum5 : Summable (fun n => 5 * (yA α (n + 1) / xA α (n + 1) ^ 2)) := hB.mul_left 5
  calc phaseDensity α x
      ≤ ∑' n, (5 * (yA α (n + 1) / xA α (n + 1) ^ 2) + h ((N - (n + 1)) + (n - N))) :=
        Summable.tsum_le_tsum hpt (summable_phaseDensity hα0 hα1 x) (hsum5.add hms)
    _ = 5 * (∑' n, yA α (n + 1) / xA α (n + 1) ^ 2) + ∑' n, h ((N - (n + 1)) + (n - N)) := by
        rw [Summable.tsum_add hsum5 hms, hB.tsum_mul_left]
    _ ≤ _ := by linarith

end AppA

namespace AppA

variable {α : ℝ}

lemma one_div_sub_one_pos (hα0 : 0 < α) (hα1 : α < 1) : 0 < 1 / α - 1 := by
  rw [sub_pos, lt_div_iff₀ hα0]
  linarith

lemma tsum_yx2_nonneg : 0 ≤ ∑' n, yA α (n + 1) / xA α (n + 1) ^ 2 :=
  tsum_nonneg (fun n => div_nonneg (yA_pos n).le (pow_nonneg (xA_pos n).le 2))

/-- Upper bound in (A.3) for `x ≥ 1`. -/
lemma phaseDensity_le_large (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C, 0 ≤ C ∧ ∀ x, 1 ≤ x → phaseDensity α x ≤ C * (1 + x) ^ (1 / α - 1) := by
  set B := ∑' n, yA α (n + 1) / xA α (n + 1) ^ 2 with hBdef
  have hB0 : 0 ≤ B := tsum_yx2_nonneg
  have hβ1 := one_div_sub_one_pos hα0 hα1
  have hu : ∀ x : ℝ, 1 ≤ x → (2 * x) ^ (1 - 1 / α) = ((2 * x) ^ (1 / α - 1))⁻¹ := by
    intro x hx
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    ring
  have hu2 : ∀ x : ℝ, 1 ≤ x →
      (2 * x) ^ (1 / α - 1) ≤ 2 ^ (1 / α - 1) * (1 + x) ^ (1 / α - 1) := by
    intro x hx
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ1.le
  have hone : ∀ x : ℝ, 0 ≤ x → 1 ≤ (1 + x) ^ (1 / α - 1) :=
    fun x hx => Real.one_le_rpow (by linarith) hβ1.le
  have h5B : ∀ x : ℝ, 0 ≤ x → 5 * B ≤ 5 * B * (1 + x) ^ (1 / α - 1) := by
    intro x hx
    have := hone x hx
    nlinarith
  by_cases hα : α ≤ 1 / 2
  · refine ⟨5 * B + 2 * (4 ^ (1 / α - 1) * 2 * (1 + 1 / α) * 2 ^ (1 / α - 1)), by positivity,
      fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    set μ := (2 * x) ^ (1 - 1 / α) with hμdef
    have hμ : 0 < μ := by positivity
    have hY : (x / 2) ^ (1 - 1 / α) = 4 ^ (1 / α - 1) * μ := by
      rw [show x / 2 = 4⁻¹ * (2 * x) by ring, Real.mul_rpow (by norm_num) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 2
      ring
    have hcore := phaseDensity_le_core hα0 hα1 hx hμ
      (by positivity : (0 : ℝ) ≤ (x / 2) ^ (1 - 1 / α))
      (fun n h1 h2 => yA_mid hα0 hα hx0 n h1 h2)
    rw [hY] at hcore
    have e : 4 ^ (1 / α - 1) * μ * (2 / μ ^ 2 * (1 + μ / (α * μ))) =
        4 ^ (1 / α - 1) * 2 * (1 + 1 / α) * μ⁻¹ := by
      field_simp
    rw [e, hμdef, hu x hx, inv_inv] at hcore
    calc phaseDensity α x
        ≤ 5 * B + 2 * (4 ^ (1 / α - 1) * 2 * (1 + 1 / α) * (2 * x) ^ (1 / α - 1)) := hcore
      _ ≤ 5 * B * (1 + x) ^ (1 / α - 1) + 2 * (4 ^ (1 / α - 1) * 2 * (1 + 1 / α) *
            (2 ^ (1 / α - 1) * (1 + x) ^ (1 / α - 1))) := by
        have hK : 0 ≤ 4 ^ (1 / α - 1) * 2 * (1 + 1 / α) := by positivity
        have := mul_le_mul_of_nonneg_left (hu2 x hx) hK
        linarith [h5B x hx0.le]
      _ = _ := by ring
  · refine ⟨5 * B + 2 * (2 * (1 + 2 ^ (1 / α - 1) / α)), by positivity, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hcore := phaseDensity_le_core hα0 hα1 hx one_pos zero_le_one
      (fun n _ _ => by unfold yA; rw [ite_eq_right hα]; exact ⟨le_rfl, le_rfl⟩)
    rw [hu x hx] at hcore
    have e : (1 : ℝ) * (2 / 1 ^ 2 * (1 + 1 / (α * ((2 * x) ^ (1 / α - 1))⁻¹))) =
        2 * (1 + (2 * x) ^ (1 / α - 1) / α) := by
      field_simp
    rw [e] at hcore
    calc phaseDensity α x ≤ 5 * B + 2 * (2 * (1 + (2 * x) ^ (1 / α - 1) / α)) := hcore
      _ ≤ 5 * B * (1 + x) ^ (1 / α - 1) + 2 * (2 * ((1 + x) ^ (1 / α - 1) +
            2 ^ (1 / α - 1) * (1 + x) ^ (1 / α - 1) / α)) := by
        have h1 := hone x hx0.le
        have h2 : (2 * x) ^ (1 / α - 1) / α ≤ 2 ^ (1 / α - 1) * (1 + x) ^ (1 / α - 1) / α :=
          div_le_div_of_nonneg_right (hu2 x hx) hα0.le
        linarith [h5B x hx0.le]
      _ = _ := by ring

/-- Crude bound on `|x| ≤ 1`. -/
lemma phaseDensity_le_small (hα0 : 0 < α) (hα1 : α < 1) {x : ℝ} (hx : |x| ≤ 1) :
    phaseDensity α x ≤ 2 * (4 ^ (1 / α)) ^ 2 * (∑' n, yA α (n + 1) / xA α (n + 1) ^ 2) := by
  rw [← serF_zero]
  unfold serF
  have hR : 2 * (1 + |x|) ≤ 4 := by linarith
  have hb : ∀ n, termF α 0 n x ≤
      2 * (4 ^ (1 / α)) ^ 2 * (yA α (n + 1) / xA α (n + 1) ^ 2) := by
    intro n
    have h := abs_termF_le_summable hα0 hα1 0 n x
    have h' : ((2 * (1 + |x|)) ^ (1 / α)) ^ 2 ≤ (4 ^ (1 / α)) ^ 2 := by
      have h0 : 0 ≤ (2 * (1 + |x|)) ^ (1 / α) := by positivity
      have h1 : (2 * (1 + |x|)) ^ (1 / α) ≤ 4 ^ (1 / α) :=
        Real.rpow_le_rpow (by positivity) hR (by positivity)
      exact pow_le_pow_left₀ h0 h1 2
    have hyx : 0 ≤ yA α (n + 1) / xA α (n + 1) ^ 2 :=
      div_nonneg (yA_pos n).le (pow_nonneg (xA_pos n).le 2)
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, mul_one] at h
    calc termF α 0 n x ≤ |termF α 0 n x| := le_abs_self _
      _ ≤ 2 * ((2 * (1 + |x|)) ^ (1 / α)) ^ 2 * (yA α (n + 1) / xA α (n + 1) ^ 2) := h
      _ ≤ _ := by gcongr
  calc ∑' n, termF α 0 n x
      ≤ ∑' n, 2 * (4 ^ (1 / α)) ^ 2 * (yA α (n + 1) / xA α (n + 1) ^ 2) :=
        Summable.tsum_le_tsum hb (summable_termF hα0 hα1 0 x)
          ((summable_yx2 hα0).mul_left _)
    _ = _ := (summable_yx2 hα0).tsum_mul_left _

/-- Upper bound in (A.3): `S(x) ≤ C (1+|x|)^{β-1}`. -/
lemma phaseDensity_upper (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C, 0 < C ∧ ∀ x, phaseDensity α x ≤ C * (1 + |x|) ^ (1 / α - 1) := by
  obtain ⟨C₁, hC₁, hlarge⟩ := phaseDensity_le_large hα0 hα1
  set C₂ := 2 * (4 ^ (1 / α)) ^ 2 * (∑' n, yA α (n + 1) / xA α (n + 1) ^ 2) with hC₂def
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by positivity) tsum_yx2_nonneg
  refine ⟨C₁ + C₂ + 1, by positivity, fun x => ?_⟩
  have hβ1 := one_div_sub_one_pos hα0 hα1
  have hone : 1 ≤ (1 + |x|) ^ (1 / α - 1) :=
    Real.one_le_rpow (by linarith [abs_nonneg x]) hβ1.le
  have hpos : 0 < (1 + |x|) ^ (1 / α - 1) := by positivity
  rcases le_or_gt |x| 1 with hx | hx
  · have := phaseDensity_le_small hα0 hα1 hx
    nlinarith [mul_le_mul_of_nonneg_left hone hC₂, mul_nonneg hC₁ hpos.le]
  · have h := hlarge |x| hx.le
    rw [phaseDensity_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left hone hC₂, mul_nonneg hC₂ hpos.le]

end AppA

namespace AppA

variable {α : ℝ}

lemma phaseDensity_ge_sum (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) (s : Finset ℕ) :
    ∑ n ∈ s, poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) ≤ phaseDensity α x := by
  have hs := summable_phaseDensity hα0 hα1 x
  calc ∑ n ∈ s, poissonKernel (yA α (n + 1)) (x - xA α (n + 1))
      ≤ ∑ n ∈ s, (poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) +
          poissonKernel (yA α (n + 1)) (x + xA α (n + 1))) :=
        Finset.sum_le_sum (fun n _ =>
          le_add_of_nonneg_right (poissonKernel_nonneg (yA_pos n).le _))
    _ ≤ phaseDensity α x := hs.sum_le_tsum s (fun n _ =>
          add_nonneg (poissonKernel_nonneg (yA_pos n).le _)
            (poissonKernel_nonneg (yA_pos n).le _))

lemma phaseDensity_ge_term (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) (n : ℕ) :
    poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) ≤ phaseDensity α x := by
  have h := phaseDensity_ge_sum hα0 hα1 x {n}
  rwa [Finset.sum_singleton] at h

lemma floor_ge_half {t : ℝ} (ht : 1 ≤ t) : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using ht)
  have h2 := Nat.lt_floor_add_one t
  rcases le_or_gt t 2 with h | h <;> linarith

/-- Lower bound in (A.3) for `0 < α ≤ 1/2`, `x ≥ 1`: the zero `z_N` with `x_N ≤ x < x_{N+1}`
alone gives `S(x) ≥ 1/(2 y_N)`. -/
lemma phaseDensity_ge_large_le_half (hα0 : 0 < α) (hα1 : α < 1) (hα : α ≤ 1 / 2) {x : ℝ}
    (hx : 1 ≤ x) : (1 + x) ^ (1 / α - 1) / (2 * 4 ^ (1 / α - 1)) ≤ phaseDensity α x := by
  obtain ⟨hN1, -, hNα, hxN1⟩ := floor_facts hα0 hx
  set N := ⌊x ^ (1 / α)⌋₊ with hN
  have hx0 : 0 < x := by linarith
  have hβ1 := one_div_sub_one_pos hα0 hα1
  have hterm := phaseDensity_ge_term hα0 hα1 x (N - 1)
  have hyX := yA_eq_rpow hα0 hα (N - 1)
  have hN' : N - 1 + 1 = N := Nat.sub_add_cancel hN1
  rw [hN'] at hterm hyX
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hX : xA α N = (N : ℝ) ^ α := rfl
  have hy : yA α N = (N : ℝ) ^ (α - 1) := by
    unfold yA
    rw [ite_eq_left hα]
  set X := xA α N with hXdef
  set y := yA α N with hydef
  have hX0 : 0 < X := by rw [hX]; positivity
  have hy0 : 0 < y := by rw [hy]; positivity
  have htan := tangent_le hα0 hα1.le hNpos (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
  have h1 : 0 ≤ x - X := by rw [hX]; linarith
  have h2 : x - X ≤ y := by
    rw [hX, hy]
    have hp := Real.rpow_pos_of_pos hNpos (α - 1)
    have : α * (N : ℝ) ^ (α - 1) ≤ (N : ℝ) ^ (α - 1) := by nlinarith
    have e : α * (N : ℝ) ^ (α - 1) * ((N : ℝ) + 1 - N) = α * (N : ℝ) ^ (α - 1) := by ring
    linarith
  have hT : 1 / (2 * y) ≤ poissonKernel y (x - X) := by
    unfold poissonKernel
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (x - X) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1 h2 2
    nlinarith
  -- `1/y = X^{β-1}` and `X ≥ x/2`
  have hinv : 1 / y = X ^ (1 / α - 1) := by
    rw [hyX, show (1 : ℝ) - 1 / α = -(1 / α - 1) by ring, Real.rpow_neg hX0.le, one_div, inv_inv]
  have hXx : x / 2 ≤ X := by
    have h2α : (2 : ℝ) ^ α ≤ 2 := by
      calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
        _ = 2 := Real.rpow_one 2
    have hN2 : (N : ℝ) + 1 ≤ 2 * N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      linarith
    have : ((N : ℝ) + 1) ^ α ≤ 2 * X := by
      calc ((N : ℝ) + 1) ^ α ≤ (2 * (N : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hN2 hα0.le
        _ = 2 ^ α * (N : ℝ) ^ α := Real.mul_rpow (by norm_num) hNpos.le
        _ ≤ 2 * (N : ℝ) ^ α := by gcongr
        _ = 2 * X := by rw [hX]
    linarith
  have hXβ : ((1 + x) / 4) ^ (1 / α - 1) ≤ X ^ (1 / α - 1) :=
    Real.rpow_le_rpow (by positivity) (by linarith) hβ1.le
  rw [Real.div_rpow (by positivity) (by norm_num)] at hXβ
  have h4 : 0 < (4 : ℝ) ^ (1 / α - 1) := by positivity
  calc (1 + x) ^ (1 / α - 1) / (2 * 4 ^ (1 / α - 1))
      = (1 + x) ^ (1 / α - 1) / 4 ^ (1 / α - 1) / 2 := by field_simp
    _ ≤ X ^ (1 / α - 1) / 2 := by gcongr
    _ = 1 / (2 * y) := by rw [← hinv]; field_simp
    _ ≤ poissonKernel y (x - X) := hT
    _ ≤ phaseDensity α x := hterm

/-- Lower bound in (A.3) for `1/2 < α < 1`, `x ≥ 2`: about `N^{1-α}` zeros lie within distance
`1` to the left of `x`. -/
lemma phaseDensity_ge_large_gt_half (hα0 : 0 < α) (hα1 : α < 1) (hα : ¬ α ≤ 1 / 2) {x : ℝ}
    (hx : 2 ≤ x) :
    (1 + x) ^ (1 / α - 1) / (4 * 4 ^ (1 - α) * 2 ^ (1 / α - 1)) ≤ phaseDensity α x := by
  obtain ⟨hN1, hNle, hNα, hxN1⟩ := floor_facts hα0 (by linarith : (1 : ℝ) ≤ x)
  set N := ⌊x ^ (1 / α)⌋₊ with hN
  have hx0 : 0 < x := by linarith
  have hβ1 := one_div_sub_one_pos hα0 hα1
  have hNlt : x ^ (1 / α) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxβ2 : (2 : ℝ) ≤ x ^ (1 / α) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ (1 / α) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [le_div_iff₀ hα0]; linarith)
      _ ≤ x ^ (1 / α) := Real.rpow_le_rpow (by norm_num) hx (by positivity)
  have hN2' : 2 ≤ N := Nat.le_floor (by exact_mod_cast hxβ2)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
  set P : ℝ := (N : ℝ) / 2 with hP
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  set K := ⌊P ^ (1 - α)⌋₊ with hK
  have hPα1 : 1 ≤ P ^ (1 - α) := Real.one_le_rpow hP1 (by linarith)
  have hKle : (K : ℝ) ≤ P ^ (1 - α) := Nat.floor_le (by positivity)
  have hKhalf : P ^ (1 - α) / 2 ≤ K := floor_ge_half hPα1
  have hPP : P ^ (1 - α) ≤ P := by
    calc P ^ (1 - α) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      _ = P := Real.rpow_one P
  have hKN : 2 * K ≤ N := by
    have : (2 : ℝ) * K ≤ N := by rw [hP] at hPP; linarith
    exact_mod_cast this
  have hterm : ∀ n ∈ Finset.Ico (N - K) N,
      (1 : ℝ) / 2 ≤ poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hy1 : yA α (n + 1) = 1 := by
      unfold yA
      rw [ite_eq_right hα]
    rw [hy1]
    set a : ℝ := ((n + 1 : ℕ) : ℝ) with ha
    have ha0 : 0 < a := natSucc_pos n
    have haN : a ≤ N := by rw [ha]; exact_mod_cast hn.2
    have haP : P ≤ a := by
      have : (N : ℝ) ≤ 2 * a := by rw [ha]; exact_mod_cast (by omega : N ≤ 2 * (n + 1))
      rw [hP]
      linarith
    have hNa : (N : ℝ) + 1 - a ≤ K := by
      have : (N : ℝ) + 1 ≤ a + K := by rw [ha]; exact_mod_cast (by omega : N + 1 ≤ n + 1 + K)
      linarith
    have hXa : xA α (n + 1) = a ^ α := rfl
    rw [hXa]
    have hlo : a ^ α ≤ x := le_trans (Real.rpow_le_rpow ha0.le haN hα0.le) hNα
    have htan := tangent_le hα0 hα1.le ha0 (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    have hapow : a ^ (α - 1) ≤ P ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hP0 haP (by linarith)
    have hPprod : P ^ (α - 1) * P ^ (1 - α) = 1 := by
      rw [← Real.rpow_add hP0]
      norm_num
    have hup : x - a ^ α ≤ 1 := by
      have hNa0 : 0 ≤ (N : ℝ) + 1 - a := by linarith
      have h1 : α * a ^ (α - 1) * ((N : ℝ) + 1 - a) ≤ α * (P ^ (α - 1) * P ^ (1 - α)) := by
        calc α * a ^ (α - 1) * ((N : ℝ) + 1 - a) ≤ α * P ^ (α - 1) * ((N : ℝ) + 1 - a) := by
              gcongr
          _ ≤ α * P ^ (α - 1) * P ^ (1 - α) := by
              gcongr
              linarith
          _ = α * (P ^ (α - 1) * P ^ (1 - α)) := by ring
      rw [hPprod, mul_one] at h1
      linarith
    unfold poissonKernel
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (x - a ^ α) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsum := phaseDensity_ge_sum hα0 hα1 x (Finset.Ico (N - K) N)
  have hcard : (Finset.Ico (N - K) N).card = K := by
    rw [Nat.card_Ico]
    omega
  have hlow : (K : ℝ) / 2 ≤
      ∑ n ∈ Finset.Ico (N - K) N, poissonKernel (yA α (n + 1)) (x - xA α (n + 1)) := by
    have := Finset.card_nsmul_le_sum (Finset.Ico (N - K) N) _ ((1 : ℝ) / 2) hterm
    rw [hcard, nsmul_eq_mul] at this
    linarith
  have hPx : x ^ (1 / α) / 4 ≤ P := by
    rw [hP]
    have : (1 : ℝ) ≤ N := by linarith
    linarith
  have h1 : (x ^ (1 / α) / 4) ^ (1 - α) ≤ P ^ (1 - α) :=
    Real.rpow_le_rpow (by positivity) hPx (by linarith)
  have h2 : (x ^ (1 / α) / 4) ^ (1 - α) = x ^ (1 / α - 1) / 4 ^ (1 - α) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hx0.le]
    congr 2
    field_simp
  have h3 : (1 + x) ^ (1 / α - 1) / 2 ^ (1 / α - 1) ≤ x ^ (1 / α - 1) := by
    rw [← Real.div_rpow (by positivity) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ1.le
  have hc : 0 < (4 : ℝ) * 4 ^ (1 - α) := by positivity
  have h4 : 0 < (4 : ℝ) ^ (1 - α) := by positivity
  calc (1 + x) ^ (1 / α - 1) / (4 * 4 ^ (1 - α) * 2 ^ (1 / α - 1))
      = ((1 + x) ^ (1 / α - 1) / 2 ^ (1 / α - 1)) / (4 * 4 ^ (1 - α)) := by
        field_simp
    _ ≤ x ^ (1 / α - 1) / (4 * 4 ^ (1 - α)) := by gcongr
    _ = (x ^ (1 / α - 1) / 4 ^ (1 - α)) / 4 := by field_simp
    _ ≤ P ^ (1 - α) / 4 := by rw [← h2]; gcongr
    _ ≤ (K : ℝ) / 2 := by linarith
    _ ≤ _ := hlow
    _ ≤ phaseDensity α x := hsum

/-- Lower bound in (A.3): `S(x) ≥ c (1+|x|)^{β-1}`. -/
lemma phaseDensity_lower (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c, 0 < c ∧ ∀ x, c * (1 + |x|) ^ (1 / α - 1) ≤ phaseDensity α x := by
  have hβ1 := one_div_sub_one_pos hα0 hα1
  obtain ⟨c₁, hc₁, hlarge⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ x : ℝ, 2 ≤ x → c₁ * (1 + x) ^ (1 / α - 1) ≤ phaseDensity α x := by
    by_cases hα : α ≤ 1 / 2
    · refine ⟨1 / (2 * 4 ^ (1 / α - 1)), by positivity, fun x hx => ?_⟩
      have := phaseDensity_ge_large_le_half hα0 hα1 hα (by linarith : (1 : ℝ) ≤ x)
      calc 1 / (2 * 4 ^ (1 / α - 1)) * (1 + x) ^ (1 / α - 1)
          = (1 + x) ^ (1 / α - 1) / (2 * 4 ^ (1 / α - 1)) := by ring
        _ ≤ _ := this
    · refine ⟨1 / (4 * 4 ^ (1 - α) * 2 ^ (1 / α - 1)), by positivity, fun x hx => ?_⟩
      have := phaseDensity_ge_large_gt_half hα0 hα1 hα hx
      calc 1 / (4 * 4 ^ (1 - α) * 2 ^ (1 / α - 1)) * (1 + x) ^ (1 / α - 1)
          = (1 + x) ^ (1 / α - 1) / (4 * 4 ^ (1 - α) * 2 ^ (1 / α - 1)) := by ring
        _ ≤ _ := this
  set c₂ : ℝ := 1 / (10 * 3 ^ (1 / α - 1)) with hc₂
  refine ⟨min c₁ c₂, lt_min hc₁ (by positivity), fun x => ?_⟩
  have hpos : 0 ≤ (1 + |x|) ^ (1 / α - 1) := by positivity
  rcases le_or_gt |x| 2 with hx | hx
  · have hterm := phaseDensity_ge_term hα0 hα1 x 0
    have hy : yA α (0 + 1) = 1 := by
      unfold yA
      split_ifs <;> simp
    have hX : xA α (0 + 1) = 1 := by simp [xA]
    rw [hy, hX] at hterm
    have h10 : 1 / 10 ≤ poissonKernel 1 (x - 1) := by
      unfold poissonKernel
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h3 : |x - 1| ≤ 3 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le x, le_abs_self x]
      have h9 : (x - 1) ^ 2 ≤ 9 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (x - 1)]
      nlinarith
    have hr : (1 + |x|) ^ (1 / α - 1) ≤ 3 ^ (1 / α - 1) :=
      Real.rpow_le_rpow (by positivity) (by linarith) hβ1.le
    calc min c₁ c₂ * (1 + |x|) ^ (1 / α - 1) ≤ c₂ * (1 + |x|) ^ (1 / α - 1) := by
          gcongr
          exact min_le_right _ _
      _ ≤ c₂ * 3 ^ (1 / α - 1) := by gcongr
      _ = 1 / 10 := by rw [hc₂]; field_simp
      _ ≤ _ := h10.trans hterm
  · have h := hlarge |x| hx.le
    rw [phaseDensity_abs] at h
    calc min c₁ c₂ * (1 + |x|) ^ (1 / α - 1) ≤ c₁ * (1 + |x|) ^ (1 / α - 1) := by
          gcongr
          exact min_le_left _ _
      _ ≤ _ := h

end AppA

namespace AppA

variable {α : ℝ}

lemma iteratedDeriv_const_mul_serF (hα0 : 0 < α) (hα1 : α < 1) (c : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => c * serF α 0 x) = fun x => c * serF α j x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact ((hasDerivAt_serF hα0 hα1 j x).const_mul c).deriv

lemma iteratedDeriv_phaseA (hα0 : 0 < α) (hα1 : α < 1) (ℓ m : ℕ) :
    iteratedDeriv (m + 1) (phaseA α ℓ) = fun x => (ℓ : ℝ) * serF α m x := by
  rw [iteratedDeriv_succ', deriv_phaseA hα0 hα1, ← serF_zero,
    iteratedDeriv_const_mul_serF hα0 hα1]

lemma abs_serF_le (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) (x : ℝ) :
    |serF α m x| ≤
      ((m + 1).factorial : ℝ) * ((2 * (1 + |x|)) ^ (1 / α - 1)) ^ m * phaseDensity α x := by
  set K := ((m + 1).factorial : ℝ) * ((2 * (1 + |x|)) ^ (1 / α - 1)) ^ m
  have hs0 := summable_termF hα0 hα1 0 x
  have h := tsum_of_norm_bounded (hs0.mul_left K).hasSum
    (fun n => by rw [Real.norm_eq_abs]; exact abs_termF_le_poisson hα0 hα1 m n x)
  rw [Real.norm_eq_abs, hs0.tsum_mul_left] at h
  rw [← serF_zero]
  exact h

end AppA

/-- **Proposition A.1**, Blaschke condition (5.12): `∑ Im z_n/|z_n|² < ∞` (the two zeros of index
`n` have the same modulus). -/
theorem proposition_A_1_blaschke {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Summable (fun n : ℕ => yA α (n + 1) / (xA α (n + 1) ^ 2 + yA α (n + 1) ^ 2)) := by
  refine ((AppA.summable_phaseDensity hα0 hα1 0).mul_left (1 / 2)).congr (fun n => ?_)
  simp only [poissonKernel, zero_sub, zero_add, neg_sq]
  ring

/-- The series defining `S` converges and `S` is `C^∞`, with `(φ_{α,ℓ})' = ℓ S` (A.9). -/
theorem proposition_A_1_smooth {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ℓ : ℕ) :
    ContDiff ℝ ∞ (phaseDensity α) ∧ ContDiff ℝ ∞ (phaseA α ℓ) ∧
      ∀ x, deriv (phaseA α ℓ) x = ℓ * phaseDensity α x := by
  exact ⟨AppA.contDiff_phaseDensity hα0 hα1, AppA.contDiff_phaseA hα0 hα1 ℓ,
    fun x => (AppA.hasDerivAt_phaseA hα0 hα1 ℓ x).deriv⟩

/-- **Proposition A.1**, (A.2): `|φ_{α,ℓ}^{(k)}(x)| ≲_k ℓ (1+|x|)^{k(β-1)}`, `β = 1/α`, `k ≥ 1`. -/
theorem proposition_A_1_A2 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ ℓ : ℕ, ∀ x : ℝ,
      |iteratedDeriv k (phaseA α ℓ) x| ≤ C * ℓ * (1 + |x|) ^ ((k : ℝ) * (1 / α - 1)) := by
  obtain ⟨C, -, hup⟩ := AppA.phaseDensity_upper hα0 hα1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine ⟨((m + 1).factorial : ℝ) * (2 ^ (1 / α - 1)) ^ m * C, fun ℓ x => ?_⟩
  rw [AppA.iteratedDeriv_phaseA hα0 hα1 ℓ m, abs_mul, Nat.abs_cast]
  have hb := AppA.abs_serF_le hα0 hα1 m x
  have hS := hup x
  set r := (1 + |x|) ^ (1 / α - 1) with hr
  have hr0 : 0 ≤ r := by positivity
  have hR : (2 * (1 + |x|)) ^ (1 / α - 1) = 2 ^ (1 / α - 1) * r :=
    Real.mul_rpow (by norm_num) (by positivity)
  rw [hR, mul_pow] at hb
  have hpow : (1 + |x|) ^ (((m + 1 : ℕ) : ℝ) * (1 / α - 1)) = r ^ (m + 1) := by
    rw [mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  rw [hpow]
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hK : 0 ≤ ((m + 1).factorial : ℝ) * ((2 ^ (1 / α - 1)) ^ m * r ^ m) := by positivity
  calc (ℓ : ℝ) * |AppA.serF α m x|
      ≤ ℓ * (((m + 1).factorial : ℝ) * ((2 ^ (1 / α - 1)) ^ m * r ^ m) * phaseDensity α x) :=
        mul_le_mul_of_nonneg_left hb hℓ
    _ ≤ ℓ * (((m + 1).factorial : ℝ) * ((2 ^ (1 / α - 1)) ^ m * r ^ m) * (C * r)) := by
        gcongr
    _ = ((m + 1).factorial : ℝ) * (2 ^ (1 / α - 1)) ^ m * C * ℓ * r ^ (m + 1) := by ring

/-- **Proposition A.1**, (A.3): `φ_{α,ℓ}'(x) ≍ ℓ (1+|x|)^{β-1}`, constants independent of `ℓ`. -/
theorem proposition_A_1_A3 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → PropertyP1 α ℓ c C (phaseA α ℓ) := by
  obtain ⟨c, hc, hlow⟩ := AppA.phaseDensity_lower hα0 hα1
  obtain ⟨C, -, hup⟩ := AppA.phaseDensity_upper hα0 hα1
  refine ⟨c, max c C, hc, le_max_left _ _, fun ℓ _ =>
    ⟨fun x => (AppA.hasDerivAt_phaseA hα0 hα1 ℓ x).differentiableAt, fun x => ?_⟩⟩
  have hd : deriv (phaseA α ℓ) x = ℓ * phaseDensity α x :=
    (AppA.hasDerivAt_phaseA hα0 hα1 ℓ x).deriv
  rw [hd]
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hr : 0 ≤ (1 + |x|) ^ (1 / α - 1) := by positivity
  constructor
  · calc c * ℓ * (1 + |x|) ^ (1 / α - 1) = ℓ * (c * (1 + |x|) ^ (1 / α - 1)) := by ring
      _ ≤ ℓ * phaseDensity α x := mul_le_mul_of_nonneg_left (hlow x) hℓ
  · calc (ℓ : ℝ) * phaseDensity α x ≤ ℓ * (C * (1 + |x|) ^ (1 / α - 1)) :=
          mul_le_mul_of_nonneg_left (hup x) hℓ
      _ ≤ ℓ * (max c C * (1 + |x|) ^ (1 / α - 1)) := by
          gcongr
          exact le_max_right _ _
      _ = max c C * ℓ * (1 + |x|) ^ (1 / α - 1) := by ring

/-- **Proposition A.1**, condition (5.17): `∑_n Im z_n / |x₀ - z_n|^{2k+2} < ∞` for all `k ∈ ℤ₊`,
`x₀ ∈ ℝ`. -/
theorem proposition_A_1_5_17 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (x₀ : ℝ) :
    Summable (fun n : ℕ =>
      yA α (n + 1) / ((x₀ - xA α (n + 1)) ^ 2 + yA α (n + 1) ^ 2) ^ (k + 1) +
        yA α (n + 1) / ((x₀ + xA α (n + 1)) ^ 2 + yA α (n + 1) ^ 2) ^ (k + 1)) := by
  set c : ℝ := ((2 * (1 + |x₀|)) ^ (1 / α)) ^ 2 with hcdef
  have hc : 0 < c := by positivity
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((AppA.summable_yx2 hα0).mul_left (2 * c ^ (k + 1)))
  · exact add_nonneg (div_nonneg (AppA.yA_pos n).le (by positivity))
      (div_nonneg (AppA.yA_pos n).le (by positivity))
  · have h1 := AppA.sq_le_mul_dist n x₀ (AppA.zA α n) (AppA.norm_sub_zA_ge hα0 hα1 n x₀).2
    have h2 := AppA.sq_le_mul_dist n x₀ (AppA.zA' α n) (AppA.norm_sub_zA'_ge hα0 hα1 n x₀).2
    simp only [AppA.zA, AppA.zA', sub_neg_eq_add] at h1 h2
    have b1 := AppA.div_pow_succ_le (yA α (n + 1)) _ _ c k (AppA.yA_pos n).le
      (AppA.one_le_xA hα0 n) hc h1
    have b2 := AppA.div_pow_succ_le (yA α (n + 1)) _ _ c k (AppA.yA_pos n).le
      (AppA.one_le_xA hα0 n) hc h2
    linarith

end FLUP
