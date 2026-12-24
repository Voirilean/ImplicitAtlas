import Mathlib

/-!
# The Lipschitz warp `w ↦ w + t κ(w)`

`κ(w) = conj w / max ‖w‖ a ^ 2` equals `w⁻¹` outside the disc of radius `a` and is globally
`a⁻²`-Lipschitz.  Hence `w ↦ w + t κ(w)` is a homeomorphism of `ℂ` for `‖t‖ < a²`, whose inverse
depends continuously on `(t, z)`.
-/

noncomputable section
open scoped Topology ComplexConjugate
open Set

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

def kap (a : ℝ) (w : ℂ) : ℂ := (max ‖w‖ a ^ 2)⁻¹ • conj w

variable {a : ℝ}

lemma norm_kap_le (ha : 0 < a) (w : ℂ) : ‖kap a w‖ ≤ 1 / a := by
  have hm : a ≤ max ‖w‖ a := le_max_right _ _
  have hm0 : 0 < max ‖w‖ a := ha.trans_le hm
  have hw : ‖w‖ ≤ max ‖w‖ a := le_max_left _ _
  rw [kap, norm_smul, RCLike.norm_conj, Real.norm_of_nonneg (by positivity)]
  calc (max ‖w‖ a ^ 2)⁻¹ * ‖w‖ ≤ (max ‖w‖ a ^ 2)⁻¹ * max ‖w‖ a :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 1 / max ‖w‖ a := by field_simp; ring
    _ ≤ 1 / a := one_div_le_one_div_of_le ha hm

lemma kap_eq_inv {w : ℂ} (h : a ≤ ‖w‖) : kap a w = w⁻¹ := by
  rw [kap, max_eq_left h, Complex.inv_def, Complex.real_smul, mul_comm, Complex.norm_eq_abs,
    Complex.sq_abs]

lemma kap_sub_le (ha : 0 < a) (w v : ℂ) : ‖kap a w - kap a v‖ ≤ ‖w - v‖ / a ^ 2 := by
  set r := max ‖w‖ a with hr
  set s := max ‖v‖ a with hs
  have har : a ≤ r := le_max_right _ _
  have has : a ≤ s := le_max_right _ _
  have hr0 : 0 < r := ha.trans_le har
  have hs0 : 0 < s := ha.trans_le has
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z => by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  have hpos : 0 ≤ (r ^ 2 - s ^ 2) * (‖w‖ ^ 2 / r ^ 2 - ‖v‖ ^ 2 / s ^ 2) := by
    have main : ∀ (p q : ℝ), 0 ≤ p → 0 ≤ q → max q a < max p a →
        q ^ 2 / max q a ^ 2 ≤ p ^ 2 / max p a ^ 2 := by
      intro p q hp hq h
      have hpa : a < p := by
        by_contra hc
        rw [max_eq_right (not_lt.1 hc)] at h
        exact absurd h (not_lt.2 (le_max_right _ _))
      rw [max_eq_left hpa.le, div_self (pow_ne_zero _ (ha.trans hpa).ne'),
        div_le_one (pow_pos (ha.trans_le (le_max_right _ _)) 2)]
      exact pow_le_pow_left₀ hq (le_max_left _ _) 2
    rcases lt_trichotomy s r with h | h | h
    · refine mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hs0.le h.le 2)) (sub_nonneg.2 ?_)
      exact main _ _ (norm_nonneg w) (norm_nonneg v) h
    · rw [h, sub_self, zero_mul]
    · refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (pow_le_pow_left₀ hr0.le h.le 2)) (sub_nonpos.2 ?_)
      exact main _ _ (norm_nonneg v) (norm_nonneg w) h
  have key : ‖(r ^ 2)⁻¹ • w - (s ^ 2)⁻¹ • v‖ ≤ ‖w - v‖ / (r * s) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [div_pow]
    have e : ‖w - v‖ ^ 2 / (r * s) ^ 2 - ‖(r ^ 2)⁻¹ • w - (s ^ 2)⁻¹ • v‖ ^ 2 =
        (r ^ 2 - s ^ 2) * (‖w‖ ^ 2 / r ^ 2 - ‖v‖ ^ 2 / s ^ 2) / (r ^ 2 * s ^ 2) := by
      simp only [hsq, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      field_simp
      ring
    have := div_nonneg hpos (show 0 ≤ r ^ 2 * s ^ 2 by positivity)
    linarith
  have hc : kap a w - kap a v = conj ((r ^ 2)⁻¹ • w - (s ^ 2)⁻¹ • v) := by
    simp only [kap, ← hr, ← hs, Complex.real_smul, map_sub, map_mul, Complex.conj_ofReal]
  rw [hc, RCLike.norm_conj]
  refine key.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_)
  rw [sq]
  exact mul_le_mul har has ha.le hr0.le

/-- The warped coordinate inverse. -/
def W (a : ℝ) (t z : ℂ) : ℂ := Function.invFun (fun w => w + t * kap a w) z

lemma warp_surj (ha : 0 < a) {t : ℂ} (ht : ‖t‖ < a ^ 2) :
    Function.Surjective (fun w => w + t * kap a w) := by
  intro z
  set K : NNReal := ⟨‖t‖ / a ^ 2, by positivity⟩ with hK
  have hK1 : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    show ‖t‖ / a ^ 2 < 1
    rw [div_lt_one (by positivity)]
    exact ht
  have hf : ContractingWith K (fun w => z - t * kap a w) := by
    refine ⟨hK1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have : (z - t * kap a x) - (z - t * kap a y) = -(t * (kap a x - kap a y)) := by ring
    rw [this, norm_neg, norm_mul]
    show _ ≤ ‖t‖ / a ^ 2 * ‖x - y‖
    calc ‖t‖ * ‖kap a x - kap a y‖ ≤ ‖t‖ * (‖x - y‖ / a ^ 2) :=
          mul_le_mul_of_nonneg_left (kap_sub_le ha _ _) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hf.fixedPoint _, ?_⟩
  have h : z - t * kap a (hf.fixedPoint _) = hf.fixedPoint _ := hf.fixedPoint_isFixedPt
  linear_combination -h

lemma warp_inj (ha : 0 < a) {t : ℂ} (ht : ‖t‖ < a ^ 2) :
    Function.Injective (fun w => w + t * kap a w) := by
  intro w v h
  have h1 : w - v = -(t * (kap a w - kap a v)) := by
    have h' : w + t * kap a w = v + t * kap a v := h
    linear_combination h'
  have h2 : ‖w - v‖ ≤ ‖t‖ / a ^ 2 * ‖w - v‖ := by
    calc ‖w - v‖ = ‖t‖ * ‖kap a w - kap a v‖ := by rw [h1, norm_neg, norm_mul]
      _ ≤ ‖t‖ * (‖w - v‖ / a ^ 2) :=
          mul_le_mul_of_nonneg_left (kap_sub_le ha _ _) (norm_nonneg _)
      _ = _ := by ring
  have h3 : ‖t‖ / a ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact ht
  have h4 : ‖w - v‖ = 0 := by
    by_contra hc
    have hp : 0 < ‖w - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
    have := mul_lt_mul_of_pos_right h3 hp
    rw [one_mul] at this
    exact absurd (h2.trans_lt this) (lt_irrefl _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

lemma W_spec (ha : 0 < a) {t : ℂ} (ht : ‖t‖ < a ^ 2) (z : ℂ) :
    W a t z + t * kap a (W a t z) = z :=
  Function.invFun_eq (warp_surj ha ht z)

lemma W_warp (ha : 0 < a) {t : ℂ} (ht : ‖t‖ < a ^ 2) (w : ℂ) : W a t (w + t * kap a w) = w :=
  warp_inj ha ht (W_spec ha ht _)

lemma W_zero (z : ℂ) : W a 0 z = z := by
  have h : Function.Injective (fun w : ℂ => w + 0 * kap a w) := fun x y h => by simpa using h
  have := Function.leftInverse_invFun h z
  simpa [W] using this

lemma continuousOn_W (ha : 0 < a) :
    ContinuousOn (fun p : ℂ × ℂ => W a p.1 p.2) {p | ‖p.1‖ < a ^ 2 / 2} := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨2 + 2 / a, by positivity⟩)
    fun p hp q hq => ?_).continuousOn
  have hp' : ‖p.1‖ < a ^ 2 := by
    have : 0 < a ^ 2 := by positivity
    have h : ‖p.1‖ < a ^ 2 / 2 := hp
    linarith
  have hq' : ‖q.1‖ < a ^ 2 := by
    have : 0 < a ^ 2 := by positivity
    have h : ‖q.1‖ < a ^ 2 / 2 := hq
    linarith
  show dist (W a p.1 p.2) (W a q.1 q.2) ≤ (2 + 2 / a) * dist p q
  set w := W a p.1 p.2 with hw
  set v := W a q.1 q.2 with hv
  have e1 : w + p.1 * kap a w = p.2 := W_spec ha hp' _
  have e2 : v + q.1 * kap a v = q.2 := W_spec ha hq' _
  have h1 : w - v = (p.2 - q.2) - p.1 * (kap a w - kap a v) - (p.1 - q.1) * kap a v := by
    linear_combination e1 - e2
  have hb : ‖w - v‖ ≤ ‖p.2 - q.2‖ + ‖w - v‖ / 2 + ‖p.1 - q.1‖ / a := by
    have t1 : ‖p.1 * (kap a w - kap a v)‖ ≤ ‖w - v‖ / 2 := by
      rw [norm_mul]
      calc ‖p.1‖ * ‖kap a w - kap a v‖ ≤ a ^ 2 / 2 * (‖w - v‖ / a ^ 2) :=
            mul_le_mul (le_of_lt hp) (kap_sub_le ha _ _) (norm_nonneg _) (by positivity)
        _ = ‖w - v‖ / 2 := by field_simp; ring
    have t2 : ‖(p.1 - q.1) * kap a v‖ ≤ ‖p.1 - q.1‖ / a := by
      rw [norm_mul, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (norm_kap_le ha _) (norm_nonneg _)
    calc ‖w - v‖ = ‖(p.2 - q.2) - p.1 * (kap a w - kap a v) - (p.1 - q.1) * kap a v‖ := by rw [← h1]
      _ ≤ ‖p.2 - q.2‖ + ‖p.1 * (kap a w - kap a v)‖ + ‖(p.1 - q.1) * kap a v‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add le_rfl t1) t2
  have d1 : ‖p.1 - q.1‖ ≤ dist p q := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have d2 : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm]
    exact le_max_right _ _
  have d3 : ‖p.1 - q.1‖ / a ≤ dist p q / a := div_le_div_of_nonneg_right d1 ha.le
  have d4 : (2 + 2 / a) * dist p q = 2 * dist p q + 2 * (dist p q / a) := by ring
  rw [dist_eq_norm, d4]
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
