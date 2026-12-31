import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff

/-!
# Neck / End Coordinate Inversion on `g.c.middle`

Inverts `disc : PlaneCoord → ℂ` on nonzero complex numbers with angular coordinate in `[0, 1)`,
representing every smooth point in `g.c.middle p (Real.exp (-1/4))` as `g.c.endPt p j b y₀`
with `b = true` whenever `p.1 j ≠ 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

/-- Invert `disc : PlaneCoord → ℂ` on nonzero complex numbers with angular coordinate in `[0, 1)`. -/
lemma exists_endToDisc_eq {w : ℂ} (hw : w ≠ 0) :
    ∃ y : PlaneCoord, 0 ≤ y 0 ∧ y 0 < 1 ∧ y 1 = -Real.log ‖w‖ ∧ disc y = w := by
  let t : ℝ := Int.fract (-Complex.arg w / (2 * Real.pi))
  let s : ℝ := -Real.log ‖w‖
  refine ⟨!₂[t, s], Int.fract_nonneg _, Int.fract_lt_one _, by simp [s], ?_⟩
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hexp : Real.exp (-s) = ‖w‖ := by
    simp only [s, neg_neg]
    exact Real.exp_log hnorm_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have ht_eq : 2 * Real.pi * t =
      -Complex.arg w - (Int.floor (-Complex.arg w / (2 * Real.pi)) : ℤ) * (2 * Real.pi) := by
    simp only [t, Int.fract]
    field_simp [h2pi]
    ring
  have hcos : Real.cos (2 * Real.pi * t) = Real.cos (Complex.arg w) := by
    rw [ht_eq, Real.cos_sub_int_mul_two_pi, Real.cos_neg]
  have hsin : Real.sin (2 * Real.pi * t) = -Real.sin (Complex.arg w) := by
    rw [ht_eq, Real.sin_sub_int_mul_two_pi, Real.sin_neg]
  have hy0 : (!₂[t, s] : PlaneCoord) 0 = t := by simp
  have hy1 : (!₂[t, s] : PlaneCoord) 1 = s := by simp
  apply Complex.ext
  · change endToDisc !₂[t, s] 0 = w.re
    simp only [endToDisc, hy0, hy1]
    change Real.exp (-s) * Real.cos (2 * Real.pi * t) = w.re
    rw [hexp, hcos, Complex.cos_arg hw, Complex.norm_eq_abs,
      mul_div_cancel₀ _ (Complex.abs.ne_zero hw)]
  · change endToDisc !₂[t, s] 1 = w.im
    simp only [endToDisc, hy0, hy1]
    change -(Real.exp (-s) * Real.sin (2 * Real.pi * t)) = w.im
    rw [hexp, hsin, mul_neg, neg_neg, Complex.sin_arg, Complex.norm_eq_abs,
      mul_div_cancel₀ _ (Complex.abs.ne_zero hw)]

/-- Every smooth point `q ∈ g.c.middle p (Real.exp (-1/4))` is represented as `g.c.endPt p j b y₀`
with `b = true` whenever `p.1 j ≠ 0`, `0 ≤ y₀ 0 < 1`, and `y₀` in the open strip of the neck/end. -/
theorem middle_as_endPt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {q : g.D.C p} (hq_mid : q ∈ g.c.middle p (Real.exp (-1 / 4))) (hq_reg : q.val ∈ g.D.reg) :
    ∃ (j : Fin g.D.N) (b : Bool) (y₀ : PlaneCoord),
      (p.1 j ≠ 0 → b = true) ∧
      0 ≤ y₀ 0 ∧ y₀ 0 < 1 ∧
      y₀ ∈ wide (p.1 j) ∧
      valid (p.1 j) (y₀ 1) ∧
      y₀ ∈ (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.strip ∧
      q = g.c.endPt p j b y₀ := by
  rcases hq_mid with ⟨j, z, ⟨hz_mul, hz1, hz2⟩, rfl⟩
  have hNA := hg.2.2.1.2 p hp
  have hj_end := (hNA.2.2 j).2.2.2
  by_cases ha : p.1 j = 0
  · have hz_ne : z ≠ 0 := by
      intro hz0
      exact ((hNA.1 (g.c.pair p j z)).mpr ⟨j, ha, by rw [hz0]⟩) hq_reg
    have hmul0 : z.1 * z.2 = 0 := by rwa [ha] at hz_mul
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · have hz2_ne : z.2 ≠ 0 := by intro h20; exact hz_ne (Prod.ext h1 h20)
      obtain ⟨y₀, ht0, ht1, hs, hdisc⟩ := exists_endToDisc_eq hz2_ne
      have hs_pos : 1 / 4 < y₀ 1 := by
        rw [hs]
        have hlt : Real.log ‖z.2‖ < -(1 / 4 : ℝ) := by
          rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz2_ne)]
          simpa [neg_div] using hz2
        linarith
      refine ⟨j, false, y₀, fun h => absurd ha h, ht0, ht1, ?_, ?_, ?_, ?_⟩
      · exact ⟨by linarith, Or.inl ha⟩
      · exact ⟨by linarith, Or.inl ha⟩
      · simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
        linarith
      · have hbox : box (p.1 j) false y₀ = z := by
          simp only [box, Bool.false_eq_true, ↓reduceIte, ha, zero_div, hdisc]
          exact Prod.ext h1.symm rfl
        rw [← hbox]
        exact ((hj_end false).2 y₀ ⟨by linarith, Or.inl ha⟩).1.symm
    · have hz1_ne : z.1 ≠ 0 := by intro h10; exact hz_ne (Prod.ext h10 h2)
      obtain ⟨y₀, ht0, ht1, hs, hdisc⟩ := exists_endToDisc_eq hz1_ne
      have hs_pos : 1 / 4 < y₀ 1 := by
        rw [hs]
        have hlt : Real.log ‖z.1‖ < -(1 / 4 : ℝ) := by
          rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz1_ne)]
          simpa [neg_div] using hz1
        linarith
      refine ⟨j, true, y₀, fun h => absurd ha h, ht0, ht1, ?_, ?_, ?_, ?_⟩
      · exact ⟨by linarith, Or.inl ha⟩
      · exact ⟨by linarith, Or.inl ha⟩
      · simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
        linarith
      · have hbox : box (p.1 j) true y₀ = z := by
          simp only [box, ↓reduceIte, ha, zero_div, hdisc]
          exact Prod.ext rfl h2.symm
        rw [← hbox]
        exact ((hj_end true).2 y₀ ⟨by linarith, Or.inl ha⟩).1.symm
  · have hz1_ne : z.1 ≠ 0 := by intro h10; exact ha (by rw [← hz_mul, h10, zero_mul])
    have hz2_ne : z.2 ≠ 0 := by intro h20; exact ha (by rw [← hz_mul, h20, mul_zero])
    obtain ⟨y₀, ht0, ht1, hs, hdisc⟩ := exists_endToDisc_eq hz1_ne
    have hs_lo : 1 / 4 < y₀ 1 := by
      rw [hs]
      have hlt : Real.log ‖z.1‖ < -(1 / 4 : ℝ) := by
        rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz1_ne)]
        simpa [neg_div] using hz1
      linarith
    have hs_hi : y₀ 1 < 6 * length (p.1 j) - 1 / 4 := by
      have hlog_mul : Real.log ‖p.1 j‖ = Real.log ‖z.1‖ + Real.log ‖z.2‖ := by
        rw [← hz_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz1_ne) (norm_ne_zero_iff.mpr hz2_ne)]
      have hlt2 : Real.log ‖z.2‖ < -(1 / 4 : ℝ) := by
        rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz2_ne)]
        simpa [neg_div] using hz2
      have h6len : 6 * length (p.1 j) = -Real.log ‖p.1 j‖ := by unfold length; ring
      linarith
    refine ⟨j, true, y₀, fun _ => rfl, ht0, ht1, ?_, ?_, ?_, ?_⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
      exact ⟨by linarith, by linarith⟩
    · have hbox : box (p.1 j) true y₀ = z := by
        simp only [box, ↓reduceIte, hdisc]
        refine Prod.ext rfl ?_
        rw [← hz_mul, mul_div_cancel_left₀ z.2 hz1_ne]
      rw [← hbox]
      exact ((hj_end true).2 y₀ ⟨by linarith, Or.inr (by linarith)⟩).1.symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
end
