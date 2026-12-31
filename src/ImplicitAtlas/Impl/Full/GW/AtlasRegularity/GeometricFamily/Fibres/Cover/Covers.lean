import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresPieces

/-! Covering of the regular locus of the normalized fibre by `inner` charts
(unit disks and open cylinders / bubble ends). -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover

set_option maxHeartbeats 1200000

/-- Polar recovery of a nonzero complex number in cylindrical coordinates. -/
def invDisc (z : ℂ) : PlaneCoord :=
  plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))

lemma invDisc_zero (z : ℂ) : invDisc z 0 = -Complex.arg z / (2 * Real.pi) := by
  simp [invDisc, plane]

lemma invDisc_one (z : ℂ) : invDisc z 1 = -Real.log ‖z‖ := by
  simp [invDisc, plane]

lemma disc_invDisc {z : ℂ} (hz : z ≠ 0) : disc (invDisc z) = z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg : 2 * Real.pi * (-Complex.arg z / (2 * Real.pi)) = -Complex.arg z := by
    field_simp [hpi]
    ring
  apply Complex.ext
  · change endToDisc (invDisc z) 0 = z.re
    simp only [endToDisc, invDisc_zero, invDisc_one, Matrix.cons_val_zero, neg_neg,
      Real.exp_log hpos, harg, Real.cos_neg]
    rw [Complex.norm_eq_abs]
    exact Complex.abs_mul_cos_arg z
  · change endToDisc (invDisc z) 1 = z.im
    simp only [endToDisc, invDisc_zero, invDisc_one, Matrix.cons_val_one, Matrix.head_cons,
      neg_neg, Real.exp_log hpos, harg, Real.sin_neg, mul_neg, neg_neg]
    rw [Complex.norm_eq_abs]
    exact Complex.abs_mul_sin_arg z

lemma wide_isOpen (a : ℂ) : IsOpen (wide a) := by
  have hcont : Continuous (fun y : PlaneCoord => y 1) := continuous_apply 1
  have h1 : IsOpen {y : PlaneCoord | (-1 / 4 : ℝ) < y 1} :=
    isOpen_lt continuous_const hcont
  by_cases ha : a = 0
  · subst ha
    convert h1 using 1
    ext y
    simp [wide]
  · have h2 : IsOpen {y : PlaneCoord | y 1 < 6 * length a + 1 / 4} :=
      isOpen_lt hcont continuous_const
    convert h1.inter h2 using 1
    ext y
    simp [wide, ha]

lemma inner_isOpen {I : Context} (g : G I) (p : g.D.P) (b : Patch g) :
    IsOpen (AtlasFamilyFibresPieces.inner g p b) := by
  cases b with
  | inl i =>
    exact Metric.isOpen_ball
  | inr jb =>
    rcases jb with ⟨j, side⟩
    have hcont : Continuous (fun y : PlaneCoord => y 1) := continuous_apply 1
    have hpos : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1} :=
      isOpen_lt continuous_const hcont
    by_cases hcond : p.1 j = 0 ∨ side = true
    · by_cases ha : p.1 j = 0
      · convert hpos using 1
        ext y
        simp [AtlasFamilyFibresPieces.inner, hcond, ha]
      · have hside : side = true := hcond.resolve_left ha
        have hlt : IsOpen {y : PlaneCoord | y 1 < 6 * length (p.1 j)} :=
          isOpen_lt hcont continuous_const
        convert hpos.inter hlt using 1
        ext y
        simp [AtlasFamilyFibresPieces.inner, hside, ha]
    · convert isOpen_empty using 1
      ext y
      simp [AtlasFamilyFibresPieces.inner, hcond]

lemma valid_mem_wide {a : ℂ} {y : PlaneCoord} (hy : valid a (y 1)) : y ∈ wide a := by
  refine ⟨by linarith [hy.1], ?_⟩
  rcases hy.2 with ha | hle
  · exact Or.inl ha
  · exact Or.inr (by linarith)

lemma inner_subset_valid {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N) (side : Bool)
    {y : PlaneCoord} (hy : y ∈ AtlasFamilyFibresPieces.inner g p (.inr (j, side))) :
    valid (p.1 j) (y 1) := by
  refine ⟨hy.2.1.le, ?_⟩
  rcases hy.2.2 with ha | hlt
  · exact Or.inl ha
  · exact Or.inr hlt.le

lemma inner_subset_wide {I : Context} (g : G I) (p : g.D.P) (j : Fin g.D.N) (side : Bool) :
    AtlasFamilyFibresPieces.inner g p (.inr (j, side)) ⊆ wide (p.1 j) :=
  fun _ hy => valid_mem_wide (inner_subset_valid g p j side hy)

lemma buffer_mem_reg {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : Patch g) {z : PlaneCoord} (hz : z ∈ buffer g p a) :
    ((g.D.norm p).ν (lift g p a z)).val ∈ g.D.reg := by
  cases a with
  | inl i =>
    exact ((hg.2.1.2 p hp).2.2.2.1 i).2 z hz |>.1
  | inr jb =>
    rcases jb with ⟨j, side⟩
    exact (((hg.2.2.1.2 p hp).2.2 j).2.2.2 side).2 z (valid_mem_wide hz) |>.2.1

/-- Every regular point of the normalized fibre lies in the `inner` domain of some patch. -/
theorem covers {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (x : g.D.Riem p) (hx : ((g.D.norm p).ν x).val ∈ g.D.reg) :
    ∃ b, ∃ y ∈ AtlasFamilyFibresPieces.inner g p b, lift g p b y = x := by
  set q : g.D.C p := (g.D.norm p).ν x
  by_cases hmid : q ∈ g.c.middle p (Real.exp (-1 / 4))
  · rcases hmid with ⟨j, w, ⟨hwmul, hw1, hw2⟩, hwq⟩
    have hlt1 : Real.exp (-1 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hw0 : w = 0 := Prod.ext hall.1 hall.2
      have ha0 : p.1 j = 0 := by rw [← hwmul, hall.1, zero_mul]
      have hnotreg : q.val ∉ g.D.reg :=
        ((hg.2.2.1.2 p hp).1 q).mpr ⟨j, ha0, by rw [← hwq, hw0]⟩
      exact hnotreg hx
    by_cases ha : p.1 j = 0
    · rcases hne with h1 | h2
      · have hpos : 0 < ‖w.1‖ := norm_pos_iff.mpr h1
        have hlog : Real.log ‖w.1‖ < 0 := Real.log_neg hpos (hw1.trans hlt1)
        set y : PlaneCoord := invDisc w.1 with hy_def
        have hy_in : y ∈ AtlasFamilyFibresPieces.inner g p (.inr (j, true)) := by
          refine ⟨Or.inl ha, ?_, Or.inl ha⟩
          rw [hy_def, invDisc_one]
          linarith
        have hbox : box (p.1 j) true y = w := by
          have hw20 : w.2 = 0 := by
            have := hwmul
            rw [ha] at this
            exact (mul_eq_zero.mp this).resolve_left h1
          apply Prod.ext
          · simp [box, hy_def, disc_invDisc h1]
          · simp [box, ha, hw20]
        have hend : g.c.endPt p j true y = q := by
          rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y (inner_subset_wide g p j true hy_in)).1,
            hbox, hwq]
        refine ⟨.inr (j, true), y, hy_in, ?_⟩
        exact ((g.D.norm p).unique_lift _ _
          (by change (g.c.endPt p j true y).val ∈ g.D.reg; rw [hend]; exact hx) hend)
      · have hpos : 0 < ‖w.2‖ := norm_pos_iff.mpr h2
        have hlog : Real.log ‖w.2‖ < 0 := Real.log_neg hpos (hw2.trans hlt1)
        set y : PlaneCoord := invDisc w.2 with hy_def
        have hy_in : y ∈ AtlasFamilyFibresPieces.inner g p (.inr (j, false)) := by
          refine ⟨Or.inl ha, ?_, Or.inl ha⟩
          rw [hy_def, invDisc_one]
          linarith
        have hbox : box (p.1 j) false y = w := by
          have hw10 : w.1 = 0 := by
            have := hwmul
            rw [ha] at this
            exact (mul_eq_zero.mp this).resolve_right h2
          apply Prod.ext
          · simp [box, ha, hw10]
          · simp [box, hy_def, disc_invDisc h2]
        have hend : g.c.endPt p j false y = q := by
          rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 false).2 y (inner_subset_wide g p j false hy_in)).1,
            hbox, hwq]
        refine ⟨.inr (j, false), y, hy_in, ?_⟩
        exact ((g.D.norm p).unique_lift _ _
          (by change (g.c.endPt p j false y).val ∈ g.D.reg; rw [hend]; exact hx) hend)
    · have h1 : w.1 ≠ 0 := fun h => ha (by rw [← hwmul, h, zero_mul])
      have h2 : w.2 ≠ 0 := fun h => ha (by rw [← hwmul, h, mul_zero])
      have hpos1 : 0 < ‖w.1‖ := norm_pos_iff.mpr h1
      have hpos2 : 0 < ‖w.2‖ := norm_pos_iff.mpr h2
      have hposa : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
      have hlog1 : Real.log ‖w.1‖ < 0 := Real.log_neg hpos1 (hw1.trans hlt1)
      have ha_lt_w1 : ‖p.1 j‖ < ‖w.1‖ := by
        have hnorm : ‖p.1 j‖ = ‖w.1‖ * ‖w.2‖ := by rw [← hwmul, norm_mul]
        rw [hnorm]
        nlinarith [hw2.trans hlt1]
      have hlog_a : Real.log ‖p.1 j‖ < Real.log ‖w.1‖ :=
        Real.log_lt_log hposa ha_lt_w1
      set y : PlaneCoord := invDisc w.1 with hy_def
      have hy_in : y ∈ AtlasFamilyFibresPieces.inner g p (.inr (j, true)) := by
        refine ⟨Or.inr rfl, ?_, Or.inr ?_⟩
        · rw [hy_def, invDisc_one]; linarith
        · rw [hy_def, invDisc_one, length]; linarith
      have hbox : box (p.1 j) true y = w := by
        have hdiv : p.1 j / w.1 = w.2 := by
          rw [← hwmul, mul_div_cancel_left₀ _ h1]
        apply Prod.ext
        · simp [box, hy_def, disc_invDisc h1]
        · simp [box, hy_def, disc_invDisc h1, hdiv]
      have hend : g.c.endPt p j true y = q := by
        rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y (inner_subset_wide g p j true hy_in)).1,
          hbox, hwq]
      refine ⟨.inr (j, true), y, hy_in, ?_⟩
      exact ((g.D.norm p).unique_lift _ _
        (by change (g.c.endPt p j true y).val ∈ g.D.reg; rw [hend]; exact hx) hend)
  · have hdisk : q ∈ g.c.disks p 1 := (hg.2.1.2 p hp).2.1 hmid
    rcases hdisk with ⟨i, z, hz, hzq⟩
    refine ⟨.inl i, z, hz, ?_⟩
    exact ((g.D.norm p).unique_lift _ _
      (by change (g.c.pos p i z).val ∈ g.D.reg; rw [hzq]; exact hx) hzq)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
