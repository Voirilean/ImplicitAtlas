import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres
import ImplicitAtlas.Impl.Full.AN.NodeResolution.Basic

/-!
# Geometry and Pointwise Definition of Inserted Fields (Pardon B.6–7)

Establishes the coordinate, periodicity, seam-symmetry, and overlap properties of the
geometric family `g : G I` under `g.Good`, and constructs the pointwise inserted field
`insertedField p blendEarly ξ : g.Field p` for both `blendEarly = true` (`preRaw`) and
`blendEarly = false` (`forward`).
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

/-! ### Plane coordinates, `disc`, `seam`, and `box` -/

@[simp] theorem plane_zero (s t : ℝ) : plane s t 0 = t := by
  simp [plane]

@[simp] theorem plane_one (s t : ℝ) : plane s t 1 = s := by
  simp [plane]

@[simp] theorem plane_eta (y : PlaneCoord) : plane (y 1) (y 0) = y := by
  ext i
  fin_cases i <;> simp [plane]

theorem plane_add_int (s t : ℝ) (k : ℤ) :
    plane s (t + k) = plane s t + (k : ℝ) • planeDir 0 := by
  ext i
  fin_cases i <;> simp [plane, planeDir, EuclideanSpace.single_apply]

theorem planeDir_zero_apply (i : Fin 2) :
    planeDir 0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]

theorem planeDir_one_apply (i : Fin 2) :
    planeDir 1 i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]

theorem seam_apply_zero (a : ℂ) (y : PlaneCoord) : seam a y 0 = twist a - y 0 := by
  simp [seam]

theorem seam_apply_one (a : ℂ) (y : PlaneCoord) : seam a y 1 = 6 * length a - y 1 := by
  simp [seam]

theorem seam_involutive (a : ℂ) (y : PlaneCoord) : seam a (seam a y) = y := by
  ext i
  fin_cases i <;> simp [seam]

theorem seam_add_int (a : ℂ) (y : PlaneCoord) (k : ℤ) :
    seam a (y + (k : ℝ) • planeDir 0) = seam a y + ((-k : ℤ) : ℝ) • planeDir 0 := by
  ext i
  fin_cases i <;> (simp [seam, planeDir, EuclideanSpace.single_apply]; try ring)

theorem seam_mem_wide {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord} (hy : y ∈ wide a) :
    seam a y ∈ wide a := by
  rcases hy with ⟨h1, h2 | h2⟩
  · exact absurd h2 ha
  · refine ⟨?_, Or.inr ?_⟩ <;> simp only [seam_apply_one] <;> linarith

theorem seam_mem_valid {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord} (hy : valid a (y 1)) :
    valid a (seam a y 1) := by
  rcases hy with ⟨h1, h2 | h2⟩
  · exact absurd h2 ha
  · refine ⟨?_, Or.inr ?_⟩ <;> simp only [seam_apply_one] <;> linarith

theorem valid_mem_wide {a : ℂ} {y : PlaneCoord} (hy : valid a (y 1)) : y ∈ wide a := by
  rcases hy with ⟨h1, h2 | h2⟩
  · exact ⟨by linarith, Or.inl h2⟩
  · exact ⟨by linarith, Or.inr (by linarith)⟩

theorem disc_eq_exp (y : PlaneCoord) :
    disc y = Complex.exp ((-(y 1) : ℂ) + (-(2 * Real.pi * y 0) : ℂ) * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    show (-(2 * (Real.pi : ℂ) * (y 0 : ℂ))) = ↑(-(2 * Real.pi * y 0)) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  apply Complex.ext
  · simp [disc, endToDisc, -Complex.ofReal_exp, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · simp [disc, endToDisc, -Complex.ofReal_exp, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem disc_ne_zero (y : PlaneCoord) : disc y ≠ 0 := by
  rw [disc_eq_exp]; exact Complex.exp_ne_zero _

theorem norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  rw [disc_eq_exp, Complex.norm_eq_abs, Complex.abs_exp]
  simp

theorem disc_add_int (y : PlaneCoord) (k : ℤ) :
    disc (y + (k : ℝ) • planeDir 0) = disc y := by
  rw [disc_eq_exp, disc_eq_exp]
  have h1 : (y + (k : ℝ) • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h0 : (y + (k : ℝ) • planeDir 0) 0 = y 0 + k := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [h1, h0]
  push_cast
  have harg : (-(y 1) : ℂ) + -(2 * Real.pi * (y 0 + k)) * Complex.I =
      ((-(y 1) : ℂ) + -(2 * Real.pi * y 0) * Complex.I) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem disc_eq_iff (y y' : PlaneCoord) :
    disc y = disc y' ↔ y 1 = y' 1 ∧ ∃ k : ℤ, y 0 = y' 0 + k := by
  constructor
  · intro h
    have hnorm : Real.exp (-y 1) = Real.exp (-y' 1) := by
      rw [← norm_disc y, ← norm_disc y', h]
    have h1 : y 1 = y' 1 := by linarith [Real.exp_injective hnorm]
    rw [disc_eq_exp, disc_eq_exp, Complex.exp_eq_exp_iff_exists_int] at h
    rcases h with ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, add_zero, zero_add, neg_zero, sub_zero] at him
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine ⟨h1, -k, ?_⟩
    have : 2 * Real.pi * y 0 = 2 * Real.pi * (y' 0 + (-k : ℤ)) := by
      push_cast; linarith
    exact mul_left_cancel₀ hpi this
  · rintro ⟨h1, k, h0⟩
    have hy : y = y' + (k : ℝ) • planeDir 0 := by
      ext i; fin_cases i
      · simp [planeDir, EuclideanSpace.single_apply, h0]
      · simp [planeDir, EuclideanSpace.single_apply, h1]
    rw [hy, disc_add_int]

theorem exp_neg_six_length {a : ℂ} (ha : a ≠ 0) : Real.exp (-(6 * length a)) = ‖a‖ := by
  unfold length
  have hnorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have : -(6 * (-Real.log ‖a‖ / 6)) = Real.log ‖a‖ := by ring
  rw [this, Real.exp_log hnorm]

theorem disc_seam {a : ℂ} (ha : a ≠ 0) (y : PlaneCoord) :
    disc (seam a y) = a / disc y := by
  rw [disc_eq_exp, disc_eq_exp, eq_div_iff (Complex.exp_ne_zero _), ← Complex.exp_add]
  have h1 : seam a y 1 = 6 * length a - y 1 := seam_apply_one a y
  have h0 : seam a y 0 = twist a - y 0 := seam_apply_zero a y
  rw [h1, h0]
  push_cast
  have harg : -(6 * (length a : ℂ) - (y 1 : ℂ)) + -(2 * Real.pi * ((twist a : ℂ) - (y 0 : ℂ))) * Complex.I +
      (-(y 1 : ℂ) + -(2 * Real.pi * (y 0 : ℂ)) * Complex.I) =
      ((Real.log ‖a‖ : ℂ) + (Complex.arg a : ℂ) * Complex.I) := by
    unfold length twist
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    push_cast
    field_simp [hpi]
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr ha),
    Complex.norm_eq_abs]
  exact Complex.abs_mul_exp_arg_mul_I a

theorem box_add_int (a : ℂ) (b : Bool) (y : PlaneCoord) (k : ℤ) :
    box a b (y + (k : ℝ) • planeDir 0) = box a b y := by
  simp [box, disc_add_int]

theorem box_seam {a : ℂ} (ha : a ≠ 0) (b : Bool) (y : PlaneCoord) :
    box a (!b) (seam a y) = box a b y := by
  have hd : disc (seam a y) = a / disc y := disc_seam ha y
  have hdiv : a / (a / disc y) = disc y := div_div_cancel₀ ha
  cases b <;> simp [box, hd, hdiv]

theorem norm_div_disc {a : ℂ} (ha : a ≠ 0) (y : PlaneCoord) :
    ‖a / disc y‖ = Real.exp (-(6 * length a - y 1)) := by
  rw [← disc_seam ha y, norm_disc, seam_apply_one]

theorem exp_quarter_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
  have h1 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_contra h
  push_neg at h
  have hsq : 4 ≤ Real.exp (1 / 4 : ℝ) ^ 2 := by nlinarith
  have h4 : 16 ≤ Real.exp (1 / 4 : ℝ) ^ 4 := by nlinarith
  linarith

theorem box_mem_ann_two {a : ℂ} {b : Bool} {y : PlaneCoord} (hy : y ∈ wide a) :
    box a b y ∈ ann a 2 := by
  have hd1 : Complex.abs (disc y) < 2 := by
    rw [← Complex.norm_eq_abs, norm_disc]
    calc Real.exp (-y 1) < Real.exp (1 / 4) := Real.exp_lt_exp.mpr (by linarith [hy.1])
      _ < 2 := exp_quarter_lt_two
  by_cases ha : a = 0
  · subst ha
    cases b <;> simp [box, ann, hd1]
  · have h2 : y 1 < 6 * length a + 1 / 4 := hy.2.resolve_left ha
    have hd2 : Complex.abs (a / disc y) < 2 := by
      rw [← Complex.norm_eq_abs, norm_div_disc ha]
      calc Real.exp (-(6 * length a - y 1)) < Real.exp (1 / 4) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ < 2 := exp_quarter_lt_two
    have hmul : disc y * (a / disc y) = a := mul_div_cancel₀ a (disc_ne_zero y)
    have hmul' : (a / disc y) * disc y = a := div_mul_cancel₀ a (disc_ne_zero y)
    have hd2' : Complex.abs a / Complex.abs (disc y) < 2 := by
      simpa [map_div₀] using hd2
    cases b <;> simp [box, ann, hd1, hd2', hmul, hmul']

theorem box_mem_ann_exp_neg {a : ℂ} {b : Bool} {y : PlaneCoord} {r : ℝ} :
    box a b y ∈ ann a (Real.exp (-r)) ↔ r < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a - r) := by
  have h1 : Complex.abs (disc y) = Real.exp (-y 1) := by rw [← Complex.norm_eq_abs, norm_disc]
  by_cases ha : a = 0
  · subst ha
    have hpos : 0 < Real.exp (-r) := Real.exp_pos _
    cases b <;> simp [box, ann, h1, Real.exp_lt_exp, hpos]
  · have hmul : disc y * (a / disc y) = a := mul_div_cancel₀ a (disc_ne_zero y)
    have hmul' : (a / disc y) * disc y = a := div_mul_cancel₀ a (disc_ne_zero y)
    cases b
    · simp only [box, Bool.false_eq_true, ↓reduceIte, ann, mem_setOf_eq, hmul', true_and,
        norm_disc, norm_div_disc ha, Real.exp_lt_exp, ha, false_or]
      constructor <;> intro ⟨ha1, ha2⟩ <;> exact ⟨by linarith, by linarith⟩
    · simp only [box, ↓reduceIte, ann, mem_setOf_eq, hmul, true_and,
        norm_disc, norm_div_disc ha, Real.exp_lt_exp, ha, false_or]
      constructor <;> intro ⟨ha1, ha2⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### Geometric facts for `g : G I` under `g.Good` -/

section Geom

variable {I : Context} {g : G I}

theorem endPt_add_int (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N)
    (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (k : ℤ) :
    g.c.endPt p j b (y + (k : ℝ) • planeDir 0) = g.c.endPt p j b y := by
  have hy' : y + (k : ℝ) • planeDir 0 ∈ wide (p.1 j) := by
    have h1 : (y + (k : ℝ) • planeDir 0) 1 = y 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    simpa [wide, h1] using hy
  have hN := (hg.2.2.1.2 p hp).2.2 j
  rw [((hN.2.2.2 b).2 _ hy').1, ((hN.2.2.2 b).2 _ hy).1, box_add_int]

theorem endPt_seam (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N)
    (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.endPt p j b y = g.c.endPt p j (!b) (seam (p.1 j) y) := by
  have hN := (hg.2.2.1.2 p hp).2.2 j
  have hcyl := ((hN.2.2.2 b).2 y hy).2.2.2.2 ha
  exact congrArg (g.D.norm p).ν hcyl

theorem pair_inj_on_ann (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N)
    {z₁ z₂ : ℂ × ℂ} (hz₁ : z₁ ∈ ann (p.1 j) 2) (hz₂ : z₂ ∈ ann (p.1 j) 2)
    (heq : g.c.pair p j z₁ = g.c.pair p j z₂) : z₁ = z₂ := by
  have hxy := (hg.2.2.1.2 p hp).2.2 j |>.2.2.1
  calc z₁ = g.c.xy j (g.c.pair p j z₁).val := (hxy z₁ hz₁).symm
    _ = g.c.xy j (g.c.pair p j z₂).val := by rw [heq]
    _ = z₂ := hxy z₂ hz₂

theorem endPt_mem_middle_iff (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N)
    (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) {r : ℝ} (hr : r ≤ 2) :
    g.c.endPt p j b y ∈ g.c.middle p r ↔ box (p.1 j) b y ∈ ann (p.1 j) r := by
  have hN := hg.2.2.1.2 p hp
  have hend : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
    ((hN.2.2 j).2.2.2 b).2 y hy |>.1
  rw [hend]
  constructor
  · rintro ⟨l, z, hz, heq⟩
    have hjl : l = j := by
      by_contra hne
      have hdisj := hN.2.1 l j hne
      have hz2 : z ∈ ann (p.1 l) 2 := ⟨hz.1, lt_of_lt_of_le hz.2.1 hr, lt_of_lt_of_le hz.2.2 hr⟩
      have hb2 : box (p.1 j) b y ∈ ann (p.1 j) 2 := box_mem_ann_two hy
      exact Set.disjoint_left.mp hdisj ⟨z, hz2, heq⟩ ⟨box (p.1 j) b y, hb2, rfl⟩
    subst hjl
    have hz2 : z ∈ ann (p.1 l) 2 := ⟨hz.1, lt_of_lt_of_le hz.2.1 hr, lt_of_lt_of_le hz.2.2 hr⟩
    have hb2 : box (p.1 l) b y ∈ ann (p.1 l) 2 := box_mem_ann_two hy
    have : z = box (p.1 l) b y := pair_inj_on_ann hg hp l hz2 hb2 heq
    rwa [← this]
  · intro h
    exact ⟨j, box (p.1 j) b y, h, rfl⟩

/-- Any cylinder point that also lies in `g.c.disks p 2` must have `y 1 < 1` or
(when `a ≠ 0`) `6 * length a - 1 < y 1`, because `g.c.disks p 2` is open and disjoint
from `g.c.middle p (Real.exp (-1))`. -/
theorem overlap_lt_one (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {i : Fin g.c.m} {z : PlaneCoord} (hz : z ∈ disk 2)
    {j : Fin g.D.N} {b : Bool} {y : PlaneCoord} (hy : y ∈ wide (p.1 j))
    (heq : g.c.pos p i z = g.c.endPt p j b y) :
    y 1 < 1 ∨ (p.1 j ≠ 0 ∧ 6 * length (p.1 j) - 1 < y 1) := by
  by_contra hcontra
  push_neg at hcontra
  obtain ⟨hlo, hhi⟩ := hcontra
  have hUopen : IsOpen (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).1
  have hpair_cont : ContinuousOn (fun t : g.D.P × (ℂ × ℂ) => (g.c.pair t.1 j t.2).val)
      {t | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2} := (hg.2.2.1.1 j).2.continuousOn
  have hbox_cont : ContinuousOn (fun y' : PlaneCoord => (p, box (p.1 j) b y')) (wide (p.1 j)) := by
    refine ContinuousOn.prod continuousOn_const ?_
    have hdisc_cont : Continuous disc := by
      rw [show disc = fun y' => Complex.exp ((-(y' 1) : ℂ) + (-(2 * Real.pi * y' 0) : ℂ) * Complex.I)
        from funext disc_eq_exp]
      fun_prop
    have hdiv_cont : Continuous (fun y' : PlaneCoord => p.1 j / disc y') :=
      continuous_const.div hdisc_cont disc_ne_zero
    cases b <;> [exact (hdiv_cont.prod_mk hdisc_cont).continuousOn;
      exact (hdisc_cont.prod_mk hdiv_cont).continuousOn]
  have hend_cont : ContinuousOn (fun y' : PlaneCoord => (g.c.endPt p j b y').val) (wide (p.1 j)) := by
    have hcomp : ContinuousOn (fun y' : PlaneCoord => (g.c.pair p j (box (p.1 j) b y')).val)
        (wide (p.1 j)) := by
      refine hpair_cont.comp hbox_cont ?_
      intro y' hy'
      exact ⟨hp, box_mem_ann_two hy'⟩
    refine hcomp.congr ?_
    intro y' hy'
    have hN := (hg.2.2.1.2 p hp).2.2 j
    exact congrArg Subtype.val ((hN.2.2.2 b).2 y' hy').1
  have hwide_open : IsOpen (wide (p.1 j)) := by
    unfold wide
    by_cases ha : p.1 j = 0
    · simp only [ha, true_or, and_true]
      exact isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))
    · simp only [ha, false_or]
      exact (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
        (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
  have hpre_open : IsOpen ((wide (p.1 j)) ∩ (fun y' => (g.c.endPt p j b y').val) ⁻¹'
      (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2))) :=
    hend_cont.isOpen_inter_preimage hwide_open hUopen
  have hy_mem : y ∈ (wide (p.1 j)) ∩ (fun y' => (g.c.endPt p j b y').val) ⁻¹'
      (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) :=
    ⟨hy, ⟨(p, z), ⟨hp, hz⟩, congrArg Subtype.val heq⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open y hy_mem
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ_def
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδle : δ ≤ 1 / 2 := min_le_right _ _
  -- Perturb `y` along `planeDir 1` into the interior of `middle p (exp (-1))`
  let y' : PlaneCoord :=
    if y 1 ≤ 2 then y + δ • planeDir 1 else y + (-δ) • planeDir 1
  have hy'dist : dist y' y < ε := by
    have hnorm1 : ‖planeDir 1‖ = 1 := by
      simp [planeDir]
    by_cases hle2 : y 1 ≤ 2
    · simp only [y', if_pos hle2, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδpos, hnorm1, mul_one, hδlt]
    · simp only [y', if_neg hle2, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos hδpos, hnorm1, mul_one, hδlt]
  have hy'mem := hball hy'dist
  have hy'wide : y' ∈ wide (p.1 j) := hy'mem.1
  -- Show `y'` lies in `middle p (Real.exp (-1))`
  have hy'mid : g.c.endPt p j b y' ∈ g.c.middle p (Real.exp (-1)) := by
    rw [endPt_mem_middle_iff hg hp j b hy'wide (by linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)])]
    rw [box_mem_ann_exp_neg]
    by_cases ha : p.1 j = 0
    · refine ⟨?_, Or.inl ha⟩
      by_cases hle2 : y 1 ≤ 2
      · simp only [y', if_pos hle2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          planeDir_one_apply, ↓reduceIte, mul_one]; linarith
      · simp only [y', if_neg hle2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          planeDir_one_apply, ↓reduceIte, mul_one]; linarith
    · have hS4 : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      have hhi' : y 1 ≤ 6 * length (p.1 j) - 1 := hhi ha
      refine ⟨?_, Or.inr ?_⟩
      · by_cases hle2 : y 1 ≤ 2
        · simp only [y', if_pos hle2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planeDir_one_apply, ↓reduceIte, mul_one]; linarith
        · simp only [y', if_neg hle2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planeDir_one_apply, ↓reduceIte, mul_one]; linarith
      · by_cases hle2 : y 1 ≤ 2
        · simp only [y', if_pos hle2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planeDir_one_apply, ↓reduceIte, mul_one]; linarith
        · simp only [y', if_neg hle2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planeDir_one_apply, ↓reduceIte, mul_one]; linarith
  -- Show `y'` lies in `disks p 2`
  rcases hy'mem.2 with ⟨⟨p', z'⟩, ⟨hp', hz'⟩, hval⟩
  have hbase_eq : g.D.base p' = g.D.base p := by
    have h1 := (g.c.pos p' i z').property
    have h2 := (g.c.endPt p j b y').property
    exact h1.symm.trans (congrArg g.D.S.P.F.proj hval |>.trans h2)
  have hp'eq : p' = p := by
    have hlinv : LeftInvOn g.D.inv g.D.base g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    calc p' = g.D.inv (g.D.base p') := (hlinv hp').symm
      _ = g.D.inv (g.D.base p) := by rw [hbase_eq]
      _ = p := hlinv hp
  subst p'
  have hy'disk : g.c.endPt p j b y' ∈ g.c.disks p 2 :=
    ⟨i, z', hz', Subtype.ext hval⟩
  have hdisj : Disjoint (g.c.disks p 2) (g.c.middle p (Real.exp (-1))) :=
    (hg.2.1.2 p hp).2.2.1
  exact Set.disjoint_left.mp hdisj hy'disk hy'mid

/-! ### Symmetry and values of `g.flat`, `pregluedBubbleField`, and `glueBubble` -/

theorem flat_eq_old_left {p : g.D.P} {j : Fin g.D.N} {b : Bool} {q : ℝ × ℝ}
    (hq : p.1 j = 0 ∨ q.1 ≤ length (p.1 j) - 1) :
    g.flat p j b q = g.old j b q := by
  unfold G.flat
  by_cases ha : p.1 j = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    exact pregluedBubbleMap_eq_left (hq.resolve_left ha)

theorem flat_eq_zero_center {p : g.D.P} {j : Fin g.D.N} (ha : p.1 j ≠ 0) {b : Bool} {q : ℝ × ℝ}
    (h1 : length (p.1 j) ≤ q.1) (h2 : q.1 ≤ 5 * length (p.1 j)) :
    g.flat p j b q = 0 := by
  unfold G.flat
  simp only [ha, ↓reduceIte]
  rcases eq_or_lt_of_le h1 with heq | hlt
  · have hnot : ¬ (q.1 ≤ length (p.1 j) - 1) := by linarith
    simp only [pregluedBubbleMap, if_neg hnot, if_pos heq.symm.le]
    exact flattenEnd_eq_zero g.blend _ _ _ heq.le
  · exact pregluedBubbleMap_eq_center hlt h2

theorem flat_seam {p : g.D.P} {j : Fin g.D.N} (ha : p.1 j ≠ 0) (hS : 4 < length (p.1 j))
    (b : Bool) (q : ℝ × ℝ) :
    g.flat p j (!b) (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) q) = g.flat p j b q := by
  set S := length (p.1 j)
  set θ := twist (p.1 j)
  set q' := bubbleSeamPoint S θ q
  have hq'1 : q'.1 = 6 * S - q.1 := rfl
  have hq'inv : bubbleSeamPoint S θ q' = q := bubbleSeamPoint_involutive S θ q
  unfold G.flat
  simp only [ha, ↓reduceIte, Bool.not_not]
  show pregluedBubbleMap g.blend.χ S θ (g.old j (!b)) (g.old j b) q' =
    pregluedBubbleMap g.blend.χ S θ (g.old j b) (g.old j (!b)) q
  by_cases h1 : q.1 ≤ S - 1
  · rw [pregluedBubbleMap_eq_left h1]
    rcases lt_or_eq_of_le h1 with hlt | heq
    · rw [pregluedBubbleMap_eq_right (by linarith) (by linarith), hq'inv]
    · simp only [pregluedBubbleMap]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos (by linarith),
        hq'inv]
      exact flattenEnd_eq_self g.blend S q.1 _ h1
  · by_cases h2 : q.1 ≤ S
    · simp only [pregluedBubbleMap, if_neg h1, if_pos h2]
      rcases lt_or_eq_of_le h2 with hlt | heq
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos (by linarith),
          hq'inv]
      · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
        exact (flattenEnd_eq_zero g.blend S q.1 _ (by linarith)).symm
    · by_cases h3 : q.1 ≤ 5 * S
      · rw [pregluedBubbleMap_eq_center (by linarith) h3]
        rcases lt_or_eq_of_le h3 with hlt | heq
        · rw [pregluedBubbleMap_eq_center (by linarith) (by linarith)]
        · simp only [pregluedBubbleMap]
          rw [if_neg (by linarith), if_pos (by linarith)]
          exact flattenEnd_eq_zero g.blend S q'.1 _ (by linarith)
      · by_cases h4 : q.1 ≤ 5 * S + 1
        · simp only [pregluedBubbleMap, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          rcases lt_or_eq_of_le h4 with hlt | heq
          · rw [if_neg (by linarith), if_pos (by linarith)]
          · rw [if_pos (by linarith)]
            exact (flattenEnd_eq_self g.blend S q'.1 _ (by linarith)).symm
        · rw [pregluedBubbleMap_eq_left (by linarith : q'.1 ≤ S - 1),
            pregluedBubbleMap_eq_right (by linarith) (by linarith)]

/-- The neck field formula from `FiberSpaces.Insert` at `(p, blendEarly, ξ, j, b, y)`. -/
def neckVal (S : FiberSpaces g) (p : g.D.P) (blendEarly : Bool) (ξ : S.X 0)
    (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.V :=
  let a := p.1 j
  let n := S.fld 0 ξ (g.c.pair 0 j 0)
  let field := fun (d : Bool) (q : ℝ × ℝ) => S.fld 0 ξ (g.c.endPt 0 j d (plane q.1 q.2))
  let PT := fun (_ : ℝ) (x y : I.V) =>
    (g.tube.pt (g.tube.exp (g.node j) x) (g.tube.exp (g.node j) y)).toLinearMap
  let q := (y 1, y 0)
  if a = 0 then field b q
  else if blendEarly then
    pregluedBubbleField g.blend.χ (length a) (twist a) PT (g.old j b) (g.old j (!b))
      (field b) (field (!b)) n (g.flat p j b) q
  else
    let pushed := fun (d : Bool) (l : ℝ × ℝ) =>
      PT l.2 (g.old j d l) (g.flat p j d l) (field d l)
    glueBubble g.blend (length a) (twist a) (pushed b) (pushed (!b)) n q

theorem neckVal_add (S : FiberSpaces g) (p : g.D.P) (blendEarly : Bool)
    (ξ₁ ξ₂ : S.X 0) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :
    neckVal S p blendEarly (ξ₁ + ξ₂) j b y =
      neckVal S p blendEarly ξ₁ j b y + neckVal S p blendEarly ξ₂ j b y := by
  unfold neckVal
  by_cases ha : p.1 j = 0
  · simp [ha, map_add]
  · simp only [ha, ↓reduceIte]
    cases blendEarly
    · simp only [Bool.false_eq_true, ↓reduceIte, glueBubble, glueValues, map_add]
      split_ifs <;> (simp [map_add, smul_add, smul_sub]; try abel)
    · simp only [↓reduceIte, pregluedBubbleField, map_add]
      split_ifs <;> (simp [map_add, smul_add]; try abel)

theorem neckVal_smul (S : FiberSpaces g) (p : g.D.P) (blendEarly : Bool)
    (c : ℝ) (ξ : S.X 0) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :
    neckVal S p blendEarly (c • ξ) j b y = c • neckVal S p blendEarly ξ j b y := by
  have hsmul : ∀ q, S.fld 0 (c • ξ) q = c • S.fld 0 ξ q := fun q => by
    rw [map_smul]; rfl
  unfold neckVal
  by_cases ha : p.1 j = 0
  · simp [ha, hsmul]
  · simp only [ha, ↓reduceIte]
    cases blendEarly
    · simp only [Bool.false_eq_true, ↓reduceIte, glueBubble, glueValues, hsmul]
      split_ifs
      all_goals (try simp [map_smul])
      all_goals (try module)
    · simp only [↓reduceIte, pregluedBubbleField, hsmul]
      split_ifs
      all_goals (try simp [map_smul])
      all_goals (try module)

theorem old_add_int (hg : g.Good) (j : Fin g.D.N) (b : Bool) {q : ℝ × ℝ}
    (hq : -1 / 4 < q.1) (k : ℤ) :
    g.old j b (q.1, q.2 + k) = g.old j b q := by
  unfold G.old
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hy : plane q.1 q.2 ∈ wide ((0 : g.D.P).1 j) := ⟨by simpa using hq, Or.inl rfl⟩
  rw [plane_add_int, endPt_add_int hg h0 j b hy k]

theorem flat_add_int (hg : g.Good) (p : g.D.P) (j : Fin g.D.N)
    (b : Bool) {q : ℝ × ℝ} (hq : plane q.1 q.2 ∈ wide (p.1 j)) (k : ℤ) :
    g.flat p j b (q.1, q.2 + k) = g.flat p j b q := by
  unfold G.flat
  by_cases ha : p.1 j = 0
  · simp only [ha, ↓reduceIte]
    exact old_add_int hg j b (by simpa using hq.1) k
  · simp only [ha, ↓reduceIte]
    have hq2 : q.1 < 6 * length (p.1 j) + 1 / 4 := by
      have := hq.2.resolve_left ha; simpa using this
    have hq1 : -1 / 4 < q.1 := by simpa using hq.1
    have hseam : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (q.1, q.2 + k) =
        (6 * length (p.1 j) - q.1, (twist (p.1 j) - q.2) + (-k : ℤ)) := by
      simp [bubbleSeamPoint, bubbleSeam]; ring
    have hold_s : g.old j (!b) (6 * length (p.1 j) - q.1, (twist (p.1 j) - q.2) + (-k : ℤ)) =
        g.old j (!b) (6 * length (p.1 j) - q.1, twist (p.1 j) - q.2) :=
      old_add_int hg j (!b) (q := (6 * length (p.1 j) - q.1, twist (p.1 j) - q.2)) (by linarith) (-k)
    simp only [pregluedBubbleMap, flattenEnd]
    split_ifs
    · exact old_add_int hg j b hq1 k
    · rw [old_add_int hg j b hq1 k]
    · rfl
    · rw [hseam, hold_s]; rfl
    · rw [hseam, hold_s]; rfl

theorem neckVal_add_int (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (_hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (k : ℤ) :
    neckVal S p blendEarly ξ j b (y + (k : ℝ) • planeDir 0) = neckVal S p blendEarly ξ j b y := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : (y + (k : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have h0c : (y + (k : ℝ) • planeDir 0) 0 = y 0 + k := by simp [planeDir, EuclideanSpace.single_apply]
  have hfield : ∀ (d : Bool) (s t : ℝ), -1 / 4 < s → ∀ m : ℤ,
      S.fld 0 ξ (g.c.endPt 0 j d (plane s (t + m))) =
        S.fld 0 ξ (g.c.endPt 0 j d (plane s t)) := by
    intro d s t hs m
    rw [plane_add_int, endPt_add_int hg h0 j d ⟨by simpa using hs, Or.inl rfl⟩ m]
  unfold neckVal
  rw [h1, h0c]
  by_cases ha : p.1 j = 0
  · simp only [ha, ↓reduceIte]
    exact hfield b (y 1) (y 0) hy.1 k
  · have hq2 : y 1 < 6 * length (p.1 j) + 1 / 4 := hy.2.resolve_left ha
    have hseam : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0 + k) =
        (6 * length (p.1 j) - y 1, (twist (p.1 j) - y 0) + (-k : ℤ)) := by
      simp [bubbleSeamPoint, bubbleSeam]; ring
    have hflat_y : g.flat p j b (y 1, y 0 + k) = g.flat p j b (y 1, y 0) :=
      flat_add_int hg p j b (q := (y 1, y 0)) (by rw [plane_eta]; exact hy) k
    have hflat_seam : g.flat p j (!b) (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0 + k)) =
        g.flat p j (!b) (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0)) := by
      rw [hseam]
      exact flat_add_int hg p j (!b) (q := (6 * length (p.1 j) - y 1, twist (p.1 j) - y 0)) (by
        have hs := seam_mem_wide ha hy
        simpa [seam, plane] using hs) (-k)
    simp only [ha, ↓reduceIte]
    cases blendEarly
    · simp only [Bool.false_eq_true, ↓reduceIte, glueBubble, glueValues]
      rw [hfield b (y 1) (y 0) hy.1 k, old_add_int hg j b (q := (y 1, y 0)) hy.1 k, hflat_y]
      rw [hflat_seam, hseam, hfield (!b) _ _ (by linarith) (-k),
        old_add_int hg j (!b) (q := (6 * length (p.1 j) - y 1, twist (p.1 j) - y 0)) (by linarith) (-k)]
      rfl
    · simp only [↓reduceIte, pregluedBubbleField]
      rw [hfield b (y 1) (y 0) hy.1 k, old_add_int hg j b (q := (y 1, y 0)) hy.1 k, hflat_y]
      rw [hseam, hfield (!b) _ _ (by linarith) (-k),
        old_add_int hg j (!b) (q := (6 * length (p.1 j) - y 1, twist (p.1 j) - y 0)) (by linarith) (-k)]
      rfl

theorem neckVal_seam (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    (y : PlaneCoord) :
    neckVal S p blendEarly ξ j (!b) (seam (p.1 j) y) = neckVal S p blendEarly ξ j b y := by
  set S' := length (p.1 j) with hS'_def
  set θ := twist (p.1 j) with hθ_def
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  unfold neckVal
  simp only [ha, ↓reduceIte, Bool.not_not, ← hS'_def, ← hθ_def]
  have hseam_q : (seam (p.1 j) y 1, seam (p.1 j) y 0) = bubbleSeamPoint S' θ (y 1, y 0) := rfl
  have hinv : bubbleSeamPoint S' θ (bubbleSeamPoint S' θ (y 1, y 0)) = (y 1, y 0) :=
    bubbleSeamPoint_involutive S' θ (y 1, y 0)
  rw [hseam_q]
  cases blendEarly
  · simp only [Bool.false_eq_true, ↓reduceIte, glueBubble, glueValues, hinv]
    change (if 6 * S' - y 1 ≤ 2 * S' then _ else if 4 * S' ≤ 6 * S' - y 1 then _ else _) =
      (if y 1 ≤ 2 * S' then _ else if 4 * S' ≤ y 1 then _ else _)
    by_cases h1 : y 1 ≤ 2 * S'
    · rw [if_pos h1, if_neg (by linarith), if_pos (by linarith)]
    · by_cases h2 : 4 * S' ≤ y 1
      · rw [if_neg h1, if_pos h2, if_pos (by linarith)]
      · rw [if_neg h1, if_neg h2, if_neg (by linarith), if_neg (by linarith)]
        have hq'1 : (bubbleSeamPoint S' θ (y 1, y 0)).1 = 6 * S' - y 1 := rfl
        rw [hq'1]
        have heq1 : 4 * S' - (6 * S' - (6 * S' - y 1)) = 4 * S' - y 1 := by ring
        rw [heq1]
        abel
  · simp only [↓reduceIte, pregluedBubbleField, hinv]
    have hflat_symm : g.flat p j (!b) (bubbleSeamPoint S' θ (y 1, y 0)) = g.flat p j b (y 1, y 0) :=
      flat_seam ha hS b (y 1, y 0)
    rw [hflat_symm]
    have hq'1 : (bubbleSeamPoint S' θ (y 1, y 0)).1 = 6 * S' - y 1 := rfl
    rw [hq'1]
    by_cases h1 : y 1 ≤ S' - 1
    · rw [if_pos h1]
      rcases lt_or_eq_of_le h1 with hlt | heq
      · repeat' rw [if_neg (by linarith)]
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
        rw [flat_eq_old_left (Or.inr h1)]
        exact hpt_self _ _
    · by_cases h2 : y 1 ≤ S'
      · rw [if_neg h1, if_pos h2]
        rcases lt_or_eq_of_le h2 with hlt | heq
        · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
        · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
            if_neg (by linarith), if_pos (by linarith)]
          have hχ0 : g.blend.χ (y 1 - S') = 0 := g.blend.zero_of_nonpos _ (by linarith)
          simp [hχ0]
      · by_cases h3 : y 1 ≤ S' + 1
        · rw [if_neg h1, if_neg h2, if_pos h3]
          rcases lt_or_eq_of_le h3 with hlt | heq
          · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
              if_neg (by linarith), if_pos (by linarith)]
          · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
              if_pos (by linarith)]
            have hχ1 : g.blend.χ (y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
            simp [hχ1]
        · by_cases h4 : y 1 ≤ 5 * S' - 1
          · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            rcases lt_or_eq_of_le h4 with hlt | heq
            · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
                if_pos (by linarith)]
            · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
              have hχ1 : g.blend.χ (6 * S' - y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
              simp [hχ1]
          · by_cases h5 : y 1 ≤ 5 * S'
            · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
              rcases lt_or_eq_of_le h5 with hlt | heq
              · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
              · rw [if_neg (by linarith), if_pos (by linarith)]
                have hχ0 : g.blend.χ (6 * S' - y 1 - S') = 0 := g.blend.zero_of_nonpos _ (by linarith)
                simp [hχ0]
            · by_cases h6 : y 1 ≤ 5 * S' + 1
              · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
                rcases lt_or_eq_of_le h6 with hlt | heq
                · rw [if_neg (by linarith), if_pos (by linarith)]
                · rw [if_pos (by linarith)]
                  have hflat' : g.flat p j b (y 1, y 0) = g.old j (!b) (bubbleSeamPoint S' θ (y 1, y 0)) := by
                    rw [← hflat_symm, flat_eq_old_left (Or.inr (by linarith))]
                  rw [hflat']
                  exact (hpt_self _ _).symm
              · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                  if_pos (by linarith)]

theorem neckVal_eq_old_left (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : p.1 j = 0 ∨ y 1 ≤ length (p.1 j) - 1) :
    neckVal S p blendEarly ξ j b y = S.fld 0 ξ (g.c.endPt 0 j b y) := by
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  unfold neckVal
  by_cases ha : p.1 j = 0
  · simp [ha]
  · have hle : y 1 ≤ length (p.1 j) - 1 := hy.resolve_left ha
    have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    simp only [ha, ↓reduceIte]
    cases blendEarly
    · simp only [Bool.false_eq_true, ↓reduceIte, glueBubble, glueValues,
        if_pos (show y 1 ≤ 2 * length (p.1 j) by linarith)]
      rw [flat_eq_old_left (Or.inr hle)]
      simp [hpt_self]
    · simp only [↓reduceIte, pregluedBubbleField, if_pos hle, plane_eta]

/-! ### Pointwise definition of `insertedField` -/

open Classical in
/-- Pointwise inserted field on `g.D.C p`. -/
def insertedField (S : FiberSpaces g) (p : g.D.P) (blendEarly : Bool) (ξ : S.X 0) : g.Field p :=
  fun q =>
    if h1 : ∃ i z, z ∈ disk 2 ∧ g.c.pos p i z = q then
      let i := h1.choose
      let z := h1.choose_spec.choose
      S.fld 0 ξ (g.c.pos 0 i z)
    else if h2 : ∃ j, p.1 j = 0 ∧ q = g.c.pair p j 0 then
      S.fld 0 ξ (g.c.pair 0 h2.choose 0)
    else if h3 : ∃ j b y, valid (p.1 j) (y 1) ∧ g.c.endPt p j b y = q then
      let j := h3.choose
      let b := h3.choose_spec.choose
      let y := h3.choose_spec.choose_spec.choose
      neckVal S p blendEarly ξ j b y
    else 0

theorem insertedField_pos (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) :
    insertedField S p blendEarly ξ (g.c.pos p i z) = S.fld 0 ξ (g.c.pos 0 i z) := by
  classical
  have h1 : ∃ i' z', z' ∈ disk 2 ∧ g.c.pos p i' z' = g.c.pos p i z := ⟨i, z, hz, rfl⟩
  unfold insertedField
  rw [dif_pos h1]
  dsimp only
  have hspec := h1.choose_spec.choose_spec
  have hcompat := (hg.2.1.2 p hp).2.2.2.2.1 h1.choose h1.choose_spec.choose hspec.1 i z hz
  rw [hcompat.mp hspec.2]

theorem insertedField_coreField (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) :
    g.coreField p (insertedField S p blendEarly ξ) i z = g.coreField 0 (S.fld 0 ξ) i z := by
  unfold G.coreField
  rw [insertedField_pos hg S hp blendEarly ξ i hz]

theorem insertedField_pair_zero (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (j : Fin g.D.N) (ha : p.1 j = 0) :
    insertedField S p blendEarly ξ (g.c.pair p j 0) = S.fld 0 ξ (g.c.pair 0 j 0) := by
  classical
  have hnot1 : ¬ ∃ i z, z ∈ disk 2 ∧ g.c.pos p i z = g.c.pair p j 0 := by
    rintro ⟨i, z, hz, heq⟩
    have hreg : (g.c.pos p i z).val ∈ g.D.reg := ((hg.2.1.2 p hp).2.2.2.1 i).2 z hz |>.1
    have hsing : (g.c.pair p j 0).val ∉ g.D.reg :=
      ((hg.2.2.1.2 p hp).1 (g.c.pair p j 0)).mpr ⟨j, ha, rfl⟩
    exact hsing (heq ▸ hreg)
  have h2 : ∃ j', p.1 j' = 0 ∧ g.c.pair p j 0 = g.c.pair p j' 0 := ⟨j, ha, rfl⟩
  unfold insertedField
  rw [dif_neg hnot1, dif_pos h2]
  have hspec := h2.choose_spec
  have hjeq : h2.choose = j := by
    by_contra hne
    have hdisj := (hg.2.2.1.2 p hp).2.1 h2.choose j hne
    have h0_1 : (0 : ℂ × ℂ) ∈ ann (p.1 h2.choose) 2 := by simp [ann, hspec.1]
    have h0_2 : (0 : ℂ × ℂ) ∈ ann (p.1 j) 2 := by simp [ann, ha]
    exact Set.disjoint_left.mp hdisj ⟨0, h0_1, hspec.2.symm⟩ ⟨0, h0_2, rfl⟩
  rw [hjeq]

theorem insertedField_endPt (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : valid (p.1 j) (y 1)) :
    insertedField S p blendEarly ξ (g.c.endPt p j b y) = neckVal S p blendEarly ξ j b y := by
  classical
  have hyw : y ∈ wide (p.1 j) := valid_mem_wide hy
  unfold insertedField
  by_cases h1 : ∃ i z, z ∈ disk 2 ∧ g.c.pos p i z = g.c.endPt p j b y
  · rw [dif_pos h1]
    dsimp only
    set i := h1.choose
    set z := h1.choose_spec.choose
    have hz : z ∈ disk 2 := h1.choose_spec.choose_spec.1
    have heq : g.c.pos p i z = g.c.endPt p j b y := h1.choose_spec.choose_spec.2
    rcases overlap_lt_one hg hp hz hyw heq with hlt | ⟨ha, hgt⟩
    · have hcompat := (hg.2.1.2 p hp).2.2.2.2.2.1 i z hz j b y ⟨by linarith [hy.1], hlt⟩
      have h0eq : g.c.pos 0 i z = g.c.endPt 0 j b y := hcompat.mp heq
      rw [h0eq]
      have hle : p.1 j = 0 ∨ y 1 ≤ length (p.1 j) - 1 := by
        by_cases ha : p.1 j = 0
        · exact Or.inl ha
        · have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
          exact Or.inr (by linarith)
      exact (neckVal_eq_old_left hg S hp blendEarly ξ j b hle).symm
    · have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      set y' := seam (p.1 j) y
      have hy'1 : y' 1 ∈ Ioo (-(1 : ℝ) / 4) 1 := by
        have hle6 : y 1 ≤ 6 * length (p.1 j) := hy.2.resolve_left ha
        exact ⟨by simp only [y', seam_apply_one]; linarith,
          by simp only [y', seam_apply_one]; linarith⟩
      have heq' : g.c.pos p i z = g.c.endPt p j (!b) y' := heq.trans (endPt_seam hg hp j ha b hyw)
      have hcompat := (hg.2.1.2 p hp).2.2.2.2.2.1 i z hz j (!b) y' hy'1
      have h0eq : g.c.pos 0 i z = g.c.endPt 0 j (!b) y' := hcompat.mp heq'
      rw [h0eq, ← neckVal_seam hg S hp blendEarly ξ j ha b y]
      exact (neckVal_eq_old_left hg S hp blendEarly ξ j (!b) (Or.inr (by linarith [hy'1.2]))).symm
  · rw [dif_neg h1]
    have hnot2 : ¬ ∃ j', p.1 j' = 0 ∧ g.c.endPt p j b y = g.c.pair p j' 0 := by
      rintro ⟨j', ha', heq⟩
      have hreg : (g.c.endPt p j b y).val ∈ g.D.reg :=
        (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyw |>.2.1
      have hsing : (g.c.pair p j' 0).val ∉ g.D.reg :=
        ((hg.2.2.1.2 p hp).1 (g.c.pair p j' 0)).mpr ⟨j', ha', rfl⟩
      exact hsing (heq ▸ hreg)
    rw [dif_neg hnot2]
    have h3 : ∃ j' b' y', valid (p.1 j') (y' 1) ∧ g.c.endPt p j' b' y' = g.c.endPt p j b y :=
      ⟨j, b, y, hy, rfl⟩
    rw [dif_pos h3]
    dsimp only
    have hcompat_end : ∀ (j' : Fin g.D.N) (b' : Bool) (y' : PlaneCoord),
        valid (p.1 j') (y' 1) → g.c.endPt p j' b' y' = g.c.endPt p j b y →
        neckVal S p blendEarly ξ j' b' y' = neckVal S p blendEarly ξ j b y := by
      intro j' b' y' hy' heq
      have hy'w : y' ∈ wide (p.1 j') := valid_mem_wide hy'
      have hend1 : g.c.endPt p j' b' y' = g.c.pair p j' (box (p.1 j') b' y') :=
        (((hg.2.2.1.2 p hp).2.2 j').2.2.2 b').2 y' hy'w |>.1
      have hend2 : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
        (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyw |>.1
      have hjeq : j' = j := by
        by_contra hne
        have hdisj := (hg.2.2.1.2 p hp).2.1 j' j hne
        exact Set.disjoint_left.mp hdisj
          ⟨box (p.1 j') b' y', box_mem_ann_two hy'w, hend1.symm.trans heq⟩
          ⟨box (p.1 j) b y, box_mem_ann_two hyw, hend2.symm⟩
      subst j'
      have hbox : box (p.1 j) b' y' = box (p.1 j) b y :=
        pair_inj_on_ann hg hp j (box_mem_ann_two hy'w) (box_mem_ann_two hyw)
          (hend1.symm.trans (heq.trans hend2))
      by_cases hbb : b' = b
      · subst b'
        have hdisc : disc y' = disc y := by
          cases b
          · exact congrArg Prod.snd hbox
          · exact congrArg Prod.fst hbox
        obtain ⟨h1eq, k, h0eq⟩ := (disc_eq_iff y' y).mp hdisc
        have hy'eq : y' = y + (k : ℝ) • planeDir 0 := by
          ext idx; fin_cases idx
          · simp [planeDir, EuclideanSpace.single_apply, h0eq]
          · simp [planeDir, EuclideanSpace.single_apply, h1eq]
        rw [hy'eq]
        exact neckVal_add_int hg S hp blendEarly ξ j b hyw k
      · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
        subst b'
        have ha : p.1 j ≠ 0 := by
          intro ha0
          have h0 : disc y = 0 := by
            cases b <;> [exact (congrArg Prod.snd hbox).symm.trans (by simp [box, ha0]);
              exact (congrArg Prod.fst hbox).symm.trans (by simp [box, ha0])]
          exact disc_ne_zero y h0
        have hdisc : disc y' = disc (seam (p.1 j) y) := by
          rw [disc_seam ha]
          cases b
          · exact congrArg Prod.fst hbox
          · exact congrArg Prod.snd hbox
        obtain ⟨h1eq, k, h0eq⟩ := (disc_eq_iff y' (seam (p.1 j) y)).mp hdisc
        have hy'eq : y' = seam (p.1 j) y + (k : ℝ) • planeDir 0 := by
          ext idx; fin_cases idx
          · simp [planeDir, EuclideanSpace.single_apply, h0eq]
          · simp [planeDir, EuclideanSpace.single_apply, h1eq]
        rw [hy'eq, neckVal_add_int hg S hp blendEarly ξ j (!b) (seam_mem_wide ha hyw) k,
          neckVal_seam hg S hp blendEarly ξ j ha b y]
    exact hcompat_end h3.choose h3.choose_spec.choose h3.choose_spec.choose_spec.choose
      h3.choose_spec.choose_spec.choose_spec.1 h3.choose_spec.choose_spec.choose_spec.2

/-- On the open collar `y 1 ∈ (-1/4, 0)`, `g.c.endPt p j b y` lies in `g.c.disks p 1`,
so both `insertedField` and `g.u p` agree with their `p = 0` values. -/
theorem endPt_mem_disks_left (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy1 : -1 / 4 < y 1) (hy2 : y 1 < 0) :
    ∃ i z, z ∈ disk 1 ∧ g.c.pos p i z = g.c.endPt p j b y ∧ g.c.pos 0 i z = g.c.endPt 0 j b y := by
  have hyw : y ∈ wide (p.1 j) := by
    refine ⟨hy1, ?_⟩
    by_cases ha : p.1 j = 0
    · exact Or.inl ha
    · have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      exact Or.inr (by linarith)
  have hnotmid : g.c.endPt p j b y ∉ g.c.middle p (Real.exp (-1 / 4)) := by
    rw [endPt_mem_middle_iff hg hp j b hyw (by linarith [Real.exp_lt_one_iff.mpr (show (-1 / 4 : ℝ) < 0 by norm_num)])]
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, box_mem_ann_exp_neg]
    intro ⟨h, _⟩; linarith
  have hdisk : g.c.endPt p j b y ∈ g.c.disks p 1 := (hg.2.1.2 p hp).2.1 hnotmid
  rcases hdisk with ⟨i, z, hz, heq⟩
  have hz2 : z ∈ disk 2 := by
    simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  have h0eq := ((hg.2.1.2 p hp).2.2.2.2.2.1 i z hz2 j b y ⟨hy1, by linarith⟩).mp heq
  exact ⟨i, z, hz, heq, h0eq⟩

theorem neckField_eq_zero_left (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy1 : -1 / 4 < y 1) (hy2 : y 1 < 0) :
    g.neckField p (insertedField S p blendEarly ξ) j b y = g.neckField 0 (S.fld 0 ξ) j b y := by
  obtain ⟨i, z, hz, hp_eq, h0_eq⟩ := endPt_mem_disks_left hg hp j b hy1 hy2
  have hz2 : z ∈ disk 2 := by simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  have hu : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [← hp_eq, ← h0_eq]
    exact (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz2
  have hw : insertedField S p blendEarly ξ (g.c.endPt p j b y) = S.fld 0 ξ (g.c.endPt 0 j b y) := by
    rw [← hp_eq, ← h0_eq]
    exact insertedField_pos hg S hp blendEarly ξ i hz2
  unfold G.neckField G.anchored
  rw [hu, hw]

theorem neckField_eq_zero_of_param_zero (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (ξ : S.X 0) (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckField p (insertedField S p blendEarly ξ) j b y = g.neckField 0 (S.fld 0 ξ) j b y := by
  by_cases hneg : y 1 < 0
  · exact neckField_eq_zero_left hg S hp blendEarly ξ j b hy.1 hneg
  · push_neg at hneg
    have hval : valid (p.1 j) (y 1) := ⟨hneg, Or.inl ha⟩
    have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hneg, Or.inl rfl⟩
    have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval |>.1
    have hu0 := ((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 b y hval0 |>.1
    have hu : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
      rw [hup, hu0, flat_eq_old_left (Or.inl ha), flat_eq_old_left (Or.inl rfl)]
    have hw : insertedField S p blendEarly ξ (g.c.endPt p j b y) = S.fld 0 ξ (g.c.endPt 0 j b y) := by
      rw [insertedField_endPt hg S hp blendEarly ξ j b hval,
        neckVal_eq_old_left hg S hp blendEarly ξ j b (Or.inl ha)]
    unfold G.neckField G.anchored
    rw [hu, hw]

theorem insertedField_add (S : FiberSpaces g) (p : g.D.P)
    (blendEarly : Bool) (ξ₁ ξ₂ : S.X 0) :
    insertedField S p blendEarly (ξ₁ + ξ₂) =
      insertedField S p blendEarly ξ₁ + insertedField S p blendEarly ξ₂ := by
  classical
  ext q
  simp only [Pi.add_apply]
  unfold insertedField
  split_ifs with h1 h2 h3
  · simp [map_add]
  · simp [map_add]
  · exact neckVal_add S p blendEarly ξ₁ ξ₂ _ _ _
  · simp

theorem insertedField_smul (S : FiberSpaces g) (p : g.D.P)
    (blendEarly : Bool) (c : ℝ) (ξ : S.X 0) :
    insertedField S p blendEarly (c • ξ) = c • insertedField S p blendEarly ξ := by
  classical
  ext q
  simp only [Pi.smul_apply]
  unfold insertedField
  split_ifs with h1 h2 h3
  · simp [map_smul]
  · simp [map_smul]
  · exact neckVal_smul S p blendEarly c ξ _ _ _
  · simp

theorem insertedField_tip (hg : g.Good) (S : FiberSpaces g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) {ξ : S.X 0}
    (htip0 : ∀ i, S.fld 0 ξ (g.tip 0 i) ∈ g.D.S.stab.D.tangent (g.u 0 (g.tip 0 i)))
    (i : Fin g.D.S.stab.ℓ) :
    insertedField S p blendEarly ξ (g.tip p i) ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i)) := by
  have hcore : g.tip p i ∈ g.c.core p := (hg.2.1.2 p hp).2.2.2.2.2.2.2 (Fin.natAdd I.n i)
  have hnotmid : g.tip p i ∉ g.c.middle p (Real.exp (-1 / 4)) := by
    intro hmem
    apply hcore
    rcases hmem with ⟨j, z, hz, heq⟩
    have hexp : Real.exp (-1 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact ⟨j, z, ⟨hz.1, lt_trans hz.2.1 hexp, lt_trans hz.2.2 hexp⟩, heq⟩
  obtain ⟨k, z, hz1, heq⟩ := (hg.2.1.2 p hp).2.1 hnotmid
  have hz2 : z ∈ disk 2 := by simp only [disk, Metric.mem_ball] at hz1 ⊢; linarith
  have h0eq : g.c.pos 0 k z = g.tip 0 i := by
    apply Subtype.ext
    exact ((hg.2.1.2 p hp).2.2.2.2.2.2.1 k z hz2 (Fin.natAdd I.n i)).mp (congrArg Subtype.val heq)
  have hu : g.u p (g.tip p i) = g.u 0 (g.tip 0 i) := by
    rw [← heq, ← h0eq]
    exact (hg.2.2.2.2.1.2.2 p hp).2.1 k z hz2
  have hw : insertedField S p blendEarly ξ (g.tip p i) = S.fld 0 ξ (g.tip 0 i) := by
    rw [← heq, ← h0eq]
    exact insertedField_pos hg S hp blendEarly ξ k hz2
  rw [hu, hw]
  exact htip0 i

end Geom

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
