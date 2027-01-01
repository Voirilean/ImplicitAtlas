import Mathlib
import ImplicitAtlas.Impl.Full.AN.LocalEquations.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.Support

/-!
# Pointwise Nonlinear Residual Identities on Left and Middle Regions

Establishes the pointwise identities for `g.neckForm p (w.form p ((w.f p).F (t • w.pre p x)))`
on the left (`0 < y 1 < S - 1`) and middle (`S + 1 < y 1 < 5S - 1`) open regions outside
`transitionBands S`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidual ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp

local instance (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

/-! ### 1. Complex structure relation and middle-collar membership -/

lemma cyl_j_rel {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (d : Bool)
    {y₀ : PlaneCoord} (hwide : y₀ ∈ wide (p.1 j)) (a : Fin 2) :
    (g.D.norm p).surface.j (g.c.cyl p j d y₀) (g.deriv p (g.c.cyl p j d) y₀ (planeDir a)) =
      cst a • g.deriv p (g.c.cyl p j d) y₀ (planeDir (1 - a)) := by
  have hN := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 d).2 y₀ hwide
  have h2π : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd0 : g.deriv p (g.c.cyl p j d) y₀ (planeDir 0) =
      (2 * Real.pi) • (Complex.I * g.deriv p (g.c.cyl p j d) y₀ (planeDir 1)) := hN.2.2.2.1
  rcases (by omega : a = 0 ∨ a = 1) with h | h <;> rw [h]
  · show Complex.I * g.deriv p (g.c.cyl p j d) y₀ (planeDir 0) =
      (-(2 * Real.pi)) • g.deriv p (g.c.cyl p j d) y₀ (planeDir 1)
    rw [hd0]; simp only [Complex.real_smul]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · show Complex.I * g.deriv p (g.c.cyl p j d) y₀ (planeDir 1) =
      (2 * Real.pi)⁻¹ • g.deriv p (g.c.cyl p j d) y₀ (planeDir 0)
    rw [hd0, inv_smul_smul₀ h2π]

lemma endPt_mem_middle_one {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (d : Bool)
    {y₀ : PlaneCoord} (hpos : 0 < y₀ 1) (hhi : p.1 j = 0 ∨ y₀ 1 < 6 * length (p.1 j)) :
    (g.D.norm p).ν (g.c.cyl p j d y₀) ∈ g.c.middle p 1 := by
  have hwide : y₀ ∈ wide (p.1 j) := ⟨by linarith, hhi.imp id (fun h => by linarith)⟩
  refine (endPt_mem_middle_iff hg hp j d hwide one_le_two).mpr ?_
  have h := (box_mem_ann_exp_neg (a := p.1 j) (b := d) (y := y₀) (r := 0)).mpr
    ⟨hpos, hhi.imp_right (fun h => by linarith)⟩
  rwa [neg_zero, Real.exp_zero] at h

/-! ### 2. Left region (`0 < y 1 < S - 1`) -/

private lemma u_eq_central_left {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {y : PlaneCoord} (hpos : 0 < y 1) (hlt : y 1 < length (p.1 j) - 1) :
    g.u p (g.c.endPt p j true y) = g.u 0 (g.c.endPt 0 j true y) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hp_eq := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 true y ⟨hpos.le, Or.inr (by linarith)⟩ |>.1
  have h0_eq := ((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 true y ⟨hpos.le, Or.inl rfl⟩ |>.1
  have hflat : g.flat p j true (y 1, y 0) = g.flat 0 j true (y 1, y 0) := by
    simp only [G.flat, ha, Prod.fst_zero, Pi.zero_apply, ↓reduceIte]
    exact pregluedBubbleMap_eq_left hlt.le
  rw [hp_eq, h0_eq, hflat]

private lemma tuple_map_eq_central_left {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x)) (t : ℝ)
    {y : PlaneCoord} (hpos : 0 < y 1) (hlt : y 1 < length (p.1 j) - 1) :
    (w.tuple p (t • w.pre p x)).map (g.c.endPt p j true y) =
      (w.tuple 0 (t • x.val)).map (g.c.endPt 0 j true y) := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hu := u_eq_central_left hg hp ha hpos hlt
  have hfld : w.fld p (w.pre p x) (g.c.endPt p j true y) =
      w.fld 0 x.val (g.c.endPt 0 j true y) := by
    have h := (hins.2.2 j).2 true y ⟨hpos.le, Or.inr (by linarith)⟩
    simp only [ha, ↓reduceIte, pregluedBubbleField, hlt.le, plane_eta] at h
    exact h
  simp only [W.tuple, _root_.map_smul, Pi.smul_apply, hu, hfld]

lemma neckForm_eq_central_left_at_t {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hSp_p : w.SpacesAt p) (hSp_0 : w.SpacesAt 0)
    {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x))
    {y₀ : PlaneCoord} (hpos : 0 < y₀ 1) (hlt : y₀ 1 < length (p.1 j) - 1)
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) {t : ℝ}
    (hdom_p : t • w.pre p x ∈ w.dom p) (hres_p : w.ResidueAt p (t • w.pre p x) ((w.f p).F (t • w.pre p x)))
    (hdom_0 : t • x.val ∈ w.dom 0) (hres_0 : w.ResidueAt 0 (t • x.val) ((w.f 0).F (t • x.val)))
    (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y₀ l =
      g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j true y₀ l := by
  letI := I.J.ac.manifold
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hwide_p : y₀ ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  have hwide_0 : y₀ ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl rfl⟩
  have hNp := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y₀ hwide_p
  have hN0 := (((hg.2.2.1.2 0 h0).2.2 j).2.2.2 true).2 y₀ hwide_0
  have hcyl_p : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀ :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).1.contMDiffAt
      ((wide_open _).mem_nhds hwide_p)).mdifferentiableAt (by simp)
  have hcyl_0 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j true) y₀ :=
    ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 true).1.contMDiffAt
      ((wide_open _).mem_nhds hwide_0)).mdifferentiableAt (by simp)
  have hu_p_md := tuple_map_mdifferentiableAt_neck hg hp hSp_p ha hdom_p ⟨hpos, by linarith⟩ hy0_lo hy0_hi
  have hu_0_md := tuple_map_mdifferentiableAt_end hg hSp_0 (j := j) hdom_0 true hpos hy0_lo hy0_hi
  have hU_open : IsOpen {y : PlaneCoord | 0 < y 1 ∧ y 1 < length (p.1 j) - 1} :=
    (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hloc_eq : (fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j true y))) =ᶠ[𝓝 y₀]
      (fun y => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j true y))) := by
    filter_upwards [hU_open.mem_nhds ⟨hpos, hlt⟩] with y hy
    exact tuple_map_eq_central_left hg hp ha hins t hy.1 hy.2
  have hdu_eq : ∀ e : PlaneCoord,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν z)) (g.c.cyl p j true y₀)
        (g.deriv p (g.c.cyl p j true) y₀ e) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν z)) (g.c.cyl 0 j true y₀)
        (g.deriv 0 (g.c.cyl 0 j true) y₀ e) := fun e => by
    have hc_p := mfderiv_comp y₀ hu_p_md hcyl_p
    have hc_0 := mfderiv_comp y₀ hu_0_md hcyl_0
    have hmf := hloc_eq.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, I.V))
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) _ (g.c.cyl p j true y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀) e =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) _ (g.c.cyl 0 j true y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j true) y₀) e
    rw [← hc_p, ← hc_0]; exact DFunLike.congr_fun hmf e
  have hmid_p := endPt_mem_middle_one hg hp j true hpos (Or.inr (by linarith))
  have hmid_0 := endPt_mem_middle_one hg h0 j true hpos (Or.inl rfl)
  have hu_eq := u_eq_central_left hg hp ha hpos hlt
  have htmap_eq := tuple_map_eq_central_left hg hp ha hins t hpos hlt
  obtain ⟨_, _, hform_p⟩ := hres_p
  obtain ⟨_, _, hform_0⟩ := hres_0
  have hfp := hform_p (g.c.cyl p j true y₀) hNp.2.1 (g.deriv p (g.c.cyl p j true) y₀ (planeDir l.1))
  have hf0 := hform_0 (g.c.cyl 0 j true y₀) hN0.2.1 (g.deriv 0 (g.c.cyl 0 j true) y₀ (planeDir l.1))
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply,
    cyl_j_rel hg hp j true hwide_p l.1, ContinuousLinearMap.map_smul, pullback_zero hg hp hmid_p] at hfp
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply,
    cyl_j_rel hg h0 j true hwide_0 l.1, ContinuousLinearMap.map_smul, pullback_zero hg h0 hmid_0] at hf0
  have hform_eq : w.form p ((w.f p).F (t • w.pre p x)) (g.c.cyl p j true y₀)
      (g.deriv p (g.c.cyl p j true) y₀ (planeDir l.1)) =
      w.form 0 ((w.f 0).F (t • x.val)) (g.c.cyl 0 j true y₀)
        (g.deriv 0 (g.c.cyl 0 j true) y₀ (planeDir l.1)) := by
    have hu_eq' : g.u p ((g.D.norm p).ν (g.c.cyl p j true y₀)) =
        g.u 0 ((g.D.norm 0).ν (g.c.cyl 0 j true y₀)) := hu_eq
    have htmap_eq' : (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j true y₀)) =
        (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j true y₀)) := htmap_eq
    rw [hfp, hf0, hdu_eq (planeDir l.1), hdu_eq (planeDir (1 - l.1)), hu_eq', htmap_eq']
  unfold G.neckForm G.anchored; rw [hu_eq, hform_eq]

/-! ### 3. Middle region (`S + 1 < y 1 < 5S - 1`) -/

private lemma tuple_map_const_mid {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x)) (t : ℝ)
    {y : PlaneCoord} (hlo : length (p.1 j) + 1 < y 1) (hhi : y 1 < 5 * length (p.1 j) - 1) :
    (w.tuple p (t • w.pre p x)).map (g.c.endPt p j true y) =
      g.tube.exp (g.node j) (t • w.fld 0 x.val (g.c.pair 0 j 0)) := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hvalid : valid (p.1 j) (y 1) := ⟨by linarith, Or.inr (by linarith)⟩
  have hu : g.u p (g.c.endPt p j true y) = g.node j := by
    have hp_eq := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 true y hvalid |>.1
    have hflat : g.flat p j true (y 1, y 0) = 0 := by
      simp only [G.flat, ha, ↓reduceIte]
      exact pregluedBubbleMap_eq_center (by linarith) (by linarith)
    rw [hp_eq, hflat, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1]
  have hfld : w.fld p (w.pre p x) (g.c.endPt p j true y) = w.fld 0 x.val (g.c.pair 0 j 0) := by
    have h := (hins.2.2 j).2 true y hvalid
    simp only [ha, ↓reduceIte, pregluedBubbleField] at h
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)] at h
    exact h
  simp only [W.tuple, _root_.map_smul, Pi.smul_apply, hu, hfld]

lemma neckForm_zero_mid_at_t {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp_p : w.SpacesAt p)
    {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x))
    {y₀ : PlaneCoord} (hlo : length (p.1 j) + 1 < y₀ 1) (hhi : y₀ 1 < 5 * length (p.1 j) - 1)
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) {t : ℝ}
    (hdom_p : t • w.pre p x ∈ w.dom p) (hres_p : w.ResidueAt p (t • w.pre p x) ((w.f p).F (t • w.pre p x)))
    (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y₀ l = 0 := by
  letI := I.J.ac.manifold
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hwide_p : y₀ ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  have hNp := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y₀ hwide_p
  have hcyl_p : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀ :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).1.contMDiffAt
      ((wide_open _).mem_nhds hwide_p)).mdifferentiableAt (by simp)
  have hu_p_md := tuple_map_mdifferentiableAt_neck hg hp hSp_p ha hdom_p
    ⟨by linarith, by linarith⟩ hy0_lo hy0_hi
  have hU_open : IsOpen {y : PlaneCoord | length (p.1 j) + 1 < y 1 ∧ y 1 < 5 * length (p.1 j) - 1} :=
    (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hloc_const : (fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j true y))) =ᶠ[𝓝 y₀]
      (fun _ => g.tube.exp (g.node j) (t • w.fld 0 x.val (g.c.pair 0 j 0))) := by
    filter_upwards [hU_open.mem_nhds ⟨hlo, hhi⟩] with y hy
    exact tuple_map_const_mid hg hp ha hins t hy.1 hy.2
  have hdu_zero : ∀ e : PlaneCoord,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν z)) (g.c.cyl p j true y₀)
        (g.deriv p (g.c.cyl p j true) y₀ e) = 0 := fun e => by
    have hc_p : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j true y))) y₀ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν z)) (g.c.cyl p j true y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀) := mfderiv_comp y₀ hu_p_md hcyl_p
    have hmf := hloc_const.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, I.V))
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) _ (g.c.cyl p j true y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀) e = 0
    rw [← hc_p, hmf, mfderiv_const]; rfl
  have hmid_p := endPt_mem_middle_one hg hp j true (by linarith) (Or.inr (by linarith))
  obtain ⟨_, _, hform_p⟩ := hres_p
  have hfp := hform_p (g.c.cyl p j true y₀) hNp.2.1 (g.deriv p (g.c.cyl p j true) y₀ (planeDir l.1))
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply,
    cyl_j_rel hg hp j true hwide_p l.1, ContinuousLinearMap.map_smul,
    pullback_zero hg hp hmid_p, hdu_zero (planeDir l.1), hdu_zero (planeDir (1 - l.1))] at hfp
  simp only [smul_zero, map_zero, add_zero] at hfp
  unfold G.neckForm G.anchored; rw [hfp, map_zero, map_zero]; rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp
