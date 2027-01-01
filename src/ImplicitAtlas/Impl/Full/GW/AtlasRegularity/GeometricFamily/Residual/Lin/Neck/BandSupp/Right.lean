import Mathlib
import ImplicitAtlas.Impl.Full.AN.LocalEquations.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.LeftMid

/-!
# Pointwise Nonlinear Residual Identity on the Right Region

Establishes that on the right region (`5S + 1 < y 1 < 6S`) outside `transitionBands S`,
`g.neckForm p (w.form p ((w.f p).F (t • w.pre p x)))` equals minus the central fibre
residual (`d = false`) evaluated at `seam (p.1 j) y`.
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

private lemma u_eq_central_right {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {y : PlaneCoord} (hlo : 5 * length (p.1 j) + 1 < y 1) (hhi : y 1 < 6 * length (p.1 j)) :
    g.u p (g.c.endPt p j true y) = g.u 0 (g.c.endPt 0 j false (seam (p.1 j) y)) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hseam1 : seam (p.1 j) y 1 = 6 * length (p.1 j) - y 1 := by simp [seam, plane]
  have hseam0 : seam (p.1 j) y 0 = twist (p.1 j) - y 0 := by simp [seam, plane]
  have hp_eq := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 true y ⟨by linarith, Or.inr hhi.le⟩ |>.1
  have h0_eq := ((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 false (seam (p.1 j) y)
    ⟨by linarith, Or.inl rfl⟩ |>.1
  have hflat : g.flat p j true (y 1, y 0) = g.flat 0 j false (seam (p.1 j) y 1, seam (p.1 j) y 0) := by
    simp only [G.flat, ha, Prod.fst_zero, Pi.zero_apply, ↓reduceIte]
    rw [pregluedBubbleMap_eq_right (by linarith) hlo]
    simp [bubbleSeamPoint, bubbleSeam, hseam1, hseam0]
  rw [hp_eq, h0_eq, hflat]

private lemma tuple_map_eq_central_right {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x)) (t : ℝ)
    {y : PlaneCoord} (hlo : 5 * length (p.1 j) + 1 < y 1) (hhi : y 1 < 6 * length (p.1 j)) :
    (w.tuple p (t • w.pre p x)).map (g.c.endPt p j true y) =
      (w.tuple 0 (t • x.val)).map (g.c.endPt 0 j false (seam (p.1 j) y)) := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hu := u_eq_central_right hg hp ha hlo hhi
  have hfld : w.fld p (w.pre p x) (g.c.endPt p j true y) =
      w.fld 0 x.val (g.c.endPt 0 j false (seam (p.1 j) y)) := by
    have h := (hins.2.2 j).2 true y ⟨by linarith, Or.inr hhi.le⟩
    simp only [ha, ↓reduceIte, pregluedBubbleField] at h
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
      if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at h
    simpa [bubbleSeamPoint, seam] using h
  simp only [W.tuple, _root_.map_smul, Pi.smul_apply, hu, hfld]

lemma neckForm_eq_neg_central_right_at_t {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (hSp_p : w.SpacesAt p) (hSp_0 : w.SpacesAt 0)
    {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    {x : w.K} (hins : w.Insert p true x.val (w.pre p x))
    {y₀ : PlaneCoord} (hlo : 5 * length (p.1 j) + 1 < y₀ 1) (hhi : y₀ 1 < 6 * length (p.1 j))
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) {t : ℝ}
    (hdom_p : t • w.pre p x ∈ w.dom p) (hres_p : w.ResidueAt p (t • w.pre p x) ((w.f p).F (t • w.pre p x)))
    (hdom_0 : t • x.val ∈ w.dom 0) (hres_0 : w.ResidueAt 0 (t • x.val) ((w.f 0).F (t • x.val)))
    (l : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm p (w.form p ((w.f p).F (t • w.pre p x))) j true y₀ l =
      -g.neckForm 0 (w.form 0 ((w.f 0).F (t • x.val))) j false (seam (p.1 j) y₀) l := by
  letI := I.J.ac.manifold
  have h0 : (0 : g.D.P) ∈ g.D.Ω := mem_of_mem_nhds (omega_nhds hg)
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  let s₀ : PlaneCoord := seam (p.1 j) y₀
  have hs₀1 : s₀ 1 = 6 * length (p.1 j) - y₀ 1 := by simp [s₀, seam, plane]
  have hs₀_pos : 0 < s₀ 1 := by linarith
  have hwide_p : y₀ ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  have hwide_0 : s₀ ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl rfl⟩
  have hNp := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y₀ hwide_p
  have hN0 := (((hg.2.2.1.2 0 h0).2.2 j).2.2.2 false).2 s₀ hwide_0
  have hcyl_p : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀ :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).1.contMDiffAt
      ((wide_open _).mem_nhds hwide_p)).mdifferentiableAt (by simp)
  have hcyl_0 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j false) s₀ :=
    ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 false).1.contMDiffAt
      ((wide_open _).mem_nhds hwide_0)).mdifferentiableAt (by simp)
  have hu_p_md := tuple_map_mdifferentiableAt_neck hg hp hSp_p ha hdom_p
    ⟨by linarith, hhi⟩ hy0_lo hy0_hi
  have hu_0_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν l)) (g.c.cyl 0 j false s₀) := by
    let m' : ℤ := Int.floor (s₀ 0)
    let z₀ : PlaneCoord := s₀ + (-m' : ℤ) • planeDir 0
    have hz₀0 : z₀ 0 = s₀ 0 - (m' : ℝ) := by
      simp [z₀, planeDir, EuclideanSpace.single_apply, sub_eq_add_neg]
    have hz₀1 : z₀ 1 = s₀ 1 := by simp [z₀, planeDir, EuclideanSpace.single_apply]
    have hz₀_strip : z₀ ∈ PieceKind.bubbleEnd.region.strip := by
      simpa [PieceKind.region, CylinderRegion.strip, hz₀1] using hs₀_pos
    have hcyl_eq : g.c.cyl 0 j false s₀ = g.c.cyl 0 j false z₀ := by
      have hs_eq : s₀ = z₀ + (m' : ℝ) • planeDir 0 := by
        ext k; fin_cases k <;> simp [z₀, planeDir, EuclideanSpace.single_apply]
      rw [hs_eq]; exact cyl_add_int_dir0 hg h0 j false ⟨by linarith [hz₀1], Or.inl rfl⟩ m'
    rw [hcyl_eq]
    exact tuple_map_mdifferentiableAt_end hg hSp_0 hdom_0 false hz₀_strip
      (by rw [hz₀0]; linarith [Int.floor_le (s₀ 0)])
      (by rw [hz₀0]; linarith [Int.lt_floor_add_one (s₀ 0)])
  have hU_open : IsOpen {y : PlaneCoord | 5 * length (p.1 j) + 1 < y 1 ∧ y 1 < 6 * length (p.1 j)} :=
    (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
  have hloc_eq : (fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j true y))) =ᶠ[𝓝 y₀]
      (fun y => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j false (seam (p.1 j) y)))) := by
    filter_upwards [hU_open.mem_nhds ⟨hlo, hhi⟩] with y hy
    exact tuple_map_eq_central_right hg hp ha hins t hy.1 hy.2
  have hseam_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam (p.1 j)) y₀ := by
    rw [show seam (p.1 j) = fun y => (!₂[twist (p.1 j), 6 * length (p.1 j)] : PlaneCoord) - y
      from funext (Zero.Neck.seam_eq_sub (p.1 j))]
    exact ((hasFDerivAt_id y₀).const_sub _).differentiableAt.mdifferentiableAt
  have hseam_deriv : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam (p.1 j)) y₀ =
      -(ContinuousLinearMap.id ℝ PlaneCoord) := by
    rw [show seam (p.1 j) = fun y => (!₂[twist (p.1 j), 6 * length (p.1 j)] : PlaneCoord) - y
      from funext (Zero.Neck.seam_eq_sub (p.1 j)), mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id y₀).const_sub _).fderiv
  have hdu_eq : ∀ e : PlaneCoord,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν z)) (g.c.cyl p j true y₀)
        (g.deriv p (g.c.cyl p j true) y₀ e) =
      -mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν z)) (g.c.cyl 0 j false s₀)
        (g.deriv 0 (g.c.cyl 0 j false) s₀ e) := fun e => by
    have hc_p : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j true y))) y₀ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν z)) (g.c.cyl p j true y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀) := mfderiv_comp y₀ hu_p_md hcyl_p
    have hc_01 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun y => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j false (seam (p.1 j) y)))) y₀ =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun y => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j false y))) s₀).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam (p.1 j)) y₀) :=
      mfderiv_comp y₀ (hu_0_md.comp s₀ hcyl_0) hseam_md
    have hc_02 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun y => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j false y))) s₀ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun z => (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν z)) (g.c.cyl 0 j false s₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j false) s₀) := mfderiv_comp s₀ hu_0_md hcyl_0
    have hmf' := DFunLike.congr_fun
      (hloc_eq.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, I.V))) e
    change ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) _ (g.c.cyl p j true y₀)).comp
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) y₀)) e = _
    rw [← hc_p, hmf', hc_01, hc_02, hseam_deriv, ContinuousLinearMap.comp_neg]
    rfl
  have hmid_p := endPt_mem_middle_one hg hp j true (by linarith) (Or.inr hhi)
  have hmid_0 := endPt_mem_middle_one hg h0 j false hs₀_pos (Or.inl rfl)
  have hu_eq := u_eq_central_right hg hp ha hlo hhi
  have htmap_eq := tuple_map_eq_central_right hg hp ha hins t hlo hhi
  obtain ⟨_, _, hform_p⟩ := hres_p
  obtain ⟨_, _, hform_0⟩ := hres_0
  have hfp := hform_p (g.c.cyl p j true y₀) hNp.2.1 (g.deriv p (g.c.cyl p j true) y₀ (planeDir l.1))
  have hf0 := hform_0 (g.c.cyl 0 j false s₀) hN0.2.1 (g.deriv 0 (g.c.cyl 0 j false) s₀ (planeDir l.1))
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply,
    cyl_j_rel hg hp j true hwide_p l.1, ContinuousLinearMap.map_smul, pullback_zero hg hp hmid_p] at hfp
  rw [ImplicitAtlas.Impl.Full.AN.LocalEquations.gwResidual_apply,
    cyl_j_rel hg h0 j false hwide_0 l.1, ContinuousLinearMap.map_smul, pullback_zero hg h0 hmid_0] at hf0
  have hform_eq : w.form p ((w.f p).F (t • w.pre p x)) (g.c.cyl p j true y₀)
      (g.deriv p (g.c.cyl p j true) y₀ (planeDir l.1)) =
      -w.form 0 ((w.f 0).F (t • x.val)) (g.c.cyl 0 j false s₀)
        (g.deriv 0 (g.c.cyl 0 j false) s₀ (planeDir l.1)) := by
    have hu_eq' : g.u p ((g.D.norm p).ν (g.c.cyl p j true y₀)) =
        g.u 0 ((g.D.norm 0).ν (g.c.cyl 0 j false s₀)) := hu_eq
    have htmap_eq' : (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν (g.c.cyl p j true y₀)) =
        (w.tuple 0 (t • x.val)).map ((g.D.norm 0).ν (g.c.cyl 0 j false s₀)) := htmap_eq
    rw [hfp, hf0, hdu_eq (planeDir l.1), hdu_eq (planeDir (1 - l.1)), hu_eq', htmap_eq']
    simp only [smul_neg, map_neg, add_zero, ← neg_add]
  unfold G.neckForm G.anchored; rw [hu_eq, hform_eq, map_neg, map_neg, Pi.neg_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp
