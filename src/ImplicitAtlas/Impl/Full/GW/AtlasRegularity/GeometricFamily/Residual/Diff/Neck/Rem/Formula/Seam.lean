import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula.Psi

/-!
# Seam reflection on a genuine neck

On a neck (`p.1 j ≠ 0`) the second end is the seam reflection of the first one: the base map and
the field are composed with `seam`, and a form which is odd in the tangent vector changes sign.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter
open scoped Topology ContDiff Classical Manifold

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {I : Context}

lemma seam_eq_const_sub (a : ℂ) :
    seam a = fun z => (!₂[twist a, 6 * length a] : PlaneCoord) - z := by
  funext z
  exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck.seam_eq_sub a z

lemma hasFDerivAt_seam (a : ℂ) (y : PlaneCoord) :
    HasFDerivAt (seam a) (-(ContinuousLinearMap.id ℝ PlaneCoord)) y := by
  rw [seam_eq_const_sub]
  exact (hasFDerivAt_id y).const_sub _

lemma continuous_seam (a : ℂ) : Continuous (seam a) := by
  rw [seam_eq_const_sub]
  exact continuous_const.sub continuous_id

lemma fderiv_comp_seam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℂ)
    (φ : PlaneCoord → E) {y : PlaneCoord} (hφ : DifferentiableAt ℝ φ (seam a y)) :
    fderiv ℝ (fun z => φ (seam a z)) y = -(fderiv ℝ φ (seam a y)) := by
  have h : HasFDerivAt (fun z => φ (seam a z))
      ((fderiv ℝ φ (seam a y)).comp (-(ContinuousLinearMap.id ℝ PlaneCoord))) y :=
    hφ.hasFDerivAt.comp y (hasFDerivAt_seam a y)
  rw [h.fderiv, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id]

lemma seam_mem_wide {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord} (hy : y ∈ wide a) :
    seam a y ∈ wide a := by
  obtain ⟨h1, h2⟩ := hy
  have h3 := h2.resolve_left ha
  refine ⟨?_, Or.inr ?_⟩ <;> rw [seam_apply_one_pf] <;> linarith

lemma seam_valid {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord} (hy : valid a (y 1)) :
    valid a ((seam a y) 1) := by
  obtain ⟨h1, h2⟩ := hy
  have h3 := h2.resolve_left ha
  refine ⟨?_, Or.inr ?_⟩ <;> rw [seam_apply_one_pf] <;> linarith

lemma seam_mem_interior {a : ℂ} (ha : a ≠ 0) {y : PlaneCoord}
    (hy : y ∈ AtlasFamilyNeck.interior a) : seam a y ∈ AtlasFamilyNeck.interior a := by
  obtain ⟨h1, h2⟩ := hy
  have h3 := h2.resolve_left ha
  refine ⟨?_, Or.inr ?_⟩ <;> rw [seam_apply_one_pf] <;> linarith

lemma seamPoint_eq (a : ℂ) (z : PlaneCoord) :
    bubbleSeamPoint (length a) (twist a) (z 1, z 0) = ((seam a z) 1, (seam a z) 0) := by
  rw [seam_apply_one_pf, seam_apply_zero_pf]; rfl

lemma flatPlane_false_eq {g : G I} {p : g.D.P} {j : Fin g.D.N} (ha : p.1 j ≠ 0)
    (hS : 4 < length (p.1 j)) :
    flatPlane g p j false = fun z => flatPlane g p j true (seam (p.1 j) z) := by
  funext z
  have hs := flat_seam (g := g) ha hS false (z 1, z 0)
  change g.flat p j false (z 1, z 0) =
    g.flat p j true ((seam (p.1 j) z) 1, (seam (p.1 j) z) 0)
  rw [← hs, seamPoint_eq]
  rfl

lemma cyl_false_eq {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N}
    (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.cyl p j false y = g.c.cyl p j true (seam (p.1 j) y) :=
  ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 false).2 y hy).2.2.2.2 ha

lemma endPt_false_eq {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N}
    (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.c.endPt p j false y = g.c.endPt p j true (seam (p.1 j) y) := by
  change (g.D.norm p).ν (g.c.cyl p j false y) =
    (g.D.norm p).ν (g.c.cyl p j true (seam (p.1 j) y))
  rw [cyl_false_eq hg hp ha hy]

lemma neckField_false_eq {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N}
    (ha : p.1 j ≠ 0) (wf : g.Field p) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckField p wf j false y = g.neckField p wf j true (seam (p.1 j) y) := by
  simp only [G.neckField, G.anchored, endPt_false_eq hg hp ha hy]

lemma deriv_false_eq {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N}
    (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (e : PlaneCoord) :
    g.deriv p (g.c.cyl p j false) y e =
      -(g.deriv p (g.c.cyl p j true) (seam (p.1 j) y) e) := by
  have hsm := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true)).1
  have hev : g.c.cyl p j false =ᶠ[𝓝 y] (g.c.cyl p j true ∘ seam (p.1 j)) := by
    filter_upwards [(wide_open _).mem_nhds hy] with z hz
    exact cyl_false_eq hg hp ha hz
  have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) (seam (p.1 j) y) :=
    (hsm.contMDiffAt ((wide_open _).mem_nhds (seam_mem_wide ha hy))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have h2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam (p.1 j)) y :=
    (hasFDerivAt_seam (p.1 j) y).differentiableAt.mdifferentiableAt
  unfold G.deriv
  rw [hev.mfderiv_eq, mfderiv_comp y h1 h2, mfderiv_eq_fderiv, (hasFDerivAt_seam (p.1 j) y).fderiv]
  exact map_neg (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) (seam (p.1 j) y)) e

lemma neckForm_false_eq {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N}
    (ha : p.1 j ≠ 0) (H : g.Form p) (hodd : ∀ z v, H z (-v) = -H z v)
    {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckForm p H j false y = -g.neckForm p H j true (seam (p.1 j) y) := by
  funext l
  simp only [Pi.neg_apply, G.neckForm, G.anchored]
  rw [deriv_false_eq hg hp ha hy, endPt_false_eq hg hp ha hy, cyl_false_eq hg hp ha hy, hodd,
    map_neg, map_neg, Pi.neg_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula
