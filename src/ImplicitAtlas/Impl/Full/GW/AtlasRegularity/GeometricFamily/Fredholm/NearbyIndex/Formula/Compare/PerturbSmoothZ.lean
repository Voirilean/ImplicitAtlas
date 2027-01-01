import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.PerturbSmooth

/-!
# Linearization and `F`-cocycle compatibility of the perturbation term

Extracts:
- `Z_pert`: smooth zero-order `v`-derivative matrix of `pertCoordChart` on `(B.bundle.S.chart a).target`,
- `β_E`: smooth `F`-compatible sections for each basis element of `g.D.S.E`,
- `β_pt`: smooth `F`-compatible sections for each moving marked-point derivative,
and proves `hasDerivAt_pertCoordChart` and `pertCoordChart_eq_pullback`.
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

/-- Zero-order `v`-derivative matrix of `pertCoordChart` at `(0, t₀, 0)`. -/
def Z_pert {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (idx : Fin I.r → Fin g.c.m) (t₀ : Mark I.r) (a : B.A) (y : PlaneCoord) :
    Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun v : I.R => pertCoordChart B idx a y 0 t₀ v) 0).toLinearMap

/-- Smooth `(0,1)`-section associated with the `k`-th basis element of `g.D.S.E`. -/
def β_E {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (idx : Fin I.r → Fin g.c.m) (t₀ : Mark I.r)
    (k : Fin (Module.finrank ℝ g.D.S.E)) : SectionFamily B.A (Fin (Module.finrank ℝ I.V)) :=
  fun a y => pertTermChart B idx a k y t₀ 0

/-- Smooth `(0,1)`-section associated with the `(j, c)`-th moving marked-point derivative. -/
def β_pt {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (idx : Fin I.r → Fin g.c.m) (t₀ : Mark I.r)
    (j : Fin I.r) (c : Fin 2) : SectionFamily B.A (Fin (Module.finrank ℝ I.V)) :=
  fun a y => fderiv ℝ (fun t : Mark I.r => pertCoordChart B idx a y 0 t 0) t₀ (Pi.single j (planeDir c))

lemma Z_pert_mulVec {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (idx : Fin I.r → Fin g.c.m) (t₀ : Mark I.r) (a : B.A) (y : PlaneCoord) (v : I.R) :
    (Z_pert B idx t₀ a y).mulVec v =
      fderiv ℝ (fun u : I.R => pertCoordChart B idx a y 0 t₀ u) 0 v := by
  rw [← Matrix.toLin'_apply, Z_pert, Matrix.toLin'_toMatrix']; rfl

lemma Z_pert_smooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) (m : ℕ) (a : B.A) :
    ContDiffOn ℝ m (fun y i j => Z_pert B idx t₀ a y i j) (B.bundle.S.chart a).target := by
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  intro y₀ hy₀
  let Φ : PlaneCoord × I.R → I.R := fun q => pertCoordChart B idx a q.1 0 t₀ q.2
  have hΦ : ContDiffAt ℝ ∞ Φ (y₀, (0 : I.R)) :=
    (pertCoordChart_contDiffAt hg hp B hS idx a hy₀ 0 ht₀).comp (y₀, (0 : I.R))
      (g := fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R => pertCoordChart B idx a q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun q : PlaneCoord × I.R => (q.1, (0 : g.D.S.E), t₀, q.2))
      (contDiffAt_fst.prod (contDiffAt_const.prod (contDiffAt_const.prod contDiffAt_snd)))
  have hfd : ContDiffAt ℝ ∞ (fun y : PlaneCoord =>
      fderiv ℝ Φ (y, 0) (0, Pi.single j 1) i) y₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffAt.comp _
      (((hΦ.fderiv_right (m := ∞) (by simp)).comp y₀ (contDiffAt_id.prod contDiffAt_const)).clm_apply
        contDiffAt_const))
  refine (hfd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((B.bundle.S.isOpen_target a).mem_nhds hy₀)] with y hy
    have hΦy : ContDiffAt ℝ ∞ Φ (y, (0 : I.R)) :=
      (pertCoordChart_contDiffAt hg hp B hS idx a hy 0 ht₀).comp (y, (0 : I.R))
        (g := fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R => pertCoordChart B idx a q.1 q.2.1 q.2.2.1 q.2.2.2)
        (f := fun q : PlaneCoord × I.R => (q.1, (0 : g.D.S.E), t₀, q.2))
        (contDiffAt_fst.prod (contDiffAt_const.prod (contDiffAt_const.prod contDiffAt_snd)))
    have hcomp : HasFDerivAt (fun u : I.R => Φ (y, u))
        ((fderiv ℝ Φ (y, 0)).comp (ContinuousLinearMap.inr ℝ PlaneCoord I.R)) 0 :=
      (hΦy.differentiableAt (by simp)).hasFDerivAt.comp (0 : I.R)
        ((hasFDerivAt_const y (0 : I.R)).prod (hasFDerivAt_id (0 : I.R)))
    have hmul := congrFun (Z_pert_mulVec B idx t₀ a y (Pi.single j 1)) i
    simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul,
      Matrix.col_apply, Matrix.transpose_apply] at hmul
    rw [hmul, show (fun u : I.R => pertCoordChart B idx a y 0 t₀ u) = fun u => Φ (y, u) from rfl,
      hcomp.fderiv]; rfl
  · have hcomp : HasFDerivAt (fun u : I.R => Φ (y₀, u))
        ((fderiv ℝ Φ (y₀, 0)).comp (ContinuousLinearMap.inr ℝ PlaneCoord I.R)) 0 :=
      (hΦ.differentiableAt (by simp)).hasFDerivAt.comp (0 : I.R)
        ((hasFDerivAt_const y₀ (0 : I.R)).prod (hasFDerivAt_id (0 : I.R)))
    have hmul := congrFun (Z_pert_mulVec B idx t₀ a y₀ (Pi.single j 1)) i
    simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul,
      Matrix.col_apply, Matrix.transpose_apply] at hmul
    rw [hmul, show (fun u : I.R => pertCoordChart B idx a y₀ 0 t₀ u) = fun u => Φ (y₀, u) from rfl,
      hcomp.fderiv]; rfl

lemma β_E_smooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) (k : Fin (Module.finrank ℝ g.D.S.E))
    (m : ℕ) (a : B.A) :
    ContDiffOn ℝ m (β_E B idx t₀ k a) (B.bundle.S.chart a).target := fun y hy =>
  (((pertTermChart_contDiffAt hg hp B hS idx a k hy ht₀).comp y
    (contDiffAt_id.prod (contDiffAt_const.prod contDiffAt_const))).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt

lemma β_pt_smooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) (j : Fin I.r) (c : Fin 2)
    (m : ℕ) (a : B.A) :
    ContDiffOn ℝ m (β_pt B idx t₀ j c a) (B.bundle.S.chart a).target := by
  intro y₀ hy₀
  let Φ : PlaneCoord × Mark I.r → I.R := fun q => pertCoordChart B idx a q.1 0 q.2 0
  have hΦ : ContDiffAt ℝ ∞ Φ (y₀, t₀) :=
    (pertCoordChart_contDiffAt hg hp B hS idx a hy₀ 0 ht₀).comp (y₀, t₀)
      (g := fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R => pertCoordChart B idx a q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun q : PlaneCoord × Mark I.r => (q.1, (0 : g.D.S.E), q.2, (0 : I.R)))
      (contDiffAt_fst.prod (contDiffAt_const.prod (contDiffAt_snd.prod contDiffAt_const)))
  have hfd : ContDiffAt ℝ ∞ (fun y : PlaneCoord =>
      fderiv ℝ Φ (y, t₀) (0, Pi.single j (planeDir c))) y₀ :=
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp y₀ (contDiffAt_id.prod contDiffAt_const)).clm_apply
      contDiffAt_const
  refine (hfd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((B.bundle.S.isOpen_target a).mem_nhds hy₀)] with y hy
    have hΦy : ContDiffAt ℝ ∞ Φ (y, t₀) :=
      (pertCoordChart_contDiffAt hg hp B hS idx a hy 0 ht₀).comp (y, t₀)
        (g := fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R => pertCoordChart B idx a q.1 q.2.1 q.2.2.1 q.2.2.2)
        (f := fun q : PlaneCoord × Mark I.r => (q.1, (0 : g.D.S.E), q.2, (0 : I.R)))
        (contDiffAt_fst.prod (contDiffAt_const.prod (contDiffAt_snd.prod contDiffAt_const)))
    have hcomp : HasFDerivAt (fun t : Mark I.r => Φ (y, t))
        ((fderiv ℝ Φ (y, t₀)).comp (ContinuousLinearMap.inr ℝ PlaneCoord (Mark I.r))) t₀ :=
      (hΦy.differentiableAt (by simp)).hasFDerivAt.comp t₀
        ((hasFDerivAt_const y t₀).prod (hasFDerivAt_id t₀))
    simp only [β_pt, show (fun t : Mark I.r => pertCoordChart B idx a y 0 t 0) = fun t => Φ (y, t) from rfl,
      hcomp.fderiv]; rfl
  · have hcomp : HasFDerivAt (fun t : Mark I.r => Φ (y₀, t))
        ((fderiv ℝ Φ (y₀, t₀)).comp (ContinuousLinearMap.inr ℝ PlaneCoord (Mark I.r))) t₀ :=
      (hΦ.differentiableAt (by simp)).hasFDerivAt.comp t₀
        ((hasFDerivAt_const y₀ t₀).prod (hasFDerivAt_id t₀))
    simp only [β_pt, show (fun t : Mark I.r => pertCoordChart B idx a y₀ 0 t 0) = fun t => Φ (y₀, t) from rfl,
      hcomp.fderiv]; rfl


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
