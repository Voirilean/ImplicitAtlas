import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

/-!
# Chart-level exponential map and source-frame smoothness

Defines `modelU`, `modelSec`, `modelO`, `modelExp`, and `modelJ` uniformly across all charts
`a : ModelChart g p` (core disks, node disks, and neck annuli), and proves smoothness of
`modelSec`, `modelExp`, `modelJ`, and the polymorphic frame-coordinate projection
`contDiffOn_srcTriv_snd_gen`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open Set Metric Topology Filter Bundle

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I}

/-- Base target point `u_p(ν(chart.symm y))` in chart `a`. -/
def modelU (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) (y : PlaneCoord) : I.X :=
  g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm y))

/-- Tangent-bundle section `(y, σ) ↦ ⟨modelU y, srcTriv.symm σ⟩` in chart `a`. -/
def modelSec (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (t : PlaneCoord × I.R) : I.TX :=
  ⟨modelU hg hp a t.1, (modelSrcTriv hg hp a ((modelChart hg hp a).symm t.1)).symm t.2⟩

/-- Open domain in `PlaneCoord × I.R` where `modelSec` lies in `g.tube.source`. -/
def modelO (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    Set (PlaneCoord × I.R) :=
  ((modelChart hg hp a).target ×ˢ univ) ∩ modelSec hg hp a ⁻¹' g.tube.source

/-- Chart-local exponential map `(y, σ) ↦ exp(modelU y, srcTriv.symm σ)`. -/
def modelExp (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (t : PlaneCoord × I.R) : I.X :=
  g.tube.exp (modelSec hg hp a t).1 (modelSec hg hp a t).2

/-- Target almost complex structure `I.J.ac.endo` expressed in `modelSrcTriv` on chart `a`. -/
def modelJ (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y : PlaneCoord) (v : I.R) : I.R :=
  modelSrcTriv hg hp a ((modelChart hg hp a).symm y)
    (I.J.ac.endo (modelU hg hp a y)
      ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm v))

lemma contMDiffOn_modelSec (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (modelSec hg hp a) ((modelChart hg hp a).target ×ˢ univ) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1
  rcases a with i | e | j
  · refine (hpre.2.1 i).congr fun t ht => ?_
    have hu_eq : g.u p (g.c.pos p i t.1) = g.u 0 (g.c.pos 0 i t.1) := (hpre.2.2 p hp).2.1 i t.1 ht.1
    have hrinv : (coreDiskChart hg hp i) (g.c.patch p i t.1) = t.1 :=
      (coreDiskChart hg hp i).right_inv ht.1
    change (⟨g.u p (g.c.pos p i t.1),
        (g.frame i ((coreDiskChart hg hp i) (g.c.patch p i t.1))).symm t.2⟩ : I.TX) =
      (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX)
    rw [hu_eq, hrinv]
  · have hvec_sm : ContDiffOn ℝ ∞ (fun t : PlaneCoord × I.R => (g.nodeFrame e.1.1).symm t.2)
        (disk 1 ×ˢ univ) :=
      (LinearEquiv.toContinuousLinearEquiv (g.nodeFrame e.1.1).symm).contDiff.comp_contDiffOn
        contDiffOn_snd
    have hu_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
        (fun t : PlaneCoord × I.R => modelU hg hp (.inr (.inl e)) t.1) (disk 1 ×ˢ univ) :=
      (contMDiffOn_modelU hg hp (.inr (.inl e))).comp contDiffOn_fst.contMDiffOn
        (fun _ ht => ht.1)
    have hcomp := htube.2.2.2.2.1.comp
      ((contMDiffOn_mk_const (I := I) (g.node e.1.1) hvec_sm).prod_mk hu_sm)
      (fun _ ht => (nodeDiscMap_tube_target hg hp e ht.1).2)
    refine hcomp.congr fun t ht => ?_
    have hinv_pt : (g.tube.pt (modelU hg hp (.inr (.inl e)) t.1) (g.node e.1.1)).symm
        ((g.nodeFrame e.1.1).symm t.2) =
        g.tube.pt (g.node e.1.1) (modelU hg hp (.inr (.inl e)) t.1)
          ((g.nodeFrame e.1.1).symm t.2) := by
      apply (g.tube.pt (modelU hg hp (.inr (.inl e)) t.1) (g.node e.1.1)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ((htube.2.2.2.2.2.2.2 _ _ (nodeDiscMap_tube_target hg hp e ht.1).2).2.2.2 _).1.symm
    exact Bundle.TotalSpace.ext rfl (heq_of_eq hinv_pt)
  · have hvec_sm : ContDiffOn ℝ ∞ (fun t : PlaneCoord × I.R => (g.nodeFrame j.1).symm t.2)
        (neckTarget g p j ×ˢ univ) :=
      (LinearEquiv.toContinuousLinearEquiv (g.nodeFrame j.1).symm).contDiff.comp_contDiffOn
        contDiffOn_snd
    have hu_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
        (fun t : PlaneCoord × I.R => modelU hg hp (.inr (.inr j)) t.1)
        (neckTarget g p j ×ˢ univ) :=
      (contMDiffOn_modelU hg hp (.inr (.inr j))).comp contDiffOn_fst.contMDiffOn
        (fun _ ht => ht.1)
    have hcomp := htube.2.2.2.2.1.comp
      ((contMDiffOn_mk_const (I := I) (g.node j.1) hvec_sm).prod_mk hu_sm)
      (fun _ ht => (neckAnnulusMap_tube_target hg hp j ht.1).2)
    refine hcomp.congr fun t ht => ?_
    have hinv_pt : (g.tube.pt (modelU hg hp (.inr (.inr j)) t.1) (g.node j.1)).symm
        ((g.nodeFrame j.1).symm t.2) =
        g.tube.pt (g.node j.1) (modelU hg hp (.inr (.inr j)) t.1)
          ((g.nodeFrame j.1).symm t.2) := by
      apply (g.tube.pt (modelU hg hp (.inr (.inr j)) t.1) (g.node j.1)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ((htube.2.2.2.2.2.2.2 _ _ (neckAnnulusMap_tube_target hg hp j ht.1).2).2.2.2 _).1.symm
    exact Bundle.TotalSpace.ext rfl (heq_of_eq hinv_pt)

lemma isOpen_modelO (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    IsOpen (modelO hg hp a) := by
  letI := I.J.ac.manifold
  exact (contMDiffOn_modelSec hg hp a).continuousOn.isOpen_inter_preimage
    ((modelChart_isOpen_target hg hp a).prod isOpen_univ) hg.2.2.2.1.1

lemma mem_modelO_zero (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) :
    (y, (0 : I.R)) ∈ modelO hg hp a := by
  refine ⟨⟨hy, mem_univ _⟩, ?_⟩
  change (⟨modelU hg hp a y, (modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm 0⟩ : I.TX) ∈
    g.tube.source
  rw [map_zero]
  exact (hg.2.2.2.1.2.2.2.2.2.1 (modelU hg hp a y)).1

lemma modelExp_zero (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y : PlaneCoord) :
    modelExp hg hp a (y, 0) = modelU hg hp a y := by
  change g.tube.exp (modelU hg hp a y)
      ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm 0) = modelU hg hp a y
  rw [map_zero]
  exact (hg.2.2.2.1.2.2.2.2.2.1 (modelU hg hp a y)).2.1

lemma target_modelExp (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    {t : PlaneCoord × I.R} (ht : t ∈ modelO hg hp a) :
    (modelU hg hp a t.1, modelExp hg hp a t) ∈ g.tube.target ∧
      (modelExp hg hp a t, modelU hg hp a t.1) ∈ g.tube.target := by
  have h : (modelU hg hp a t.1, modelExp hg hp a t) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.1 (modelSec hg hp a t) ht.2).1
  exact ⟨h, (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h).1⟩

lemma contMDiffOn_modelExp (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
      (modelExp hg hp a) (modelO hg hp a) := by
  letI := I.J.ac.manifold
  exact hg.2.2.2.1.2.2.1.comp ((contMDiffOn_modelSec hg hp a).mono inter_subset_left)
    (fun _ ht => ht.2)

lemma mdifferentiableAt_modelExp (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    {t : PlaneCoord × I.R} (ht : t ∈ modelO hg hp a) :
    letI := I.J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (modelExp hg hp a) t := by
  letI := I.J.ac.manifold
  exact ((contMDiffOn_modelExp hg hp a).contMDiffAt
    ((isOpen_modelO hg hp a).mem_nhds ht)).mdifferentiableAt (by simp)

/-- Polymorphic version of `contDiffOn_srcTriv_snd` for any normed domain `E`. -/
lemma contDiffOn_srcTriv_snd_gen (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {q : E → PlaneCoord} (hq : ContDiffOn ℝ ∞ q S)
    (hqm : MapsTo q S (modelChart hg hp a).target)
    {s : E → I.TX}
    (hs : letI := I.J.ac.manifold; ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ s S)
    (hb : ∀ x ∈ S, (s x).1 = modelU hg hp a (q x)) :
    ContDiffOn ℝ ∞
      (fun x => modelSrcTriv hg hp a ((modelChart hg hp a).symm (q x)) (s x).2) S := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1
  rcases a with i | e | j
  · have hfr := contDiffOn_frame_snd hg i hS hq hqm hs (fun x hx => by
      rw [hb x hx]; exact (hpre.2.2 p hp).2.1 i (q x) (hqm hx))
    refine hfr.congr fun x hx => ?_
    have hrinv : (coreDiskChart hg hp i) (g.c.patch p i (q x)) = q x :=
      (coreDiskChart hg hp i).right_inv (hqm hx)
    change g.frame i ((coreDiskChart hg hp i) (g.c.patch p i (q x))) (s x).2 =
      g.frame i (q x) (s x).2
    rw [hrinv]
  · have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
        (fun x => (⟨g.node e.1.1, g.tube.pt (s x).1 (g.node e.1.1) (s x).2⟩ : I.TX)) S :=
      htube.2.2.2.2.1.comp (hs.prod_mk contMDiffOn_const) (fun x hx => by
        show ((s x).1, g.node e.1.1) ∈ g.tube.target
        rw [hb x hx]; exact (nodeDiscMap_tube_target hg hp e (hqm hx)).1)
    have htr := contDiffOn_snd_const (I := I) (g.node e.1.1) hcomp (fun _ _ => rfl)
    haveI : FiniteDimensional ℝ I.V := Module.Finite.equiv (g.nodeFrame e.1.1).symm
    refine ((LinearEquiv.toContinuousLinearEquiv (g.nodeFrame e.1.1)).contDiff.comp_contDiffOn
      htr).congr fun x hx => ?_
    change g.nodeFrame e.1.1 (g.tube.pt (modelU hg hp (.inr (.inl e)) (q x)) (g.node e.1.1) (s x).2) = _
    rw [← hb x hx]
    rfl
  · have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
        (fun x => (⟨g.node j.1, g.tube.pt (s x).1 (g.node j.1) (s x).2⟩ : I.TX)) S :=
      htube.2.2.2.2.1.comp (hs.prod_mk contMDiffOn_const) (fun x hx => by
        show ((s x).1, g.node j.1) ∈ g.tube.target
        rw [hb x hx]; exact (neckAnnulusMap_tube_target hg hp j (hqm hx)).1)
    have htr := contDiffOn_snd_const (I := I) (g.node j.1) hcomp (fun _ _ => rfl)
    haveI : FiniteDimensional ℝ I.V := Module.Finite.equiv (g.nodeFrame j.1).symm
    refine ((LinearEquiv.toContinuousLinearEquiv (g.nodeFrame j.1)).contDiff.comp_contDiffOn
      htr).congr fun x hx => ?_
    change g.nodeFrame j.1 (g.tube.pt (modelU hg hp (.inr (.inr j)) (q x)) (g.node j.1) (s x).2) = _
    rw [← hb x hx]
    rfl

lemma contDiffOn_modelJ (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (v : I.R) :
    ContDiffOn ℝ ∞ (fun y => modelJ hg hp a y v) (modelChart hg hp a).target := by
  letI := I.J.ac.manifold
  have hJs : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨modelU hg hp a y, I.J.ac.endo (modelU hg hp a y)
        ((modelSrcTriv hg hp a ((modelChart hg hp a).symm y)).symm v)⟩ : I.TX))
      (modelChart hg hp a).target :=
    I.J.smooth.comp_contMDiffOn (contMDiffOn_srcTriv_symm hg hp a v)
  exact contDiffOn_srcTriv_snd hg hp a (modelChart_isOpen_target hg hp a)
    contDiffOn_id (mapsTo_id _) hJs (fun _ _ => rfl)

lemma modelJ_sq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    (y : PlaneCoord) (v : I.R) :
    modelJ hg hp a y (modelJ hg hp a y v) = -v := by
  unfold modelJ
  rw [LinearEquiv.symm_apply_apply, I.J.ac.sq, map_neg, LinearEquiv.apply_symm_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart
