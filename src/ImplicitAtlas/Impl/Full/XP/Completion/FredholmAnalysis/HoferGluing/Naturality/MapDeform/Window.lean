import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Renorm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-!
# Operator coordinates based at a point of a geometric trivialization

The chosen center need not equal the point where the stabilization is fixed.
The edge transport and all pullbacks have the same Banach coordinates.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff Topology

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
  {m n n' : FloerModelledDatum T p q k δ}

/-- A geometric coordinate neighborhood with a specified base point. -/
structure Window (m : FloerModelledDatum T p q k δ) where
  radius : ℕ
  center : FloerStage T p q k δ radius
  V : Set (FloerParameterFiber T p q k δ)
  isOpen : @IsOpen _ (FloerOperatorTopology T p q k δ) V
  center_mem : center.includeData ∈ V
  mem : m.stage.includeData ∈ V
  g : FloerGeometricTrivialization center.includeData V

namespace Window

variable (X : Window m)

def td := mkTrivOpData X.center X.V X.isOpen X.center_mem X.g

def base := mkVertexInTriv X.td m X.mem

def vertex (h : n.stage.includeData ∈ X.V) := mkVertexInTriv X.td n h

def enter (h : n.stage.includeData ∈ X.V) : n.W ≃L[ℝ] m.W :=
  (X.vertex h).entry.trans X.base.entry.symm

def leave (h : n.stage.includeData ∈ X.V) : n.Y ≃L[ℝ] m.Y :=
  (X.vertex h).exit.trans X.base.exit.symm

def op (x : X.V) : m.W →L[ℝ] m.Y :=
  conjugated (X.td.pullLocus x).1 X.base.entry.symm X.base.exit.symm

theorem continuous_op :
    letI := FloerOperatorTopology T p q k δ
    Continuous X.op := by
  letI := FloerOperatorTopology T p q k δ
  have h1 : Continuous (fun D : X.g.W →L[ℝ] X.g.Y =>
      D.comp X.base.entry.toContinuousLinearMap) :=
    ((ContinuousLinearMap.compL ℝ m.W X.g.W X.g.Y).flip X.base.entry.toContinuousLinearMap).continuous
  have h2 : Continuous (fun D : m.W →L[ℝ] X.g.Y =>
      X.base.exit.symm.toContinuousLinearMap.comp D) :=
    (ContinuousLinearMap.compL ℝ m.W X.g.Y m.Y X.base.exit.symm.toContinuousLinearMap).continuous
  exact (h2.comp h1).comp X.td.pull_cont

theorem op_eq (h : n.stage.includeData ∈ X.V) :
    X.op ⟨n.stage.includeData,h⟩ = conjugated n.op (X.enter h) (X.leave h) := by
  change conjugated (X.g.toTrivialization.pull X.td.D ⟨n.stage.includeData,h⟩)
    X.base.entry.symm X.base.exit.symm = _
  rw [(X.vertex h).pull_eq]
  ext w
  rfl

theorem op_base : X.op ⟨m.stage.includeData,X.mem⟩ = m.op := by
  rw [X.op_eq (n := m)]
  ext w
  change X.base.exit.symm (X.base.exit (m.op (X.base.entry.symm (X.base.entry w)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem op_comm (h : n.stage.includeData ∈ X.V) (w : m.W) :
    X.leave h (n.op ((X.enter h).symm w)) = X.op ⟨n.stage.includeData,h⟩ w := by
  rw [X.op_eq (n := n)]
  rfl

def edge (h : n.stage.includeData ∈ X.V) (h' : n'.stage.includeData ∈ X.V)
    (γ : unitInterval → FloerStage T p q k δ X.radius)
    (hγ : @Continuous _ _ inferInstance (FloerStage.standard T p q k δ X.radius) γ)
    (hv : ∀ τ, (γ τ).includeData ∈ X.V)
    (h0p : (γ 0).path = n.stage.path) (h0m : (γ 0).map = n.stage.map)
    (h1p : (γ 1).path = n'.stage.path) (h1m : (γ 1).map = n'.stage.map) :
    FloerTransport n n' :=
  renorm (localEdgeTransport X.td (X.vertex h) (X.vertex h') γ hγ hv h0p h0m h1p h1m)
    X.base.entry.symm X.base.exit.symm

def src (s : FloerStage T p q k δ R) (h : s.includeData ∈ X.V) (y : PlaneCoord) : T.E ≃L[ℝ] T.E :=
  (X.g.toTrivialization.srcTransport ⟨m.stage.includeData,X.mem⟩ y).symm.trans
    (X.g.toTrivialization.srcTransport ⟨s.includeData,h⟩ y)

def tgt (s : FloerStage T p q k δ R) (h : s.includeData ∈ X.V) (y : PlaneCoord) : T.E ≃L[ℝ] T.E :=
  (X.g.toTrivialization.tgtTransport ⟨m.stage.includeData,X.mem⟩ y).symm.trans
    (X.g.toTrivialization.tgtTransport ⟨s.includeData,h⟩ y)

theorem enter_rep (h : n.stage.includeData ∈ X.V) (w : m.W) (ξ : PlaneCoord → T.E)
    (hξ : m.src.rel w ξ) :
    n.src.rel ((X.enter h).symm w) (fun y => X.src n.stage h y (ξ y)) := by
  let x : X.V := ⟨n.stage.includeData,h⟩
  let b : X.V := ⟨m.stage.includeData,X.mem⟩
  let σ := X.g.toTrivialization.srcTransport
  obtain ⟨f,hf⟩ := X.g.toTrivialization.srcRef.isRealization.exists_rep (X.base.entry w)
  have hb := X.g.toTrivialization.src_rep b _ f hf
  have hx := X.g.toTrivialization.src_rep x _ f hf
  have ha := sourceModel_rel_ae_eq _ hb (X.base.entry_rep w ξ hξ)
  obtain ⟨g,hg⟩ := n.src.isRealization.exists_rep ((X.enter h).symm w)
  have he := (X.vertex h).entry_rep _ g hg
  have eq : (X.vertex h).entry ((X.enter h).symm w) = X.base.entry w :=
    (X.vertex h).entry.apply_symm_apply _
  rw [eq] at he
  have hc := sourceModel_rel_ae_eq _ he hx
  refine sourceModel_rel_of_ae _ hg ?_
  filter_upwards [ha,hc] with y hy hz
  change σ b y (f y) = ξ y at hy
  change g y = σ x y ((σ b y).symm (ξ y))
  rw [← hy, ContinuousLinearEquiv.symm_apply_apply]
  exact hz

theorem leave_rep (h : n.stage.includeData ∈ X.V) (w : m.Y)
    (η : PlaneCoord → PlaneCoord →L[ℝ] T.E) (hη : m.tgt.rel w η) :
    n.tgt.rel ((X.leave h).symm w) (fun y =>
      (X.tgt n.stage h y : T.E →L[ℝ] T.E).comp (η y)) := by
  let x : X.V := ⟨n.stage.includeData,h⟩
  let b : X.V := ⟨m.stage.includeData,X.mem⟩
  let σ := X.g.toTrivialization.tgtTransport
  obtain ⟨f,hf⟩ := X.g.toTrivialization.tgtRef.isRealization.exists_rep (X.base.exit w)
  have hb := X.g.toTrivialization.tgt_rep b _ f hf
  have hx := X.g.toTrivialization.tgt_rep x _ f hf
  have ha := targetModel_rel_ae_eq _ hb (X.base.exit_rep w η hη)
  obtain ⟨g,hg⟩ := n.tgt.isRealization.exists_rep ((X.leave h).symm w)
  have he := (X.vertex h).exit_rep _ g hg
  have eq : (X.vertex h).exit ((X.leave h).symm w) = X.base.exit w :=
    (X.vertex h).exit.apply_symm_apply _
  rw [eq] at he
  have hc := targetModel_rel_ae_eq _ he hx
  refine targetModel_rel_of_ae _ hg ?_
  filter_upwards [ha,hc] with y hy hz
  ext v
  have hy' : σ b y (f y v) = η y v := congrArg (fun L : PlaneCoord →L[ℝ] T.E => L v) hy
  change g y v = σ x y ((σ b y).symm (η y v))
  rw [← hy', ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun L : PlaneCoord →L[ℝ] T.E => L v) hz

end Window
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
