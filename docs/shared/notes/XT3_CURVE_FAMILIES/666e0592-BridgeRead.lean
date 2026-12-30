import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeCentre
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Ordinary

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


theorem preserve_smooth {A B : MarkedCurve g n} (i : MarkedCurve.Iso A B)
    (h : A.curve.nodes = ∅) : B.curve.nodes = ∅ := by
  refine Set.Subset.antisymm ?_ (Set.empty_subset _)
  rintro t ⟨x,y,hne,hx,hy⟩
  have he : A.curve.ν (i.symm.lift x) = i.symm.hom t :=
    (i.symm.hom_ν x).symm.trans (congrArg i.symm.hom hx)
  have he' : A.curve.ν (i.symm.lift y) = i.symm.hom t :=
    (i.symm.hom_ν y).symm.trans (congrArg i.symm.hom hy)
  have hn : i.symm.hom t ∈ A.curve.nodes :=
    ⟨_,_,i.symm.lift.toEquiv.injective.ne hne,he,he'⟩
  rw [h] at hn
  exact hn

theorem read (P : CurvePatch g n) (hp : WT.HolomorphicPatch P)
    (b : P.B) (i : MarkedCurve.Iso (C.obj C.b0).val (P.obj b).val)
    (L : LocalClassification C.data (P.toData hp) C.b0 b i)
    (z : P.T) (hz : z ∈ ordinary P) (hu : P.F.proj z ∈ L.U) :
    (C.obj (C.proj (L.u z))).val.curve.nodes = ∅ ∧ point C (L.u z) = P.total z := by
  obtain ⟨a,y,rfl,hs,_⟩ := hz
  have ha : P.F.proj (P.realise a y).val = a := (P.realise a y).property
  rw [ha] at hu
  obtain ⟨j,hj⟩ := L.fibre a hu
  have hv : L.u (P.realise a y).val = (show C.F.fibre (L.f a) from j.hom y).val := hj y
  rw [hv,point_val,total_realise]
  have ht : C.proj (show C.F.fibre (L.f a) from j.hom y).val = L.f a :=
    (show C.F.fibre (L.f a) from j.hom y).property
  rw [ht]
  refine ⟨preserve_smooth j hs,?_⟩
  exact Eq.symm (Quotient.sound ⟨j.hom,⟨j,rfl⟩,j.hom_mark,rfl⟩)


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

