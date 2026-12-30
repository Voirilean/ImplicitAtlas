import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shadow
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MarkDiscs

/-! A connected smooth piece in a single fibre lies on a single component of its normalization. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open Pad
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
variable {g n r : ℕ} (F : CurveFamilyData g n)

open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks

def atFibre (b : F.B) (z : (F.obj b).val.curve.N) :=
  (F.realise b ((F.obj b).val.curve.ν z)).val

theorem single_lift (b : F.B) (z w : (F.obj b).val.curve.N)
    (hz : atFibre F b z ∈ Sm F) (he : atFibre F b z = atFibre F b w) : z = w := by
  apply (F.norm b).injective
  have hv : (F.geom.norm b).ν (F.norm b z) = (F.geom.norm b).ν (F.norm b w) := by
    rw [← F.descent,← F.descent]
    exact Subtype.ext he
  exact (F.geom.norm b).unique_lift (F.norm b z) (F.norm b w) (by rw [← F.descent]; exact hz) hv

theorem same_component (b : F.B) (S : Set F.T) (hS : IsPreconnected S)
    (hp : ∀ x ∈ S, F.F.proj x = b) (hs : S ⊆ Sm F)
    (z w : (F.obj b).val.curve.N) (hz : atFibre F b z ∈ S) (hw : atFibre F b w ∈ S) :
    ConnectedComponents.mk z = ConnectedComponents.mk w := by
  haveI := F.geom.total_hausdorff
  let D := E (F.obj b).val (ConnectedComponents.mk z)
  have hd : IsClopen D := isClopen_E _ _
  have hc : Continuous (atFibre F b) := continuous_subtype_val.comp
    ((F.realise b).continuous.comp (F.obj b).val.curve.isQuotientMap.continuous)
  let A := atFibre F b '' D
  let C := atFibre F b '' Dᶜ
  have hA : IsClosed A := (hd.1.isCompact.image hc).isClosed
  have hC : IsClosed C := (hd.2.isClosed_compl.isCompact.image hc).isClosed
  have cover : S ⊆ A ∪ C := by
    intro y hy
    obtain ⟨u,hu⟩ := (F.realise b).surjective ⟨y,hp y hy⟩
    obtain ⟨v,hv⟩ := (F.obj b).val.curve.ν_surjective u
    have e : atFibre F b v = y := by
      unfold atFibre
      rw [hv,hu]
    by_cases hh : v ∈ D
    · exact .inl ⟨v,hh,e⟩
    exact .inr ⟨v,hh,e⟩
  have sep : ∀ y ∈ S, y ∈ A → y ∈ C → False := by
    rintro _ hy ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
    exact hv ((single_lift F b u v (hs hy) he.symm) ▸ hu)
  have sub : S ⊆ Cᶜ ∪ Aᶜ := fun y hy => or_iff_not_imp_left.mpr
    (fun h h' => sep y hy h' (not_not.mp h))
  by_contra he
  have hzA : atFibre F b z ∈ A := ⟨z,rfl,rfl⟩
  have hwC : atFibre F b w ∈ C := ⟨w,fun h => he (Eq.symm h),rfl⟩
  obtain ⟨y,hy,hc',ha'⟩ := hS _ _ hC.isOpen_compl hA.isOpen_compl sub
    ⟨_,hz,sep _ hz hzA⟩ ⟨_,hw,fun h => sep _ hw h hwC⟩
  exact (cover hy).elim ha' hc'

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
