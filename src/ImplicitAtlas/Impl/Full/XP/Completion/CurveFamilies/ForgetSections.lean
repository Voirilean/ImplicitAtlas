import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingKS
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Encode
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Density

/-! Recover the original marked curve from a family with additional moving points. -/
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

variable (hg : stableRange g n) (V : Opens F.B) (U : Opens (Coord r))
variable {a : F.B} {φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ)}
    (h : compatible F V U a F.F.mark φ)

def expanded := family F hg V U finSumFinEquiv h (stable F hg V U finSumFinEquiv h)

theorem ordinary (b : F.B) (x : (F.obj b).val.curve.C) (hx : x ∉ (F.obj b).val.curve.nodes) :
    (F.realise b x).val ∈ Sm F := by
  by_contra h'
  exact hx ((singular F b x).mp h')

theorem old_label (t : B F hg V U) (i : Fin n) :
    ((expanded F hg V U h).obj t).val.mark (Fin.castAdd r i) =
      (F.obj (loc F hg V U t)).val.mark i := by
  apply (F.realise (loc F hg V U t)).injective
  exact Subtype.ext ((label_eq F hg V U finSumFinEquiv h t (.inl i)).trans (F.mark _ i).symm)

def restore (t : B F hg V U) :
    MarkedCurve.Iso (dropAux (n := n) (r := r) ((expanded F hg V U h).obj t).val)
      (F.obj (loc F hg V U t)).val where
  lift := (MarkedCurve.Iso.refl (F.obj (loc F hg V U t)).val).lift
  hom := Equiv.refl _
  hom_ν := fun _ => rfl
  hom_mark := old_label F hg V U h t

theorem forget_realise (t : B F hg V U) (x : ((expanded F hg V U h).obj t).val.curve.C) :
    forget F hg V U ((expanded F hg V U h).realise t x).val =
      (F.realise (loc F hg V U t) ((restore F hg V U h t).hom x)).val := rfl

variable (A : MarkedCurve g (n+r)) (e : MarkedCurve.Iso (dropAux (n := n) (r := r) A) (F.obj a).val)

def last (i : Fin r) : F.T :=
  (F.realise a (e.hom (A.mark (Fin.natAdd n i)))).val

theorem extra_valid (i : Fin r) : F.F.proj (last F A e i) = a ∧ last F A e i ∈ Sm F :=
  ⟨(F.realise a _).property,ordinary F a _ (fun hn =>
    A.mark_not_mem_nodes _ ((e.mem_nodes_iff _).mp hn))⟩

theorem extra_inj : Function.Injective (last F A e) := by
  intro i j hij
  have he := A.legal.1 (e.hom.injective ((F.realise a).injective (Subtype.ext hij)))
  exact Sum.inr.inj ((finSumFinEquiv (m := n) (n := r)).injective
    (show finSumFinEquiv (.inr i : Fin n ⊕ Fin r) = finSumFinEquiv (.inr j : Fin n ⊕ Fin r) from he))

theorem extra_disjoint (i : Fin n) (j : Fin r) : F.F.mark i a ≠ last F A e j := by
  intro he
  have hw := (F.realise a).injective (Subtype.ext ((F.mark a i).trans he))
  have h' := A.legal.1 (e.hom.injective ((e.hom_mark i).trans hw))
  exact Sum.inl_ne_inr ((finSumFinEquiv (m := n) (n := r)).injective
    (show finSumFinEquiv (.inl i : Fin n ⊕ Fin r) = finSumFinEquiv (.inr j : Fin n ⊕ Fin r) from h'))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
