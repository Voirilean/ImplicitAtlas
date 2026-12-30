import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Allowed

/-! Ordered sections over the extended base and their realized labels. -/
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
variable {a : F.B} {β : Fin n → F.B → F.T}
    {φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ)}
    (e : Fin n ⊕ Fin r ≃ Fin (n+r))
    (h : compatible F V U a β φ)

def sect (i : Fin (n+r)) : B F hg V U → T F hg V U :=
  lift F hg V U _ (place_proj F hg V U e h i)

theorem sect_proj (i : Fin (n+r)) (t : B F hg V U) :
    Pad.proj (res F V) hg U (sect F hg V U e h i t) = t :=
  lift_proj F hg V U _ (place_proj F hg V U e h i) t

theorem sect_hol (i : Fin (n+r)) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (sect F hg V U e h i) :=
  lift_hol F hg V U _ (place_proj F hg V U e h i) (place_hol F hg V U e h i)

theorem sect_distinct (t : B F hg V U) : Function.Injective (fun i => sect F hg V U e h i t) := by
  intro i j hij
  exact e.symm.injective ((all_allowed F hg V U h t).2.2 (congrArg (forget F hg V U) hij))

def curve (t : B F hg V U) : MarkedCurve g (n+r) :=
  Pad.obj (res F V) hg U (sect F hg V U e h) (sect_hol F hg V U e h)
    (sect_proj F hg V U e h) (sect_distinct F hg V U e h) t

theorem label_eq (t : B F hg V U) (k : Fin n ⊕ Fin r) :
    (F.realise (loc F hg V U t) ((curve F hg V U e h t).mark (e k))).val =
      places F a β φ (loc F hg V U t,coord F hg V U t) k := by
  have h' := congrArg (forget F hg V U) (Pad.mark (res F V) hg U (sect F hg V U e h)
    (sect_hol F hg V U e h) (sect_proj F hg V U e h) (sect_distinct F hg V U e h) t (e k))
  refine h'.trans ?_
  change places F a β φ _ (e.symm (e k)) = _
  rw [e.symm_apply_apply]

def family (hst : ∀ t, IsStable (markedRelation g (n+r)) (curve F hg V U e h t)) :=
  Pad.data (res F V) hg U (sect F hg V U e h) (sect_hol F hg V U e h)
    (sect_proj F hg V U e h) (sect_distinct F hg V U e h) hst

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
