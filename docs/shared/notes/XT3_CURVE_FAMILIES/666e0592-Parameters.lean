import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MarkNeighborhood

/-! Restrict to the base neighbourhood and take the product of coordinates. -/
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

abbrev res := restrictData F (V : Set F.B) V.isOpen
abbrev B := Pad.base (res F V) hg U
abbrev T := Pad.total (res F V) hg U

def loc (t : B F hg V U) : F.B := (show V from oldBase (res F V) hg U t).val
def coord (t : B F hg V U) : Coord r := (Pad.right (baseChange hg r) U t).val
def forget (x : T F hg V U) : F.T :=
  (show restrictTotal F V V.isOpen from oldTotal (res F V) hg U x).val

theorem loc_mem (t : B F hg V U) : loc F hg V U t ∈ V :=
  (show V from oldBase (res F V) hg U t).property

theorem loc_hol :
    ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,BaseModel g n) ω (loc F hg V U) :=
  (contMDiff_subtype_val (U := restrictBase F V V.isOpen)).comp
    (left_hol (baseChange hg r) U (M := (res F V).B))

theorem coord_hol (i : Fin r) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,ℂ) ω (fun t => coord F hg V U t i) :=
  (ContinuousLinearMap.proj i : Coord r →L[ℂ] ℂ).contMDiff.comp
    ((contMDiff_subtype_val (U := U)).comp (right_hol (baseChange hg r) U (M := (res F V).B)))

theorem forget_hol :
    ContMDiff 𝓘(ℂ,TotalModel g (n+r)) 𝓘(ℂ,TotalModel g n) ω (forget F hg V U) :=
  (contMDiff_subtype_val (U := restrictTotal F V V.isOpen)).comp
    (left_hol (totalChange hg r) U (M := (res F V).T))

variable (f : B F hg V U → F.T) (hf : ∀ t, F.F.proj (f t) = loc F hg V U t)

def lift (t : B F hg V U) : T F hg V U :=
  join (totalChange hg r) U (show restrictTotal F V V.isOpen from
    ⟨f t,show F.F.proj (f t) ∈ V by rw [hf]; exact loc_mem F hg V U t⟩)
    (Pad.right (baseChange hg r) U t)

theorem lift_proj (t : B F hg V U) :
    proj (res F V) hg U (lift F hg V U f hf t) = t :=
  congrArg (fun b : (res F V).B => join (baseChange hg r) U b (Pad.right (baseChange hg r) U t))
    (show (res F V).F.proj (oldTotal (res F V) hg U (lift F hg V U f hf t)) =
      oldBase (res F V) hg U t from Subtype.ext (hf t))

theorem lift_hol (h : ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g n) ω f) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (lift F hg V U f hf) := by
  let s : B F hg V U → restrictTotal F V V.isOpen :=
    fun t => oldTotal (res F V) hg U (lift F hg V U f hf t)
  have hs : ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g n) ω s :=
    fun t => (contMDiffWithinAt_opens_iff (restrictTotal F V V.isOpen) s univ t).mpr (h t)
  exact join_hol (totalChange hg r) U hs (right_hol (baseChange hg r) U)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
