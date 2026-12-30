import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PointHol

/-! A family of disjoint sections over the product of the two neighbourhoods. -/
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
variable (a : F.B) (β : Fin n → F.B → F.T)
    (φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ))

def compatible : Prop :=
  (∀ i, ∃ x, disc F a x (φ i)) ∧ ∀ b ∈ V, ∀ w ∈ U, allowed F a β φ (b,w)

variable {a β φ}
theorem all_allowed (h : compatible F V U a β φ) (t : B F hg V U) :
    allowed F a β φ (loc F hg V U t,coord F hg V U t) :=
  h.2 _ (loc_mem F hg V U t) _ (Pad.right (baseChange hg r) U t).property

variable (e : Fin n ⊕ Fin r ≃ Fin (n+r))
def place (a : F.B) (β : Fin n → F.B → F.T)
    (φ : Fin r → PartialHomeomorph F.T (BaseModel g n × ℂ)) (i : Fin (n+r)) (t : B F hg V U) :=
  places F a β φ (loc F hg V U t,coord F hg V U t) (e.symm i)

theorem place_proj (h : compatible F V U a β φ) (i : Fin (n+r)) (t : B F hg V U) :
    F.F.proj (place F hg V U e a β φ i t) = loc F hg V U t := by
  unfold place
  cases e.symm i with
  | inl j => exact ((all_allowed F hg V U h t).1 j).2
  | inr j =>
    obtain ⟨_,hd⟩ := h.1 j
    exact point_proj F hd ((all_allowed F hg V U h t).2.1 j)

theorem place_hol (h : compatible F V U a β φ) (i : Fin (n+r)) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g n) ω (place F hg V U e a β φ i) := by
  unfold place
  cases e.symm i with
  | inl j =>
    intro t
    exact (((all_allowed F hg V U h t).1 j).1).comp t (loc_hol F hg V U t)
  | inr j =>
    obtain ⟨_,hd⟩ := h.1 j
    exact moving_hol F hg V U hd j (fun t => (all_allowed F hg V U h t).2.1 j)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
