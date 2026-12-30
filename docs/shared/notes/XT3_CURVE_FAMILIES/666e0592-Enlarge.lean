import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ForgetSections
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Extend

/-! Extend a KS-injective family through a prescribed larger marked fibre. -/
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
  (A : MarkedCurve g (n+r)) (e : MarkedCurve.Iso (dropAux (n := n) (r := r) A) (F.obj a).val)

def extend_iso (ha : a ∈ V) (h0 : (0 : Coord r) ∈ U) (hφ : ∀ i, disc F a (last F A e i) (φ i)) :
    MarkedCurve.Iso A ((expanded F hg V U h).obj (center F hg V U a ha h0)).val where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark := by
    intro k
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective k
    let t := center F hg V U a ha h0
    cases i with
    | inl i => exact (e.hom_mark i).trans (old_label F hg V U h t i).symm
    | inr i =>
      apply (F.realise a).injective
      exact Subtype.ext ((label_eq F hg V U finSumFinEquiv h t (.inr i)).trans
        (at_zero F (hφ i))).symm

include hg e in
theorem enlarge (hk : KSInjective F a) :
    ∃ (G : CurveFamilyData g (n+r)) (b : G.B)
      (_ : MarkedCurve.Iso A (G.obj b).val) (d : G.B → F.B) (q : G.T → F.T),
      KSInjective G b ∧ Continuous d ∧ Continuous q ∧
        ∀ t, ∃ i : MarkedCurve.Iso (dropAux (n := n) (r := r) (G.obj t).val) (F.obj (d t)).val,
          ∀ x, q (G.realise t x).val = (F.realise (d t) (i.hom x)).val := by
  obtain ⟨V,U,φ,ha,h0,hφ,h⟩ := plain_window F a (last F A e)
    (extra_valid F A e) (extra_inj F A e) (extra_disjoint F A e)
  let t := center F hg V U a ha h0
  exact ⟨expanded F hg V U h,t,extend_iso F hg V U h A e ha h0 hφ,
    loc F hg V U,forget F hg V U,moving_KS F hg V U finSumFinEquiv h t hk,
    (loc_hol F hg V U).continuous,(forget_hol F hg V U).continuous,
    fun b => ⟨restore F hg V U h b,forget_realise F hg V U h b⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
