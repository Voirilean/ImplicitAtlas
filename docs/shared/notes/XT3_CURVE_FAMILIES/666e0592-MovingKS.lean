import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingSections
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Independent

/-! A chart with independent moving labels through an arbitrary legal marked extension. -/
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
    (e : Fin n ⊕ Fin r ≃ Fin (n+r)) (h : compatible F V U a F.F.mark φ)

def embed (e : Fin n ⊕ Fin r ≃ Fin (n+r)) : Fin n ↪ Fin (n+r) where
  toFun i := e (.inl i)
  inj' _ _ h := Sum.inl.inj (e.injective h)

theorem original (i : Fin n) :
    sect F hg V U e h (embed e i) = oldMark (res F V) hg U i := by
  funext t
  apply Prod.ext
  · apply Subtype.ext
    change places F a F.F.mark φ (loc F hg V U t,coord F hg V U t)
      (e.symm (e (.inl i))) = F.F.mark i (loc F hg V U t)
    rw [e.symm_apply_apply]
    rfl
  · rfl

theorem stable (t : B F hg V U) :
    IsStable (markedRelation g (n+r)) (curve F hg V U e h t) :=
  keep_stable (res F V) hg U (sect F hg V U e h) (sect_hol F hg V U e h)
    (sect_proj F hg V U e h) (sect_distinct F hg V U e h) (embed e) (original F hg V U e h) t

theorem moving_KS (t : B F hg V U) (ht : KSInjective F (loc F hg V U t)) :
    KSInjective (family F hg V U e h (stable F hg V U e h)) t := by
  let κ := fun (i : Fin r) (y : (res F V).T) =>
    (φ i (show restrictTotal F V V.isOpen from y).val).2
  have hr : ∀ i u, forget F hg V U (sect F hg V U e h (e (.inr i)) u) =
      point F a (φ i) (loc F hg V U u) (coord F hg V U u i) := by
    intro i u
    change places F a F.F.mark φ (loc F hg V U u,coord F hg V U u)
      (e.symm (e (.inr i))) = _
    rw [e.symm_apply_apply]
    rfl
  refine independent (res F V) hg U (sect F hg V U e h) (sect_hol F hg V U e h)
    (sect_proj F hg V U e h) (sect_distinct F hg V U e h) (embed e) (original F hg V U e h)
    t (restrict_KSInjective F V V.isOpen _ ht) (fun i => e (.inr i)) κ ?_ ?_
  · intro i
    obtain ⟨_,hd⟩ := h.1 i
    apply read_hol F V hd
    change forget F hg V U (sect F hg V U e h (e (.inr i)) t) ∈ (φ i).source
    rw [hr]
    exact (φ i).map_target ((all_allowed F hg V U h t).2.1 i).2
  intro i u
  change (φ i (forget F hg V U (sect F hg V U e h (e (.inr i)) u))).2 = _
  rw [hr]
  exact congrArg Prod.snd ((φ i).right_inv ((all_allowed F hg V U h u).2.1 i).2)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
