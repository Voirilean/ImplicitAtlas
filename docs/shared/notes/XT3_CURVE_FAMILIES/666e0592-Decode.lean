import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CastOrder
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingSections
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Variation

/-! Recover the old and moving labels from the enlarged source, erasing the disposable labels. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open Pad
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open Label
variable {g n ℓ r : ℕ} (P : CurvePatch g (n+ℓ)) (hP : WT.HolomorphicPatch P) (hg : stableRange g (n+ℓ))
    (V : Opens P.B) (U : Opens (Coord r))
    {a : P.B} {β : Fin (n+ℓ) → P.B → P.T}
    {φ : Fin r → PartialHomeomorph P.T (BaseModel g (n+ℓ) × ℂ)}
    (h : compatible (P.toData hP) V U a β φ)
    (hβ : ∀ i : Fin n, β (Fin.castAdd ℓ i) = P.F.mark (Fin.castAdd ℓ i))


def decode (t : B (P.toData hP) hg V U) : PatchLabels P r :=
  ⟨loc (P.toData hP) hg V U t,
    fun j => (curve (P.toData hP) hg V U (order n ℓ r) h t).mark (order n ℓ r (.inr j))⟩

def cut (t : B (P.toData hP) hg V U) : MarkedCurve g (n+r) :=
  dropAux (n := n+r) (r := ℓ)
    (castCurve (curve (P.toData hP) hg V U (order n ℓ r) h t) (count n ℓ r))

include hβ in
theorem decode_labels (t : B (P.toData hP) hg V U) :
    newLabels (n := n) (ℓ := ℓ) (P.obj (decode P hP hg V U h t).1).val
      (decode P hP hg V U h t).2 = (cut P hP hg V U h t).mark := by
  let F := P.toData hP
  let b := loc F hg V U t
  let A := curve F hg V U (order n ℓ r) h t
  funext i
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  simp only [newLabels,Function.comp_apply,Equiv.symm_apply_apply]
  cases k with
  | inl i =>
    change (P.obj b).val.mark (Fin.castAdd ℓ i) =
      A.mark ((finCongr (count n ℓ r)).symm (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))))
    rw [retained]
    apply (P.realise b).injective
    apply Subtype.ext
    refine (P.mark b (Fin.castAdd ℓ i)).trans ?_
    exact (congrFun (hβ i) b).symm.trans
      (label_eq F hg V U (order n ℓ r) h t (.inl (Fin.castAdd ℓ i))).symm
  | inr i =>
    exact congrArg A.mark (added (n := n) (ℓ := ℓ) i).symm

include hβ in
theorem decoded (t : B (P.toData hP) hg V U) :
    ∃ l : valid (n := n) (ℓ := ℓ) (decode P hP hg V U h t),
      marked (decode P hP hg V U h t) l = cut P hP hg V U h t := by
  have he := decode_labels P hP hg V U h hβ t
  have hl : valid (n := n) (ℓ := ℓ) (decode P hP hg V U h t) := by
    unfold valid
    rw [he]
    exact (cut P hP hg V U h t).legal
  refine ⟨hl,?_⟩
  unfold marked remarkCurve cut dropAux
  congr 1

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
