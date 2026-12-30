import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Source

/-! Drop disposable marks after classification, retaining all total-space evaluations. -/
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

variable (hf : ∀ b ∈ V, ∀ i, follows (P.toData hP) i (β i) b)

def extended :=
  family (P.toData hP) hg V U (order n ℓ r) h
    (stable_extension (P.toData hP) hg V U (order n ℓ r) h hf)

include hβ in
theorem cut_stable (t : B (P.toData hP) hg V U) (y : PatchLabels P r)
    (he : decode P hP hg V U h t = y) (hy : valid (n := n) (ℓ := ℓ) y)
    (hs : IsStable (markedRelation g (n+r)) (marked y hy)) :
    IsStable (markedRelation g (n+r)) (cut P hP hg V U h t) := by
  subst y
  obtain ⟨_,hh⟩ := decoded P hP hg V U h hβ t
  rw [← hh]
  exact hs

theorem determined (x y : T (P.toData hP) hg V U)
    (hp : Pad.proj (res (P.toData hP) V) hg U x = Pad.proj (res (P.toData hP) V) hg U y)
    (hx : forget (P.toData hP) hg V U x = forget (P.toData hP) hg V U y) : x = y := by
  have hs := congrArg (Pad.right (baseChange hg r) U (M := (res (P.toData hP) V).B)) hp
  exact Prod.ext (Subtype.ext hx) hs

include hβ in
theorem eval_descend (t : B (P.toData hP) hg V U) (y : PatchLabels P r)
    (he : decode P hP hg V U h t = y) (q : P.T → T (P.toData hP) hg V U)
    (hq : ∀ x, P.F.proj x = y.1 → Pad.proj (res (P.toData hP) V) hg U (q x) = t ∧
      forget (P.toData hP) hg V U (q x) = x)
    (R : CurvePatch g (n+r)) (c : R.B) (u : T (P.toData hP) hg V U → R.T)
    (i : MarkedCurve.Iso (cut P hP hg V U h t) (R.obj c).val)
    (hi : ∀ x, u ((extended P hP hg V U h hf).realise t x).val = (R.realise c (i.hom x)).val) :
    ∃ l : valid (n := n) (ℓ := ℓ) y, ∃ j : MarkedCurve.Iso (marked y l) (R.obj c).val,
      ∀ x, u (q (P.realise y.1 x).val) = (R.realise c (j.hom x)).val := by
  subst y
  obtain ⟨l,_⟩ := decoded P hP hg V U h hβ t
  let z := decode P hP hg V U h t
  let j : MarkedCurve.Iso (marked z l) (R.obj c).val :=
    { lift := i.lift
      hom := i.hom
      hom_ν := i.hom_ν
      hom_mark := fun k => (congrArg i.hom (congrFun (decode_labels P hP hg V U h hβ t) k)).trans
        (i.hom_mark k) }
  refine ⟨l,j,fun x => ?_⟩
  have hx := hq _ (show P.F.proj (P.realise z.1 x).val = z.1 from (P.realise z.1 x).property)
  have hy : Pad.proj (res (P.toData hP) V) hg U
      ((extended P hP hg V U h hf).realise t x).val = t :=
    ((extended P hP hg V U h hf).realise t x).property
  exact (congrArg u (determined P hP hg V U _ _ (hx.1.trans hy.symm) hx.2)).trans (hi x)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
