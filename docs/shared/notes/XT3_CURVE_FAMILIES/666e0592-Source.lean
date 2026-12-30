import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Recover
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Enlarge

/-! Pad the source family while allowing new labels to coincide with discarded ones. -/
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


theorem source (y : PatchLabels P r) (hy : valid (n := n) (ℓ := ℓ) y) :
    ∃ (V : Opens P.B) (U : Opens (Coord r))
      (β : Fin (n+ℓ) → P.B → P.T)
      (φ : Fin r → PartialHomeomorph P.T (BaseModel g (n+ℓ) × ℂ)),
      y.1 ∈ V ∧ (0 : Coord r) ∈ U ∧
      (∀ i : Fin n, β (Fin.castAdd ℓ i) = P.F.mark (Fin.castAdd ℓ i)) ∧
      (∀ b ∈ V, ∀ i, follows (P.toData hP) i (β i) b) ∧
      (∀ i, disc (P.toData hP) y.1 (P.realise y.1 (y.2 i)).val (φ i)) ∧
      compatible (P.toData hP) V U y.1 β φ := by
  let x := fun i => (P.realise y.1 (y.2 i)).val
  let A := marked y hy
  have ho : ∀ i : Fin n, A.mark (finSumFinEquiv (.inl i : Fin n ⊕ Fin r)) =
      (P.obj y.1).val.mark (Fin.castAdd ℓ i) :=
    remarkCurve_old (P.obj y.1).val y.2 hy
  have hn : ∀ i : Fin r, A.mark (finSumFinEquiv (.inr i : Fin n ⊕ Fin r)) = y.2 i :=
    remarkCurve_new (P.obj y.1).val y.2 hy
  have hp : ∀ i, P.F.proj (x i) = y.1 ∧ x i ∈ Sm (P.toData hP) := by
    intro i
    refine ⟨(P.realise _ _).property, ordinary (P.toData hP) y.1 (y.2 i) ?_⟩
    exact fun h' => A.mark_not_mem_nodes _ (by rw [hn]; exact h')
  have hi : Function.Injective x := by
    intro i j hij
    have he := (P.realise y.1).injective (Subtype.ext hij)
    exact Sum.inr.inj (finSumFinEquiv.injective (A.legal.1 ((hn i).trans (he.trans (hn j).symm))))
  let J := (range (Fin.castAdd ℓ : Fin n → Fin (n+ℓ)))ᶜ
  have hj : ∀ i, i ∉ J → ∀ j, P.F.mark i y.1 ≠ x j := by
    intro i hnot j e
    obtain ⟨k,rfl⟩ := not_not.mp hnot
    have he := (P.realise y.1).injective (Subtype.ext ((P.mark _ _).trans e))
    exact Sum.inl_ne_inr (finSumFinEquiv.injective (A.legal.1 ((ho k).trans (he.trans (hn j).symm))))
  obtain ⟨V,U,β,φ,ha,h0,hb,hf,hφ,h⟩ := extension_window (P.toData hP) y.1 J x hp hi hj
  exact ⟨V,U,β,φ,ha,h0,fun i => hb _ (fun hh => hh ⟨i,rfl⟩),hf,hφ,h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
