import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Decode
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.EncodeTotal

/-! Lift each nearby admissible tuple and all of its total-space evaluations. -/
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


theorem read_tuple (t : B (P.toData hP) hg V U) (y : PatchLabels P r)
    (hb : loc (P.toData hP) hg V U t = y.1)
    (hw : ∀ i, point (P.toData hP) a (φ i) y.1 (coord (P.toData hP) hg V U t i) =
      (P.realise y.1 (y.2 i)).val) : decode P hP hg V U h t = y := by
  obtain ⟨b,p⟩ := y
  change loc (P.toData hP) hg V U t = b at hb
  subst b
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  apply (P.realise (loc (P.toData hP) hg V U t)).injective
  exact Subtype.ext ((label_eq (P.toData hP) hg V U (order n ℓ r) h t (.inr i)).trans (hw i))

local instance : TopologicalSpace (PatchLabels P r) := labelTop P r

theorem recover (z : PatchLabels P r)
    (he : a = z.1) (ha : a ∈ V) (h0 : (0 : Coord r) ∈ U)
    (hφ : ∀ i, disc (P.toData hP) a (P.realise z.1 (z.2 i)).val (φ i)) :
    ∃ (S : Set (PatchLabels P r)) (f : PatchLabels P r → B (P.toData hP) hg V U)
      (q : PatchLabels P r × P.T → T (P.toData hP) hg V U),
      IsOpen S ∧ z ∈ S ∧ ContinuousOn f S ∧ ContinuousOn q (domain S) ∧
      ∀ y ∈ S, decode P hP hg V U h (f y) = y ∧
        ∀ x, P.F.proj x = y.1 → Pad.proj (res (P.toData hP) V) hg U (q (y,x)) = f y ∧
          forget (P.toData hP) hg V U (q (y,x)) = x := by
  subst a
  let b := fun y : PatchLabels P r => y.1
  let p := fun (y : PatchLabels P r) i => (P.realise y.1 (y.2 i)).val
  have hc : Continuous (fun y => (b y,p y)) := continuous_induced_dom
  obtain ⟨S,f,ho,hz,hf,_,hd⟩ := encode (P.toData hP) hg V U b p z φ hc.fst
    (fun i => (continuous_apply i).comp hc.snd)
    (fun y i => (P.realise y.1 (y.2 i)).property) hφ ha h0
  obtain ⟨q,hq,hq'⟩ := encode_total (P.toData hP) hg V U b S f ⟨z,hz⟩ hf
    (fun y hy => (hd y hy).1)
  exact ⟨S,f,q,ho,hz,hf,hq,fun y hy => ⟨read_tuple P hP hg V U h (f y) y
    (hd y hy).1 (hd y hy).2,hq' y hy⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
