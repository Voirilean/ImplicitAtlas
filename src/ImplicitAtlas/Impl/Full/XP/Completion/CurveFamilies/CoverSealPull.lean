import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPorts

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {J N M X : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace M] [ChartedSpace ℂ M] {d : ℕ}


variable [Finite J] [CompactSpace N] [Nonempty N] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [TopologicalSpace X] [T2Space X]
  {p : M → X} {Z : N → X} {r : ℝ} {B : J → N}
  {R : J → ℝ} {v : J → ℂ → X} {P : J → Equiv.Perm (Fin d)}
  {L : J → Finset (Fin d)} {u : J → Fin d → ℂ → M}

/-- Seal the inverse image of the exterior along all lifted rims at once. -/
theorem seal_pull (hp : Continuous p) (hps : Function.Surjective p)
    (hr : 0 < r) (hb : buffered B r)
    (hR : ∀ j, r ≤ R j) (hR' : ∀ j, R j ≤ 2*r)
    (ho : IsOpen (Z '' openRegion B r)) (hc : ContinuousOn Z (openRegion B r))
    (hi : InjOn Z (openRegion B r))
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = Z ((window (B j)).symm z))
    (hn : ∀ j z, ‖z‖ = r/2 → v j z ∉ Z '' openRegion B r)
    (hu : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (u j)) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : CompactSpace T)
      (_ : ChartedSpace ℂ T) (_ : IsManifold 𝓘(ℂ,ℂ) ω T)
      (f : PartialHomeomorph M T) (h : Ports L → PartialHomeomorph ℂ T),
      f.source = exterior B r Z p ∧ (∀ k, (h k).source = cap (speeds P L k) (R k.1)) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm f.target ∧
      (∀ k, ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h k) (h k).source ∧
        ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (h k).symm (h k).target) ∧
      (∀ x ∈ exterior B r Z p, ∀ k z, z ∈ cap (speeds P L k) (R k.1) → (f x = h k z ↔
        z ∈ collar (speeds P L k) (r/2) (R k.1) ∧ u k.1 k.2.val z = x)) ∧
      Pairwise (fun j k => Disjoint (h j).target (h k).target) ∧
      f.target ∪ (⋃ j, (h j).target) = univ := by
  let W : Opens M := ⟨exterior B r Z p,ho.preimage hp⟩
  haveI : Nonempty W := (exterior_nonempty hb hr hps Z).to_subtype
  refine seal_surface W (nucleus B r Z p) (nucleus_compact hb hr hp hc) (nucleus_sub hr)
    (speeds P L) (fun _ => r/2) (fun _ => 3*r/4) (fun k => R k.1)
    (fun _ => degreeAt_pos _ _) (fun _ => by positivity) (fun _ => by linarith)
    (fun k => by linarith [hR k.1]) (fun k => u k.1 k.2.val) ?_
    (fun k => (hu k.1).2.1 _ k.2.property) (fun k => (hu k.1).2.2.1 _ k.2.property)
    (rim_disjoint hr hb hR' hi hv hu) ?_ ?_ (fun _ => rim_fill hr hR hv hu)
  · intro k z hz
    obtain ⟨ho',he⟩ := rim_project hr hb hR' hv hu k hz
    exact ⟨_,ho',he.symm⟩
  · exact fun k z ha hb' => ((hu k.1).1 _ k.2.property z ha hb').1
  intro k z hz h
  have he := ((hu k.1).1 _ k.2.property z hz.ge (by rw [hz];linarith [hR k.1])).2
  exact hn k.1 _ hz (he ▸ (show p (u k.1 k.2.val z) ∈ Z '' openRegion B r from h))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
