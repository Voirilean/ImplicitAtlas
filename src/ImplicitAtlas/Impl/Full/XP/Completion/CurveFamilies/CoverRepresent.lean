import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverUnbranched
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverValues

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open scoped Manifold ContDiff
open ImplicitAtlas.Full.AN
namespace Covers

variable {g n : ℕ}

theorem represent (A : StableMarked g n) (hn : A.val.curve.nodes = ∅) :
    ∃ (r : ℕ) (q : Fin r → RiemannSphere) (F : A.val.curve.N → RiemannSphere) (d : ℕ),
      3 ≤ r ∧ r ≤ 3*g+n+4 ∧ Function.Injective q ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F ∧
      (∀ t, (F ⁻¹' {t}).Finite) ∧ Function.Surjective F ∧
      (∀ j, F ((normalizeSmooth A.val.curve hn).symm (A.val.mark j)) ∈ Set.range q) ∧
      0 < d ∧ d ≤ g+1 ∧
      ∀ z : ↥((Set.range q)ᶜ : Set RiemannSphere),
        ∃ T : Trivialization (Fin d) (restricted F (Set.range q)ᶜ), z ∈ T.baseSet := by
  haveI := A.val.curve.connected
  let e := normalizeSmooth A.val.curve hn
  obtain ⟨p⟩ := (inferInstance : Nonempty A.val.curve.C)
  obtain ⟨F,S,hF,_,hf,hs,hl⟩ := bounded_projection A hn (e.symm p)
  obtain ⟨r,q,hr,hr',hq,hq',hm⟩ := values F S hs (fun j => e.symm (A.val.mark j))
  obtain ⟨d,hd,hd',ht⟩ := outside_critical g F hF.continuous hf S hl (Set.range q)
    (Set.finite_range q) hq'
  refine ⟨r,q,F,d,hr,hr',hq,hF,?_,?_,hm,hd,hd',ht⟩
  · intro t
    obtain ⟨T,hT,_⟩ := hf t
    exact T.finite_toSet.subset fun x hx => (hT x).mpr hx
  intro t
  obtain ⟨T,hT,_,⟨x,hx⟩⟩ := hf t
  exact ⟨x,(hT x).mp hx⟩

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
