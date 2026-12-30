import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPairRank

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


namespace Pairing
variable {N E : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ,ℂ) ω N] [Finite E]
  (br : E × Bool → N) (hi : Function.Injective br)
  (hc : ConnectedSpace (Base br hi))

theorem counted :
    (nodal br hi hc).numNodes = Nat.card E := by
  change {c | ∃ x y, x ≠ y ∧ point br hi x = c ∧ point br hi y = c}.ncard = _
  rw [node_set]
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective _ (node_injective br hi)).symm

theorem nonnegative : 0 ≤ (nodal br hi hc).arithmeticGenus := by
  classical
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents N) :=
    ImplicitAtlas.Full.DM.Impl.ElementaryContraction.finite_connectedComponents N
  letI : Fintype (ConnectedComponents N) := Fintype.ofFinite _
  letI : Fintype E := Fintype.ofFinite _
  obtain ⟨x,_⟩ := (quotient_map br hi).surjective (@Classical.choice _ hc.toNonempty)
  have hle : (nodal br hi hc).numComponents ≤ (nodal br hi hc).numNodes + 1 := by
    rw [counted]
    change Nat.card (ConnectedComponents N) ≤ _
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact component_bound br hi hc x
  have hn : 0 ≤ ∑ᶠ k : ConnectedComponents N, ((nodal br hi hc).componentGenus k : ℤ) := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  unfold NodalCurve.arithmeticGenus
  change 0 ≤ (∑ᶠ k : ConnectedComponents N, ((nodal br hi hc).componentGenus k : ℤ)) +
    ((nodal br hi hc).numNodes : ℤ) - (nodal br hi hc).numComponents + 1
  omega

theorem branches (y : N) :
    y ∈ (nodal br hi hc).branchPoints ↔ y ∈ range br := by
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨e,v,rfl,_⟩ := other br hi he hz
    exact ⟨(e,v),rfl⟩
  rintro ⟨⟨e,v⟩,rfl⟩
  refine ⟨br (e,!v),?_,(node_eq br hi e v).trans (node_eq br hi e (!v)).symm⟩
  intro h
  have hh := congrArg Prod.snd (hi h)
  cases v <;> contradiction

omit [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ,ℂ) ω N] [Finite E] in
theorem legal {n : ℕ} (q : Fin n → N) (hq : Function.Injective q)
    (hd : ∀ j, q j ∉ range br) :
    legalMarks (point br hi) (fun j => point br hi (q j)) := by
  have hsingle : ∀ j x, point br hi (q j) = point br hi x → q j = x := by
    intro j x h
    by_contra hne
    obtain ⟨e,v,hv,_⟩ := other br hi h hne
    exact hd j ⟨(e,v),hv⟩
  refine ⟨fun j k h => hq (hsingle j _ h),?_⟩
  rintro j ⟨x,y,hxy,hx,hy⟩
  exact hxy ((hsingle _ _ hx.symm).symm.trans (hsingle _ _ hy.symm))

end Pairing

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
