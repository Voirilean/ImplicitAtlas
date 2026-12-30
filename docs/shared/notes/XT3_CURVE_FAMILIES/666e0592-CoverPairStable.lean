import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPadMarks

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


namespace Pairing

variable {N E : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ,ℂ) ω N] [Finite E]
  (br : E × Bool → N) (hi : Function.Injective br) (hc : ConnectedSpace (Base br hi))

abbrev genus := (nodal br hi hc).arithmeticGenus.toNat

variable {m : ℕ} (q : Fin m → N) (hq : Function.Injective q)
    (hd : ∀ j, q j ∉ range br)

def marked (hq : Function.Injective q) (hd : ∀ j, q j ∉ range br) :
    MarkedCurve (genus br hi hc) m where
  curve := nodal br hi hc
  mark j := point br hi (q j)
  legal := legal br hi q hq hd
  genus_eq := (Int.toNat_of_nonneg (nonnegative br hi hc)).symm

theorem stable (hm : 3 ≤ m) (h : ∀ c : ConnectedComponents N,
    ∃ u : Fin 3 → Fin m, Function.Injective u ∧
      ∀ j, ConnectedComponents.mk (q (u j)) = c) :
    IsStable (markedRelation (genus br hi hc) m) (marked br hi hc q hq hd) := by
  apply stableCriterion _ (by unfold stableRange;omega)
  rintro c ⟨_,hfin,h2⟩
  obtain ⟨u,hu,hc'⟩ := h c
  have hsub : range (q ∘ u) ⊆ specialOn (marked br hi hc q hq hd) c := by
    rintro _ ⟨i,rfl⟩
    exact ⟨hc' i,Or.inr ⟨u i,rfl⟩⟩
  have he := le_trans (ncard_le_ncard hsub hfin) h2
  rw [← Nat.card_coe_set_eq,Nat.card_congr (Equiv.ofInjective _ (hq.comp hu)).symm,
    Nat.card_eq_fintype_card,Fintype.card_fin] at he
  omega

end Pairing

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
