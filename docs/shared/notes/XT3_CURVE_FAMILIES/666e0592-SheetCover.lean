import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SheetDegree
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SheetRestriction

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers
variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] [T2Space M]
  [T2Space Y] [CompactSpace M]

/-- On a connected subset of the regular values of a proper finite map,
use the same finite indexing type for the local sheets. -/
theorem finite_cover {p : M → Y} (hp : Continuous p)
    (B : Set Y) (hB : IsPreconnected B) (a : B)
    (hg : ∀ z ∈ B, {x | p x = z}.Finite)
    (ha : ∃ x, p x = a.val)
    (hl : ∀ x, p x ∈ B → ∃ H : PartialHomeomorph M Y,
      x ∈ H.source ∧ p =ᶠ[𝓝 x] H) :
    let d := Nat.card {x : M // p x = a.val}
    ∀ z : B, ∃ T : Trivialization (Fin d) (restricted p B), z ∈ T.baseSet := by
  classical
  let d := Nat.card {x : M // p x = a.val}
  haveI : Finite {x : M // p x = a.val} := (hg _ a.property).to_subtype
  obtain ⟨x,hx⟩ := ha
  haveI : Nonempty {x : M // p x = a.val} := ⟨⟨x,hx⟩⟩
  have hd : 0 < d := Nat.card_pos
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hc : ∀ z ∈ B, Nat.card {x : M // p x = z} = d :=
    constant_number hB (fun z => Nat.card {x : M // p x = z})
      (fun z hz => sheet_number hp z (hg _ hz) (fun x he => hl x (he.symm ▸ hz))) a.property
  dsimp only
  intro z
  haveI : Finite {x : M // p x = z.val} := (hg _ z.property).to_subtype
  let e : Fin d ≃ {x : M // p x = z.val} :=
    (finCongr (hc z.val z.property).symm).trans (Finite.equivFin _).symm
  let q : Fin d → M := Subtype.val ∘ e
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have hz : ∀ i, p (q i) = z.val := fun i => (e i).property
  have hz' : ∀ x, p x = z.val → ∃ i, q i = x := by
    intro x hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨s,U,ho,hu,_,hs⟩ := all_sheets hp z.val q hq hz hz' fun i =>
    hl _ (by rw [hz];exact z.property)
  exact restrict_triv hp z s U ho hu hs
end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
