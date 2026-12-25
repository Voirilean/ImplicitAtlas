import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Aux

/-!
# Refining by level sets of a locally constant map

If `Fam` contains the complements of separated open neighborhoods of the level sets of a
locally constant map `f` on a compact set `K`, then on the closure of any atom-refined piece
intersected with `K`, `f` is constant.
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full.DR

namespace FramedAux

theorem refineByAtoms_level_const {X : Type} [TopologicalSpace X]
    {P : SA.Pieces X} {Fam : Finset (Set X)}
    {K : KSet X} {β : Type} {f : ↥K.1 → β} {vals : Finset β} {V : β → Set X}
    (hFam : ∀ t ∈ vals, (V t)ᶜ ∈ Fam)
    (hVopen : ∀ t ∈ vals, IsOpen (V t))
    (hVsub : ∀ t ∈ vals, levelSet K f t ⊆ V t)
    (hVcl : ∀ t ∈ vals, closure (V t) ∩ K.1 = levelSet K f t)
    (hmem : ∀ y : ↥K.1, f y ∈ vals)
    {E : Set X} (hE : E ∈ (refineByAtoms P Fam).parts)
    {x y : X} (hxE : x ∈ closure E) (hyE : y ∈ closure E)
    (hxK : x ∈ K.1) (hyK : y ∈ K.1) :
    f ⟨y, hyK⟩ = f ⟨x, hxK⟩ := by
  classical
  obtain ⟨u, hu, A, hA, hEeq⟩ := refineByAtoms_piece_subset P Fam hE
  have hEA : E ⊆ A := by
    rw [hEeq]
    exact Set.inter_subset_right
  have hclEA : closure E ⊆ closure A := closure_mono hEA
  have hxA : x ∈ closure A := hclEA hxE
  have hyA : y ∈ closure A := hclEA hyE
  let t : β := f ⟨x, hxK⟩
  have ht : t ∈ vals := hmem ⟨x, hxK⟩
  have hxV : x ∈ V t := hVsub t ht ⟨hxK, rfl⟩
  have hAmeet : (A ∩ V t).Nonempty := by
    by_contra h
    have hAsub : A ⊆ (V t)ᶜ := fun z hz hzV => h ⟨z, hz, hzV⟩
    have hcl : closure A ⊆ (V t)ᶜ :=
      closure_minimal hAsub (hVopen t ht).isClosed_compl
    exact hcl hxA hxV
  have hAsubV : A ⊆ V t := by
    rw [mem_atoms_iff] at hA
    obtain ⟨S, hS, rfl⟩ := hA
    obtain ⟨a, haA, haV⟩ := hAmeet
    have hnotS : (V t)ᶜ ∉ S := by
      intro hS'
      exact ((haA (V t)ᶜ (hFam t ht)).mpr hS') haV
    intro z hzA
    by_contra hzV
    exact hnotS ((hzA (V t)ᶜ (hFam t ht)).mp hzV)
  have hyclV : y ∈ closure (V t) := closure_mono hAsubV hyA
  have hyL : y ∈ levelSet K f t := by
    have hyMem : y ∈ closure (V t) ∩ K.1 := ⟨hyclV, hyK⟩
    rw [hVcl t ht] at hyMem
    exact hyMem
  obtain ⟨_, hfy⟩ := hyL
  rw [hfy]

end FramedAux

end ImplicitAtlas.Full.DR
end
