import Mathlib
import ImplicitAtlas.Specs.Full.DR.LocalDual
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Basic

/-!
# Auxiliary constructions for framed partitions

Boolean atoms of a finite family of subsets, shrinking a finite open cover to a closed cover,
and finite level-set separation for locally constant maps on compact subsets.
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full.DR

namespace FramedAux

section Atoms

variable {X : Type}

/-- The atom of a finite family `Fam` cut out by the pattern `S`: points lying in exactly the
members of `Fam` that belong to `S`. -/
def atom (Fam : Finset (Set X)) (S : Finset (Set X)) : Set X :=
  {x | ∀ E ∈ Fam, x ∈ E ↔ E ∈ S}

/-- The finite partition of `X` into the Boolean atoms of `Fam`. -/
def atoms (Fam : Finset (Set X)) : Finset (Set X) := by
  classical
  exact Fam.powerset.image (atom Fam)

theorem mem_atoms_iff {Fam : Finset (Set X)} {A : Set X} :
    A ∈ atoms Fam ↔ ∃ S ∈ Fam.powerset, atom Fam S = A := by
  classical
  simp [atoms]

theorem atom_mem_iff {Fam S : Finset (Set X)} {x : X} :
    x ∈ atom Fam S ↔ ∀ E ∈ Fam, x ∈ E ↔ E ∈ S := Iff.rfl

theorem exists_atom_mem (Fam : Finset (Set X)) (x : X) :
    ∃ A ∈ atoms Fam, x ∈ A := by
  classical
  refine ⟨atom Fam (Fam.filter (fun E => x ∈ E)), ?_, ?_⟩
  · rw [mem_atoms_iff]
    refine ⟨Fam.filter (fun E => x ∈ E), ?_, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro E hE
    simp [Finset.mem_filter, hE]

theorem atoms_pairwiseDisjoint (Fam : Finset (Set X)) :
    ∀ A ∈ atoms Fam, ∀ B ∈ atoms Fam, A ≠ B → Disjoint A B := by
  classical
  intro A hA B hB hAB
  rw [mem_atoms_iff] at hA hB
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨T, hT, rfl⟩ := hB
  rw [Set.disjoint_left]
  intro x hxA hxB
  apply hAB
  have hSsub : S ⊆ Fam := Finset.mem_powerset.mp hS
  have hTsub : T ⊆ Fam := Finset.mem_powerset.mp hT
  have hST : S = T := by
    apply Finset.ext
    intro E
    constructor
    · intro hE
      have hEFam : E ∈ Fam := hSsub hE
      exact (hxB E hEFam).mp ((hxA E hEFam).mpr hE)
    · intro hE
      have hEFam : E ∈ Fam := hTsub hE
      exact (hxA E hEFam).mp ((hxB E hEFam).mpr hE)
  rw [hST]

/-- The partition of `X` into the atoms of a finite family. -/
def piecesOfAtoms (Fam : Finset (Set X)) : SA.Pieces X where
  parts := atoms Fam
  pairwiseDisjoint := by
    intro E hE F hF hEF
    exact atoms_pairwiseDisjoint Fam E hE F hF hEF
  covers := by
    intro x
    obtain ⟨A, hA, hx⟩ := exists_atom_mem Fam x
    exact ⟨A, hA, hx⟩

/-- An atom contained in a family member when it meets it. -/
theorem atom_subset_of_meets {Fam : Finset (Set X)} {A : Set X} (hA : A ∈ atoms Fam)
    {E : Set X} (hE : E ∈ Fam) (hmeet : (A ∩ E).Nonempty) : A ⊆ E := by
  classical
  rw [mem_atoms_iff] at hA
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨x, hxA, hxE⟩ := hmeet
  have hxS : E ∈ S := (hxA E hE).mp hxE
  intro y hy
  exact (hy E hE).mpr hxS

/-- An atom disjoint from a family member is contained in its complement. -/
theorem atom_subset_compl_of_not_meets {Fam : Finset (Set X)} {A : Set X}
    (hA : A ∈ atoms Fam) {E : Set X} (hE : E ∈ Fam) (hdisj : ¬ (A ∩ E).Nonempty) :
    A ⊆ Eᶜ := by
  intro y hy hyE
  exact hdisj ⟨y, hy, hyE⟩

end Atoms

section Refine

variable {X : Type}

/-- Refine a partition by intersecting every piece with every atom of `Fam`. -/
def refineByAtoms (P : SA.Pieces X) (Fam : Finset (Set X)) : SA.Pieces X := by
  classical
  refine
    { parts := (P.parts ×ˢ atoms Fam).image (fun p => p.1 ∩ p.2)
      pairwiseDisjoint := ?_
      covers := ?_ }
  · intro E hE F hF hEF
    rw [Finset.mem_image] at hE hF
    obtain ⟨⟨v, A⟩, hmem, rfl⟩ := hE
    obtain ⟨⟨w, B⟩, hmem', rfl⟩ := hF
    have hv : v ∈ P.parts := (Finset.mem_product.mp hmem).1
    have hA : A ∈ atoms Fam := (Finset.mem_product.mp hmem).2
    have hw : w ∈ P.parts := (Finset.mem_product.mp hmem').1
    have hB : B ∈ atoms Fam := (Finset.mem_product.mp hmem').2
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hEF
    have hvx : x ∈ v := hx.1
    have hwx : x ∈ w := hx'.1
    have hvw : v = w := by
      by_contra hne
      exact Set.disjoint_left.mp (P.pairwiseDisjoint hv hw hne) hvx hwx
    have hAx : x ∈ A := hx.2
    have hBx : x ∈ B := hx'.2
    have hAB : A = B := by
      by_contra hne
      exact Set.disjoint_left.mp (atoms_pairwiseDisjoint Fam A hA B hB hne) hAx hBx
    rw [hvw, hAB]
  · intro x
    obtain ⟨v, hv, hxv⟩ := P.covers x
    obtain ⟨A, hA, hxA⟩ := exists_atom_mem Fam x
    refine ⟨v ∩ A, ?_, ⟨hxv, hxA⟩⟩
    rw [Finset.mem_image]
    exact ⟨(v, A), Finset.mem_product.mpr ⟨hv, hA⟩, rfl⟩

theorem le_refineByAtoms (P : SA.Pieces X) (Fam : Finset (Set X)) :
    P ≤ refineByAtoms P Fam := by
  classical
  intro F hF
  rw [refineByAtoms] at hF
  simp only [Finset.mem_image, Finset.mem_product] at hF
  obtain ⟨⟨v, A⟩, ⟨hv, _⟩, rfl⟩ := hF
  exact ⟨v, hv, Set.inter_subset_left⟩

theorem refineByAtoms_piece_subset (P : SA.Pieces X) (Fam : Finset (Set X))
    {E : Set X} (hE : E ∈ (refineByAtoms P Fam).parts) :
    ∃ (v : Set X) (hv : v ∈ P.parts) (A : Set X), A ∈ atoms Fam ∧ E = v ∩ A := by
  classical
  rw [refineByAtoms] at hE
  simp only [Finset.mem_image, Finset.mem_product] at hE
  obtain ⟨⟨v, A⟩, ⟨hv, hA⟩, rfl⟩ := hE
  exact ⟨v, hv, A, hA, rfl⟩

end Refine

section ShrinkCover

variable {X : Type} [TopologicalSpace X]
variable {ι : Type*}

/-- Shrinking a finite open cover to a finite closed cover inside it, with one open set of the
cover left untouched. -/
theorem exists_closed_cover_subset_aux [NormalSpace X] [DecidableEq ι] (s : Finset ι) :
    ∀ (U : ι → Set X) (V : Set X), (∀ i, IsOpen (U i)) → IsOpen V →
      Set.univ ⊆ V ∪ ⋃ i ∈ s, U i →
      ∃ C : ι → Set X, (∀ i ∈ s, IsClosed (C i)) ∧ (∀ i ∈ s, C i ⊆ U i) ∧
        Set.univ ⊆ V ∪ ⋃ i ∈ s, C i := by
  induction s using Finset.induction_on with
  | empty =>
      intro U V hUo hVo hcov
      refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · simpa using hcov
  | @insert a s ha ih =>
      intro U V hUo hVo hcov
      classical
      let W0 : Set X := V ∪ ⋃ i ∈ s, U i
      have hW0o : IsOpen W0 := hVo.union (isOpen_biUnion fun i _ => hUo i)
      have hKsub : W0ᶜ ⊆ U a := by
        intro x hx
        have hc := hcov (Set.mem_univ x)
        have hc' : x ∈ W0 ∪ U a := by
          have h : x ∈ V ∪ (U a ∪ ⋃ i ∈ s, U i) := by
            simpa [Finset.set_biUnion_insert] using hc
          simpa [W0, Set.union_assoc, Set.union_left_comm, Set.union_comm] using h
        rcases hc' with hW0 | hUa
        · exact absurd hW0 hx
        · exact hUa
      obtain ⟨W, hWo, hKW, hclW⟩ :=
        normal_exists_closure_subset hW0o.isClosed_compl (hUo a) hKsub
      have hcov' : Set.univ ⊆ (V ∪ W) ∪ ⋃ i ∈ s, U i := by
        intro x _
        by_cases hx : x ∈ W0
        · have hx' : x ∈ V ∪ ⋃ i ∈ s, U i := hx
          rcases hx' with hV | hUs
          · exact Or.inl (Or.inl hV)
          · exact Or.inr hUs
        · exact Or.inl (Or.inr (hKW hx))
      obtain ⟨C, hCclosed, hCsub, hCcov⟩ :=
        ih U (V ∪ W) hUo (hVo.union hWo) hcov'
      refine ⟨fun i => if i = a then closure W else C i, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · simpa [hia] using isClosed_closure
        · simp [hia]
          exact hCclosed i (Finset.mem_of_mem_insert_of_ne hi hia)
      · intro i hi
        by_cases hia : i = a
        · subst hia
          simpa using hclW
        · simp [hia]
          exact hCsub i (Finset.mem_of_mem_insert_of_ne hi hia)
      · intro x _
        have h := hCcov (Set.mem_univ x)
        rcases h with hVW | hCU
        · rcases hVW with hV | hW
          · exact Or.inl hV
          · refine Or.inr ?_
            rw [Set.mem_iUnion₂]
            exact ⟨a, Finset.mem_insert_self a s, by simpa using subset_closure hW⟩
        · rw [Set.mem_iUnion₂] at hCU
          obtain ⟨i, his, hxi⟩ := hCU
          have hia : i ≠ a := fun hh => ha (hh ▸ his)
          exact Or.inr (Set.mem_iUnion₂.mpr
            ⟨i, Finset.mem_insert_of_mem his, by simp [hia, hxi]⟩)

/-- Shrinking a finite open cover to a closed cover inside it. -/
theorem exists_closed_cover_subset [NormalSpace X] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hcov : Set.univ ⊆ ⋃ i ∈ s, U i) :
    ∃ C : ι → Set X, (∀ i ∈ s, IsClosed (C i)) ∧ (∀ i ∈ s, C i ⊆ U i) ∧
      Set.univ ⊆ ⋃ i ∈ s, C i := by
  have hcov' : Set.univ ⊆ (∅ : Set X) ∪ ⋃ i ∈ s, U i := by simpa using hcov
  obtain ⟨C, h1, h2, h3⟩ :=
    exists_closed_cover_subset_aux (X := X) s U ∅ hUo isOpen_empty hcov'
  exact ⟨C, h1, h2, by simpa using h3⟩

end ShrinkCover

section Level

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The set of points of the compact set `K` where `f` takes the value `t`. -/
def levelSet {β : Type} (K : KSet X) (f : ↥K.1 → β) (t : β) : Set X :=
  {x | ∃ hx : x ∈ K.1, f ⟨x, hx⟩ = t}

theorem levelSet_eq_image {β : Type} (K : KSet X) (f : ↥K.1 → β) (t : β) :
    levelSet K f t = Subtype.val '' {y : ↥K.1 | f y = t} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩

theorem levelSet_isCompact {β : Type} (K : KSet X) {f : ↥K.1 → β}
    (hf : IsLocallyConstant f) (t : β) : IsCompact (levelSet K f t) := by
  haveI : CompactSpace ↥K.1 := isCompact_iff_compactSpace.mp K.2
  rw [levelSet_eq_image]
  exact (hf.isClosed_fiber t).isCompact.image continuous_subtype_val

/-- Finite level-set decomposition of a locally constant map on a compact set, separating the
level sets into disjoint open neighborhoods whose closures meet `K` exactly in the level. -/
theorem exists_levelSeparation {β : Type} (K : KSet X) (f : ↥K.1 → β)
    (hf : IsLocallyConstant f) :
    ∃ (vals : Finset β) (V : β → Set X),
      (∀ y, f y ∈ vals) ∧
      (∀ t ∈ vals, IsOpen (V t)) ∧
      (∀ t ∈ vals, levelSet K f t ⊆ V t) ∧
      (∀ t ∈ vals, closure (V t) ∩ K.1 = levelSet K f t) := by
  classical
  haveI : CompactSpace ↥K.1 := isCompact_iff_compactSpace.mp K.2
  let fLC : LocallyConstant ↥K.1 β := LocallyConstant.mk f hf
  let vals : Finset β := fLC.range_finite.toFinset
  have hmem : ∀ y : ↥K.1, f y ∈ vals := by
    intro y
    have h : f y ∈ Set.range f := ⟨y, rfl⟩
    simpa [vals, Set.Finite.coe_toFinset] using fLC.range_finite.mem_toFinset.mpr h
  have hex : ∀ t : β, ∃ V : Set X, IsOpen V ∧ levelSet K f t ⊆ V ∧
      closure V ∩ K.1 = levelSet K f t := by
    intro t
    let L : Set X := levelSet K f t
    let Lrest : Set X := ⋃ μ ∈ vals.erase t, levelSet K f μ
    have hLc : IsCompact L := levelSet_isCompact K hf t
    have hLrestc : IsCompact Lrest := by
      apply Finset.isCompact_biUnion
      intro μ _
      exact levelSet_isCompact K hf μ
    have hdisj : Disjoint L Lrest := by
      rw [Set.disjoint_left]
      intro x hxL hxR
      rw [Set.mem_iUnion₂] at hxR
      obtain ⟨μ, hμ, hxμ⟩ := hxR
      have hμ' : μ ≠ t := (Finset.mem_erase.mp hμ).1
      obtain ⟨hxK, hfx⟩ := hxL
      obtain ⟨hxK', hfx'⟩ := hxμ
      have hsame : f ⟨x, hxK⟩ = f ⟨x, hxK'⟩ := rfl
      have hμt : μ = t := hfx'.symm.trans (hsame.symm.trans hfx)
      exact hμ' hμt
    obtain ⟨U, W, hUo, hWo, hLU, hLW, hUW⟩ :=
      SeparatedNhds.of_isCompact_isCompact hLc hLrestc hdisj
    refine ⟨U, hUo, hLU, ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      have hxK : x ∈ K.1 := hx.2
      have hxlevel : x ∈ levelSet K f (f ⟨x, hxK⟩) := ⟨hxK, rfl⟩
      by_cases heq : f ⟨x, hxK⟩ = t
      · rw [← heq]
        exact hxlevel
      · exfalso
        have hxR : x ∈ Lrest := by
          refine Set.mem_iUnion₂.mpr ⟨f ⟨x, hxK⟩, ?_, hxlevel⟩
          exact Finset.mem_erase.mpr ⟨heq, hmem _⟩
        have hxW : x ∈ W := hLW hxR
        have hsub : U ⊆ Wᶜ := fun z hz hzW => Set.disjoint_left.mp hUW hz hzW
        have hxcl : x ∈ closure U := hx.1
        have hxWc : x ∈ Wᶜ := closure_minimal hsub hWo.isClosed_compl hxcl
        exact hxWc hxW
    · intro x hx
      exact ⟨subset_closure (hLU hx), hx.1⟩
  choose V hVo hVsub hVcl using hex
  exact ⟨vals, V, hmem, fun t _ => hVo t, fun t _ => hVsub t, fun t _ => hVcl t⟩

end Level

end FramedAux

end ImplicitAtlas.Full.DR
end
