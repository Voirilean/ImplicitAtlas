import Mathlib
import ImplicitAtlas.Specs.Full.HA.OpenCechSupports

/-!
# Filtered intersections of compact sets and the canonical comparison (Pardon, Lemma A.1.10)

Let `A` be a filtered family of compact subsets of a Hausdorff space `X`, with intersection
`K_∩ = ⋂ A`, and let `G` be a compact module diagram satisfying (Sh_K3).  The canonical map
`filteredComparison G A : colim_{K ∈ A} G(K) → G(K_∩)` is then an isomorphism.

Following Pardon's proof, the only inputs are
* (Sh_K3) at each member and at `K_∩`;
* the topological fact that if `U ⊇ K_∩` is open then some member `K ∈ A` satisfies `K ⊆ U`
  (cover one member by `U ∪ (X \\ K')` over the members `K'` and use a finite subcover together
  with filteredness);
* independence of the chosen member, which is where filteredness of `A` enters.

The statement `filteredSections G A ≅ G(K_∩)` is proved by showing that the cocone
`filteredCocone G A` is a colimit.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages

section Cancellation

/-- Cancelling an isomorphism in a nested composition. -/
theorem comp_inv_comp_cancel {C : Type*} [Category C] {A B D : C} {f : A ⟶ B} [IsIso f]
    (θ : A ⟶ D) : f ≫ (inv f ≫ θ) = θ := by
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- An isomorphism can be cancelled on the left. -/
theorem iso_cancel_left {C : Type*} [Category C] {A B D : C} {f : A ⟶ B} [IsIso f] {g h : B ⟶ D}
    (w : f ≫ g = f ≫ h) : g = h := by
  have e1 : ∀ θ : B ⟶ D, inv f ≫ (f ≫ θ) = θ := fun θ => by
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  calc g = inv f ≫ (f ≫ g) := (e1 g).symm
    _ = inv f ≫ (f ≫ h) := by rw [w]
    _ = h := e1 h

end Cancellation

variable {R X : Type} [CommRing R] [TopologicalSpace X]

section FilteredCompacts

variable [T2Space X] (A : FilteredCompacts X)

/-- Every finite set of members of a filtered family has a member of the family below all of
them. -/
theorem exists_mem_le_finset (t : Finset A.members) :
    ∃ M ∈ A.family, ∀ K ∈ t, M ≤ (K : KSet X) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · obtain ⟨K, hK⟩ := A.nonempty
    exact ⟨K, hK, by simp⟩
  · intro K t hK ih
    obtain ⟨M, hM, hMt⟩ := ih
    obtain ⟨N, hN, hNM, hNK⟩ := A.directed M hM (K : KSet X) K.2
    refine ⟨N, hN, fun L hL => ?_⟩
    rcases Finset.mem_insert.mp hL with rfl | hL
    · exact hNK
    · exact hNM.trans (hMt L hL)

/-- Compactness input of Lemma A.1.10: if the filtered intersection `K_∩` is contained in an
open set `U`, then already one member of the family is contained in `U`. -/
theorem exists_mem_subset_of_subset_meetCompact {U : Opens X}
    (hU : (meetCompact A).1 ⊆ U.1) : ∃ K : A.members, (K : KSet X).1 ⊆ U.1 := by
  classical
  obtain ⟨K₀, hK₀⟩ := A.nonempty
  -- Cover `K₀` by the open sets `U ∪ (X \ K)`, `K` ranging over the family.
  have hcover : ∀ x ∈ K₀.1, ∃ K : A.members, x ∈ U.1 ∪ ((K : KSet X).1)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ U.1
    · exact ⟨⟨K₀, hK₀⟩, Or.inl hxU⟩
    · have hxm : x ∉ (meetCompact A).1 := fun h => hxU (hU h)
      rw [mem_meetCompact A] at hxm
      push_neg at hxm
      obtain ⟨K, hK, hxK⟩ := hxm
      exact ⟨⟨K, hK⟩, Or.inr hxK⟩
  have hopen : ∀ K : A.members, IsOpen (U.1 ∪ ((K : KSet X).1)ᶜ) := fun K =>
    U.2.union (isOpen_compl_iff.mpr (K : KSet X).2.isClosed)
  obtain ⟨t, ht⟩ := K₀.2.elim_finite_subcover
      (fun K : A.members => (U.1 ∪ ((K : KSet X).1)ᶜ : Set X)) hopen
      (fun x hx => Set.mem_iUnion.mpr (hcover x hx))
  obtain ⟨M, hM, hMt⟩ := exists_mem_le_finset A (insert ⟨K₀, hK₀⟩ t)
  refine ⟨⟨M, hM⟩, fun x hx => ?_⟩
  have hx₀ : x ∈ K₀.1 := hMt _ (Finset.mem_insert_self _ _) hx
  obtain ⟨K, hKt, hxK⟩ := Set.mem_iUnion₂.mp (ht hx₀)
  rcases (show x ∈ U.1 ∨ x ∈ ((K : KSet X).1)ᶜ from hxK) with h | h
  · exact h
  · exact absurd (hMt K (Finset.mem_insert_of_mem hKt) hx) h

/-- A choice, for each open neighbourhood `U` of `K_∩`, of a member of the family contained
in `U` (cofinality of the members among the open neighbourhoods of `K_∩`). -/
def chooseMember (U : OpenAround (meetCompact A).1) : A.members :=
  Classical.choose (exists_mem_subset_of_subset_meetCompact A U.2)

theorem chooseMember_subset (U : OpenAround (meetCompact A).1) :
    ((chooseMember A U : KSet X).1) ⊆ U.1.1 :=
  Classical.choose_spec (exists_mem_subset_of_subset_meetCompact A U.2)

end FilteredCompacts

section Comparison

variable [T2Space X] (G : CompactModule R X) (A : FilteredCompacts X)

/-- Independence of the chosen member: for two members `K, L` contained in an open `U`, the
maps `G(U) → c.pt` obtained by projecting onto `K` (resp. `L`) and applying the leg of a cocone
`c` over the filtered diagram agree. -/
theorem filtered_leg_indep {c : Cocone (filteredDiagram G A)} {U : Opens X} (K L : A.members)
    (hK : (K : KSet X).1 ⊆ U.1) (hL : (L : KSet X).1 ⊆ U.1) :
    insideπ G U (K : KSet X) hK ≫ c.ι.app (op K) =
      insideπ G U (L : KSet X) hL ≫ c.ι.app (op L) := by
  obtain ⟨M, hM, hMK, hML⟩ := A.directed (K : KSet X) K.2 (L : KSet X) L.2
  have e1 : ∀ (P : A.members) (hMP : M ≤ (P : KSet X)) (hP : (P : KSet X).1 ⊆ U.1),
      insideπ G U (P : KSet X) hP ≫ c.ι.app (op P) =
        insideπ G U M (Set.Subset.trans hMP hP) ≫ c.ι.app (op ⟨M, hM⟩) := by
    intro P hMP hP
    have hle : (⟨M, hM⟩ : A.members) ≤ P := hMP
    have f : op P ⟶ op (⟨M, hM⟩ : A.members) := Quiver.Hom.op (homOfLE hle)
    have h2 : (filteredDiagram G A).map f ≫ c.ι.app (op (⟨M, hM⟩ : A.members)) =
        c.ι.app (op P) := c.ι.naturality f
    have hmap : (filteredDiagram G A).map f = G.res (P : KSet X) M hMP := rfl
    rw [hmap] at h2
    rw [← h2, ← Category.assoc, insideπ_res G U (P : KSet X) M hP hMP]
  exact (e1 K hMK hK).trans (e1 L hML hL).symm

/-- The leg at `U` of the cocone induced by `c`: project a section over `U ⊇ K_∩` onto the
chosen member `K_U ⊆ U` and apply the leg of `c` at `K_U`. -/
def inducedLeg (c : Cocone (filteredDiagram G A)) (U : OpenAround (meetCompact A).1) :
    insideSections G U.1 ⟶ c.pt :=
  insideπ G U.1 (chooseMember A U) (chooseMember_subset A U) ≫ c.ι.app (op (chooseMember A U))

theorem inducedLeg_res (c : Cocone (filteredDiagram G A)) {U V : OpenAround (meetCompact A).1}
    (h : V.1 ≤ U.1) : insideRes G h ≫ inducedLeg G A c V = inducedLeg G A c U := by
  have h1 : insideRes G h ≫ insideπ G V.1 (chooseMember A V) (chooseMember_subset A V) =
      insideπ G U.1 (chooseMember A V) (Set.Subset.trans (chooseMember_subset A V) h) :=
    insideRes_π G h _ _
  rw [inducedLeg, ← Category.assoc, h1]
  exact filtered_leg_indep G A _ _ _ _

/-- The cocone over the open-neighbourhood diagram of `K_∩` induced by a cocone `c` over the
filtered diagram. -/
def inducedCocone (c : Cocone (filteredDiagram G A)) :
    Cocone (openAroundDiagram (alphaToOpen G) (meetCompact A).1) where
  pt := c.pt
  ι :=
    { app := fun U => inducedLeg G A c U.unop
      naturality := by
        intro U V f
        have h' : V.unop.1 ≤ U.unop.1 := leOfHom f.unop
        have hmap : (openAroundDiagram (alphaToOpen G) (meetCompact A).1).map f =
            insideRes G h' := rfl
        rw [hmap]
        exact inducedLeg_res G A c h' }

/-- The canonical map from `G(K_∩)` to the point of a cocone `c` over the filtered diagram:
identify `G(K_∩)` with the colimit over open neighbourhoods of `K_∩` via (Sh_K3), and push a
section over `U ⊇ K_∩` to the chosen member `K_U ⊆ U`. -/
def filteredDesc (c : Cocone (filteredDiagram G A)) [IsIso (alphaCounitAt G (meetCompact A))] :
    G.obj (meetCompact A) ⟶ c.pt :=
  inv (alphaCounitAt G (meetCompact A)) ≫
    colimit.desc (openAroundDiagram (alphaToOpen G) (meetCompact A).1) (inducedCocone G A c)

theorem filteredDesc_eq (c : Cocone (filteredDiagram G A)) [IsIso (alphaCounitAt G (meetCompact A))] :
    alphaCounitAt G (meetCompact A) ≫ filteredDesc G A c =
      colimit.desc (openAroundDiagram (alphaToOpen G) (meetCompact A).1) (inducedCocone G A c) :=
  comp_inv_comp_cancel _

theorem inducedLeg_eq (c : Cocone (filteredDiagram G A)) [IsIso (alphaCounitAt G (meetCompact A))]
    (U : OpenAround (meetCompact A).1) :
    insideπ G U.1 (meetCompact A) U.2 ≫ filteredDesc G A c = inducedLeg G A c U := by
  have hdesc := colimit.ι_desc (inducedCocone G A c) (op U)
  have e0 : insideπ G U.1 (meetCompact A) U.2 =
      aroundι (alphaToOpen G) U.1 (meetCompact A) U.2 ≫ alphaCounitAt G (meetCompact A) :=
    (aroundι_alphaCounitAt G U.1 (meetCompact A) U.2).symm
  rw [e0, Category.assoc, filteredDesc_eq G A c]
  exact hdesc

/-- Variant of `inducedLeg_eq` for an open set together with the inclusion of `K_∩`. -/
theorem inducedLeg_eq' (c : Cocone (filteredDiagram G A)) [IsIso (alphaCounitAt G (meetCompact A))]
    (U : Opens X) (hU : (meetCompact A).1 ⊆ U.1) :
    insideπ G U (meetCompact A) hU ≫ filteredDesc G A c = inducedLeg G A c ⟨U, hU⟩ :=
  inducedLeg_eq G A c ⟨U, hU⟩

/-- **Pardon, Lemma A.1.10**: the cocone with vertex `G(K_∩)` is a colimit of the filtered
diagram, provided (Sh_K3) holds. -/
def isColimit_filteredCocone (hG : shKThree G) : IsColimit (filteredCocone G A) := by
  haveI hKc : IsIso (alphaCounitAt G (meetCompact A)) := hG (meetCompact A)
  refine ⟨fun c => filteredDesc G A c, ?_, ?_⟩
  · intro c j
    haveI : IsIso (alphaCounitAt G (j.unop : KSet X)) := hG j.unop
    have hcocone : (filteredCocone G A).ι.app j =
        G.res (j.unop : KSet X) (meetCompact A) (meetCompact_le A j.unop) := rfl
    rw [hcocone]
    apply iso_cancel_left (f := alphaCounitAt G (j.unop : KSet X))
    refine around_ext (A := c.pt) ?_
    intro U hUK
    have hπ := aroundι_alphaCounitAt G U (j.unop : KSet X) hUK
    show aroundι (alphaToOpen G) U (j.unop : KSet X) hUK ≫
        (alphaCounitAt G (j.unop : KSet X) ≫
          (G.res (j.unop : KSet X) (meetCompact A) (meetCompact_le A j.unop) ≫ filteredDesc G A c)) =
      aroundι (alphaToOpen G) U (j.unop : KSet X) hUK ≫
        (alphaCounitAt G (j.unop : KSet X) ≫ c.ι.app (op j.unop))
    calc aroundι (alphaToOpen G) U (j.unop : KSet X) hUK ≫
          (alphaCounitAt G (j.unop : KSet X) ≫
            (G.res (j.unop : KSet X) (meetCompact A) (meetCompact_le A j.unop) ≫ filteredDesc G A c))
        = (aroundι (alphaToOpen G) U (j.unop : KSet X) hUK ≫ alphaCounitAt G (j.unop : KSet X)) ≫
            (G.res (j.unop : KSet X) (meetCompact A) (meetCompact_le A j.unop) ≫ filteredDesc G A c) :=
          (Category.assoc _ _ _).symm
      _ = insideπ G U (j.unop : KSet X) hUK ≫
            (G.res (j.unop : KSet X) (meetCompact A) (meetCompact_le A j.unop) ≫ filteredDesc G A c) := by
          rw [hπ]
      _ = (insideπ G U (j.unop : KSet X) hUK ≫
            G.res (j.unop : KSet X) (meetCompact A) (meetCompact_le A j.unop)) ≫ filteredDesc G A c :=
          (Category.assoc _ _ _).symm
      _ = insideπ G U (meetCompact A) (Set.Subset.trans (meetCompact_le A j.unop) hUK) ≫
            filteredDesc G A c := by
          rw [insideπ_res G U (j.unop : KSet X) (meetCompact A) hUK (meetCompact_le A j.unop)]
      _ = inducedLeg G A c ⟨U, Set.Subset.trans (meetCompact_le A j.unop) hUK⟩ :=
          inducedLeg_eq' G A c U _
      _ = insideπ G U (j.unop : KSet X) hUK ≫ c.ι.app (op j.unop) :=
          (filtered_leg_indep G A j.unop
            (chooseMember A ⟨U, Set.Subset.trans (meetCompact_le A j.unop) hUK⟩) hUK
            (chooseMember_subset A ⟨U, Set.Subset.trans (meetCompact_le A j.unop) hUK⟩)).symm
      _ = aroundι (alphaToOpen G) U (j.unop : KSet X) hUK ≫
            (alphaCounitAt G (j.unop : KSet X) ≫ c.ι.app (op j.unop)) := by
          rw [← Category.assoc, hπ]
  · intro c m hm
    apply iso_cancel_left (f := alphaCounitAt G (meetCompact A))
    refine around_ext (A := c.pt) ?_
    intro U hU
    have hπ := aroundι_alphaCounitAt G U (meetCompact A) hU
    have hres : insideπ G U (chooseMember A ⟨U, hU⟩) (chooseMember_subset A ⟨U, hU⟩) ≫
        G.res (chooseMember A ⟨U, hU⟩ : KSet X) (meetCompact A)
          (meetCompact_le A (chooseMember A ⟨U, hU⟩)) =
        insideπ G U (meetCompact A) hU :=
      (insideπ_res G U _ (meetCompact A) _ _).trans rfl
    have hmM : G.res (chooseMember A ⟨U, hU⟩ : KSet X) (meetCompact A)
          (meetCompact_le A (chooseMember A ⟨U, hU⟩)) ≫ m =
        c.ι.app (op (chooseMember A ⟨U, hU⟩)) := hm (op (chooseMember A ⟨U, hU⟩))
    calc aroundι (alphaToOpen G) U (meetCompact A) hU ≫ (alphaCounitAt G (meetCompact A) ≫ m)
        = (aroundι (alphaToOpen G) U (meetCompact A) hU ≫ alphaCounitAt G (meetCompact A)) ≫ m :=
          (Category.assoc _ _ _).symm
      _ = insideπ G U (meetCompact A) hU ≫ m := by rw [hπ]
      _ = (insideπ G U (chooseMember A ⟨U, hU⟩) (chooseMember_subset A ⟨U, hU⟩) ≫
            G.res (chooseMember A ⟨U, hU⟩ : KSet X) (meetCompact A)
              (meetCompact_le A (chooseMember A ⟨U, hU⟩))) ≫ m := by
          rw [← hres]
      _ = insideπ G U (chooseMember A ⟨U, hU⟩) (chooseMember_subset A ⟨U, hU⟩) ≫
            (G.res (chooseMember A ⟨U, hU⟩ : KSet X) (meetCompact A)
              (meetCompact_le A (chooseMember A ⟨U, hU⟩)) ≫ m) :=
          Category.assoc _ _ _
      _ = insideπ G U (chooseMember A ⟨U, hU⟩) (chooseMember_subset A ⟨U, hU⟩) ≫
            c.ι.app (op (chooseMember A ⟨U, hU⟩)) := by rw [hmM]
      _ = inducedLeg G A c ⟨U, hU⟩ := rfl
      _ = insideπ G U (meetCompact A) hU ≫ filteredDesc G A c := (inducedLeg_eq' G A c U hU).symm
      _ = aroundι (alphaToOpen G) U (meetCompact A) hU ≫
            (alphaCounitAt G (meetCompact A) ≫ filteredDesc G A c) := by
          rw [← Category.assoc, hπ]

/-- **Pardon, Lemma A.1.10**: the canonical comparison from the filtered colimit to the sections
over the filtered intersection is an isomorphism. -/
theorem isIso_filteredComparison (hG : shKThree G) : IsIso (filteredComparison G A) := by
  have hc : IsColimit (filteredCocone G A) := isColimit_filteredCocone G A hG
  have hfc : ∀ j : (A.members)ᵒᵖ, colimit.ι (filteredDiagram G A) j ≫ filteredComparison G A =
      (filteredCocone G A).ι.app j := fun j => filteredComparison_ι G A j.unop
  have hcomp : filteredComparison G A ≫ hc.desc (colimit.cocone (filteredDiagram G A)) = 𝟙 _ := by
    apply colimit.hom_ext
    intro j
    have h1 : colimit.ι (filteredDiagram G A) j ≫
        (filteredComparison G A ≫ hc.desc (colimit.cocone (filteredDiagram G A))) =
        (colimit.cocone (filteredDiagram G A)).ι.app j := by
      rw [← Category.assoc, hfc]
      exact hc.fac (colimit.cocone (filteredDiagram G A)) j
    rw [h1]
    exact (Category.comp_id _).symm
  have hinv : hc.desc (colimit.cocone (filteredDiagram G A)) ≫ filteredComparison G A = 𝟙 _ := by
    have h1 : hc.desc (colimit.cocone (filteredDiagram G A)) ≫ filteredComparison G A =
        hc.desc (filteredCocone G A) :=
      hc.uniq (s := filteredCocone G A)
        (m := hc.desc (colimit.cocone (filteredDiagram G A)) ≫ filteredComparison G A) (fun j => by
        rw [← Category.assoc, hc.fac]
        exact hfc j)
    rw [h1]
    exact (hc.uniq (s := filteredCocone G A) (m := 𝟙 _) (fun _ => Category.comp_id _)).symm
  exact Iso.isIso_hom (Iso.mk (filteredComparison G A) _ hcomp hinv)

end Comparison

/-- **Pardon, Lemma A.1.10** (filtered colimit comparison).  For every compact module diagram
satisfying (Sh_K3) and every filtered family of compact sets, the canonical map from the
filtered colimit to the sections over the filtered intersection is an isomorphism. -/
theorem filtered_sections {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : FilteredIntersectionStatement R X :=
  fun G hG A => isIso_filteredComparison G A hG

end ImplicitAtlas.Full.XP.SheafImages
