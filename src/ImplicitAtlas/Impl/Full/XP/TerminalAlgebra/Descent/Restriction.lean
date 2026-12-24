import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Filtered

noncomputable section
open CategoryTheory Set
open scoped Topology
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 1000000
variable {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

theorem ambientK_subset_iff (S : Set X) (K L : KSet S) :
    (ambientK S K).1 ⊆ (ambientK S L).1 ↔ K.1 ⊆ L.1 := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := h ⟨x,hx,rfl⟩
    exact (Subtype.ext he) ▸ hy
  · exact fun h => Set.image_mono h

/-- The images of compact neighborhoods in the locally compact subspace
form a nonempty shrinking family with the required actual intersection. -/
theorem ambient_neighborhood_family (S : Set X) [LocallyCompactSpace S] (K : KSet S) :
    let T : Set (KSet X) := {L | ∃ M : KSet S, K.1 ⊆ interior M.1 ∧ L = ambientK S M}
    T.Nonempty ∧
    (∀ A ∈ T, ∀ B ∈ T, ∃ C ∈ T, C.1 ⊆ A.1 ∩ B.1) ∧
    (ambientK S K).1 = ⋂ L ∈ T, L.1 := by
  let T : Set (KSet X) := {L | ∃ M : KSet S, K.1 ⊆ interior M.1 ∧ L = ambientK S M}
  have ⟨L,hLc,hL,_⟩ := exists_compact_between K.property isOpen_univ (subset_univ K.1)
  let L₀ : KSet S := ⟨L,hLc⟩
  have h₀ : ambientK S L₀ ∈ T := ⟨L₀,hL,rfl⟩
  refine ⟨⟨ambientK S L₀,h₀⟩,?_,?_⟩
  · rintro A ⟨A',hA,rfl⟩ B ⟨B',hB,rfl⟩
    let C : KSet S := ⟨A'.1 ∩ B'.1,A'.property.inter_right B'.property.isClosed⟩
    have hC : K.1 ⊆ interior C.1 := by
      change K.1 ⊆ interior (A'.1 ∩ B'.1)
      rw [interior_inter]
      exact subset_inter hA hB
    refine ⟨ambientK S C,⟨C,hC,rfl⟩,?_⟩
    exact subset_inter (Set.image_mono inter_subset_left) (Set.image_mono inter_subset_right)
  · apply subset_antisymm
    · intro x hx
      apply mem_iInter₂.mpr
      rintro L ⟨L',hL',rfl⟩
      exact Set.image_mono (hL'.trans interior_subset) hx
    · intro x hx
      obtain ⟨y,hy,hyx⟩ := mem_iInter₂.mp hx (ambientK S L₀) h₀
      refine ⟨y,?_,hyx⟩
      by_contra hyK
      have hopen : IsOpen ({y} : Set S)ᶜ := isClosed_singleton.isOpen_compl
      have hsub : K.1 ⊆ ({y} : Set S)ᶜ := by
        intro z hz
        exact fun he => hyK ((Set.mem_singleton_iff.mp he) ▸ hz)
      obtain ⟨M,hMc,hM,hMy⟩ := exists_compact_between K.property hopen hsub
      let M' : KSet S := ⟨M,hMc⟩
      obtain ⟨z,hz,hzx⟩ := mem_iInter₂.mp hx (ambientK S M') ⟨M',hM,rfl⟩
      have e : z = y := Subtype.ext (hzx.trans hyx.symm)
      exact hMy hz (Set.mem_singleton_iff.mpr e)

/-- The restriction to a locally compact subspace satisfies the actual
compact continuity requirement by A.2.13 applied to the image family. -/
theorem restriction_continuity_proof (F : KComplex R X) (S : Set X) [LocallyCompactSpace S]
    (hc : compactContinuity F) : compactContinuity (restrictK F S) := by
  intro K i
  let T : Set (KSet X) := {L | ∃ M : KSet S, K.1 ⊆ interior M.1 ∧ L = ambientK S M}
  obtain ⟨hne,hd,he⟩ := ambient_neighborhood_family S K
  have H := filtered_intersection_proof F hc T hne hd (ambientK S K) he i
  constructor
  · intro a
    obtain ⟨L,⟨M,hM,rfl⟩,hKL,b,hb⟩ := H.1 a
    exact ⟨M,hM,(ambientK_subset_iff S K M).mp hKL,b,hb⟩
  · intro L hL hKL b hb
    obtain ⟨Q,⟨M,hM,rfl⟩,hML,hzero⟩ := H.2 (ambientK S L)
      ⟨L,hL,rfl⟩ ((ambientK_subset_iff S K L).mpr hKL) b hb
    exact ⟨M,hM,(ambientK_subset_iff S M L).mp hML,hzero⟩

theorem restriction_empty_proof (F : KComplex R X) (S : Set X)
    (h : emptyDescent F) : emptyDescent (restrictK F S) := by
  unfold emptyDescent
  change Acyclic (F.obj (ambientK S ⟨∅,isCompact_empty⟩))
  have he : ambientK S ⟨∅,isCompact_empty⟩ = ⟨∅,isCompact_empty⟩ :=
    Subtype.ext (Set.image_empty (Subtype.val : S → X))
  rw [he]
  exact h

theorem restriction_mv_proof (F : KComplex R X) (S : Set X)
    (h : mvDescent F) : mvDescent (restrictK F S) := by
  intro A B U I hU hI ha hb ia ib n z a b t hz hza hzb ht
  have hu : (ambientK S U).1 = (ambientK S A).1 ∪ (ambientK S B).1 := by
    change Subtype.val '' U.1 = Subtype.val '' A.1 ∪ Subtype.val '' B.1
    rw [hU,Set.image_union]
  have hi : (ambientK S I).1 = (ambientK S A).1 ∩ (ambientK S B).1 := by
    change Subtype.val '' I.1 = Subtype.val '' A.1 ∩ Subtype.val '' B.1
    rw [hI,Set.image_inter Subtype.val_injective]
  exact h (ambientK S A) (ambientK S B) (ambientK S U) (ambientK S I) hu hi
    (Set.image_mono ha) (Set.image_mono hb) (Set.image_mono ia) (Set.image_mono ib)
      n z a b t hz hza hzb ht

/-- Actual inverse image along the inclusion of a locally compact
subspace preserves homotopy K-sheaves and purity. -/
theorem restriction_proof (F : KComplex R X) (S : Set X) [LocallyCompactSpace S] :
    DescentStatement.restriction F S := by
  have hh : homK F → homK (restrictK F S) := fun h =>
    ⟨restriction_empty_proof F S h.1,restriction_mv_proof F S h.2.1,
      restriction_continuity_proof F S h.2.2⟩
  exact ⟨hh,fun h => restrictK_pure_of_homK F S h (hh h.1)⟩

end ImplicitAtlas.Full.HA
end
