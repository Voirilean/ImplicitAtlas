import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.LocalPartition

/-! # Combinatorial lemmas connecting `topCechIdx`, `stairTop`, and `localCocycle` -/

open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

section LocalCoverAux

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℕ} (f : C(VFC.Rn d, X)) (hf : Topology.IsOpenEmbedding f)

omit [T2Space X] in
theorem topCechIdx_image_ref :
    (topCechIdx f hf).image (stairPartRef f hf) = stairFaces d d := by
  ext i
  simp only [topCechIdx, Finset.mem_image, Finset.mem_univ, true_and, stairFaces, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, Fin.is_le a, (stairPartRef_inner f hf a).symm⟩
  · rintro ⟨a, _, rfl⟩
    exact ⟨(nerveEnum (stairPart f hf)).symm (innerPart f hf a), ⟨a, rfl⟩, stairPartRef_inner f hf a⟩

omit [T2Space X] in
theorem cechValue_localCocycle_top (U : {T : Finset (Fin (stairPart f hf).parts.card) // T.card = d + 1})
    (hU : U.1 = topCechIdx f hf) :
    cechValue (stairPart f hf) d (localCocycle f hf) U.1 U.2 =
      HA.CompactCech.refineSign ℚ (stairPartRef f hf) U.1 := by
  have hex : ∃ z, ∀ i ∈ U.1, z ∈ closure (nerveEnum (stairPart f hf) i).val :=
    ⟨f 0, fun i hi => by
      rw [hU] at hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      rw [(nerveEnum _).apply_symm_apply]; exact mem_closure_innerPart_zero f hf a⟩
  unfold cechValue; rw [dif_pos hex]
  have hface : cechFace (stairPart f hf) d U.1 U.2 hex = topNerveFace f hf := by
    apply Subtype.ext; ext E
    simp only [cechFace, topNerveFace, hU, topCechIdx, Finset.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, ((nerveEnum _).apply_symm_apply _).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(nerveEnum _).symm (innerPart f hf a), ⟨a, rfl⟩, (nerveEnum _).apply_symm_apply _⟩
  rw [hface]; unfold localCocycle; rw [Finsupp.linearCombination_single, one_smul, if_pos rfl, hU]

omit [T2Space X] in
theorem cechValue_localCocycle_ne (U : {T : Finset (Fin (stairPart f hf).parts.card) // T.card = d + 1})
    (hU : U.1 ≠ topCechIdx f hf) :
    cechValue (stairPart f hf) d (localCocycle f hf) U.1 U.2 = 0 := by
  unfold cechValue; split_ifs with hex
  · have hne : cechFace (stairPart f hf) d U.1 U.2 hex ≠ topNerveFace f hf := fun heq => hU <| by
      have hval := congrArg Subtype.val heq
      ext i; simp only [topCechIdx, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have : nerveEnum (stairPart f hf) i ∈ (topNerveFace f hf).1 :=
          hval ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp this
        exact ⟨a, (nerveEnum _).symm_apply_eq.mpr ha⟩
      · rintro ⟨a, rfl⟩
        have hmem : innerPart f hf a ∈ (cechFace (stairPart f hf) d U.1 U.2 hex).1 :=
          hval.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
        obtain ⟨j, hj, hje⟩ := Finset.mem_map.mp hmem
        have : j = (nerveEnum (stairPart f hf)).symm (innerPart f hf a) :=
          ((nerveEnum _).symm_apply_eq.mpr hje.symm).symm
        exact this ▸ hj
    unfold localCocycle; rw [Finsupp.linearCombination_single, one_smul, if_neg hne]
  · rfl

theorem overlap_topCechIdx_eq (U : {T : Finset (Fin (stairPart f hf).parts.card) // T.card = d + 1})
    (hU : U.1 = topCechIdx f hf) :
    (nerveCover (stairPart f hf)).overlap U.1 = topK f hf := by
  apply Subtype.ext; rw [stairTop_overlap]; ext z; simp only [Set.mem_singleton_iff]
  constructor
  · intro hz
    have hmem : z ∈ {x | ∀ a : Fin (d + 1), x ∈ closure (innerPart f hf a).val} := fun a => by
      have hi : (nerveEnum (stairPart f hf)).symm (innerPart f hf a) ∈ U.1 :=
        hU ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
      have hzi : z ∈ closure (nerveEnum (stairPart f hf) ((nerveEnum _).symm (innerPart f hf a))).val :=
        hz _ hi
      rwa [(nerveEnum _).apply_symm_apply] at hzi
    rwa [innerPart_inter_eq f hf, Set.mem_singleton_iff] at hmem
  · rintro rfl i hi; rw [hU] at hi; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    change f 0 ∈ closure (nerveEnum (stairPart f hf) ((nerveEnum _).symm (innerPart f hf a))).val
    rw [(nerveEnum _).apply_symm_apply]; exact mem_closure_innerPart_zero f hf a

theorem overlap_empty_of_ne_top (U : {T : Finset (Fin (stairPart f hf).parts.card) // T.card = d + 1})
    (hU : U.1 ≠ topCechIdx f hf) (himg : U.1.image (stairPartRef f hf) = stairFaces d d) :
    ((nerveCover (stairPart f hf)).overlap U.1).1 = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr; intro z hz
  have hz0 : z = f 0 := by
    have hsub : ((nerveCover (stairPart f hf)).overlap U.1).1 ⊆
        ((stairCover f hf).overlap (stairFaces d d)).1 := by
      rw [← himg]; exact (stairCover f hf).refinement_subset _ _ (stairPart_refines f hf) U.1
    have := hsub hz
    rw [show (stairCover f hf).overlap (stairFaces d d) = topK f hf from rfl, stairTop_overlap] at this
    exact Set.mem_singleton_iff.mp this
  subst hz0
  have hex : ∃ i ∈ U.1, i ∉ topCechIdx f hf := by
    by_contra! hsub
    exact hU (Finset.eq_of_subset_of_card_le hsub (by rw [topCechIdx_card, U.2]))
  obtain ⟨i, hiU, hi_not⟩ := hex
  rcases Finset.mem_union.mp (nerveEnum (stairPart f hf) i).2 with h1 | h2
  · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h1
    have : i = (nerveEnum (stairPart f hf)).symm (innerPart f hf a) :=
      ((nerveEnum _).symm_apply_eq.mpr (Subtype.ext ha)).symm
    exact hi_not (this ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h2
    have hzf := hz i hiU
    change f 0 ∈ closure (nerveEnum (stairPart f hf) i).val at hzf
    rw [← hk] at hzf; exact not_mem_closure_outer f hf k hzf

end LocalCoverAux

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
