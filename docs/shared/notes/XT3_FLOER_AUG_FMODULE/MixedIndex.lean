import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsFace
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Obs

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 500000

section
variable {T X Y X' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
  (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
include h₁ h₂

omit h₂ in
theorem leftLeft (x : CornerSlot X') :
    (x.ofFace e).ofLeft d = (x.ofLeft d').ofFace e' := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofLeft_m]
  · have hk : k.val < x.pos.m + 1 := by simpa only [ofFace_m, ofLeft_m] using k.isLt
    have hkd : k.val < (x.ofLeft d').pos.m + 1 := by simpa only [ofLeft_m] using hk
    have hle : l.val < (x.ofFace e).pos.m + 1 := by simpa only [ofLeft_m] using l.isLt
    rw [ofFace_shift e' (x.ofLeft d') k ⟨_, hkd⟩ rfl, ofLeft_emb d' x ⟨_, hkd⟩ ⟨_, hk⟩ rfl,
      ofLeft_emb d (x.ofFace e) l ⟨_, hle⟩ rfl, ofFace_shift e x ⟨_,hle⟩ ⟨_,hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p, ofLeft_p]
  · simp only [ofFace_q, ofLeft_q]

theorem leftRight (x : CornerSlot Y) :
    x.ofRight d = (x.ofRight d').ofFace e' := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by simpa only [ofFace_m, ofRight_m] using k.isLt
    have hkd : k.val < (x.ofRight d').pos.m + 1 := by simpa only [ofRight_m] using hk
    have hn := prodDatum_left_n d
    have hb := e.hn
    rw [ofFace_shift e' (x.ofRight d') k ⟨_, hkd⟩ rfl, ofRight_emb d' x ⟨_, hkd⟩ ⟨_, hk⟩ rfl,
      ofRight_emb d x l ⟨_,hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p, ofRight_p]
  · simp only [ofFace_q, ofRight_q]

omit [∀ t, Finite (A.index t)] in
theorem leftIdx (s : D.X.Strata X') (t : D.X.Strata Y)
    (v : cornerIndex D A.index X' s ⊕ cornerIndex D A.index Y t) :
    HEq (prodIdx A.index d (faceStratum D.X e s) t (Sum.map (faceIdx A.index e s) id v))
      (faceIdx A.index e' _ (prodIdx A.index d' s t v)) := by
  have eq := prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ s t
  rcases v with x | x
  · refine cornerIndex_heq (A := A) eq (leftLeft d e d' e' h₁ x.1.1) ?_
    simp only [Sum.map_inl, id_eq, prodIdx, Sum.elim_inl, faceIdx]
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
  · refine cornerIndex_heq (A := A) eq (leftRight d e d' e' h₁ h₂ x.1.1) ?_
    simp only [Sum.map_inr, id_eq, prodIdx, Sum.elim_inr, faceIdx]
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm
end

section
variable {T X Y Y' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
  (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
include h₁ h₂

omit h₁ in
theorem rightLeft (x : CornerSlot X) :
    x.ofLeft d = (x.ofLeft d').ofFace e' := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofLeft_m]
  · have hk : k.val < x.pos.m + 1 := by simpa only [ofFace_m, ofLeft_m] using k.isLt
    have hkd : k.val < (x.ofLeft d').pos.m + 1 := by simpa only [ofLeft_m] using hk
    have hb := (x.pos.emb ⟨k.val,hk⟩).isLt
    have hn := prodDatum_left_n d
    have h0 := e.h0
    rw [ofFace_shift e' (x.ofLeft d') k ⟨_, hkd⟩ rfl, ofLeft_emb d' x ⟨_, hkd⟩ ⟨_, hk⟩ rfl,
      ofLeft_emb d x l ⟨_,hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p, ofLeft_p]
  · simp only [ofFace_q, ofLeft_q]

theorem rightRight (x : CornerSlot Y') :
    (x.ofFace e).ofRight d = (x.ofRight d').ofFace e' := by
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m, ofRight_m]
  · have hk : k.val < x.pos.m + 1 := by simpa only [ofFace_m, ofRight_m] using k.isLt
    have hkd : k.val < (x.ofRight d').pos.m + 1 := by simpa only [ofRight_m] using hk
    have hle : l.val < (x.ofFace e).pos.m + 1 := by simpa only [ofRight_m] using l.isLt
    rw [ofFace_shift e' (x.ofRight d') k ⟨_, hkd⟩ rfl, ofRight_emb d' x ⟨_, hkd⟩ ⟨_, hk⟩ rfl,
      ofRight_emb d (x.ofFace e) l ⟨_, hle⟩ rfl, ofFace_shift e x ⟨_,hle⟩ ⟨_,hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p, ofRight_p]
  · simp only [ofFace_q, ofRight_q]

omit [∀ t, Finite (A.index t)] in
theorem rightIdx (s : D.X.Strata X) (t : D.X.Strata Y')
    (v : cornerIndex D A.index X s ⊕ cornerIndex D A.index Y' t) :
    HEq (prodIdx A.index d s (faceStratum D.X e t) (Sum.map id (faceIdx A.index e t) v))
      (faceIdx A.index e' _ (prodIdx A.index d' s t v)) := by
  have eq := prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ s t
  rcases v with x | x
  · refine cornerIndex_heq (A := A) eq (rightLeft d e d' e' h₂ x.1.1) ?_
    simp only [Sum.map_inl, id_eq, prodIdx, Sum.elim_inl, faceIdx]
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm
  · refine cornerIndex_heq (A := A) eq (rightRight d e d' e' h₁ h₂ x.1.1) ?_
    simp only [Sum.map_inr, id_eq, prodIdx, Sum.elim_inr, faceIdx]
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
end

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
