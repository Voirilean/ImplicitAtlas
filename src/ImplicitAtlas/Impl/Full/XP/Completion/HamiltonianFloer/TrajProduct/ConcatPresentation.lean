import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

set_option synthInstance.maxHeartbeats 200000

/-!
# Concatenation of Floer Curve Presentations (`ConcatPresentation`)

Given `p₀ : FloerCurvePresentation T₀` and `p₁ : FloerCurvePresentation T₁`, constructs
`concatPresentation p₀ p₁ : FloerCurvePresentation (concatTree T₀ T₁)` whose underlying
2-marked curve is `@clutchCurve 0 0 p₀.marked p₁.marked`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatPresentation

variable {k₀ k₁ : ℕ} {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}

private def branchSumHomeo :
    (T₀.Branch ⊕ T₁.Branch) ≃ₜ (concatTree T₀ T₁).Branch where
  toEquiv := finSumFinEquiv
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def concatNormal (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁) :
    (@clutchCurve 0 0 p₀.marked p₁.marked).curve.N ≃ₜ (concatTree T₀ T₁).Preimage :=
  (Homeomorph.sumCongr p₀.normal p₁.normal).trans
    ((@Homeomorph.sumProdDistrib T₀.Branch T₁.Branch AN.RiemannSphere _ _ _).symm.trans
      (Homeomorph.prodCongr (branchSumHomeo (T₀ := T₀) (T₁ := T₁))
        (Homeomorph.refl AN.RiemannSphere)))

@[simp] theorem concatNormal_inl (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁)
    (a : p₀.marked.curve.N) :
    concatNormal p₀ p₁ (Sum.inl a) = (embA T₀ T₁ (p₀.normal a).1, (p₀.normal a).2) := rfl

@[simp] theorem concatNormal_inr (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁)
    (b : p₁.marked.curve.N) :
    concatNormal p₀ p₁ (Sum.inr b) = (embB T₀ T₁ (p₁.normal b).1, (p₁.normal b).2) := rfl

@[simp] theorem concatNormal_symm_embA (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁)
    (c : T₀.Branch) (z : AN.RiemannSphere) :
    (concatNormal p₀ p₁).symm (embA T₀ T₁ c, z) = Sum.inl (p₀.normal.symm (c, z)) := by
  apply (concatNormal p₀ p₁).injective
  rw [(concatNormal p₀ p₁).apply_symm_apply, concatNormal_inl, p₀.normal.apply_symm_apply]

@[simp] theorem concatNormal_symm_embB (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁)
    (c : T₁.Branch) (z : AN.RiemannSphere) :
    (concatNormal p₀ p₁).symm (embB T₀ T₁ c, z) = Sum.inr (p₁.normal.symm (c, z)) := by
  apply (concatNormal p₀ p₁).injective
  rw [(concatNormal p₀ p₁).apply_symm_apply, concatNormal_inr, p₁.normal.apply_symm_apply]

private theorem concat_posPoint_castAdd (i : Fin k₀) :
    (concatTree T₀ T₁).posPoint (Fin.castAdd k₁ i) =
      (embA T₀ T₁ (T₀.posPoint i).1, (T₀.posPoint i).2) := by
  simp only [AN.FloerCylinderTree.posPoint, concatTree, concatMain_castAdd, concatPosEnd_castAdd]

private theorem concat_posPoint_natAdd (i : Fin k₁) :
    (concatTree T₀ T₁).posPoint (Fin.natAdd k₀ i) =
      (embB T₀ T₁ (T₁.posPoint i).1, (T₁.posPoint i).2) := by
  simp only [AN.FloerCylinderTree.posPoint, concatTree, concatMain_natAdd, concatPosEnd_natAdd]

private theorem concat_negPoint_castAdd (i : Fin k₀) :
    (concatTree T₀ T₁).negPoint (Fin.castAdd k₁ i) =
      (embA T₀ T₁ (T₀.negPoint i).1, (T₀.negPoint i).2) := by
  simp only [AN.FloerCylinderTree.negPoint, concatTree, concatMain_castAdd, concatNegEnd_castAdd]

private theorem concat_negPoint_natAdd (i : Fin k₁) :
    (concatTree T₀ T₁).negPoint (Fin.natAdd k₀ i) =
      (embB T₀ T₁ (T₁.negPoint i).1, (T₁.negPoint i).2) := by
  simp only [AN.FloerCylinderTree.negPoint, concatTree, concatMain_natAdd, concatNegEnd_natAdd]

private theorem glueSetoid_embA {q q' : T₀.Preimage} (h : T₀.glueSetoid.r q q') :
    (concatTree T₀ T₁).glueSetoid.r (embA T₀ T₁ q.1, q.2) (embA T₀ T₁ q'.1, q'.2) := by
  induction h with
  | rel x y hxy =>
    apply Relation.EqvGen.rel
    rcases hxy with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact Or.inl ⟨Fin.castAdd T₁.nBubble n, by simp [concatTree], by simp [concatTree]⟩
    · refine Or.inr ⟨Fin.castAdd k₁ i, by simp; omega, (concat_posPoint_castAdd i).symm, ?_⟩
      have hidx : (⟨(Fin.castAdd k₁ i).val + 1, by simp; omega⟩ : Fin (k₀ + k₁)) =
          Fin.castAdd k₁ ⟨i.val + 1, hi⟩ := Fin.ext rfl
      rw [hidx, concat_negPoint_castAdd]
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem glueSetoid_embB {q q' : T₁.Preimage} (h : T₁.glueSetoid.r q q') :
    (concatTree T₀ T₁).glueSetoid.r (embB T₀ T₁ q.1, q.2) (embB T₀ T₁ q'.1, q'.2) := by
  induction h with
  | rel x y hxy =>
    apply Relation.EqvGen.rel
    rcases hxy with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact Or.inl ⟨Fin.natAdd T₀.nBubble n, by simp [concatTree], by simp [concatTree]⟩
    · refine Or.inr ⟨Fin.natAdd k₀ i, by simp; omega, (concat_posPoint_natAdd i).symm, ?_⟩
      have hidx : (⟨(Fin.natAdd k₀ i).val + 1, by simp; omega⟩ : Fin (k₀ + k₁)) =
          Fin.natAdd k₀ ⟨i.val + 1, hi⟩ := Fin.ext (by simp; omega)
      rw [hidx, concat_negPoint_natAdd]
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem glueSetoid_cross :
    (concatTree T₀ T₁).glueSetoid.r
      (embA T₀ T₁ (T₀.posPoint ⟨k₀ - 1, by have := T₀.one_le; omega⟩).1,
        (T₀.posPoint ⟨k₀ - 1, by have := T₀.one_le; omega⟩).2)
      (embB T₀ T₁ (T₁.negPoint ⟨0, by have := T₁.one_le; omega⟩).1,
        (T₁.negPoint ⟨0, by have := T₁.one_le; omega⟩).2) := by
  have hk₀ := T₀.one_le; have hk₁ := T₁.one_le
  apply Relation.EqvGen.rel
  let j0 : Fin k₀ := ⟨k₀ - 1, by omega⟩
  refine Or.inr ⟨Fin.castAdd k₁ j0, by show (k₀ - 1) + 1 < k₀ + k₁; omega,
    (concat_posPoint_castAdd j0).symm, ?_⟩
  have hidx : (⟨(Fin.castAdd k₁ j0).val + 1, by show (k₀ - 1) + 1 < k₀ + k₁; omega⟩ : Fin (k₀ + k₁)) =
      Fin.natAdd k₀ ⟨0, by omega⟩ := Fin.ext (by show (k₀ - 1) + 1 = k₀ + 0; omega)
  rw [hidx, concat_negPoint_natAdd]

private theorem clutchRel_of_glueRel (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁)
    {q q' : (concatTree T₀ T₁).Preimage} (h : (concatTree T₀ T₁).GlueRel q q') :
    @clutchRel 0 0 p₀.marked p₁.marked
      ((concatNormal p₀ p₁).symm q) ((concatNormal p₀ p₁).symm q') := by
  have hk₀ := T₀.one_le; have hk₁ := T₁.one_le
  rcases h with ⟨n, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · refine Fin.addCases (fun n₀ => ?_) (fun n₁ => ?_) n
    · simp only [concatTree, concatBubbleNode_castAdd]
      erw [concatNormal_symm_embA p₀ p₁, concatNormal_symm_embA p₀ p₁]
      show p₀.marked.curve.ν _ = p₀.marked.curve.ν _
      apply p₀.curve.injective
      rw [p₀.commute, p₀.commute, p₀.normal.apply_symm_apply, p₀.normal.apply_symm_apply]
      exact (T₀.curveMk_bubbleNode n₀ 0).trans (T₀.curveMk_bubbleNode n₀ 1).symm
    · simp only [concatTree, concatBubbleNode_natAdd]
      erw [concatNormal_symm_embB p₀ p₁, concatNormal_symm_embB p₀ p₁]
      show p₁.marked.curve.ν _ = p₁.marked.curve.ν _
      apply p₁.curve.injective
      rw [p₁.commute, p₁.commute, p₁.normal.apply_symm_apply, p₁.normal.apply_symm_apply]
      exact (T₁.curveMk_bubbleNode n₁ 0).trans (T₁.curveMk_bubbleNode n₁ 1).symm
  · by_cases hlt : i.val + 1 < k₀
    · have hpos : (concatTree T₀ T₁).posPoint i =
          (embA T₀ T₁ (T₀.posPoint ⟨i.val, by omega⟩).1, (T₀.posPoint ⟨i.val, by omega⟩).2) :=
        (congrArg (concatTree T₀ T₁).posPoint (Fin.ext rfl : i = Fin.castAdd k₁ ⟨i.val, by omega⟩)).trans
          (concat_posPoint_castAdd _)
      have hneg : (concatTree T₀ T₁).negPoint ⟨i.val + 1, hi⟩ =
          (embA T₀ T₁ (T₀.negPoint ⟨i.val + 1, hlt⟩).1, (T₀.negPoint ⟨i.val + 1, hlt⟩).2) :=
        (congrArg (concatTree T₀ T₁).negPoint (Fin.ext rfl : (⟨i.val + 1, hi⟩ : Fin (k₀ + k₁)) =
          Fin.castAdd k₁ ⟨i.val + 1, hlt⟩)).trans (concat_negPoint_castAdd _)
      rw [hpos, hneg, concatNormal_symm_embA, concatNormal_symm_embA]
      show p₀.marked.curve.ν _ = p₀.marked.curve.ν _
      apply p₀.curve.injective
      rw [p₀.commute, p₀.commute, p₀.normal.apply_symm_apply, p₀.normal.apply_symm_apply]
      exact T₀.curveMk_posPoint_eq_negPoint ⟨i.val, by omega⟩ hlt
    · by_cases heq : i.val + 1 = k₀
      · have hpos : (concatTree T₀ T₁).posPoint i =
            (embA T₀ T₁ (T₀.posPoint ⟨k₀ - 1, by omega⟩).1, (T₀.posPoint ⟨k₀ - 1, by omega⟩).2) :=
          (congrArg (concatTree T₀ T₁).posPoint
            (Fin.ext (by show i.val = k₀ - 1; omega) : i = Fin.castAdd k₁ ⟨k₀ - 1, by omega⟩)).trans
            (concat_posPoint_castAdd _)
        have hneg : (concatTree T₀ T₁).negPoint ⟨i.val + 1, hi⟩ =
            (embB T₀ T₁ (T₁.negPoint ⟨0, by omega⟩).1, (T₁.negPoint ⟨0, by omega⟩).2) :=
          (congrArg (concatTree T₀ T₁).negPoint
            (Fin.ext (by show i.val + 1 = k₀ + 0; omega) : (⟨i.val + 1, hi⟩ : Fin (k₀ + k₁)) =
              Fin.natAdd k₀ ⟨0, by omega⟩)).trans (concat_negPoint_natAdd _)
        rw [hpos, hneg, concatNormal_symm_embA, concatNormal_symm_embB]
        refine ⟨?_, ?_⟩
        · apply p₀.curve.injective
          rw [p₀.commute, p₀.normal.apply_symm_apply]; change _ = p₀.curve (p₀.marked.mark 1)
          rw [p₀.plus]; unfold AN.FloerCylinderTree.markPoint; rw [dif_neg (by simp)]
        · apply p₁.curve.injective
          rw [p₁.commute, p₁.normal.apply_symm_apply]; change _ = p₁.curve (p₁.marked.mark 0)
          rw [p₁.minus]; unfold AN.FloerCylinderTree.markPoint; rw [dif_pos (by simp; omega)]; rfl
      · have hi_lt : i.val - k₀ + 1 < k₁ := by have := i.isLt; omega
        have hpos : (concatTree T₀ T₁).posPoint i =
            (embB T₀ T₁ (T₁.posPoint ⟨i.val - k₀, by omega⟩).1,
              (T₁.posPoint ⟨i.val - k₀, by omega⟩).2) :=
          (congrArg (concatTree T₀ T₁).posPoint
            (Fin.ext (by show i.val = k₀ + (i.val - k₀); omega) :
              i = Fin.natAdd k₀ ⟨i.val - k₀, by omega⟩)).trans (concat_posPoint_natAdd _)
        have hneg : (concatTree T₀ T₁).negPoint ⟨i.val + 1, hi⟩ =
            (embB T₀ T₁ (T₁.negPoint ⟨i.val - k₀ + 1, hi_lt⟩).1,
              (T₁.negPoint ⟨i.val - k₀ + 1, hi_lt⟩).2) :=
          (congrArg (concatTree T₀ T₁).negPoint
            (Fin.ext (by show i.val + 1 = k₀ + (i.val - k₀ + 1); omega) :
              (⟨i.val + 1, hi⟩ : Fin (k₀ + k₁)) = Fin.natAdd k₀ ⟨i.val - k₀ + 1, hi_lt⟩)).trans
            (concat_negPoint_natAdd _)
        rw [hpos, hneg, concatNormal_symm_embB, concatNormal_symm_embB]
        show p₁.marked.curve.ν _ = p₁.marked.curve.ν _
        apply p₁.curve.injective
        rw [p₁.commute, p₁.commute, p₁.normal.apply_symm_apply, p₁.normal.apply_symm_apply]
        exact T₁.curveMk_posPoint_eq_negPoint ⟨i.val - k₀, by omega⟩ hi_lt

private theorem clutchRel_iff_glueSetoid (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁)
    (x y : p₀.marked.curve.N ⊕ p₁.marked.curve.N) :
    @clutchRel 0 0 p₀.marked p₁.marked x y ↔
      (concatTree T₀ T₁).glueSetoid.r (concatNormal p₀ p₁ x) (concatNormal p₀ p₁ y) := by
  constructor
  · intro h
    rcases x with a | b <;> rcases y with a' | b'
    · have h0 : T₀.curveMk (p₀.normal a) = T₀.curveMk (p₀.normal a') := by
        rw [← p₀.commute, ← p₀.commute, h]
      exact glueSetoid_embA (T₁ := T₁) (Quotient.exact h0)
    · have h0 : T₀.curveMk (p₀.normal a) = T₀.curveMk (T₀.posPoint ⟨k₀ - 1, by have := T₀.one_le; omega⟩) := by
        rw [← p₀.commute, h.1]; change p₀.curve (p₀.marked.mark 1) = _
        rw [p₀.plus]; unfold AN.FloerCylinderTree.markPoint; rw [dif_neg (by simp)]
      have h1 : T₁.curveMk (T₁.negPoint ⟨0, by have := T₁.one_le; omega⟩) = T₁.curveMk (p₁.normal b') := by
        rw [← p₁.commute, h.2]; change _ = p₁.curve (p₁.marked.mark 0)
        rw [p₁.minus]; unfold AN.FloerCylinderTree.markPoint
        rw [dif_pos (by have := T₁.one_le; simp; omega)]; rfl
      exact Relation.EqvGen.trans _ _ _ (glueSetoid_embA (T₁ := T₁) (Quotient.exact h0))
        (Relation.EqvGen.trans _ _ _ (glueSetoid_cross (T₀ := T₀) (T₁ := T₁))
          (glueSetoid_embB (T₀ := T₀) (Quotient.exact h1)))
    · have h0 : T₀.curveMk (p₀.normal a') = T₀.curveMk (T₀.posPoint ⟨k₀ - 1, by have := T₀.one_le; omega⟩) := by
        rw [← p₀.commute, h.2]; change p₀.curve (p₀.marked.mark 1) = _
        rw [p₀.plus]; unfold AN.FloerCylinderTree.markPoint; rw [dif_neg (by simp)]
      have h1 : T₁.curveMk (T₁.negPoint ⟨0, by have := T₁.one_le; omega⟩) = T₁.curveMk (p₁.normal b) := by
        rw [← p₁.commute, h.1]; change _ = p₁.curve (p₁.marked.mark 0)
        rw [p₁.minus]; unfold AN.FloerCylinderTree.markPoint
        rw [dif_pos (by have := T₁.one_le; simp; omega)]; rfl
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
        (glueSetoid_embA (T₁ := T₁) (Quotient.exact h0))
        (Relation.EqvGen.trans _ _ _ (glueSetoid_cross (T₀ := T₀) (T₁ := T₁))
          (glueSetoid_embB (T₀ := T₀) (Quotient.exact h1))))
    · have h1 : T₁.curveMk (p₁.normal b) = T₁.curveMk (p₁.normal b') := by
        rw [← p₁.commute, ← p₁.commute, h]
      exact glueSetoid_embB (T₀ := T₀) (Quotient.exact h1)
  · intro h
    have hgen : ∀ q q', (concatTree T₀ T₁).glueSetoid.r q q' →
        @clutchRel 0 0 p₀.marked p₁.marked ((concatNormal p₀ p₁).symm q) ((concatNormal p₀ p₁).symm q') := by
      intro q q' hqq'
      induction hqq' with
      | rel _ _ hr => exact clutchRel_of_glueRel p₀ p₁ hr
      | refl _ => exact (@clutchSetoid 0 0 p₀.marked p₁.marked).refl _
      | symm _ _ _ ih => exact (@clutchSetoid 0 0 p₀.marked p₁.marked).symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact (@clutchSetoid 0 0 p₀.marked p₁.marked).trans ih1 ih2
    simpa only [(concatNormal p₀ p₁).symm_apply_apply] using hgen _ _ h

def concatPresentation (p₀ : FloerCurvePresentation T₀) (p₁ : FloerCurvePresentation T₁) :
    FloerCurvePresentation (concatTree T₀ T₁) where
  marked := @clutchCurve 0 0 p₀.marked p₁.marked
  normal := concatNormal p₀ p₁
  curve :=
    { toFun := Quotient.lift (fun x => (concatTree T₀ T₁).curveMk (concatNormal p₀ p₁ x))
        (fun x y h => Quotient.sound ((clutchRel_iff_glueSetoid p₀ p₁ x y).mp h))
      invFun := Quotient.lift (fun q => Quotient.mk (@clutchSetoid 0 0 p₀.marked p₁.marked)
          ((concatNormal p₀ p₁).symm q))
        (fun q q' h => Quotient.sound ((clutchRel_iff_glueSetoid p₀ p₁ _ _).mpr
          (by simpa only [(concatNormal p₀ p₁).apply_symm_apply] using h)))
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c
        exact congrArg (Quotient.mk _) ((concatNormal p₀ p₁).symm_apply_apply x)
      right_inv := fun c => by
        obtain ⟨q, rfl⟩ := Quotient.exists_rep c
        exact congrArg (concatTree T₀ T₁).curveMk ((concatNormal p₀ p₁).apply_symm_apply q)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (concatNormal p₀ p₁).continuous)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (concatNormal p₀ p₁).symm.continuous) }
  commute := fun _ => rfl
  minus := by
    have hk₀ := T₀.one_le
    obtain ⟨a, ha⟩ := p₀.marked.curve.ν_surjective (p₀.marked.mark 0)
    have hmk : (@clutchCurve 0 0 p₀.marked p₁.marked).mark 0 =
        @clutchInl 0 0 p₀.marked p₁.marked (p₀.marked.mark 0) := by
      dsimp only [clutchCurve, clutchMark]; rw [dif_pos (by decide)]; rfl
    dsimp only; rw [hmk, ← ha, clutchInl_ν]
    change (concatTree T₀ T₁).curveMk (embA T₀ T₁ (p₀.normal a).1, (p₀.normal a).2) = _
    have h0 : T₀.curveMk (p₀.normal a) = T₀.curveMk (T₀.negPoint ⟨0, by omega⟩) := by
      rw [← p₀.commute, ha, p₀.minus]; unfold AN.FloerCylinderTree.markPoint; rw [dif_pos (by simp; omega)]; rfl
    refine (Quotient.sound (glueSetoid_embA (T₁ := T₁) (Quotient.exact h0))).trans ?_
    unfold AN.FloerCylinderTree.markPoint; rw [dif_pos (by simp; omega)]
    rw [show (⟨(0 : Fin (k₀ + k₁ + 1)).val, by simp; omega⟩ : Fin (k₀ + k₁)) =
        Fin.castAdd k₁ ⟨0, by omega⟩ from rfl, concat_negPoint_castAdd]; rfl
  plus := by
    have hk₀ := T₀.one_le; have hk₁ := T₁.one_le
    obtain ⟨b, hb⟩ := p₁.marked.curve.ν_surjective (p₁.marked.mark 1)
    have hmk : (@clutchCurve 0 0 p₀.marked p₁.marked).mark 1 =
        @clutchInr 0 0 p₀.marked p₁.marked (p₁.marked.mark 1) := by
      dsimp only [clutchCurve, clutchMark]; rw [dif_neg (by decide), dif_pos (by decide)]; rfl
    dsimp only; rw [hmk, ← hb, clutchInr_ν]
    change (concatTree T₀ T₁).curveMk (embB T₀ T₁ (p₁.normal b).1, (p₁.normal b).2) = _
    have h1 : T₁.curveMk (p₁.normal b) = T₁.curveMk (T₁.posPoint ⟨k₁ - 1, by omega⟩) := by
      rw [← p₁.commute, hb, p₁.plus]; unfold AN.FloerCylinderTree.markPoint; rw [dif_neg (by simp)]
    refine (Quotient.sound (glueSetoid_embB (T₀ := T₀) (Quotient.exact h1))).trans ?_
    unfold AN.FloerCylinderTree.markPoint; rw [dif_neg (by simp)]
    rw [show (⟨k₀ + k₁ - 1, by omega⟩ : Fin (k₀ + k₁)) = Fin.natAdd k₀ ⟨k₁ - 1, by omega⟩ from
        Fin.ext (by simp; omega), concat_posPoint_natAdd]; rfl
  inverseHolomorphic := fun c => by
    rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
    · have h : (fun x : AN.RiemannSphere => (concatNormal p₀ p₁).symm (embA T₀ T₁ c₀, x)) =
          Sum.inl ∘ (fun x => p₀.normal.symm (c₀, x)) := funext fun x => concatNormal_symm_embA p₀ p₁ c₀ x
      rw [h]; exact contMDiff_inl_complex.comp (p₀.inverseHolomorphic c₀)
    · have h : (fun x : AN.RiemannSphere => (concatNormal p₀ p₁).symm (embB T₀ T₁ c₁, x)) =
          Sum.inr ∘ (fun x => p₁.normal.symm (c₁, x)) := funext fun x => concatNormal_symm_embB p₀ p₁ c₁ x
      rw [h]; exact contMDiff_inr_complex.comp (p₁.inverseHolomorphic c₁)
  forwardHolomorphic := fun c => by
    have hA : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun a : p₀.marked.curve.N => (p₀.normal a).2) := fun a =>
      (p₀.forwardHolomorphic (p₀.normal a).1 a rfl).contMDiffAt
        ((isOpen_discrete {(p₀.normal a).1}).preimage (continuous_fst.comp p₀.normal.continuous) |>.mem_nhds rfl)
    have hB : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun b : p₁.marked.curve.N => (p₁.normal b).2) := fun b =>
      (p₁.forwardHolomorphic (p₁.normal b).1 b rfl).contMDiffAt
        ((isOpen_discrete {(p₁.normal b).1}).preimage (continuous_fst.comp p₁.normal.continuous) |>.mem_nhds rfl)
    have hsum : (fun y => (concatNormal p₀ p₁ y).2) =
        Sum.elim (fun a => (p₀.normal a).2) (fun b => (p₁.normal b).2) := by
      ext (a | b) <;> rfl
    rw [hsum]
    exact (contMDiff_sum_elim_complex hA hB).contMDiffOn

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatPresentation
end
