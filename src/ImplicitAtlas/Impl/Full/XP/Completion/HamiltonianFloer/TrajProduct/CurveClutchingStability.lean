import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching

set_option synthInstance.maxHeartbeats 200000

/-!
# Clutching Marked Curves and Stability (`CurveClutchingStability`)

Proves `arithmeticGenus = 0` and stability for clutched genus-0 marked curves.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Attach
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

section CurveAndStability

variable {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b))

private theorem cc_inl_sum (a : X.curve.N) :
    connectedComponent (Sum.inl a : X.curve.N ⊕ Y.curve.N) = Sum.inl '' connectedComponent a := by
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · have h1 : connectedComponent (Sum.inl a : X.curve.N ⊕ Y.curve.N) ⊆ Set.range Sum.inl :=
      isClopen_range_inl.connectedComponent_subset ⟨a, rfl⟩
    have h2 : IsPreconnected (Sum.inl ⁻¹' connectedComponent (Sum.inl a : X.curve.N ⊕ Y.curve.N)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl h1
    obtain ⟨b, rfl⟩ := h1 hz
    exact ⟨b, h2.subset_connectedComponent mem_connectedComponent hz, rfl⟩
  · exact (isPreconnected_connectedComponent.image _ continuous_inl.continuousOn).subset_connectedComponent
      ⟨a, mem_connectedComponent, rfl⟩

private theorem cc_inr_sum (b : Y.curve.N) :
    connectedComponent (Sum.inr b : X.curve.N ⊕ Y.curve.N) = Sum.inr '' connectedComponent b := by
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · have h1 : connectedComponent (Sum.inr b : X.curve.N ⊕ Y.curve.N) ⊆ Set.range Sum.inr :=
      isClopen_range_inr.connectedComponent_subset ⟨b, rfl⟩
    have h2 : IsPreconnected (Sum.inr ⁻¹' connectedComponent (Sum.inr b : X.curve.N ⊕ Y.curve.N)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inr_injective isOpenMap_inr h1
    obtain ⟨b', rfl⟩ := h1 hz
    exact ⟨b', h2.subset_connectedComponent mem_connectedComponent hz, rfl⟩
  · exact (isPreconnected_connectedComponent.image _ continuous_inr.continuousOn).subset_connectedComponent
      ⟨b, mem_connectedComponent, rfl⟩

def clutchCompEquiv :
    ConnectedComponents X.curve.N ⊕ ConnectedComponents Y.curve.N ≃
      ConnectedComponents (clutchNodalCurve X Y).N :=
  Equiv.ofBijective
    (Sum.elim (continuous_inl.connectedComponentsMap) (continuous_inr.connectedComponentsMap))
    ⟨by
      rintro (K₁ | K₁) (K₂ | K₂) h
      · obtain ⟨a₁, rfl⟩ := ConnectedComponents.surjective_coe K₁
        obtain ⟨a₂, rfl⟩ := ConnectedComponents.surjective_coe K₂
        have h' := ConnectedComponents.coe_eq_coe.mp h
        rw [cc_inl_sum, cc_inl_sum] at h'
        exact congrArg Sum.inl (ConnectedComponents.coe_eq_coe.mpr (Sum.inl_injective.image_injective h'))
      · obtain ⟨a₁, rfl⟩ := ConnectedComponents.surjective_coe K₁
        obtain ⟨b₂, rfl⟩ := ConnectedComponents.surjective_coe K₂
        have h' := ConnectedComponents.coe_eq_coe'.mp h.symm
        rw [cc_inl_sum] at h'; obtain ⟨_, _, hb⟩ := h'; exact absurd hb Sum.inl_ne_inr
      · obtain ⟨b₁, rfl⟩ := ConnectedComponents.surjective_coe K₁
        obtain ⟨a₂, rfl⟩ := ConnectedComponents.surjective_coe K₂
        have h' := ConnectedComponents.coe_eq_coe'.mp h
        rw [cc_inl_sum] at h'; obtain ⟨_, _, hb⟩ := h'; exact absurd hb Sum.inl_ne_inr
      · obtain ⟨b₁, rfl⟩ := ConnectedComponents.surjective_coe K₁
        obtain ⟨b₂, rfl⟩ := ConnectedComponents.surjective_coe K₂
        have h' := ConnectedComponents.coe_eq_coe.mp h
        rw [cc_inr_sum, cc_inr_sum] at h'
        exact congrArg Sum.inr (ConnectedComponents.coe_eq_coe.mpr (Sum.inr_injective.image_injective h')),
     by
      intro K; obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
      rcases p with a | b
      · exact ⟨Sum.inl (ConnectedComponents.mk a), rfl⟩
      · exact ⟨Sum.inr (ConnectedComponents.mk b), rfl⟩⟩

theorem clutchComponentGenus_zero (K : ConnectedComponents (clutchNodalCurve X Y).N) :
    (clutchNodalCurve X Y).componentGenus K = 0 := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
  unfold NodalCurve.componentGenus
  rcases p with a | b
  · have hto : ∀ y : {y : X.curve.N // ConnectedComponents.mk y = ConnectedComponents.mk a},
        ConnectedComponents.mk (Sum.inl y.1 : X.curve.N ⊕ Y.curve.N) = ConnectedComponents.mk (Sum.inl a) := fun y => by
      rw [ConnectedComponents.coe_eq_coe', cc_inl_sum]; exact ⟨y.1, ConnectedComponents.coe_eq_coe'.mp y.2, rfl⟩
    have hinv : ∀ z : {z : X.curve.N ⊕ Y.curve.N // ConnectedComponents.mk z = ConnectedComponents.mk (Sum.inl a)},
        ConnectedComponents.mk (Sum.elim id (fun _ => a) z.1) = ConnectedComponents.mk a := fun z => by
      have hz := ConnectedComponents.coe_eq_coe'.mp z.2
      rw [cc_inl_sum] at hz; obtain ⟨y, hy, hyz⟩ := hz
      rw [← hyz]; exact ConnectedComponents.coe_eq_coe'.mpr hy
    let e : {y : X.curve.N // ConnectedComponents.mk y = ConnectedComponents.mk a} ≃ₜ
        {z : X.curve.N ⊕ Y.curve.N // ConnectedComponents.mk z = ConnectedComponents.mk (Sum.inl a)} :=
      { toFun := fun y => ⟨Sum.inl y.1, hto y⟩
        invFun := fun z => ⟨Sum.elim id (fun _ => a) z.1, hinv z⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun z => by
          have hz := ConnectedComponents.coe_eq_coe'.mp z.2
          rw [cc_inl_sum] at hz; obtain ⟨y, _, hyz⟩ := hz
          apply Subtype.ext; dsimp only; rw [← hyz]; rfl
        continuous_toFun := (continuous_inl.comp continuous_subtype_val).subtype_mk hto
        continuous_invFun := ((continuous_id.sum_elim continuous_const).comp continuous_subtype_val).subtype_mk hinv }
    change Module.finrank ℚ (VFC.HQ 1 {z : X.curve.N ⊕ Y.curve.N // ConnectedComponents.mk z = ConnectedComponents.mk (Sum.inl a)}) / 2 = 0
    rw [← finrank_H1_congr e]
    exact genusZero_componentGenus_eq_zero X.genus_eq (ConnectedComponents.mk a)
  · have hto : ∀ y : {y : Y.curve.N // ConnectedComponents.mk y = ConnectedComponents.mk b},
        ConnectedComponents.mk (Sum.inr y.1 : X.curve.N ⊕ Y.curve.N) = ConnectedComponents.mk (Sum.inr b) := fun y => by
      rw [ConnectedComponents.coe_eq_coe', cc_inr_sum]; exact ⟨y.1, ConnectedComponents.coe_eq_coe'.mp y.2, rfl⟩
    have hinv : ∀ z : {z : X.curve.N ⊕ Y.curve.N // ConnectedComponents.mk z = ConnectedComponents.mk (Sum.inr b)},
        ConnectedComponents.mk (Sum.elim (fun _ => b) id z.1) = ConnectedComponents.mk b := fun z => by
      have hz := ConnectedComponents.coe_eq_coe'.mp z.2
      rw [cc_inr_sum] at hz; obtain ⟨y, hy, hyz⟩ := hz
      rw [← hyz]; exact ConnectedComponents.coe_eq_coe'.mpr hy
    let e : {y : Y.curve.N // ConnectedComponents.mk y = ConnectedComponents.mk b} ≃ₜ
        {z : X.curve.N ⊕ Y.curve.N // ConnectedComponents.mk z = ConnectedComponents.mk (Sum.inr b)} :=
      { toFun := fun y => ⟨Sum.inr y.1, hto y⟩
        invFun := fun z => ⟨Sum.elim (fun _ => b) id z.1, hinv z⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun z => by
          have hz := ConnectedComponents.coe_eq_coe'.mp z.2
          rw [cc_inr_sum] at hz; obtain ⟨y, _, hyz⟩ := hz
          apply Subtype.ext; dsimp only; rw [← hyz]; rfl
        continuous_toFun := (continuous_inr.comp continuous_subtype_val).subtype_mk hto
        continuous_invFun := ((continuous_const.sum_elim continuous_id).comp continuous_subtype_val).subtype_mk hinv }
    change Module.finrank ℚ (VFC.HQ 1 {z : X.curve.N ⊕ Y.curve.N // ConnectedComponents.mk z = ConnectedComponents.mk (Sum.inr b)}) / 2 = 0
    rw [← finrank_H1_congr e]
    exact genusZero_componentGenus_eq_zero Y.genus_eq (ConnectedComponents.mk b)

theorem clutchArithmeticGenus : (clutchNodalCurve X Y).arithmeticGenus = 0 := by
  haveI := finite_connectedComponents_N X.curve
  haveI := finite_connectedComponents_N Y.curve
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents
  have hsum : (∑ᶠ K : ConnectedComponents (clutchNodalCurve X Y).N,
      ((clutchNodalCurve X Y).componentGenus K : ℤ)) = 0 := by
    simp [clutchComponentGenus_zero]
  have hcomp : Nat.card (ConnectedComponents (clutchNodalCurve X Y).N) =
      X.curve.numComponents + Y.curve.numComponents := by
    rw [← Nat.card_congr (clutchCompEquiv X Y), Nat.card_sum]; rfl
  have hX := genusZero_numComponents_eq X.genus_eq
  have hY := genusZero_numComponents_eq Y.genus_eq
  rw [hsum, clutchNumNodes, hcomp]; omega

def clutchMark (i : Fin (2 + (r_a + r_b))) : ClutchC X Y :=
  if h0 : i.val = 0 then clutchInl X Y (X.mark ⟨0, by omega⟩)
  else if h1 : i.val = 1 then clutchInr X Y (Y.mark ⟨1, by omega⟩)
  else if ha : i.val < 2 + r_a then clutchInl X Y (X.mark ⟨i.val, ha⟩)
  else clutchInr X Y (Y.mark ⟨i.val - r_a, by omega⟩)

private theorem clutchMark_cases (i : Fin (2 + (r_a + r_b))) :
    (∃ k : Fin (2 + r_a), k.val ≠ 1 ∧ k.val = i.val ∧ clutchMark X Y i = clutchInl X Y (X.mark k)) ∨
    (∃ k : Fin (2 + r_b), k.val ≠ 0 ∧ (k.val = 1 ∧ i.val = 1 ∨ k.val + r_a = i.val ∧ 2 ≤ k.val) ∧
      clutchMark X Y i = clutchInr X Y (Y.mark k)) := by
  have hi := i.isLt; unfold clutchMark
  by_cases h0 : i.val = 0
  · left; exact ⟨⟨0, by omega⟩, by simp, h0.symm, dif_pos h0⟩
  · by_cases h1 : i.val = 1
    · right; exact ⟨⟨1, by omega⟩, by simp, Or.inl ⟨rfl, h1⟩, by rw [dif_neg h0, dif_pos h1]⟩
    · by_cases ha : i.val < 2 + r_a
      · left; exact ⟨⟨i.val, ha⟩, h1, rfl, by rw [dif_neg h0, dif_neg h1, dif_pos ha]⟩
      · right; refine ⟨⟨i.val - r_a, by omega⟩, by simp; omega, Or.inr ⟨by simp; omega, by simp; omega⟩, ?_⟩
        rw [dif_neg h0, dif_neg h1, dif_neg ha]

theorem clutchMark_legal : legalMarks (clutchNodalCurve X Y).ν (clutchMark X Y) := by
  constructor
  · intro i j hij
    rcases clutchMark_cases X Y i with ⟨ki, hki1, hkieq, hmi⟩ | ⟨ki, hki0, hkieq, hmi⟩ <;>
      rcases clutchMark_cases X Y j with ⟨kj, hkj1, hkjeq, hmj⟩ | ⟨kj, hkj0, hkjeq, hmj⟩ <;>
      rw [hmi, hmj] at hij
    · have hk := X.legal.1 (clutchInl_injective X Y hij)
      ext; omega
    · have h1 := X.legal.1 ((clutchInl_eq_clutchInr_iff X Y).mp hij).1
      exact absurd (congrArg Fin.val h1) hki1
    · have h1 := Y.legal.1 ((clutchInl_eq_clutchInr_iff X Y).mp hij.symm).2
      exact absurd (congrArg Fin.val h1) hki0
    · have hk := Y.legal.1 (clutchInr_injective X Y hij)
      have hval : ki.val = kj.val := congrArg Fin.val hk
      ext; rcases hkieq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hkjeq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro i hnode
    have hm : clutchMark X Y i ∈ (clutchNodalCurve X Y).nodes := hnode
    rw [clutchNodes_eq] at hm
    rcases clutchMark_cases X Y i with ⟨k, hk1, _, hmi⟩ | ⟨k, hk0, _, hmi⟩
    · rw [hmi] at hm
      rcases hm with (⟨x, hx, h⟩ | ⟨y, _, h⟩) | h
      · exact X.mark_not_mem_nodes k (clutchInl_injective X Y h ▸ hx)
      · exact hk1 (congrArg Fin.val (X.legal.1 ((clutchInl_eq_clutchInr_iff X Y).mp h.symm).1))
      · exact hk1 (congrArg Fin.val (X.legal.1 (clutchInl_injective X Y h)))
    · rw [hmi] at hm
      rcases hm with (⟨x, _, h⟩ | ⟨y, hy, h⟩) | h
      · exact hk0 (congrArg Fin.val (Y.legal.1 ((clutchInl_eq_clutchInr_iff X Y).mp h).2))
      · exact Y.mark_not_mem_nodes k (clutchInr_injective X Y h ▸ hy)
      · rw [clutchNode_eq_inr] at h
        exact hk0 (congrArg Fin.val (Y.legal.1 (clutchInr_injective X Y h)))

def clutchCurve : MarkedCurve 0 (2 + (r_a + r_b)) where
  curve := clutchNodalCurve X Y
  mark := clutchMark X Y
  legal := clutchMark_legal X Y
  genus_eq := clutchArithmeticGenus X Y

private theorem specialOn_inl_subset (L : ConnectedComponents X.curve.N) :
    Sum.inl '' specialOn X L ⊆ specialOn (clutchCurve X Y) (clutchCompEquiv X Y (Sum.inl L)) := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨by rw [← ha.1]; rfl, ?_⟩
  rcases ha.2 with ⟨a', hne, hν⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨Sum.inl a', Sum.inl_injective.ne hne, Quotient.sound hν⟩
  · by_cases hj1 : j.val = 1
    · exact Or.inl ⟨Sum.inr (yMark0 Y), Sum.inl_ne_inr,
        Quotient.sound ⟨by rw [← hj]; congr 1; ext; exact hj1, ν_yMark0 Y⟩⟩
    · refine Or.inr ⟨⟨j.val, by omega⟩, ?_⟩
      show clutchMark X Y ⟨j.val, by omega⟩ = Quotient.mk (clutchSetoid X Y) (Sum.inl a)
      rw [← clutchInl_ν X Y a, ← hj]; unfold clutchMark
      by_cases hj0 : j.val = 0
      · rw [dif_pos hj0]; congr 2; ext; exact hj0.symm
      · rw [dif_neg hj0, dif_neg hj1, dif_pos j.isLt]

private theorem specialOn_inr_subset (L : ConnectedComponents Y.curve.N) :
    Sum.inr '' specialOn Y L ⊆ specialOn (clutchCurve X Y) (clutchCompEquiv X Y (Sum.inr L)) := by
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨by rw [← hb.1]; rfl, ?_⟩
  rcases hb.2 with ⟨b', hne, hν⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨Sum.inr b', Sum.inr_injective.ne hne, Quotient.sound hν⟩
  · by_cases hj0 : j.val = 0
    · exact Or.inl ⟨Sum.inl (xMark1 X), Sum.inr_ne_inl,
        Quotient.sound ⟨by rw [← hj]; congr 1; ext; exact hj0, ν_xMark1 X⟩⟩
    · by_cases hj1 : j.val = 1
      · refine Or.inr ⟨⟨1, by omega⟩, ?_⟩
        show clutchMark X Y ⟨1, by omega⟩ = Quotient.mk (clutchSetoid X Y) (Sum.inr b)
        rw [← clutchInr_ν X Y b, ← hj]; unfold clutchMark
        rw [dif_neg (by simp), dif_pos rfl]; congr 2; ext; exact hj1.symm
      · refine Or.inr ⟨⟨j.val + r_a, by omega⟩, ?_⟩
        show clutchMark X Y ⟨j.val + r_a, by omega⟩ = Quotient.mk (clutchSetoid X Y) (Sum.inr b)
        rw [← clutchInr_ν X Y b, ← hj]; unfold clutchMark
        rw [dif_neg (by simp; omega), dif_neg (by simp; omega), dif_neg (by simp; omega)]
        congr 2; ext; simp

theorem clutchCurve_isStable (hX : DM.IsStable (DM.markedRelation 0 (2 + r_a)) X)
    (hY : DM.IsStable (DM.markedRelation 0 (2 + r_b)) Y) :
    DM.IsStable (DM.markedRelation 0 (2 + (r_a + r_b))) (clutchCurve X Y) := by
  apply genusZero_isStable_of_noUnstable
  intro K hKu
  obtain ⟨L | L, rfl⟩ := (clutchCompEquiv X Y).surjective K
  · have himg := specialOn_inl_subset X Y L
    have hfin : (specialOn X L).Finite :=
      (hKu.2.1.subset himg).of_finite_image Sum.inl_injective.injOn
    exact noUnstableRational_of_isStable 0 (2 + r_a) X hX L
      ⟨genusZero_componentGenus_eq_zero X.genus_eq L, hfin, by
        calc (specialOn X L).ncard = (Sum.inl '' specialOn X L).ncard :=
              (Set.ncard_image_of_injective _ Sum.inl_injective).symm
          _ ≤ (specialOn (clutchCurve X Y) (clutchCompEquiv X Y (Sum.inl L))).ncard :=
              Set.ncard_le_ncard himg hKu.2.1
          _ ≤ 2 := hKu.2.2⟩
  · have himg := specialOn_inr_subset X Y L
    have hfin : (specialOn Y L).Finite :=
      (hKu.2.1.subset himg).of_finite_image Sum.inr_injective.injOn
    exact noUnstableRational_of_isStable 0 (2 + r_b) Y hY L
      ⟨genusZero_componentGenus_eq_zero Y.genus_eq L, hfin, by
        calc (specialOn Y L).ncard = (Sum.inr '' specialOn Y L).ncard :=
              (Set.ncard_image_of_injective _ Sum.inr_injective).symm
          _ ≤ (specialOn (clutchCurve X Y) (clutchCompEquiv X Y (Sum.inr L))).ncard :=
              Set.ncard_le_ncard himg hKu.2.1
          _ ≤ 2 := hKu.2.2⟩

end CurveAndStability
end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
end
