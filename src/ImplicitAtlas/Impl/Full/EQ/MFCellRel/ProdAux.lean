import ImplicitAtlas.Impl.Full.EQ.MFCellRel.FaceAux

/-! Pardon, arXiv:1309.2370v6, §7.3 (7.3.6): the components of one product step on a term of a
stratum diagram — the old and new obstruction coordinates, the old and new times and the chart
point. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace unitCLE deformCast newCLE NewIdx)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform (obsE eqEl eqEr eqEl_heq
  eqEr_heq obsE_inl obsE_inr)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

variable {R : Type} [CommRing R]

section Prod
variable {N : ℕ} {P : FA.Generators.{0,0} (FA.SemiBase.stdSimplex N)}
  {D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)]
  {geom : AugmentationData Ab R} {T X Y : FA.FlowTriple P} {d : FA.ProdDatum T X Y}
  (pin : ProductInput geom d)
  {sX uX : D.X.Strata X} {sY uY : D.X.Strata Y} (hX : sX ≤ uX) (hY : sY ≤ uY)
  {I : Type} (M : MFSet I) (U₁ V₁ : Finset (FA.cornerIndex D Ab.index X uX))
  (U₂ V₂ : Finset (FA.cornerIndex D Ab.index Y uY)) (h₁ : U₁ ⊆ V₁) (h₂ : U₂ ⊆ V₂)
  (j : FA.cornerIndex D Ab.index X uX ⊕ FA.cornerIndex D Ab.index Y uY →
    FA.cornerIndex D Ab.index T (FA.prodStratum D.X d uX uY))
  (hj : Function.Injective j) (hjp : ∀ a, j a = FA.prodIdx Ab.index d uX uY a)

theorem pstep_obs_inl
    (e0 : (obsSpace (closedA geom X hX).lab).V × (obsSpace (closedA geom Y hY).lab).V)
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V)
    (a : FA.cornerIndex D Ab.index X uX) :
    HEq ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).obsEquiv (e0, v)
        ⟨FA.prodIdx Ab.index d uX uY (Sum.inl a), Finset.mem_univ _⟩)
      (e0.1 ⟨a, Finset.mem_univ _⟩) := by
  have e1 : (CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).obsEquiv (e0, v) =
      Adjoin.vec (Set.range (FA.prodIdx Ab.index d uX uY))
        (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab
        (obsEq ((pin.ident hX hY).fin Finset.univ Finset.univ (pin.ident hX hY).mem_univ)
          (obsE (pin.exterior hX hY).isProduct.lab e0))
        (newCLE (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab v) := rfl
  rw [e1]
  refine (heq_of_eq (Adjoin.vec_in (Set.range (FA.prodIdx Ab.index d uX uY)) _ _ _
    ⟨FA.prodIdx Ab.index d uX uY (Sum.inl a), Finset.mem_univ _⟩
    (Set.mem_range_self (f := FA.prodIdx Ab.index d uX uY) (Sum.inl a)))).trans ?_
  have hidx : ((pin.ident hX hY).fin Finset.univ Finset.univ (pin.ident hX hY).mem_univ).idx
      ⟨Sum.inl a, Finset.mem_univ _⟩ =
      ⟨⟨FA.prodIdx Ab.index d uX uY (Sum.inl a), ⟨Sum.inl a, rfl⟩⟩, Finset.mem_univ _⟩ :=
    Subtype.ext (Subtype.ext (pin.ident_idx hX hY (Sum.inl a)))
  refine (obsEq_heq_at _ _ ⟨Sum.inl a, Finset.mem_univ _⟩ _ hidx).trans ?_
  refine (pin.ident_obs hX hY (Sum.inl a) _).trans ?_
  exact (eqEl_heq (pin.exterior hX hY).isProduct.lab a _).symm.trans
    (heq_of_eq (obsE_inl (pin.exterior hX hY).isProduct.lab e0 a (Finset.mem_univ _)))

theorem pstep_obs_inr
    (e0 : (obsSpace (closedA geom X hX).lab).V × (obsSpace (closedA geom Y hY).lab).V)
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V)
    (b : FA.cornerIndex D Ab.index Y uY) :
    HEq ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).obsEquiv (e0, v)
        ⟨FA.prodIdx Ab.index d uX uY (Sum.inr b), Finset.mem_univ _⟩)
      (e0.2 ⟨b, Finset.mem_univ _⟩) := by
  have e1 : (CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).obsEquiv (e0, v) =
      Adjoin.vec (Set.range (FA.prodIdx Ab.index d uX uY))
        (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab
        (obsEq ((pin.ident hX hY).fin Finset.univ Finset.univ (pin.ident hX hY).mem_univ)
          (obsE (pin.exterior hX hY).isProduct.lab e0))
        (newCLE (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab v) := rfl
  rw [e1]
  refine (heq_of_eq (Adjoin.vec_in (Set.range (FA.prodIdx Ab.index d uX uY)) _ _ _
    ⟨FA.prodIdx Ab.index d uX uY (Sum.inr b), Finset.mem_univ _⟩
    (Set.mem_range_self (f := FA.prodIdx Ab.index d uX uY) (Sum.inr b)))).trans ?_
  have hidx : ((pin.ident hX hY).fin Finset.univ Finset.univ (pin.ident hX hY).mem_univ).idx
      ⟨Sum.inr b, Finset.mem_univ _⟩ =
      ⟨⟨FA.prodIdx Ab.index d uX uY (Sum.inr b), ⟨Sum.inr b, rfl⟩⟩, Finset.mem_univ _⟩ :=
    Subtype.ext (Subtype.ext (pin.ident_idx hX hY (Sum.inr b)))
  refine (obsEq_heq_at _ _ ⟨Sum.inr b, Finset.mem_univ _⟩ _ hidx).trans ?_
  refine (pin.ident_obs hX hY (Sum.inr b) _).trans ?_
  exact (eqEr_heq (pin.exterior hX hY).isProduct.lab b _).symm.trans
    (heq_of_eq (obsE_inr (pin.exterior hX hY).isProduct.lab e0 b (Finset.mem_univ _)))

theorem pstep_obs_new
    (e0 : (obsSpace (closedA geom X hX).lab).V × (obsSpace (closedA geom Y hY).lab).V)
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V)
    (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) :
    HEq ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).obsEquiv (e0, v)
        ⟨n.1, Finset.mem_univ _⟩)
      (v n ⟨(), Finset.mem_univ _⟩) := by
  have e1 : (CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).obsEquiv (e0, v) =
      Adjoin.vec (Set.range (FA.prodIdx Ab.index d uX uY))
        (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab
        (obsEq ((pin.ident hX hY).fin Finset.univ Finset.univ (pin.ident hX hY).mem_univ)
          (obsE (pin.exterior hX hY).isProduct.lab e0))
        (newCLE (closedA geom T (FA.prodStratum_mono D.X d hX hY)).lab v) := rfl
  rw [e1]
  exact heq_of_eq (Adjoin.vec_out _ _ _ _ ⟨n.1, Finset.mem_univ _⟩ (Adjoin.not_old _ n))

theorem pstep_g_vec
    (x : ↥(VA.deform (closedA geom X hX) U₁ V₁) × ↥(VA.deform (closedA geom Y hY) U₂ V₂))
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V) :
    ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).g (x, v)).val.1 =
      (CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).obsEquiv
        ((x.1.val.1, x.2.val.1), v) := by
  dsimp only [CellSteps.prodStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  rw [deformCast_vec]
  rfl

theorem pstep_g_time_inl
    (x : ↥(VA.deform (closedA geom X hX) U₁ V₁) × ↥(VA.deform (closedA geom Y hY) U₂ V₂))
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V)
    (a : FA.cornerIndex D Ab.index X uX) :
    ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).g (x, v)).val.2.1
        (FA.prodIdx Ab.index d uX uY (Sum.inl a)) = x.1.val.2.1 a := by
  dsimp only [CellSteps.prodStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  rw [deformCast_time]
  refine Eq.trans (VA.extendDeformation_old_time _ _ _ _ _ _ _ _
    (⟨FA.prodIdx Ab.index d uX uY (Sum.inl a), Set.mem_range_self _⟩ :
      ↥(Set.range (FA.prodIdx Ab.index d uX uY)))) ?_
  have e : (pin.ident hX hY).idx.symm
      ⟨FA.prodIdx Ab.index d uX uY (Sum.inl a), Set.mem_range_self _⟩ = Sum.inl a :=
    (pin.ident hX hY).idx.symm_apply_eq.2 (Subtype.ext (pin.ident_idx hX hY (Sum.inl a)).symm)
  exact congrArg (Sum.elim x.1.val.2.1 x.2.val.2.1) e

theorem pstep_g_time_inr
    (x : ↥(VA.deform (closedA geom X hX) U₁ V₁) × ↥(VA.deform (closedA geom Y hY) U₂ V₂))
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V)
    (b : FA.cornerIndex D Ab.index Y uY) :
    ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).g (x, v)).val.2.1
        (FA.prodIdx Ab.index d uX uY (Sum.inr b)) = x.2.val.2.1 b := by
  dsimp only [CellSteps.prodStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  rw [deformCast_time]
  refine Eq.trans (VA.extendDeformation_old_time _ _ _ _ _ _ _ _
    (⟨FA.prodIdx Ab.index d uX uY (Sum.inr b), Set.mem_range_self _⟩ :
      ↥(Set.range (FA.prodIdx Ab.index d uX uY)))) ?_
  have e : (pin.ident hX hY).idx.symm
      ⟨FA.prodIdx Ab.index d uX uY (Sum.inr b), Set.mem_range_self _⟩ = Sum.inr b :=
    (pin.ident hX hY).idx.symm_apply_eq.2 (Subtype.ext (pin.ident_idx hX hY (Sum.inr b)).symm)
  exact congrArg (Sum.elim x.1.val.2.1 x.2.val.2.1) e

theorem pstep_g_time_new
    (x : ↥(VA.deform (closedA geom X hX) U₁ V₁) × ↥(VA.deform (closedA geom Y hY) U₂ V₂))
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V)
    (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) :
    ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).g (x, v)).val.2.1 n.1 = 0 := by
  dsimp only [CellSteps.prodStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  rw [deformCast_time]
  exact VA.extendDeformation_time _ _ _ _ _ _ _ _ n.1
    (fun hn => (Finset.mem_sdiff.1 n.2).2 (GA.mem_upSet.2 ⟨hn, Finset.mem_univ _⟩))

theorem pstep_g_chart
    (x : ↥(VA.deform (closedA geom X hX) U₁ V₁) × ↥(VA.deform (closedA geom Y hY) U₂ V₂))
    (v : (n : NewIdx (Set.range (FA.prodIdx Ab.index d uX uY))) →
      ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).seed n).obs.V) :
    HEq ((CellSteps.prodStep pin hX hY M U₁ V₁ U₂ V₂ h₁ h₂ j hj hjp).g (x, v)).val.2.2.val
      (geom.ident.prod d uX uY V₁ V₂ (x.1.val.2.2.val, x.2.val.2.2.val)) := by
  dsimp only [CellSteps.prodStep, CellSteps.atlasStep, ContinuousMap.coe_mk,
    ContinuousMap.id_apply]
  refine (deformCast_closed_chart geom _ _ _ _ _).trans ?_
  refine (pin.ident_chart hX hY V₁ V₂ _
    (fun a => (pin.ident hX hY).mem_image (VA.productIndex V₁ V₂) a)
    (((pin.exterior hX hY).chart V₁ V₂).symm (x.1.val.2.2, x.2.val.2.2))).trans ?_
  rw [Homeomorph.apply_symm_apply]

end Prod

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
