import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Common.Product

/-!
The unit and composition laws of the maps of obstruction chains decreasing `u` (Pardon,
Definition 7.3.3): each is the exterior product with the fixed cycle of the added obstruction
spaces, the cycle of the empty set is the unit, and the cycles added in two steps multiply to the
cycle added in one step.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P)

/-- The product of two linear identifications. -/
def prodEq {A₁ B₁ C₁ D₁ : Type} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁]
    [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] (e : A₁ ≃L[ℝ] B₁) (f : C₁ ≃L[ℝ] D₁) :
    (A₁ × C₁) ≃L[ℝ] B₁ × D₁ :=
  ContinuousLinearEquiv.equivOfInverse
    ((e : A₁ →L[ℝ] B₁).prodMap (f : C₁ →L[ℝ] D₁))
    ((e.symm : B₁ →L[ℝ] A₁).prodMap (f.symm : D₁ →L[ℝ] C₁))
    (fun x => Prod.ext (e.symm_apply_apply x.1) (f.symm_apply_apply x.2))
    (fun x => Prod.ext (e.apply_symm_apply x.1) (f.apply_symm_apply x.2))

attribute [local instance] IndexLabel.group IndexLabel.normed IndexLabel.normedSpace in
theorem heq_indexLabel_iso {X Y : IndexLabel} (e : X = Y) (v : X.E) :
    HEq (Classical.choose (Classical.choose_spec (indexLabel_iso e)) v) v :=
  (Classical.choose_spec (Classical.choose_spec (indexLabel_iso e))).2.1 v

/-- The identification of the labels of `u` with the old labels of `u'`. -/
def obsIso {u' u : D.X.Strata t} (h : u' ≤ u) :
    FinIso (A.atlas t u).atlas.lab Finset.univ
      ((A.atlas t u').atlas.lab.restrict (Set.range (restrIdx A.index h))) Finset.univ :=
  (restrMap data t (le_refl u') h).toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)

theorem obsIso_idx {u' u : D.X.Strata t} (h : u' ≤ u)
    (c : (Finset.univ : Finset (cornerIndex D A.index t u))) :
    ((obsIso data t h).idx c).val.val = restrIdx A.index h c.val := rfl

theorem obsIso_obs {u' u : D.X.Strata t} (h : u' ≤ u)
    (c : (Finset.univ : Finset (cornerIndex D A.index t u)))
    (v : (A.atlas t u).atlas.lab.E c.val) : HEq ((obsIso data t h).obs c v) v :=
  by
  unfold obsIso LabelIso.fin
  dsimp only
  unfold restrMap
  dsimp only [restrictAtlasMap, restrictLabel]
  exact heq_indexLabel_iso
    ((data.baseLabel_spec t u c.val).trans
      (data.baseLabel_spec t u' (restrIdx A.index h c.val)).symm) v

/-- The coordinates of `E_{A_{≥ u}}` and of the added obstruction spaces in `E_{A_{≥ u'}}`. -/
def obsCoords {u' u : D.X.Strata t} (h : u' ≤ u) :
    (GA.E (A.atlas t u).atlas.lab Finset.univ ×
      GA.E (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ))
      ≃L[ℝ] GA.E (A.atlas t u').atlas.lab Finset.univ :=
  (prodEq (obsEq (obsIso data t h))
      (ContinuousLinearEquiv.refl ℝ (GA.E (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ)))).trans
    (adjoinEquiv (A.atlas t u').atlas.lab (Set.range (restrIdx A.index h)))

theorem obsCoords_old {u' u : D.X.Strata t} (h : u' ≤ u)
    (e : GA.E (A.atlas t u).atlas.lab Finset.univ)
    (g : GA.E (A.atlas t u').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ))
    (c : cornerIndex D A.index t u) :
    HEq (obsCoords data t h (e, g) ⟨restrIdx A.index h c, Finset.mem_univ _⟩)
      (e ⟨c, Finset.mem_univ _⟩) := by
  have h1 : obsCoords data t h (e, g) ⟨restrIdx A.index h c, Finset.mem_univ _⟩ =
      obsEq (obsIso data t h) e ((obsIso data t h).idx ⟨c, Finset.mem_univ _⟩) :=
    Adjoin.vec_in (Set.range (restrIdx A.index h)) (A.atlas t u').atlas.lab
      (obsEq (obsIso data t h) e) g ⟨restrIdx A.index h c, Finset.mem_univ _⟩ ⟨c, rfl⟩
  rw [h1, obsEq_apply]
  exact obsIso_obs data t h _ _

theorem obsCoords_new {u' u : D.X.Strata t} (h : u' ≤ u)
    (e : GA.E (A.atlas t u).atlas.lab Finset.univ)
    (g : GA.E (A.atlas t u').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ))
    (a : cornerIndex D A.index t u') (ha : a ∉ Set.range (restrIdx A.index h))
    (m : a ∈ (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ :
      Finset (cornerIndex D A.index t u'))) :
    obsCoords data t h (e, g) ⟨a, Finset.mem_univ _⟩ = g ⟨a, m⟩ :=
  Adjoin.vec_out (Set.range (restrIdx A.index h)) (A.atlas t u').atlas.lab
    (obsEq (obsIso data t h) e) g ⟨a, Finset.mem_univ _⟩ ha

theorem mem_added {u' u : D.X.Strata t} (h : u' ≤ u) (a : cornerIndex D A.index t u') :
    a ∈ (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ :
      Finset (cornerIndex D A.index t u')) ↔ a ∉ Set.range (restrIdx A.index h) := by
  rw [Finset.mem_sdiff, GA.mem_upSet]
  simp only [Finset.mem_univ, true_and, exists_prop, and_true]

/-- `obsMap` is the exterior product with the fixed cycle of the added obstruction spaces. -/
theorem isExt_obs {u' u : D.X.Strata t} (h : u' ≤ u) :
    IsExt R (obsMap data t h) (obsCoords data t h)
      (GA.dimE (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ))
      (finrank_obstruction _ _) (topVal R _ _ (data.restrCycle t u' u h).val) :=
  IsExt.precomp_transport R (obsIso data t h)
    (isExt_product R (A.atlas t u').atlas.lab (Set.range (restrIdx A.index h))
      (data.restrCycle t u' u h).val (data.restrCycle t u' u h).closed)
    (obsCoords data t h) (fun _ _ => rfl)

theorem obsMap_self (u : D.X.Strata t) : obsMap data t (le_refl u) = 𝟙 _ := by
  have hrange : ∀ a : cornerIndex D A.index t u,
      a ∈ Set.range (restrIdx A.index (le_refl u)) := fun a => ⟨a, rfl⟩
  have hJ : (Finset.univ \ GA.upSet (Set.range (restrIdx A.index (le_refl u))) Finset.univ :
      Finset (cornerIndex D A.index t u)) = ∅ :=
    Finset.eq_empty_of_forall_not_mem fun a ha =>
      (mem_added t (le_refl u) a).1 ha (hrange a)
  have hw : topVal R (A.atlas t u).atlas.lab _ (data.restrCycle t u u (le_refl u)).val =
      castTop R (dim_empty (A.atlas t u).atlas.lab _ hJ)
        (unitTop R (finrank_empty (A.atlas t u).atlas.lab _ hJ)) := by
    have e : (data.restrCycle t u u (le_refl u)).val =
        unitV R (A.atlas t u).atlas.lab _ hJ :=
      CycleProduct.cycleProd_empty R (A.atlas t u).atlas.lab (data.seedAt t u) _ hJ
    rw [e, topVal_unitV]
  refine IsExt.eq_id R (finrank_empty (A.atlas t u).atlas.lab _ hJ)
    (obsCoords data t (le_refl u)) ?_ _
    (finrank_obstruction _ _) (dim_empty (A.atlas t u).atlas.lab _ hJ) _ hw
    (isExt_obs data t (le_refl u))
  intro e
  funext a
  obtain ⟨a, ha⟩ := a
  exact eq_of_heq (obsCoords_old data t (le_refl u) e 0 a)

theorem restrIdx_injective {u'' u' : D.X.Strata t} (h' : u'' ≤ u') :
    Function.Injective (restrIdx (D := D) A.index h') := by
  rintro ⟨⟨a1, ha1⟩, a2⟩ ⟨⟨b1, hb1⟩, b2⟩ e
  unfold restrIdx at e
  obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 e
  have : a1 = b1 := congrArg Subtype.val e1
  subst this
  cases eq_of_heq e2
  rfl

section Comp

variable {u'' u' u : D.X.Strata t} (h' : u'' ≤ u') (h : u' ≤ u)

/-- The indices added in the first step, seen in `A_{≥ u''}`. -/
def firstAdded : Finset (cornerIndex D A.index t u'') :=
  (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ :
    Finset (cornerIndex D A.index t u')).image (restrIdx A.index h')

def firstIso :
    FinIso (A.atlas t u').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ)
      (A.atlas t u'').atlas.lab (firstAdded t h' h) where
  idx := Equiv.ofBijective
    (fun a => ⟨restrIdx A.index h' a.val, Finset.mem_image_of_mem _ a.2⟩)
    ⟨fun a b e => Subtype.ext (restrIdx_injective t h' (congrArg Subtype.val e)),
      fun c => by
        obtain ⟨a, ha, e⟩ := Finset.mem_image.1 c.2
        exact ⟨⟨a, ha⟩, Subtype.ext e⟩⟩
  gam a := (obsIso data t h').gam ⟨a.val, Finset.mem_univ _⟩
  obs a := (obsIso data t h').obs ⟨a.val, Finset.mem_univ _⟩
  obs_act a := (obsIso data t h').obs_act ⟨a.val, Finset.mem_univ _⟩

theorem cycle_first :
    vt R (firstIso data t h' h) (data.restrCycle t u' u h).val =
      cycleProd R (A.atlas t u'').atlas.lab (data.seedAt t u'') (firstAdded t h' h) := by
  refine cycleProd_vt R (A.atlas t u').atlas.lab (data.seedAt t u')
    (A.atlas t u'').atlas.lab (data.seedAt t u'') _ _ (firstIso data t h' h) ?_ ?_ ?_
  · intro a
    exact (data.baseLabel_spec t u'' (restrIdx A.index h' a.val)).trans
      (data.baseLabel_spec t u' a.val).symm
  · intro a v
    exact obsIso_obs data t h' ⟨a.val, Finset.mem_univ _⟩ v
  · intro a
    exact (data.seedAt_heq t u'' (restrIdx A.index h' a.val)).trans
      (data.seedAt_heq t u' a.val).symm

theorem firstAdded_union :
    (Finset.univ \ GA.upSet (Set.range (restrIdx A.index (h'.trans h))) Finset.univ :
        Finset (cornerIndex D A.index t u'')) =
      firstAdded t h' h ∪
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ) := by
  ext a
  rw [Finset.mem_union, mem_added, mem_added]
  unfold firstAdded
  rw [Finset.mem_image]
  constructor
  · intro ha
    by_cases h2 : a ∈ Set.range (restrIdx A.index h')
    · obtain ⟨b, rfl⟩ := h2
      refine Or.inl ⟨b, (mem_added t h b).2 ?_, rfl⟩
      rintro ⟨c, rfl⟩
      exact ha ⟨c, rfl⟩
    · exact Or.inr h2
  · rintro (⟨b, hb, rfl⟩ | h2) ⟨c, hc⟩
    · exact (mem_added t h b).1 hb ⟨c, restrIdx_injective t h' hc⟩
    · exact h2 ⟨restrIdx A.index h c, hc⟩

theorem firstAdded_disjoint :
    Disjoint (firstAdded t h' h)
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ :
        Finset (cornerIndex D A.index t u'')) := by
  refine Finset.disjoint_left.2 fun a ha1 ha2 => ?_
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 ha1
  exact (mem_added t h' _).1 ha2 ⟨b, rfl⟩

/-- The obstruction spaces added in two steps are those added in one step. -/
def addedCoords :
    (GA.E (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ) ×
      GA.E (A.atlas t u'').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ))
      ≃L[ℝ] GA.E (A.atlas t u'').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index (h'.trans h))) Finset.univ) :=
  (prodEq (obsEq (firstIso data t h' h))
      (ContinuousLinearEquiv.refl ℝ (GA.E (A.atlas t u'').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ)))).trans
    (joinEq (A.atlas t u'').atlas.lab (firstAdded t h' h) _ _
      (firstAdded_union t h' h) (firstAdded_disjoint t h' h))

theorem coords_comp (e : GA.E (A.atlas t u).atlas.lab Finset.univ)
    (f₁ : GA.E (A.atlas t u').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ))
    (f₂ : GA.E (A.atlas t u'').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ)) :
    obsCoords data t (h'.trans h) (e, addedCoords data t h' h (f₁, f₂)) =
      obsCoords data t h' (obsCoords data t h (e, f₁), f₂) := by
  funext a
  obtain ⟨a, ha⟩ := a
  by_cases h2 : a ∈ Set.range (restrIdx A.index h')
  · obtain ⟨b, rfl⟩ := h2
    by_cases h1 : b ∈ Set.range (restrIdx A.index h)
    · obtain ⟨c, rfl⟩ := h1
      exact eq_of_heq ((obsCoords_old data t (h'.trans h) e _ c).trans
        ((obsCoords_old data t h e f₁ c).symm.trans
          (obsCoords_old data t h' _ f₂ (restrIdx A.index h c)).symm))
    · have h3 : restrIdx A.index h' b ∉ Set.range (restrIdx A.index (h'.trans h)) := by
        rintro ⟨c, hc⟩
        exact h1 ⟨c, restrIdx_injective t h' hc⟩
      have mb : b ∈ (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ :
          Finset (cornerIndex D A.index t u')) := (mem_added t h b).2 h1
      have m3 := (mem_added t (h'.trans h) _).2 h3
      have mK : restrIdx A.index h' b ∈ firstAdded t h' h := Finset.mem_image_of_mem _ mb
      have l : obsCoords data t (h'.trans h) (e, addedCoords data t h' h (f₁, f₂))
          ⟨restrIdx A.index h' b, ha⟩ =
          obsEq (firstIso data t h' h) f₁ ((firstIso data t h' h).idx ⟨b, mb⟩) := by
        refine (obsCoords_new data t (h'.trans h) e _ _ h3 m3).trans ?_
        exact joinEq_left (A.atlas t u'').atlas.lab
          (hU := firstAdded_union t h' h) (hd := firstAdded_disjoint t h' h)
          (obsEq (firstIso data t h' h) f₁, f₂) ⟨restrIdx A.index h' b, m3⟩ mK
      have r : HEq (obsCoords data t h' (obsCoords data t h (e, f₁), f₂)
          ⟨restrIdx A.index h' b, ha⟩) (f₁ ⟨b, mb⟩) :=
        (obsCoords_old data t h' _ f₂ b).trans
          (heq_of_eq (obsCoords_new data t h e f₁ b h1 mb))
      rw [l, obsEq_apply]
      exact eq_of_heq ((obsIso_obs data t h' ⟨b, Finset.mem_univ _⟩ (f₁ ⟨b, mb⟩)).trans r.symm)
  · have h3 : a ∉ Set.range (restrIdx A.index (h'.trans h)) := by
      rintro ⟨c, hc⟩
      exact h2 ⟨restrIdx A.index h c, hc⟩
    have m2 := (mem_added t h' a).2 h2
    have m3 := (mem_added t (h'.trans h) a).2 h3
    have mK : a ∉ firstAdded t h' h := fun m =>
      Finset.disjoint_left.1 (firstAdded_disjoint t h' h) m m2
    refine (obsCoords_new data t (h'.trans h) e _ a h3 m3).trans ?_
    refine Eq.trans ?_ (obsCoords_new data t h' _ f₂ a h2 m2).symm
    exact joinEq_right (A.atlas t u'').atlas.lab
      (hU := firstAdded_union t h' h) (hd := firstAdded_disjoint t h' h)
      (obsEq (firstIso data t h' h) f₁, f₂) ⟨a, m3⟩ mK m2

theorem obsMap_trans : obsMap data t h ≫ obsMap data t h' = obsMap data t (h'.trans h) := by
  set L₁ := (A.atlas t u').atlas.lab
  set L₂ := (A.atlas t u'').atlas.lab
  set J₁ : Finset (cornerIndex D A.index t u') :=
    Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ with hJ₁
  set J₂ : Finset (cornerIndex D A.index t u'') :=
    Finset.univ \ GA.upSet (Set.range (restrIdx A.index h')) Finset.univ with hJ₂
  set J₃ : Finset (cornerIndex D A.index t u'') :=
    Finset.univ \ GA.upSet (Set.range (restrIdx A.index (h'.trans h))) Finset.univ with hJ₃
  set Φc : (GA.E (A.atlas t u).atlas.lab Finset.univ × (GA.E L₁ J₁ × GA.E L₂ J₂))
      ≃L[ℝ] GA.E L₂ Finset.univ :=
    ((LinearEquiv.prodAssoc ℝ (GA.E (A.atlas t u).atlas.lab Finset.univ) (GA.E L₁ J₁)
      (GA.E L₂ J₂)).symm.toContinuousLinearEquiv).trans
      ((prodEq (obsCoords data t h) (ContinuousLinearEquiv.refl ℝ (GA.E L₂ J₂))).trans
        (obsCoords data t h')) with hΦc
  have hq : Module.finrank ℝ (GA.E L₁ J₁ × GA.E L₂ J₂) = GA.dimE L₁ J₁ + GA.dimE L₂ J₂ := by
    rw [Module.finrank_prod, finrank_obstruction, finrank_obstruction]
  have C := IsExt.comp R (isExt_obs data t h) (isExt_obs data t h') Φc (fun _ _ _ => rfl) hq
  have hq' : Module.finrank ℝ (GA.E L₂ J₃) = GA.dimE L₁ J₁ + GA.dimE L₂ J₂ := by
    rw [← (addedCoords data t h' h).toLinearEquiv.finrank_eq]
    exact hq
  have C' := IsExt.congr R C (addedCoords data t h' h) (obsCoords data t (h'.trans h))
    (fun e x => coords_comp data t h' h e x.1 x.2) hq'
  have ed : GA.dimE L₁ J₁ + GA.dimE L₂ J₂ = GA.dimE L₂ J₃ := by
    rw [← hq', finrank_obstruction]
  have C'' := IsExt.cast_degree R C' ed
  have hw : castTop R ed (tr R (addedCoords data t h' h) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂)
      (mul R (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁ × GA.E L₂ J₂)) (GA.dimE L₁ J₁)
        (GA.dimE L₂ J₂) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂) rfl (finrank_obstruction _ _)
        (finrank_obstruction _ _) (topVal R L₁ J₁ (data.restrCycle t u' u h).val)
        (topVal R L₂ J₂ (data.restrCycle t u'' u' h').val))) =
      topVal R L₂ J₃ (data.restrCycle t u'' u (h'.trans h)).val := by
    have hU : J₃ = firstAdded t h' h ∪ J₂ := firstAdded_union t h' h
    have hd : Disjoint (firstAdded t h' h) J₂ := firstAdded_disjoint t h' h
    have e3 : (data.restrCycle t u'' u (h'.trans h)).val =
        mulV R L₂ (firstAdded t h' h) J₂ J₃ hU hd
          (vt R (firstIso data t h' h) (data.restrCycle t u' u h).val)
          (data.restrCycle t u'' u' h').val := by
      rw [cycle_first data t h' h]
      exact cycleProd_union R L₂ (data.seedAt t u'') (firstAdded t h' h) J₂ J₃ hU hd
    have e1 : GA.dimE L₁ J₁ = GA.dimE L₂ (firstAdded t h' h) := dimE_eq (firstIso data t h' h)
    have hf : Module.finrank ℝ (GA.E L₂ (firstAdded t h' h)) = GA.dimE L₁ J₁ := by
      rw [finrank_obstruction]
      exact e1.symm
    have key := mul_tr R (ContinuousLinearEquiv.refl ℝ (GA.E L₁ J₁ × GA.E L₂ J₂))
      (joinEq L₂ (firstAdded t h' h) J₂ J₃ hU hd) (obsEq (firstIso data t h' h))
      (ContinuousLinearEquiv.refl ℝ (GA.E L₂ J₂)) (addedCoords data t h' h) (fun _ _ => rfl)
      (GA.dimE L₁ J₁) (GA.dimE L₂ J₂) (GA.dimE L₁ J₁ + GA.dimE L₂ J₂) rfl
      (finrank_obstruction _ _) (finrank_obstruction _ _) hf (finrank_obstruction _ _)
      (topVal R L₁ J₁ (data.restrCycle t u' u h).val)
      (topVal R L₂ J₂ (data.restrCycle t u'' u' h').val)
    rw [tr_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L₂ J₂)) (fun _ => rfl)] at key
    rw [← key, e3, topVal_mulV, topVal_vt]
    unfold mulTop
    exact (mul_castTop R (joinEq L₂ (firstAdded t h' h) J₂ J₃ hU hd) e1 rfl ed rfl
      (dim_join L₂ hU hd) hf (finrank_obstruction _ _) (finrank_obstruction _ _)
      (finrank_obstruction _ _) _ _).symm
  rw [hw] at C''
  exact IsExt.unique R C'' (isExt_obs data t (h'.trans h))

end Comp

/-- The unit and composition laws of the maps of obstruction chains decreasing `u`. -/
theorem obsCoherent : ObsCoherent data t where
  obs_self u := obsMap_self data t u
  obs_trans h' h := obsMap_trans data t h' h

end ImplicitAtlas.Full.FA.AugmentedCoherence
