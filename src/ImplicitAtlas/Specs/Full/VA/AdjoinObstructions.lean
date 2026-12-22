import ImplicitAtlas.Impl.Full.VA.AdjoinObstructions.Coordinates

/-!
Pardon (4.2.1), pp. 35–37. Extend the deformation from the actual subatlas
to the ambient atlas, then shrink the interval. The support calculation is
for the product pair used in (4.2.13), including the zero of the new factor.
-/

noncomputable section
namespace ImplicitAtlas.Full.VA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
  (I J : Finset ↥S) (e : I ⊆ J)


variable (p : ↥(deform (A.restrict S g) I J)) (v : GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))

include e in
theorem extendDeformation_mem :
    (Adjoin.vec S A.lab p.val.1 v, Adjoin.times S p.val.2.1, p.val.2.2) ∈
      deform A (GA.upSet S I) (GA.upSet S J) := by
  refine ⟨GA.upSet_subset e, deform_reg (A.restrict S g) I J p, ?_, ?_, ?_, ?_⟩
  · intro a
    dsimp only
    by_cases h : a ∈ S
    · rw [Adjoin.times_in S _ h]
      exact deform_nonneg (A.restrict S g) I J p _
    · simp only [Adjoin.times_out S _ h, le_refl]
  · intro a ha
    dsimp only
    by_cases h : a ∈ S
    · rw [Adjoin.times_in S _ h]
      exact deform_time_zero (A.restrict S g) I J p (fun k => ha (GA.mem_upSet.mpr ⟨h,k⟩))
    · exact Adjoin.times_out S _ h
  · intro a
    dsimp only
    obtain ⟨h, hj⟩ := GA.mem_upSet.mp a.property
    rw [Adjoin.times_in S _ h, Adjoin.vec_in S A.lab _ _ _ h]
    exact deform_coord (A.restrict S g) I J p ⟨⟨a.val,h⟩,hj⟩
  · rw [Adjoin.times_positive]
    obtain ⟨y,hy,hf⟩ := deform_posFoot (A.restrict S g) I J p
    exact ⟨y,hy,(Adjoin.foot_iff S A g _ J _ _).mp hf⟩

/-- The case of (4.2.1) where the interval of old labels is unchanged. -/
def extendDeformation (e : I ⊆ J) :
    ContinuousMap (↥(deform (A.restrict S g) I J) × GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ↥(deform A (GA.upSet S I) (GA.upSet S J)) where
  toFun z := ⟨(Adjoin.vec S A.lab z.1.val.1 z.2, Adjoin.times S z.1.val.2.1, z.1.val.2.2),
    extendDeformation_mem A S g I J e z.1 z.2⟩
  continuous_toFun := by
    have hp : Continuous fun z : ↥(deform (A.restrict S g) I J) × GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) => z.1.val :=
      continuous_subtype_val.comp continuous_fst
    exact Continuous.subtype_mk
      (((Adjoin.vec_continuous S A.lab).comp (hp.fst.prod_mk continuous_snd)).prod_mk
        (((Adjoin.times_continuous S).comp hp.snd.fst).prod_mk hp.snd.snd)) _

theorem extendDeformation_old (a : ↥S) :
    (extendDeformation A S g I J e (p,v)).val.1 ⟨a.val, Finset.mem_univ _⟩ =
      p.val.1 ⟨a, Finset.mem_univ _⟩ :=
  Adjoin.vec_in S A.lab p.val.1 v _ a.property

theorem extendDeformation_compl :
    GA.eCompl A.lab (Finset.subset_univ (GA.upSet S Finset.univ))
      (extendDeformation A S g I J e (p,v)).val.1 = v := by
  funext a
  exact Adjoin.vec_out S A.lab p.val.1 v ⟨a.val,Finset.mem_univ _⟩ (Adjoin.not_old S a)

theorem extendDeformation_time (a : ι) (ha : a ∉ S) :
    (extendDeformation A S g I J e (p,v)).val.2.1 a = 0 :=
  Adjoin.times_out S p.val.2.1 ha

theorem extendDeformation_old_time (a : ↥S) :
    (extendDeformation A S g I J e (p,v)).val.2.1 a.val = p.val.2.1 a :=
  Adjoin.times_in S p.val.2.1 a.property

theorem extendDeformation_chart :
    (extendDeformation A S g I J e (p,v)).val.2.2 = p.val.2.2 := rfl

theorem extendDeformation_boundary :
    extendDeformation A S g I J e (p,v) ∈ boundaryPart A (GA.upSet S I) (GA.upSet S J) ↔
      p ∈ boundaryPart (A.restrict S g) I J := Iff.rfl

theorem extendDeformation_supp (K : KSet X) :
    extendDeformation A S g I J e (p,v) ∈ supp A (GA.upSet S I) (GA.upSet S J) K ↔
      p ∈ supp (A.restrict S g) I J K ∧ v = 0 := by
  constructor
  · rintro ⟨hz,x,hx,hf⟩
    obtain ⟨hp,hv⟩ := (Adjoin.vec_eq_zero S A.lab p.val.1 v).mp hz
    exact ⟨⟨hp,x,hx,(Adjoin.foot_iff S A g ∅ J p.val.2.2 (A.base x)).mpr hf⟩,hv⟩
  · rintro ⟨⟨hp,x,hx,hf⟩,hv⟩
    exact ⟨(Adjoin.vec_eq_zero S A.lab p.val.1 v).mpr ⟨hp,hv⟩,
      x,hx,(Adjoin.foot_iff S A g ∅ J p.val.2.2 (A.base x)).mp hf⟩

/-- The full product group acts on the two factors by the two projections. -/
theorem extendDeformation_equivariant (γ : GA.Gamma A.lab Finset.univ) :
    extendDeformation A S g I J e
      (deformAct (A.restrict S g) I J (Adjoin.oldGroup S A.lab γ) p,
        GA.rhoI A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) (GA.gammaCompl A.lab (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) =
    deformAct A (GA.upSet S I) (GA.upSet S J) γ (extendDeformation A S g I J e (p,v)) :=
  Subtype.ext (Prod.ext (Adjoin.vec_action S A.lab p.val.1 v γ) rfl)


/-- Extension and shrinking on the old labels commute. The restricted
transition is the ambient one on the same chart point. -/
theorem extendDeformation_natural {I' J' : Finset ↥S}
    (hi : I ⊆ I') (h : I' ⊆ J') (hj : J' ⊆ J) :
    extendDeformation A S g I' J' h
        (deformMap (A.restrict S g) I J hi h hj p,v) =
      deformMap A (GA.upSet S I) (GA.upSet S J)
        (GA.upSet_subset hi) (GA.upSet_subset h) (GA.upSet_subset hj)
        (extendDeformation A S g I J e (p,v)) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  exact foot_unique A
    ((Adjoin.foot_iff S A g J' J _ _).mp (Foot_deformMap (A.restrict S g) I J hi h hj p))
    (Foot_deformMap A (GA.upSet S I) (GA.upSet S J)
      (GA.upSet_subset hi) (GA.upSet_subset h) (GA.upSet_subset hj)
      (extendDeformation A S g I J e (p,v)))

variable {I' J' : Finset ι}

/-- Pardon (4.2.1), allowing both a change of atlas and a nested target interval. -/
def extendDeformationMap (e : I ⊆ J) (hi : GA.upSet S I ⊆ I') (h : I' ⊆ J')
    (hj : J' ⊆ GA.upSet S J) :
    ContinuousMap (↥(deform (A.restrict S g) I J) ×
      GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ)) ↥(deform A I' J') :=
  (deformMap A (GA.upSet S I) (GA.upSet S J) hi h hj).comp (extendDeformation A S g I J e)

variable (hi : GA.upSet S I ⊆ I') (h : I' ⊆ J') (hj : J' ⊆ GA.upSet S J)

theorem extendDeformationMap_foot :
    GA.Foot A.transitions J' (GA.upSet S J) p.val.2.2
      (extendDeformationMap A S g I J e hi h hj (p,v)).val.2.2 :=
  Foot_deformMap A _ _ hi h hj (extendDeformation A S g I J e (p,v))

theorem extendDeformationMap_supp (K : KSet X) :
    extendDeformationMap A S g I J e hi h hj (p,v) ∈ supp A I' J' K ↔
      p ∈ supp (A.restrict S g) I J K ∧ v = 0 :=
  (deformMap_mem_supp_iff A _ _ hi h hj K (extendDeformation A S g I J e (p,v))).trans
    (extendDeformation_supp A S g I J e p v K)

theorem extendDeformationMap_boundary :
    extendDeformationMap A S g I J e hi h hj (p,v) ∈ boundaryPart A I' J' ↔
      p ∈ boundaryPart (A.restrict S g) I J :=
  (deformMap_mem_boundaryPart_iff A _ _ hi h hj (extendDeformation A S g I J e (p,v))).trans
    (extendDeformation_boundary A S g I J e p v)

theorem extendDeformationMap_equivariant (γ : GA.Gamma A.lab Finset.univ) :
    extendDeformationMap A S g I J e hi h hj
      (deformAct (A.restrict S g) I J (Adjoin.oldGroup S A.lab γ) p,
        GA.rhoI A.lab _ (GA.gammaCompl A.lab (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) =
    deformAct A I' J' γ (extendDeformationMap A S g I J e hi h hj (p,v)) :=
  (congrArg (deformMap A _ _ hi h hj) (extendDeformation_equivariant A S g I J e p v γ)).trans
    (deformMap_equivariant A _ _ hi h hj γ _)

theorem extendDeformationMap_comp {I'' J'' : Finset ι}
    (hi' : I' ⊆ I'') (h' : I'' ⊆ J'') (hj' : J'' ⊆ J') :
    deformMap A I' J' hi' h' hj' (extendDeformationMap A S g I J e hi h hj (p,v)) =
      extendDeformationMap A S g I J e (hi.trans hi') h' (hj'.trans hj) (p,v) :=
  deformMap_comp A _ _ hi h hj hi' h' hj' _

end ImplicitAtlas.Full.VA
end
