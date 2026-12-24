import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Impl.Full.GA.Labels.Basic

noncomputable section
namespace ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
variable {ι : Type} (L : Labels.{0,0} ι) [DecidableEq ι] {I J : Finset ι}

theorem label_cardGamma (I : Finset ι) : cardGamma L I := by
  unfold cardGamma
  rw [Fintype.card_pi]
  rw [Finset.univ_eq_attach]
  exact Finset.prod_attach I (fun a => Fintype.card (L.Γ a))

theorem label_unitsAtGamma (I : Finset ι) (R : Type) [CommRing R] : unitsAtGamma L I R := by
  intro h
  rw [show Fintype.card (Gamma L I) = _ from label_cardGamma L I,Nat.cast_prod]
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a).mul ih

theorem label_gammaSplit (h : I ⊆ J) : gammaSplit L h := by
  let e : Gamma L J ≃* Gamma L I × Gamma L (J \ I) :=
    { toFun := fun g => (gammaRes L h g,gammaCompl L h g)
      invFun := fun p b => if hb : b.val ∈ I then p.1 ⟨b.val,hb⟩ else
        p.2 ⟨b.val,Finset.mem_sdiff.mpr ⟨b.property,hb⟩⟩
      left_inv := by
        intro g
        funext b
        by_cases hb : b.val ∈ I <;> simp [hb]
      right_inv := by
        rintro ⟨g,k⟩
        apply Prod.ext
        · funext a
          simp [a.property]
        · funext b
          simp [(Finset.mem_sdiff.mp b.property).2]
      map_mul' := by
        intro g k
        rfl }
  exact ⟨e,fun _ => rfl⟩

theorem label_gammaExtendRes (h : I ⊆ J) : gammaExtendRes L h := by
  intro g
  funext a
  rw [gammaRes_apply,gammaExtend_apply_of_mem L h g _ a.property]

theorem label_eRes_equivariant (h : I ⊆ J) : eRes_equivariant L h := by
  intro g e
  rfl

theorem label_eSplit (h : I ⊆ J) : eSplit L h := by
  let e : E L J ≃ₗ[ℝ] E L I × E L (J \ I) :=
    { toFun := fun g => (eRes L h g,eCompl L h g)
      invFun := fun p b => if hb : b.val ∈ I then p.1 ⟨b.val,hb⟩ else
        p.2 ⟨b.val,Finset.mem_sdiff.mpr ⟨b.property,hb⟩⟩
      left_inv := by
        intro g
        funext b
        by_cases hb : b.val ∈ I <;> simp [hb]
      right_inv := by
        rintro ⟨g,k⟩
        apply Prod.ext
        · funext a
          simp [a.property]
        · funext b
          simp [(Finset.mem_sdiff.mp b.property).2]
      map_add' := by
        intro g k
        rfl
      map_smul' := by
        intro c g
        rfl }
  exact ⟨e,fun _ => rfl⟩

theorem label_dimE (I : Finset ι) [FiniteDimensional ℝ (E L I)] : dimEDecomposition L I := by
  unfold dimEDecomposition dimE Labels.dim
  rw [Module.finrank_pi_fintype]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach I (fun a => Module.finrank ℝ (L.E a))

theorem label_EDirectSum (I : Finset ι) : EDirectSum L I := by
  intro e
  funext b
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · rw [eExtend_apply_of_mem L _ _ _ (Finset.mem_singleton_self b.val)]
    rfl
  · intro a ha hab
    apply eExtend_apply_of_not_mem
    simpa [Finset.mem_singleton,Subtype.ext_iff] using Ne.symm hab
  · simp

theorem label_coordinateModel (a : ι) : coordinateModel L a := by
  unfold coordinateModel
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by simp [Labels.dim, VFC.Rn])⟩
end ImplicitAtlas.Full.GA

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry
open ImplicitAtlas.Full.GA

theorem labelsGeometry : LabelsGeometry := by
  intro ι L _ I J h R _ _
  exact ⟨label_cardGamma L I,label_unitsAtGamma L I R,label_gammaSplit L h,
    label_gammaExtendRes L h,label_eRes_equivariant L h,label_eSplit L h,
    label_dimE L I,label_EDirectSum L I,label_coordinateModel L⟩
end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry
end
