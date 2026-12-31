import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingStability

set_option synthInstance.maxHeartbeats 200000

/-!
# Clutching Marked-Isomorphism Functoriality and Moduli Maps (`CurveClutchingMap`)

Proves marked-isomorphism functoriality (`clutchIso`) and descent to `clutchClass`, `clutchLeft`,
and `clutchRight`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

section Descent

variable {r_a r_b : ℕ}

def clutchIso {X X' : MarkedCurve 0 (2 + r_a)} {Y Y' : MarkedCurve 0 (2 + r_b)}
    (eX : MarkedCurve.Iso X X') (eY : MarkedCurve.Iso Y Y') :
    MarkedCurve.Iso (clutchCurve X Y) (clutchCurve X' Y') where
  lift := sumDiffeo eX.lift eY.lift
  hom :=
    { toFun := Quotient.lift (fun p => Quotient.mk (clutchSetoid X' Y') (Sum.map eX.lift eY.lift p))
        (by
          rintro (a | b) (a' | b') h
          · change X.curve.ν a = X.curve.ν a' at h; apply Quotient.sound
            change X'.curve.ν (eX.lift a) = X'.curve.ν (eX.lift a')
            rw [← eX.hom_ν, ← eX.hom_ν, h]
          · change X.curve.ν a = _ ∧ Y.curve.ν b' = _ at h; apply Quotient.sound
            exact ⟨by rw [← eX.hom_ν, h.1, eX.hom_mark], by rw [← eY.hom_ν, h.2, eY.hom_mark]⟩
          · change Y.curve.ν b = _ ∧ X.curve.ν a' = _ at h; apply Quotient.sound
            exact ⟨by rw [← eY.hom_ν, h.1, eY.hom_mark], by rw [← eX.hom_ν, h.2, eX.hom_mark]⟩
          · change Y.curve.ν b = Y.curve.ν b' at h; apply Quotient.sound
            change Y'.curve.ν (eY.lift b) = Y'.curve.ν (eY.lift b')
            rw [← eY.hom_ν, ← eY.hom_ν, h])
      invFun := Quotient.lift (fun p => Quotient.mk (clutchSetoid X Y) (Sum.map eX.symm.lift eY.symm.lift p))
        (by
          rintro (a | b) (a' | b') h
          · change X'.curve.ν a = X'.curve.ν a' at h; apply Quotient.sound
            change X.curve.ν (eX.symm.lift a) = X.curve.ν (eX.symm.lift a')
            rw [← eX.symm.hom_ν, ← eX.symm.hom_ν, h]
          · change X'.curve.ν a = _ ∧ Y'.curve.ν b' = _ at h; apply Quotient.sound
            exact ⟨by rw [← eX.symm.hom_ν, h.1, eX.symm.hom_mark],
              by rw [← eY.symm.hom_ν, h.2, eY.symm.hom_mark]⟩
          · change Y'.curve.ν b = _ ∧ X'.curve.ν a' = _ at h; apply Quotient.sound
            exact ⟨by rw [← eY.symm.hom_ν, h.1, eY.symm.hom_mark],
              by rw [← eX.symm.hom_ν, h.2, eX.symm.hom_mark]⟩
          · change Y'.curve.ν b = Y'.curve.ν b' at h; apply Quotient.sound
            change Y.curve.ν (eY.symm.lift b) = Y.curve.ν (eY.symm.lift b')
            rw [← eY.symm.hom_ν, ← eY.symm.hom_ν, h])
      left_inv := fun c => by
        obtain ⟨p | p, rfl⟩ := Quotient.exists_rep c
        · exact congrArg (Quotient.mk _ ∘ Sum.inl) (Diffeomorph.symm_apply_apply eX.lift p)
        · exact congrArg (Quotient.mk _ ∘ Sum.inr) (Diffeomorph.symm_apply_apply eY.lift p)
      right_inv := fun c => by
        obtain ⟨p | p, rfl⟩ := Quotient.exists_rep c
        · exact congrArg (Quotient.mk _ ∘ Sum.inl) (Diffeomorph.apply_symm_apply eX.lift p)
        · exact congrArg (Quotient.mk _ ∘ Sum.inr) (Diffeomorph.apply_symm_apply eY.lift p) }
  hom_ν := fun p => by cases p <;> rfl
  hom_mark := fun i => by
    unfold clutchCurve clutchMark; dsimp only
    split_ifs with h0 h1 ha
    · obtain ⟨a, ha'⟩ := X.curve.ν_surjective (X.mark ⟨0, by omega⟩)
      rw [← ha', clutchInl_ν]; change Quotient.mk _ (Sum.inl (eX.lift a)) = _
      rw [← clutchInl_ν, ← eX.hom_ν, ha', eX.hom_mark]
    · obtain ⟨b, hb'⟩ := Y.curve.ν_surjective (Y.mark ⟨1, by omega⟩)
      rw [← hb', clutchInr_ν]; change Quotient.mk _ (Sum.inr (eY.lift b)) = _
      rw [← clutchInr_ν, ← eY.hom_ν, hb', eY.hom_mark]
    · obtain ⟨a, ha'⟩ := X.curve.ν_surjective (X.mark ⟨i.val, ha⟩)
      rw [← ha', clutchInl_ν]; change Quotient.mk _ (Sum.inl (eX.lift a)) = _
      rw [← clutchInl_ν, ← eX.hom_ν, ha', eX.hom_mark]
    · obtain ⟨b, hb'⟩ := Y.curve.ν_surjective (Y.mark ⟨i.val - r_a, by omega⟩)
      rw [← hb', clutchInr_ν]; change Quotient.mk _ (Sum.inr (eY.lift b)) = _
      rw [← clutchInr_ν, ← eY.hom_ν, hb', eY.hom_mark]

theorem clutchIso_hom_inl {X X' : MarkedCurve 0 (2 + r_a)} {Y Y' : MarkedCurve 0 (2 + r_b)}
    (eX : MarkedCurve.Iso X X') (eY : MarkedCurve.Iso Y Y') (c : X.curve.C) :
    (clutchIso eX eY).hom (clutchInl X Y c) = clutchInl X' Y' (eX.hom c) := by
  obtain ⟨a, rfl⟩ := X.curve.ν_surjective c
  rw [clutchInl_ν, eX.hom_ν, clutchInl_ν]; rfl

theorem clutchIso_hom_inr {X X' : MarkedCurve 0 (2 + r_a)} {Y Y' : MarkedCurve 0 (2 + r_b)}
    (eX : MarkedCurve.Iso X X') (eY : MarkedCurve.Iso Y Y') (c : Y.curve.C) :
    (clutchIso eX eY).hom (clutchInr X Y c) = clutchInr X' Y' (eY.hom c) := by
  obtain ⟨b, rfl⟩ := Y.curve.ν_surjective c
  rw [clutchInr_ν, eY.hom_ν, clutchInr_ν]; rfl

def clutchStable (X : StableMarked 0 (2 + r_a)) (Y : StableMarked 0 (2 + r_b)) :
    StableMarked 0 (2 + (r_a + r_b)) :=
  ⟨clutchCurve X.val Y.val, clutchCurve_isStable X.val Y.val X.property Y.property⟩

def clutchClass (p : StableClasses 0 (2 + r_a) × StableClasses 0 (2 + r_b)) :
    StableClasses 0 (2 + (r_a + r_b)) :=
  Quotient.liftOn₂ p.1 p.2
    (fun X Y => DMcoarsePoint (markedRelation 0 (2 + (r_a + r_b))) (clutchStable X Y))
    (fun X₁ Y₁ X₂ Y₂ hX hY => by
      obtain ⟨eX⟩ := markedIso_iff_nonemptyIso.mp hX
      obtain ⟨eY⟩ := markedIso_iff_nonemptyIso.mp hY
      exact (DMcoarsePoint_eq _ _ _).mpr (markedIso_iff_nonemptyIso.mpr ⟨clutchIso eX eY⟩))

def clutchLeft (p : PointedClasses 0 (2 + r_a) × StableClasses 0 (2 + r_b)) :
    PointedClasses 0 (2 + (r_a + r_b)) :=
  Quotient.liftOn₂ p.1 p.2
    (fun z Y => Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
      ⟨clutchStable z.1 Y, clutchInl z.1.val Y.val z.2⟩)
    (fun z₁ Y₁ z₂ Y₂ hz hY => by
      obtain ⟨f, hf, hm, hpt⟩ := hz
      obtain ⟨eX, heX⟩ := iso_mem_iff.mp hf
      obtain ⟨eY⟩ := markedIso_iff_nonemptyIso.mp hY
      refine Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
        ⟨(clutchIso eX eY).hom, ⟨clutchIso eX eY, rfl⟩, (clutchIso eX eY).hom_mark,
          (clutchIso_hom_inl eX eY z₁.snd).trans
            (congrArg (clutchInl z₂.1.val Y₂.val) ((congrArg (fun g : _ ≃ _ => g z₁.2) heX).trans hpt))⟩)

def clutchRight (p : StableClasses 0 (2 + r_a) × PointedClasses 0 (2 + r_b)) :
    PointedClasses 0 (2 + (r_a + r_b)) :=
  Quotient.liftOn₂ p.1 p.2
    (fun X w => Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
      ⟨clutchStable X w.1, clutchInr X.val w.1.val w.2⟩)
    (fun X₁ w₁ X₂ w₂ hX hw => by
      obtain ⟨eX⟩ := markedIso_iff_nonemptyIso.mp hX
      obtain ⟨f, hf, hm, hpt⟩ := hw
      obtain ⟨eY, heY⟩ := iso_mem_iff.mp hf
      refine Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
        ⟨(clutchIso eX eY).hom, ⟨clutchIso eX eY, rfl⟩, (clutchIso eX eY).hom_mark,
          (clutchIso_hom_inr eX eY w₁.snd).trans
            (congrArg (clutchInr X₂.val w₂.1.val) ((congrArg (fun g : _ ≃ _ => g w₁.2) heY).trans hpt))⟩)

end Descent

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
end
