import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatPresentation
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity

set_option synthInstance.maxHeartbeats 200000

/-!
# Concatenation of Auxiliary Markings (`AuxMarksConcat`)

Given `L₀ : FloerAuxMarks T₀ r₀` and `L₁ : FloerAuxMarks T₁ r₁`, constructs
`concatAuxMarks L₀ L₁ : FloerAuxMarks (concatTree T₀ T₁) (r₀ + r₁)` whose marked curve is
isomorphic to `clutchCurve L₀.markedCurve.val L₁.markedCurve.val`, and proves rigidity
and the pointwise clutching identities on `embA` and `embB`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatPresentation

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.AuxMarksConcat

variable {k₀ k₁ r₀ r₁ : ℕ} {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}

private theorem addMarks_mark0 (L : FloerAuxMarks T₀ r₀) :
    L.markedCurve.val.mark ⟨0, by omega⟩ = L.presentation.marked.mark ⟨0, by omega⟩ := by
  change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm)
    (Fin.castAdd r₀ ⟨0, by omega⟩) = _
  rw [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]

private theorem addMarks_mark1 (L : FloerAuxMarks T₀ r₀) :
    L.markedCurve.val.mark ⟨1, by omega⟩ = L.presentation.marked.mark ⟨1, by omega⟩ := by
  change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm)
    (Fin.castAdd r₀ ⟨1, by omega⟩) = _
  rw [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]

private theorem addMarks_mark_add (L : FloerAuxMarks T₀ r₀) (i : Fin r₀) :
    L.markedCurve.val.mark ⟨2 + i.val, by omega⟩ = L.y i := by
  change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm) (Fin.natAdd 2 i) = _
  rw [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

private theorem clutchSetoid_addMarks (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁) :
    clutchSetoid L₀.markedCurve.val L₁.markedCurve.val =
      @clutchSetoid 0 0 L₀.presentation.marked L₁.presentation.marked := by
  apply Setoid.ext; intro p q
  rcases p with a | b <;> rcases q with a' | b'
  · rfl
  · change (L₀.presentation.marked.curve.ν a = L₀.markedCurve.val.mark ⟨1, by omega⟩ ∧
        L₁.presentation.marked.curve.ν b' = L₁.markedCurve.val.mark ⟨0, by omega⟩) ↔ _
    rw [addMarks_mark1, addMarks_mark0]; rfl
  · change (L₁.presentation.marked.curve.ν b = L₁.markedCurve.val.mark ⟨0, by omega⟩ ∧
        L₀.presentation.marked.curve.ν a' = L₀.markedCurve.val.mark ⟨1, by omega⟩) ↔ _
    rw [addMarks_mark0, addMarks_mark1]; rfl
  · rfl

def concatAuxY (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁) :
    Fin (r₀ + r₁) → (concatPresentation L₀.presentation L₁.presentation).marked.curve.C :=
  Fin.addCases
    (fun i => @clutchInl 0 0 L₀.presentation.marked L₁.presentation.marked (L₀.y i))
    (fun j => @clutchInr 0 0 L₀.presentation.marked L₁.presentation.marked (L₁.y j))

private def clutchCast (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁) :
    ClutchC L₀.markedCurve.val L₁.markedCurve.val ≃
      @ClutchC 0 0 L₀.presentation.marked L₁.presentation.marked where
  toFun := Quotient.lift (Quotient.mk (@clutchSetoid 0 0 L₀.presentation.marked L₁.presentation.marked))
    (fun _ _ h => Quotient.sound (by rwa [← clutchSetoid_addMarks L₀ L₁]))
  invFun := Quotient.lift (Quotient.mk (clutchSetoid L₀.markedCurve.val L₁.markedCurve.val))
    (fun _ _ h => Quotient.sound (by rwa [clutchSetoid_addMarks L₀ L₁]))
  left_inv c := by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rfl
  right_inv c := by obtain ⟨x, rfl⟩ := Quotient.exists_rep c; rfl

private theorem clutchCast_inl (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁)
    (c : L₀.presentation.marked.curve.C) :
    clutchCast L₀ L₁ (clutchInl L₀.markedCurve.val L₁.markedCurve.val c) =
      @clutchInl 0 0 L₀.presentation.marked L₁.presentation.marked c := by
  obtain ⟨a, rfl⟩ := L₀.presentation.marked.curve.ν_surjective c
  erw [clutchInl_ν, clutchInl_ν]; rfl

private theorem clutchCast_inr (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁)
    (c : L₁.presentation.marked.curve.C) :
    clutchCast L₀ L₁ (clutchInr L₀.markedCurve.val L₁.markedCurve.val c) =
      @clutchInr 0 0 L₀.presentation.marked L₁.presentation.marked c := by
  obtain ⟨b, rfl⟩ := L₁.presentation.marked.curve.ν_surjective c
  erw [clutchInr_ν, clutchInr_ν]; rfl

private theorem concatAux_mark_eq (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁)
    (i : Fin (2 + (r₀ + r₁))) :
    (Sum.elim (concatPresentation L₀.presentation L₁.presentation).marked.mark
      (concatAuxY L₀ L₁) ∘ finSumFinEquiv.symm) i =
      clutchCast L₀ L₁ (clutchMark L₀.markedCurve.val L₁.markedCurve.val i) := by
  have hi := i.isLt
  unfold clutchMark
  by_cases h0 : i.val = 0
  · rw [dif_pos h0, clutchCast_inl, addMarks_mark0]
    have : i = Fin.castAdd (r₀ + r₁) ⟨0, by omega⟩ := Fin.ext h0
    rw [this]; simp [finSumFinEquiv_symm_apply_castAdd, concatPresentation, clutchCurve, clutchMark]
  · by_cases h1 : i.val = 1
    · rw [dif_neg h0, dif_pos h1, clutchCast_inr, addMarks_mark1]
      have : i = Fin.castAdd (r₀ + r₁) ⟨1, by omega⟩ := Fin.ext h1
      rw [this]; simp [finSumFinEquiv_symm_apply_castAdd, concatPresentation, clutchCurve, clutchMark]
    · by_cases ha : i.val < 2 + r₀
      · rw [dif_neg h0, dif_neg h1, dif_pos ha, clutchCast_inl]
        let j : Fin r₀ := ⟨i.val - 2, by omega⟩
        have hi' : i = Fin.natAdd 2 (Fin.castAdd r₁ j) := Fin.ext (by show i.val = 2 + (i.val - 2); omega)
        have hL : (Sum.elim (concatPresentation L₀.presentation L₁.presentation).marked.mark
            (concatAuxY L₀ L₁) ∘ finSumFinEquiv.symm) i =
            @clutchInl 0 0 L₀.presentation.marked L₁.presentation.marked (L₀.y j) := by
          refine (congrArg (Sum.elim (concatPresentation L₀.presentation L₁.presentation).marked.mark
            (concatAuxY L₀ L₁) ∘ finSumFinEquiv.symm) hi').trans ?_
          simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
            concatAuxY, Fin.addCases_left]
        rw [hL]
        have hidx : (⟨i.val, ha⟩ : Fin (2 + r₀)) = ⟨2 + j.val, by omega⟩ :=
          Fin.ext (by show i.val = 2 + (i.val - 2); omega)
        rw [hidx, addMarks_mark_add L₀ j]
      · rw [dif_neg h0, dif_neg h1, dif_neg ha, clutchCast_inr]
        let j : Fin r₁ := ⟨i.val - 2 - r₀, by omega⟩
        have hi' : i = Fin.natAdd 2 (Fin.natAdd r₀ j) :=
          Fin.ext (by show i.val = 2 + (r₀ + (i.val - 2 - r₀)); omega)
        have hR : (Sum.elim (concatPresentation L₀.presentation L₁.presentation).marked.mark
            (concatAuxY L₀ L₁) ∘ finSumFinEquiv.symm) i =
            @clutchInr 0 0 L₀.presentation.marked L₁.presentation.marked (L₁.y j) := by
          refine (congrArg (Sum.elim (concatPresentation L₀.presentation L₁.presentation).marked.mark
            (concatAuxY L₀ L₁) ∘ finSumFinEquiv.symm) hi').trans ?_
          simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
            concatAuxY, Fin.addCases_right]
        rw [hR]
        have hidx : (⟨i.val - r₀, by omega⟩ : Fin (2 + r₁)) = ⟨2 + j.val, by omega⟩ :=
          Fin.ext (by show i.val - r₀ = 2 + (i.val - 2 - r₀); omega)
        rw [hidx, addMarks_mark_add L₁ j]

private theorem concatAux_legal (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁) :
    legalMarks (concatPresentation L₀.presentation L₁.presentation).marked.curve.ν
      (Sum.elim (concatPresentation L₀.presentation L₁.presentation).marked.mark (concatAuxY L₀ L₁) ∘
        finSumFinEquiv.symm) := by
  have hleg := clutchMark_legal L₀.markedCurve.val L₁.markedCurve.val
  constructor
  · intro i j hij
    apply hleg.1
    apply (clutchCast L₀ L₁).injective
    rw [← concatAux_mark_eq L₀ L₁ i, ← concatAux_mark_eq L₀ L₁ j, hij]
  · intro i
    have h1 := hleg.2 i
    have hnu : ∀ y, (concatPresentation L₀.presentation L₁.presentation).marked.curve.ν y =
        (Sum.elim (concatPresentation L₀.presentation L₁.presentation).marked.mark (concatAuxY L₀ L₁) ∘
          finSumFinEquiv.symm) i ↔
        (clutchNodalCurve L₀.markedCurve.val L₁.markedCurve.val).ν y =
          clutchMark L₀.markedCurve.val L₁.markedCurve.val i := by
      intro y; rw [concatAux_mark_eq L₀ L₁ i]
      constructor
      · intro h; apply (clutchCast L₀ L₁).injective; exact h
      · intro h; exact congrArg (clutchCast L₀ L₁) h
    rintro ⟨a, b, hne, ha, hb⟩
    exact h1 ⟨a, b, hne, (hnu a).mp ha, (hnu b).mp hb⟩

def concatAuxIso_aux (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁) :
    MarkedCurve.Iso
      (DM.addMarks (concatPresentation L₀.presentation L₁.presentation).marked (r₀ + r₁)
        (concatAuxY L₀ L₁) (concatAux_legal L₀ L₁))
      (clutchCurve L₀.markedCurve.val L₁.markedCurve.val) where
  lift := Diffeomorph.refl 𝓘(ℂ, ℂ) _ ω
  hom := (clutchCast L₀ L₁).symm
  hom_ν := fun _ => rfl
  hom_mark := fun i => by
    show (clutchCast L₀ L₁).symm ((Sum.elim _ _ ∘ finSumFinEquiv.symm) i) = _
    rw [concatAux_mark_eq L₀ L₁ i, (clutchCast L₀ L₁).symm_apply_apply]; rfl

def concatAuxMarks (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁) :
    FloerAuxMarks (concatTree T₀ T₁) (r₀ + r₁) where
  positive := by have := L₀.positive; omega
  presentation := concatPresentation L₀.presentation L₁.presentation
  y := concatAuxY L₀ L₁
  legal := concatAux_legal L₀ L₁
  stable := by
    have hst := clutchCurve_isStable L₀.markedCurve.val L₁.markedCurve.val L₀.stable L₁.stable
    exact (DM.IsStable.congr_iff (DM.markedRelation 0 (2 + (r₀ + r₁)))
      (DM.markedIso_iff_nonemptyIso.mpr ⟨concatAuxIso_aux L₀ L₁⟩)).mpr hst

theorem concatAuxMarks_rigid (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁) :
    (concatAuxMarks L₀ L₁).Rigid :=
  genusZero_autGroup_subsingleton (concatAuxMarks L₀ L₁).markedCurve

theorem concatAuxMarks_point_embA (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁)
    (q : T₀.Preimage) :
    (concatAuxMarks L₀ L₁).point (embA T₀ T₁ q.1, q.2) =
      clutchLeft (L₀.point q, L₁.markedBase) := by
  let e := concatAuxIso_aux L₀ L₁
  refine Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + (r₀ + r₁))))
    ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, ?_⟩
  show e.hom ((concatPresentation L₀.presentation L₁.presentation).curve.symm
      ((concatTree T₀ T₁).curveMk (embA T₀ T₁ q.1, q.2))) =
    clutchInl L₀.markedCurve.val L₁.markedCurve.val (L₀.presentation.curve.symm (T₀.curveMk q))
  have h1 : (concatPresentation L₀.presentation L₁.presentation).curve.symm
      ((concatTree T₀ T₁).curveMk (embA T₀ T₁ q.1, q.2)) =
      Quotient.mk (@clutchSetoid 0 0 L₀.presentation.marked L₁.presentation.marked)
        (Sum.inl (L₀.presentation.normal.symm q)) := by
    show Quotient.mk _ ((concatNormal L₀.presentation L₁.presentation).symm (embA T₀ T₁ q.1, q.2)) = _
    rw [concatNormal_symm_embA]
  have h2 : L₀.presentation.curve.symm (T₀.curveMk q) =
      L₀.presentation.marked.curve.ν (L₀.presentation.normal.symm q) := by
    apply L₀.presentation.curve.injective
    rw [L₀.presentation.curve.apply_symm_apply, L₀.presentation.commute,
      L₀.presentation.normal.apply_symm_apply]
  rw [h1, h2]; erw [clutchInl_ν]; rfl

theorem concatAuxMarks_point_embB (L₀ : FloerAuxMarks T₀ r₀) (L₁ : FloerAuxMarks T₁ r₁)
    (q : T₁.Preimage) :
    (concatAuxMarks L₀ L₁).point (embB T₀ T₁ q.1, q.2) =
      clutchRight (L₀.markedBase, L₁.point q) := by
  let e := concatAuxIso_aux L₀ L₁
  refine Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + (r₀ + r₁))))
    ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, ?_⟩
  show e.hom ((concatPresentation L₀.presentation L₁.presentation).curve.symm
      ((concatTree T₀ T₁).curveMk (embB T₀ T₁ q.1, q.2))) =
    clutchInr L₀.markedCurve.val L₁.markedCurve.val (L₁.presentation.curve.symm (T₁.curveMk q))
  have h1 : (concatPresentation L₀.presentation L₁.presentation).curve.symm
      ((concatTree T₀ T₁).curveMk (embB T₀ T₁ q.1, q.2)) =
      Quotient.mk (@clutchSetoid 0 0 L₀.presentation.marked L₁.presentation.marked)
        (Sum.inr (L₁.presentation.normal.symm q)) := by
    show Quotient.mk _ ((concatNormal L₀.presentation L₁.presentation).symm (embB T₀ T₁ q.1, q.2)) = _
    rw [concatNormal_symm_embB]
  have h2 : L₁.presentation.curve.symm (T₁.curveMk q) =
      L₁.presentation.marked.curve.ν (L₁.presentation.normal.symm q) := by
    apply L₁.presentation.curve.injective
    rw [L₁.presentation.curve.apply_symm_apply, L₁.presentation.commute,
      L₁.presentation.normal.apply_symm_apply]
  rw [h1, h2]; erw [clutchInr_ν]; rfl

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.AuxMarksConcat
end
