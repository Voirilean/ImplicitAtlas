import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Stability
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-! Stability persists when marks move within their normalization components. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
variable {g n m : ℕ} (A : MarkedCurve g n)

theorem branch_free {z : A.curve.N} (i : Fin n) (h : A.curve.ν z = A.mark i) :
    z ∉ A.curve.branchPoints := by
  rintro ⟨w,hne,hw⟩
  exact A.legal.2 i ⟨z,w,hne,h,hw.symm.trans h⟩

theorem shadow (hg : stableRange g n) (hs : IsStable (markedRelation g n) A)
    (y : Fin m → A.curve.C) (hy : legalMarks A.curve.ν y) (ι : Fin n ↪ Fin m)
    (h : ∀ i z w, A.curve.ν z = A.mark i → A.curve.ν w = y (ι i) →
       ConnectedComponents.mk z = ConnectedComponents.mk w) :
    IsStable (markedRelation g m) ⟨A.curve,y,hy,A.genus_eq⟩ := by
  let B : MarkedCurve g m := ⟨A.curve,y,hy,A.genus_eq⟩
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding ι
  apply stableCriterion B (by unfold stableRange at *; omega)
  rintro K ⟨hK,hfin,hcard⟩
  apply noUnstableRational_of_isStable g n A hs K
  refine ⟨hK,specialOn_finite A K,le_trans ?_ hcard⟩
  let R : A.curve.N → A.curve.N → Prop := fun z w =>
    (z ∈ A.curve.branchPoints ∧ z = w) ∨ ∃ i, A.curve.ν z = A.mark i ∧ A.curve.ν w = y (ι i)
  have ex : ∀ z : specialOn A K, ∃ w : specialOn B K, R z.val w.val := by
    rintro ⟨z,hz,h'|⟨i,hi⟩⟩
    · exact ⟨⟨z,hz,Or.inl h'⟩,Or.inl ⟨h',rfl⟩⟩
    obtain ⟨w,hw⟩ := A.curve.ν_surjective (y (ι i))
    exact ⟨⟨w,(h i z w hi.symm hw).symm.trans hz,Or.inr ⟨ι i,hw.symm⟩⟩,Or.inr ⟨i,hi.symm,hw⟩⟩
  choose f hf using ex
  have hR : ∀ z w x, R z x → R w x → z = w := by
    rintro z w x (⟨hz,rfl⟩|⟨i,hi,hx⟩) (⟨hw,hw'⟩|⟨j,hj,hx'⟩)
    · exact hw'.symm
    · exact (branch_free B (ι j) hx' hz).elim
    · exact (branch_free B (ι i) hx (hw' ▸ hw)).elim
    have e := ι.injective (hy.1 (hx.symm.trans hx'))
    subst j
    by_contra hne
    exact A.legal.2 i ⟨z,w,hne,hi,hj⟩
  haveI := hfin.to_subtype
  apply Nat.card_le_card_of_injective f
  intro z w e
  exact Subtype.ext (hR _ _ _ (hf z) (by rw [e]; exact hf w))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
