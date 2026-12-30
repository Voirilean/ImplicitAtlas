import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-! Keep the original labels, the new labels, and the disposable labels in that order. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move

def castCurve {g n m : ℕ} (A : MarkedCurve g n) (h : n = m) : MarkedCurve g m where
  curve := A.curve
  mark := A.mark ∘ (finCongr h).symm
  legal := ⟨A.legal.1.comp (finCongr h).symm.injective,fun i => A.legal.2 ((finCongr h).symm i)⟩
  genus_eq := A.genus_eq

def count (n ℓ r : ℕ) : n+ℓ+r = n+r+ℓ := Nat.add_right_comm n ℓ r

def order (n ℓ r : ℕ) : Fin (n+ℓ) ⊕ Fin r ≃ Fin (n+ℓ+r) :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans <|
  (Equiv.sumAssoc _ _ _).trans <|
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans <|
  (Equiv.sumAssoc _ _ _).symm.trans <|
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans <|
  finSumFinEquiv.trans (finCongr (count n ℓ r)).symm

variable {n ℓ r : ℕ}
theorem retained (i : Fin n) :
    (finCongr (count n ℓ r)).symm (finSumFinEquiv (.inl (finSumFinEquiv (.inl i)))) =
      order n ℓ r (.inl (finSumFinEquiv (.inl i))) := by
  simp only [order,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply,Equiv.refl_apply]
  rfl

theorem disposable (i : Fin ℓ) :
    (finCongr (count n ℓ r)).symm (finSumFinEquiv (.inr i)) =
      order n ℓ r (.inl (finSumFinEquiv (.inr i))) := by
  simp only [order,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply,Equiv.refl_apply]
  rfl

theorem added (i : Fin r) :
    (finCongr (count n ℓ r)).symm (finSumFinEquiv (.inl (finSumFinEquiv (.inr i)))) =
      order n ℓ r (.inr i) := by
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
