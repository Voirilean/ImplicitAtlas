import ImplicitAtlas.Specs.Full.GA.Labels

/-! Pardon, Convention 4.0.1 and Definition 4.2.6. Only the labels
removed at the right-hand end contribute to the weight. -/
noncomputable section
namespace ImplicitAtlas.Full.VA
variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι)
  (R : Type) [CommRing R] (h : GA.UnitsAt L R)

theorem gamma_card_product (I : Finset ι) :
    Nat.card (GA.Gamma L I) = ∏ i ∈ I, Fintype.card (L.Γ i) := by
  rw [Nat.card_eq_fintype_card]
  unfold GA.Gamma
  rw [Fintype.card_pi]
  exact (Finset.prod_subtype I (p := fun i => i ∈ I) (fun _ => Iff.rfl)
    (fun i => Fintype.card (L.Γ i))).symm

theorem gamma_card_sdiff {I J : Finset ι} (a : I ⊆ J) :
    Nat.card (GA.Gamma L (J \ I)) * Nat.card (GA.Gamma L I) =
      Nat.card (GA.Gamma L J) := by
  simp only [gamma_card_product]
  exact Finset.prod_sdiff a

theorem gamma_card_nested (I J K : Finset ι) (a : I ⊆ J) (b : J ⊆ K) :
    Nat.card (GA.Gamma L (K \ J)) * Nat.card (GA.Gamma L (J \ I)) =
      Nat.card (GA.Gamma L (K \ I)) := by
  have hs : J \ I ⊆ K \ I := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨b (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  have he : (K \ I) \ (J \ I) = K \ J := by
    ext i
    simp only [Finset.mem_sdiff]
    have ha : i ∈ I → i ∈ J := @a i
    tauto
  simpa only [he] using gamma_card_sdiff L hs

include h in
theorem gamma_card_unit (I : Finset ι) : IsUnit (Nat.card (GA.Gamma L I) : R) := by
  rw [gamma_card_product, Nat.cast_prod]
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i).mul ih

/-- The scalar in (4.2.9) and (4.2.10), with no field assumption. -/
def transitionWeight (J J' : Finset ι) : R :=
  ↑(gamma_card_unit L R h (J \ J')).unit⁻¹

theorem transitionWeight_spec (J J' : Finset ι) :
    transitionWeight L R h J J' * (Nat.card (GA.Gamma L (J \ J')) : R) = 1 :=
  (gamma_card_unit L R h (J \ J')).unit.inv_mul

theorem transitionWeight_unit (J J' : Finset ι) :
    IsUnit (transitionWeight L R h J J') :=
  ((gamma_card_unit L R h (J \ J')).unit⁻¹).isUnit

@[simp] theorem transitionWeight_self (J : Finset ι) :
    transitionWeight L R h J J = 1 := by
  simpa only [Finset.sdiff_self, gamma_card_product, Finset.prod_empty, Nat.cast_one, mul_one]
    using transitionWeight_spec L R h J J

theorem transitionWeight_comp (I J K : Finset ι) (a : I ⊆ J) (b : J ⊆ K) :
    transitionWeight L R h K J * transitionWeight L R h J I = transitionWeight L R h K I := by
  apply (gamma_card_unit L R h (K \ I)).mul_left_cancel
  rw [mul_comm _ (transitionWeight L R h K I), transitionWeight_spec,
    ← gamma_card_nested L I J K a b, Nat.cast_mul, mul_mul_mul_comm,
    mul_comm _ (transitionWeight L R h K J), mul_comm _ (transitionWeight L R h J I),
    transitionWeight_spec, transitionWeight_spec, one_mul]

end ImplicitAtlas.Full.VA
end
