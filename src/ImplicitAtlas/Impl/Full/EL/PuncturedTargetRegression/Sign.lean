import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Basic

/-!
# Regression: the Koszul sign of `FloerGluingFormula` under stabilization

`Formula` is the body of `FloerGluingFormula` for bare operators, with the sign as a parameter.
All operators are `0 : PUnit → PUnit`; the stabilizations have no auxiliary piece (`n = 0`)
resp. one zero column on each side (`n₁ = n₂ = 1`).  The sign `(-1) ^ ((dim K₁ + n₁) * n₂)`
of `FloerGluingFormula` gives the same isomorphism for both (`pair_sign_consistent`), while
`(-1) ^ (n₁ * dim K₂)` does not (`written_sign_inconsistent`).
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
open scoped TensorProduct
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

namespace ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Sign

abbrev D : PUnit.{1} →L[ℝ] PUnit.{1} := 0

theorem hD : fredholmCondition D := by
  refine ⟨?_, inferInstance, inferInstance⟩
  show IsClosed (Set.range D)
  rw [show Set.range D = Set.univ from
    Set.eq_univ_of_forall fun x => ⟨0, Subsingleton.elim _ _⟩]
  exact isClosed_univ

abbrev L (n : ℕ) : Aux n →ₗ[ℝ] PUnit.{1} := 0

theorem hs (n : ℕ) : Function.Surjective (stabilizedValue D (L n)) :=
  fun _ => ⟨0, Subsingleton.elim _ _⟩

def kerIso (n : ℕ) : Aux n ≃ₗ[ℝ] stabilizedKernel D (L n) where
  toFun a := ⟨(a, 0), Subsingleton.elim _ _⟩
  invFun k := k.val.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))

def eAux (n₁ n₂ : ℕ) : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

def κ (n₁ n₂ : ℕ) : (stabilizedKernel D (L n₁) × stabilizedKernel D (L n₂)) ≃ₗ[ℝ]
    stabilizedKernel D (L (n₁ + n₂)) :=
  (LinearEquiv.prod (kerIso n₁).symm (kerIso n₂).symm).trans ((eAux n₁ n₂).trans (kerIso (n₁ + n₂)))

/-- The body of `FloerGluingFormula` for bare operators, with the sign as a parameter. -/
def Formula (n₁ n₂ : ℕ) (ε : ℝ)
    (Φ : (fredholmOrientation D ⊗[ℤ] fredholmOrientation D) ≃ₗ[ℤ] fredholmOrientation D) : Prop :=
  ∀ (k₁ : DetFrame.Frame (stabilizedKernel D (L n₁))) (f₁ : DetFrame.Frame (Aux n₁))
    (k₂ : DetFrame.Frame (stabilizedKernel D (L n₂))) (f₂ : DetFrame.Frame (Aux n₂))
    (x₁ x₂ : fredholmOrientation D),
    (Φ (x₁ ⊗ₜ[ℤ] x₂)).val ((stabilizationScalar D hD (L (n₁ + n₂)) (hs _)
        (joinedFrame (κ n₁ n₂) k₁ k₂) (joinedFrame (eAux n₁ n₂) f₁ f₂)).symm 1 : determinantModel D)
      = ε * ((x₁.val ((stabilizationScalar D hD (L n₁) (hs n₁) k₁ f₁).symm 1 :
            determinantModel D) : ℝ)
          * (x₂.val ((stabilizationScalar D hD (L n₂) (hs n₂) k₂ f₂).symm 1 :
            determinantModel D) : ℝ))

instance : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
instance : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2

theorem finrank_ker : Module.finrank ℝ (operatorKernel D) = 0 :=
  Module.finrank_zero_of_subsingleton

instance : Subsingleton (operatorCokernel D) :=
  Function.Surjective.subsingleton (Submodule.mkQ_surjective (LinearMap.range D.toLinearMap))

theorem finrank_coker : Module.finrank ℝ (operatorCokernel D) = 0 :=
  Module.finrank_zero_of_subsingleton

abbrev a₀ : DetFrame.Frame (operatorKernel D) := Module.finBasis ℝ _
abbrev c₀ : DetFrame.Frame (operatorCokernel D) := Module.finBasis ℝ _

/-- On the lifted frame the stabilization scalar is the unstabilized coordinate. -/
theorem scalar_lift (n : ℕ) (f : DetFrame.Frame (Aux n)) (x : determinantModel D) :
    stabilizationScalar D hD (L n) (hs n) (DetFrame.push f (kerIso n)) f x =
      DetFrame.coord a₀ c₀ x := by
  have hA := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.stabilizationAnalysis).2
    D (L n) hD (hs n)
  have honto := hA.2.2.2.2.2.1
  have hsurj : Function.Surjective D := fun _ => ⟨0, Subsingleton.elim _ _⟩
  let s : {s : Aux n →ₗ[ℝ] stabilizedKernel D (L n) //
      (stabilizationProjection D (L n)).comp s = LinearMap.id} :=
    ⟨(kerIso n).toLinearMap, rfl⟩
  have h := (honto hsurj).2.2 a₀ f c₀ s x
  have hfr : DetFrame.push f (kerIso n) =
      DetFrame.append f a₀ (DetFrame.split _ _ (stabilizationInclusion_injective D (L n))
        (stabilization_exact_kernel D (L n)) s) := by
    refine Basis.eq_of_apply_eq fun i => ?_
    have hi : (i : ℕ) < Module.finrank ℝ (Aux n) := by
      have := (kerIso n).finrank_eq
      omega
    have hr : (finSumFinEquiv.symm (Fin.cast (show Module.finrank ℝ (stabilizedKernel D (L n)) =
        Module.finrank ℝ (Aux n) + Module.finrank ℝ (operatorKernel D) by
          rw [finrank_ker, ← (kerIso n).finrank_eq]; rfl) i)) = Sum.inl ⟨i, hi⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    unfold DetFrame.append DetFrame.push
    rw [Basis.reindex_apply, Basis.reindex_apply, Basis.map_apply, Basis.map_apply]
    have h1 : (finCongr (kerIso n).finrank_eq).symm i = ⟨i, hi⟩ := rfl
    rw [h1]
    erw [hr]
    rw [Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    change kerIso n (f ⟨i, hi⟩) =
      s.val (f ⟨i, hi⟩) + stabilizationInclusion D (L n) 0
    rw [map_zero, add_zero]
    rfl
  show DetFrame.coord (DetFrame.push f (kerIso n)) f
    (stabilizationChart D (L n) hD (hs n) x) = _
  rw [hfr]
  exact h

theorem push_apply {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] B) (i : Fin (Module.finrank ℝ B))
    (j : Fin (Module.finrank ℝ A)) (h : (j : ℕ) = i) : DetFrame.push a u i = u (a j) := by
  unfold DetFrame.push
  rw [Basis.reindex_apply, Basis.map_apply]
  congr 2
  exact Fin.ext h.symm

theorem joinedFrame_apply {A B C : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] (e : (A × B) ≃ₗ[ℝ] C) (a : DetFrame.Frame A)
    (b : DetFrame.Frame B) (s : Fin (Module.finrank ℝ A) ⊕ Fin (Module.finrank ℝ B))
    (i : Fin (Module.finrank ℝ C)) (h : (i : ℕ) = finSumFinEquiv s) :
    joinedFrame e a b i = e ((a.prod b) s) := by
  have key : ∀ h' : Module.finrank ℝ A + Module.finrank ℝ B = Module.finrank ℝ C,
      (finSumFinEquiv.trans (finCongr h')).symm i = s := by
    intro h'
    rw [Equiv.symm_apply_eq]
    exact Fin.ext h
  unfold joinedFrame
  rw [Basis.reindex_apply, key, Basis.map_apply]

theorem κ_apply (n₁ n₂ : ℕ) (x : stabilizedKernel D (L n₁)) (y : stabilizedKernel D (L n₂)) :
    κ n₁ n₂ (x, y) =
      kerIso (n₁ + n₂) (eAux n₁ n₂ ((kerIso n₁).symm x, (kerIso n₂).symm y)) := rfl

theorem joined_push (n₁ n₂ : ℕ) (f₁ : DetFrame.Frame (Aux n₁)) (f₂ : DetFrame.Frame (Aux n₂)) :
    joinedFrame (κ n₁ n₂) (DetFrame.push f₁ (kerIso n₁)) (DetFrame.push f₂ (kerIso n₂)) =
      DetFrame.push (joinedFrame (eAux n₁ n₂) f₁ f₂) (kerIso (n₁ + n₂)) := by
  have e1 := (kerIso n₁).finrank_eq
  have e2 := (kerIso n₂).finrank_eq
  have e3 := (kerIso (n₁ + n₂)).finrank_eq
  have e12 : Module.finrank ℝ (Aux (n₁ + n₂)) =
      Module.finrank ℝ (Aux n₁) + Module.finrank ℝ (Aux n₂) := by
    simp [Module.finrank_fin_fun]
  refine Basis.eq_of_apply_eq fun i => ?_
  have hi : (i : ℕ) < Module.finrank ℝ (stabilizedKernel D (L n₁)) +
      Module.finrank ℝ (stabilizedKernel D (L n₂)) := by
    have := i.isLt
    omega
  obtain ⟨s, hsv⟩ : ∃ s : Fin (Module.finrank ℝ (stabilizedKernel D (L n₁))) ⊕
      Fin (Module.finrank ℝ (stabilizedKernel D (L n₂))), (i : ℕ) = finSumFinEquiv s :=
    ⟨finSumFinEquiv.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply]⟩
  have hj : (i : ℕ) < Module.finrank ℝ (Aux (n₁ + n₂)) := by
    have := i.isLt
    omega
  rw [joinedFrame_apply _ _ _ s i hsv,
    push_apply (joinedFrame (eAux n₁ n₂) f₁ f₂) (kerIso (n₁ + n₂)) i ⟨i, hj⟩ rfl,
    joinedFrame_apply (eAux n₁ n₂) f₁ f₂ (Sum.map (finCongr e1.symm) (finCongr e2.symm) s) ⟨i, hj⟩
      (by
        show (i : ℕ) = _
        rw [hsv]
        cases s <;> simp [e1])]
  cases s with
  | inl j =>
    rw [Basis.prod_apply, Basis.prod_apply]
    simp only [Sum.map_inl, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
    rw [κ_apply, map_zero, push_apply f₁ (kerIso n₁) j (finCongr e1.symm j) rfl,
      LinearEquiv.symm_apply_apply]
  | inr j =>
    rw [Basis.prod_apply, Basis.prod_apply]
    simp only [Sum.map_inr, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    rw [κ_apply, map_zero, push_apply f₂ (kerIso n₂) j (finCongr e2.symm j) rfl,
      LinearEquiv.symm_apply_apply]

/-- The element of `det D` with unstabilized coordinate `1`. -/
def ω₀ : determinantModel D := (DetFrame.coord a₀ c₀).symm 1

theorem scalar_lift_symm (n : ℕ) (f : DetFrame.Frame (Aux n)) :
    ((stabilizationScalar D hD (L n) (hs n) (DetFrame.push f (kerIso n)) f).symm 1 :
      determinantModel D) = ω₀ := by
  have h : stabilizationScalar D hD (L n) (hs n) (DetFrame.push f (kerIso n)) f =
      DetFrame.coord a₀ c₀ := LinearEquiv.ext (scalar_lift n f)
  rw [h]
  rfl

theorem value (n₁ n₂ : ℕ) (ε : ℝ)
    (Φ : (fredholmOrientation D ⊗[ℤ] fredholmOrientation D) ≃ₗ[ℤ] fredholmOrientation D)
    (h : Formula n₁ n₂ ε Φ) (x₁ x₂ : fredholmOrientation D) :
    (((Φ (x₁ ⊗ₜ[ℤ] x₂)).val ω₀ : ℤ) : ℝ) = ε * ((x₁.val ω₀ : ℝ) * (x₂.val ω₀ : ℝ)) := by
  have := h (DetFrame.push (Module.finBasis ℝ (Aux n₁)) (kerIso n₁)) (Module.finBasis ℝ (Aux n₁))
    (DetFrame.push (Module.finBasis ℝ (Aux n₂)) (kerIso n₂)) (Module.finBasis ℝ (Aux n₂)) x₁ x₂
  rw [joined_push, scalar_lift_symm, scalar_lift_symm, scalar_lift_symm] at this
  exact this

/-- A generator of the orientation line: the sign of the coordinate. -/
def gen : fredholmOrientation D :=
  ⟨fun v => if 0 < DetFrame.coord a₀ c₀ v then 1
      else if DetFrame.coord a₀ c₀ v < 0 then -1 else 0, by
    constructor
    · intro v r hr
      simp only [map_smul, smul_eq_mul, mul_pos_iff_of_pos_left hr, mul_neg_iff,
        hr, not_lt_of_gt hr, true_and, false_and, or_false]
    · intro v
      simp only [map_neg, neg_pos, neg_lt_zero]
      rcases lt_trichotomy (DetFrame.coord a₀ c₀ v) 0 with h | h | h
      · simp [h, not_lt_of_gt h]
      · simp [h]
      · simp [h, not_lt_of_gt h]⟩

theorem gen_val : gen.val ω₀ = 1 := by
  show (if 0 < DetFrame.coord a₀ c₀ ω₀ then (1 : ℤ)
    else if DetFrame.coord a₀ c₀ ω₀ < 0 then -1 else 0) = 1
  simp [ω₀]

theorem finrank_one (n : ℕ) : Module.finrank ℝ (stabilizedKernel D (L n)) = n := by
  rw [← (kerIso n).finrank_eq, Module.finrank_fin_fun]

/-- The sign `(-1) ^ (n₁ * dim K₂)` is stabilization dependent: the isomorphisms determined by
the trivial stabilization and by one zero column on each side are different. -/
theorem written_sign_inconsistent
    (Φ₀ Φ₁ : (fredholmOrientation D ⊗[ℤ] fredholmOrientation D) ≃ₗ[ℤ] fredholmOrientation D)
    (h0 : Formula 0 0 ((-1 : ℝ) ^ (0 * Module.finrank ℝ (stabilizedKernel D (L 0)))) Φ₀)
    (h1 : Formula 1 1 ((-1 : ℝ) ^ (1 * Module.finrank ℝ (stabilizedKernel D (L 1)))) Φ₁) :
    Φ₀ ≠ Φ₁ := by
  intro h
  have v0 := value 0 0 _ Φ₀ h0 gen gen
  have v1 := value 1 1 _ Φ₁ h1 gen gen
  rw [gen_val, finrank_one] at v0 v1
  rw [h] at v0
  rw [v0] at v1
  norm_num at v1

/-- With the sign of `DetFrame.pair`, `(-1) ^ ((dim K₁ + n₁) * n₂)`, the two agree on
generators. -/
theorem pair_sign_consistent
    (Φ₀ Φ₁ : (fredholmOrientation D ⊗[ℤ] fredholmOrientation D) ≃ₗ[ℤ] fredholmOrientation D)
    (h0 : Formula 0 0 ((-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D (L 0)) + 0) * 0)) Φ₀)
    (h1 : Formula 1 1 ((-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D (L 1)) + 1) * 1)) Φ₁)
    (x₁ x₂ : fredholmOrientation D) :
    (Φ₀ (x₁ ⊗ₜ[ℤ] x₂)).val ω₀ = (Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).val ω₀ := by
  have v0 := value 0 0 _ Φ₀ h0 x₁ x₂
  have v1 := value 1 1 _ Φ₁ h1 x₁ x₂
  rw [finrank_one] at v0 v1
  have e : (((Φ₀ (x₁ ⊗ₜ[ℤ] x₂)).val ω₀ : ℤ) : ℝ) = ((Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).val ω₀ : ℤ) := by
    rw [v0, v1]
    norm_num
  exact_mod_cast e

end ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Sign
end
