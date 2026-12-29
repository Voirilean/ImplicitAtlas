import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepV2Split
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Path.Basic

/-!
# Auxiliary linear algebra for `XT3_FA2_HOFER_GLUE_INDEP_TUBE_KERS`

Three elementary linear-equivalence helpers between stabilized kernels and a
GL⁺ path existence statement obtained from the positive-determinant matrix path
of `FloerEndMap.Tube.Frame.Path.Basic`.
-/

noncomputable section

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Kers

/-- `operatorKernel` of the augmented continuous operator and the algebraic
`stabilizedKernel` have the same underlying elements. -/
noncomputable def augKerEquiv {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) :
    operatorKernel (augmented D L) ≃ₗ[ℝ] stabilizedKernel D L where
  toFun x := ⟨x.val, by
    change stabilizedValue D L x.val = 0
    rw [← augmented_apply]
    exact x.property⟩
  invFun x := ⟨x.val, by
    change augmented D L x.val = 0
    rw [augmented_apply]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem augKerEquiv_apply_val {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) (x : operatorKernel (augmented D L)) :
    (augKerEquiv D L x).val = x.val := rfl

@[simp] theorem augKerEquiv_symm_apply_val {W Y : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) (x : stabilizedKernel D L) :
    ((augKerEquiv D L).symm x).val = x.val := rfl

/-- Transport of a stabilized kernel along an equality of operators. -/
noncomputable def stabKernelOfEq {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {D₁ D₂ : W →L[ℝ] Y} (h : D₁ = D₂)
    (L : Aux n →ₗ[ℝ] Y) :
    stabilizedKernel D₁ L ≃ₗ[ℝ] stabilizedKernel D₂ L :=
  LinearEquiv.ofEq _ _ (by rw [h])

@[simp] theorem stabKernelOfEq_apply_val {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {D₁ D₂ : W →L[ℝ] Y} (h : D₁ = D₂)
    (L : Aux n →ₗ[ℝ] Y) (x : stabilizedKernel D₁ L) :
    (stabKernelOfEq h L x).val = x.val := by
  simp [stabKernelOfEq]

/-- Transport of a stabilized kernel through conjugation of an operator. -/
noncomputable def conjKerEquiv {W Y W' Y' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {n : ℕ}
    (D : W →L[ℝ] Y) (e : W ≃L[ℝ] W') (f : Y ≃L[ℝ] Y') (L : Aux n →ₗ[ℝ] Y) :
    stabilizedKernel D L ≃ₗ[ℝ] stabilizedKernel (conjugated D e f) (f.toLinearMap.comp L) where
  toFun x := ⟨(x.val.1, e x.val.2), by
    change f (L x.val.1) + f (D (e.symm (e x.val.2))) = 0
    rw [e.symm_apply_apply, ← map_add]
    have hx : L x.val.1 + D x.val.2 = 0 := by
      have h := x.property
      simp only [LinearMap.mem_ker, stabilizedValue, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply] at h
      exact h
    rw [hx, map_zero]⟩
  invFun x := ⟨(x.val.1, e.symm x.val.2), by
    change L x.val.1 + D (e.symm x.val.2) = 0
    apply f.injective
    rw [map_zero, map_add]
    have hx := x.property
    change f (L x.val.1) + f (D (e.symm x.val.2)) = 0 at hx
    exact hx⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val.1, e.symm (e x.val.2)) = x.val
    rw [e.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    change (x.val.1, e (e.symm x.val.2)) = x.val
    rw [e.apply_symm_apply]
  map_add' x y := by
    apply Subtype.ext
    change (x.val.1 + y.val.1, e (x.val.2 + y.val.2)) =
      (x.val.1 + y.val.1, e x.val.2 + e y.val.2)
    rw [map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (c • x.val.1, e (c • x.val.2)) = (c • x.val.1, c • e x.val.2)
    rw [map_smul]

@[simp] theorem conjKerEquiv_apply_val {W Y W' Y' : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {n : ℕ}
    (D : W →L[ℝ] Y) (e : W ≃L[ℝ] W') (f : Y ≃L[ℝ] Y') (L : Aux n →ₗ[ℝ] Y)
    (x : stabilizedKernel D L) :
    (conjKerEquiv D e f L x).val = (x.val.1, e x.val.2) := rfl

/-- Every positive-determinant automorphism of a finite-dimensional real vector space is
joined to the identity by a path of linear automorphisms, continuously in coordinates. -/
theorem exists_glPath {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S : V ≃ₗ[ℝ] V) (hS : 0 < LinearMap.det S.toLinearMap) :
    ∃ (ι : V ≃ₗ[ℝ] Aux (Module.finrank ℝ V)) (Φ : unitInterval → (V ≃ₗ[ℝ] V)),
      (∀ x, Φ 0 x = x) ∧ (∀ x, Φ 1 x = S x) ∧
      (∀ x, Continuous (fun t : unitInterval => ι (Φ t x))) := by
  classical
  haveI : Module.Free ℝ V := Module.Free.of_divisionRing ℝ V
  let d := Module.finrank ℝ V
  let b : Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let ι : V ≃ₗ[ℝ] Aux d := b.equivFun
  let Mlin : Aux d ≃ₗ[ℝ] Aux d := ι.symm.trans (S.trans ι)
  have hMlin_det : 0 < LinearMap.det Mlin.toLinearMap := by
    have hc := LinearMap.det_conj S.toLinearMap ι
    change 0 < LinearMap.det (ι.toLinearMap ∘ₗ S.toLinearMap ∘ₗ ι.symm.toLinearMap)
    rw [hc]
    exact hS
  let M : Aux d ≃L[ℝ] Aux d := Mlin.toContinuousLinearEquiv
  have hMdet : 0 < LinearMap.det M.toLinearEquiv.toLinearMap := by
    simpa [M] using hMlin_det
  obtain ⟨Q, hQsmooth, hQ0, hQ1, _hQdet⟩ := smoothPositivePath d M hMdet
  let Φ : unitInterval → (V ≃ₗ[ℝ] V) := fun t =>
    ι.trans ((Q (t : ℝ)).toLinearEquiv.trans ι.symm)
  refine ⟨ι, Φ, ?_, ?_, ?_⟩
  · intro x
    change ι.symm (Q (0 : ℝ) (ι x)) = x
    rw [hQ0 0 le_rfl]
    simp
  · intro x
    change ι.symm (Q (1 : ℝ) (ι x)) = S x
    rw [hQ1 1 le_rfl]
    change ι.symm (M.toLinearEquiv (ι x)) = S x
    have hM : M.toLinearEquiv = Mlin := by
      simp [M, LinearEquiv.toContinuousLinearEquiv]
    rw [hM]
    change ι.symm (ι (S (ι.symm (ι x)))) = S x
    simp
  · intro x
    have hfun : (fun t : unitInterval => ι (Φ t x)) =
        fun t : unitInterval => Q (t : ℝ) (ι x) := by
      funext t
      change ι (ι.symm (Q (t : ℝ) (ι x))) = Q (t : ℝ) (ι x)
      simp
    rw [hfun]
    have hcont : Continuous (fun t : unitInterval => ((t : ℝ), ι x)) :=
      continuous_subtype_val.prod_mk continuous_const
    exact hQsmooth.continuous.comp hcont

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Kers
