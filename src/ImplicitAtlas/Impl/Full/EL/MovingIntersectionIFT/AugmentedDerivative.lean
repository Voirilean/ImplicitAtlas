import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection

open scoped ContDiff

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT

/-- The derivative of the augmented zero equation is invertible at a transverse slice. -/
theorem augmentedHasFDerivAtEquiv
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℕ) (hr : 1 ≤ r) (F : W → PlaneCoord → Fin 2 → ℝ)
    (w : W) (z : PlaneCoord)
    (hF : ContDiffAt ℝ (r : ℕ) (fun t : W × PlaneCoord => F t.1 t.2) (w, z))
    (hsurj : Function.Surjective (fderiv ℝ (F w) z)) :
    ∃ e : (W × PlaneCoord) ≃L[ℝ] (W × (Fin 2 → ℝ)),
      HasFDerivAt (fun t : W × PlaneCoord => (t.1, F t.1 t.2))
        (e : (W × PlaneCoord) →L[ℝ] (W × (Fin 2 → ℝ))) (w, z) := by
  let Y := Fin 2 → ℝ
  let D : (W × PlaneCoord) →L[ℝ] Y :=
    fderiv ℝ (fun t : W × PlaneCoord => F t.1 t.2) (w, z)
  have hF1 : ContDiffAt ℝ 1 (fun t : W × PlaneCoord => F t.1 t.2) (w, z) :=
    hF.of_le (by exact_mod_cast hr)
  have hD : HasFDerivAt (fun t : W × PlaneCoord => F t.1 t.2) D (w, z) :=
    (hF1.differentiableAt (by simp)).hasFDerivAt
  let i₁ : W →L[ℝ] (W × PlaneCoord) := (ContinuousLinearMap.id ℝ W).prod 0
  let i₂ : PlaneCoord →L[ℝ] (W × PlaneCoord) := (0 : PlaneCoord →L[ℝ] W).prod
    (ContinuousLinearMap.id ℝ PlaneCoord)
  let A := D.comp i₁
  let B := D.comp i₂
  have hi₂ : HasFDerivAt (fun y : PlaneCoord => (w, y)) i₂ z :=
    (hasFDerivAt_const w z).prod (hasFDerivAt_id z)
  have hslice : HasFDerivAt (F w) B z := hD.comp z hi₂
  have hBsurj : Function.Surjective B := hslice.fderiv ▸ hsurj
  have hdim : Module.finrank ℝ PlaneCoord = Module.finrank ℝ Y := by
    simp [PlaneCoord, Y]
  have hBinj : Function.Injective B := by
    change Function.Injective B.toLinearMap
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2
    exact hBsurj
  let eB := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hBinj)
    (LinearMap.range_eq_top.mpr hBsurj)
  let L := (ContinuousLinearMap.fst ℝ W PlaneCoord).prod D
  let p := ContinuousLinearMap.fst ℝ W Y
  let q := ContinuousLinearMap.snd ℝ W Y
  let R := p.prod ((eB.symm : Y →L[ℝ] PlaneCoord).comp (q - A.comp p))
  have hblock (x : W) (y : PlaneCoord) : D (x, y) = A x + B y := by
    change D (x, y) = D (x, 0) + D (0, y)
    rw [← map_add]
    simp
  have hleft (t : W × PlaneCoord) : R (L t) = t := by
    rcases t with ⟨x, y⟩
    change (x, eB.symm (D (x, y) - A x)) = (x, y)
    rw [hblock, add_sub_cancel_left]
    exact Prod.ext rfl (eB.symm_apply_apply y)
  have hright (t : W × Y) : L (R t) = t := by
    rcases t with ⟨x, v⟩
    change (x, D (x, eB.symm (v - A x))) = (x, v)
    rw [hblock]
    change (x, A x + eB (eB.symm (v - A x))) = (x, v)
    rw [eB.apply_symm_apply]
    have hv : A x + (v - A x) = v := by
      rw [add_comm (A x), sub_add_cancel]
    rw [hv]
  let e : (W × PlaneCoord) ≃L[ℝ] (W × Y) :=
    { L with
      invFun := R
      left_inv := hleft
      right_inv := hright
      continuous_toFun := L.continuous
      continuous_invFun := R.continuous }
  exact ⟨e, (ContinuousLinearMap.fst ℝ W PlaneCoord).hasFDerivAt.prod hD⟩

end ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT
