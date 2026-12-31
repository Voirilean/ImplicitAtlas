import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Coords

noncomputable section
open scoped Manifold ContDiff Topology Classical Matrix
open Filter Set ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison

section Linear
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smooth_family [FiniteDimensional ℝ G] {f : E → F →L[ℝ] G} {x : E}
    (h : ∀ v, ContDiffAt ℝ 1 (fun y => f y v) x) : ContDiffAt ℝ 1 f x := by
  let b := Module.finBasis ℝ F
  let t (i : Fin (Module.finrank ℝ F)) : G →ₗ[ℝ] (F →L[ℝ] G) :=
    { toFun := fun v => (b.coord i).toContinuousLinearMap.smulRight v
      map_add' := by intro u v; ext; simp [smul_add]
      map_smul' := by intro a v; ext u; exact smul_comm _ a v }
  have e : f = fun y => ∑ i, t i (f y (b i)) := by
    funext y
    ext u
    rw [ContinuousLinearMap.sum_apply]
    change f y u = ∑ i, b.repr u i • f y (b i)
    simpa only [map_sum, map_smul] using (congrArg (f y) (b.sum_repr u)).symm
  rw [e]
  apply ContDiffAt.sum
  intro i _
  exact (t i).toContinuousLinearMap.contDiff.contDiffAt.comp x (h _)

theorem smooth_inv [FiniteDimensional ℝ G] {f : E → F ≃ₗ[ℝ] G} {x : E}
    (h : ∀ v, ContDiffAt ℝ 1 (fun y => f y v) x)
    {u : E → G} (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => (f y).symm (u y)) x := by
  let g := fun y => ((f y).toContinuousLinearEquiv : F →L[ℝ] G)
  have hg : ContDiffAt ℝ 1 g x := smooth_family h
  have hi := ((contDiffAt_map_inverse (f x).toContinuousLinearEquiv).comp x hg).clm_apply hu
  simpa only [Function.comp_def, g, ContinuousLinearMap.inverse_equiv] using hi
end Linear

variable {n : ℕ}

theorem cr_iff {g : PlaneCoord → Fin n → ℂ} {y : PlaneCoord}
    (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ g y (planeDir 0) + Complex.I • fderiv ℝ g y (planeDir 1) = 0 ↔
      DifferentiableAt ℂ (g ∘ xy) (zz y) := by
  have hd : HasFDerivAt (g ∘ xy) ((fderiv ℝ g y).comp xy) (zz y) := by
    have h := hg.hasFDerivAt
    exact HasFDerivAt.comp _ (by simpa only [xy_zz] using h :
      HasFDerivAt g (fderiv ℝ g y) (xy (zz y))) xy.hasFDerivAt
  constructor
  · intro he
    have hi : fderiv ℝ g y (planeDir 1) = Complex.I • fderiv ℝ g y (planeDir 0) := by
      have hz := congrArg (fun v : Fin n → ℂ => Complex.I • v) he
      simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero,
        ← sub_eq_add_neg, sub_eq_zero] at hz
      exact hz.symm
    let L : ℂ →L[ℂ] (Fin n → ℂ) :=
      (1 : ℂ →L[ℂ] ℂ).smulRight (fderiv ℝ g y (planeDir 0))
    have hl : (fderiv ℝ g y).comp xy = L.restrictScalars ℝ := by
      ext z j
      have ez : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        simp [Complex.real_smul]
      change fderiv ℝ g y (xy z) j = (z • fderiv ℝ g y (planeDir 0)) j
      conv_lhs => rw [ez, map_add, map_smul, map_smul, xy_one, xy_I, map_add,
        map_smul, map_smul, hi]
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc, ← add_mul, Complex.re_add_im]
    rw [hl] at hd
    have hf : HasFDerivAt (g ∘ xy) L (zz y) := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd ⊢
      exact hd
    exact hf.differentiableAt
  · intro hc
    have he := hd.unique (hc.hasFDerivAt.restrictScalars ℝ)
    have h0 := DFunLike.congr_fun he 1
    have h1 := DFunLike.congr_fun he Complex.I
    simp only [ContinuousLinearMap.comp_apply, xy_one, xy_I,
      ContinuousLinearMap.coe_restrictScalars'] at h0 h1
    rw [h0, h1]
    let L := fderiv ℂ (g ∘ xy) (zz y)
    change L 1 + Complex.I • L Complex.I = 0
    rw [← map_smul, smul_eq_mul, Complex.I_mul_I, map_neg, add_neg_cancel]

variable {X A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

theorem frame_cr (B : CompactNormalizedBundle X A ι) (a : A)
    (E : PlaneCoord → (Fin n → ℂ) →L[ℝ] (ι → ℝ))
    {y : PlaneCoord} (he : DifferentiableAt ℝ E y)
    (hinj : Function.Injective (E y))
    (hJ : ∀ v, E y (Complex.I • v) = B.J.J a y *ᵥ E y v)
    (hkill : ∀ v, (B.localOperator a).applySmooth (fun x => E x v) y = 0)
    {g : PlaneCoord → Fin n → ℂ} (hg : DifferentiableAt ℝ g y) :
    (B.localOperator a).applySmooth (fun x => E x (g x)) y = 0 ↔
      DifferentiableAt ℂ (g ∘ xy) (zz y) := by
  have e (v : PlaneCoord) : B.Γ.covariantDeriv a (fun x => E x (g x)) y v =
      E y (fderiv ℝ g y v) + B.Γ.covariantDeriv a (fun x => E x (g y)) y v := by
    unfold BundleConnection.covariantDeriv
    rw [(he.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv,
      (he.hasFDerivAt.clm_apply (hasFDerivAt_const (g y) y)).fderiv]
    simp [add_assoc]
  have h := hkill (g y)
  rw [B.localOperator_applySmooth, zeroOneProjection, smul_eq_zero] at h
  rw [← cr_iff hg, B.localOperator_applySmooth, zeroOneProjection, smul_eq_zero,
    or_iff_right (by norm_num : (1/2 : ℝ) ≠ 0), e, e, Matrix.mulVec_add, ← hJ,
    add_add_add_comm, h.resolve_left (by norm_num), add_zero, ← map_add]
  exact ⟨fun hh => hinj (hh.trans (map_zero _).symm), fun hh => by rw [hh, map_zero]⟩

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
