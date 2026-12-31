import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Overlap

/-!
# Smoothness of `dualFrame` in a smooth frame family and global overlap pairing invariance
-/

noncomputable section
open Set Filter TopologicalSpace ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open scoped Topology Manifold ContDiff Classical Matrix

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section DualSmooth

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

private lemma contDiffAt_matrix_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : PlaneCoord → Matrix κ κ ℝ} {y : PlaneCoord}
    (hM : ∀ p q, ContDiffAt ℝ ∞ (fun x => M x p q) y) :
    ContDiffAt ℝ ∞ (fun x => (M x).det) y := by
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℝ) * ∏ i : κ, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul <|
    Finset.induction_on (s := (Finset.univ : Finset κ))
      (by simpa using contDiffAt_const (c := (1 : ℝ)))
      (fun a s ha ih => by
        have hmul : (fun x => ∏ i ∈ insert a s, M x (σ i) i) =
            fun x => M x (σ a) a * ∏ i ∈ s, M x (σ i) i := by
          funext x; exact Finset.prod_insert ha
        rw [hmul]; exact (hM (σ a) a).mul ih)

private lemma contDiffAt_matrix_adjugate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : PlaneCoord → Matrix κ κ ℝ} {y : PlaneCoord}
    (hM : ∀ p q, ContDiffAt ℝ ∞ (fun x => M x p q) y) (p q : κ) :
    ContDiffAt ℝ ∞ (fun x => (M x).adjugate p q) y := by
  have heq : (fun x => (M x).adjugate p q) =
      fun x => ((M x).updateRow q (Pi.single p (1 : ℝ))).det := by
    funext x; exact Matrix.adjugate_apply (M x) p q
  rw [heq]
  refine contDiffAt_matrix_det fun r s => ?_
  by_cases hr : r = q
  · subst hr
    have : (fun x => (M x).updateRow r (Pi.single p (1 : ℝ)) r s) =
        fun _ => (Pi.single p (1 : ℝ) : κ → ℝ) s := by
      funext x; simp [Matrix.updateRow_self]
    rw [this]; exact contDiffAt_const
  · have : (fun x => (M x).updateRow q (Pi.single p (1 : ℝ)) r s) = fun x => M x r s := by
      funext x; simp [Matrix.updateRow_ne hr]
    rw [this]; exact hM r s

omit [DecidableEq ι] in
/-- The inverse family `x ↦ (E x).symm v` of a smooth family of frames is `C^∞` on `Ω`. -/
lemma frame_symm_contDiffOn {Ω : Set PlaneCoord} (hΩ : IsOpen Ω)
    (E : PlaneCoord → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (hE : ∀ v, ContDiffOn ℝ ∞ (fun x => E x v) Ω) (v : ι → ℝ) :
    ContDiffOn ℝ ∞ (fun x => (E x).symm v) Ω := by
  let eC : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n × Bool → ℝ) :=
    { toFun := fun u p => if p.2 then (u p.1).im else (u p.1).re
      invFun := fun w j => ⟨w (j, false), w (j, true)⟩
      map_add' := fun u₁ u₂ => by ext ⟨j, b⟩; cases b <;> simp
      map_smul' := fun r u => by ext ⟨j, b⟩; cases b <;> simp
      left_inv := fun u => by ext j; simp
      right_inv := fun w => by ext ⟨j, b⟩; cases b <;> simp }
  intro y hy
  let Sy : (ι → ℝ) →L[ℝ] (Fin n × Bool → ℝ) :=
    (eC.toLinearMap.comp (E y).symm.toLinearMap).toContinuousLinearMap
  let M : PlaneCoord → Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
    fun x p q => Sy (E x (eC.symm (Pi.single q 1))) p
  have hM_mulVec : ∀ x u, M x *ᵥ eC u = Sy (E x u) := by
    intro x u
    have hu : eC u = ∑ q : Fin n × Bool, (eC u q) • (Pi.single q (1 : ℝ) : Fin n × Bool → ℝ) := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hu' : u = ∑ q : Fin n × Bool, (eC u q) • eC.symm (Pi.single q 1) := by
      apply eC.injective
      rw [map_sum]
      conv_lhs => rw [hu]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, LinearEquiv.apply_symm_apply]
    ext p
    conv_rhs => rw [hu', map_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, M]
    refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hM_cd : ∀ p q, ContDiffAt ℝ ∞ (fun x => M x p q) y := fun p q =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Bool => ℝ) p).comp Sy).contDiff.contDiffAt.comp
      y ((hE (eC.symm (Pi.single q 1))).contDiffAt (hΩ.mem_nhds hy))
  have hMy : M y = 1 := by
    ext p q
    have h1 := congrFun (hM_mulVec y (eC.symm (Pi.single q 1))) p
    simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sy,
      ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
    rw [h1, Matrix.one_apply]
  have hdet_cd : ContDiffAt ℝ ∞ (fun x => (M x).det) y := contDiffAt_matrix_det hM_cd
  have hdet_ne : (M y).det ≠ 0 := by rw [hMy, Matrix.det_one]; exact one_ne_zero
  have hinv_cd : ∀ p q, ContDiffAt ℝ ∞ (fun x => (M x)⁻¹ p q) y := fun p q => by
    have heq : (fun x => (M x)⁻¹ p q) = fun x => (M x).det⁻¹ * (M x).adjugate p q := by
      funext x
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [heq]
    exact (hdet_cd.inv hdet_ne).mul (contDiffAt_matrix_adjugate hM_cd p q)
  have hev : (fun x => (E x).symm v) =ᶠ[𝓝 y] fun x => eC.symm ((M x)⁻¹ *ᵥ Sy v) := by
    filter_upwards [hdet_cd.continuousAt.eventually (isOpen_ne.mem_nhds hdet_ne)] with x hx
    apply eC.injective
    rw [LinearEquiv.apply_symm_apply]
    have hmul : M x *ᵥ eC ((E x).symm v) = Sy v := by
      rw [hM_mulVec, LinearEquiv.apply_symm_apply]
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),
      Matrix.one_mulVec]
  have hrhs : ContDiffAt ℝ ∞ (fun x => eC.symm ((M x)⁻¹ *ᵥ Sy v)) y := by
    refine eC.symm.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp y ?_
    refine contDiffAt_pi.2 fun p => ?_
    show ContDiffAt ℝ ∞ (fun x => ∑ q, (M x)⁻¹ p q * Sy v q) y
    exact ContDiffAt.sum fun q _ => (hinv_cd p q).mul contDiffAt_const
  exact (hrhs.congr_of_eventuallyEq hev).contDiffWithinAt

/-- `x ↦ dualFrame (E x) (H x)` is `C^∞` on an open set `Ω` when `E` and `H` are `C^∞`. -/
lemma dualFrame_contDiffOn {Ω : Set PlaneCoord} (hΩ : IsOpen Ω)
    (E : PlaneCoord → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)))
    (hE : ∀ v, ContDiffOn ℝ ∞ (fun x => E x v) Ω)
    {H : PlaneCoord → Fin n → ℂ} (hH : ContDiffOn ℝ ∞ H Ω) :
    ContDiffOn ℝ ∞ (fun x => dualFrame (E x) (H x)) Ω := by
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => ∑ j : Fin n, (E x).symm (Pi.single i 1) j * H x j) Ω :=
    ContDiffOn.sum fun j _ =>
      (contDiffOn_pi.1 (frame_symm_contDiffOn hΩ E hE (Pi.single i 1)) j).mul
        (contDiffOn_pi.1 hH j)
  exact Complex.reCLM.contDiff.comp_contDiffOn h1

end DualSmooth

section OverlapGlobal

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

lemma dualFrame_pairing_overlap (hHol : HolomorphicCharts Γ B)
    (P₁ P₂ : SplitPatch B d τ) (g : DualSpace d)
    {y₁ : PlaneCoord} (hy₁ : y₁ ∈ P₁.coordOpen)
    (ho : y₁ ∈ B.S.overlap P₁.chartIdx P₂.chartIdx)
    (hy₂ : B.S.change P₁.chartIdx P₂.chartIdx y₁ ∈ P₂.coordOpen) (η : ι → ℝ) :
    |(fderiv ℝ (B.S.change P₁.chartIdx P₂.chartIdx) y₁).det| *
        ∑ i : ι, (B.F.trans P₁.chartIdx P₂.chartIdx ((B.S.chart P₁.chartIdx).symm y₁) *ᵥ η) i *
          dualFrame (P₂.coordFrame (B.S.change P₁.chartIdx P₂.chartIdx y₁))
            (localDensity P₂ g (B.S.change P₁.chartIdx P₂.chartIdx y₁)) i =
      ∑ i : ι, η i * dualFrame (P₁.coordFrame y₁) (localDensity P₁ g y₁) i := by
  let a₁ := P₁.chartIdx
  let a₂ := P₂.chartIdx
  let ch := B.S.change a₁ a₂
  let lhs : PlaneCoord → ℝ := fun x =>
    |(fderiv ℝ ch x).det| *
      ∑ i : ι, (B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) *ᵥ η) i *
        dualFrame (P₂.coordFrame (ch x)) (localDensity P₂ g (ch x)) i
  let rhs : PlaneCoord → ℝ := fun x =>
    ∑ i : ι, η i * dualFrame (P₁.coordFrame x) (localDensity P₁ g x) i
  have hch_cd : ContDiffAt ℝ 2 ch y₁ :=
    (B.smoothAtlas 2 a₁ a₂).contDiffAt ((B.hasOpenOverlaps a₁ a₂).mem_nhds ho)
  have hch_cont : ContinuousAt ch y₁ := hch_cd.continuousAt
  have hdet_cont : ContinuousAt (fun x => |(fderiv ℝ ch x).det|) y₁ := by
    have hfd_cont : ContinuousAt (fderiv ℝ ch) y₁ :=
      (hch_cd.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hdet_c : Continuous (fun L : PlaneCoord →L[ℝ] PlaneCoord => |L.det|) := by
      have : (fun L : PlaneCoord →L[ℝ] PlaneCoord => |L.det|) =
          fun L => |L (planeDir 0) 0 * L (planeDir 1) 1 - L (planeDir 1) 0 * L (planeDir 0) 1| := by
        funext L
        congr 1
        rw [ContinuousLinearMap.det,
          ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
        simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
          EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
        rfl
      rw [this]
      fun_prop
    exact hdet_c.continuousAt.comp hfd_cont
  have hF_cont : ContinuousAt (fun x => B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) *ᵥ η) y₁ := by
    have hM : ContinuousAt (fun x => fun i j => B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) i j) y₁ :=
      (B.F.contDiffOn_trans a₁ a₂).continuousOn.continuousAt ((B.hasOpenOverlaps a₁ a₂).mem_nhds ho)
    refine continuousAt_pi.2 fun i => ?_
    show ContinuousAt (fun x => ∑ j, B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) i j * η j) y₁
    have hterm : ∀ j, ContinuousAt (fun x => B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) i j * η j) y₁ :=
      fun j => (continuousAt_pi.1 (continuousAt_pi.1 hM i) j).mul continuousAt_const
    fun_prop
  have hd1_cont : ContinuousAt (fun x => dualFrame (P₁.coordFrame x) (localDensity P₁ g x)) y₁ :=
    (dualFrame_contDiffOn (P₁.isOpen_coordOpen hHol) P₁.coordFrame (P₁.coordFrame_contDiffOn hHol)
      (localDensity_contDiffOn hHol P₁ g)).continuousOn.continuousAt
      ((P₁.isOpen_coordOpen hHol).mem_nhds hy₁)
  have hd2_cont : ContinuousAt (fun x => dualFrame (P₂.coordFrame (ch x)) (localDensity P₂ g (ch x))) y₁ :=
    ((dualFrame_contDiffOn (P₂.isOpen_coordOpen hHol) P₂.coordFrame (P₂.coordFrame_contDiffOn hHol)
      (localDensity_contDiffOn hHol P₂ g)).continuousOn.continuousAt
      ((P₂.isOpen_coordOpen hHol).mem_nhds hy₂)).comp hch_cont
  have hlhs_cont : ContinuousAt lhs y₁ := by
    refine hdet_cont.mul ?_
    have hterm : ∀ i, ContinuousAt (fun x =>
        (B.F.trans a₁ a₂ ((B.S.chart a₁).symm x) *ᵥ η) i *
          dualFrame (P₂.coordFrame (ch x)) (localDensity P₂ g (ch x)) i) y₁ :=
      fun i => (continuousAt_pi.1 hF_cont i).mul (continuousAt_pi.1 hd2_cont i)
    fun_prop
  have hrhs_cont : ContinuousAt rhs y₁ := by
    have hterm : ∀ i, ContinuousAt (fun x =>
        η i * dualFrame (P₁.coordFrame x) (localDensity P₁ g x) i) y₁ :=
      fun i => continuousAt_const.mul (continuousAt_pi.1 hd1_cont i)
    fun_prop
  have hne2_ev : ∀ᶠ x in 𝓝[≠] y₁, ch x ≠ P₂.centerCoord := by
    by_cases hEq2 : ch y₁ = P₂.centerCoord
    · have ho_ev := (B.hasOpenOverlaps a₁ a₂).mem_nhds ho
      filter_upwards [nhdsWithin_le_nhds ho_ev, self_mem_nhdsWithin] with x hxo hxne hchx
      apply hxne
      have h1 : (B.S.chart a₁).symm x = (B.S.chart a₁).symm y₁ := by
        have hx2 := (B.S.chart a₂).left_inv hxo.2
        have hy2 := (B.S.chart a₂).left_inv ho.2
        change (B.S.chart a₂).symm (ch x) = (B.S.chart a₁).symm x at hx2
        change (B.S.chart a₂).symm (ch y₁) = (B.S.chart a₁).symm y₁ at hy2
        rw [← hx2, ← hy2, hchx, hEq2]
      have h2 := congrArg (B.S.chart a₁) h1
      rwa [(B.S.chart a₁).right_inv hxo.1, (B.S.chart a₁).right_inv ho.1] at h2
    · exact nhdsWithin_le_nhds (hch_cont.eventually (isOpen_ne.mem_nhds hEq2))
  have hne1_ev : ∀ᶠ x in 𝓝[≠] y₁, x ≠ P₁.centerCoord := by
    by_cases hEq1 : y₁ = P₁.centerCoord
    · subst hEq1; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hEq1)
  have hev : lhs =ᶠ[𝓝[≠] y₁] rhs := by
    have h1 : ∀ᶠ x in 𝓝[≠] y₁, x ∈ P₁.coordOpen :=
      nhdsWithin_le_nhds ((P₁.isOpen_coordOpen hHol).mem_nhds hy₁)
    have h2 : ∀ᶠ x in 𝓝[≠] y₁, x ∈ B.S.overlap a₁ a₂ :=
      nhdsWithin_le_nhds ((B.hasOpenOverlaps a₁ a₂).mem_nhds ho)
    have h3 : ∀ᶠ x in 𝓝[≠] y₁, ch x ∈ P₂.coordOpen :=
      nhdsWithin_le_nhds (hch_cont.eventually ((P₂.isOpen_coordOpen hHol).mem_nhds hy₂))
    filter_upwards [h1, h2, h3, hne1_ev, hne2_ev] with x hx1 hxo hx2 hne1 hne2
    exact pairing_eq_of_density_overlap P₁ P₂ hx1 hne1 hxo hx2 hne2
      (localDensity P₁ g x) (localDensity P₂ g (ch x))
      (localDensity_overlap hHol P₁ P₂ g hx1 hne1 hxo hx2 hne2) η
  exact tendsto_nhds_unique (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    ((hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

end OverlapGlobal

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
