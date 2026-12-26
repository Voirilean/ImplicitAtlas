import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Sections
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Basic

/-!
# Bounded Banach realizations of the weighted cylindrical operator

The weighted source and target are realized by the separation quotients of the spaces of
representatives.  The weak image of a section is unique almost everywhere, hence depends linearly
on the section up to elements of norm zero, and it is bounded; therefore it descends to a bounded
linear operator between the realizations.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm

open ImplicitAtlas.Full.EL MeasureTheory Filter Set
open ImplicitAtlas.Full.EL.PuncturedCoreRegression
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (test_fderiv region_affine)
open scoped ENNReal Topology

namespace Bounded

variable {ι : Type} [Fintype ι]

/-! ### The weak equation -/

theorem smoothElliptic_mono {P : ChartFirstOrder ι} {U V : Set PlaneCoord}
    (h : P.SmoothEllipticOn U) (hVU : V ⊆ U) : P.SmoothEllipticOn V :=
  ⟨fun d i j m => (h.1 d i j m).mono hVU, fun i j m => (h.2.1 i j m).mono hVU,
    fun x hx => h.2.2 x (hVU hx)⟩

theorem test_mul {U : Set PlaneCoord} (hU : IsOpen U) {a φ : PlaneCoord → ℝ}
    (ha : IsChartClassicallySmooth U a) (hφ : IsChartTestFunction U φ) :
    IsChartTestFunction U (fun y => a y * φ y) := by
  refine ⟨fun m => ?_, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact ((ha m).contDiffAt (hU.mem_nhds (hφ.2.2 hx))).mul (hφ.1 m).contDiffAt
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_nmem_tsupport hy, mul_zero]

theorem locInt_apply {U : Set PlaneCoord} (hU : IsOpen U) {u : PlaneCoord → ι → ℝ}
    (hu : LocallyIntegrableOn u U volume) (a : ι) :
    LocallyIntegrableOn (fun x => u x a) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hu ⊢
  intro K hKU hK
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).integrable_comp (hu K hKU hK)

theorem adjointTest_apply (P : ChartFirstOrder ι) [DecidableEq ι] (b a : ι) (φ : PlaneCoord → ℝ)
    (x : PlaneCoord) :
    P.adjointTest b φ x a = P.B x b a * φ x -
      ∑ d : Fin 2, fderiv ℝ (fun y => P.A y d b a * φ y) x (planeDir d) := by
  unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem adjoint_integrable (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hP : P.SmoothEllipticOn U) {u : PlaneCoord → ι → ℝ} (hu : LocallyIntegrableOn u U volume)
    (b : ι) {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) :
    IntegrableOn (fun x => ∑ a, u x a * P.adjointTest b φ x a) U volume := by
  classical
  refine integrable_finset_sum _ fun a _ => ?_
  have hua := locInt_apply hU hu a
  have h1 := (test_mul hU (hP.2.1 b a) hφ).integrableOn_mul hU hua
  have h2 : IntegrableOn (fun x => ∑ d : Fin 2,
      u x a * fderiv ℝ (fun y => P.A y d b a * φ y) x (planeDir d)) U volume :=
    integrable_finset_sum _ fun d _ =>
      (test_fderiv (test_mul hU (hP.1 d b a) hφ) (planeDir d)).integrableOn_mul hU hua
  have e : (fun x => u x a * P.adjointTest b φ x a) = fun x =>
      u x a * (P.B x b a * φ x) - ∑ d : Fin 2,
        u x a * fderiv ℝ (fun y => P.A y d b a * φ y) x (planeDir d) := by
    funext x
    rw [adjointTest_apply, mul_sub, Finset.mul_sum]
  rw [e]
  exact h1.sub h2

theorem weakEquation_add (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hP : P.SmoothEllipticOn U) {u u' η η' : PlaneCoord → ι → ℝ} (h : P.WeakEquation U u η)
    (h' : P.WeakEquation U u' η') : P.WeakEquation U (u + u') (η + η') := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun b φ hφ => ?_⟩
  have h0 := h.2.2 b φ hφ
  have h0' := h'.2.2 b φ hφ
  unfold ChartFirstOrder.defect nodeDefectPairing at h0 h0' ⊢
  have i1 := adjoint_integrable P hU hP h.1 b hφ
  have i2 := adjoint_integrable P hU hP h'.1 b hφ
  have j1 := hφ.integrableOn_mul hU (locInt_apply hU h.2.1 b)
  have j2 := hφ.integrableOn_mul hU (locInt_apply hU h'.2.1 b)
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [integral_add i1 i2, integral_add j1 j2]
  linarith

theorem weakEquation_smul (P : ChartFirstOrder ι) {U : Set PlaneCoord} (c : ℝ)
    {u η : PlaneCoord → ι → ℝ} (h : P.WeakEquation U u η) :
    P.WeakEquation U (c • u) (c • η) := by
  have hsm : ∀ f : PlaneCoord → ι → ℝ, LocallyIntegrableOn f U volume →
      LocallyIntegrableOn (c • f) U volume := by
    intro f hf x hx
    obtain ⟨t, ht, hi⟩ := hf x hx
    exact ⟨t, ht, hi.smul c⟩
  refine ⟨hsm _ h.1, hsm _ h.2.1, fun b φ hφ => ?_⟩
  have h0 := h.2.2 b φ hφ
  unfold ChartFirstOrder.defect nodeDefectPairing at h0 ⊢
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [integral_mul_left, integral_mul_left, ← mul_sub, h0, mul_zero]

theorem weakEquation_congr (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    {u u' η η' : PlaneCoord → ι → ℝ} (h : P.WeakEquation U u η)
    (hu : u =ᵐ[volume.restrict U] u') (hη : η =ᵐ[volume.restrict U] η') :
    P.WeakEquation U u' η' := by
  have congr : ∀ f g : PlaneCoord → ι → ℝ, LocallyIntegrableOn f U volume →
      f =ᵐ[volume.restrict U] g → LocallyIntegrableOn g U volume := by
    intro f g hf hfg
    rw [locallyIntegrableOn_iff hU.isLocallyClosed] at hf ⊢
    intro K hKU hK
    exact (hf K hKU hK).congr_fun_ae (ae_restrict_of_ae_restrict_of_subset hKU hfg)
  refine ⟨congr _ _ h.1 hu, congr _ _ h.2.1 hη, fun b φ hφ => ?_⟩
  rw [← h.2.2 b φ hφ]
  unfold ChartFirstOrder.defect nodeDefectPairing
  congr 1
  · exact integral_congr_ae (hu.mono fun x hx => by simp only [hx])
  · exact integral_congr_ae (hη.mono fun x hx => by simp only [hx])

theorem weakEquation_unique (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    {u η η' : PlaneCoord → ι → ℝ} (h : P.WeakEquation U u η) (h' : P.WeakEquation U u η') :
    η =ᵐ[volume.restrict U] η' := by
  have hb : ∀ b, ∀ᵐ x ∂volume.restrict U, η x b - η' x b = 0 := by
    intro b
    have l1 := locInt_apply hU h.2.1 b
    have l2 := locInt_apply hU h'.2.1 b
    have h0 : ∀ᵐ x ∂volume, x ∈ U → η x b - η' x b = 0 := by
      refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (l1.sub l2) fun φ hφ hc hs => ?_
      have ht : IsChartTestFunction U φ := ⟨fun m => hφ.of_le (by exact_mod_cast le_top), hc, hs⟩
      have e1 := h.2.2 b φ ht
      have e2 := h'.2.2 b φ ht
      unfold ChartFirstOrder.defect nodeDefectPairing at e1 e2
      have j1 := ht.integrableOn_mul hU l1
      have j2 := ht.integrableOn_mul hU l2
      have hz : ∫ x in U, (η x b * φ x - η' x b * φ x) = 0 := by
        rw [integral_sub j1 j2]
        linarith
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
        rw [image_eq_zero_of_nmem_tsupport fun hm => hx (hs hm), zero_smul], ← hz]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    exact (ae_restrict_iff' hU.measurableSet).2 h0
  filter_upwards [ae_all_iff.2 hb] with x hx
  exact funext fun b => sub_eq_zero.1 (hx b)

/-! ### Weak images -/

variable [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
  (hD : D.Admissible k δb δm)

theorem strip_subset_extStrip (e : D.E) :
    (D.endData e).region.strip ⊆ (D.endData e).extStrip := by
  obtain ⟨σ, -, -, h2, h3, -⟩ := region_affine (D.endData e).direction (D.endData e).start
  intro y hy
  have h : y ∈ {y : PlaneCoord | 0 < σ * (y 1 - (D.endData e).start)} := h2 ▸ hy
  show y ∈ ((D.endData e).direction.region
    ((D.endData e).direction.extend (D.endData e).start)).strip
  rw [h3]
  exact lt_trans (by norm_num : (-1 : ℝ) < 0) h

include hD in
theorem core_smooth (a : D.A) : (D.op a).SmoothEllipticOn (D.puncturedTarget a) :=
  smoothElliptic_mono (hD.core_elliptic a) fun _ hy => hy.1

include hD in
theorem end_smooth (e : D.E) :
    (D.endData e).op.SmoothEllipticOn (D.endData e).region.strip :=
  smoothElliptic_mono (hD.ends e).elliptic (strip_subset_extStrip e)

include hD in
theorem weakImage_add {s t : SrcTuple D} {η θ : TgtTuple D} (h : IsWeakImage D δb δm s η)
    (h' : IsWeakImage D δb δm t θ) : IsWeakImage D δb δm (s + t) (η + θ) := by
  refine ⟨fun a => weakEquation_add _ (hD.isOpen_puncturedTarget a) (core_smooth hD a)
    (h.1 a) (h'.1 a), fun e => ?_⟩
  have e1 : srcEndExpr D δb δm (s + t) e =
      srcEndExpr D δb δm s e + srcEndExpr D δb δm t e := funext (srcEndExpr_add s t e)
  rw [e1]
  exact weakEquation_add _ (D.endData e).region.isOpen_strip (end_smooth hD e) (h.2 e) (h'.2 e)

theorem weakImage_smul (c : ℝ) {s : SrcTuple D} {η : TgtTuple D}
    (h : IsWeakImage D δb δm s η) : IsWeakImage D δb δm (c • s) (c • η) := by
  refine ⟨fun a => weakEquation_smul _ c (h.1 a), fun e => ?_⟩
  have e1 : srcEndExpr D δb δm (c • s) e = c • srcEndExpr D δb δm s e :=
    funext (srcEndExpr_smul c s e)
  rw [e1]
  exact weakEquation_smul _ c (h.2 e)

theorem endNorm_congr_ae {r : CylinderRegion} {m : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict r.strip] g) : endSobolevNorm r m f = endSobolevNorm r m g := by
  have e : ∀ G, HasEndWeakJet r m f G ↔ HasEndWeakJet r m g G := by
    intro G
    unfold HasEndWeakJet
    refine forall₂_congr fun ab _ => ?_
    unfold chartWeakDerivMulti
    exact and_congr (chartWeakDerivWord_congr r.strip _ h _) Iff.rfl
  unfold endSobolevNorm
  congr 2
  exact iInf_congr fun G => iInf_congr_Prop (e G) fun _ => rfl

include hD in
/-- A target element vanishing on the punctured chart targets and on the end strips has norm
zero. -/
theorem tgtNorm_eq_zero_of_ae {η : TgtTuple D}
    (h1 : ∀ a, η.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] 0)
    (h2 : ∀ e, η.2 e =ᵐ[volume.restrict (D.endData e).region.strip] 0) :
    tgtNorm D k δb δm η = 0 := by
  have hk := order_pred_one_le hD
  unfold tgtNorm
  have c : D.puncturedSobolevNorm (k - 1) 2 η.1 = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    have hsub : D.puncturedCore a ⊆ D.puncturedTarget a := fun y hy =>
      ⟨(subset_closure.trans (D.S.relCompact_core a).2) hy.1, hy.2⟩
    have h : (fun y => η.1 a y i) =ᵐ[volume.restrict (D.puncturedCore a)] fun _ => 0 :=
      (ae_restrict_of_ae_restrict_of_subset hsub (h1 a)).mono fun y hy => congrFun hy i
    rw [chartSobolevNorm_congr_ae h]
    exact Impl.SobolevSectionsBanach.Algebra.chartNorm_zero _ (hD.isOpen_puncturedCore a) _ _
      exponentTwo
  rw [c, zero_add]
  refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ => ?_
  have h : (fun y => tgtWeighted D δb δm η e y i)
      =ᵐ[volume.restrict (D.endData e).region.strip] fun _ => 0 := by
    refine (h2 e).mono fun y hy => ?_
    show Real.exp _ * η.2 e y i = 0
    rw [congrFun hy i]
    exact mul_zero _
  rw [endNorm_congr_ae h]
  exact endNorm_zero (dir := (D.endData e).direction) (N := (D.endData e).start) hk

include hD in
/-- A target element of norm zero vanishes on the punctured chart targets and on the end strips. -/
theorem tgt_ae_eq {η θ : TgtTuple D} (hη : η ∈ tgtSections D k δb δm)
    (hθ : θ ∈ tgtSections D k δb δm) (h : tgtNorm D k δb δm (η - θ) = 0) :
    (∀ a, η.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] θ.1 a) ∧
      ∀ e, η.2 e =ᵐ[volume.restrict (D.endData e).region.strip] θ.2 e := by
  have hm : η - θ ∈ tgtSections D k δb δm := by
    have h := (tgtData hD).add_mem η _ hη ((tgtData hD).smul_mem (-1) θ hθ)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  obtain ⟨h1, h2⟩ := ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.tgtSections_ae_zero_of_tgtNorm_eq_zero
    hD hm h
  refine ⟨fun a => (h1 a).mono fun y hy => ?_, fun e => (h2 e).mono fun y hy => ?_⟩
  · exact sub_eq_zero.1 hy
  · exact sub_eq_zero.1 hy

include hD in
theorem weakImage_null {s : SrcTuple D} {η θ : TgtTuple D} (h : IsWeakImage D δb δm s η)
    (h' : IsWeakImage D δb δm s θ) : tgtNorm D k δb δm (η - θ) = 0 := by
  refine tgtNorm_eq_zero_of_ae hD (fun a => ?_) fun e => ?_
  · exact (weakEquation_unique _ (hD.isOpen_puncturedTarget a) (h.1 a) (h'.1 a)).mono
      fun y hy => sub_eq_zero.2 hy
  · exact (weakEquation_unique _ (D.endData e).region.isOpen_strip (h.2 e) (h'.2 e)).mono
      fun y hy => sub_eq_zero.2 hy

end Bounded

/-- **The weighted source and target are realized by Banach spaces and the operator by a bounded
linear operator** (Pardon, Lemma B.5.2 and C.4, without the Fredholm clause). -/
theorem boundedRealization :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm → Nonempty (CylindricalBoundedRealization D k δb δm) := by
  intro ι _ _ D k δb δm hD
  classical
  obtain ⟨C, -, hC⟩ := weakImageBound ι D k δb δm hD
  choose img0 himg0 himg using hC
  let img : SrcTuple D → TgtTuple D := fun s =>
    if h : s ∈ srcSections D k δb δm then img0 s h else 0
  have hmem : ∀ s ∈ srcSections D k δb δm, img s ∈ tgtSections D k δb δm ∧
      IsWeakImage D δb δm s (img s) ∧ tgtNorm D k δb δm (img s) ≤ C * srcNorm D k s := by
    intro s hs
    simp only [img, dif_pos hs]
    exact ⟨himg0 s hs, himg s hs⟩
  set P := srcData (δb := δb) (δm := δm) hD with hP
  set Q := tgtData hD with hQ
  obtain ⟨op, hop⟩ := exists_op P Q img (fun s hs => (hmem s hs).1)
    (fun s t hs ht => by
      have hst := P.add_mem s t hs ht
      exact weakImage_null hD (hmem _ hst).2.1
        (weakImage_add hD (hmem s hs).2.1 (hmem t ht).2.1))
    (fun c s hs => by
      have hcs := P.smul_mem c s hs
      exact weakImage_null hD (hmem _ hcs).2.1 (weakImage_smul c (hmem s hs).2.1))
    C (fun s hs => (hmem s hs).2.2)
  refine ⟨{ Xs := P.Space
            Xt := Q.Space
            relS := P.rel
            relT := Q.rel
            isRealizationS := P.isRealization
            isRealizationT := Q.isRealization
            op := op
            realizes := fun x s η hx hη => ?_ }⟩
  obtain ⟨hs, hη', h0⟩ := hop x s η hx hη
  obtain ⟨hi, hw, -⟩ := hmem s hs
  obtain ⟨h1, h2⟩ := tgt_ae_eq hD hη' hi h0
  refine ⟨fun a => ?_, fun e => ?_⟩
  · exact weakEquation_congr _ (hD.isOpen_puncturedTarget a) (hw.1 a) EventuallyEq.rfl (h1 a).symm
  · exact weakEquation_congr _ (D.endData e).region.isOpen_strip (hw.2 e) EventuallyEq.rfl
      (h2 e).symm

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
end
