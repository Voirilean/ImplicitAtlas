import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart

/-!
# Equivalence of the Floer weak equation and the cylindrical weak image

Pardon, arXiv:1309.2370v6, C.11 (proof of C.11.1) and (C.13.4).  The local equivalence of
`Chart` is glued over the punctured core charts and the two end strips of the presentation; for
the converse every point of a patch is reached, modulo the period, by one of these charts.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open scoped ENNReal Topology ContDiff Manifold

variable {X : FloerCylinderInput} (C : FloerConnectionData X) (ξ : FloerAlong X)
  (η : FloerForms X)

/-- The translate of a patch by `n` periods. -/
def shiftPatch (P : FloerPatch X) (n : ℤ) : FloerPatch X where
  base := P.base
  dim := P.dim
  frame := P.frame
  region := Homeomorph.addRight (((-n : ℤ) : ℝ) • planeDir 0) ⁻¹' P.region
  isOpen_region := P.isOpen_region.preimage (Homeomorph.addRight _).continuous
  isCompact_closure := by
    rw [← (Homeomorph.addRight (((-n : ℤ) : ℝ) • planeDir 0)).preimage_closure]
    exact (Homeomorph.addRight (((-n : ℤ) : ℝ) • planeDir 0)).isCompact_preimage.2
      P.isCompact_closure
  inPatch := by
    intro y hy
    rw [← (Homeomorph.addRight (((-n : ℤ) : ℝ) • planeDir 0)).preimage_closure] at hy
    have h1 : X.liftMap (shift (-n) y) ∈ (extChartAt X.target.I P.base).source := P.inPatch hy
    rwa [liftMap_shift] at h1

theorem smooth_component (P : FloerPatch X) (hsm : ContDiffOn ℝ ∞ P.uCoord P.region)
    (c : Fin P.dim) (m : ℕ) :
    ContDiffOn ℝ m (fun y => P.frame (P.uCoord y) c) P.region :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.dim => ℝ) c).comp
    (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ))).contDiff.comp_contDiffOn
    (hsm.of_le (by exact_mod_cast le_top))

theorem classical_component (P : FloerPatch X) (hsm : ContDiffOn ℝ ∞ P.uCoord P.region)
    (d : Fin 2) (c : Fin P.dim) :
    chartWeakDeriv P.region (planeDir d) (fun y => P.frame (P.uCoord y) c)
      (fun y => P.frame (fderiv ℝ P.uCoord y (planeDir d)) c) := by
  refine weak_congr P.isOpen_region (weak_classical P.isOpen_region (planeDir d)
    (smooth_component P hsm c)) EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
  have h1 : DifferentiableAt ℝ P.uCoord y :=
    (hsm.contDiffAt (P.isOpen_region.mem_nhds hy)).differentiableAt (by exact_mod_cast le_top)
  have h2 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.dim => ℝ) c).comp
    (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ))).hasFDerivAt.comp y h1.hasFDerivAt).fderiv
  exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir d)) h2

/-- The weak columns of the smooth cylinder map are its classical derivative. -/
theorem first_columns (P : FloerPatch X) (U : FloerColumns X) (hU : P.WeakColumns P.uCoord U)
    (hsm : ContDiffOn ℝ ∞ P.uCoord P.region) :
    ∀ᵐ y ∂(volume.restrict P.region),
      FloerColumns.atPoint (F := X) U y = fderiv ℝ (X.localMap P.base) (floerTS y) := by
  have h : ∀ (d : Fin 2) (c : Fin P.dim), ∀ᵐ y ∂(volume.restrict P.region),
      P.frame (U d y) c = P.frame (fderiv ℝ P.uCoord y (planeDir d)) c := fun d c =>
    weak_unique P.isOpen_region (hU d c) (classical_component P hsm d c)
  filter_upwards [ae_all_iff.2 fun d => ae_all_iff.2 (h d)] with y hy
  have e : ∀ d, U d y = fderiv ℝ P.uCoord y (planeDir d) := fun d =>
    P.frame.injective (funext (hy d))
  have hfd : fderiv ℝ P.uCoord y =
      (fderiv ℝ (X.localMap P.base) (floerTS y)).comp (tsE : PlaneCoord →L[ℝ] ℝ × ℝ) :=
    tsE.comp_right_fderiv (f := X.localMap P.base) (x := y)
  refine ContinuousLinearMap.ext fun w => ?_
  have e0 : U 0 y = fderiv ℝ (X.localMap P.base) (floerTS y) (1, 0) := by
    rw [e 0, hfd, ← floerTS_time]
    rfl
  have e1 : U 1 y = fderiv ℝ (X.localMap P.base) (floerTS y) (0, 1) := by
    rw [e 1, hfd, ← floerTS_axis]
    rfl
  show w.1 • U 0 y + w.2 • U 1 y = fderiv ℝ (X.localMap P.base) (floerTS y) w
  rw [e0, e1, ← _root_.map_smul, ← _root_.map_smul, ← map_add]
  congr 1
  ext <;> simp

section Datum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Floer equation in every patch gives the weak equation of a chart. -/
theorem chart_forward (hξp : IsPeriodicAE ξ) (hηp : IsPeriodicAE η)
    (hξs : X.IsLocalSobolev X.k ξ)
    (hηs : X.IsLocalSobolev (X.k - 1) (fun y => η y (planeDir 0)))
    (hsolve : ∀ P : FloerPatch X, ∃ G, P.WeakColumns (P.vCoord ξ) G ∧
      ∀ᵐ y ∂(volume.restrict P.region), Cond C ξ η P.base G y)
    {U : Set PlaneCoord} (hU : IsOpen U) {lift : PlaneCoord → PlaneCoord}
    {dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord)}
    (hs : IsSmoothLiftModPeriod U lift dlift) (hbij : ∀ y ∈ U, Function.Bijective (dlift y))
    {S T : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)} (hS : IsSmoothFrameAlong X U lift S)
    (hT : IsSmoothFrameAlong X U lift T) {L : ChartFirstOrder ι} (hL : SmoothCoeff L U)
    (hmatch : FloerLocalCoefficients C U lift dlift S T L) {u η' : PlaneCoord → ι → ℝ}
    (hu : ∀ᵐ y ∂(volume.restrict U), u y = (S y).symm (ξ (lift y)))
    (hη' : ∀ᵐ y ∂(volume.restrict U), η' y = (T y).symm (η (lift y) (planeDir 0))) :
    L.WeakEquation U u η' := by
  have loc : ∀ z ∈ U, ∃ W : Set PlaneCoord, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      LocallyIntegrableOn u W volume ∧ LocallyIntegrableOn η' W volume ∧
      L.WeakEquation W u η' := by
    intro z hz
    obtain ⟨LL, hzL⟩ := exists_localLift hU hs hbij hz
    obtain ⟨P, hP, -⟩ := exists_patch X (LL.f z)
    obtain ⟨G, hG, hc⟩ := hsolve P
    obtain ⟨W, hW, hzW, hWV, hm, hui, hηi, hiff⟩ := local_iff C ξ η P G hG hξp hηp hξs hηs
      hU hs hbij hS hT hL hmatch hu hη' LL hzL hP
    exact ⟨W, hW, hzW, hWV.trans LL.V_sub, hui, hηi,
      hiff.2 (ae_comp_branch LL hW P.isOpen_region hWV hm hc)⟩
  have glue : ∀ q : PlaneCoord → ι → ℝ,
      (∀ z ∈ U, ∃ W : Set PlaneCoord, IsOpen W ∧ z ∈ W ∧ LocallyIntegrableOn q W volume) →
      LocallyIntegrableOn q U volume := by
    intro q hq z hz
    obtain ⟨W, hW, hzW, hqW⟩ := hq z hz
    have h := hqW z hzW
    rw [hW.nhdsWithin_eq hzW] at h
    exact h.filter_mono nhdsWithin_le_nhds
  refine weakEq_glue L hU hL (glue u fun z hz => ?_) (glue η' fun z hz => ?_) fun z hz => ?_
  · obtain ⟨W, hW, hzW, -, h, -, -⟩ := loc z hz
    exact ⟨W, hW, hzW, h⟩
  · obtain ⟨W, hW, hzW, -, -, h, -⟩ := loc z hz
    exact ⟨W, hW, hzW, h⟩
  · obtain ⟨W, hW, hzW, hWU, -, -, h⟩ := loc z hz
    exact ⟨W, hW, hzW, hWU, h⟩

/-- The weak equation of a chart gives the Floer equation near every point of a patch which the
chart reaches modulo the period. -/
theorem chart_backward (hξp : IsPeriodicAE ξ) (hηp : IsPeriodicAE η)
    (hξs : X.IsLocalSobolev X.k ξ)
    (hηs : X.IsLocalSobolev (X.k - 1) (fun y => η y (planeDir 0)))
    {U : Set PlaneCoord} (hU : IsOpen U) {lift : PlaneCoord → PlaneCoord}
    {dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord)}
    (hs : IsSmoothLiftModPeriod U lift dlift) (hbij : ∀ y ∈ U, Function.Bijective (dlift y))
    {S T : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)} (hS : IsSmoothFrameAlong X U lift S)
    (hT : IsSmoothFrameAlong X U lift T) {L : ChartFirstOrder ι} (hL : SmoothCoeff L U)
    (hmatch : FloerLocalCoefficients C U lift dlift S T L) {u η' : PlaneCoord → ι → ℝ}
    (hu : ∀ᵐ y ∂(volume.restrict U), u y = (S y).symm (ξ (lift y)))
    (hη' : ∀ᵐ y ∂(volume.restrict U), η' y = (T y).symm (η (lift y) (planeDir 0)))
    (hweak : L.WeakEquation U u η') (P : FloerPatch X) (G : FloerColumns X)
    (hG : P.WeakColumns (P.vCoord ξ) G) (LL : LocalLift lift U) {z0 : PlaneCoord}
    (hz0 : z0 ∈ LL.V) (n : ℤ) {y0 : PlaneCoord} (hy0 : y0 ∈ P.region)
    (hf0 : LL.f z0 = shift n y0) :
    ∃ N : Set PlaneCoord, IsOpen N ∧ y0 ∈ N ∧ N ⊆ P.region ∧
      ∀ᵐ y ∂(volume.restrict N), Cond C ξ η P.base G y := by
  set P' := shiftPatch P n with hP'
  have hG' : P'.WeakColumns (P'.vCoord ξ) (fun d y => G d (shift (-n) y)) := by
    intro d c
    have h := weak_shift P.isOpen_region n (hG d c)
    refine weak_congr P'.isOpen_region h ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_of_ae (ae_periodic_shift hξp)] with y hy
    exact congrArg₂ (fun (p : X.target.M) (w : X.target.E) =>
      P.frame ((show X.target.E →L[ℝ] X.target.E from X.toCoords P.base p) w) c)
      (liftMap_shift X (-n) y) (hy (-n))
  have hz0' : LL.f z0 ∈ P'.region := by
    show shift (-n) (LL.f z0) ∈ P.region
    rw [hf0, shift_neg_shift]
    exact hy0
  obtain ⟨W, hW, hzW, hWV, -, -, -, hiff⟩ := local_iff C ξ η P' _ hG' hξp hηp hξs hηs
    hU hs hbij hS hT hL hmatch hu hη' LL hz0 hz0'
  have hW' := weakEq_restrict L (hWV.trans LL.V_sub) hweak
  have h1 := ae_image_branch LL hW hWV
    (Q := fun y => Cond C ξ η P.base (fun d y => G d (shift (-n) y)) y) (hiff.1 hW')
  have hIo := isOpen_branch_image LL hW hWV
  have hNo : IsOpen (P.region ∩ shift n ⁻¹' (LL.f '' W)) :=
    P.isOpen_region.inter (hIo.preimage (continuous_shift n))
  refine ⟨_, hNo, ⟨hy0, z0, hzW, hf0⟩, inter_subset_left, ?_⟩
  rw [ae_restrict_iff' hNo.measurableSet]
  rw [ae_restrict_iff' hIo.measurableSet] at h1
  have h2 := (measurePreserving_shift n).quasiMeasurePreserving.ae h1
  filter_upwards [h2, ae_periodic_shift hξp, ae_periodic_shift hηp] with y h hx he hyN
  have hc := h hyN.2
  have e1 : vc ξ P.base (shift n y) = vc ξ P.base y :=
    congrArg₂ (fun (p : X.target.M) (w : X.target.E) =>
      (show X.target.E →L[ℝ] X.target.E from X.toCoords P.base p) w)
      (liftMap_shift X n y) (hx n)
  have e2 : (show X.target.E →L[ℝ] X.target.E from X.toCoords P.base (X.liftMap (shift n y)))
        (η (shift n y) (planeDir 0)) =
      (show X.target.E →L[ℝ] X.target.E from X.toCoords P.base (X.liftMap y))
        (η y (planeDir 0)) :=
    congrArg₂ (fun (p : X.target.M) (w : X.target.E) =>
      (show X.target.E →L[ℝ] X.target.E from X.toCoords P.base p) w)
      (liftMap_shift X n y) (congrArg (fun q : PlaneCoord →L[ℝ] X.target.E => q (planeDir 0))
        (he n))
  unfold Cond at hc ⊢
  rw [e1, e2, pv_shift, fderiv_localMap_shift] at hc
  simp only [shift_neg_shift] at hc
  exact hc

end Datum

/-- **The weak bridge** (first conjunct of the thickened analysis of Appendix C). -/
theorem proved : FloerDerivativeWeakBridge := by
  intro x C ι _ _ D d δb hadm hmatch cs ct ξ η s t hξ hη hs ht hsrc htgt
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  have hξp : IsPeriodicAE ξ := hξ.1
  have hξs : x.raw.IsLocalSobolev x.raw.k ξ := hξ.2.1
  have hηp : IsPeriodicAE η := hη.1
  have hηA : AntiLinearForm x.raw η := hη.2.1
  have hηs : x.raw.IsLocalSobolev (x.raw.k - 1) (fun y => η y (planeDir 0)) := (hη.2.2 0).1
  have hcoreL : ∀ a, SmoothCoeff (D.op a) (D.puncturedTarget a) := fun a =>
    ⟨fun d i j m => ((hadm.core_elliptic a).1 d i j m).mono (sep_subset _ _),
      fun i j m => ((hadm.core_elliptic a).2.1 i j m).mono (sep_subset _ _)⟩
  have hsub : ∀ e : D.E, (D.endData e).region.strip ⊆ (D.endData e).extStrip := by
    intro e y hy
    unfold CylindricalEnd.region at hy
    unfold CylindricalEnd.extStrip
    revert hy
    cases (D.endData e).direction with
    | positive =>
      intro hy
      change (D.endData e).start < y 1 at hy
      change (D.endData e).start - 1 < y 1
      linarith
    | negative =>
      intro hy
      change y 1 < (D.endData e).start at hy
      change y 1 < (D.endData e).start + 1
      linarith
  have hendL : ∀ e : D.E, SmoothCoeff (D.endData e).op (D.endData e).region.strip := fun e =>
    ⟨fun d i j m => (((hadm.ends e).elliptic).1 d i j m).mono (hsub e),
      fun i j m => (((hadm.ends e).elliptic).2.1 i j m).mono (hsub e)⟩
  have hso : ∀ e : D.E, IsOpen (D.endData e).region.strip := fun e =>
    (D.endData e).region.isOpen_strip
  have hids : ∀ e : D.E, IsSmoothLiftModPeriod (D.endData e).region.strip id
      (fun _ => ContinuousLinearMap.id ℝ PlaneCoord) := fun e y hy =>
    ⟨_, id, ⟨hso e, hy, contDiffOn_id, fun z _ => ⟨0, by simp⟩⟩, Subset.rfl, fderiv_id⟩
  have hidb : ∀ e : D.E, ∀ y ∈ (D.endData e).region.strip,
      Function.Bijective (ContinuousLinearMap.id ℝ PlaneCoord) := fun _ _ _ =>
    Function.bijective_id
  let LLe : ∀ e : D.E, LocalLift id (D.endData e).region.strip := fun e =>
    { V := (D.endData e).region.strip
      f := id
      g := id
      isOpen_V := hso e
      V_sub := Subset.rfl
      smooth_f := fun _ => contDiffOn_id
      isOpen_image := by
        rw [image_id]
        exact hso e
      smooth_g := fun _ => contDiffOn_id
      left_inv := fun _ _ => rfl
      lift_eq := fun z _ => ⟨0, by simp⟩ }
  constructor
  · intro hw
    have hsolve : ∀ P : FloerPatch x.raw, ∃ G, P.WeakColumns (P.vCoord ξ) G ∧
        ∀ᵐ y ∂(volume.restrict P.region), Cond C ξ η P.base G y := by
      intro P
      obtain ⟨⟨U, V, hj⟩, hall⟩ := hw P
      refine ⟨V, hj.2, ?_⟩
      filter_upwards [hall U V hj, first_columns P U hj.1 (hmatch.1 P)] with y h1 h2
      have h := h1 (planeDir 0)
      rw [h2, floerTS_time] at h
      exact h
    refine ⟨fun a => ?_, fun e => ?_⟩
    · exact chart_forward C ξ η hξp hηp hξs hηs hsolve (hadm.isOpen_puncturedTarget a)
        (d.smooth_lift a) (d.lift_diffeo a) (d.smooth_srcFrame a) (d.smooth_tgtFrame a)
        (hcoreL a) (hmatch.2.1 a) (hsrc.1 a) (htgt.1 a)
    · obtain ⟨b, rfl⟩ := d.endIdx.surjective e
      exact chart_forward C ξ η hξp hηp hξs hηs hsolve (hso _) (hids _) (hidb _)
        (d.smooth_endSrcFrame b) (d.smooth_endTgtFrame b) (hendL _) (hmatch.2.2 b)
        (hsrc.2 b) (htgt.2 b)
  · rintro ⟨hcore, hend⟩ P
    have hcond : ∀ G : FloerColumns x.raw, P.WeakColumns (P.vCoord ξ) G →
        ∀ᵐ y ∂(volume.restrict P.region), Cond C ξ η P.base G y := by
      intro G hG
      rw [ae_restrict_iff' P.isOpen_region.measurableSet, ae_iff]
      refine measure_null_of_locally_null _ fun y0 hy0 => ?_
      have hy0R : y0 ∈ P.region := by
        simp only [mem_setOf_eq, Classical.not_imp] at hy0
        exact hy0.1
      have hN : ∃ N : Set PlaneCoord, IsOpen N ∧ y0 ∈ N ∧ N ⊆ P.region ∧
          ∀ᵐ y ∂(volume.restrict N), Cond C ξ η P.base G y := by
        obtain ⟨m, hm | hm⟩ := d.cover y0
        · obtain ⟨a, z, hz, hl⟩ := hm
          have hzU : z ∈ D.puncturedTarget a :=
            ⟨(D.S.relCompact_core a).2 (subset_closure hz.1), hz.2⟩
          obtain ⟨LL, hzL⟩ := exists_localLift (hadm.isOpen_puncturedTarget a)
            (d.smooth_lift a) (d.lift_diffeo a) hzU
          obtain ⟨k, hk'⟩ := LL.lift_eq z hzL
          have hf : LL.f z = shift (-k + m) y0 := by
            have h1 : d.lift a z = shift m y0 := hl
            rw [← shift_shift, ← h1, hk', shift_neg_shift]
          exact chart_backward C ξ η hξp hηp hξs hηs (hadm.isOpen_puncturedTarget a)
            (d.smooth_lift a) (d.lift_diffeo a) (d.smooth_srcFrame a) (d.smooth_tgtFrame a)
            (hcoreL a) (hmatch.2.1 a) (hsrc.1 a) (htgt.1 a) (hcore a) P G hG LL hzL _ hy0R hf
        · obtain ⟨b, hb⟩ := hm
          exact chart_backward C ξ η hξp hηp hξs hηs (hso _) (hids _) (hidb _)
            (d.smooth_endSrcFrame b) (d.smooth_endTgtFrame b) (hendL _) (hmatch.2.2 b)
            (hsrc.2 b) (htgt.2 b) (hend (d.endIdx b)) P G hG (LLe (d.endIdx b))
            (z0 := shift m y0) hb m hy0R rfl
      obtain ⟨N, hNo, hy0N, -, hN⟩ := hN
      refine ⟨_ ∩ N, inter_mem_nhdsWithin _ (hNo.mem_nhds hy0N), ?_⟩
      rw [ae_restrict_iff' hNo.measurableSet, ae_iff] at hN
      refine measure_mono_null ?_ hN
      rintro y ⟨hy1, hy2⟩
      simp only [mem_setOf_eq, Classical.not_imp] at hy1 ⊢
      exact ⟨hy2, hy1.2⟩
    have hsm := hmatch.1 P
    refine ⟨?_, fun U V hj => ?_⟩
    · have hV := hξs P
      choose g hg using fun (c : Fin P.dim) (d : Fin 2) =>
        (weak_one P.isOpen_region (k := x.raw.k) (by omega) (hV c)).2 d
      refine ⟨fun d y => fderiv ℝ P.uCoord y (planeDir d),
        fun d y => P.frame.symm (fun c => g c d y), fun d c => classical_component P hsm d c,
        fun d c => ?_⟩
      refine weak_congr P.isOpen_region (hg c d).1 EventuallyEq.rfl
        (Eventually.of_forall fun y => ?_)
      exact (congrFun (P.frame.apply_symm_apply (fun c => g c d y)) c).symm
    · show ∀ᵐ y ∂(volume.restrict P.region), ∀ v : PlaneCoord, _
      filter_upwards [hcond V hj.2, first_columns P U hj.1 hsm, ae_restrict_of_ae hηA,
        ae_restrict_mem P.isOpen_region.measurableSet] with y h1 h2 h3 hy v
      have h := all_of_cond C ξ η (P.inPatch (subset_closure hy)) h3 h1 v
      rw [h2]
      exact h

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge

end
