import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.DirectSumOrient

/-!
# Endpoint comparison for continuous framed Fredholm families (Pardon B.13, C.13.3)

Proves `ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.Constancy`:
given a continuous family `f : Interval → Fibre m d W Y J K` of surjective Fredholm
operators `D_s` with continuous real kernel frames and compactly related `ℂ`-linear
Fredholm operators `C_s`, the integral orientation values at `s = 0` and `s = 1` coincide.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Constancy.Main

open scoped Topology
open Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

set_option maxHeartbeats 1200000

/-! ### Step 1: Rectangle boundary homotopy -/

section RectangleHomotopy

private def rectParam (r u : Interval) : Interval × Interval :=
  if hu : (u : ℝ) ≤ 1 / 2 then
    (⟨(1 - r.val) * (2 * u.val), by
        have hr0 := r.property.1; have hr1 := r.property.2
        have hu0 := u.property.1
        constructor <;> nlinarith⟩,
     ⟨r.val * (2 * u.val), by
        have hr0 := r.property.1; have hr1 := r.property.2
        have hu0 := u.property.1
        constructor <;> nlinarith⟩)
  else
    (⟨(1 - r.val) + r.val * (2 * u.val - 1), by
        have hr0 := r.property.1; have hr1 := r.property.2
        have hu1 := u.property.2
        constructor <;> nlinarith⟩,
     ⟨r.val + (1 - r.val) * (2 * u.val - 1), by
        have hr0 := r.property.1; have hr1 := r.property.2
        have hu1 := u.property.2
        constructor <;> nlinarith⟩)

private theorem continuous_rectParam :
    Continuous (fun p : Interval × Interval => rectParam p.1 p.2) := by
  have hfst : Continuous (fun p : Interval × Interval => (rectParam p.1 p.2).1) := by
    refine Continuous.subtype_mk ?_ _
    have hEq : (fun p : Interval × Interval => (rectParam p.1 p.2).1.val) =
        fun p => if p.2.val ≤ (1 / 2 : ℝ) then (1 - p.1.val) * (2 * p.2.val)
          else (1 - p.1.val) + p.1.val * (2 * p.2.val - 1) := by
      funext ⟨r, u⟩
      unfold rectParam
      split_ifs <;> rfl
    rw [hEq]
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
    · intro p hp
      rw [hp]
      ring
  have hsnd : Continuous (fun p : Interval × Interval => (rectParam p.1 p.2).2) := by
    refine Continuous.subtype_mk ?_ _
    have hEq : (fun p : Interval × Interval => (rectParam p.1 p.2).2.val) =
        fun p => if p.2.val ≤ (1 / 2 : ℝ) then p.1.val * (2 * p.2.val)
          else p.1.val + (1 - p.1.val) * (2 * p.2.val - 1) := by
      funext ⟨r, u⟩
      unfold rectParam
      split_ifs <;> rfl
    rw [hEq]
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
    · intro p hp
      rw [hp]
      ring
  exact hfst.prod_mk hsnd

private theorem rect_boundary_homotopic {X : Type*} [TopologicalSpace X]
    (H : Interval × Interval → X) (hH : Continuous H)
    {a b c d : X}
    (pD : Path a b) (pC : Path c d) (q0 : Path a c) (q1 : Path b d)
    (hpD : ∀ s, pD s = H (s, 0))
    (hpC : ∀ s, pC s = H (s, 1))
    (hq0 : ∀ t, q0 t = H (0, t))
    (hq1 : ∀ t, q1 t = H (1, t)) :
    (pD.trans q1).Homotopic (q0.trans pC) := by
  refine ⟨{
    toFun := fun p => H (rectParam p.1 p.2)
    continuous_toFun := hH.comp continuous_rectParam
    map_zero_left := fun u => by
      change H (rectParam 0 u) = (pD.trans q1) u
      rw [Path.trans_apply]
      unfold rectParam
      split_ifs with hu
      · rw [hpD]
        congr 1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
      · rw [hq1]
        congr 1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
    map_one_left := fun u => by
      change H (rectParam 1 u) = (q0.trans pC) u
      rw [Path.trans_apply]
      unfold rectParam
      split_ifs with hu
      · rw [hq0]
        congr 1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
      · rw [hpC]
        congr 1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
    prop' := fun r u hu => by
      rcases hu with rfl | rfl
      · change H (rectParam r 0) = (pD.trans q1) 0
        rw [(pD.trans q1).source, ← pD.source, hpD]
        congr 1
        unfold rectParam
        have h0 : ((0 : Interval) : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h0, ↓reduceDIte]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp
      · change H (rectParam r 1) = (pD.trans q1) 1
        rw [(pD.trans q1).target, ← q1.target, hq1]
        congr 1
        unfold rectParam
        have h1 : ¬ ((1 : Interval) : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h1, ↓reduceDIte]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> (simp; ring) }⟩

end RectangleHomotopy

/-! ### Helper: orientation evaluation under positive scaling -/

section ScaleHelpers

private theorem eval_transport_eq_of_pos_scale
    {A : Type} [AddCommGroup A] [Module ℝ A]
    (sc₁ sc₂ : A ≃ₗ[ℝ] ℝ) (s : ℝ) (hs : 0 < s) (hscale : ∀ x, sc₂ x = s * sc₁ x)
    (v : integralOrientation A) :
    orientationEvalEquiv (Module.finrank_self ℝ) (1 : ℝ) one_ne_zero
        (orientationTransport sc₂ v) =
      orientationEvalEquiv (Module.finrank_self ℝ) (1 : ℝ) one_ne_zero
        (orientationTransport sc₁ v) := by
  simp only [orientationEvalEquiv_apply, orientationTransport_apply]
  have hvec : sc₂.symm 1 = s⁻¹ • sc₁.symm 1 := by
    apply sc₂.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hscale, LinearEquiv.apply_symm_apply, smul_eq_mul]
    field_simp [hs.ne']
  rw [hvec, v.property.1 _ _ (inv_pos.mpr hs)]

private theorem centre_integer_eq_one_of_pos_scale
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A₀ B : W →L[ℝ] Y} (c : Centre A₀) (hmem : B ∈ c.domain) (hBf : fredholmCondition B)
    (axis : determinantModel B ≃ₗ[ℝ] ℝ) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ x, c.scale hmem hBf x = s * axis x) :
    c.integer hmem hBf
      ((orientationTransport axis).symm
        ((orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm 1)) = 1 := by
  unfold Centre.integer
  simp only [LinearEquiv.trans_apply]
  rw [eval_transport_eq_of_pos_scale axis (c.scale hmem hBf) s hs hscale,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end ScaleHelpers

/-! ### Step 2: Complex edge (`t = 1`) continuous lift -/

section ComplexEdge

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private def complexCoord (J : ContinuousComplexStruct W) (K : ContinuousComplexStruct Y)
    (B : W →L[ℝ] Y) (hBf : fredholmCondition B) (hB : ∀ w, B (J.J w) = K.J (B w)) :
    determinantModel B ≃ₗ[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (operatorKernel B) := hBf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  exact DetFrame.coord (J.kernel K B hB).canonicalFrame (J.cokernel K B hB).canonicalFrame

private def complexGen (J : ContinuousComplexStruct W) (K : ContinuousComplexStruct Y)
    (B : W →L[ℝ] Y) (hBf : fredholmCondition B) (hB : ∀ w, B (J.J w) = K.J (B w)) :
    fredholmOrientation B :=
  (orientationTransport (complexCoord J K B hBf hB)).symm
    ((orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm 1)

private theorem complexCentre_scale_pos
    (J : ContinuousComplexStruct W) (K : ContinuousComplexStruct Y)
    {B₀ B : W →L[ℝ] Y} {hB₀f : fredholmCondition B₀} {hB₀ : ∀ w, B₀ (J.J w) = K.J (B₀ w)}
    (cb : ComplexCentre J K B₀ hB₀f hB₀)
    (hmem : B ∈ cb.toCentre.domain) (hBf : fredholmCondition B)
    (hB : ∀ w, B (J.J w) = K.J (B w)) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : determinantModel B,
      cb.toCentre.scale hmem hBf x = s * complexCoord J K B hBf hB x := by
  letI : FiniteDimensional ℝ (operatorKernel B) := hBf.2.1
  letI : FiniteDimensional ℝ (operatorCokernel B) := hBf.2.2
  letI := stabilized_finite B cb.aux hBf
  letI := stabilized_finite B₀ cb.aux hB₀f
  let cKerB := J.kernel K B hB
  let cCokerB := J.cokernel K B hB
  let cImgB := J.stabImage K cb.m B cb.aux hB cb.aux_J
  let cStabB := J.stabKernel K cb.m B cb.aux hB cb.aux_J
  let cAuxB := (ContinuousComplexStruct.auxComplex cb.m).toAlg
  let aB := cKerB.canonicalFrame
  let cB := cCokerB.canonicalFrame
  let bB := cImgB.canonicalFrame
  obtain ⟨sB, hsBJ⟩ := cStabB.averageLift cImgB (projectImage B cb.aux) (fun _ => rfl)
    (projectionLift B cb.aux)
  obtain ⟨tB, htBJ⟩ := cAuxB.averageLift cCokerB (stabilizationBoundary B cb.aux)
    (fun a => by
      change (LinearMap.range B.toLinearMap).mkQ (cb.aux ((ContinuousComplexStruct.auxComplex cb.m).J a)) =
        cCokerB.J ((LinearMap.range B.toLinearMap).mkQ (cb.aux a))
      rw [cb.aux_J]; rfl)
    (boundaryLift B cb.aux hmem.split.onto)
  have hksB_J : ∀ p, kernelSplit B cb.aux sB ((cImgB.prod cKerB).J p) =
      cStabB.J (kernelSplit B cb.aux sB p) := by
    intro ⟨b, a⟩
    change sB.val (cImgB.J b) + stabilizationInclusion B cb.aux (cKerB.J a) =
      cStabB.J (sB.val b + stabilizationInclusion B cb.aux a)
    rw [hsBJ, map_add]
    congr 1
    apply Subtype.ext
    exact Prod.ext (map_zero (ContinuousComplexStruct.auxComplex cb.m).J).symm rfl
  have hasB_J : ∀ p, auxiliarySplit B cb.aux tB ((cImgB.prod cCokerB).J p) =
      cAuxB.J (auxiliarySplit B cb.aux tB p) := by
    intro ⟨b, c⟩
    change tB.val (cCokerB.J c) + (cImgB.J b).val = cAuxB.J (tB.val c + b.val)
    rw [htBJ, map_add]
    rfl
  have hpos_K1 : 0 < cStabB.canonicalFrame.det (append bB aB (kernelSplit B cb.aux sB)) :=
    cImgB.append_canonicalFrame_det_pos cKerB cStabB (kernelSplit B cb.aux sB) hksB_J
  have hpos_K2 : 0 < cStabB.canonicalFrame.det
      (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem)) :=
    (J.stabKernel K cb.m B₀ cb.aux hB₀ cb.aux_J).canonicalFrame_push_det_pos cStabB
      (cb.toCentre.move hmem) (complexCentre_move_J cb hB hmem)
  have hpos_K : 0 < (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem)).det
      (append bB aB (kernelSplit B cb.aux sB)) := by
    have hmul_k := det_frame_mul (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem))
      cStabB.canonicalFrame (append bB aB (kernelSplit B cb.aux sB))
    have hinv : 0 < (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem)).det
        cStabB.canonicalFrame := by
      have hmul := det_frame_swap (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem))
        cStabB.canonicalFrame
      exact pos_of_mul_pos_left (hmul ▸ zero_lt_one) hpos_K2.le
    calc (0 : ℝ) < (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem)).det
            cStabB.canonicalFrame *
          cStabB.canonicalFrame.det (append bB aB (kernelSplit B cb.aux sB)) :=
        mul_pos hinv hpos_K1
      _ = (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem)).det
            (append bB aB (kernelSplit B cb.aux sB)) := hmul_k.symm
  have hpos_F1 : 0 < cAuxB.canonicalFrame.det (append bB cB (auxiliarySplit B cb.aux tB)) :=
    cImgB.append_canonicalFrame_det_pos cCokerB cAuxB (auxiliarySplit B cb.aux tB) hasB_J
  have hpos_F : 0 < (append bB cB (auxiliarySplit B cb.aux tB)).det cb.toCentre.basisF := by
    have hmul := det_frame_swap (append bB cB (auxiliarySplit B cb.aux tB)) cAuxB.canonicalFrame
    exact pos_of_mul_pos_left (hmul ▸ zero_lt_one) hpos_F1.le
  refine ⟨(DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem)).det
      (append bB aB (kernelSplit B cb.aux sB)) *
      (append bB cB (auxiliarySplit B cb.aux tB)).det cb.toCentre.basisF,
    mul_pos hpos_K hpos_F, fun x => ?_⟩
  let kB := append bB aB (kernelSplit B cb.aux sB)
  let fB := append bB cB (auxiliarySplit B cb.aux tB)
  have hadapt : coord kB fB (stabilizationChart B cb.aux hBf hmem.split.onto x) =
      complexCoord J K B hBf hB x := by
    rw [chartChoices_spec B cb.aux hBf hmem.split.onto aB bB cB sB tB,
      adaptedChart_coordinate]
    rfl
  have hcf := coord_frameChange kB (DetFrame.push cb.toCentre.basisK (cb.toCentre.move hmem))
    fB cb.toCentre.basisF (stabilizationChart B cb.aux hBf hmem.split.onto x)
  exact hcf.trans (by rw [hadapt, smul_eq_mul]; rfl)

private theorem pathTransport_complex
    (J : ContinuousComplexStruct W) (K : ContinuousComplexStruct Y)
    (hPL : PathLifting) {c₀ c₁ : Locus W Y} (p : Path c₀ c₁)
    (hpJ : ∀ t w, (p t).val (J.J w) = K.J ((p t).val w)) :
    pathTransport hPL p
      (complexGen J K c₀.val c₀.property (by rw [← p.source]; exact hpJ 0)) =
    complexGen J K c₁.val c₁.property (by rw [← p.target]; exact hpJ 1) := by
  obtain ⟨_, _, hChart, _⟩ := determinantFamilyAnalysis
  letI : TopologicalSpace (IntegralTotal W Y) := integralTopology W Y
  let u : Interval → IntegralTotal W Y := fun t =>
    ⟨p t, complexGen J K (p t).val (p t).property (hpJ t)⟩
  have hu0 : u 0 = ⟨c₀, complexGen J K c₀.val c₀.property (by rw [← p.source]; exact hpJ 0)⟩ := by
    refine Sigma.ext p.source ?_
    have hstep : ∀ (x : Locus W Y) (hx : x = c₀) (hJ : ∀ w, x.val (J.J w) = K.J (x.val w)),
        HEq (complexGen J K x.val x.property hJ)
          (complexGen J K c₀.val c₀.property (by rw [← p.source]; exact hpJ 0)) := by
      rintro _ rfl hJ; rfl
    exact hstep (p 0) p.source (hpJ 0)
  have hu1 : u 1 = ⟨c₁, complexGen J K c₁.val c₁.property (by rw [← p.target]; exact hpJ 1)⟩ := by
    refine Sigma.ext p.target ?_
    have hstep : ∀ (x : Locus W Y) (hx : x = c₁) (hJ : ∀ w, x.val (J.J w) = K.J (x.val w)),
        HEq (complexGen J K x.val x.property hJ)
          (complexGen J K c₁.val c₁.property (by rw [← p.target]; exact hpJ 1)) := by
      rintro _ rfl hJ; rfl
    exact hstep (p 1) p.target (hpJ 1)
  apply (pathTransport_spec hPL p _ _).mp
  refine ⟨u, ?_, fun _ => rfl, hu0, hu1⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨cb⟩ := exists_complexCentre J K (p t₀).val (p t₀).property (hpJ t₀)
  have hopen : IsOpen cb.toCentre.patch := ((hChart W Y).2.1 (p t₀) cb.toCentre).2.1
  have hmem₀ : p t₀ ∈ cb.toCentre.patch := cb.split.canCorrect
  have hnhds : ∀ᶠ t in 𝓝 t₀, p t ∈ cb.toCentre.patch :=
    p.continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem₀)
  classical
  let pt_in : Interval → cb.toCentre.patch := fun t =>
    if ht : p t ∈ cb.toCentre.patch then ⟨p t, ht⟩ else ⟨p t₀, hmem₀⟩
  have hconst : ∀ᶠ t in 𝓝 t₀, u t = cb.toCentre.integralPoint (pt_in t, 1) := by
    filter_upwards [hnhds] with t ht
    simp only [pt_in, ht, ↓reduceDIte]
    refine Sigma.ext rfl (heq_of_eq ?_)
    obtain ⟨s, hs, hscale⟩ := complexCentre_scale_pos J K cb ht (p t).property (hpJ t)
    apply (cb.toCentre.integer ht (p t).property).injective
    change (cb.toCentre.integer ht (p t).property) (complexGen J K (p t).val (p t).property (hpJ t)) =
      (cb.toCentre.integer ht (p t).property) ((cb.toCentre.integer ht (p t).property).symm 1)
    rw [LinearEquiv.apply_symm_apply]
    exact centre_integer_eq_one_of_pos_scale cb.toCentre ht (p t).property
      (complexCoord J K (p t).val (p t).property (hpJ t)) s hs hscale
  have hpt_cont : ContinuousAt pt_in t₀ := by
    refine continuousAt_subtype_mk (p.continuous.continuousAt.congr ?_)
    filter_upwards [hnhds] with t ht
    simp only [pt_in, ht, ↓reduceDIte]
  have hci : Continuous cb.toCentre.integralPoint :=
    continuous_iff_coinduced_le.mpr (le_iSup₂_of_le (p t₀) cb.toCentre le_rfl)
  exact (hci.continuousAt.comp (hpt_cont.prod continuousAt_const)).congr
    (hconst.mono fun t ht => ht.symm)

end ComplexEdge

/-! ### Step 3: Real edge (`t = 0`) continuous lift -/

section RealEdge

variable {m d : ℕ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private def framedCoord (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (fr : Q m d ≃ₗ[ℝ] operatorKernel D) : determinantModel D ≃ₗ[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  exact DetFrame.coord (DetFrame.push (orderedFrame m d) fr)
    (Module.finBasis ℝ (operatorCokernel D))

private def framedGen (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (fr : Q m d ≃ₗ[ℝ] operatorKernel D) : fredholmOrientation D :=
  (orientationTransport (framedCoord D hD fr)).symm
    ((orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm 1)

private def kerEquivZero (D : W →L[ℝ] Y) :
    operatorKernel D ≃ₗ[ℝ] stabilizedKernel D (0 : Aux 0 →ₗ[ℝ] Y) where
  toFun x := ⟨(0, x.val), by
    change (0 : Aux 0 →ₗ[ℝ] Y) 0 + D x.val = 0
    rw [map_zero, zero_add]
    exact x.property⟩
  invFun z := ⟨z.val.2, by
    have hz : (0 : Aux 0 →ₗ[ℝ] Y) z.val.1 + D z.val.2 = 0 := z.property
    simpa only [LinearMap.zero_apply, zero_add] using hz⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact Subsingleton.elim _ _
  map_add' _ _ := by
    apply Subtype.ext
    exact Prod.ext (add_zero 0).symm rfl
  map_smul' _ _ := by
    apply Subtype.ext
    exact Prod.ext (smul_zero _).symm rfl

omit [CompleteSpace W] [CompleteSpace Y] in
private theorem append_zero_eq_push (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (a : DetFrame.Frame (operatorKernel D))
    (f : DetFrame.Frame (Aux 0))
    (s : DetFrame.Lift (stabilizationProjection D (0 : Aux 0 →ₗ[ℝ] Y))) :
    letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
    DetFrame.append f a
      (DetFrame.split (stabilizationInclusion D (0 : Aux 0 →ₗ[ℝ] Y))
        (stabilizationProjection D (0 : Aux 0 →ₗ[ℝ] Y))
        (stabilizationInclusion_injective D (0 : Aux 0 →ₗ[ℝ] Y))
        (stabilization_exact_kernel D (0 : Aux 0 →ₗ[ℝ] Y)) s) =
    DetFrame.push a (kerEquivZero D) := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI := stabilized_finite D (0 : Aux 0 →ₗ[ℝ] Y) hD
  refine Basis.eq_of_apply_eq fun i => ?_
  let e := DetFrame.split (stabilizationInclusion D (0 : Aux 0 →ₗ[ℝ] Y))
    (stabilizationProjection D (0 : Aux 0 →ₗ[ℝ] Y))
    (stabilizationInclusion_injective D (0 : Aux 0 →ₗ[ℝ] Y))
    (stabilization_exact_kernel D (0 : Aux 0 →ₗ[ℝ] Y)) s
  obtain ⟨k, rfl⟩ := (appendIndex e).surjective i
  cases k with
  | inl j =>
    have h0 : Module.finrank ℝ (Aux 0) = 0 := Module.finrank_zero_of_subsingleton
    exact (Fin.cast h0 j).elim0
  | inr j =>
    rw [append_apply_inr]
    have hidx : (finCongr (kerEquivZero D).finrank_eq).symm (appendIndex e (Sum.inr j)) = j := by
      apply Fin.ext
      have h0 : Module.finrank ℝ (Aux 0) = 0 := Module.finrank_zero_of_subsingleton
      change (Module.finrank ℝ (Aux 0) + j.val) = j.val
      omega
    simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, hidx]
    apply Subtype.ext
    have hs0 : (s.val 0).val = (0, 0) := congrArg Subtype.val s.val.map_zero
    change (s.val 0).val + (0, (a j).val) = (0, (a j).val)
    rw [hs0]
    simp

private theorem pathTransport_framed_onto
    (hPL : PathLifting) {d₀ d₁ : Locus W Y} (p : Path d₀ d₁)
    (honto : ∀ t, Function.Surjective (p t).val)
    (fr : ∀ t, Q m d ≃ₗ[ℝ] operatorKernel (p t).val)
    (hfr : ∀ q, Continuous fun t => (fr t q).val) :
    pathTransport hPL p
      (framedGen d₀.val d₀.property
        ((fr 0).trans (LinearEquiv.ofEq _ _ (congrArg (fun x : Locus W Y => LinearMap.ker x.val.toLinearMap) p.source)))) =
    framedGen d₁.val d₁.property
      ((fr 1).trans (LinearEquiv.ofEq _ _ (congrArg (fun x : Locus W Y => LinearMap.ker x.val.toLinearMap) p.target))) := by
  obtain ⟨_, hCorr, hChart, _⟩ := determinantFamilyAnalysis
  letI : TopologicalSpace (IntegralTotal W Y) := integralTopology W Y
  let u : Interval → IntegralTotal W Y := fun t =>
    ⟨p t, framedGen (p t).val (p t).property (fr t)⟩
  have hcast : ∀ (x y : Locus W Y) (hxy : x = y) (e : Q m d ≃ₗ[ℝ] operatorKernel x.val),
      HEq (framedGen x.val x.property e)
        (framedGen y.val y.property
          (e.trans (LinearEquiv.ofEq _ _ (congrArg (fun z : Locus W Y => LinearMap.ker z.val.toLinearMap) hxy)))) := by
    rintro x _ rfl e
    have heq : e.trans (LinearEquiv.ofEq _ _ rfl) = e := by
      ext q; rfl
    rw [heq]
  have hu0 : u 0 = ⟨d₀, framedGen d₀.val d₀.property
      ((fr 0).trans (LinearEquiv.ofEq _ _ (congrArg (fun x : Locus W Y => LinearMap.ker x.val.toLinearMap) p.source)))⟩ :=
    Sigma.ext p.source (hcast (p 0) d₀ p.source (fr 0))
  have hu1 : u 1 = ⟨d₁, framedGen d₁.val d₁.property
      ((fr 1).trans (LinearEquiv.ofEq _ _ (congrArg (fun x : Locus W Y => LinearMap.ker x.val.toLinearMap) p.target)))⟩ :=
    Sigma.ext p.target (hcast (p 1) d₁ p.target (fr 1))
  apply (pathTransport_spec hPL p _ _).mp
  refine ⟨u, ?_, fun _ => rfl, hu0, hu1⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  let D₀ := (p t₀).val
  have hD₀ : fredholmCondition D₀ := (p t₀).property
  have honto₀ : Function.Surjective D₀ := honto t₀
  have hsurj₀ : Function.Surjective (stabilizedValue D₀ (0 : Aux 0 →ₗ[ℝ] Y)) := fun y => by
    obtain ⟨w, hw⟩ := honto₀ y
    exact ⟨(0, w), by change (0 : Aux 0 →ₗ[ℝ] Y) 0 + D₀ w = y; rw [map_zero, zero_add, hw]⟩
  obtain ⟨Q₀, hQ₀⟩ := (hCorr W Y).2.2.2.2 D₀ hD₀ 0 (0 : Aux 0 →ₗ[ℝ] Y) hsurj₀
  letI : FiniteDimensional ℝ (operatorKernel D₀) := hD₀.2.1
  letI := stabilized_finite D₀ (0 : Aux 0 →ₗ[ℝ] Y) hD₀
  let cD : Centre D₀ :=
    { dim := 0
      aux := (0 : Aux 0 →ₗ[ℝ] Y)
      right := Q₀
      split := hQ₀
      basisK := DetFrame.push (DetFrame.push (orderedFrame m d) (fr t₀)) (kerEquivZero D₀)
      basisF := Module.finBasis ℝ (Aux 0) }
  have hopen : IsOpen cD.patch := ((hChart W Y).2.1 (p t₀) cD).2.1
  have hmem₀ : p t₀ ∈ cD.patch := cD.split.canCorrect
  have hnhds_patch : ∀ᶠ t in 𝓝 t₀, p t ∈ cD.patch :=
    p.continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem₀)
  -- Continuous family of moved frame vectors in the fixed finite-dimensional space `stabilizedKernel D₀ 0`
  let P₀ : (Aux 0 × W) →L[ℝ] (Aux 0 × W) := project (augmented D₀ cD.aux) (correct (augmented D₀ cD.aux) cD.right)
  have hP₀_mem : ∀ z : Aux 0 × W, P₀ z ∈ LinearMap.ker (stabilizedValue D₀ cD.aux) := fun z =>
    cD.split.canCorrect.split.project_mem z
  have hdim_eq : Module.finrank ℝ (Q m d) = Module.finrank ℝ (stabilizedKernel D₀ cD.aux) :=
    ((fr t₀).trans (kerEquivZero D₀)).finrank_eq
  let v : Interval → Fin (Module.finrank ℝ (stabilizedKernel D₀ cD.aux)) → stabilizedKernel D₀ cD.aux :=
    fun t i =>
      ⟨P₀ (0, (fr t (orderedFrame m d ((finCongr hdim_eq).symm i))).val),
        hP₀_mem _⟩
  have hv_cont : ∀ i, Continuous (fun t => v t i) := fun i => by
    refine Continuous.subtype_mk ?_ _
    exact P₀.continuous.comp (continuous_const.prod_mk (hfr _))
  -- The determinant `φ t = cD.basisK.det (v t)` is continuous in `t` and equals `1` at `t₀`
  let φ : Interval → ℝ := fun t => cD.basisK.det (v t)
  have hφ_cont : Continuous φ := by
    have hdet_eq : φ = fun t => Matrix.det (fun i j => cD.basisK.repr (v t j) i) := by
      funext t
      exact cD.basisK.det_apply (v t)
    rw [hdet_eq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hcoord_cont : Continuous (fun x : stabilizedKernel D₀ cD.aux => cD.basisK.repr x i) :=
      ((Finsupp.lapply i).comp cD.basisK.repr.toLinearMap).continuous_of_finiteDimensional
    exact hcoord_cont.comp (hv_cont j)
  have hv₀ : v t₀ = cD.basisK := by
    funext i
    apply Subtype.ext
    have hbasis : (cD.basisK i).val = (0, (fr t₀ (orderedFrame m d ((finCongr hdim_eq).symm i))).val) := by
      simp only [cD, DetFrame.push, Basis.reindex_apply, Basis.map_apply, kerEquivZero,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg (fun j => (0, (fr t₀ (orderedFrame m d j)).val)) (Fin.ext rfl)
    change P₀ (0, (fr t₀ (orderedFrame m d ((finCongr hdim_eq).symm i))).val) = (cD.basisK i).val
    rw [← hbasis]
    exact project_fix (A := augmented D₀ cD.aux) (Q := correct (augmented D₀ cD.aux) cD.right) (cD.basisK i).property
  have hφ₀ : 0 < φ t₀ := by
    change 0 < cD.basisK.det (v t₀)
    rw [hv₀, Basis.det_self]
    exact zero_lt_one
  have hnhds_pos : ∀ᶠ t in 𝓝 t₀, 0 < φ t :=
    hφ_cont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hφ₀)
  -- On `cD.patch ∩ {φ > 0}`, `cD.scale` is a positive multiple of `framedCoord`
  have hscale_pos : ∀ t (ht : p t ∈ cD.patch), 0 < φ t →
      ∀ x : determinantModel (p t).val,
        cD.scale ht (p t).property x = φ t * framedCoord (p t).val (p t).property (fr t) x := by
    intro t ht hφt x
    letI : FiniteDimensional ℝ (operatorKernel (p t).val) := (p t).property.2.1
    letI : FiniteDimensional ℝ (operatorCokernel (p t).val) := (p t).property.2.2
    letI := stabilized_finite (p t).val cD.aux (p t).property
    let a := DetFrame.push (orderedFrame m d) (fr t)
    let c := Module.finBasis ℝ (operatorCokernel (p t).val)
    let s := liftOfSurj (stabilizationProjection (p t).val cD.aux)
      (stabilizationProjection_onto (p t).val cD.aux (honto t))
    have honto_eq := (chartOnto_spec (p t).val cD.aux (p t).property ht.split.onto (honto t)).2.2
      a cD.basisF c s x
    rw [append_zero_eq_push (p t).val (p t).property a cD.basisF s] at honto_eq
    have hcf := coord_frameChange (DetFrame.push a (kerEquivZero (p t).val))
      (DetFrame.push cD.basisK (cD.move ht)) cD.basisF cD.basisF
      (stabilizationChart (p t).val cD.aux (p t).property ht.split.onto x)
    change coord (DetFrame.push cD.basisK (cD.move ht)) cD.basisF
      (stabilizationChart (p t).val cD.aux (p t).property ht.split.onto x) = _
    rw [hcf, honto_eq, Basis.det_self, mul_one, smul_eq_mul]
    congr 1
    -- Show `(DetFrame.push cD.basisK (cD.move ht)).det (DetFrame.push a (kerEquivZero (p t).val)) = φ t`
    have hdet_eq : (DetFrame.push cD.basisK (cD.move ht)).det (DetFrame.push a (kerEquivZero (p t).val)) =
        cD.basisK.det (v t) := by
      have h1 := det_push cD.basisK (DetFrame.push (DetFrame.push a (kerEquivZero (p t).val)) (cD.move ht).symm)
        (cD.move ht)
      rw [push_symm_push] at h1
      rw [h1]
      congr 1
      funext i
      apply Subtype.ext
      simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, kerEquivZero,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, a, v]
      exact congrArg (fun j => P₀ (0, (fr t (orderedFrame m d j)).val)) (Fin.ext rfl)
    exact hdet_eq
  classical
  let pt_in : Interval → cD.patch := fun t =>
    if ht : p t ∈ cD.patch then ⟨p t, ht⟩ else ⟨p t₀, hmem₀⟩
  have hconst : ∀ᶠ t in 𝓝 t₀, u t = cD.integralPoint (pt_in t, 1) := by
    filter_upwards [hnhds_patch, hnhds_pos] with t ht hφt
    simp only [pt_in, ht, ↓reduceDIte]
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply (cD.integer ht (p t).property).injective
    change (cD.integer ht (p t).property) (framedGen (p t).val (p t).property (fr t)) =
      (cD.integer ht (p t).property) ((cD.integer ht (p t).property).symm 1)
    rw [LinearEquiv.apply_symm_apply]
    exact centre_integer_eq_one_of_pos_scale cD ht (p t).property
      (framedCoord (p t).val (p t).property (fr t)) (φ t) hφt (hscale_pos t ht hφt)
  have hpt_cont : ContinuousAt pt_in t₀ := by
    refine continuousAt_subtype_mk (p.continuous.continuousAt.congr ?_)
    filter_upwards [hnhds_patch] with t ht
    simp only [pt_in, ht, ↓reduceDIte]
  have hci : Continuous cD.integralPoint :=
    continuous_iff_coinduced_le.mpr (le_iSup₂_of_le (p t₀) cD le_rfl)
  exact (hci.continuousAt.comp (hpt_cont.prod continuousAt_const)).congr
    (hconst.mono fun t ht => ht.symm)

end RealEdge

/-! ### Step 4: Final assembly -/

theorem proved : Constancy := by
  intro m d W Y _ _ _ _ _ _ J K f hD_cont hC_cont hfr_cont
  let h := determinantFamilyAnalysis.2.2.2
  let hPL : PathLifting := h.1
  let hCA : CompactAnalysis := h.2.1
  let hTL : TransportLaws hPL hCA := h.2.2
  let d₀ : Locus W Y := ⟨(f 0).D, (f 0).hD⟩
  let d₁ : Locus W Y := ⟨(f 1).D, (f 1).hD⟩
  let c₀ : Locus W Y := ⟨(f 0).C, (f 0).hC⟩
  let c₁ : Locus W Y := ⟨(f 1).C, (f 1).hC⟩
  let pD : Path d₀ d₁ :=
    { toFun := fun s => ⟨(f s).D, (f s).hD⟩
      continuous_toFun := hD_cont.subtype_mk _
      source' := rfl
      target' := rfl }
  let pC : Path c₀ c₁ :=
    { toFun := fun s => ⟨(f s).C, (f s).hC⟩
      continuous_toFun := hC_cont.subtype_mk _
      source' := rfl
      target' := rfl }
  let q₀ : Path d₀ c₀ := straightPath hCA d₀ c₀ (f 0).compact
  let q₁ : Path d₁ c₁ := straightPath hCA d₁ c₁ (f 1).compact
  -- Rectangle homotopy `H(s, t) = D_s + t (C_s - D_s)`
  let H : Interval × Interval → Locus W Y := fun p =>
    ⟨straight (f p.1).D (f p.1).C p.2,
      hCA (f p.1).D (f p.1).C (f p.1).hD (f p.1).compact p.2⟩
  have hH_cont : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    exact (hD_cont.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul
        ((hC_cont.comp continuous_fst).sub (hD_cont.comp continuous_fst)))
  have hhom : (pD.trans q₁).Homotopic (q₀.trans pC) :=
    rect_boundary_homotopic H hH_cont pD pC q₀ q₁
      (fun s => Subtype.ext (straight_zero _ _).symm)
      (fun s => Subtype.ext (straight_one _ _).symm)
      (fun t => rfl)
      (fun t => rfl)
  -- Commutative square of transports
  have hsq : (pathTransport hPL pD).trans (compactComparison hPL hCA d₁ c₁ (f 1).compact) =
      (compactComparison hPL hCA d₀ c₀ (f 0).compact).trans (pathTransport hPL pC) := by
    change (pathTransport hPL pD).trans (pathTransport hPL q₁) =
      (pathTransport hPL q₀).trans (pathTransport hPL pC)
    rw [← (hTL d₀ d₁ pD).1 c₁ q₁, ← (hTL d₀ c₀ q₀).1 c₁ pC]
    exact (hTL d₀ c₁ (pD.trans q₁)).2.1 (q₀.trans pC) hhom
  -- Transport along the complex edge preserves `complexGen`
  have hC_edge : pathTransport hPL pC (complexGen J K c₀.val c₀.property (f 0).linear) =
      complexGen J K c₁.val c₁.property (f 1).linear :=
    pathTransport_complex J K hPL pC (fun s => (f s).linear)
  -- Transport along the real edge preserves `framedGen`
  have hD_edge : pathTransport hPL pD (framedGen d₀.val d₀.property (f 0).frame) =
      framedGen d₁.val d₁.property (f 1).frame := by
    have hraw := pathTransport_framed_onto hPL pD (fun s => (f s).onto) (fun s => (f s).frame) hfr_cont
    have h0 : ((fun s => (f s).frame) 0).trans (LinearEquiv.ofEq
        (LinearMap.ker (pD 0).val.toLinearMap) (LinearMap.ker d₀.val.toLinearMap)
        (congrArg (fun x : Locus W Y => LinearMap.ker x.val.toLinearMap) pD.source)) = (f 0).frame := by
      ext q; rfl
    have h1 : ((fun s => (f s).frame) 1).trans (LinearEquiv.ofEq
        (LinearMap.ker (pD 1).val.toLinearMap) (LinearMap.ker d₁.val.toLinearMap)
        (congrArg (fun x : Locus W Y => LinearMap.ker x.val.toLinearMap) pD.target)) = (f 1).frame := by
      ext q; rfl
    rwa [h0, h1] at hraw
  -- Express `generator 1` as `value • framedGen` at `0` and `1`
  let a₀ : ModelAt m d := ModelAt.mk W Y J K (f 0)
  let a₁ : ModelAt m d := ModelAt.mk W Y J K (f 1)
  have hgen_eq : ∀ (a : ModelAt m d),
      a.generator 1 = a.value • framedGen a.M.D a.M.hD a.M.frame := by
    intro a
    apply (orientationTransport a.axis).injective
    apply (orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).injective
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul]
    have h1 : orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero
        (orientationTransport a.axis (framedGen a.M.D a.M.hD a.M.frame)) = 1 := by
      change orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero
        (orientationTransport a.axis ((orientationTransport a.axis).symm
          ((orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm 1))) = 1
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [h1, smul_eq_mul, mul_one]
    rfl
  -- Transport `a₀.generator 1` along `pD` gives `a₁.generator 1`
  have hgen_trans : pathTransport hPL pD (a₀.generator 1) = a₁.generator 1 := by
    have ha0 : a₀.generator 1 =
        (compactComparison hPL hCA d₀ c₀ (f 0).compact).symm
          (complexGen J K c₀.val c₀.property (f 0).linear) := rfl
    have ha1 : a₁.generator 1 =
        (compactComparison hPL hCA d₁ c₁ (f 1).compact).symm
          (complexGen J K c₁.val c₁.property (f 1).linear) := rfl
    rw [ha0, ha1]
    apply (compactComparison hPL hCA d₁ c₁ (f 1).compact).injective
    rw [LinearEquiv.apply_symm_apply]
    have hsq_app := LinearEquiv.congr_fun hsq
      ((compactComparison hPL hCA d₀ c₀ (f 0).compact).symm
        (complexGen J K c₀.val c₀.property (f 0).linear))
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hsq_app
    exact hsq_app.trans hC_edge
  -- Compare coefficients of `framedGen d₁.val d₁.property (f 1).frame`
  have hcoeff : a₀.value • framedGen d₁.val d₁.property (f 1).frame =
      a₁.value • framedGen d₁.val d₁.property (f 1).frame := by
    calc a₀.value • framedGen d₁.val d₁.property (f 1).frame
        = a₀.value • pathTransport hPL pD (framedGen d₀.val d₀.property (f 0).frame) := by
          rw [hD_edge]
      _ = pathTransport hPL pD (a₀.value • framedGen d₀.val d₀.property (f 0).frame) :=
          (LinearEquiv.map_smul (pathTransport hPL pD) _ _).symm
      _ = pathTransport hPL pD (a₀.generator 1) := by rw [← hgen_eq a₀]
      _ = a₁.generator 1 := hgen_trans
      _ = a₁.value • framedGen d₁.val d₁.property (f 1).frame := hgen_eq a₁
  have heval := congrArg (fun v =>
    orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero (orientationTransport a₁.axis v)) hcoeff
  have h1 : orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero
      (orientationTransport a₁.axis (framedGen d₁.val d₁.property (f 1).frame)) = 1 := by
    change orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero
      (orientationTransport a₁.axis ((orientationTransport a₁.axis).symm
        ((orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm 1))) = 1
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  dsimp only at heval
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_smul,
    h1, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at heval
  exact heval

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Constancy.Main

end
