import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarGeometry
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Complete

/-!
# The weighted tails do not depend on the chosen norm

Two choices of patches, tubes and cut define the same periodic sections of local class `W^{m,2}`
with weighted tails (Pardon, arXiv:1309.2370v6, C.4).  Far along the end the two tube coordinates
differ by a coefficient built from the logarithm of the cylinder, and on the remaining compact part
of the end the tube coordinate is obtained from the coordinates in target charts.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff Topology Manifold

variable {x : FloerOperatorDatum}

private theorem reflectFalse (y : PlaneCoord) : reflectAt false y = refl1 y := by
  ext i
  fin_cases i
  · show (reflectAt false y) 0 = refl1 y 0
    rw [refl1_zero]
    simp [reflectAt, planeDir]
  · show (reflectAt false y) 1 = refl1 y 1
    rw [refl1_one]
    simp [reflectAt, planeDir]
    ring

private theorem reflect_reflect (b : Bool) (y : PlaneCoord) : reflectAt b (reflectAt b y) = y := by
  cases b with
  | true => rfl
  | false => rw [reflectFalse, reflectFalse, refl1_refl1]

private theorem reflect_dist (b : Bool) (y z : PlaneCoord) :
    dist (reflectAt b y) (reflectAt b z) = dist y z := by
  cases b with
  | true => rfl
  | false => rw [reflectFalse, reflectFalse, refl1.dist_map]

private theorem reflect_add (b : Bool) (y : PlaneCoord) :
    reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
  cases b with
  | true => rfl
  | false =>
    have e1 : (y + planeDir 0) 1 = y 1 := by
      show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    simp only [reflectAt, Bool.false_eq_true, if_false, e1]
    abel

private theorem outward_reflect (b : Bool) (y : PlaneCoord) :
    x.raw.map.outward true (reflectAt b y) = x.raw.map.outward b y := by
  cases b with
  | true => rfl
  | false =>
    rw [reflectFalse]
    show x.raw.map.u ((refl1 y 0 : FloerTime), refl1 y 1) =
      x.raw.map.u ((y 0 : FloerTime), -(y 1))
    rw [refl1_zero, refl1_one]

/-- The outward map lies in the tube from a cut slightly inside the cut of the norm. -/
theorem inward (c : FloerNormChoice x.raw) (b : Bool) :
    ∃ M' < c.cut, ∀ y : PlaneCoord, M' ≤ y 1 →
      x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime) := by
  have huc := outward_cont x.raw.map b
  set O : Set PlaneCoord := {y | x.raw.map.outward b y ∈ (c.tube b).image (y 0 : FloerTime)}
    with hO
  have hOo : IsOpen O := (c.tube b).openImage.preimage (cont0.prod_mk huc)
  set Q : Set PlaneCoord := (fun t => pt t c.cut) '' Icc (0 : ℝ) 1 with hQ
  have hQc : IsCompact Q :=
    isCompact_Icc.image ((continuous_id.smul continuous_const).add continuous_const)
  have hQO : Q ⊆ O := by
    rintro _ ⟨t, _, rfl⟩
    exact c.inTube b _ (by rw [pt_one])
  obtain ⟨ε, hε, hsub⟩ := hQc.exists_thickening_subset_open hOo hQO
  refine ⟨c.cut - ε / 2, by linarith, fun y hy => ?_⟩
  rcases le_or_lt c.cut (y 1) with h1 | h1
  · exact c.inTube b y h1
  have hfr : pt (Int.fract (y 0)) (y 1) ∈ O := by
    refine hsub (Metric.mem_thickening_iff.2 ⟨pt (Int.fract (y 0)) c.cut,
      ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩)
    have e : pt (Int.fract (y 0)) (y 1) - pt (Int.fract (y 0)) c.cut =
        (y 1 - c.cut) • planeDir 1 := by
      simp only [pt, sub_smul]
      abel
    rw [dist_eq_norm, e, norm_smul]
    have : ‖(planeDir 1 : PlaneCoord)‖ = 1 := by simp [planeDir]
    rw [this, mul_one, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have ey : y = pt (Int.fract (y 0)) (y 1) + (⌊y 0⌋ : ℤ) • planeDir 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    ext i
    fin_cases i
    · show y 0 = pt (Int.fract (y 0)) (y 1) 0 + (⌊y 0⌋ : ℝ) * (planeDir 0 : PlaneCoord) 0
      rw [pt_zero]
      simp [planeDir, Int.fract_add_floor]
    · show y 1 = pt (Int.fract (y 0)) (y 1) 1 + (⌊y 0⌋ : ℝ) * (planeDir 0 : PlaneCoord) 1
      rw [pt_one]
      simp [planeDir]
  have hper : x.raw.map.outward b y = x.raw.map.outward b (pt (Int.fract (y 0)) (y 1)) := by
    conv_lhs => rw [ey]
    exact (outward_periodic x.raw.map b).zsmul _ _
  have ht : ((y 0 : ℝ) : FloerTime) = ((pt (Int.fract (y 0)) (y 1) 0 : ℝ) : FloerTime) := by
    rw [pt_zero]
    conv_lhs => rw [← Int.fract_add_floor (y 0)]
    have : ((⌊y 0⌋ : ℝ) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨⌊y 0⌋, by simp⟩
    rw [AddCircle.coe_add, this, add_zero]
  rw [hper, ht]
  exact hfr

/-- Near every point of the end inside the tube, the tube coordinates of a section of local class
`W^{m,2}` are of class `W^{m,2}`. -/
theorem tube_local {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k) (b : Bool)
    (B : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) (M' : ℝ)
    (hin : ∀ y : PlaneCoord, M' ≤ y 1 → x.raw.map.outward b y ∈ B.image (y 0 : FloerTime))
    (f : FloerAlong x.raw) (hf : x.raw.IsLocalSobolev m f)
    (z : PlaneCoord) (hz : z ∈ endStrip M') :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧ V ⊆ endStrip M' ∧
      ∀ j, IsChartSobolev V m 2 (fun y => x.raw.tubeExpr b B f y j) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  have hindex : chartMultiIndices m ⊆ chartMultiIndices x.raw.k := by
    intro ab hab
    rw [mem_multiIndices] at hab ⊢
    exact hab.trans hmk
  set p : x.raw.target.M := x.raw.map.outward b z with hp
  set ch := extChartAt x.raw.target.I p with hch
  set d := Module.finrank ℝ x.raw.target.E with hd
  set e : x.raw.target.E ≃L[ℝ] (Fin d → ℝ) :=
    (Module.finBasis ℝ x.raw.target.E).equivFun.toContinuousLinearEquiv with he
  have huc := outward_cont x.raw.map b
  have hS : IsOpen {y : PlaneCoord | x.raw.map.outward b y ∈ ch.source ∧ M' < y 1} :=
    ((isOpen_extChartAt_source (I := x.raw.target.I) p).preimage huc).inter
      (isOpen_lt continuous_const cont1)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨mem_extChartAt_source _, hz⟩
  have hclos : closedBall z (r / 2) ⊆
      {y : PlaneCoord | x.raw.map.outward b y ∈ ch.source ∧ M' < y 1} :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hcl : closure (ball (reflectAt b z) (r / 2)) ⊆ closedBall (reflectAt b z) (r / 2) :=
    closure_ball_subset_closedBall
  let P : FloerPatch x.raw :=
    { base := p
      dim := d
      frame := e
      region := ball (reflectAt b z) (r / 2)
      isOpen_region := isOpen_ball
      isCompact_closure :=
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl
      inPatch := fun w hw => by
        have h1 : reflectAt b w ∈ closedBall z (r / 2) := by
          have h2 := hcl hw
          rw [mem_closedBall] at h2 ⊢
          rwa [← reflect_reflect b z, reflect_dist]
        have h3 := (hclos h1).1
        rwa [← outward_reflect (x := x), reflect_reflect] at h3 }
  set w : PlaneCoord → Fin d → ℝ := fun y => e (ch (x.raw.map.outward b y)) with hw
  set g : PlaneCoord → Fin d → ℝ := fun y => P.expr f (reflectAt b y) with hg
  have hgS : ∀ i, IsChartSobolev (ball z (r / 2)) m 2 (fun y => g y i) := by
    intro i
    have h1 : IsChartSobolev (ball (reflectAt b z) (r / 2)) m 2 (fun y => P.expr f y i) := hf P i
    cases b with
    | true => exact h1
    | false =>
      have h2 := sobolev_refl isOpen_ball h1
      have eU : refl1 ⁻¹' ball (reflectAt false z) (r / 2) = ball z (r / 2) := by
        rw [reflectFalse]
        ext y
        simp only [mem_preimage, mem_ball, refl1.dist_map]
      rw [eU] at h2
      have eg : (fun y => g y i) = fun y => P.expr f (refl1 y) i := by
        funext y
        simp only [hg, reflectFalse]
      rw [eg]
      exact h2
  have hwk := coord_sobolev x.raw x.weighted.1 b p e z (r := r / 2) fun y hy => (hclos hy).1
  have hwS : ∀ i, IsChartSobolev (ball z (r / 2)) m 2 (fun y => w y i) := by
    intro i
    obtain ⟨G, hG⟩ := hwk i
    exact ⟨G, fun ab hab => hG ab (hindex hab)⟩
  have hwc : ContinuousOn w (closedBall z (r / 2)) := by
    refine e.continuous.comp_continuousOn ?_
    exact (continuousOn_extChartAt (I := x.raw.target.I) p).comp huc.continuousOn
      fun y hy => (hclos hy).1
  set D : Set (ℝ × (Fin d → ℝ)) := {u | e.symm u.2 ∈ ch.target} with hD
  have hDo : IsOpen D :=
    (isOpen_extChartAt_target (I := x.raw.target.I) p).preimage
      (e.symm.continuous.comp continuous_snd)
  set F : ℝ × (Fin d → ℝ) → ℝ × x.raw.target.M := fun u => (u.1, ch.symm (e.symm u.2)) with hF
  have hFc : ContinuousOn F D :=
    continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm (I := x.raw.target.I) p).comp
        (e.symm.continuous.comp continuous_snd).continuousOn fun u hu => hu)
  set W : Set (ℝ × (Fin d → ℝ)) := D ∩ F ⁻¹' {v | v.2 ∈ B.image (v.1 : FloerTime)} with hW
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hDo B.openImage
  set Ψ : ℝ × (Fin d → ℝ) → Fin B.n → ℝ := fun u =>
    B.log (u.1 : FloerTime) (ch.symm (e.symm u.2)) with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) x.raw.target.I ∞
        (fun u : ℝ × (Fin d → ℝ) => ch.symm (e.symm u.2)) W := by
      have hsymm := contMDiffOn_extChartAt_symm (I := x.raw.target.I) (n := ∞) p
      have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, x.raw.target.E) ∞
          (fun u : ℝ × (Fin d → ℝ) => e.symm u.2) W :=
        ((e.symm : (Fin d → ℝ) →L[ℝ] x.raw.target.E).contMDiff.comp contMDiff_snd).contMDiffOn
      exact hsymm.comp hlin fun u hu => hu.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℝ).prod x.raw.target.I) ∞
        (fun u => (u.1, ch.symm (e.symm u.2))) W := contMDiffOn_fst.prod_mk h1
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, Fin B.n → ℝ) ∞ Ψ W :=
      B.smoothLog.comp h2 fun u hu => hu.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact h3.contDiffOn
  set Φ : ℝ × (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin B.n → ℝ) :=
    fun u => fderiv ℝ (fun v => Ψ (u.1, v)) u.2 with hΦ
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hΨAt : ∀ u ∈ W, ContDiffAt ℝ ∞ Ψ u := fun u hu => hΨs.contDiffAt (hWo.mem_nhds hu)
  have hΦs : ContDiffOn ℝ ∞ Φ W := by
    refine ((hΨs.fderiv_of_isOpen hWo (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)))).congr ?_
    intro u hu
    exact ((((hΨAt u hu).differentiableAt hone).hasFDerivAt).comp u.2
      (hasFDerivAt_prod_mk_right (𝕜 := ℝ) u.1 u.2)).fderiv
  set K : Set (ℝ × (Fin d → ℝ)) := (fun y => (y 0, w y)) '' closedBall z (r / 2) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall z (r / 2)).image_of_continuousOn (cont0.continuousOn.prod hwc)
  have hmemW : ∀ (t : ℝ) (q : x.raw.target.M), q ∈ ch.source → q ∈ B.image (t : FloerTime) →
      (t, e (ch q)) ∈ W := by
    intro t q hq hqB
    refine ⟨?_, ?_⟩
    · show e.symm (e (ch q)) ∈ ch.target
      rw [e.symm_apply_apply]
      exact ch.map_source hq
    · show ch.symm (e.symm (e (ch q))) ∈ B.image (t : FloerTime)
      rw [e.symm_apply_apply, ch.left_inv hq]
      exact hqB
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmemW _ _ (hclos hy).1 (hin y (hclos hy).2.le)
  have hfin : (∑ i, chartSobolevENorm (ball z (r / 2)) m 2 (fun y => w y i)) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
    obtain ⟨G, hG⟩ := hwS i
    refine lt_of_le_of_lt (enorm_le_jet hG) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
    rw [jetPow_eq]
    exact (ENNReal.sum_lt_top.2 fun ab hab => sq_finite (hG ab hab).2).ne
  have hrel : IsChartRelCompact (ball z (r / 4)) (ball z (r / 2)) := by
    have h1 : closure (ball z (r / 4)) ⊆ closedBall z (r / 4) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall z (r / 4)).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨C, _, hC⟩ := Multiplier.linearMultiplier d d B.n m hm (ball z (r / 2))
    (ball z (r / 4)) isOpen_ball isOpen_ball hrel W K hWo hKc hKW Φ hΦs _ hfin
  have hres := (hC w g (hwc.mono ball_subset_closedBall)
    (fun y hy => ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl hgS).1
  have hsmall : ball z (r / 4) ⊆ closedBall z (r / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨ball z (r / 4), isOpen_ball, mem_ball_self (by linarith),
    fun y hy => (hclos (hsmall hy)).2, fun j => ?_⟩
  have heq : (fun y => Φ (y 0, w y) (g y) j) =ᵐ[volume.restrict (ball z (r / 4))]
      fun y => x.raw.tubeExpr b B f y j := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hq : x.raw.map.outward b y ∈ ch.source := (hclos (hsmall hy)).1
    have hqB : x.raw.map.outward b y ∈ B.image (y 0 : FloerTime) :=
      hin y (hclos (hsmall hy)).2.le
    have hlift : x.raw.liftMap (reflectAt b y) = x.raw.map.outward b y := outward_reflect b y
    have hΨd : DifferentiableAt ℝ (fun v => Ψ (y 0, v)) (w y) :=
      ((hΨAt _ (hmemW _ _ hq hqB)).differentiableAt hone).comp (w y)
        (hasFDerivAt_prod_mk_right (𝕜 := ℝ) (y 0) (w y)).differentiableAt
    have hev : B.log (y 0 : FloerTime) =ᶠ[𝓝 (x.raw.map.outward b y)]
        fun q => Ψ (y 0, e (ch q)) := by
      filter_upwards [(isOpen_extChartAt_source (I := x.raw.target.I) p).mem_nhds hq] with q hq'
      show B.log (y 0 : FloerTime) q = B.log (y 0 : FloerTime) (ch.symm (e.symm (e (ch q))))
      rw [e.symm_apply_apply, ch.left_inv hq']
    have h1 : HasMFDerivAt x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward b y)
        (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward b y)) := by
      refine (mdifferentiableAt_extChartAt (I := x.raw.target.I) (x := p) ?_).hasMFDerivAt
      rwa [extChartAt_source] at hq
    have h2 : HasMFDerivAt 𝓘(ℝ, x.raw.target.E) 𝓘(ℝ, Fin B.n → ℝ) (fun u => Ψ (y 0, e u))
        (ch (x.raw.map.outward b y))
        ((fderiv ℝ (fun v => Ψ (y 0, v)) (w y)).comp
          (e : x.raw.target.E →L[ℝ] (Fin d → ℝ))) := by
      rw [hasMFDerivAt_iff_hasFDerivAt]
      exact hΨd.hasFDerivAt.comp (ch (x.raw.map.outward b y))
        (e : x.raw.target.E →L[ℝ] (Fin d → ℝ)).hasFDerivAt
    have h3 := (h2.comp (x.raw.map.outward b y) h1).congr_of_eventuallyEq hev
    have h4 : x.raw.tubeExpr b B f y = Φ (y 0, w y) (g y) := by
      show mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log (y 0 : FloerTime))
          (x.raw.map.outward b y) (f (reflectAt b y)) =
        (fderiv ℝ (fun v => Ψ (y 0, v)) (w y))
          (e (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch
            (x.raw.liftMap (reflectAt b y)) (f (reflectAt b y))))
      rw [h3.mfderiv, hlift]
      rfl
    exact (congrFun h4 j).symm
  obtain ⟨G, hG⟩ := hres j
  exact ⟨G, fun ab hab => ⟨word_congr_left heq _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

/-- A periodic function which is locally of class `W^{m,2}` beyond a cut and has a weighted tail
beyond a larger cut has a weighted tail beyond every cut in between. -/
theorem tail_glue {n m : ℕ} {δ M' N R : ℝ} (hδ : 0 ≤ δ) (hM' : M' < N)
    (q : PlaneCoord → Fin n → ℝ) (hper : Function.Periodic q (planeDir 0))
    (hloc : ∀ z ∈ endStrip M', ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧ V ⊆ endStrip M' ∧
      ∀ j, IsChartSobolev V m 2 (fun y => q y j))
    (hfar : IsFloerTail m δ R q) (hNR : N ≤ R) : IsFloerTail m δ N q := by
  have hUo : IsOpen (endStrip M') := Seminorm.isOpen_endStrip' M'
  have hUe : ∀ (y : PlaneCoord) (k : ℤ), y + k • planeDir 0 ∈ endStrip M' ↔ y ∈ endStrip M' := by
    intro y k
    have : (y + k • planeDir 0) 1 = y 1 := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      show y 1 + (k : ℝ) * (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    simp only [endStrip, mem_setOf_eq, this]
  have h00 : (0, 0) ∈ chartMultiIndices m := by
    rw [mem_multiIndices]
    exact Nat.zero_le _
  have hqm : ∀ j, AEStronglyMeasurable (fun y => q y j) (volume.restrict (endStrip M')) := by
    intro j
    choose V hVo hzV hVU hVS using fun z : endStrip M' => hloc z.1 z.2
    obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
    haveI := hTc.to_subtype
    have hcov : endStrip M' ⊆ ⋃ i : T, V i.1 := by
      intro z hz
      have h1 : z ∈ ⋃ i, V i := mem_iUnion.2 ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
      rw [← hTu] at h1
      simpa only [iUnion_coe_set] using h1
    refine AEStronglyMeasurable.mono_set hcov (aestronglyMeasurable_iUnion_iff.2 fun i => ?_)
    obtain ⟨J, hJ⟩ := hVS i.1 j
    have h2 : (fun y => q y j) =ᵐ[volume.restrict (V i.1)] J (0, 0) := (hJ _ h00).1
    exact (hJ _ h00).2.1.congr h2.symm
  have hex : ∀ (j : Fin n) (ab : ℕ × ℕ), ∃ H : PlaneCoord → ℝ, ab ∈ chartMultiIndices m →
      Function.Periodic H (planeDir 0) ∧
        chartWeakDerivMulti (endStrip M') ab (fun y => q y j) H := by
    intro j ab
    by_cases hab : ab ∈ chartMultiIndices m
    · obtain ⟨g, hg⟩ := word_of_local hUo (fun y => q y j) (chartDirectionWord ab) (by
        intro z hz
        obtain ⟨V, hVo, hzV, hVU, hS⟩ := hloc z hz
        obtain ⟨J, hJ⟩ := hS j
        exact ⟨V, hVo, hzV, hVU, J ab, (hJ ab hab).1⟩)
      obtain ⟨g', hp, hg'⟩ := word_periodic hUo hUe (fun y => congrFun (hper y) j) _ g hg
        (fun y => ⌊y 0⌋) (fun y => by
          show ⌊(y + planeDir 0) 0⌋ = ⌊y 0⌋ + 1
          have : (y + planeDir 0) 0 = y 0 + 1 := by
            show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
            simp [planeDir]
          rw [this, Int.floor_add_one])
      exact ⟨g', fun _ => ⟨hp, hg'⟩⟩
    · exact ⟨0, fun h' => absurd h' hab⟩
  choose H hH using hex
  have hHm : ∀ j, ∀ ab ∈ chartMultiIndices m,
      AEStronglyMeasurable (H j ab) (volume.restrict (endStrip M')) := fun j ab hab =>
    word_aesm (hqm j) _ _ (hH j ab hab).2
  have hsub : endStrip N ⊆ endStrip M' := fun y hy => lt_trans hM' hy
  have hRsub : endStrip R ⊆ endStrip M' := fun y hy => hsub (lt_of_le_of_lt hNR hy)
  obtain ⟨G, hG, hGfin⟩ := hfar
  have hRo : IsOpen (endStrip R) := Seminorm.isOpen_endStrip' R
  have htail : ∀ j, ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod (R + 1), wsq δ (H j ab) y < ⊤ := by
    intro j ab hab
    have hs : endPeriod (R + 1) ⊆ endStrip R := fun y hy =>
      show R < y 1 by linarith [hy.2.2]
    have e : H j ab =ᵐ[volume.restrict (endStrip R)] G j ab :=
      word_unique hRo _ _ _ _ (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict hRo hUo hRsub _ _ _ (hH j ab hab).2) (hG j ab hab).1
    have h1 : ∫⁻ y in endPeriod (R + 1), wsq δ (H j ab) y =
        ∫⁻ y in endPeriod (R + 1), wsq δ (G j ab) y := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs e] with y hy
      simp only [wsq, hy]
    have h2 : endPeriod (R + 1) ⊆ endPeriod R := fun y hy =>
      ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
    rw [h1]
    refine lt_of_le_of_lt (lintegral_mono_set h2) (lt_of_le_of_lt ?_ hGfin)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod R,
        ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ j))
    exact Finset.single_le_sum
      (f := fun ab => ∫⁻ y in endPeriod R,
        ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) hab
  have hnear : ∀ j, ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in band N (R + 1), wsq δ (H j ab) y < ⊤ := by
    intro j ab hab
    set K1 : Set PlaneCoord := (fun u : ℝ × ℝ => pt u.1 u.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc N (R + 1))
      with hK1
    have hK1c : IsCompact K1 :=
      (isCompact_Icc.prod isCompact_Icc).image
        ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
    have hbK : band N (R + 1) ⊆ K1 := by
      rintro y ⟨h1, h2, h3, h4⟩
      refine ⟨(y 0, y 1), ⟨⟨h1, h2.le⟩, ⟨h3, h4.le⟩⟩, ?_⟩
      ext i
      fin_cases i
      · exact pt_zero _ _
      · exact pt_one _ _
    have hK1U : K1 ⊆ endStrip M' := by
      rintro _ ⟨u, hu, rfl⟩
      show M' < pt u.1 u.2 1
      rw [pt_one]
      exact lt_of_lt_of_le hM' hu.2.1
    have hfinK : ∫⁻ y in K1, ENNReal.ofReal ((H j ab y) ^ 2) < ⊤ := by
      refine hK1c.induction_on (p := fun s => ∫⁻ y in s, ENNReal.ofReal ((H j ab y) ^ 2) < ⊤)
        (by simp) (fun s t hst ht => lt_of_le_of_lt (lintegral_mono_set hst) ht)
        (fun s t hs ht => lt_of_le_of_lt (lintegral_union_le _ _ _)
          (ENNReal.add_lt_top.2 ⟨hs, ht⟩)) (fun u hu => ?_)
      obtain ⟨V, hVo, huV, hVU, hSv⟩ := hloc u (hK1U hu)
      obtain ⟨J, hJ⟩ := hSv j
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds huV), ?_⟩
      have e : H j ab =ᵐ[volume.restrict V] J ab :=
        word_unique hVo _ _ _ _
          (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict hVo hUo hVU _ _ _ (hH j ab hab).2) (hJ ab hab).1
      refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (sq_finite (hJ ab hab).2)
      filter_upwards [e] with y hy
      rw [hy]
    refine lt_of_le_of_lt (wsq_le_sq hδ (band_meas _ _) (s := R + 1)
      (fun y hy => hy.2.2.2.le) (H j ab)) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (lintegral_mono_set hbK) hfinK)
  refine ⟨H, fun j ab hab => ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict (Seminorm.isOpen_endStrip' N) hUo hsub _ _ _
    (hH j ab hab).2, (hH j ab hab).1, (hHm j ab hab).mono_measure
    (Measure.restrict_mono hsub le_rfl)⟩, ?_⟩
  refine ENNReal.sum_lt_top.2 fun j _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
  have hsplit : endPeriod N ⊆ band N (R + 1) ∪ endPeriod (R + 1) := by
    rintro y ⟨h1, h2, h3⟩
    rcases lt_or_le (y 1) (R + 1) with h4 | h4
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h4⟩
  refine lt_of_le_of_lt ((lintegral_mono_set hsplit).trans (lintegral_union_le _ _ _)) ?_
  exact ENNReal.add_lt_top.2 ⟨hnear j ab hab, htail j ab hab⟩

/-- The tube coordinates of an exactly periodic section are periodic. -/
private theorem tubeExpr_periodic (b : Bool)
    (B : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) (f : FloerAlong x.raw)
    (hf : Function.Periodic f (planeDir 0)) :
    Function.Periodic (x.raw.tubeExpr b B f) (planeDir 0) := by
  haveI := x.raw.target.σ.manifold
  intro y
  have key : ∀ (t t' : FloerTime) (q q' : x.raw.target.M) (v v' : x.raw.target.E),
      t = t' → q = q' → v = v' →
      (mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) q v : Fin B.n → ℝ) =
        mfderiv x.raw.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t') q' v' := by
    rintro t _ q _ v _ rfl rfl rfl
    rfl
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
    show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
    simp [planeDir]
  have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
    rw [e0]
    exact AddCircle.coe_add_period 1 (y 0)
  exact key _ _ _ _ _ _ ec (outward_periodic x.raw.map b y) (by rw [reflect_add]; exact hf _)

/-- The sections along the cylinder do not depend on the chosen patches, tubes and cut. -/
theorem alongSet_change (c c' : FloerNormChoice x.raw) (m : ℕ) (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {f : FloerAlong x.raw} (hf : f ∈ alongSet x c m) : f ∈ alongSet x c' m := by
  set g : FloerAlong x.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0) with hg
  have hgf : ∀ᵐ y : PlaneCoord, g y = f y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hf.1 n
    filter_upwards [h] with y hy
    exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
      simp [planeDir]
    show f (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]
    congr 1
    rw [neg_add, add_zsmul, neg_one_zsmul]
    abel
  have hgS := (alongSet_congr hf hgf).1
  suffices hg' : g ∈ alongSet x c' m from
    (alongSet_congr hg' (hgf.mono fun y hy => hy.symm)).1
  refine ⟨Eventually.of_forall hgp, hgS.2.1, fun b => ?_⟩
  obtain ⟨R, W, K, Φ, hcR, hc'R, hW, hK, hKW, hΦ, htail, hcont, hmem, hper, heq⟩ :=
    Bound.farGeometry x c c' m hm hmk b
  obtain ⟨C, -, hC⟩ := Bound.farWeightedMultiplier (c.tube b).n (c.tube b).n (c'.tube b).n m hm
    x.raw.δ c.cut R x.raw.small.2.1.le c.zero_le_cut hcR _ W K hW hK hKW Φ hΦ htail hcont hmem
    hper
  obtain ⟨hfar, -⟩ := hC _ _ (hgS.2.2 b) (fun y hy => heq g y hy)
  obtain ⟨M', hM', hin⟩ := inward c' b
  exact tail_glue x.raw.small.2.1.le hM' _ (tubeExpr_periodic b _ g hgp)
    (fun z hz => tube_local hm hmk b _ M' hin g hgS.2.1 z hz) hfar (by linarith)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

end
