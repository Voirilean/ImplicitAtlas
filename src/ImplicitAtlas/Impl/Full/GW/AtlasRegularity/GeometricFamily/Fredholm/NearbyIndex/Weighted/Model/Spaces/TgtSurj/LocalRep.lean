import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.Form
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Translate

/-!
# Local Continuity and Sobolev Regularity of `viewed g p reconstructedSec a`

Proves that for every patch `a : Patch g` and every `z₀ ∈ buffer g p a`, the pulled-back
`(0,1)`-form `viewed g p (reconstructedSec hg hp coreRep endRep) a` is continuous and
`W^{k-1,2}` on an open neighbourhood `W ∋ z₀`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
set_option synthInstance.maxHeartbeats 100000

set_option maxHeartbeats 2400000
set_option maxRecDepth 2000

private lemma exists_open_relCompact_mem {W : Set PlaneCoord} (hW : IsOpen W)
    {x : PlaneCoord} (hx : x ∈ W) :
    ∃ U : Set PlaneCoord, IsOpen U ∧ x ∈ U ∧ IsChartRelCompact U W := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW x hx
  refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self (by positivity), ?_, ?_⟩
  · exact (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  · exact closure_ball_subset_closedBall.trans
      ((closedBall_subset_ball (by linarith)).trans hsub)

/-! ### 1. Local Sobolev regularity of `coreRep` and `endRep` -/

lemma coreRep_sobolevLoc {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    (hae : ∀ a, t.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)] coreRep a)
    (a : (modelWeightedAtlasData hg hp).A) :
    IsChartSobolevLocVec ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)
      (g.D.k - 1) 2 (coreRep a) := by
  let D := (modelWeightedAtlasData hg hp).dummyData
  have ho := isOpen_puncturedCore hg hp a
  intro m W hW hrel
  have hs : IsChartSobolev (D.puncturedCore a) (g.D.k - 1) 2 (fun y => coreRep a y m) :=
    (aeInvariant (D.puncturedCore a) ho (g.D.k - 1) 2 isSobolevExponent_two
      (fun y => t.1 a y m) (fun y => coreRep a y m)
      ((hae a).mono fun y hy => congrFun hy m) (ht.1.2 a m)).1
  exact restrictChart ho hW (subset_closure.trans hrel.2) hs

lemma endRep_sobolevLoc {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hae : ∀ e, t.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] endRep e)
    (e : NodeEnd g p) :
    IsChartSobolevLocVec (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)
      (g.D.k - 1) 2 (endRep e) := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  let r := (D.endData e).region
  let wgt : ℝ := D.endWeight g.D.δ (1 / 2) e
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have h1 : 1 ≤ g.D.k - 1 := by omega
  refine localFromCover fun x hx => ?_
  let n : ℤ := ⌊x 0⌋
  let W : Set PlaneCoord := (fun y => y + intShift (-n)) ⁻¹' endWindow r
  have hW_open : IsOpen W := (isOpen_endWindow r).preimage (continuous_id.add continuous_const)
  have hxW : x ∈ W := by
    refine ⟨?_, ?_, (mem_strip_add_intShift r (-n) x).mpr hx⟩
    · simp only [PiLp.add_apply, intShift_apply_zero, Int.cast_neg]
      have := Int.floor_le (x 0); linarith
    · simp only [PiLp.add_apply, intShift_apply_zero, Int.cast_neg]
      have := Int.lt_floor_add_one (x 0); linarith
  have hW_sub : W ⊆ r.strip := fun y hy => (mem_strip_add_intShift r (-n) y).mp hy.2.2
  have htw_sob : IsChartSobolevVec W (g.D.k - 1) 2 (tgtWeighted D g.D.δ (1 / 2) t e) := by
    intro m
    have hwin := isChartSobolev_of_isEndSobolev_window h1 (ht.2.1 e m)
    have htr := (chartSobolev_translate (isOpen_endWindow r) (intShift (-n)) hwin).1
    have hper : (fun y => tgtWeighted D g.D.δ (1 / 2) t e (y + intShift (-n)) m) =ᵐ[volume.restrict W]
        (fun y => tgtWeighted D g.D.δ (1 / 2) t e y m) :=
      ae_restrict_of_ae_restrict_of_subset hW_sub (isEndPeriodic_intShift (ht.2.1 e m).1 (-n))
    exact (aeInvariant W hW_open (g.D.k - 1) 2 isSobolevExponent_two _ _ hper htr).1
  obtain ⟨U, hU_open, hxU, hU_rel⟩ := exists_open_relCompact_mem hW_open hxW
  let M : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
    fun y => Real.exp (-wgt * (y 1 - 1)) • (1 : Matrix _ _ ℝ)
  have hM_cd : ∀ d : ℕ, ContDiffOn ℝ d (fun y i j => M y i j) W := fun d => by
    have hproj : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hexp : ContDiff ℝ ∞ (fun y : PlaneCoord => Real.exp (-wgt * (y 1 - 1))) :=
      Real.contDiff_exp.comp (contDiff_const.mul (hproj.sub contDiff_const))
    refine (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_).of_le
      (WithTop.coe_le_coe.mpr le_top)
    by_cases hij : i = j
    · subst hij; simpa [M] using hexp.contDiffOn
    · simpa [M, Matrix.one_apply_ne hij] using (contDiffOn_const (c := (0 : ℝ)))
  obtain ⟨_, _, hmul⟩ := matrixMultiplier (G.UnitFrame (I := I)) W hW_open M hM_cd
    (g.D.k - 1) 2 isSobolevExponent_two U hU_open hU_rel
  have htw_U : IsChartSobolevVec U (g.D.k - 1) 2 (tgtWeighted D g.D.δ (1 / 2) t e) :=
    fun m => restrictChart hW_open hU_open (subset_closure.trans hU_rel.2) (htw_sob m)
  have hprod := (hmul (tgtWeighted D g.D.δ (1 / 2) t e) htw_U).1
  have hU_sub : U ⊆ r.strip := (subset_closure.trans hU_rel.2).trans hW_sub
  refine ⟨U, hxU, hU_open, fun m => ?_⟩
  have haeU : (fun y => (M y).mulVec (tgtWeighted D g.D.δ (1 / 2) t e y) m) =ᵐ[volume.restrict U]
      (fun y => endRep e y m) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU_sub (hae e)] with y hy
    have hdist : (D.endData e).region.distance y = y 1 - 1 := by
      change (EndDirection.region EndDirection.positive 1).distance y = y 1 - 1
      simp [EndDirection.region, CylinderRegion.distance]
    have h1 : (M y).mulVec (tgtWeighted D g.D.δ (1 / 2) t e y) m =
        Real.exp (-wgt * (y 1 - 1)) * (tgtWeighted D g.D.δ (1 / 2) t e y m) := by
      simp [M, Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h1, ← hy]
    simp only [tgtWeighted, Pi.smul_apply, smul_eq_mul, hdist, ← mul_assoc, ← Real.exp_add]
    change Real.exp (-wgt * (y 1 - 1) + wgt * (y 1 - 1)) * t.2 e y m = t.2 e y m
    ring_nf; simp
  exact (aeInvariant U hU_open (g.D.k - 1) 2 isSobolevExponent_two _ _ haeU (hprod m)).1

/-! ### 2. Smoothness of tangent derivative ratios and pullback matrices -/

lemma deriv_ratio_contDiffOn {I : Context} {g : G I} {p : g.D.P}
    {W V : Set PlaneCoord} {Φ : PlaneCoord → PlaneCoord}
    {f_a f_b : PlaneCoord → g.D.Riem p} {z₀ : PlaneCoord}
    (hW : IsOpen W) (hV : IsOpen V) (hz₀ : z₀ ∈ W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hmaps : MapsTo Φ W V)
    (hfa : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f_a W)
    (hfb : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f_b V)
    (hlift : ∀ y ∈ W, f_a y = f_b (Φ y))
    (v w : PlaneCoord) (hne : ∀ y ∈ W, g.deriv p f_b (Φ y) w ≠ 0) :
    ∃ W' : Set PlaneCoord, IsOpen W' ∧ z₀ ∈ W' ∧ W' ⊆ W ∧
      ContDiffOn ℝ ∞ (fun y => g.deriv p f_a y v / g.deriv p f_b (Φ y) w) W' := by
  let x₀ : g.D.Riem p := f_a z₀
  let e : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x₀
  let W' : Set PlaneCoord := W ∩ f_a ⁻¹' e.source
  let V' : Set PlaneCoord := V ∩ f_b ⁻¹' e.source
  have hW'_open : IsOpen W' := hfa.continuousOn.isOpen_inter_preimage hW e.open_source
  have hV'_open : IsOpen V' := hfb.continuousOn.isOpen_inter_preimage hV e.open_source
  have hz₀' : z₀ ∈ W' := ⟨hz₀, mem_chart_source ℂ x₀⟩
  have hfa_sm : ContDiffOn ℝ ∞ (e ∘ f_a) W' :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).comp (hfa.mono inter_subset_left) fun _ hy => hy.2)
  have hfb_sm : ContDiffOn ℝ ∞ (e ∘ f_b) V' :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x₀)).comp (hfb.mono inter_subset_left) fun _ hy => hy.2)
  let num : PlaneCoord → ℂ := fun y => fderiv ℝ (e ∘ f_a) y v
  let den : PlaneCoord → ℂ := fun y => fderiv ℝ (e ∘ f_b) (Φ y) w
  have hnum_sm : ContDiffOn ℝ ∞ num W' :=
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn (hfa_sm.fderiv_of_isOpen hW'_open (by simp))
  have hden_sm : ContDiffOn ℝ ∞ den W' :=
    (ContinuousLinearMap.apply ℝ ℂ w).contDiff.comp_contDiffOn
      ((hfb_sm.fderiv_of_isOpen hV'_open (by simp)).comp (hΦ.mono inter_subset_left)
        fun y hy => ⟨hmaps hy.1, by change f_b (Φ y) ∈ e.source; rw [← hlift y hy.1]; exact hy.2⟩)
  have heq : ∀ y ∈ W', g.deriv p f_a y v / g.deriv p f_b (Φ y) w = num y / den y ∧ den y ≠ 0 := by
    intro y hy
    let x := f_a y
    let e' : PartialHomeomorph (g.D.Riem p) ℂ := chartAt ℂ x
    have hx_e : x ∈ e.source := hy.2
    have hx_e' : x ∈ e'.source := mem_chart_source ℂ x
    have hch_holo : DifferentiableAt ℂ (e ∘ e'.symm) (e' x) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e'.symm (e' x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
          (e'.open_target.mem_nhds (e'.map_source hx_e'))
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (e'.symm (e' x)) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x₀)).contMDiffAt
          (e.open_source.mem_nhds (by rw [e'.left_inv hx_e']; exact hx_e))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp (e' x) h1)).differentiableAt (by simp)
    have hch_inv : DifferentiableAt ℂ (e' ∘ e.symm) (e x) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (e x) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x₀)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hx_e))
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e' (e.symm (e x)) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
          (e'.open_source.mem_nhds (by rw [e.left_inv hx_e]; exact hx_e'))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp (e x) h1)).differentiableAt (by simp)
    have hlam_ne : deriv (e ∘ e'.symm) (e' x) ≠ 0 := by
      have hcomp_id : ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) =ᶠ[𝓝 (e' x)] id := by
        have hmem : e' x ∈ (e'.symm.trans e).source :=
          ⟨e'.map_source hx_e', by change e'.symm (e' x) ∈ e.source; rw [e'.left_inv hx_e']; exact hx_e⟩
        filter_upwards [(e'.symm.trans e).open_source.mem_nhds hmem] with z hz
        have hz2 : e'.symm z ∈ e.source := hz.2
        change e' (e.symm (e (e'.symm z))) = z
        rw [e.left_inv hz2, e'.right_inv hz.1]
      have h1 : deriv ((e' ∘ e.symm) ∘ (e ∘ e'.symm)) (e' x) = 1 := by rw [hcomp_id.deriv_eq, deriv_id]
      have h2 := deriv_comp (e' x) (by simpa [Function.comp_def, e'.left_inv hx_e'] using hch_inv) hch_holo
      intro h0; rw [h0, mul_zero] at h2; exact one_ne_zero (h1.symm.trans h2)
    have hrel : ∀ (ff : PlaneCoord → g.D.Riem p) (U : Set PlaneCoord) (hU : IsOpen U) (q : PlaneCoord)
        (hq : q ∈ U) (hff : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ ff U) (hfx : ff q = x) (dir : PlaneCoord),
        fderiv ℝ (e ∘ ff) q dir = deriv (e ∘ e'.symm) (e' x) * g.deriv p ff q dir := by
      intro ff U hU q hq hff hfx dir
      have hmd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ff q :=
        (hff.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ff q = fderiv ℝ (e' ∘ ff) q := by
        rw [hmd.mfderiv]; simp [e', x, ← hfx, extChartAt, fderivWithin_univ, Function.comp_def]
      have hev : (e ∘ ff) =ᶠ[𝓝 q] ((e ∘ e'.symm) ∘ (e' ∘ ff)) := by
        filter_upwards [hmd.continuousAt (e'.open_source.mem_nhds (hfx ▸ hx_e'))] with z hz
        change e (ff z) = e (e'.symm (e' (ff z))); rw [e'.left_inv hz]
      have hd : DifferentiableAt ℝ (e' ∘ ff) q :=
        (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := x)).contMDiffAt
            (e'.open_source.mem_nhds (hfx ▸ hx_e'))).comp q
          (hff.contMDiffAt (hU.mem_nhds hq)) |> contMDiffAt_iff_contDiffAt.mp).differentiableAt (by simp)
      have hch_r : HasFDerivAt (e ∘ e'.symm)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x))).restrictScalars ℝ)
          (e' (ff q)) := by rw [hfx]; exact hch_holo.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      rw [hev.fderiv_eq, (hch_r.comp q hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
      change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (e ∘ e'.symm) (e' x)))
        ((fderiv ℝ (e' ∘ ff) q) dir) = _
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
      rw [← hmf, mul_comm]; rfl
    have hrel_a := hrel f_a W hW y hy.1 hfa rfl v
    have hrel_b := hrel f_b V hV (Φ y) (hmaps hy.1) hfb (hlift y hy.1).symm w
    have hden_ne : den y ≠ 0 := by
      change fderiv ℝ (e ∘ f_b) (Φ y) w ≠ 0
      rw [hrel_b]; exact mul_ne_zero hlam_ne (hne y hy.1)
    refine ⟨?_, hden_ne⟩
    change g.deriv p f_a y v / g.deriv p f_b (Φ y) w = fderiv ℝ (e ∘ f_a) y v / fderiv ℝ (e ∘ f_b) (Φ y) w
    rw [hrel_a, hrel_b, mul_div_mul_left _ _ hlam_ne]
  refine ⟨W', hW'_open, hz₀', inter_subset_left, ?_⟩
  have hdiv : ContDiffOn ℝ ∞ (fun y => num y / den y) W' := by
    simpa only [div_eq_mul_inv] using hnum_sm.mul (hden_sm.inv fun y hy => (heq y hy).2)
  exact hdiv.congr fun y hy => (heq y hy).1

/-! ### 3. Local continuity & Sobolev regularity from any smooth local representation -/

lemma viewed_sobolev_of_rep {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (sec : Sec g p) (a : Patch g) {z₀ : PlaneCoord} (hz₀ : InDom g p a z₀)
    {W V : Set PlaneCoord} {Φ Ψ : PlaneCoord → PlaneCoord}
    (hz₀W : z₀ ∈ W) (hT : Transition W V Φ Ψ)
    (f_b : PlaneCoord → g.D.Riem p) (hfb : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f_b V)
    (hlift : ∀ y ∈ W, lift g p a y = f_b (Φ y))
    (w₀ : PlaneCoord) (hne : ∀ y ∈ W, g.deriv p f_b (Φ y) w₀ ≠ 0)
    (triv : PlaneCoord → I.V ≃ₗ[ℝ] I.R)
    (htriv_sm : letI := I.J.ac.manifold
      ∀ v : I.R, ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨g.u p ((g.D.norm p).ν (lift g p a y)), (triv y).symm v⟩ : I.TX)) W)
    (u : PlaneCoord → I.R) (hu_cont : ContinuousOn u V)
    (hu_sob : IsChartSobolevLocVec V (g.D.k - 1) 2 u)
    (hread : ∀ y ∈ W, sec (lift g p a y) (g.deriv p f_b (Φ y) w₀) = (triv y).symm (u (Φ y)))
    (hanti : ∀ y ∈ W, ∀ v : ℂ,
      sec (lift g p a y) (Complex.I * v) = -I.J.ac.endo (g.u p ((g.D.norm p).ν (lift g p a y))) (sec (lift g p a y) v)) :
    ∃ W' : Set PlaneCoord, IsOpen W' ∧ z₀ ∈ W' ∧ W' ⊆ W ∧
      ContinuousOn (viewed g p sec a) W' ∧ IsChartSobolevVec W' (g.D.k - 1) 2 (viewed g p sec a) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have hfa_dom : ∃ Ua, IsOpen Ua ∧ z₀ ∈ Ua ∧ ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p a) Ua := by
    cases a with
    | inl i => exact ⟨disk 2, Metric.isOpen_ball, hz₀, (hg.2.1.2 p hp).2.2.2.1 i |>.1⟩
    | inr jb => exact ⟨wide (p.1 jb.1), wide_isOpen _, valid_mem_wide hz₀, (((hg.2.2.1.2 p hp).2.2 jb.1).2.2.2 jb.2).1⟩
  obtain ⟨Ua, hUa_open, hz₀Ua, hfa_sm⟩ := hfa_dom
  obtain ⟨Ufr, hUfr_open, hz₀Ufr, hFfr⟩ := patch_bundle_smooth hg hp a hz₀
  let W0 := W ∩ Ua ∩ Ufr
  have hW0_open : IsOpen W0 := (hT.1.inter hUa_open).inter hUfr_open
  have hz₀W0 : z₀ ∈ W0 := ⟨⟨hz₀W, hz₀Ua⟩, hz₀Ufr⟩
  obtain ⟨W1, hW1_open, hz₀W1, hW1W0, hrat0⟩ := deriv_ratio_contDiffOn hW0_open hT.2.1 hz₀W0
    (hT.2.2.2.2.2.2.1.mono fun _ h => h.1.1) (fun _ h => hT.2.2.1 h.1.1)
    (hfa_sm.mono fun _ h => h.1.2) hfb (fun y hy => hlift y hy.1.1) (planeDir 0) w₀ (fun y hy => hne y hy.1.1)
  obtain ⟨W2, hW2_open, hz₀W2, hW2W1, hrat1⟩ := deriv_ratio_contDiffOn hW1_open hT.2.1 hz₀W1
    (hT.2.2.2.2.2.2.1.mono fun _ h => (hW1W0 h).1.1) (fun _ h => hT.2.2.1 (hW1W0 h).1.1)
    (hfa_sm.mono fun _ h => (hW1W0 h).1.2) hfb (fun y hy => hlift y (hW1W0 hy).1.1) (planeDir 1) w₀
    (fun y hy => hne y (hW1W0 hy).1.1)
  have hrat_sm : ∀ d : Fin 2, ContDiffOn ℝ ∞ (fun y => g.deriv p (lift g p a) y (planeDir d) / g.deriv p f_b (Φ y) w₀) W2 := by
    intro d; fin_cases d; exact hrat0.mono hW2W1; exact hrat1
  let ua : PlaneCoord → I.X := fun y => g.u p ((g.D.norm p).ν (lift g p a y))
  let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (ua z₀)
  have hua_cont : ContinuousOn ua W2 :=
    ((hg.2.2.2.2.1.2.2 p hp).1.comp_contMDiffOn (hfa_sm.mono fun y hy => (hW1W0 (hW2W1 hy)).1.2)).continuousOn
  let W3 : Set PlaneCoord := W2 ∩ ua ⁻¹' tr.baseSet
  have hW3_open : IsOpen W3 := hua_cont.isOpen_inter_preimage hW2_open tr.open_baseSet
  have hz₀W3 : z₀ ∈ W3 := ⟨hz₀W2, mem_chart_source I.V (ua z₀)⟩
  have hW3W : W3 ⊆ W := fun _ hy => (hW1W0 (hW2W1 hy.1)).1.1
  have hW3Ufr : W3 ⊆ Ufr := fun _ hy => (hW1W0 (hW2W1 hy.1)).2
  haveI : T2Space I.V := ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)), Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [Metric.mem_ball, dist_comm] at hzx
    rw [Metric.mem_ball] at hzy
    linarith⟩
  let e0 : I.V ≃ₗ[ℝ] I.R := stdFrame I
  have htr_sm : ContMDiffOn 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞ (fun t : I.TX => (tr t).2) tr.source :=
    contMDiff_snd.comp_contMDiffOn (Trivialization.contMDiffOn (IB := 𝓘(ℝ, I.V)) (n := ∞) tr)
  let A_mat : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y =>
    Matrix.of fun k j => e0 ((tr (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)).2) k
  have hA_sm : ∀ k j, ContDiffOn ℝ ∞ (fun y => A_mat y k j) W3 := fun k j => by
    have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)) W3 :=
      hFfr.comp (contDiff_id.prod contDiff_const).contMDiff.contMDiffOn fun y hy => ⟨hW3Ufr hy, mem_univ _⟩
    have hvec : ContDiffOn ℝ ∞
        (fun y => (tr (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)).2) W3 :=
      (htr_sm.comp hsec fun _ hy => hy.2).contDiffOn
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) k).contDiff.comp_contDiffOn
      (e0.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hvec)
  have hA_mulVec : ∀ y (hy : y ∈ W3), ∀ w : I.R,
      (A_mat y).mulVec w = e0 ((tr.linearEquivAt ℝ (ua y) hy.2) ((frame g p a y).symm w)) := by
    intro y hy w
    let L : I.R →ₗ[ℝ] I.R := e0.toLinearMap.comp
      ((tr.linearEquivAt ℝ (ua y) hy.2).toLinearMap.comp (frame g p a y).symm.toLinearMap)
    ext k
    have hw : w = ∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    change _ = L (∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R)) k
    rw [map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  have hA_det : ∀ y ∈ W3, (A_mat y).det ≠ 0 := fun y hy => by
    let eL : I.R ≃ₗ[ℝ] I.R := (frame g p a y).symm.trans ((tr.linearEquivAt ℝ (ua y) hy.2).trans e0)
    have hEq : A_mat y = LinearMap.toMatrix' eL.toLinearMap := by
      ext k j
      have h1 : (Pi.single j (1 : ℝ) : I.R) = fun j' => if j' = j then 1 else 0 := by
        ext j'; simp [Pi.single_apply, eq_comm]
      simp only [A_mat, Matrix.of_apply, LinearMap.toMatrix'_apply, eL, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, h1]
      rfl
    rw [hEq, LinearMap.det_toMatrix']
    intro h0
    have h1 : LinearMap.det (eL.toLinearMap.comp eL.symm.toLinearMap) = 1 := by
      have : eL.toLinearMap.comp eL.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hframe_vec_sm : ∀ (s : PlaneCoord → I.V),
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ (fun y => (⟨ua y, s y⟩ : I.TX)) W3 →
      ∀ k : Component I, ContDiffOn ℝ ∞ (fun y => frame g p a y (s y) k) W3 := by
    intro s hs k
    let v : PlaneCoord → I.R := fun y => e0 ((tr (⟨ua y, s y⟩ : I.TX)).2)
    have hv_sm : ∀ j, ContDiffOn ℝ ∞ (fun y => v y j) W3 := fun j => by
      have hvec : ContDiffOn ℝ ∞ (fun y => (tr (⟨ua y, s y⟩ : I.TX)).2) W3 :=
        (htr_sm.comp hs fun _ hy => hy.2).contDiffOn
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) j).contDiff.comp_contDiffOn
        (e0.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hvec)
    have hinv_sm : ∀ j, ContDiffOn ℝ ∞ (fun y => (A_mat y)⁻¹ k j) W3 :=
      fun j => matrix_inv_contDiffOn hA_sm hA_det k j
    have hsum : ContDiffOn ℝ ∞ (fun y => ∑ j, (A_mat y)⁻¹ k j * v y j) W3 :=
      ContDiffOn.sum fun j _ => (hinv_sm j).mul (hv_sm j)
    refine hsum.congr fun y hy => ?_
    have h1 : (A_mat y).mulVec (frame g p a y (s y)) = v y := by
      rw [hA_mulVec y hy, LinearEquiv.symm_apply_apply]; rfl
    have h2 : (A_mat y)⁻¹.mulVec (v y) = frame g p a y (s y) := by
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA_det y hy)),
        Matrix.one_mulVec]
    exact (congrFun h2 k).symm
  let M_sq : PlaneCoord → Matrix (Row I) (Row I) ℝ := fun y =>
    Matrix.of fun r c => if c.1 = 0 then
      frame g p a y (complexEndo I (ua y)
        (g.deriv p (lift g p a) y (planeDir r.1) / g.deriv p f_b (Φ y) w₀)
        ((triv y).symm (Pi.single c.2 1))) r.2
    else 0
  have hM_sm : ContDiffOn ℝ ∞ (fun y r c => M_sq y r c) W3 := by
    rw [contDiffOn_pi]; intro r; rw [contDiffOn_pi]; intro c
    by_cases hc : c.1 = 0
    · simp only [M_sq, Matrix.of_apply, hc, ↓reduceIte]
      have hs1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
          (fun y => (⟨ua y, (triv y).symm (Pi.single c.2 1)⟩ : I.TX)) W3 :=
        (htriv_sm (Pi.single c.2 1)).mono hW3W
      have hs2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
          (fun y => (⟨ua y, I.J.ac.endo (ua y) ((triv y).symm (Pi.single c.2 1))⟩ : I.TX)) W3 :=
        I.J.smooth.comp_contMDiffOn hs1
      have hre : ContDiffOn ℝ ∞ (fun y => (g.deriv p (lift g p a) y (planeDir r.1) / g.deriv p f_b (Φ y) w₀).re) W3 :=
        Complex.reCLM.contDiff.comp_contDiffOn ((hrat_sm r.1).mono (inter_subset_left : W3 ⊆ W2))
      have him : ContDiffOn ℝ ∞ (fun y => (g.deriv p (lift g p a) y (planeDir r.1) / g.deriv p f_b (Φ y) w₀).im) W3 :=
        Complex.imCLM.contDiff.comp_contDiffOn ((hrat_sm r.1).mono (inter_subset_left : W3 ⊆ W2))
      have hcomb := (hre.mul (hframe_vec_sm _ hs1 r.2)).sub (him.mul (hframe_vec_sm _ hs2 r.2))
      refine hcomb.congr fun y _ => ?_
      simp [complexEndo_apply, map_sub, _root_.map_smul]
    · simpa [M_sq, hc] using (contDiffOn_const (c := (0 : ℝ)))
  let u_pad : PlaneCoord → Vec I := fun y r => if r.1 = 0 then u y r.2 else 0
  have hu_pad_cont : ContinuousOn u_pad V := continuousOn_pi.mpr fun r => by
    by_cases hr : r.1 = 0
    · simpa [u_pad, hr] using (continuousOn_pi.mp hu_cont r.2)
    · simpa [u_pad, hr] using continuousOn_const
  have hu_pad_sob : IsChartSobolevLocVec V (g.D.k - 1) 2 u_pad := fun r U hU hrel => by
    by_cases hr : r.1 = 0
    · simpa [u_pad, hr] using hu_sob r.2 U hU hrel
    · have h0 : (fun y => u_pad y r) = fun _ => (0 : ℝ) := by funext y; simp [u_pad, hr]
      rw [h0]
      exact ⟨fun _ _ => 0, fun ab _ => ⟨by
        have : ∀ w : List PlaneCoord, chartWeakDerivWord U w (fun _ => (0 : ℝ)) (fun _ => 0) := fun w => by
          induction w with
          | nil => exact EventuallyEq.rfl
          | cons d w ih => exact ⟨fun _ => 0, ih,
              fun _ _ => ⟨univ, Filter.univ_mem, integrableOn_zero⟩,
              fun _ _ => ⟨univ, Filter.univ_mem, integrableOn_zero⟩,
              fun φ _ => by simp⟩
        exact this _, Memℒp.zero⟩⟩
  have hviewed_eq : EqOn (viewed g p sec a) (fun y => (M_sq y).mulVec (u_pad (Φ y))) W3 := fun y hy => by
    ext r
    dsimp only
    have hmul : (M_sq y).mulVec (u_pad (Φ y)) r =
        ∑ j : Component I, M_sq y r (0, j) * u (Φ y) j := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, u_pad]
      simp [M_sq]
    rw [hmul]
    have hlin : ∑ j : Component I, M_sq y r (0, j) * u (Φ y) j =
        frame g p a y (complexEndo I (ua y)
          (g.deriv p (lift g p a) y (planeDir r.1) / g.deriv p f_b (Φ y) w₀)
          ((triv y).symm (u (Φ y)))) r.2 := by
      have hu_exp : u (Φ y) = ∑ j : Component I, u (Φ y) j • (Pi.single j (1 : ℝ) : I.R) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu_exp, map_sum, map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [M_sq, _root_.map_smul, mul_comm]
    rw [hlin, ← hread y (hW3W hy), ← complexEndo_antilinear I (ua y) (sec (lift g p a y)) (hanti y (hW3W hy)),
      div_mul_cancel₀ _ (hne y (hW3W hy))]
    rfl
  have hT3 := shrink_transition hT hW3_open hW3W
  obtain ⟨hW3o, hV3o, hΦ3, hΨ3, hl3, hr3, hdΦ3, hdΨ3⟩ := hT3
  have him3 : Φ '' W3 = V ∩ Ψ ⁻¹' W3 :=
    Set.Subset.antisymm hΦ3.image_subset fun y hy => ⟨Ψ y, hΨ3 hy, hr3 hy⟩
  have hinv3 : HasSmoothChartInverse W3 Φ := by
    rw [HasSmoothChartInverse, him3]
    exact ⟨hV3o, Ψ, fun n => (contDiffOn_infty.mp hdΨ3) n, hl3⟩
  obtain ⟨W', hW'_open, hz₀W', hrel3⟩ := exists_open_relCompact_mem hW3_open hz₀W3
  obtain ⟨_, _, T, hT_open, hrelT, _, hpull⟩ := pullback (Row I) W3 (V ∩ Ψ ⁻¹' W3) hW3o hV3o Φ
    (fun n => (contDiffOn_infty.mp hdΦ3) n) hΦ3 hinv3 (g.D.k - 1) 2 isSobolevExponent_two W' hW'_open hrel3
  obtain ⟨_, _, hmul_op⟩ := matrixMultiplier (Row I) W3 hW3o M_sq
    (fun n => (contDiffOn_infty.mp hM_sm) n) (g.D.k - 1) 2 isSobolevExponent_two W' hW'_open hrel3
  have hprod := (hmul_op _ (hpull u_pad fun i => hu_pad_sob i T hT_open
    ⟨hrelT.1, hrelT.2.trans inter_subset_left⟩).1).1
  have hW'W3 : W' ⊆ W3 := subset_closure.trans hrel3.2
  have hcont_prod : ContinuousOn (fun y => (M_sq y).mulVec (u_pad (Φ y))) W' := by
    refine continuousOn_pi.mpr fun r => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum _ fun c _ =>
      ((continuousOn_pi.mp (continuousOn_pi.mp hM_sm.continuousOn r) c).mono hW'W3).mul
        ((continuousOn_pi.mp (hu_pad_cont.comp (hdΦ3.continuousOn.mono hW'W3)
          fun _ hy => (hΦ3 (hW'W3 hy)).1) c))
  refine ⟨W', hW'_open, hz₀W', hW'W3.trans hW3W,
    hcont_prod.congr (hviewed_eq.mono hW'W3), fun r => ?_⟩
  have hae' : (fun y => (M_sq y).mulVec (u_pad (Φ y)) r) =ᵐ[volume.restrict W']
      (fun y => viewed g p sec a y r) :=
    (ae_restrict_iff' hW'_open.measurableSet).mpr
      (ae_of_all _ fun y hy => (congrFun (hviewed_eq (hW'W3 hy)) r).symm)
  exact (aeInvariant W' hW'_open (g.D.k - 1) 2 isSobolevExponent_two _ _ hae' (hprod r)).1

/-! ### 4. Main local Sobolev theorem on every patch buffer -/

theorem viewed_local_sobolev {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcore_cont : ∀ c, ContinuousOn (coreRep c) ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c))
    (hcore_ae : ∀ c, t.1 c =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c)] coreRep c)
    (hcore_compat : ∀ c d y, y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore c →
      ((modelWeightedAtlasData hg hp).S.chart c).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart d).source →
      (modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore d →
      coreRep d ((modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans c d (((modelWeightedAtlasData hg hp).S.chart c).symm y)).mulVec
          (coreRep c y))
    (hend_cont : ∀ e, ContinuousOn (endRep e) (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip))
    (hend_per : ∀ e y, y ∈ (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) →
      endRep e (y + planeDir 0) = endRep e y)
    (hend_ae : ∀ e, t.2 e =ᵐ[volume.restrict (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)] endRep e)
    (hcollar : ∀ e y, y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar →
      coreRep ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
        (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
      (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec (endRep e y))
    (a : Patch g) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ buffer g p a) :
    let sec := reconstructedSec hg hp coreRep endRep
    ∃ W : Set PlaneCoord, IsOpen W ∧ z₀ ∈ W ∧
      ContinuousOn (viewed g p sec a) W ∧ IsChartSobolevVec W (g.D.k - 1) 2 (viewed g p sec a) := by
  intro sec
  letI := I.J.ac.manifold
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  have ha_dom : InDom g p a z₀ := by cases a <;> exact hz₀
  have hreg : ((g.D.norm p).ν (lift g p a z₀)).val ∈ g.D.reg := buffer_mem_reg hg hp a hz₀
  have hfa_data : ∃ Ua, IsOpen Ua ∧ z₀ ∈ Ua ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p a) Ua ∧
      Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p a) z₀) := by
    cases a with
    | inl i => exact ⟨disk 2, Metric.isOpen_ball, hz₀, (hg.2.1.2 p hp).2.2.2.1 i |>.1,
        ((hg.2.1.2 p hp).2.2.2.1 i |>.2 z₀ hz₀).2⟩
    | inr jb => exact ⟨wide (p.1 jb.1), wide_isOpen _, valid_mem_wide hz₀,
        (((hg.2.2.1.2 p hp).2.2 jb.1).2.2.2 jb.2).1,
        ((((hg.2.2.1.2 p hp).2.2 jb.1).2.2.2 jb.2).2 z₀ (valid_mem_wide hz₀)).2.2.1⟩
  obtain ⟨Ua, hUa_open, hz₀Ua, hfa_sm, hfa_bij⟩ := hfa_data
  by_cases hexc : lift g p a z₀ ∈ D.excisedSurf
  · rcases mem_iUnion.mp hexc with ⟨e, y_exc, hy_exc, hyeq⟩
    have hreg_exc : ((g.D.norm p).ν ((A.S.chart (A.endGeom e).chartIdx).symm y_exc)).val ∈ g.D.reg := by
      have hyeq' : (A.S.chart (A.endGeom e).chartIdx).symm y_exc = lift g p a z₀ := hyeq
      rw [hyeq']; exact hreg
    obtain ⟨y₀, hy₀_strip, hy₀_eq⟩ := A.excised_subset_end e y_exc hy_exc hreg_exc
    have hlift0 : lift g p a z₀ = g.c.cyl p e.1.1 e.1.2 y₀ := hyeq.symm.trans hy₀_eq
    have hstrip_open : IsOpen (D.endData e).region.strip := (D.endData e).region.isOpen_strip
    have hstrip_wide : (D.endData e).region.strip ⊆ wide (p.1 e.1.1) := fun y hy =>
      valid_mem_wide ⟨by linarith [(mem_endStrip_iff hg hp e y).mp hy], Or.inl e.2⟩
    have hfb_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p e.1.1 e.1.2)
        (D.endData e).region.strip :=
      ((((hg.2.2.1.2 p hp).2.2 e.1.1).2.2.2 e.1.2).1).mono hstrip_wide
    have hfb_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y₀) :=
      ((((hg.2.2.1.2 p hp).2.2 e.1.1).2.2.2 e.1.2).2 y₀ (hstrip_wide hy₀_strip)).2.2.1
    obtain ⟨W, V, Φ, Ψ, hz₀W, _, hVsub, hΦz₀, hT, hlift, _⟩ :=
      build_transition hUa_open hz₀Ua hfa_sm hfa_bij hstrip_open hy₀_strip hfb_sm hfb_bij hlift0
    obtain ⟨Ub, hUb_open, hy₀Ub, hFb⟩ := patch_bundle_smooth hg hp (.inr e.1)
      (show valid (p.1 e.1.1) (y₀ 1) from ⟨by linarith [(mem_endStrip_iff hg hp e y₀).mp hy₀_strip], Or.inl e.2⟩)
    let W1 := W ∩ Φ ⁻¹' Ub
    have hW1_open : IsOpen W1 := hT.2.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage hT.1 hUb_open
    have hz₀W1 : z₀ ∈ W1 := ⟨hz₀W, by change Φ z₀ ∈ Ub; rw [hΦz₀]; exact hy₀Ub⟩
    have hT1 := shrink_transition hT hW1_open inter_subset_left
    have hV1sub : V ∩ Ψ ⁻¹' W1 ⊆ (D.endData e).region.strip := inter_subset_left.trans hVsub
    obtain ⟨W', hW'_open, hz₀W', _, hcont, hsob⟩ := viewed_sobolev_of_rep hg hp sec a ha_dom hz₀W1 hT1
      (g.c.cyl p e.1.1 e.1.2) (hfb_sm.mono hV1sub) (fun y hy => hlift y hy.1)
      (planeDir 1) (fun y hy => deriv_cyl_ne_zero hg hp e (by linarith [(mem_endStrip_iff hg hp e (Φ y)).mp (hVsub (hT.2.2.1 hy.1))]))
      (fun y => frame g p (.inr e.1) (Φ y))
      (fun v => (hFb.comp ((hT1.2.2.2.2.2.2.1.prod (contDiffOn_const (c := v))).contMDiffOn)
        fun y hy => ⟨hy.2, mem_univ _⟩).congr fun y hy => by rw [hlift y hy.1]; rfl)
      (endRep e) ((hend_cont e).mono hV1sub) (sobolev_restrict (endRep_sobolevLoc hg hp ht hend_ae e) hV1sub)
      (fun y hy => by
        have hread := reconstructedSec_end_readout hg hp hcore_compat hend_per hcollar e
          (hVsub (hT.2.2.1 hy.1))
        dsimp only; rw [hlift y hy.1]
        apply (frame g p (.inr e.1) (Φ y)).injective
        rw [LinearEquiv.apply_symm_apply]; exact hread)
      (fun y _ v => (reconstructedSec_admiss hg hp coreRep endRep (lift g p a y)).2 v)
    exact ⟨W', hW'_open, hz₀W', hcont, hsob⟩
  · obtain ⟨c, hc_src, hc_core⟩ := modelCore_cover hg hp (lift g p a z₀)
    have hc_pc : A.S.chart c (lift g p a z₀) ∈ D.puncturedCore c :=
      ⟨hc_core, by change (A.S.chart c).symm (A.S.chart c (lift g p a z₀)) ∉ D.excisedSurf; rwa [(A.S.chart c).left_inv hc_src]⟩
    have hpc_open : IsOpen (D.puncturedCore c) := isOpen_puncturedCore hg hp c
    have hpc_tgt : D.puncturedCore c ⊆ (A.S.chart c).target :=
      fun _ hy => (subset_closure.trans (modelCore_relCompact hg hp c).2) hy.1
    have hfb_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (A.S.chart c).symm (D.puncturedCore c) :=
      (A.contMDiffOn_symm c).mono hpc_tgt
    have hfb_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (A.S.chart c).symm
        (A.S.chart c (lift g p a z₀))) :=
      modelChart_symm_bijective_mfderiv hg hp c (hpc_tgt hc_pc)
    have hlift0 : lift g p a z₀ = (A.S.chart c).symm (A.S.chart c (lift g p a z₀)) :=
      ((A.S.chart c).left_inv hc_src).symm
    obtain ⟨W, V, Φ, Ψ, hz₀W, _, hVsub, _, hT, hlift, _⟩ :=
      build_transition hUa_open hz₀Ua hfa_sm hfa_bij hpc_open hc_pc hfb_sm hfb_bij hlift0
    obtain ⟨W', hW'_open, hz₀W', _, hcont, hsob⟩ := viewed_sobolev_of_rep hg hp sec a ha_dom hz₀W hT
      (A.S.chart c).symm (hfb_sm.mono hVsub) hlift (planeDir 0)
      (fun y hy => by
        have hsrc : (A.S.chart c).symm (Φ y) ∈ (A.S.chart c).source := (A.S.chart c).map_target (hpc_tgt (hVsub (hT.2.2.1 hy)))
        have hne := A.tgtVec_ne c _ hsrc
        have hr : (A.S.chart c) ((A.S.chart c).symm (Φ y)) = Φ y := (A.S.chart c).right_inv (hpc_tgt (hVsub (hT.2.2.1 hy)))
        change g.deriv p (A.S.chart c).symm ((A.S.chart c) ((A.S.chart c).symm (Φ y))) (planeDir 0) ≠ 0 at hne
        rwa [hr] at hne)
      (fun y => A.tgtTriv c (lift g p a y))
      (fun v => ((A.tgtTriv_smooth c v).comp hT.2.2.2.2.2.2.1.contMDiffOn
        fun y hy => hpc_tgt (hVsub (hT.2.2.1 hy))).congr fun y hy => by
          change (⟨g.u p ((g.D.norm p).ν (lift g p a y)), (A.tgtTriv c (lift g p a y)).symm v⟩ : I.TX) = _
          rw [hlift y hy]; rfl)
      (coreRep c) ((hcore_cont c).mono hVsub) (sobolev_restrict (coreRep_sobolevLoc hg hp ht hcore_ae c) hVsub)
      (fun y hy => by
        have hread := reconstructedSec_core_readout hg hp (endRep := endRep) hcore_compat c (hVsub (hT.2.2.1 hy))
        have hr : (A.S.chart c) ((A.S.chart c).symm (Φ y)) = Φ y := (A.S.chart c).right_inv (hpc_tgt (hVsub (hT.2.2.1 hy)))
        dsimp only; rw [hlift y hy]
        apply (A.tgtTriv c ((A.S.chart c).symm (Φ y))).injective
        rw [LinearEquiv.apply_symm_apply]
        change (A.tgtTriv c ((A.S.chart c).symm (Φ y)))
          (sec ((A.S.chart c).symm (Φ y)) (g.deriv p (A.S.chart c).symm ((A.S.chart c) ((A.S.chart c).symm (Φ y))) (planeDir 0))) =
          coreRep c (Φ y) at hread
        rwa [hr] at hread)
      (fun y _ v => (reconstructedSec_admiss hg hp coreRep endRep (lift g p a y)).2 v)
    exact ⟨W', hW'_open, hz₀W', hcont, hsob⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
