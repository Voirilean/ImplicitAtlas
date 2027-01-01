import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.CoreReg

/-!
# Node Disc Coordinate Bounds and Readout Identity

Proves autonomous-ODE derivative bounds for smooth functions pulled back along `endToDisc`,
exponential-tail derivative scaling, smoothness of the `J`-matrix `nodeJDisc` on `disk 1`,
and the readout identity for the `0`-direction of `viewed g p (reconstructedSec ...)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

/-! ### 1. Autonomous linear ODE for `endToDisc` and bounded tail derivatives -/

lemma contDiff_endToDisc' : ContDiff ℝ ∞ endToDisc := by
  have h0 : ContDiff ℝ ∞ (fun z : PlaneCoord => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun z : PlaneCoord => z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have heq : endToDisc = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      fun z i => if i = (0 : Fin 2) then Real.exp (-z 1) * Real.cos (2 * Real.pi * z 0)
        else -(Real.exp (-z 1) * Real.sin (2 * Real.pi * z 0)) := by
    funext z; ext i; fin_cases i <;> simp [endToDisc]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (Real.contDiff_exp.comp h1.neg).mul (Real.contDiff_cos.comp (contDiff_const.mul h0))
  · exact ((Real.contDiff_exp.comp h1.neg).mul (Real.contDiff_sin.comp (contDiff_const.mul h0))).neg

private def endL0Fun (z : PlaneCoord) : PlaneCoord :=
  !₂[(2 * Real.pi) * z 1, -(2 * Real.pi) * z 0]

private lemma contDiff_endL0Fun : ContDiff ℝ ∞ endL0Fun := by
  have h0 : ContDiff ℝ ∞ (fun z : PlaneCoord => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun z : PlaneCoord => z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have heq : endL0Fun = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      fun z i => if i = (0 : Fin 2) then (2 * Real.pi) * z 1 else -(2 * Real.pi) * z 0 := by
    funext z; ext i; fin_cases i <;> simp [endL0Fun]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul h1
  · exact contDiff_const.mul h0

private lemma hasFDerivAt_endToDisc_apply (y : PlaneCoord) (d : Fin 2) :
    fderiv ℝ endToDisc y (planeDir d) =
      if d = 0 then endL0Fun (endToDisc y) else -(endToDisc y) := by
  have h0 : HasFDerivAt (fun w : PlaneCoord => w 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun w : PlaneCoord => w 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hexp : HasFDerivAt (fun w : PlaneCoord => Real.exp (-w 1))
      ((-Real.exp (-y 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
    have := (Real.hasDerivAt_exp (-y 1)).comp_hasFDerivAt y h1.neg
    simpa [smul_neg, neg_smul] using this
  have hcos : HasFDerivAt (fun w : PlaneCoord => Real.cos (2 * Real.pi * w 0))
      ((-(2 * Real.pi) * Real.sin (2 * Real.pi * y 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
    have := (Real.hasDerivAt_cos (2 * Real.pi * y 0)).comp_hasFDerivAt y (h0.const_mul (2 * Real.pi))
    simpa [mul_comm, mul_left_comm, mul_assoc, smul_smul] using this
  have hsin : HasFDerivAt (fun w : PlaneCoord => Real.sin (2 * Real.pi * w 0))
      (((2 * Real.pi) * Real.cos (2 * Real.pi * y 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
    have := (Real.hasDerivAt_sin (2 * Real.pi * y 0)).comp_hasFDerivAt y (h0.const_mul (2 * Real.pi))
    simpa [mul_comm, mul_left_comm, mul_assoc, smul_smul] using this
  have hc0 : HasFDerivAt (fun w : PlaneCoord => (endToDisc w) 0)
      (Real.exp (-y 1) • ((-(2 * Real.pi) * Real.sin (2 * Real.pi * y 0)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        Real.cos (2 * Real.pi * y 0) •
          ((-Real.exp (-y 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y := by
    simpa [endToDisc] using hexp.mul hcos
  have hc1 : HasFDerivAt (fun w : PlaneCoord => (endToDisc w) 1)
      (-(Real.exp (-y 1) • (((2 * Real.pi) * Real.cos (2 * Real.pi * y 0)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        Real.sin (2 * Real.pi * y 0) •
          ((-Real.exp (-y 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) y := by
    simpa [endToDisc] using (hexp.mul hsin).neg
  have hdiff : DifferentiableAt ℝ endToDisc y := contDiff_endToDisc'.differentiable (by simp) y
  ext i
  have hproj_fd : (fderiv ℝ endToDisc y (planeDir d)) i =
      fderiv ℝ (fun w => (endToDisc w) i) y (planeDir d) := by
    have hclm := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hdiff.hasFDerivAt
    exact (congrArg (fun L => L (planeDir d)) hclm.fderiv).symm
  rw [hproj_fd]
  fin_cases i <;> fin_cases d
  · change fderiv ℝ (fun w => (endToDisc w) 0) y (planeDir 0) = _
    rw [hc0.fderiv]; simp [endL0Fun, endToDisc, planeDir, EuclideanSpace.single_apply]; ring
  · change fderiv ℝ (fun w => (endToDisc w) 0) y (planeDir 1) = _
    rw [hc0.fderiv]; simp [endToDisc, planeDir, EuclideanSpace.single_apply]; ring
  · change fderiv ℝ (fun w => (endToDisc w) 1) y (planeDir 0) = _
    rw [hc1.fderiv]; simp [endL0Fun, endToDisc, planeDir, EuclideanSpace.single_apply]; ring
  · change fderiv ℝ (fun w => (endToDisc w) 1) y (planeDir 1) = _
    rw [hc1.fderiv]; simp [endToDisc, planeDir, EuclideanSpace.single_apply]; ring

lemma dirDerivWord_comp_endToDisc {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f (disk 1)) (w : List (Fin 2)) :
    ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ ∞ F (disk 1) ∧
      ∀ y : PlaneCoord, 0 < y 1 → dirDerivWord w (fun z => f (endToDisc z)) y = F (endToDisc y) := by
  induction w with
  | nil => exact ⟨f, hf, fun _ _ => rfl⟩
  | cons d w ih =>
    obtain ⟨F, hF, hFeq⟩ := ih
    let V : PlaneCoord → PlaneCoord := fun z => if d = 0 then endL0Fun z else -z
    have hV : ContDiff ℝ ∞ V := by
      fin_cases d
      · simpa [V] using contDiff_endL0Fun
      · simpa [V] using contDiff_id.neg
    let F' : PlaneCoord → ℝ := fun z => fderiv ℝ F z (V z)
    have hF'_sm : ContDiffOn ℝ ∞ F' (disk 1) := by
      have hfd := hF.fderivWithin Metric.isOpen_ball.uniqueDiffOn (m := ∞) (by simp)
      exact (hfd.congr fun z hz => (fderivWithin_of_isOpen Metric.isOpen_ball hz).symm).clm_apply
        hV.contDiffOn
    refine ⟨F', hF'_sm, fun y hy => ?_⟩
    have hopen : IsOpen {z : PlaneCoord | (0 : ℝ) < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hev : dirDerivWord w (fun z => f (endToDisc z)) =ᶠ[𝓝 y] (F ∘ endToDisc) :=
      Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => hFeq z hz
    have hmem : endToDisc y ∈ disk 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hFdiff : DifferentiableAt ℝ F (endToDisc y) :=
      (hF.differentiableOn (by simp) _ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    have hed : DifferentiableAt ℝ endToDisc y := contDiff_endToDisc'.differentiable (by simp) y
    change fderiv ℝ (dirDerivWord w (fun z => f (endToDisc z))) y (planeDir d) = F' (endToDisc y)
    rw [hev.fderiv_eq, fderiv_comp y hFdiff hed, ContinuousLinearMap.comp_apply,
      hasFDerivAt_endToDisc_apply y d]

lemma dirDerivWord_comp_endToDisc_bounded {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ ∞ f (disk 1)) (w : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord, 2 ≤ y 1 →
      |dirDerivWord w (fun z => f (endToDisc z)) y| ≤ C := by
  obtain ⟨F, hF, hFeq⟩ := dirDerivWord_comp_endToDisc hf w
  have hsub : Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) ⊆ disk 1 :=
    Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-2))).exists_bound_of_continuousOn
    (hF.continuousOn.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  rw [hFeq y (by linarith)]
  have hmem : endToDisc y ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_endToDisc, Real.exp_le_exp]
    linarith
  exact (Real.norm_eq_abs _ ▸ hC (endToDisc y) hmem).trans (le_max_left _ _)

lemma dirDerivWord_exp_tail (δ : ℝ) (w : List (Fin 2)) :
    ∃ C : ℝ, ∀ y : PlaneCoord,
      dirDerivWord w (fun z => Real.exp (-δ * (z 1 - 1))) y = C * Real.exp (-δ * (y 1 - 1)) := by
  induction w with
  | nil => exact ⟨1, fun y => by simp [dirDerivWord]⟩
  | cons d w ih =>
    obtain ⟨C, hC⟩ := ih
    have heq : dirDerivWord w (fun z => Real.exp (-δ * (z 1 - 1))) =
        fun z => C * Real.exp (-δ * (z 1 - 1)) := funext hC
    refine ⟨if d = 0 then 0 else -δ * C, fun y => ?_⟩
    change fderiv ℝ (dirDerivWord w (fun z => Real.exp (-δ * (z 1 - 1)))) y (planeDir d) = _
    rw [heq]
    have hfd : HasFDerivAt (fun z : PlaneCoord => C * Real.exp (-δ * (z 1 - 1)))
        ((C * (-δ * Real.exp (-δ * (y 1 - 1)))) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
      have hlin : HasFDerivAt (fun z : PlaneCoord => -δ * (z 1 - 1))
          ((-δ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const 1).const_mul (-δ)
      have hexp := (Real.hasDerivAt_exp (-δ * (y 1 - 1))).comp_hasFDerivAt y hlin
      simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul C
    rw [hfd.fderiv]
    fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
    ring

/-! ### 2. `J`-matrix on the node disc and readout identity on `1 < y 1` -/

def nodeJDisc {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) (z : PlaneCoord) (m c : G.UnitFrame (I := I)) : ℝ :=
  -(2 * Real.pi) *
    (modelSrcTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e z)
      (I.J.ac.endo (g.u p ((g.D.norm p).ν (nodeDiscMap hg hp e z)))
        ((modelSrcTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e z)).symm (Pi.single c 1)))) m

lemma contDiffOn_nodeJDisc {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) (m c : G.UnitFrame (I := I)) :
    ContDiffOn ℝ ∞ (fun z => nodeJDisc hg hp e z m c) (disk 1) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  let a : (modelWeightedAtlasData hg hp).A := .inr (.inl e)
  let ec : I.R := Pi.single c (1 : ℝ)
  have hs := contMDiffOn_srcTriv_symm hg hp a ec
  have hJs : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun z => (⟨g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm z)),
        I.J.ac.endo (g.u p ((g.D.norm p).ν ((modelChart hg hp a).symm z)))
          ((modelSrcTriv hg hp a ((modelChart hg hp a).symm z)).symm ec)⟩ : I.TX))
      (disk 1) :=
    I.J.smooth.comp_contMDiffOn hs
  have hv := contDiffOn_srcTriv_snd hg hp a Metric.isOpen_ball contDiffOn_id
    (fun z hz => hz) hJs (fun _ _ => rfl)
  exact contDiffOn_const.mul ((contDiff_apply ℝ ℝ m).comp_contDiffOn hv)

lemma viewed_end_zero_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω)
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcore_compat : ∀ c d y, y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore c →
      ((modelWeightedAtlasData hg hp).S.chart c).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart d).source →
      (modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore d →
      coreRep d ((modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans c d (((modelWeightedAtlasData hg hp).S.chart c).symm y)).mulVec
          (coreRep c y))
    (hend_per : ∀ e y, y ∈ (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) →
      endRep e (y + planeDir 0) = endRep e y)
    (hcollar : ∀ e y, y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar →
      coreRep ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
        (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
      (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec (endRep e y))
    (e : NodeEnd g p) {y : PlaneCoord} (hy : 1 < y 1) (m : G.UnitFrame (I := I)) :
    Fibres.Spaces.Target.Assemble.viewed g p (reconstructedSec hg hp coreRep endRep) (.inr e.1) y (0, m) =
      ∑ c : G.UnitFrame (I := I), nodeJDisc hg hp e (endToDisc y) m c * endRep e y c := by
  let sec := reconstructedSec hg hp coreRep endRep
  let z := g.c.cyl p e.1.1 e.1.2 y
  have hy_strip : y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip :=
    (mem_endStrip_iff hg hp e y).mpr hy
  have hy_wide : y ∈ wide (p.1 e.1.1) := ⟨by linarith, Or.inl e.2⟩
  have hhol := ((((hg.2.2.1.2 p hp).2.2 e.1.1).2.2.2 e.1.2).2 y hy_wide).2.2.2.1
  have hanti := (reconstructedSec_admiss hg hp coreRep endRep z).2
  have hsec0 : sec z (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 0)) =
      -(2 * Real.pi) • I.J.ac.endo (g.u p ((g.D.norm p).ν z))
        (sec z (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) := by
    change sec z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y (planeDir 0)) = _
    rw [hhol, _root_.map_smul]
    change (2 * Real.pi) • sec z (Complex.I * g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)) = _
    rw [hanti]
    simp [neg_smul]; rfl
  have hread := reconstructedSec_end_readout hg hp hcore_compat hend_per hcollar e hy_strip
  have hz_eq : nodeDiscMap hg hp e (endToDisc y) = z := nodeDiscMap_endToDisc hg hp e (by linarith)
  have htriv : g.anchored p e.1.1 e.1.2 y = modelSrcTriv hg hp (.inr (.inl e)) z := by
    ext v; rfl
  have hv_eq : sec z (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)) =
      (modelSrcTriv hg hp (.inr (.inl e)) z).symm (endRep e y) := by
    apply (modelSrcTriv hg hp (.inr (.inl e)) z).injective
    rw [LinearEquiv.apply_symm_apply, ← htriv]
    exact hread
  have hexp : endRep e y = ∑ c : G.UnitFrame (I := I), endRep e y c • (Pi.single c (1 : ℝ) : I.R) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  change (g.anchored p e.1.1 e.1.2 y (sec z (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 0)))) m = _
  rw [hsec0, hv_eq, htriv]
  conv_lhs => rw [hexp]
  rw [_root_.map_smul, map_sum, map_sum, map_sum]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, _root_.map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [nodeJDisc]
  rw [hz_eq]
  ring

/-! ### 3. Elementary Cauchy-Schwarz sum inequalities -/

private lemma sq_add_le_step {n : ℕ} {x s q : ℝ} (hn : 0 < n)
    (hs : s ^ 2 ≤ (n : ℝ) * q) :
    (x + s) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * (x ^ 2 + q) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 0 ≤ (Real.sqrt (n : ℝ) * x - s / Real.sqrt (n : ℝ)) ^ 2 := sq_nonneg _
  have hsr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsr2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hexp : (Real.sqrt (n : ℝ) * x - s / Real.sqrt (n : ℝ)) ^ 2 =
      (n : ℝ) * x ^ 2 - 2 * x * s + s ^ 2 / (n : ℝ) := by
    have hcalc : (Real.sqrt (n : ℝ) * x - s / Real.sqrt (n : ℝ)) ^ 2 =
        Real.sqrt (n : ℝ) ^ 2 * x ^ 2 - 2 * x * s * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) +
          s ^ 2 / Real.sqrt (n : ℝ) ^ 2 := by ring
    rw [hcalc, hsr2, div_self hsr]; ring
  have hdiv : s ^ 2 / (n : ℝ) ≤ q := (div_le_iff₀ hn_pos).mpr (by linarith)
  push_cast
  nlinarith

lemma sq_list_sum_le {α : Type*} (L : List α) (f : α → ℝ) :
    ((L.map f).sum) ^ 2 ≤ (L.length : ℝ) * (L.map fun a => (f a) ^ 2).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simpa only [List.map_cons, List.sum_cons, List.length_cons] using
        sq_add_le_step (Nat.succ_pos t'.length) ih

lemma sq_finset_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_not_mem ha]
  by_cases ht : t = ∅
  · subst ht; simp
  · exact sq_add_le_step (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)) ih

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
