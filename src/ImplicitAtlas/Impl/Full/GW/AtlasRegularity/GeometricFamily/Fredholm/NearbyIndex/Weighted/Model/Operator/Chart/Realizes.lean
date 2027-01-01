import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedOperatorParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.Operator

/-!
# Linearisation realisation (`Realizes`) for `modelOp`

Proves that `modelOp` computes the `s = 0` derivative of `locResidual` along `s ↦ s • h` at every
point of every chart of `modelWeightedAtlasData`, for any section `h` whose chart expression in
`srcTriv` is differentiable at the point.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I}

lemma hasDerivAt_modelP_w0 (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (a : ModelChart g p)
    {y : PlaneCoord} (hy : y ∈ (modelChart hg hp a).target) (w : PlaneCoord) (σ : I.R) :
    HasDerivAt (fun s : ℝ => modelP hg hp a (y, s • σ) (w, 0))
      (modelP0Lin hg hp a y w σ) 0 := by
  have hd := differentiableAt_modelP_field hg hp a hy (w, 0)
  have hray : HasDerivAt (fun s : ℝ => s • σ) σ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const σ
  have hfd : HasFDerivAt (fun σ' : I.R => modelP hg hp a (y, σ') (w, 0))
      (modelP0Lin hg hp a y w) ((0 : ℝ) • σ) := by
    rw [zero_smul]
    exact hd.hasFDerivAt
  exact hfd.comp_hasDerivAt (0 : ℝ) hray

lemma modelOp_applySmooth_eq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg)
    (a : ModelChart g p) (f : PlaneCoord → I.R) (y : PlaneCoord) :
    (modelOp hg hp e_param pts hx a).applySmooth f y =
      (1 / 2 : ℝ) •
        ((modelP0Lin hg hp a y (planeDir 0) (f y) + fderiv ℝ f y (planeDir 0)) +
          modelJ hg hp a y
            (modelP0Lin hg hp a y (modelPullJ hg hp a y) (f y) +
              fderiv ℝ f y (modelPullJ hg hp a y))) +
        (pertB hg hp e_param pts hx a y).mulVec (f y) := by
  set L : PlaneCoord →L[ℝ] I.R := fderiv ℝ f y
  set σ : I.R := f y
  set w₁ : PlaneCoord := modelPullJ hg hp a y
  have hw₁_decomp : w₁ = (w₁ 0) • planeDir 0 + (w₁ 1) • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hL_w₁ : L w₁ = (w₁ 0) • L (planeDir 0) + (w₁ 1) • L (planeDir 1) := by
    conv_lhs => rw [hw₁_decomp]
    rw [map_add, map_smul, map_smul]
  have hsmul : ∀ (c : ℝ) (M : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) (v : I.R),
      (c • M).mulVec v = c • M.mulVec v := fun c M v => by
    ext r
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hprin : ∑ d : Fin 2, (modelOpA hg hp a y d).mulVec (L (planeDir d)) =
      (1 / 2 : ℝ) • (L (planeDir 0) + modelJ hg hp a y (L w₁)) := by
    rw [Fin.sum_univ_two]
    have hp0 : planeDir 0 0 = 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have hp1 : planeDir 0 1 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
    simp only [modelOpA, hp0, hp1, one_smul, zero_smul, zero_add, hsmul,
      Matrix.add_mulVec, Matrix.one_mulVec, modelJMat_mulVec]
    rw [hL_w₁]
    have hJadd : modelJ hg hp a y ((w₁ 0) • L (planeDir 0) + (w₁ 1) • L (planeDir 1)) =
        (w₁ 0) • modelJ hg hp a y (L (planeDir 0)) + (w₁ 1) • modelJ hg hp a y (L (planeDir 1)) := by
      change modelJLin hg hp a y ((w₁ 0) • L (planeDir 0) + (w₁ 1) • L (planeDir 1)) = _
      rw [map_add, map_smul, map_smul]
      rfl
    rw [hJadd]
    simp only [smul_add]
    abel
  have hdbar : (dbarB hg hp a y).mulVec σ =
      (1 / 2 : ℝ) • (modelP0Lin hg hp a y (planeDir 0) σ +
        modelJ hg hp a y (modelP0Lin hg hp a y w₁ σ)) := by
    unfold dbarB
    rw [hsmul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, modelP0Mat_mulVec,
      modelP0Mat_mulVec, modelJMat_mulVec]
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet modelOp
  dsimp only
  rw [hprin, Matrix.add_mulVec, hdbar]
  have hJlin : modelJ hg hp a y (modelP0Lin hg hp a y w₁ σ + L w₁) =
      modelJ hg hp a y (modelP0Lin hg hp a y w₁ σ) + modelJ hg hp a y (L w₁) :=
    (modelJLin hg hp a y).map_add _ _
  rw [hJlin]
  simp only [smul_add]
  abel

lemma modelOp_realizes (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e_param : g.D.S.E) (pts : Fin I.r → g.D.C p) (hx : ∀ i, (pts i).val ∈ g.D.reg) :
    Realizes (modelWeightedAtlasData hg hp) e_param pts hx
      (modelOp hg hp e_param pts hx) := by
  letI := I.J.ac.manifold
  intro a y hy _ h hf
  set f : PlaneCoord → I.R :=
    fun y' => modelSrcTriv hg hp a ((modelChart hg hp a).symm y') (h ((modelChart hg hp a).symm y'))
  set x : g.D.Riem p := (modelChart hg hp a).symm y
  set σ : I.R := f y
  set L : PlaneCoord →L[ℝ] I.R := fderiv ℝ f y
  set w₁ : PlaneCoord := modelPullJ hg hp a y
  have hx_src : x ∈ (modelChart hg hp a).source := (modelChart hg hp a).map_target hy
  have hrinv : (modelChart hg hp a) x = y := (modelChart hg hp a).right_inv hy
  have hchart_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) x :=
    ((modelChart_contMDiffOn_toFun hg hp a).contMDiffAt
      ((modelChart_isOpen_source hg hp a).mem_nhds hx_src)).mdifferentiableAt (by simp)
  -- Explicit smooth curve `H : ℝ → I.R` agreeing with the residual near `s = 0`:
  set H : ℝ → I.R := fun s =>
    (1 / 2 : ℝ) •
      ((modelP hg hp a (y, s • σ) (planeDir 0, 0) +
          s • modelP hg hp a (y, s • σ) (0, L (planeDir 0))) +
        modelJ hg hp a y
          (modelP hg hp a (y, s • σ) (w₁, 0) +
            s • modelP hg hp a (y, s • σ) (0, L w₁))) +
      phiPert hg hp e_param pts hx a (y, s • σ)
  have hO_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (y, s • σ) ∈ modelO hg hp a := by
    have hcont : Continuous (fun s : ℝ => ((y, s • σ) : PlaneCoord × I.R)) :=
      continuous_const.prod_mk (continuous_id.smul continuous_const)
    have h0 : Tendsto (fun s : ℝ => ((y, s • σ) : PlaneCoord × I.R)) (𝓝 0) (𝓝 (y, 0)) := by
      simpa using hcont.tendsto 0
    exact h0.eventually ((isOpen_modelO hg hp a).mem_nhds (mem_modelO_zero hg hp a hy))
  have hev : (fun s : ℝ => (modelWeightedAtlasData hg hp).tgtTriv a x
      (locResidual p e_param pts hx (s • h) x ((modelWeightedAtlasData hg hp).tgtVec a x)))
      =ᶠ[𝓝 0] H := by
    filter_upwards [hO_ev] with s hsO
    let m : g.D.Riem p → I.X := fun l => g.tube.exp (g.u p ((g.D.norm p).ν l)) ((s • h) l)
    have hm_eq_on : ∀ l ∈ (modelChart hg hp a).source,
        m l = modelExp hg hp a ((modelChart hg hp a) l, s • f ((modelChart hg hp a) l)) := by
      intro l hl
      have hli : (modelChart hg hp a).symm ((modelChart hg hp a) l) = l :=
        (modelChart hg hp a).left_inv hl
      dsimp only [m, modelExp, modelSec, modelU, f]
      rw [hli, Pi.smul_apply, map_smul, LinearEquiv.symm_apply_apply]
    have hm_x : m x = modelExp hg hp a (y, s • σ) := by
      rw [hm_eq_on x hx_src, hrinv]
    have hdm : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m x w =
        modelDExp hg hp a (y, s • σ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) x w,
           s • L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (modelChart hg hp a) x w)) := by
      intro w
      let gs : PlaneCoord → PlaneCoord × I.R := fun y' => (y', s • f y')
      have hgs_fd : HasFDerivAt gs ((ContinuousLinearMap.id ℝ PlaneCoord).prod (s • L)) y :=
        (hasFDerivAt_id y).prod (hf.hasFDerivAt.const_smul s)
      have hexp_md := mdifferentiableAt_modelExp hg hp a hsO
      have hcomp1 : HasMFDerivAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (modelExp hg hp a ∘ gs) y
          ((mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (modelExp hg hp a) (y, s • σ)).comp
            ((ContinuousLinearMap.id ℝ PlaneCoord).prod (s • L))) :=
        hexp_md.hasMFDerivAt.comp y hgs_fd.hasMFDerivAt
      have hcomp1' : HasMFDerivAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (modelExp hg hp a ∘ gs)
          ((modelChart hg hp a) x)
          ((mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (modelExp hg hp a) (y, s • σ)).comp
            ((ContinuousLinearMap.id ℝ PlaneCoord).prod (s • L))) := by
        rwa [hrinv]
      have hcomp2 := hcomp1'.comp x hchart_md.hasMFDerivAt
      have hm_ev : m =ᶠ[𝓝 x] (modelExp hg hp a ∘ gs) ∘ modelChart hg hp a := by
        filter_upwards [(modelChart_isOpen_source hg hp a).mem_nhds hx_src] with l hl
        exact hm_eq_on l hl
      rw [hm_ev.mfderiv_eq, hcomp2.mfderiv]
      rfl
    have hpt_J : ∀ v : I.V,
        g.tube.pt (m x) (modelU hg hp a y) (I.J.ac.endo (m x) v) =
          I.J.ac.endo (modelU hg hp a y) (g.tube.pt (m x) (modelU hg hp a y) v) := by
      intro v
      rw [hm_x]
      exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (target_modelExp hg hp a hsO).2).2.2.2 v).2
    have hdm0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m x (modelTgtVec hg hp a x) =
        modelDExp hg hp a (y, s • σ) (planeDir 0, s • L (planeDir 0)) := by
      rw [hdm, mfderiv_chart_tgtVec hg hp a hy]
    have hdm1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m x ((g.D.norm p).surface.j x (modelTgtVec hg hp a x)) =
        modelDExp hg hp a (y, s • σ) (w₁, s • L w₁) := by
      rw [hdm]
      rfl
    change modelSrcTriv hg hp a x
      (g.tube.pt (m x) (modelU hg hp a y)
        ((1 / 2 : ℝ) • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m x (modelTgtVec hg hp a x) +
          I.J.ac.endo (m x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) m x
            ((g.D.norm p).surface.j x (modelTgtVec hg hp a x)))) +
          g.D.S.lam.pullback e_param (g.D.base p) (fun i => (pts i).val)
            (fun i => ⟨hx i, (pts i).property⟩) x (m x) (modelTgtVec hg hp a x))) = H s
    rw [map_add, map_add, map_smul, map_smul, map_add, map_add, hpt_J, hdm0, hdm1]
    have hJ_triv : ∀ v : I.V,
        modelSrcTriv hg hp a x (I.J.ac.endo (modelU hg hp a y) v) =
          modelJ hg hp a y (modelSrcTriv hg hp a x v) := fun v => by
      unfold modelJ
      rw [LinearEquiv.symm_apply_apply]
    rw [hJ_triv, hm_x]
    change (1 / 2 : ℝ) • (modelP hg hp a (y, s • σ) (planeDir 0, s • L (planeDir 0)) +
        modelJ hg hp a y (modelP hg hp a (y, s • σ) (w₁, s • L w₁))) +
      phiPert hg hp e_param pts hx a (y, s • σ) = H s
    rw [modelP_split hg hp a (y, s • σ) (planeDir 0) s (L (planeDir 0)),
      modelP_split hg hp a (y, s • σ) w₁ s (L w₁)]
  -- Differentiate `H` at `s = 0`:
  have hd0 := (hasDerivAt_modelP_w0 hg hp a hy (planeDir 0) σ).add
    (hasDerivAt_smul_modelP_snd hg hp a hy σ (L (planeDir 0)))
  have hd1 := (hasDerivAt_modelP_w0 hg hp a hy w₁ σ).add
    (hasDerivAt_smul_modelP_snd hg hp a hy σ (L w₁))
  let Jclm : I.R →L[ℝ] I.R := LinearMap.toContinuousLinearMap (modelJLin hg hp a y)
  have hd1J : HasDerivAt
      (fun s : ℝ => modelJ hg hp a y
        (modelP hg hp a (y, s • σ) (w₁, 0) + s • modelP hg hp a (y, s • σ) (0, L w₁)))
      (modelJ hg hp a y (modelP0Lin hg hp a y w₁ σ + L w₁)) 0 :=
    Jclm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd1
  have hd_H : HasDerivAt H
      ((1 / 2 : ℝ) •
        ((modelP0Lin hg hp a y (planeDir 0) σ + L (planeDir 0)) +
          modelJ hg hp a y (modelP0Lin hg hp a y w₁ σ + L w₁)) +
        (pertB hg hp e_param pts hx a y).mulVec σ) 0 :=
    ((hd0.add hd1J).const_smul (1 / 2 : ℝ)).add (hasDerivAt_phiPert hg hp e_param pts hx a hy σ)
  change HasDerivAt
      (fun s : ℝ => (modelWeightedAtlasData hg hp).tgtTriv a x
        (locResidual p e_param pts hx (s • h) x ((modelWeightedAtlasData hg hp).tgtVec a x)))
      ((modelOp hg hp e_param pts hx a).applySmooth f y) 0
  rw [modelOp_applySmooth_eq hg hp e_param pts hx a f y]
  exact hd_H.congr_of_eventuallyEq hev

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart
