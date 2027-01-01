import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.RealizeTarget
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedId
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Core
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

/-!
Local analytic helpers for proving that `D_u - D` is a compact operator:
1. Monotonicity of `chartSobolevNorm` / `chartSobolevNormVec` on open subsets.
2. Restriction of `ChartFirstOrder.WeakEquation` to open subsets, and identification
   `RY.sec (D u) b =ᵐ[volume.restrict U] (B.localOperator b).applySmooth (RW.sec u b)`
   on any open `U ⊆ B.S.core b` where `RW.sec u b` is `C^1`.
3. `complexOfPlane y = plane.symm y` and conjugation `B.J.J b y * Mat y = Mat y * jMat'`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex

set_option maxHeartbeats 800000

/-! ### Open-subset monotonicity of chart Sobolev norms -/

theorem chartWeakDeriv_mono_open {U V : Set PlaneCoord} (hVU : V ⊆ U)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (hd : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨hd.1.mono_set hVU, hd.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have hzero : ∀ {W : Set PlaneCoord}, tsupport φ ⊆ W → ∀ x ∉ W,
      f x * fderiv ℝ φ x v = 0 := fun hW x hx => by
    have h0 : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds
        (fun h' => hx (hW h'))) (fun y hy => image_eq_zero_of_nmem_tsupport hy)
    rw [h0.fderiv_eq, fderiv_const_apply]; simp
  have e1 : ∫ x in V, f x * fderiv ℝ φ x v = ∫ x in U, f x * fderiv ℝ φ x v := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero hφ.2.2),
      setIntegral_eq_integral_of_forall_compl_eq_zero (hzero hφU.2.2)]
  have e2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_nmem_tsupport (fun h' => hx (hφ.2.2 h')), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_nmem_tsupport (fun h' => hx (hφU.2.2 h')), mul_zero])]
  rw [e1, e2]; exact hd.2.2 φ hφU

theorem chartWeakDerivWord_mono_open {U V : Set PlaneCoord} (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hVU le_rfl) h
  | _ :: w, _, _, ⟨h, hw, hd⟩ =>
      ⟨h, chartWeakDerivWord_mono_open hVU w hw, chartWeakDeriv_mono_open hVU hd⟩

theorem chartSobolevNorm_mono_open {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) {m : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m p f) :
    IsChartSobolev V m p f ∧ chartSobolevNorm V m p f ≤ chartSobolevNorm U m p f := by
  obtain ⟨G, hG⟩ := hf
  have hGV : HasChartWeakJet V m p f G := fun ab hab =>
    ⟨chartWeakDerivWord_mono_open hVU _ (hG ab hab).1,
     (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩
  refine ⟨⟨G, hGV⟩, ?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae V hV m p f G hGV,
    weakJetNormAgreement_ae U hU m p f G hG]
  have hfin : (∑ ab ∈ chartMultiIndices m,
      ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal ∂volume) ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    have h1 := (hG ab hab).2.eLpNorm_ne_top
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp.1.le).ne'
    have hEq : ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ p.toReal ∂volume =
        eLpNorm (G ab) p (volume.restrict U) ^ p.toReal := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hp.2.ne, ← ENNReal.rpow_mul,
        one_div_mul_cancel (ENNReal.toReal_pos hp0 hp.2.ne).ne', ENNReal.rpow_one]
      rfl
    rw [hEq]; exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg h1
  exact ENNReal.toReal_mono hfin (ENNReal.rpow_le_rpow
    (Finset.sum_le_sum fun ab _ => lintegral_mono_set hVU) (by positivity))

theorem chartSobolevNormVec_mono_open {ι : Type} [Fintype ι]
    {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {m : ℕ} {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U m 2 f) :
    IsChartSobolevVec V m 2 f ∧
      chartSobolevNormVec V m 2 f ≤ chartSobolevNormVec U m 2 f := by
  refine ⟨fun i => (chartSobolevNorm_mono_open hU hV hVU isSobolevExponent_two (hf i)).1, ?_⟩
  exact Finset.sum_le_sum fun i _ =>
    (chartSobolevNorm_mono_open hU hV hVU isSobolevExponent_two (hf i)).2

/-! ### Restriction of `WeakEquation` and smooth evaluation -/

theorem weakEquation_restrict {ι : Type} [Fintype ι] (P : ChartFirstOrder ι)
    {U V : Set PlaneCoord} (hVU : V ⊆ U) {u η : PlaneCoord → ι → ℝ}
    (h : P.WeakEquation U u η) : P.WeakEquation V u η := by
  classical
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun b φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have h1 := h.2.2 b φ hφU
  unfold ChartFirstOrder.defect nodeDefectPairing at h1 ⊢
  have hadv0 : ∀ {W : Set PlaneCoord}, tsupport φ ⊆ W → ∀ x ∉ W,
      ∑ a, u x a * P.adjointTest b φ x a = 0 := fun hW x hx => by
    have h0 : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds
        (fun h' => hx (hW h'))) (fun y hy => image_eq_zero_of_nmem_tsupport hy)
    have hfa : ∀ a, P.adjointTest b φ x a = 0 := fun a => by
      have hterm0 : ∀ d : Fin 2,
          (fun y => ∑ c, P.A y d c a * (if c = b then φ y else 0)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        fun d => h0.mono fun y hy => by
          refine Finset.sum_eq_zero fun c _ => ?_
          split_ifs <;> simp [hy]
      have hphi0 : φ x = 0 := h0.eq_of_nhds
      simp only [ChartFirstOrder.adjointTest, ChartFirstOrder.formalAdjoint]
      have hs1 : ∑ c, P.B x c a * (if c = b then φ x else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs <;> simp [hphi0]
      have hs2 : ∑ d : Fin 2,
          fderiv ℝ (fun y => ∑ c, P.A y d c a * (if c = b then φ y else 0)) x (planeDir d) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [(hterm0 d).fderiv_eq, fderiv_const_apply]; simp
      rw [hs1, hs2, sub_self]
    refine Finset.sum_eq_zero fun a _ => by rw [hfa a, mul_zero]
  have e1 : ∫ x in V, ∑ a, u x a * P.adjointTest b φ x a =
      ∫ x in U, ∑ a, u x a * P.adjointTest b φ x a := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hadv0 hφ.2.2),
      setIntegral_eq_integral_of_forall_compl_eq_zero (hadv0 hφU.2.2)]
  have e2 : ∫ x in V, η x b * φ x = ∫ x in U, η x b * φ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_nmem_tsupport (fun h' => hx (hφ.2.2 h')), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_nmem_tsupport (fun h' => hx (hφU.2.2 h')), mul_zero])]
  rw [e1, e2]; exact h1

theorem smoothEllipticOn_mono {ι : Type} [Fintype ι] {P : ChartFirstOrder ι}
    {U V : Set PlaneCoord} (hVU : V ⊆ U) (hP : P.SmoothEllipticOn U) :
    P.SmoothEllipticOn V :=
  ⟨fun d i j m => (hP.1 d i j m).mono hVU,
   fun i j m => (hP.2.1 i j m).mono hVU,
   fun x hx ξ hξ => hP.2.2 x (hVU hx) ξ hξ⟩

theorem actsAsOperator_eq_applySmooth_ae {Surf A ι : Type} [TopologicalSpace Surf]
    [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) {k : ℕ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {RW : SobolevRealization B.S B.T k 2 W} {RY : SobolevRealization B.S B.F (k - 1) 2 Y}
    {D : W →L[ℝ] Y} (hD : ActsAsOperator B k RW RY D)
    (u : W) (b : A) {U : Set PlaneCoord} (hU : IsOpen U) (hUb : U ⊆ B.S.core b)
    (hC1 : ∀ i : ι, ContDiffOn ℝ 1 (fun y => RW.sec u b y i) U) :
    RY.sec (D u) b =ᵐ[volume.restrict U] (B.localOperator b).applySmooth (RW.sec u b) := by
  have hweq1 : (B.localOperator b).WeakEquation U (RW.sec u b) (RY.sec (D u) b) :=
    weakEquation_restrict (B.localOperator b) hUb (hD u b)
  have hEll : (B.localOperator b).SmoothEllipticOn U :=
    smoothEllipticOn_mono hUb (B.localOperator_smoothElliptic b)
  let du : Fin 2 → PlaneCoord → ι → ℝ := fun d y i =>
    fderiv ℝ (fun y' => RW.sec u b y' i) y (planeDir d)
  have hwd : ∀ d i, chartWeakDeriv U (planeDir d) (fun y => RW.sec u b y i) (fun y => du d y i) :=
    fun d i => chartWeakDeriv_of_contDiffOn hU (hC1 i) d
  have hdu_eq : ∀ d y, y ∈ U → du d y = fderiv ℝ (RW.sec u b) y (planeDir d) := fun d y hy => by
    ext i
    have hdiff : DifferentiableAt ℝ (RW.sec u b) y :=
      differentiableAt_pi.2 fun j => ((hC1 j).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp y hdiff.hasFDerivAt
    simpa [du, Function.comp_def, ContinuousLinearMap.comp_apply] using
      congrArg (fun L => L (planeDir d)) hproj.fderiv
  have hweq2 : (B.localOperator b).WeakEquation U (RW.sec u b)
      ((B.localOperator b).applySmooth (RW.sec u b)) :=
    weakEquation_of_weakDeriv (B.localOperator b) hU hEll (RW.sec u b) du
      ((B.localOperator b).applySmooth (RW.sec u b)) hwd
      (ae_restrict_of_forall_mem hU.measurableSet fun y hy => by
        simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hdu_eq d y hy])
  exact weakEquation_unique (B.localOperator b) hU hweq1 hweq2

/-! ### `complexOfPlane` and `jMat` conjugation -/

theorem complexOfPlane_eq_plane_symm (y : PlaneCoord) : complexOfPlane y = plane.symm y := by
  apply Complex.ext
  · simp [complexOfPlane, complexOfPlaneCLM, plane_symm_apply]
  · simp [complexOfPlane, complexOfPlaneCLM, plane_symm_apply]

theorem jMat_conj_eq {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} (M : Model a k 2)
    {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X)
    (hframe : ∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v))
    (hJ : ∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) =
        J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v))
    (b : A) (ic : Fin M.H.count)
    (hdim : M.H.dim = Module.finrank ℝ V)
    (F_H : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ))
    (hF_H : ∀ v j, F_H v j = M.H.frame v (finCongr hdim.symm j))
    (y : PlaneCoord) (hy_tgt : y ∈ (B.S.chart b).target)
    (hz_ic : (B.S.chart b).symm y ∈ (M.H.coord ic).source)
    (hy_fit : M.H.coord ic ((B.S.chart b).symm y) ∈ coverFitSet M.H ic)
    (Mat_y : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
    (hMat_y : ∀ w : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν ((B.S.chart b).symm y))),
      fr V (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (center b))
          (a.u (a.domain.curve.ν ((B.S.chart b).symm y))) w) =
        Mat_y.mulVec (F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
          (a.u (a.domain.curve.ν ((B.S.chart b).symm y))) w))) :
    B.J.J b y * Mat_y = Mat_y *
      Matrix.of (fun i j => jMat M ic (M.H.coord ic ((B.S.chart b).symm y))
        (finCongr hdim.symm i) (finCongr hdim.symm j)) := by
  letI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set z := (B.S.chart b).symm y
  set y' := M.H.coord ic z
  set J_H : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of (fun i j => jMat M ic y' (finCongr hdim.symm i) (finCongr hdim.symm j))
  have hz_b : z ∈ (B.S.chart b).source := (B.S.chart b).map_target hy_tgt
  have hby : B.S.chart b z = y := (B.S.chart b).right_inv hy_tgt
  have hinv_ic : (M.H.coord ic).symm y' = z := (M.H.coord ic).left_inv hz_ic
  have hx_ic : a.u (a.domain.curve.ν z) ∈ (chartAt V (M.H.center ic)).source := by
    have hmem : a.u (a.domain.curve.ν ((M.H.coord ic).symm y')) ∈ (chartAt V (M.H.center ic)).source :=
      hy_fit.2
    rwa [hinv_ic] at hmem
  have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
      (a.u (a.domain.curve.ν z)) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center ic)).1 _ hx_ic).mdifferentiableAt
      ((chartAt V (M.H.center ic)).open_source.mem_nhds hx_ic)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm
      (chartAt V (M.H.center ic) (a.u (a.domain.curve.ν z))) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center ic)).2 _
      ((chartAt V (M.H.center ic)).map_source hx_ic)).mdifferentiableAt
      ((chartAt V (M.H.center ic)).open_target.mem_nhds ((chartAt V (M.H.center ic)).map_source hx_ic))
  have hmv : ∀ v : Fin (Module.finrank ℝ V) → ℝ,
      (B.J.J b y * Mat_y).mulVec v = (Mat_y * J_H).mulVec v := fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    let vV : V := F_H.symm v
    let w : TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) :=
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic)).symm
        (chartAt V (M.H.center ic) (a.u (a.domain.curve.ν z))) vV
    have hw_coord : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
        (a.u (a.domain.curve.ν z)) w = vV := by
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
        (chartAt V (M.H.center ic) (a.u (a.domain.curve.ν z)))
        (by rwa [(chartAt V (M.H.center ic)).left_inv hx_ic]) hmd2
      have hev : ((chartAt V (M.H.center ic)) ∘ (chartAt V (M.H.center ic)).symm) =ᶠ[
          𝓝 (chartAt V (M.H.center ic) (a.u (a.domain.curve.ν z)))] id :=
        Filter.eventually_of_mem ((chartAt V (M.H.center ic)).open_target.mem_nhds
          ((chartAt V (M.H.center ic)).map_source hx_ic))
          fun t ht => (chartAt V (M.H.center ic)).right_inv ht
      have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))
      rw [mfderiv_id, hcomp] at h1
      have h2 := DFunLike.congr_fun h1 vV
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
      rwa [(chartAt V (M.H.center ic)).left_inv hx_ic] at h2
    have hw_FH : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
        (a.u (a.domain.curve.ν z)) w) = v := by
      rw [hw_coord]; exact F_H.apply_symm_apply v
    have hw_Mat : (e b z).symm w = Mat_y.mulVec v := by
      rw [frame_symm_eq_fr_mfderiv (hframe b z hz_b).1 (e b z) (hframe b z hz_b).2 w, hMat_y w, hw_FH]
    have hLHS : (B.J.J b y).mulVec (Mat_y.mulVec v) =
        (e b z).symm (J.ac.endo (a.u (a.domain.curve.ν z)) w) := by
      rw [← hw_Mat]
      apply (e b z).injective
      rw [(e b z).apply_symm_apply, ← hby, hJ b z hz_b, (e b z).apply_symm_apply]
    have hJw_FH : F_H (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
        (a.u (a.domain.curve.ν z)) (J.ac.endo (a.u (a.domain.curve.ν z)) w)) =
        J_H.mulVec v := by
      have hJe : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center ic))
          (a.u (a.domain.curve.ν z)) (J.ac.endo (a.u (a.domain.curve.ν z)) w) =
          jEndoChart M ic y' vV := by
        unfold jEndoChart
        dsimp only [w]
        rw [hinv_ic]
      rw [hJe]
      have hvV_sum : vV = ∑ j : Fin (Module.finrank ℝ V),
          v j • M.H.frame.symm (Pi.single (finCongr hdim.symm j) 1) := by
        apply M.H.frame.injective
        ext k'
        simp only [map_sum, _root_.map_smul, ContinuousLinearEquiv.apply_symm_apply,
          Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        have hk' : M.H.frame vV k' = v (finCongr hdim k') := by
          have := hF_H vV (finCongr hdim k')
          simpa [vV, F_H.apply_symm_apply] using this.symm
        rw [hk']
        rw [Finset.sum_eq_single (finCongr hdim k')]
        · simp
        · intro j _ hj; rw [if_neg]; intro heq
          exact hj (by simpa using (congrArg (finCongr hdim) heq).symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      ext i
      rw [hF_H, hvV_sum]
      simp only [jEndoChart, map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, J_H, Matrix.of_apply, jMat]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hLHS, frame_symm_eq_fr_mfderiv (hframe b z hz_b).1 (e b z) (hframe b z hz_b).2, hMat_y, hJw_FH]
  ext i j
  have h1 := congrFun (hmv (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
end
