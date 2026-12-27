import ImplicitAtlas.Specs.Full.EL.FloerPulledFormula
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Ball
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# Local coefficient formula for pulled-back Floer linearizations (Pardon §C.13.2)

Proves `FloerTransportedJetFormula`: on a chart patch `V` of the reference map `u₀` and map `u`,
if the transported pair `(τ ξ₀, τ' ∘ η₀)` solves `FloerWeakEquation C .trajectory`, then the chart
coordinates of `η₀` coincide almost everywhere on `V` with `floerPulledValue`.
-/

noncomputable section

set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreJet

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (phat domD domD_open phat_smooth phat_apply from_to complex_apply)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (toCoords_fromCoords fromCoords_toCoords weak_congr weak_unique)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (outward_cont)
open scoped ContDiff Topology Manifold ENNReal

private theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem point_cond {k l : ℕ} (h : l + 2 ≤ k) : ChartSobolevPointwiseCondition k l 2 := by
  unfold ChartSobolevPointwiseCondition
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h' : (l : ℝ) + 2 ≤ k := by exact_mod_cast h
  rw [h2]
  linarith

private theorem exists_rep2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set PlaneCoord} (hO : IsOpen O) {k n : ℕ} (hk : 4 ≤ k) (e : E ≃L[ℝ] (Fin n → ℝ))
    {f : PlaneCoord → E} (hf : IsChartSobolevVec O k 2 (fun y => e (f y))) :
    ∃ R : PlaneCoord → E, ContDiffOn ℝ 2 R O ∧ f =ᵐ[volume.restrict O] R := by
  choose R hR hRae using fun i : Fin n =>
    representativeEmbedding O hO k 2 2 two_exp (point_cond (by omega)) _ (hf i)
  refine ⟨fun y => e.symm (fun i => R i y), ?_, ?_⟩
  · exact (e.symm : (Fin n → ℝ) →L[ℝ] E).contDiff.comp_contDiffOn (contDiffOn_pi.2 hR)
  · have h : ∀ᵐ y ∂volume.restrict O, ∀ i, e (f y) i = R i y := ae_all_iff.2 hRae
    filter_upwards [h] with y hy
    have : e (f y) = fun i => R i y := funext hy
    rw [← this, e.symm_apply_apply]

private theorem contDiffOn_of_continuousOn_sobolev {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set PlaneCoord} (hO : IsOpen O) {k n : ℕ} (hk : 4 ≤ k)
    (e : E ≃L[ℝ] (Fin n → ℝ)) {f : PlaneCoord → E} (hc : ContinuousOn f O)
    (hf : IsChartSobolevVec O k 2 (fun y => e (f y))) :
    ContDiffOn ℝ 2 f O := by
  have hcoord : ContDiffOn ℝ 2 (fun y => e (f y)) O := by
    refine contDiffOn_pi.2 fun i => ?_
    obtain ⟨R, hR, hRae⟩ := representativeEmbedding O hO k 2 2 two_exp
      (point_cond (by omega)) _ (hf i)
    have heq : EqOn (fun y => e (f y) i) R O :=
      Measure.eqOn_open_of_ae_eq hRae hO
        ((continuous_apply i).comp_continuousOn (e.continuous.comp_continuousOn hc))
        hR.continuousOn
    exact hR.congr heq
  have h := (e.symm : (Fin n → ℝ) →L[ℝ] E).contDiff.comp_contDiffOn hcoord
  refine h.congr fun y _ => ?_
  exact (e.symm_apply_apply (f y)).symm

private theorem weakDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set PlaneCoord} (hO : IsOpen O) {n : ℕ} (e : E ≃L[ℝ] (Fin n → ℝ))
    {f g : PlaneCoord → E} (hf : ContDiffOn ℝ 1 f O) (hg : f =ᵐ[volume.restrict O] g)
    (d : Fin 2) :
    chartWeakDerivVec O (planeDir d) (fun y => e (g y))
      (fun y => e (fderiv ℝ f y (planeDir d))) := by
  intro i
  set L : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (e : E →L[ℝ] (Fin n → ℝ)) with hL
  have hfi : ContDiffOn ℝ 1 (fun y => L (f y)) O := L.contDiff.comp_contDiffOn hf
  have h := extClassical_weak (v := planeDir d) hO hfi
  refine weak_congr hO h ?_ ?_
  · filter_upwards [hg] with y hy
    show L (f y) = L (g y)
    rw [hy]
  · filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have hd : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hO.mem_nhds hy)).differentiableAt le_rfl
    show fderiv ℝ (L ∘ f) y (planeDir d) = L (fderiv ℝ f y (planeDir d))
    rw [(L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl

private theorem fderiv_eq_weakDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set PlaneCoord} (hO : IsOpen O) {n : ℕ} (e : E ≃L[ℝ] (Fin n → ℝ))
    {f g : PlaneCoord → E} {D : Fin 2 → PlaneCoord → Fin n → ℝ}
    (hf : ContDiffOn ℝ 1 f O) (hg : f =ᵐ[volume.restrict O] g)
    (hD : ∀ d, chartWeakDerivVec O (planeDir d) (fun y => e (g y)) (D d)) :
    ∀ᵐ y ∂volume.restrict O, ∀ d : Fin 2, fderiv ℝ f y (planeDir d) = e.symm (D d y) := by
  rw [ae_all_iff]
  intro d
  have h1 := weakDeriv_of_contDiffOn hO e hf hg d
  have h2 : ∀ i : Fin n,
      (fun y => e (fderiv ℝ f y (planeDir d)) i) =ᵐ[volume.restrict O] (fun y => D d y i) :=
    fun i => weak_unique hO (h1 i) (hD d i)
  filter_upwards [ae_all_iff.2 h2] with y hy
  have hfun : e (fderiv ℝ f y (planeDir d)) = D d y := funext hy
  rw [← hfun, e.symm_apply_apply]

private theorem clm_prod_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₁ L₂ : (ℝ × ℝ) →L[ℝ] E} (h0 : L₁ (1, 0) = L₂ (1, 0)) (h1 : L₁ (0, 1) = L₂ (0, 1)) :
    L₁ = L₂ := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hxy, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
    h0, h1]

private theorem chartComplexTransport_apply (F : FloerCylinderInput)
    (R : FloerRealTransport F.target) (J₀ : AlmostComplexStructure F.target.I F.target.M)
    (s : ℝ) (a x₀ x : F.target.M)
    (hx₀ : x₀ ∈ (extChartAt F.target.I a).source)
    (hx : x ∈ (extChartAt F.target.I a).source) (w : F.target.E) :
    floerChartComplexTransport R a
      (floerChartJ J₀ a (extChartAt F.target.I a x₀))
      (F.complexAt s a (extChartAt F.target.I a x))
      (extChartAt F.target.I a x₀) (extChartAt F.target.I a x)
      (F.target.toCoords a x₀ w) =
    F.target.toCoords a x (R.complexMap J₀ (F.path.J s) x₀ x w) := by
  have hA : ∀ v : F.target.E,
      floerChartTransport R a (extChartAt F.target.I a x₀) (extChartAt F.target.I a x)
        (F.target.toCoords a x₀ v) =
      F.target.toCoords a x (R.map x₀ x v) :=
    fun v => phat_apply F R a x₀ x hx₀ hx v
  have hJ₀ : floerChartJ J₀ a (extChartAt F.target.I a x₀) (F.target.toCoords a x₀ w) =
      F.target.toCoords a x₀ ((J₀.endo x₀ : F.target.E →L[ℝ] F.target.E) w) := by
    unfold floerChartJ
    rw [(extChartAt F.target.I a).left_inv hx₀]
    change F.target.toCoords a x₀ ((J₀.endo x₀ : F.target.E →L[ℝ] F.target.E)
      (F.target.fromCoords a x₀ (F.target.toCoords a x₀ w))) = _
    rw [from_to F a x₀ hx₀]
  have hJ₁ : ∀ v : F.target.E,
      F.complexAt s a (extChartAt F.target.I a x) (F.target.toCoords a x v) =
      F.target.toCoords a x (((F.path.J s).endo x : F.target.E →L[ℝ] F.target.E) v) :=
    fun v => complex_apply F s a x hx v
  unfold floerChartComplexTransport FloerRealTransport.complexMap
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, _root_.map_smul, map_sub]
  rw [hA w, hJ₀, hA, hJ₁]
  rfl

private theorem chartComplexTransport_inverse_apply (F : FloerCylinderInput)
    (R : FloerRealTransport F.target) (J₀ : AlmostComplexStructure F.target.I F.target.M)
    (s : ℝ) (a x₀ x : F.target.M)
    (hx₀ : x₀ ∈ (extChartAt F.target.I a).source)
    (hx : x ∈ (extChartAt F.target.I a).source)
    (eτ : F.target.E ≃L[ℝ] F.target.E)
    (heτ : ∀ v, eτ v = R.complexMap J₀ (F.path.J s) x₀ x v)
    (w : F.target.E) :
    ContinuousLinearMap.inverse
      (floerChartComplexTransport R a
        (floerChartJ J₀ a (extChartAt F.target.I a x₀))
        (F.complexAt s a (extChartAt F.target.I a x))
        (extChartAt F.target.I a x₀) (extChartAt F.target.I a x))
      (F.target.toCoords a x (eτ w)) =
    F.target.toCoords a x₀ w := by
  set B := floerChartComplexTransport R a
    (floerChartJ J₀ a (extChartAt F.target.I a x₀))
    (F.complexAt s a (extChartAt F.target.I a x))
    (extChartAt F.target.I a x₀) (extChartAt F.target.I a x) with hB
  set Binv : F.target.E →L[ℝ] F.target.E :=
    (F.target.toCoords a x₀).comp ((eτ.symm : F.target.E →L[ℝ] F.target.E).comp
      (F.target.fromCoords a x)) with hBinv
  have hB_eq : ∀ z, B z = F.target.toCoords a x (eτ (F.target.fromCoords a x₀ z)) := by
    intro z
    have hz : z = F.target.toCoords a x₀ (F.target.fromCoords a x₀ z) :=
      (toCoords_fromCoords F a x₀ hx₀ z).symm
    conv_lhs => rw [hz]
    rw [chartComplexTransport_apply F R J₀ s a x₀ x hx₀ hx, ← heτ]
  have hleft : ∀ z, Binv (B z) = z := by
    intro z
    rw [hB_eq z]
    simp only [hBinv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [from_to F a x hx, eτ.symm_apply_apply]
    exact toCoords_fromCoords F a x₀ hx₀ z
  have hright : ∀ z, B (Binv z) = z := by
    intro z
    rw [hB_eq]
    simp only [hBinv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [from_to F a x₀ hx₀, eτ.apply_symm_apply]
    exact toCoords_fromCoords F a x hx z
  let eB : F.target.E ≃L[ℝ] F.target.E :=
    { toLinearEquiv :=
        { toFun := B
          invFun := Binv
          left_inv := hleft
          right_inv := hright
          map_add' := B.map_add
          map_smul' := B.map_smul }
      continuous_toFun := B.continuous
      continuous_invFun := Binv.continuous }
  have hBeB : B = (eB : F.target.E →L[ℝ] F.target.E) := rfl
  have hinv : ContinuousLinearMap.inverse B = (eB.symm : F.target.E →L[ℝ] F.target.E) := by
    rw [hBeB]
    exact ContinuousLinearMap.inverse_equiv eB
  rw [hinv, heτ, ← chartComplexTransport_apply F R J₀ s a x₀ x hx₀ hx w]
  exact eB.symm_apply_apply (F.target.toCoords a x₀ w)

theorem proved : FloerTransportedJetFormula := by
  intro F C R P₀ u₀ τ τ' hτ hτ' hdiag a V hV hVc hu₀V huV ξ₀ η₀ n e χ hχ U₀ U dχ
    hW0 hW1 hWχ hdU₀ hdU hddχ hweak d
  haveI := F.target.σ.manifold
  haveI := F.target.σ.finite
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hk : 6 ≤ F.k := F.small.1
  set c₀ : PlaneCoord → F.target.E := fun y => extChartAt F.target.I a (u₀.outward true y) with hc₀_def
  set c : PlaneCoord → F.target.E := fun y => extChartAt F.target.I a (F.map.outward true y) with hc_def
  set v₀ : PlaneCoord → F.target.E := fun y => e.symm (χ y) with hv₀_def
  have hv₀_eq : ∀ y, v₀ y = F.target.toCoords a (u₀.outward true y) (ξ₀ y) := by
    intro y
    change e.symm (χ y) = F.target.toCoords a (u₀.outward true y) (ξ₀ y)
    rw [hχ y, e.symm_apply_apply]
  have hc₀_cont : ContinuousOn c₀ V :=
    (continuousOn_extChartAt a).comp (outward_cont u₀ true).continuousOn
      (fun y hy => hu₀V (subset_closure hy))
  have hc_cont : ContinuousOn c V :=
    (continuousOn_extChartAt a).comp (outward_cont F.map true).continuousOn
      (fun y hy => huV (subset_closure hy))
  have hc₀ : ContDiffOn ℝ 2 c₀ V :=
    contDiffOn_of_continuousOn_sobolev hV (by omega) e hc₀_cont hW0
  have hc : ContDiffOn ℝ 2 c V :=
    contDiffOn_of_continuousOn_sobolev hV (by omega) e hc_cont hW1
  have hWv₀ : IsChartSobolevVec V F.k 2 (fun y => e (v₀ y)) := by
    simpa [hv₀_def] using hWχ
  obtain ⟨Rχ, hRχ, hv₀Rχ⟩ := exists_rep2 hV (by omega) e hWv₀
  have hU₀_ae : ∀ᵐ y ∂volume.restrict V, ∀ i : Fin 2, fderiv ℝ c₀ y (planeDir i) = e.symm (U₀ i y) :=
    fderiv_eq_weakDeriv hV e (hc₀.of_le (by norm_num)) EventuallyEq.rfl hdU₀
  have hU_ae : ∀ᵐ y ∂volume.restrict V, ∀ i : Fin 2, fderiv ℝ c y (planeDir i) = e.symm (U i y) :=
    fderiv_eq_weakDeriv hV e (hc.of_le (by norm_num)) EventuallyEq.rfl hdU
  have hdχ_ae : ∀ᵐ y ∂volume.restrict V, ∀ i : Fin 2, fderiv ℝ Rχ y (planeDir i) = e.symm (dχ i y) := by
    refine fderiv_eq_weakDeriv hV e (hRχ.of_le (by norm_num)) hv₀Rχ.symm ?_
    intro i
    simpa [hv₀_def] using hddχ i
  -- Smoothness of the chart transport composed with (c₀, c)
  set pair : PlaneCoord → F.target.E × F.target.E := fun y => (c₀ y, c y) with hpair_def
  have hpair_sm : ContDiffOn ℝ 2 pair V := hc₀.prod hc
  have hpair_maps : MapsTo pair V (domD R a) := by
    intro y hy
    have hs₀ : u₀.outward true y ∈ (extChartAt F.target.I a).source := hu₀V (subset_closure hy)
    have hs : F.map.outward true y ∈ (extChartAt F.target.I a).source := huV (subset_closure hy)
    refine ⟨(extChartAt F.target.I a).map_source hs₀, (extChartAt F.target.I a).map_source hs, ?_⟩
    change ((extChartAt F.target.I a).symm (extChartAt F.target.I a (u₀.outward true y)),
      (extChartAt F.target.I a).symm (extChartAt F.target.I a (F.map.outward true y))) ∈ R.diagNbhd
    rw [(extChartAt F.target.I a).left_inv hs₀, (extChartAt F.target.I a).left_inv hs]
    exact hdiag y
  set M : PlaneCoord → F.target.E →L[ℝ] F.target.E := fun y => phat R a (pair y) with hM_def
  have hM_sm : ContDiffOn ℝ 2 M V :=
    ((phat_smooth R a).of_le
      (show (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.2 le_top)).comp hpair_sm hpair_maps
  set W : PlaneCoord → F.target.E := fun y => M y (Rχ y) with hW_def
  have hW_sm : ContDiffOn ℝ 2 W V := hM_sm.clm_apply hRχ
  -- Build the FloerPatch on V and verify IsFirstJet
  set P : FloerPatch F := ⟨a, n, e, V, hV, hVc, huV⟩ with hP_def
  have hMv : ∀ y ∈ V,
      P.vCoord (fun y => τ y (ξ₀ y)) y = M y (v₀ y) := by
    intro y hy
    have hs₀ : u₀.outward true y ∈ (extChartAt F.target.I a).source := hu₀V (subset_closure hy)
    have hs : F.map.outward true y ∈ (extChartAt F.target.I a).source := huV (subset_closure hy)
    change F.target.toCoords a (F.map.outward true y) (τ y (ξ₀ y)) =
      phat R a (c₀ y, c y) (v₀ y)
    rw [hτ y (ξ₀ y), hv₀_eq y]
    exact (phat_apply F R a (u₀.outward true y) (F.map.outward true y) hs₀ hs (ξ₀ y)).symm
  have hW_ae : W =ᵐ[volume.restrict V] P.vCoord (fun y => τ y (ξ₀ y)) := by
    filter_upwards [hv₀Rχ, ae_restrict_mem hV.measurableSet] with y hy hyV
    rw [hMv y hyV, hW_def, hy]
  have hjet : P.IsFirstJet (fun y => τ y (ξ₀ y))
      (fun i y => fderiv ℝ c y (planeDir i))
      (fun i y => fderiv ℝ W y (planeDir i)) := by
    refine ⟨?_, ?_⟩
    · intro i
      exact weakDeriv_of_contDiffOn hV e (hc.of_le (by norm_num)) EventuallyEq.rfl i
    · intro i
      exact weakDeriv_of_contDiffOn hV e (hW_sm.of_le (by norm_num)) hW_ae i
  have hform := (hweak P).2 _ _ hjet
  -- Combine all a.e. equalities on V
  filter_upwards [hform, hU₀_ae, hU_ae, hdχ_ae, hv₀Rχ, ae_restrict_mem hV.measurableSet] with
    y hfy hU₀y hUy hdχy hv₀y hyV
  have hs₀ : u₀.outward true y ∈ (extChartAt F.target.I a).source := hu₀V (subset_closure hyV)
  have hs : F.map.outward true y ∈ (extChartAt F.target.I a).source := huV (subset_closure hyV)
  -- Identify the derivative of W at y
  have hyN : V ∈ 𝓝 y := hV.mem_nhds hyV
  have dc₀ : DifferentiableAt ℝ c₀ y := (hc₀.contDiffAt hyN).differentiableAt (by norm_num)
  have dc : DifferentiableAt ℝ c y := (hc.contDiffAt hyN).differentiableAt (by norm_num)
  have dRχ : DifferentiableAt ℝ Rχ y := (hRχ.contDiffAt hyN).differentiableAt (by norm_num)
  have dA : DifferentiableAt ℝ (phat R a) (pair y) :=
    ((phat_smooth R a).contDiffAt ((domD_open R a).mem_nhds (hpair_maps hyV))).differentiableAt
      (by exact_mod_cast le_top)
  have hMd : HasFDerivAt M
      ((fderiv ℝ (phat R a) (pair y)).comp ((fderiv ℝ c₀ y).prod (fderiv ℝ c y))) y :=
    dA.hasFDerivAt.comp y (dc₀.hasFDerivAt.prod dc.hasFDerivAt)
  have hWd : HasFDerivAt W
      ((M y).comp (fderiv ℝ Rχ y) +
        (((fderiv ℝ (phat R a) (pair y)).comp
          ((fderiv ℝ c₀ y).prod (fderiv ℝ c y))).flip (Rχ y))) y :=
    hMd.clm_apply dRχ.hasFDerivAt
  -- Match the column linear maps in `floerPrincipalValue` with `floerCols`
  have hU_cols : FloerColumns.atPoint (F := F) (fun i y => fderiv ℝ c y (planeDir i)) y =
      floerCols e (fun i => U i y) := by
    apply clm_prod_ext
    · simp [FloerColumns.atPoint, floerCols, hUy 0]
    · simp [FloerColumns.atPoint, floerCols, hUy 1]
  have hW_cols : FloerColumns.atPoint (F := F) (fun i y => fderiv ℝ W y (planeDir i)) y =
      (floerChartTransport R a (c₀ y) (c y)).comp (floerCols e (fun i => dχ i y)) +
        ((fderiv ℝ (fun w : F.target.E × F.target.E => floerChartTransport R a w.1 w.2)
          (c₀ y, c y)).comp
          ((floerCols e (fun i => U₀ i y)).prod (floerCols e (fun i => U i y)))).flip
          (e.symm (χ y)) := by
    have hphat_eq : (fun w : F.target.E × F.target.E => floerChartTransport R a w.1 w.2) =
        phat R a := rfl
    rw [hphat_eq]
    apply clm_prod_ext
    · simp only [FloerColumns.atPoint, floerCols, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero, zero_add,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.prod_apply]
      rw [hWd.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
        hM_def, hpair_def, hU₀y 0, hUy 0, hdχy 0, ← hv₀y, hv₀_def]
      rfl
    · simp only [FloerColumns.atPoint, floerCols, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero, zero_add,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.prod_apply]
      rw [hWd.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
        hM_def, hpair_def, hU₀y 1, hUy 1, hdχy 1, ← hv₀y, hv₀_def]
      rfl
  -- Apply the weak equation formula and invert the complex linear transport
  have hweak_d := hfy (planeDir d)
  have hlhs : F.target.toCoords a (u₀.outward true y) (η₀ y (planeDir d)) =
      ContinuousLinearMap.inverse
        (floerChartComplexTransport R a (floerChartJ (P₀.J (y 1)) a (c₀ y))
          (F.complexAt (y 1) a (c y)) (c₀ y) (c y))
        (F.target.toCoords a (F.map.outward true y) ((τ' y) (η₀ y (planeDir d)))) :=
    (chartComplexTransport_inverse_apply F R (P₀.J (y 1)) (y 1) a
      (u₀.outward true y) (F.map.outward true y) hs₀ hs (τ' y) (hτ' y) (η₀ y (planeDir d))).symm
  rw [hlhs]
  unfold floerPulledValue
  dsimp only
  have hts2 : (floerTS y).2 = y 1 := rfl
  rw [hts2]
  congr 1
  have hvc : P.vCoord (fun y => τ y (ξ₀ y)) y = floerChartTransport R a (c₀ y) (c y) (e.symm (χ y)) :=
    hMv y hyV
  change F.toCoords P.base (F.liftMap y) (((τ' y : F.target.E →L[ℝ] F.target.E).comp (η₀ y)) (planeDir d)) = _
  rw [hweak_d]
  unfold floerPrincipalValue
  dsimp only
  rw [hvc, hU_cols, hW_cols]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreJet
end
