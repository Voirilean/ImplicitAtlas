import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerPulledFormula
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic

/-! The connection, the Hamiltonian field and their derivatives in a target chart, written as
fixed functions of the chart point and of the jets of the almost complex structure and of the
Hamiltonian. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff Topology

/-! ### A general path -/

section Path

variable {T : FloerTarget} {p q : FloerEnd T}

/-- The almost complex structure of any path is jointly smooth in a chart. -/
theorem path_jCoord_smooth (P : FloerCylinderPath T p q) (a : T.M) (v : T.E) :
    ContDiffOn ℝ ∞ (P.jCoord a v) (univ ×ˢ (extChartAt T.I a).target) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  letI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let E := T.E
  let M := T.M
  let I := T.I
  let φ := extChartAt T.I a
  let S := φ.source
  let U := φ.target
  have hS : IsOpen S := isOpen_extChartAt_source a
  have hU : IsOpen U := isOpen_extChartAt_target a
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ φ S := by
    rw [show S = (chartAt T.B a).source from extChartAt_source I a]
    exact contMDiffOn_extChartAt
  have hinv : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm U := contMDiffOn_extChartAt_symm a
  have hT := hchart.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hS.uniqueMDiffOn
  have hTi := hinv.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hTU : IsOpen (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle 𝓘(ℝ, E) E)) :=
    hU.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))
  have hTS : IsOpen (Bundle.TotalSpace.proj ⁻¹' S : Set (TangentBundle I M)) :=
    hS.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  intro x hx
  have hpU : x.2 ∈ U := hx.2
  let X : ℝ × E → TangentBundle 𝓘(ℝ, E) E := fun z => ⟨z.2, v⟩
  have hX : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ X x := by
    refine (Bundle.contMDiffAt_totalSpace X x).2 ⟨contMDiffAt_snd, ?_⟩
    simp only [X, trivializationAt_model_space_apply]
    exact contMDiffAt_const
  let V : ℝ × E → TangentBundle I M := fun z => tangentMapWithin 𝓘(ℝ, E) I φ.symm U (X z)
  have hV : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I.tangent ∞ V x :=
    (hTi.contMDiffAt (hTU.mem_nhds (x := X x) hpU)).comp x hX
  let JV : ℝ × E → TangentBundle I M :=
    fun z => ⟨(V z).proj, (P.J z.1).endo (V z).proj (V z).snd⟩
  have hJV : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I.tangent ∞ JV x :=
    (P.smoothJ (x.1, V x)).comp x (contMDiffAt_fst.prod_mk hV)
  have hjS : (JV x).proj ∈ S := φ.map_target hpU
  let W : ℝ × E → TangentBundle 𝓘(ℝ, E) E := fun z => tangentMapWithin I 𝓘(ℝ, E) φ S (JV z)
  have hW : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞ W x :=
    (hT.contMDiffAt (hTS.mem_nhds (x := JV x) hjS)).comp x hJV
  have hvec := ((Bundle.contMDiffAt_totalSpace W x).1 hW).2
  simp only [trivializationAt_model_space_apply] at hvec
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (P.jCoord a v) x := by
    refine hvec.congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hpU] with z hz
    have hzs : φ.symm z.2 ∈ S := φ.map_target hz
    change P.jCoord a v z =
      mfderivWithin I 𝓘(ℝ, E) φ S (φ.symm z.2)
        ((P.J z.1).endo (φ.symm z.2) (mfderivWithin 𝓘(ℝ, E) I φ.symm U z.2 v))
    rw [mfderivWithin_of_isOpen hS hzs, mfderivWithin_of_isOpen hU hz]
    rfl
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcoord
  exact hcoord.contDiffAt.contDiffWithinAt

theorem chartJ_apply (P : FloerCylinderPath T p q) (s : ℝ) (a : T.M) {y : T.E}
    (hy : y ∈ (extChartAt T.I a).target) (v : T.E) :
    floerChartJ (P.J s) a y v = P.jCoord a v (s, y) := by
  unfold floerChartJ FloerCylinderPath.jCoord FloerTarget.toCoords FloerTarget.fromCoords
  simp only [ContinuousLinearMap.comp_apply]
  rw [(extChartAt T.I a).right_inv hy]
  rfl

theorem chartJ_smooth (P : FloerCylinderPath T p q) (a : T.M) :
    ContDiffOn ℝ ∞ (fun x : ℝ × T.E => floerChartJ (P.J x.1) a x.2)
      (univ ×ˢ (extChartAt T.I a).target) := by
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  refine contDiffOn_clm_apply.2 fun v => ?_
  exact (path_jCoord_smooth P a v).congr fun x hx => chartJ_apply P x.1 a hx.2 v

theorem path_hCoord_smooth (P : FloerCylinderPath T p q) (a : T.M) :
    ContDiffOn ℝ ∞ (P.hCoord a) (univ ×ˢ (extChartAt T.I a).target) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  letI := T.σ.manifold
  rw [← contMDiffOn_iff_contDiffOn]
  have hm : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × T.E)
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
      (fun q : (ℝ × ℝ) × T.E => ((q.1.1, q.1.2), (extChartAt T.I a).symm q.2))
      (univ ×ˢ (extChartAt T.I a).target) := by
    refine ContMDiffOn.prod_mk (ContMDiffOn.prod_mk
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
      (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffOn) ?_
    exact (contMDiffOn_extChartAt_symm a).comp contDiff_snd.contMDiff.contMDiffOn
      (fun q hq => hq.2)
  exact P.smoothH.comp_contMDiffOn hm

end Path

/-! ### The jets -/

section Jet

variable (F : FloerCylinderInput) (a : F.target.M)

local instance instManifold : IsManifold F.target.I ∞ F.target.M := F.target.σ.manifold
local instance instFinite : FiniteDimensional ℝ F.target.E := F.target.σ.finite
local instance instBoundaryless : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩

theorem isOpen_target : IsOpen (F.localChart a).target := isOpen_extChartAt_target a

theorem chartForm_equiv {x : F.target.E} (hx : x ∈ (F.localChart a).target) :
    ∃ e : F.target.E ≃L[ℝ] (F.target.E →L[ℝ] ℝ),
      (e : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) = Connection.chartForm F a x := by
  have hform : ∀ v w : F.target.E,
      Connection.chartForm F a x v w = F.target.σ.omega ((F.localChart a).symm x)
        (F.fromCoords a x v) (F.fromCoords a x w) := by
    intro v w
    have hfrom : mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
        (F.localChart a).target x = F.fromCoords a x :=
      mfderivWithin_of_isOpen (isOpen_extChartAt_target a) hx
    rw [← hfrom]
    rfl
  have hinvcoords : ∀ u : F.target.E,
      F.fromCoords a x (F.toCoords a ((F.localChart a).symm x) u) = u := by
    intro u
    let A : F.target.E →ₗ[ℝ] F.target.E := (F.toCoords a ((F.localChart a).symm x)).toLinearMap
    let B : F.target.E →ₗ[ℝ] F.target.E := (F.fromCoords a x).toLinearMap
    have hAB : A.comp B = LinearMap.id :=
      LinearMap.ext fun w => Connection.toCoords_fromCoords F a hx w
    exact LinearMap.congr_fun (LinearMap.comp_eq_id_comm.1 hAB) u
  have hinj : Function.Injective (Connection.chartForm F a x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : F.fromCoords a x v = (0 : F.target.E) := by
      refine (F.target.σ.nondegenerate ((F.localChart a).symm x)) (F.fromCoords a x v)
        fun u => ?_
      have := DFunLike.congr_fun hv (F.toCoords a ((F.localChart a).symm x) u)
      rw [hform] at this
      exact (congrArg _ (hinvcoords u)).symm.trans this
    have := Connection.toCoords_fromCoords F a hx v
    change F.toCoords a ((F.localChart a).symm x) (F.fromCoords a x v) = v at this
    rw [h0, map_zero] at this
    exact this.symm
  have hdim : Module.finrank ℝ F.target.E = Module.finrank ℝ (F.target.E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F.target.E)
      (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  let e := (LinearMap.linearEquivOfInjective (Connection.chartForm F a x).toLinearMap hinj
    hdim).toContinuousLinearEquiv
  exact ⟨e, ContinuousLinearMap.ext fun v => rfl⟩

/-- The metric built from a value `j` of the almost complex structure. -/
def gForm (y : F.target.E) (j : F.target.E →L[ℝ] F.target.E) :
    F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ F.target.E F.target.E ℝ).flip j).comp (Connection.chartForm F a y)

theorem gForm_apply (y : F.target.E) (j : F.target.E →L[ℝ] F.target.E) (v w : F.target.E) :
    gForm F a y j v w = Connection.chartForm F a y v (j w) := rfl

/-- The derivative of the metric built from the one-jet `(j, dj)`. -/
def gDer (y : F.target.E) (j : F.target.E →L[ℝ] F.target.E)
    (dj : F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E) :
    F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ F.target.E (F.target.E →L[ℝ] ℝ) (F.target.E →L[ℝ] ℝ))
      ((ContinuousLinearMap.compL ℝ F.target.E F.target.E ℝ).flip j)).comp
      (fderiv ℝ (Connection.chartForm F a) y) +
    (((ContinuousLinearMap.compL ℝ F.target.E (F.target.E →L[ℝ] ℝ) (F.target.E →L[ℝ] ℝ)).flip
      (Connection.chartForm F a y)).comp
      (ContinuousLinearMap.compL ℝ F.target.E F.target.E ℝ).flip).comp dj

theorem gDer_apply (y : F.target.E) (j : F.target.E →L[ℝ] F.target.E)
    (dj : F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E) (u v w : F.target.E) :
    gDer F a y j dj u v w =
      fderiv ℝ (Connection.chartForm F a) y u v (j w) +
        Connection.chartForm F a y v (dj u w) := rfl

/-- The Koszul combination as a continuous linear map. -/
def koszulL : (F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) →L[ℝ]
    (F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := Connection.koszul F
      map_add' := fun D D' => by
        refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
          ContinuousLinearMap.ext fun w => ?_
        simp only [ContinuousLinearMap.add_apply, Connection.koszul_apply]
        ring
      map_smul' := fun c D => by
        refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
          ContinuousLinearMap.ext fun w => ?_
        simp only [ContinuousLinearMap.smul_apply, Connection.koszul_apply, RingHom.id_apply,
          smul_eq_mul]
        ring }

theorem koszulL_apply (D : F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) :
    koszulL F D = Connection.koszul F D := rfl

/-- The Levi-Civita coefficients as a function of the chart point and the one-jet of `J`. -/
def lcJet (y : F.target.E) (j : F.target.E →L[ℝ] F.target.E)
    (dj : F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E) :
    F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E :=
  (ContinuousLinearMap.compL ℝ F.target.E (F.target.E →L[ℝ] ℝ) F.target.E
    (ContinuousLinearMap.inverse (gForm F a y j))).comp (koszulL F (gDer F a y j dj))

/-- The J-linear connection as a function of the chart point and the one-jet of `J`. -/
def corrJet (y : F.target.E) (j : F.target.E →L[ℝ] F.target.E)
    (dj : F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E) :
    F.target.E →L[ℝ] F.target.E →L[ℝ] F.target.E :=
  (1 / 2 : ℝ) • (lcJet F a y j dj -
    (((ContinuousLinearMap.compL ℝ F.target.E F.target.E F.target.E) j).comp
      (dj + (((ContinuousLinearMap.compL ℝ F.target.E F.target.E F.target.E).flip j).comp
        (lcJet F a y j dj)))))

/-- The Hamiltonian field as a function of the chart point and the differential of `H`. -/
def fieldJet (y : F.target.E) (dh : F.target.E →L[ℝ] ℝ) : F.target.E :=
  ContinuousLinearMap.inverse (Connection.chartForm F a y) dh

/-- The derivative of the Hamiltonian field as a function of the two-jet of `H`. -/
def dfieldJet (y : F.target.E) (dh : F.target.E →L[ℝ] ℝ)
    (d2h : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) : F.target.E →L[ℝ] F.target.E :=
  (ContinuousLinearMap.inverse (Connection.chartForm F a y)).comp
    (d2h - (fderiv ℝ (Connection.chartForm F a) y).flip (fieldJet F a y dh))

/-! ### Identification with the geometric objects -/

theorem gForm_complexAt (s : ℝ) (y : F.target.E) :
    gForm F a y (F.complexAt s a y) = Connection.gAt F s a y := rfl

theorem differentiableAt_complexAt (s : ℝ) {y : F.target.E} (hy : y ∈ (F.localChart a).target) :
    DifferentiableAt ℝ (F.complexAt s a) y := by
  have h : ContDiffOn ℝ ∞ (F.complexAt s a) (F.localChart a).target := by
    refine contDiffOn_clm_apply.2 fun w => ?_
    exact (Connection.contDiffOn_complexAt_apply F a w).comp
      (contDiffOn_const.prod contDiffOn_id) fun y hy => ⟨mem_univ _, hy⟩
  exact (h.contDiffAt ((isOpen_target F a).mem_nhds hy)).differentiableAt
    (by exact_mod_cast le_top)

theorem differentiableAt_chartForm {y : F.target.E} (hy : y ∈ (F.localChart a).target) :
    DifferentiableAt ℝ (Connection.chartForm F a) y :=
  ((Connection.contDiffOn_chartForm F a).contDiffAt
    ((isOpen_target F a).mem_nhds hy)).differentiableAt (by exact_mod_cast le_top)

theorem gDer_complexAt (s : ℝ) {y : F.target.E} (hy : y ∈ (F.localChart a).target) :
    gDer F a y (F.complexAt s a y) (fderiv ℝ (F.complexAt s a) y) = Connection.dg F s a y := by
  have h1 := (differentiableAt_complexAt F a s hy).hasFDerivAt
  have h2 := (differentiableAt_chartForm F a hy).hasFDerivAt
  have h3 := (((ContinuousLinearMap.compL ℝ F.target.E F.target.E ℝ).flip).hasFDerivAt.comp y
    h1).clm_comp h2
  have h4 : HasFDerivAt (Connection.gAt F s a)
      (gDer F a y (F.complexAt s a y) (fderiv ℝ (F.complexAt s a) y)) y := h3
  exact h4.fderiv.symm

theorem lcJet_eq (s : ℝ) {y : F.target.E} (hy : y ∈ (F.localChart a).target) :
    lcJet F a y (F.complexAt s a y) (fderiv ℝ (F.complexAt s a) y) =
      Connection.lcCoeff F s a y := by
  unfold lcJet
  rw [koszulL_apply, gDer_complexAt F a s hy, gForm_complexAt]
  rfl

theorem lc_eq (C : FloerConnectionData F) (s : ℝ) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) : C.lc s a y = Connection.lcCoeff F s a y :=
  (Connection.leviCivita_exists_unique F).2 C
    { lc := Connection.lcCoeff F, smooth := Connection.smooth_lcCoeff F,
      changes := Connection.changes_lcCoeff F, symmetric := Connection.symmetric_lcCoeff F,
      metric := Connection.metric_lcCoeff F } s a y hy

theorem corrJet_eq (C : FloerConnectionData F) (s : ℝ) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) :
    corrJet F a y (F.complexAt s a y) (fderiv ℝ (F.complexAt s a) y) = C.corrected s a y := by
  unfold corrJet
  rw [lcJet_eq F a s hy, ← lc_eq F a C s hy]
  rfl

/-- The differential in the point variable of the Hamiltonian in the chart. -/
def dH (q : (ℝ × ℝ) × F.target.E) : F.target.E →L[ℝ] ℝ :=
  (fderiv ℝ (F.path.hCoord a) q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E)

/-- The second differential in the point variable. -/
def d2H (q : (ℝ × ℝ) × F.target.E) : F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ :=
  (fderiv ℝ (dH F a) q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) F.target.E)

theorem isOpen_hdomain :
    IsOpen (univ ×ˢ (F.localChart a).target : Set ((ℝ × ℝ) × F.target.E)) :=
  isOpen_univ.prod (isOpen_target F a)

theorem dH_smooth : ContDiffOn ℝ ∞ (dH F a) (univ ×ˢ (F.localChart a).target) := by
  have h : ContDiffOn ℝ ∞ (F.path.hCoord a) (univ ×ˢ (F.localChart a).target) :=
    path_hCoord_smooth F.path a
  exact (h.fderiv_of_isOpen (isOpen_hdomain F a) (by exact_mod_cast le_top)).clm_comp
    contDiffOn_const

theorem d2H_smooth : ContDiffOn ℝ ∞ (d2H F a) (univ ×ˢ (F.localChart a).target) :=
  ((dH_smooth F a).fderiv_of_isOpen (isOpen_hdomain F a) (by exact_mod_cast le_top)).clm_comp
    contDiffOn_const

theorem chartForm_field (z : ℝ × ℝ) {x : F.target.E} (hx : x ∈ (F.localChart a).target) :
    Connection.chartForm F a x (F.fieldAt z a x) = dH F a (z, x) := by
  have hh : ContDiffOn ℝ ∞ (F.path.hCoord a) (univ ×ˢ (F.localChart a).target) :=
    path_hCoord_smooth F.path a
  have hd0 : DifferentiableAt ℝ (F.path.hCoord a) (z, x) :=
    (hh.contDiffAt ((isOpen_hdomain F a).mem_nhds ⟨mem_univ _, hx⟩)).differentiableAt
      (by exact_mod_cast le_top)
  have hpart : fderiv ℝ (fun x' => F.path.hCoord a (z, x')) x = dH F a (z, x) :=
    (hd0.hasFDerivAt.comp x (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z x)).fderiv
  set H : F.target.M → ℝ := fun m => F.path.H z.2 m z.1 with hH
  have hHs : ContMDiff F.target.I 𝓘(ℝ, ℝ) ∞ H :=
    F.path.smoothH.comp ((contMDiff_const (c := z)).prod_mk contMDiff_id)
  have hinvcoords : ∀ u : F.target.E,
      F.fromCoords a x (F.toCoords a ((F.localChart a).symm x) u) = u := by
    intro u
    let A : F.target.E →ₗ[ℝ] F.target.E := (F.toCoords a ((F.localChart a).symm x)).toLinearMap
    let B : F.target.E →ₗ[ℝ] F.target.E := (F.fromCoords a x).toLinearMap
    have hAB : A.comp B = LinearMap.id :=
      LinearMap.ext fun w => Connection.toCoords_fromCoords F a hx w
    exact LinearMap.congr_fun (LinearMap.comp_eq_id_comm.1 hAB) u
  have hform : ∀ v w : F.target.E,
      Connection.chartForm F a x v w = F.target.σ.omega ((F.localChart a).symm x)
        (F.fromCoords a x v) (F.fromCoords a x w) := by
    intro v w
    have hfrom : mfderivWithin 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm
        (F.localChart a).target x = F.fromCoords a x :=
      mfderivWithin_of_isOpen (isOpen_extChartAt_target a) hx
    rw [← hfrom]
    rfl
  rw [← hpart]
  refine ContinuousLinearMap.ext fun v => ?_
  have hsymm : MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm x :=
    (Connection.contMDiffAt_symm F a hx).mdifferentiableAt (by exact_mod_cast le_top)
  have hd : fderiv ℝ (fun x' => F.path.hCoord a (z, x')) x v =
      mfderiv F.target.I 𝓘(ℝ, ℝ) H ((F.localChart a).symm x) (F.fromCoords a x v) := by
    have hc := mfderiv_comp x (I' := F.target.I) (g := H) (f := (F.localChart a).symm)
      ((hHs _).mdifferentiableAt (by exact_mod_cast le_top)) hsymm
    rw [mfderiv_eq_fderiv] at hc
    exact DFunLike.congr_fun hc v
  rw [hd, hform]
  have hX : F.fromCoords a x (F.fieldAt z a x) =
      hamiltonianField F.target.σ H ((F.localChart a).symm x) :=
    hinvcoords _
  rw [hX]
  exact hamiltonianField_spec F.target.σ H ((F.localChart a).symm x) (F.fromCoords a x v)

theorem fieldAt_eq (z : ℝ × ℝ) {x : F.target.E} (hx : x ∈ (F.localChart a).target) :
    F.fieldAt z a x = fieldJet F a x (dH F a (z, x)) := by
  obtain ⟨e, he⟩ := chartForm_equiv F a hx
  unfold fieldJet
  rw [← chartForm_field F a z hx, ← he, ContinuousLinearMap.inverse_equiv]
  exact (e.symm_apply_apply _).symm

theorem fieldAt_smooth (z : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (F.fieldAt z a) (F.localChart a).target := by
  have h := FloerOperatorBound.RegularityLocal.contDiffOn_fieldAt F a
  exact h.comp ((contDiffOn_const (c := z)).prod contDiffOn_id) fun x hx => ⟨mem_univ _, hx⟩

theorem fderiv_fieldAt_eq (z : ℝ × ℝ) {x : F.target.E} (hx : x ∈ (F.localChart a).target) :
    fderiv ℝ (F.fieldAt z a) x = dfieldJet F a x (dH F a (z, x)) (d2H F a (z, x)) := by
  have hX : DifferentiableAt ℝ (F.fieldAt z a) x :=
    ((fieldAt_smooth F a z).contDiffAt ((isOpen_target F a).mem_nhds hx)).differentiableAt
      (by exact_mod_cast le_top)
  have hcf := (differentiableAt_chartForm F a hx).hasFDerivAt
  have h1 := hcf.clm_apply hX.hasFDerivAt
  have hdh : DifferentiableAt ℝ (dH F a) (z, x) :=
    ((dH_smooth F a).contDiffAt
      ((isOpen_hdomain F a).mem_nhds ⟨mem_univ _, hx⟩)).differentiableAt
        (by exact_mod_cast le_top)
  have h2 : HasFDerivAt (fun x' => dH F a (z, x')) (d2H F a (z, x)) x :=
    hdh.hasFDerivAt.comp x (hasFDerivAt_prod_mk_right (𝕜 := ℝ) z x)
  have h3 : HasFDerivAt (fun x' => Connection.chartForm F a x' (F.fieldAt z a x'))
      (d2H F a (z, x)) x := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_target F a).mem_nhds hx] with x' hx'
    exact chartForm_field F a z hx'
  have h4 := h1.unique h3
  obtain ⟨e, he⟩ := chartForm_equiv F a hx
  have h5 : (Connection.chartForm F a x).comp (fderiv ℝ (F.fieldAt z a) x) =
      d2H F a (z, x) - (fderiv ℝ (Connection.chartForm F a) x).flip (F.fieldAt z a x) := by
    rw [eq_sub_iff_add_eq]
    exact h4
  unfold dfieldJet
  rw [← fieldAt_eq F a z hx, ← h5, ← he, ContinuousLinearMap.inverse_equiv]
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

end Jet

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
