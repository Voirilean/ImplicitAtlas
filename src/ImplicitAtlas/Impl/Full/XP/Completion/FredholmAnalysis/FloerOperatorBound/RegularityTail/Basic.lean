import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Ends
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarGeometry
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic

/-!
Pardon, arXiv:1309.2370v6, (C.13.4): the weighted `W^{k-1,2,δ}` tails of the solutions of the
weak linearised Floer equation.

Far along an end, in the coordinates of the orbit tube, the components of `η` are almost
everywhere a linear expression in the tube coordinates `χ` of `ξ` and their first weak
derivatives, with coefficients which are smooth functions of the time, the logarithm `w` of the
cylinder map and the first derivatives of `w`.  The coefficients do not depend on the axial
coordinate once the Hamiltonian and the almost complex structure are constant.  Finitely many
target charts are combined by a partition of unity of the circle, and the weighted multiplication
estimate gives the tail bound.  The reduction to multiplication is not spelled out in the paper.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (deriv_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
  (leftCLM rightCLM leftCLM_append rightCLM_append value_time value_axis contDiffOn_fieldAt
    contDiffOn_fderiv_fieldAt)
open scoped Manifold ContDiff Topology ENNReal

private theorem two_exponent : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem pointwise_cond {k l : ℕ} (h : l + 2 ≤ k) :
    ChartSobolevPointwiseCondition k l 2 := by
  unfold ChartSobolevPointwiseCondition
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h' : (l : ℝ) + 2 ≤ k := by exact_mod_cast h
  rw [h2]
  linarith

/-! ### The symbols at a constant axial coordinate -/

section Const

variable {F : FloerCylinderInput} (C : FloerConnectionData F)

local instance : FiniteDimensional ℝ F.target.E := F.target.σ.finite

theorem complexAt_const {s s' : ℝ} (hJ : F.path.J s = F.path.J s') (a : F.target.M) :
    F.complexAt s a = F.complexAt s' a := by
  funext y
  simp only [FloerCylinderInput.complexAt, hJ]

theorem corrected_const {s s' : ℝ} (hJ : F.path.J s = F.path.J s') (a : F.target.M)
    {y : F.target.E} (hy : y ∈ (F.localChart a).target) :
    C.corrected s a y = C.corrected s' a y := by
  have hm : F.metricAt s a = F.metricAt s' a := by
    funext y v w
    simp only [FloerCylinderInput.metricAt, FloerCylinderInput.floerMetric, hJ]
  have hl : C.lc s a y = C.lc s' a y := by
    ext u v
    refine Connection.connection_unique F (Connection.gAt F s a y) (Connection.gAt_symm F s a hy)
      (fun _ hv => Connection.gAt_pos F s a hy hv) (fun u v => C.lc s a y u v)
      (fun u v => C.lc s' a y u v) (C.symmetric s a y hy) (C.symmetric s' a y hy)
      (fun u p q => ?_) u v
    simp only [← Connection.metricAt_eq F s a hy]
    rw [← C.metric s a y hy, hm, ← C.metric s' a y hy]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp only [FloerConnectionData.corrected_apply, complexAt_const hJ a, hl]

theorem fieldAt_const {s s' : ℝ} (hH : F.path.H s = F.path.H s') (a : F.target.M) (t : ℝ) :
    F.fieldAt (t, s) a = F.fieldAt (t, s') a := by
  funext y
  simp only [FloerCylinderInput.fieldAt, hH]

end Const

/-! ### The coordinates of the tube in a target chart -/

section Chart

variable {F : FloerCylinderInput} (C : FloerConnectionData F) (a : F.target.M)
  {p : FloerEnd F.target} (A : FloerTube p)

local instance : FiniteDimensional ℝ F.target.E := F.target.σ.finite

/-- Points of the tube which lie in the chart. -/
def tubeDom : Set (ℝ × (Fin A.n → ℝ)) :=
  {q | q.2 ∈ A.dom (q.1 : FloerTime) ∧ A.exp (q.1 : FloerTime) q.2 ∈ (F.localChart a).source}

/-- The chart expression of the tube exponential. -/
def expC (q : ℝ × (Fin A.n → ℝ)) : F.target.E :=
  F.localChart a (A.exp (q.1 : FloerTime) q.2)

/-- Chart points lying in the tube. -/
def logDom : Set (ℝ × F.target.E) :=
  {q | q.2 ∈ (F.localChart a).target ∧ (F.localChart a).symm q.2 ∈ A.image (q.1 : FloerTime)}

/-- The chart expression of the tube logarithm. -/
def logC (q : ℝ × F.target.E) : Fin A.n → ℝ :=
  A.log (q.1 : FloerTime) ((F.localChart a).symm q.2)

/-- The derivative of the exponential in the fibre. -/
def mM (q : ℝ × (Fin A.n → ℝ)) : (Fin A.n → ℝ) →L[ℝ] F.target.E :=
  (fderiv ℝ (expC a A) q).comp (ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ))

/-- The derivative of the logarithm in the chart. -/
def gG (q : ℝ × (Fin A.n → ℝ)) : F.target.E →L[ℝ] (Fin A.n → ℝ) :=
  (fderiv ℝ (logC a A) (q.1, expC a A q)).comp (ContinuousLinearMap.inr ℝ ℝ F.target.E)

theorem isOpen_tubeDom : IsOpen (tubeDom a A) := by
  haveI := F.target.σ.manifold
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hc : ContinuousOn (fun q : ℝ × (Fin A.n → ℝ) => A.exp (q.1 : FloerTime) q.2)
      {q | q.2 ∈ A.dom (q.1 : FloerTime)} := A.smoothExp.continuousOn
  exact hc.isOpen_inter_preimage A.openDom (isOpen_extChartAt_source a)

theorem contDiffOn_expC : ContDiffOn ℝ ∞ (expC a A) (tubeDom a A) := by
  haveI := F.target.σ.manifold
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) F.target.I ∞
      (fun q : ℝ × (Fin A.n → ℝ) => A.exp (q.1 : FloerTime) q.2) (tubeDom a A) :=
    A.smoothExp.mono fun q hq => hq.1
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, F.target.E) ∞
      (expC a A) (tubeDom a A) := by
    refine (contMDiffOn_extChartAt (I := F.target.I) (n := ∞) (x := a)).comp h1 fun q hq => ?_
    rw [← extChartAt_source F.target.I]
    exact hq.2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact h2.contDiffOn

theorem isOpen_logDom : IsOpen (logDom a A) := by
  haveI := F.target.σ.manifold
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  set D : Set (ℝ × F.target.E) := {q | q.2 ∈ (F.localChart a).target} with hD
  have hDo : IsOpen D := (isOpen_extChartAt_target a).preimage continuous_snd
  have hc : ContinuousOn (fun q : ℝ × F.target.E => (q.1, (F.localChart a).symm q.2)) D :=
    continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm (I := F.target.I) a).comp continuous_snd.continuousOn
        fun q hq => hq)
  exact hc.isOpen_inter_preimage hDo A.openImage

theorem contDiffOn_logC : ContDiffOn ℝ ∞ (logC a A) (logDom a A) := by
  haveI := F.target.σ.manifold
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F.target.E)) F.target.I ∞
      (fun q : ℝ × F.target.E => (F.localChart a).symm q.2) (logDom a A) :=
    (contMDiffOn_extChartAt_symm (I := F.target.I) (n := ∞) a).comp contMDiffOn_snd
      fun q hq => hq.1
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F.target.E)) (𝓘(ℝ, ℝ).prod F.target.I) ∞
      (fun q : ℝ × F.target.E => (q.1, (F.localChart a).symm q.2)) (logDom a A) :=
    contMDiffOn_fst.prod_mk h1
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F.target.E)) 𝓘(ℝ, Fin A.n → ℝ) ∞
      (logC a A) (logDom a A) := A.smoothLog.comp h2 fun q hq => hq.2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
  exact h3.contDiffOn

theorem expC_maps : MapsTo (fun q => (q.1, expC a A q)) (tubeDom a A) (logDom a A) := by
  intro q hq
  refine ⟨(F.localChart a).map_source hq.2, ?_⟩
  show (F.localChart a).symm (F.localChart a (A.exp (q.1 : FloerTime) q.2)) ∈
    A.image (q.1 : FloerTime)
  rw [(F.localChart a).left_inv hq.2]
  exact (A.log_exp _ _ hq.1).1

theorem contDiffOn_mM : ContDiffOn ℝ ∞ (mM a A) (tubeDom a A) :=
  ((contDiffOn_expC a A).fderiv_of_isOpen (isOpen_tubeDom a A)
    (by exact_mod_cast le_top)).clm_comp contDiffOn_const

theorem contDiffOn_gG : ContDiffOn ℝ ∞ (gG a A) (tubeDom a A) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (logC a A)) (logDom a A) :=
    (contDiffOn_logC a A).fderiv_of_isOpen (isOpen_logDom a A) (by exact_mod_cast le_top)
  have h2 := h1.comp (contDiffOn_fst.prod (contDiffOn_expC a A)) (expC_maps a A)
  have h3 := h2.clm_comp (contDiffOn_const
    (c := ContinuousLinearMap.inr ℝ ℝ F.target.E) (s := tubeDom a A))
  exact h3

/-- The derivative of the logarithm, through the chart. -/
theorem mfderiv_log {t : ℝ} {w : Fin A.n → ℝ} (h : (t, w) ∈ tubeDom a A)
    (v : TangentSpace F.target.I (A.exp (t : FloerTime) w)) :
    (mfderiv F.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (t : FloerTime))
        (A.exp (t : FloerTime) w) v : Fin A.n → ℝ) =
      gG a A (t, w) (F.toCoords a (A.exp (t : FloerTime) w) v) := by
  haveI := F.target.σ.manifold
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  obtain ⟨x, hx⟩ : ∃ x, A.exp (t : FloerTime) w = x := ⟨_, rfl⟩
  revert v
  rw [hx]
  intro v
  have hxs : x ∈ (F.localChart a).source := by
    rw [← hx]
    exact h.2
  have hxc := hxs
  rw [show (F.localChart a) = extChartAt F.target.I a from rfl, extChartAt_source] at hxc
  have hmem : (t, F.localChart a x) ∈ logDom a A := by
    rw [← hx]
    exact expC_maps a A h
  have hdiff : DifferentiableAt ℝ (logC a A) (t, F.localChart a x) :=
    ((contDiffOn_logC a A).contDiffAt ((isOpen_logDom a A).mem_nhds hmem)).differentiableAt
      (by exact_mod_cast le_top)
  have hpart := hdiff.hasFDerivAt.comp (F.localChart a x)
    (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t (F.localChart a x))
  have heq : A.log (t : FloerTime) =ᶠ[𝓝 x]
      ((logC a A ∘ Prod.mk t) ∘ (F.localChart a)) := by
    filter_upwards [(isOpen_extChartAt_source (I := F.target.I) a).mem_nhds hxs] with z hz
    show A.log (t : FloerTime) z = A.log (t : FloerTime) ((F.localChart a).symm
      (F.localChart a z))
    rw [(F.localChart a).left_inv hz]
  have hD := heq.mfderiv_eq (I := F.target.I) (I' := 𝓘(ℝ, Fin A.n → ℝ))
  rw [mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.2 hpart.differentiableAt)
    (mdifferentiableAt_extChartAt hxc), mfderiv_eq_fderiv, hpart.fderiv] at hD
  have e : gG a A (t, w) = (fderiv ℝ (logC a A) (t, F.localChart a x)).comp
      (ContinuousLinearMap.inr ℝ ℝ F.target.E) := by
    rw [← hx]
    rfl
  rw [e]
  exact DFunLike.congr_fun hD v

theorem mM_gG {t : ℝ} {w : Fin A.n → ℝ} (h : (t, w) ∈ tubeDom a A) (v : F.target.E) :
    mM a A (t, w) (gG a A (t, w) v) = v := by
  set y := expC a A (t, w) with hy
  have hmem : (t, y) ∈ logDom a A := expC_maps a A h
  have hlog : logC a A (t, y) = w := by
    show A.log (t : FloerTime) ((F.localChart a).symm (F.localChart a
      (A.exp (t : FloerTime) w))) = w
    rw [(F.localChart a).left_inv h.2]
    exact (A.log_exp _ _ h.1).2
  have h1 : DifferentiableAt ℝ (logC a A) (t, y) :=
    ((contDiffOn_logC a A).contDiffAt ((isOpen_logDom a A).mem_nhds hmem)).differentiableAt
      (by exact_mod_cast le_top)
  have h2 : DifferentiableAt ℝ (expC a A) (t, w) :=
    ((contDiffOn_expC a A).contDiffAt ((isOpen_tubeDom a A).mem_nhds h)).differentiableAt
      (by exact_mod_cast le_top)
  have h3 : HasFDerivAt (fun z => logC a A (t, z))
      ((fderiv ℝ (logC a A) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ F.target.E)) y :=
    h1.hasFDerivAt.comp y (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t y)
  have h4 : HasFDerivAt (fun u => expC a A (t, u)) (mM a A (t, w)) w :=
    h2.hasFDerivAt.comp w (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t w)
  have h5 : HasFDerivAt ((fun u => expC a A (t, u)) ∘ fun z => logC a A (t, z))
      ((mM a A (t, w)).comp (gG a A (t, w))) y := by
    refine HasFDerivAt.comp y ?_ h3
    rw [hlog]
    exact h4
  have h6 : ((fun u => expC a A (t, u)) ∘ fun z => logC a A (t, z)) =ᶠ[𝓝 y] id := by
    have ho : IsOpen {z : F.target.E | (t, z) ∈ logDom a A} :=
      (isOpen_logDom a A).preimage (continuous_const.prod_mk continuous_id)
    filter_upwards [ho.mem_nhds hmem] with z hz
    show F.localChart a (A.exp (t : FloerTime)
      (A.log (t : FloerTime) ((F.localChart a).symm z))) = z
    rw [(A.exp_log _ _ hz.2).2, (F.localChart a).right_inv hz.1]
  have h7 := (h5.congr_of_eventuallyEq h6.symm).unique (hasFDerivAt_id y)
  exact DFunLike.congr_fun h7 v

/-! ### The coefficient -/

/-- Time and logarithm among the coefficient arguments. -/
def baseOf (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) : ℝ × (Fin A.n → ℝ) :=
  (q.1, leftCLM A.n (A.n + A.n) q.2)

def w0Of (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) : Fin A.n → ℝ :=
  leftCLM A.n A.n (rightCLM A.n (A.n + A.n) q.2)

def w1Of (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) : Fin A.n → ℝ :=
  rightCLM A.n A.n (rightCLM A.n (A.n + A.n) q.2)

def pchi : (Fin (A.n + (A.n + A.n)) → ℝ) →L[ℝ] (Fin A.n → ℝ) := leftCLM A.n (A.n + A.n)

def pchi0 : (Fin (A.n + (A.n + A.n)) → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (leftCLM A.n A.n).comp (rightCLM A.n (A.n + A.n))

def pchi1 : (Fin (A.n + (A.n + A.n)) → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (rightCLM A.n A.n).comp (rightCLM A.n (A.n + A.n))

/-- The time component of the unprojected derivative. -/
def timeT (s : ℝ) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ))
    (z : Fin (A.n + (A.n + A.n)) → ℝ) : F.target.E :=
  fderiv ℝ (mM a A) (baseOf A q) (1, w0Of A q) (pchi A z) + mM a A (baseOf A q) (pchi0 A z) +
    C.corrected s a (expC a A (baseOf A q)) (mM a A (baseOf A q) (pchi A z))
      (fderiv ℝ (expC a A) (baseOf A q) (1, w0Of A q)) -
    (fderiv ℝ (F.fieldAt (q.1, s) a) (expC a A (baseOf A q))
        (mM a A (baseOf A q) (pchi A z)) +
      C.corrected s a (expC a A (baseOf A q)) (mM a A (baseOf A q) (pchi A z))
        (F.fieldAt (q.1, s) a (expC a A (baseOf A q))))

/-- The axial component of the unprojected derivative. -/
def axisT (s σ : ℝ) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ))
    (z : Fin (A.n + (A.n + A.n)) → ℝ) : F.target.E :=
  σ • fderiv ℝ (mM a A) (baseOf A q) (0, w1Of A q) (pchi A z) +
    σ • mM a A (baseOf A q) (pchi1 A z) +
    C.corrected s a (expC a A (baseOf A q)) (mM a A (baseOf A q) (pchi A z))
      (σ • fderiv ℝ (expC a A) (baseOf A q) (0, w1Of A q))

def valT (s σ : ℝ) (d : Fin 2) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ))
    (z : Fin (A.n + (A.n + A.n)) → ℝ) : F.target.E :=
  (1 / 2 : ℝ) • (if d = 0 then
      timeT C a A s q z - F.complexAt s a (expC a A (baseOf A q)) (axisT C a A s σ q z)
    else
      axisT C a A s σ q z + F.complexAt s a (expC a A (baseOf A q)) (timeT C a A s q z))

theorem timeT_add (s : ℝ) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ))
    (z z' : Fin (A.n + (A.n + A.n)) → ℝ) :
    timeT C a A s q (z + z') = timeT C a A s q z + timeT C a A s q z' := by
  simp only [timeT, map_add, ContinuousLinearMap.add_apply]
  abel

theorem timeT_smul (s : ℝ) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) (r : ℝ)
    (z : Fin (A.n + (A.n + A.n)) → ℝ) :
    timeT C a A s q (r • z) = r • timeT C a A s q z := by
  simp only [timeT, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_add, smul_sub]

theorem axisT_add (s σ : ℝ) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ))
    (z z' : Fin (A.n + (A.n + A.n)) → ℝ) :
    axisT C a A s σ q (z + z') = axisT C a A s σ q z + axisT C a A s σ q z' := by
  simp only [axisT, map_add, ContinuousLinearMap.add_apply, smul_add]
  abel

theorem axisT_smul (s σ : ℝ) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) (r : ℝ)
    (z : Fin (A.n + (A.n + A.n)) → ℝ) :
    axisT C a A s σ q (r • z) = r • axisT C a A s σ q z := by
  simp only [axisT, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_add,
    smul_comm r σ]

def valL (s σ : ℝ) (d : Fin 2) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) :
    (Fin (A.n + (A.n + A.n)) → ℝ) →ₗ[ℝ] F.target.E where
  toFun z := valT C a A s σ d q z
  map_add' z z' := by
    simp only [valT, timeT_add, axisT_add]
    split_ifs <;> simp only [map_add] <;> module
  map_smul' r z := by
    simp only [valT, timeT_smul, axisT_smul, RingHom.id_apply]
    split_ifs <;> simp only [_root_.map_smul] <;> module

/-- The coefficient of the tube coordinates of `η`. -/
def coef (s σ : ℝ) (d : Fin 2) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) :
    (Fin (A.n + (A.n + A.n)) → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (gG a A (baseOf A q)).comp (LinearMap.toContinuousLinearMap (valL C a A s σ d q))

theorem coef_apply (s σ : ℝ) (d : Fin 2) (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ))
    (z : Fin (A.n + (A.n + A.n)) → ℝ) :
    coef C a A s σ d q z = gG a A (baseOf A q) (valT C a A s σ d q z) := rfl

theorem contDiffOn_coef (s σ : ℝ) (d : Fin 2) :
    ContDiffOn ℝ ∞ (coef C a A s σ d) (baseOf A ⁻¹' tubeDom a A) := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  set Ω : Set (ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) := baseOf A ⁻¹' tubeDom a A with hΩ
  have hb : ContDiff ℝ ∞ (baseOf A) :=
    contDiff_fst.prod ((leftCLM A.n (A.n + A.n)).contDiff.comp contDiff_snd)
  have hmaps : MapsTo (baseOf A) Ω (tubeDom a A) := fun q hq => hq
  have hw0 : ContDiffOn ℝ ∞ (w0Of A) Ω :=
    (((leftCLM A.n A.n).comp (rightCLM A.n (A.n + A.n))).contDiff.comp contDiff_snd).contDiffOn
  have hw1 : ContDiffOn ℝ ∞ (w1Of A) Ω :=
    (((rightCLM A.n A.n).comp (rightCLM A.n (A.n + A.n))).contDiff.comp contDiff_snd).contDiffOn
  have hE : ContDiffOn ℝ ∞ (fun q => expC a A (baseOf A q)) Ω :=
    (contDiffOn_expC a A).comp hb.contDiffOn hmaps
  have hEt : MapsTo (fun q => expC a A (baseOf A q)) Ω (F.localChart a).target :=
    fun q hq => (F.localChart a).map_source hq.2
  have hM : ContDiffOn ℝ ∞ (fun q => mM a A (baseOf A q)) Ω :=
    (contDiffOn_mM a A).comp hb.contDiffOn hmaps
  have hDM : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (mM a A) (baseOf A q)) Ω :=
    ((contDiffOn_mM a A).fderiv_of_isOpen (isOpen_tubeDom a A)
      (by exact_mod_cast le_top)).comp hb.contDiffOn hmaps
  have hDE : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (expC a A) (baseOf A q)) Ω :=
    ((contDiffOn_expC a A).fderiv_of_isOpen (isOpen_tubeDom a A)
      (by exact_mod_cast le_top)).comp hb.contDiffOn hmaps
  have hsE : ContDiffOn ℝ ∞ (fun q => (s, expC a A (baseOf A q))) Ω :=
    contDiffOn_const.prod hE
  have hsm : MapsTo (fun q => (s, expC a A (baseOf A q))) Ω
      (univ ×ˢ (F.localChart a).target) := fun q hq => ⟨mem_univ _, hEt hq⟩
  have hfE : ContDiffOn ℝ ∞ (fun q => ((q.1, s), expC a A (baseOf A q))) Ω :=
    (contDiffOn_fst.prod contDiffOn_const).prod hE
  have hfm : MapsTo (fun q => ((q.1, s), expC a A (baseOf A q))) Ω
      (univ ×ˢ (F.localChart a).target) := fun q hq => ⟨mem_univ _, hEt hq⟩
  have hA : ContDiffOn ℝ ∞ (fun q => C.corrected s a (expC a A (baseOf A q))) Ω := by
    have h0 := (Connection.corrected_smooth_changes F C).1 a
    have h := h0.comp hsE hsm
    exact h
  have hJ : ContDiffOn ℝ ∞ (fun q => F.complexAt s a (expC a A (baseOf A q))) Ω := by
    have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × F.target.E => F.complexAt q.1 a q.2)
        (univ ×ˢ (F.localChart a).target) :=
      contDiffOn_clm_apply.2 fun w => Connection.contDiffOn_complexAt_apply F a w
    have h := h0.comp hsE hsm
    exact h
  have hX : ContDiffOn ℝ ∞ (fun q => F.fieldAt (q.1, s) a (expC a A (baseOf A q))) Ω := by
    have h := (contDiffOn_fieldAt F a).comp hfE hfm
    exact h
  have hDX : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (F.fieldAt (q.1, s) a)
      (expC a A (baseOf A q))) Ω := by
    have h := (contDiffOn_fderiv_fieldAt F a).comp hfE hfm
    exact h
  have c : ∀ u : Fin A.n → ℝ, ContDiffOn ℝ ∞
      (fun _ : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) => u) Ω := fun u => contDiffOn_const
  have hv : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      ((1 : ℝ), w0Of A q)) Ω := contDiffOn_const.prod hw0
  have hv1 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      ((0 : ℝ), w1Of A q)) Ω := contDiffOn_const.prod hw1
  refine contDiffOn_clm_apply.2 fun z => ?_
  have hMz := hM.clm_apply (c (pchi A z))
  have htime : ContDiffOn ℝ ∞ (fun q => timeT C a A s q z) Ω := by
    have h := ((((hDM.clm_apply hv).clm_apply (c (pchi A z))).add
      (hM.clm_apply (c (pchi0 A z)))).add
      ((hA.clm_apply hMz).clm_apply (hDE.clm_apply hv))).sub
      ((hDX.clm_apply hMz).add ((hA.clm_apply hMz).clm_apply hX))
    exact h
  have haxis : ContDiffOn ℝ ∞ (fun q => axisT C a A s σ q z) Ω := by
    have h := ((((hDM.clm_apply hv1).clm_apply (c (pchi A z))).const_smul σ).add
      ((hM.clm_apply (c (pchi1 A z))).const_smul σ)).add
      ((hA.clm_apply hMz).clm_apply ((hDE.clm_apply hv1).const_smul σ))
    exact h
  have hG : ContDiffOn ℝ ∞ (fun q => gG a A (baseOf A q)) Ω :=
    (contDiffOn_gG a A).comp hb.contDiffOn hmaps
  have hval : ContDiffOn ℝ ∞ (fun q => valT C a A s σ d q z) Ω := by
    by_cases hd : d = 0
    · have h := (htime.sub (hJ.clm_apply haxis)).const_smul (1 / 2 : ℝ)
      refine h.congr fun q _ => ?_
      simp only [valT, if_pos hd]
    · have h := (haxis.add (hJ.clm_apply htime)).const_smul (1 / 2 : ℝ)
      refine h.congr fun q _ => ?_
      simp only [valT, if_neg hd]
  have h := hG.clm_apply hval
  exact h

theorem expC_add_one (t : ℝ) (v : Fin A.n → ℝ) : expC a A (t + 1, v) = expC a A (t, v) := by
  have e : (((t + 1 : ℝ)) : FloerTime) = (t : FloerTime) := AddCircle.coe_add_period 1 t
  simp only [expC, e]

theorem logC_add_one (t : ℝ) (v : F.target.E) : logC a A (t + 1, v) = logC a A (t, v) := by
  have e : (((t + 1 : ℝ)) : FloerTime) = (t : FloerTime) := AddCircle.coe_add_period 1 t
  simp only [logC, e]

theorem fderiv_expC_add_one (q : ℝ × (Fin A.n → ℝ)) :
    fderiv ℝ (expC a A) (q.1 + 1, q.2) = fderiv ℝ (expC a A) q := by
  have h : (fun u => expC a A (u + (1, 0))) = expC a A := by
    funext u
    show expC a A (u.1 + 1, u.2 + 0) = expC a A (u.1, u.2)
    rw [add_zero, expC_add_one]
  have h' := fderiv_comp_add_right (𝕜 := ℝ) (f := expC a A) (x := q) (1, 0)
  rw [h] at h'
  have e : q + (1, 0) = (q.1 + 1, q.2) := by
    ext <;> simp
  rw [e] at h'
  exact h'.symm

theorem fderiv_logC_add_one (q : ℝ × F.target.E) :
    fderiv ℝ (logC a A) (q.1 + 1, q.2) = fderiv ℝ (logC a A) q := by
  have h : (fun u => logC a A (u + (1, 0))) = logC a A := by
    funext u
    show logC a A (u.1 + 1, u.2 + 0) = logC a A (u.1, u.2)
    rw [add_zero, logC_add_one]
  have h' := fderiv_comp_add_right (𝕜 := ℝ) (f := logC a A) (x := q) (1, 0)
  rw [h] at h'
  have e : q + (1, 0) = (q.1 + 1, q.2) := by
    ext <;> simp
  rw [e] at h'
  exact h'.symm

theorem mM_add_one (q : ℝ × (Fin A.n → ℝ)) : mM a A (q.1 + 1, q.2) = mM a A q := by
  unfold mM
  rw [fderiv_expC_add_one]

theorem fderiv_mM_add_one (q : ℝ × (Fin A.n → ℝ)) :
    fderiv ℝ (mM a A) (q.1 + 1, q.2) = fderiv ℝ (mM a A) q := by
  have h : (fun u => mM a A (u + (1, 0))) = mM a A := by
    funext u
    show mM a A (u.1 + 1, u.2 + 0) = mM a A (u.1, u.2)
    rw [add_zero, mM_add_one]
  have h' := fderiv_comp_add_right (𝕜 := ℝ) (f := mM a A) (x := q) (1, 0)
  rw [h] at h'
  have e : q + (1, 0) = (q.1 + 1, q.2) := by
    ext <;> simp
  rw [e] at h'
  exact h'.symm

theorem coef_add_one (s σ : ℝ) (d : Fin 2) (t : ℝ) (h : Fin (A.n + (A.n + A.n)) → ℝ) :
    coef C a A s σ d (t + 1, h) = coef C a A s σ d (t, h) := by
  refine ContinuousLinearMap.ext fun z => ?_
  have hb : baseOf A (t + 1, h) = (t + 1, leftCLM A.n (A.n + A.n) h) := rfl
  have hb0 : baseOf A (t, h) = (t, leftCLM A.n (A.n + A.n) h) := rfl
  have hE : expC a A (t + 1, leftCLM A.n (A.n + A.n) h) =
      expC a A (t, leftCLM A.n (A.n + A.n) h) := expC_add_one a A _ _
  have hM := mM_add_one a A (t, leftCLM A.n (A.n + A.n) h)
  have hDM := fderiv_mM_add_one a A (t, leftCLM A.n (A.n + A.n) h)
  have hDE := fderiv_expC_add_one a A (t, leftCLM A.n (A.n + A.n) h)
  have hX : F.fieldAt (t + 1, s) a = F.fieldAt (t, s) a := by
    funext y
    have e : (((t + 1 : ℝ)) : FloerTime) = (t : FloerTime) := AddCircle.coe_add_period 1 t
    simp only [FloerCylinderInput.fieldAt, e]
  have hG : gG a A (t + 1, leftCLM A.n (A.n + A.n) h) =
      gG a A (t, leftCLM A.n (A.n + A.n) h) := by
    unfold gG
    rw [hE]
    have := fderiv_logC_add_one a A (t, expC a A (t, leftCLM A.n (A.n + A.n) h))
    rw [this]
  have hT : timeT C a A s (t + 1, h) z = timeT C a A s (t, h) z := by
    simp only [timeT, hb, hb0, hM, hDM, hDE, hE, hX]
    rfl
  have hA : axisT C a A s σ (t + 1, h) z = axisT C a A s σ (t, h) z := by
    simp only [axisT, hb, hb0, hM, hDM, hDE, hE]
    rfl
  rw [coef_apply, coef_apply]
  unfold valT
  rw [hT, hA, hb, hb0, hG, hE]

end Chart

/-! ### A periodic partition of unity subordinate to target charts -/

def bump (s ε t : ℝ) : ℝ :=
  Real.smoothTransition (Real.cos (2 * Real.pi * (t - s)) - Real.cos (2 * Real.pi * ε))

theorem contDiff_bump (s ε : ℝ) : ContDiff ℝ ∞ (bump s ε) :=
  Real.smoothTransition.contDiff.comp
    ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      contDiff_const)

theorem bump_periodic (s ε : ℝ) : Function.Periodic (bump s ε) 1 := by
  intro t
  unfold bump
  have e : 2 * Real.pi * (t + 1 - s) = 2 * Real.pi * (t - s) + 2 * Real.pi := by ring
  rw [e, Real.cos_add_two_pi]

theorem bump_pos {s ε t : ℝ} (h : |t - s| < ε) (hε : ε ≤ 1 / 2) : 0 < bump s ε t := by
  refine Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)
  have e : Real.cos (2 * Real.pi * (t - s)) = Real.cos (2 * Real.pi * |t - s|) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [e]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · nlinarith [Real.pi_pos]
  · exact mul_lt_mul_of_pos_left h (by positivity)

theorem near_of_cos {s ε t : ℝ} (hε : 0 ≤ ε)
    (h : Real.cos (2 * Real.pi * ε) ≤ Real.cos (2 * Real.pi * (t - s))) :
    ∃ n : ℤ, |t - n - s| ≤ ε := by
  refine ⟨round (t - s), ?_⟩
  set u : ℝ := t - s - round (t - s) with hu
  have hu2 : |u| ≤ 1 / 2 := abs_sub_round _
  have e : t - (round (t - s) : ℝ) - s = u := by rw [hu]; ring
  rw [e]
  by_contra hc
  push_neg at hc
  have e1 : Real.cos (2 * Real.pi * (t - s)) = Real.cos (2 * Real.pi * |u|) := by
    have e2 : 2 * Real.pi * (t - s) = 2 * Real.pi * u + (round (t - s) : ℤ) * (2 * Real.pi) := by
      rw [hu]; ring
    rw [e2, Real.cos_add_int_mul_two_pi, ← Real.cos_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have h2 : Real.cos (2 * Real.pi * |u|) < Real.cos (2 * Real.pi * ε) := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith [Real.pi_pos]
    · exact mul_lt_mul_of_pos_left hc (by positivity)
  rw [e1] at h
  exact absurd h (not_le.2 h2)

/-- Finitely many target charts along the orbit, with a subordinate periodic partition. -/
theorem exists_cover (F : FloerCylinderInput) {p : FloerEnd F.target} (A : FloerTube p) :
    ∃ (T : Finset ℝ) (ε : ℝ → ℝ) (ρ : ℝ) (φ : ℝ → ℝ → ℝ), 0 < ρ ∧
      (∀ s, ContDiff ℝ ∞ (φ s)) ∧ (∀ s, Function.Periodic (φ s) 1) ∧
      (∀ t, ∑ s ∈ T, φ s t = 1) ∧
      (∀ s t, φ s t ≠ 0 →
        Real.cos (2 * Real.pi * ε s) < Real.cos (2 * Real.pi * (t - s))) ∧
      (∀ s ∈ T, ∀ t, Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (t - s)) →
        ∀ v : Fin A.n → ℝ, ‖v‖ ≤ ρ →
          (t, v) ∈ tubeDom (p.loop (s : FloerTime)) A) := by
  haveI := F.target.σ.manifold
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hloc : ∀ s : ℝ, ∃ ε ρ : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < ρ ∧
      ∀ t v, |t - s| ≤ ε → ‖v‖ ≤ ρ → (t, v) ∈ tubeDom (p.loop (s : FloerTime)) A := by
    intro s
    have hmem : (s, (0 : Fin A.n → ℝ)) ∈ tubeDom (p.loop (s : FloerTime)) A := by
      refine ⟨A.zero _, ?_⟩
      show A.exp (s : FloerTime) 0 ∈ (F.localChart (p.loop (s : FloerTime))).source
      rw [A.center]
      exact mem_extChartAt_source _
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_tubeDom _ A) _ hmem
    refine ⟨min (r / 2) (1 / 2), r / 2, lt_min (by linarith) (by norm_num), min_le_right _ _,
      by linarith, fun t v ht hv => hsub ?_⟩
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq]
      exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (by linarith)
    · rw [dist_zero_right]
      exact lt_of_le_of_lt hv (by linarith)
  choose ε ρ hε hε2 hρ hW using hloc
  obtain ⟨T, hT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover
    (fun s => ball s (ε s)) (fun _ => isOpen_ball)
    (fun s _ => mem_iUnion.2 ⟨s, mem_ball_self (hε s)⟩)
  have hne : T.Nonempty := by
    have h0 := hT (left_mem_Icc.2 zero_le_one)
    simp only [mem_iUnion] at h0
    obtain ⟨s, hs, -⟩ := h0
    exact ⟨s, hs⟩
  set S : ℝ → ℝ := fun t => ∑ s ∈ T, bump s (ε s) t with hS
  have hSpos : ∀ t, 0 < S t := by
    intro t
    have h0 := hT (⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ :
      Int.fract t ∈ Icc (0 : ℝ) 1)
    simp only [mem_iUnion, mem_ball, Real.dist_eq] at h0
    obtain ⟨s, hs, hd⟩ := h0
    have h1 : 0 < bump s (ε s) (Int.fract t) := bump_pos hd (hε2 s)
    have h2 : bump s (ε s) (Int.fract t) = bump s (ε s) t := by
      have := (bump_periodic s (ε s)).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at this
      exact this
    rw [h2] at h1
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun s => bump s (ε s) t)
      (fun _ _ => Real.smoothTransition.nonneg _) hs)
  refine ⟨T, ε, T.inf' hne ρ, fun s t => bump s (ε s) t / S t, ?_, fun s => ?_, fun s t => ?_,
    fun t => ?_, fun s t h => ?_, fun s hs t ht v hv => ?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun s _ => hρ s
  · exact (contDiff_bump _ _).div (ContDiff.sum fun _ _ => contDiff_bump _ _)
      fun t => (hSpos t).ne'
  · have h1 : S (t + 1) = S t := Finset.sum_congr rfl fun s _ => bump_periodic s (ε s) t
    show bump s (ε s) (t + 1) / S (t + 1) = bump s (ε s) t / S t
    rw [bump_periodic s (ε s) t, h1]
  · show ∑ s ∈ T, bump s (ε s) t / S t = 1
    rw [← Finset.sum_div]
    exact div_self (hSpos t).ne'
  · have h1 : bump s (ε s) t ≠ 0 := fun h0 => h (by
      show bump s (ε s) t / S t = 0
      rw [h0, zero_div])
    by_contra hc
    exact h1 (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_lt.1 hc)))
  · obtain ⟨n, hn⟩ := near_of_cos (hε s).le ht
    have h1 := hW s (t - n) v hn (hv.trans (Finset.inf'_le ρ hs))
    have e : (((t - n : ℝ)) : FloerTime) = (t : FloerTime) := by
      have h0 : ((n : ℝ) : FloerTime) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨n, by simp⟩
      rw [AddCircle.coe_sub, h0, sub_zero]
    change v ∈ A.dom ((t - n : ℝ) : FloerTime) ∧ _ at h1
    rw [e] at h1
    exact h1

/-! ### Weighted tails -/

theorem tail_congr {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (h : f =ᵐ[volume.restrict (endStrip N)] g) (hf : IsFloerTail k δ N f) :
    IsFloerTail k δ N g := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hfin⟩
  refine word_congr_left ?_ _ _ (hG i ab hab).1
  filter_upwards [h] with y hy
  rw [hy]

theorem tail_weighted {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) :
    ∃ G : Fin n → ℕ × ℕ → PlaneCoord → ℝ, ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab (fun y => f y i) (G i ab) ∧
        WeightedL2 δ N (G i ab) := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨G, fun i ab hab => ⟨(hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2,
    lt_of_le_of_lt ?_ hfin⟩⟩
  unfold floerTailJetPow
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun ab => ∫⁻ y in endPeriod N,
    ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) (fun _ _ => zero_le _) hab

theorem abs_coord_le (z : PlaneCoord) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)) z
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.norm_single] at h
  simpa using h

/-- A weighted tail of order `k ≥ 4` of a `C²` function has a bounded derivative far out. -/
theorem fderiv_bounded {k : ℕ} (hk : 4 ≤ k) {δ N : ℝ} (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    {w : PlaneCoord → ℝ} (hw : ContDiffOn ℝ 2 w (endStrip N))
    (hwp : Function.Periodic w (planeDir 0)) {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab w (G ab) ∧ WeightedL2 δ N (G ab)) :
    ∃ M : ℝ, ∀ y ∈ endStrip (N + 2), ‖fderiv ℝ w y‖ ≤ M := by
  set c : PlaneCoord := pt (1 / 2) (3 / 2) with hc
  have hUbox : ball c (3 / 2) ⊆ box (-1) 2 0 3 := by
    intro z hz
    have hn : ‖z - c‖ < 3 / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have h0 : |z 0 - 1 / 2| < 3 / 2 := by
      have h := abs_coord_le (z - c) 0
      rw [PiLp.sub_apply, hc, pt_zero] at h
      exact lt_of_le_of_lt h hn
    have h1 : |z 1 - 3 / 2| < 3 / 2 := by
      have h := abs_coord_le (z - c) 1
      rw [PiLp.sub_apply, hc, pt_one] at h
      exact lt_of_le_of_lt h hn
    rw [abs_lt] at h0 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hrel : IsChartRelCompact (ball c (5 / 4)) (ball c (3 / 2)) := by
    have h1 : closure (ball c (5 / 4)) ⊆ closedBall c (5 / 4) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by norm_num))⟩
  obtain ⟨Ce, hCe, hest⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
      (ball c (3 / 2)) isOpen_ball k 1 2 two_exponent (pointwise_cond (by omega))
      (ball c (5 / 4)) isOpen_ball hrel
  set P : ℝ≥0∞ := ∑ ab ∈ chartMultiIndices k, 3 * ∫⁻ y in endPeriod N, wsq δ (G ab) y with hP
  have hPfin : P ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    refine (ENNReal.mul_ne_top (by norm_num) ?_).lt_top
    exact (hG ab hab).2.2.2.ne
  refine ⟨Ce * (P ^ (1 / 2 : ℝ)).toReal, fun y hy => ?_⟩
  have hy' : N + 2 < y 1 := hy
  set s : ℝ := y 1 - 3 / 2 with hs
  have hNs : N < s := by rw [hs]; linarith
  have hopen : IsOpen (endStrip N) := FloerEndMap.isOpen_endStrip N
  have hmaps : ∀ z ∈ ball c (3 / 2), z + pt 0 s ∈ endStrip N := fun z hz => by
    show N < (z + pt 0 s) 1
    rw [add_pt_one]
    linarith [(hUbox hz).2.1]
  have hsub : ball c (3 / 2) ⊆ (fun z => z + pt 0 s) ⁻¹' endStrip N := hmaps
  set Gs : ℕ × ℕ → PlaneCoord → ℝ := fun ab z => G ab (z + pt 0 s) with hGs
  have hsq : ∀ ab ∈ chartMultiIndices k,
      ∫⁻ z in ball c (3 / 2), ENNReal.ofReal ((Gs ab z) ^ 2) ≤
        3 * ∫⁻ z in endPeriod N, wsq δ (G ab) z := by
    intro ab hab
    have h1 : ∫⁻ z in box (-1) 2 0 3, ENNReal.ofReal ((G ab (z + pt 0 s)) ^ 2) =
        ∫⁻ z in box (-1) 2 s (s + 3), ENNReal.ofReal ((G ab z) ^ 2) := by
      have e : box (-1) 2 0 3 = (fun z => z + pt 0 s) ⁻¹' box (-1) 2 s (s + 3) := by
        ext z
        simp only [box, mem_preimage, mem_setOf_eq, add_pt_zero, add_pt_one, add_zero, mem_Ioo]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [e]
      exact (measurePreserving_add_right volume (pt 0 s)).setLIntegral_comp_preimage_emb
        (Homeomorph.addRight (pt 0 s)).measurableEmbedding
        (fun z => ENNReal.ofReal ((G ab z) ^ 2)) _
    refine (lintegral_mono_set hUbox).trans (h1.le.trans ?_)
    refine (sq_le_wsq hδ (isOpen_box _ _ _ _).measurableSet (s := s)
      (fun z hz => hz.2.1.le) (G ab)).trans ?_
    have h2 : ENNReal.ofReal (Real.exp (-(2 * δ * s))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by
        have : 0 ≤ δ * s := mul_nonneg hδ (hN.trans hNs.le)
        linarith))
    refine (mul_le_mul_right' h2 _).trans ?_
    rw [one_mul]
    refine (box_le_band (hG ab hab).2.1 s (s + 3)).trans (mul_le_mul_left' ?_ _)
    exact lintegral_mono_set
      (show band s (s + 3) ⊆ endPeriod N from fun z hz => ⟨hz.1, hz.2.1, hNs.le.trans hz.2.2.1⟩)
  have hjet : HasChartWeakJet (ball c (3 / 2)) k 2 (fun z => w (z + pt 0 s)) Gs := by
    intro ab hab
    have ht := word_translate hopen (pt 0 s) _ _ _ (hG ab hab).1
    refine ⟨word_restrict isOpen_ball (hopen.preimage (continuous_id.add continuous_const))
      hsub _ _ _ ht, memL2_of_sq ?_ ?_⟩
    · exact ((hG ab hab).2.2.1.comp_measurePreserving
        ((measurePreserving_add_right volume (pt 0 s)).restrict_preimage
          hopen.measurableSet)).mono_measure (Measure.restrict_mono hsub le_rfl)
    · refine lt_of_le_of_lt (hsq ab hab) (ENNReal.mul_ne_top (by norm_num) ?_).lt_top
      exact (hG ab hab).2.2.2.ne
  have hC1 : ContDiffOn ℝ (1 : ℕ) (fun z => w (z + pt 0 s)) (ball c (3 / 2)) := by
    have h := (hw.comp (contDiff_id.add contDiff_const).contDiffOn hmaps)
    exact h.of_le (by norm_num)
  set x0 : PlaneCoord := pt (Int.fract (y 0)) (3 / 2) with hx0
  have hx0V : x0 ∈ closure (ball c (5 / 4)) := by
    refine subset_closure ?_
    have e : x0 - c = (Int.fract (y 0) - 1 / 2) • planeDir 0 := by
      simp only [hx0, hc, pt]
      module
    have hn : ‖(planeDir 0 : PlaneCoord)‖ = 1 := by simp [planeDir]
    rw [mem_ball, dist_eq_norm, e, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_lt]
    have h1 := Int.fract_nonneg (y 0)
    have h2 := Int.fract_lt_one (y 0)
    exact ⟨by linarith, by linarith⟩
  have hbound := (hest _ ⟨Gs, hjet⟩ hC1 x0 hx0V).2 1 le_rfl
  have hnorm : chartSobolevNorm (ball c (3 / 2)) k 2 (fun z => w (z + pt 0 s)) ≤
      (P ^ (1 / 2 : ℝ)).toReal := by
    unfold chartSobolevNorm
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hPfin) ?_
    refine (enorm_le_jet hjet).trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
    rw [jetPow_eq]
    exact Finset.sum_le_sum hsq
  have e1 : x0 + pt 0 s = y + (-⌊y 0⌋ : ℤ) • planeDir 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    ext i
    fin_cases i
    · show (x0 + pt 0 s) 0 = y 0 + ((-⌊y 0⌋ : ℤ) : ℝ) * (planeDir 0 : PlaneCoord) 0
      rw [add_pt_zero, hx0, pt_zero]
      simp [planeDir, Int.fract, sub_eq_add_neg]
    · show (x0 + pt 0 s) 1 = y 1 + ((-⌊y 0⌋ : ℤ) : ℝ) * (planeDir 0 : PlaneCoord) 1
      rw [add_pt_one, hx0, pt_one, hs]
      simp [planeDir]
  have e2 : fderiv ℝ (fun z => w (z + pt 0 s)) x0 = fderiv ℝ w y := by
    rw [fderiv_comp_add_right, e1]
    have hper : (fun z => w (z + (-⌊y 0⌋ : ℤ) • planeDir 0)) = w :=
      funext fun z => (hwp.zsmul _) z
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := w) (x := y) ((-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [hper] at h
    exact h.symm
  have h1 : ‖iteratedFDeriv ℝ 1 (fun z => w (z + pt 0 s)) x0‖ =
      ‖fderiv ℝ (fun z => w (z + pt 0 s)) x0‖ := by
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun z => w (z + pt 0 s)) (x := x0)
      (n := 0)
    rw [norm_iteratedFDeriv_zero] at h
    exact h.symm
  rw [h1, e2] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hnorm hCe.le)

/-! ### Periodic representatives and the reflection -/

/-- The periodic representative obtained from the values on one period. -/
def per {α : Type*} (f : PlaneCoord → α) (y : PlaneCoord) : α :=
  f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)

theorem per_periodic {α : Type*} (f : PlaneCoord → α) : Function.Periodic (per f) (planeDir 0) := by
  intro y
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
    show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
    simp [planeDir]
  unfold per
  rw [e0, Int.floor_add_one]
  congr 1
  rw [neg_add, add_zsmul, neg_one_zsmul]
  abel

theorem per_ae {α : Type*} {f : PlaneCoord → α} (hf : IsPeriodicAE f) :
    ∀ᵐ y : PlaneCoord, per f y = f y := by
  have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
    ae_all_iff.2 fun n => Model.Bound.Compact.Core.Shift.periodicAE_zsmul hf n
  filter_upwards [h] with y hy
  exact hy _

theorem reflect_reflect (b : Bool) (y : PlaneCoord) : reflectAt b (reflectAt b y) = y := by
  cases b with
  | true => rfl
  | false =>
    have e : (reflectAt false y) 1 = -(y 1) := by
      simp [reflectAt, planeDir]
      ring
    have h1 : reflectAt false (reflectAt false y) =
        reflectAt false y - (2 * (reflectAt false y) 1) • planeDir 1 := rfl
    have h2 : reflectAt false y = y - (2 * y 1) • planeDir 1 := rfl
    rw [h1, e, h2]
    module

theorem ae_reflect (b : Bool) {Q : PlaneCoord → Prop} (h : ∀ᵐ y : PlaneCoord, Q y) :
    ∀ᵐ y : PlaneCoord, Q (reflectAt b y) := by
  have h' := (FloerBridge.reflIso b).measurePreserving.quasiMeasurePreserving.ae h
  filter_upwards [h'] with y hy
  rwa [FloerBridge.reflIso_apply] at hy

theorem local_congr {X : FloerCylinderInput} {m : ℕ} {f g : FloerAlong X}
    (hf : X.IsLocalSobolev m f) (h : ∀ᵐ y : PlaneCoord, g y = f y) : X.IsLocalSobolev m g := by
  intro P i
  refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
    m 2 two_exponent _ _ ?_ (hf P i)).1
  filter_upwards [ae_restrict_of_ae h] with y hy
  simp only [FloerPatch.expr, hy]

/-! ### The logarithm of the cylinder map -/

theorem contDiffOn_logAt (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (b : Bool) :
    ContDiffOn ℝ 2 (x.raw.map.logAt b (c.tube b)) (endStrip c.cut) := by
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  haveI := x.raw.target.σ.manifold
  intro z hz
  obtain ⟨V, hVo, hzV, hVU, hS⟩ := logAt_local x.raw x.weighted.1 b (c.tube b) (by omega) c.cut
    (c.inTube b) z hz
  have hcont : ContinuousOn (x.raw.map.logAt b (c.tube b)) (endStrip c.cut) :=
    (c.tube b).smoothLog.continuousOn.comp
      (cont0.prod_mk (outward_cont x.raw.map b)).continuousOn
      (fun y hy => c.inTube b y (le_of_lt hy))
  refine (contDiffAt_pi.2 fun j => ?_).contDiffWithinAt
  obtain ⟨R, hR, hRae⟩ := LocalChart.Representative.representativeEmbedding V hVo x.raw.k 2 2
    two_exponent (pointwise_cond (by omega)) _ (hS j)
  have heq : EqOn (fun y => x.raw.map.logAt b (c.tube b) y j) R V :=
    Measure.eqOn_open_of_ae_eq hRae hVo
      ((continuous_apply j).comp_continuousOn (hcont.mono hVU)) hR.continuousOn
  exact (hR.contDiffAt (hVo.mem_nhds hzV)).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (hVo.mem_nhds hzV))

/-! ### The pointwise identity -/

set_option maxHeartbeats 1600000 in
/-- Near a point of the far end at which the tube lies in the chart `a`, the tube coordinates of
`η (planeDir d)` are given by the coefficient. -/
theorem local_identity (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
    (ct : FloerNormChoice x.raw) (ξ : FloerAlong x.raw) (η : FloerForms x.raw)
    (hw : FloerWeakEquation C .trajectory ξ η) (b : Bool) (d : Fin 2)
    (ξ' : FloerAlong x.raw) (hξξ' : ∀ᵐ y : PlaneCoord, ξ' y = ξ y)
    (hξ'loc : x.raw.IsLocalSobolev x.raw.k ξ')
    (G : Fin (ct.tube b).n → ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ i, ∀ ab ∈ chartMultiIndices x.raw.k,
      chartWeakDerivMulti (endStrip ct.cut) ab
        (fun y => x.raw.tubeExpr b (ct.tube b) ξ' y i) (G i ab))
    (a : x.raw.target.M) (s0 σ : ℝ) (hσ : ∀ y : PlaneCoord, (reflectAt b y) 1 = σ * y 1)
    (hσe : FloerBridge.reflIso b (planeDir 0) = planeDir 0 ∧
      FloerBridge.reflIso b (planeDir 1) = σ • planeDir 1)
    (O : Set PlaneCoord) (hO : IsOpen O) (hON : O ⊆ endStrip ct.cut)
    (hOW : ∀ y ∈ O, (y 0, x.raw.map.logAt b (ct.tube b) y) ∈ tubeDom a (ct.tube b))
    (hOJ : ∀ y ∈ O, x.raw.path.J (σ * y 1) = x.raw.path.J s0)
    (hOH : ∀ y ∈ O, x.raw.path.H (σ * y 1) = x.raw.path.H s0)
    (y1 : PlaneCoord) (hy1 : y1 ∈ O) :
    ∃ r > 0, ∀ᵐ y ∂(volume.restrict (ball y1 r)),
      x.raw.tubeExpr b (ct.tube b) (fun z => η z (planeDir d)) y =
        coef C a (ct.tube b) s0 σ d
          (y 0, Fin.append (x.raw.map.logAt b (ct.tube b) y)
            (Fin.append (fderiv ℝ (x.raw.map.logAt b (ct.tube b)) y (planeDir 0))
              (fderiv ℝ (x.raw.map.logAt b (ct.tube b)) y (planeDir 1))))
          (Fin.append (fun i => G i (0, 0) y)
            (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))) := by
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  have hin0 := ct.inTube b
  obtain ⟨A, hA⟩ : ∃ A, ct.tube b = A := ⟨_, rfl⟩
  revert G hG hOW
  rw [hA] at hin0 ⊢
  intro G hG hOW
  set w := x.raw.map.logAt b A with hwdef
  set χ := x.raw.tubeExpr b A ξ' with hχ
  have hwC : ContDiffOn ℝ 2 w (endStrip ct.cut) := by
    rw [hwdef, ← hA]
    exact contDiffOn_logAt x ct b
  obtain ⟨Vx, hVxo, hyVx, -, hχS⟩ := FloerModels.tube_local (m := x.raw.k) (by omega) le_rfl b A
    ct.cut hin0 ξ' hξ'loc y1 (hON hy1)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hO.inter hVxo) y1 ⟨hy1, hyVx⟩
  set r' : ℝ := r / 2 with hr'
  have hr'0 : 0 < r' := by positivity
  have hcl : closedBall y1 r' ⊆ O ∩ Vx :=
    (closedBall_subset_ball (by rw [hr']; linarith)).trans hsub
  set B : Set PlaneCoord := ball y1 r' with hB
  have hBcl : B ⊆ O ∩ Vx := ball_subset_closedBall.trans hcl
  have hBO : B ⊆ O := hBcl.trans inter_subset_left
  have hBN : B ⊆ endStrip ct.cut := hBO.trans hON
  have hBo : IsOpen B := isOpen_ball
  refine ⟨r', hr'0, ?_⟩
  set Z : Set PlaneCoord := ball (reflectAt b y1) r' with hZ
  have hpre : FloerBridge.reflIso b ⁻¹' Z = B := by
    ext y
    simp only [mem_preimage, hZ, hB, mem_ball, ← FloerBridge.reflIso_apply,
      (FloerBridge.reflIso b).dist_map]
  have hZB : ∀ z ∈ Z, reflectAt b z ∈ B := by
    intro z hz
    rw [← hpre, mem_preimage, FloerBridge.reflIso_apply, reflect_reflect]
    exact hz
  have hout : ∀ z : PlaneCoord, x.raw.liftMap z = x.raw.map.outward b (reflectAt b z) := by
    intro z
    have h0 : ∀ y : PlaneCoord, x.raw.map.outward b y = x.raw.map.outward true (reflectAt b y) := by
      intro y
      cases b with
      | true => rfl
      | false =>
        have e0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have e1 : (reflectAt false y) 1 = -(y 1) := by
          simp [reflectAt, planeDir]
          ring
        show x.raw.map.u ((y 0 : FloerTime), -(y 1)) =
          x.raw.map.u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1)
        rw [e0, e1]
    rw [h0, reflect_reflect]
    rfl
  have hz0 : ∀ y : PlaneCoord, (reflectAt b y) 0 = y 0 := by
    intro y
    cases b with
    | true => rfl
    | false => simp [reflectAt, planeDir]
  have hexp : ∀ y ∈ O, A.exp (y 0 : FloerTime) (w y) = x.raw.map.outward b y := fun y hy =>
    x.raw.map.exp_logAt b A hin0 y (le_of_lt (hON hy))
  have hsrc : ∀ z : PlaneCoord, reflectAt b z ∈ O →
      x.raw.liftMap z ∈ (extChartAt x.raw.target.I a).source := by
    intro z hz
    have h := (hOW _ hz).2
    change A.exp ((reflectAt b z) 0 : FloerTime) (w (reflectAt b z)) ∈ _ at h
    rw [hexp _ hz] at h
    rw [hout]
    exact h
  have hclZ : closure Z ⊆ closedBall (reflectAt b y1) r' := closure_ball_subset_closedBall
  have hin : x.raw.map.inPatch a Z := by
    intro z hz
    refine hsrc z (hcl ?_).1
    have h := hclZ hz
    rw [mem_closedBall] at h ⊢
    have e : dist (reflectAt b z) y1 = dist z (reflectAt b y1) := by
      have e1 := (FloerBridge.reflIso b).dist_map z (reflectAt b y1)
      rw [FloerBridge.reflIso_apply, FloerBridge.reflIso_apply, reflect_reflect] at e1
      exact e1
    rw [e]
    exact h
  set e : x.raw.target.E ≃L[ℝ] (Fin A.n → ℝ) := (A.frame 0).symm with he
  let P : FloerPatch x.raw := ⟨a, A.n, e, Z, isOpen_ball,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclZ, hin⟩
  -- representative of the tube coordinates
  have hχS' : ∀ j, IsChartSobolev B x.raw.k 2 (fun y => χ y j) := fun j =>
    ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
      (ι := Unit) Vx B hBo (hBcl.trans inter_subset_right) x.raw.k 2
      (f := fun y _ => χ y j) (fun _ => hχS j) ()
  have hrep : ∀ j : Fin A.n, ∃ R : PlaneCoord → ℝ, ContDiffOn ℝ (1 : ℕ) R B ∧
      (fun y => χ y j) =ᵐ[volume.restrict B] R := fun j =>
    LocalChart.Representative.representativeEmbedding B hBo x.raw.k 1 2 two_exponent
      (pointwise_cond (by omega)) _ (hχS' j)
  choose R hRc hRae using hrep
  set χt : PlaneCoord → Fin A.n → ℝ := fun y j => R j y with hχt
  have hχtC : ContDiffOn ℝ 1 χt B := contDiffOn_pi.2 fun j => (hRc j).of_le (by norm_num)
  have hχae : ∀ᵐ y ∂(volume.restrict B), χ y = χt y := by
    filter_upwards [ae_all_iff.2 hRae] with y hy
    exact funext hy
  -- chart expressions of the cylinder map and of the section
  set bs : PlaneCoord → ℝ × (Fin A.n → ℝ) := fun y => (y 0, w y) with hbs
  have hbsC : ContDiffOn ℝ 2 bs B :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.prod (hwC.mono hBN)
  have hbsm : MapsTo bs B (tubeDom a A) := fun y hy => hOW y (hBO hy)
  set uc : PlaneCoord → x.raw.target.E := fun y => expC a A (bs y) with huc
  set vt : PlaneCoord → x.raw.target.E := fun y => mM a A (bs y) (χt y) with hvt
  have hucC : ContDiffOn ℝ 1 uc B := by
    have h := ((contDiffOn_expC a A).of_le (m := 2) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).comp hbsC hbsm
    exact h.of_le (by norm_num)
  have hMC : ContDiffOn ℝ 1 (fun y => mM a A (bs y)) B := by
    have h := ((contDiffOn_mM a A).of_le (m := 2) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).comp hbsC hbsm
    exact h.of_le (by norm_num)
  have hvtC : ContDiffOn ℝ 1 vt B := hMC.clm_apply hχtC
  have huZ : ∀ z ∈ Z, P.uCoord z = uc (reflectAt b z) := by
    intro z hz
    have hy := hBO (hZB z hz)
    show extChartAt x.raw.target.I a (x.raw.liftMap z) =
      extChartAt x.raw.target.I a (A.exp ((reflectAt b z) 0 : FloerTime) (w (reflectAt b z)))
    rw [hexp _ hy, hout]
  -- the coordinates of `ξ`
  have hχG : ∀ y ∈ B, ∀ v : x.raw.target.E,
      (mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (x.raw.map.outward b y) v : Fin A.n → ℝ) =
      gG a A (bs y) (x.raw.toCoords a (x.raw.map.outward b y) v) := by
    intro y hy v
    have h := mfderiv_log a A (hOW y (hBO hy))
    change ∀ v : x.raw.target.E, (mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ)
      (A.log (y 0 : FloerTime)) (A.exp (y 0 : FloerTime) (w y)) v : Fin A.n → ℝ) =
      gG a A (y 0, w y) (x.raw.toCoords a (A.exp (y 0 : FloerTime) (w y)) v) at h
    rw [hexp y (hBO hy)] at h
    exact h v
  have hvB : ∀ᵐ y ∂(volume.restrict B), ξ (reflectAt b y) = ξ' (reflectAt b y) := by
    refine ae_restrict_of_ae ?_
    refine (ae_reflect b hξξ').mono fun y hy => hy.symm
  have hvBeq : ∀ᵐ y ∂(volume.restrict B), P.vCoord ξ (reflectAt b y) = vt y := by
    filter_upwards [hvB, hχae, ae_restrict_mem hBo.measurableSet] with y h1 h2 hy
    have hχy : χ y = gG a A (bs y) (x.raw.toCoords a (x.raw.map.outward b y)
        (ξ' (reflectAt b y))) := hχG y hy _
    have h3 := mM_gG a A (hOW y (hBO hy)) (x.raw.toCoords a (x.raw.map.outward b y)
        (ξ' (reflectAt b y)))
    show x.raw.toCoords a (x.raw.liftMap (reflectAt b y)) (ξ (reflectAt b y)) =
      mM a A (bs y) (χt y)
    rw [← h2, hχy, h1]
    have e : x.raw.liftMap (reflectAt b y) = x.raw.map.outward b y := by
      rw [hout, reflect_reflect]
    rw [e]
    exact h3.symm
  have hmp : MeasurePreserving (FloerBridge.reflIso b) (volume.restrict B) (volume.restrict Z) := by
    have h := (FloerBridge.reflIso b).measurePreserving.restrict_preimage (s := Z)
      (isOpen_ball.measurableSet)
    rwa [hpre] at h
  have hmp' : MeasurePreserving (FloerBridge.reflIso b) (volume.restrict Z) (volume.restrict B) := by
    have hpre' : FloerBridge.reflIso b ⁻¹' B = Z := by
      ext z
      constructor
      · intro hz
        have h := hz
        rw [mem_preimage, ← hpre, mem_preimage] at h
        rwa [FloerBridge.reflIso_apply, FloerBridge.reflIso_apply, reflect_reflect] at h
      · intro hz
        rw [mem_preimage, FloerBridge.reflIso_apply]
        exact hZB z hz
    have h := (FloerBridge.reflIso b).measurePreserving.restrict_preimage (s := B)
      hBo.measurableSet
    rwa [hpre'] at h
  have hvZ : ∀ᵐ z ∂(volume.restrict Z), P.vCoord ξ z = vt (reflectAt b z) := by
    have h := hmp'.quasiMeasurePreserving.ae hvBeq
    filter_upwards [h] with z hz
    rwa [FloerBridge.reflIso_apply, reflect_reflect] at hz
  -- weak equation in the patch
  obtain ⟨⟨U, V, hjet⟩, hform⟩ := hw P
  have hf := hform U V hjet
  have hRmaps : MapsTo (FloerBridge.reflIso b) Z B := fun z hz => by
    rw [FloerBridge.reflIso_apply]
    exact hZB z hz
  have key : ∀ (f : PlaneCoord → x.raw.target.E), ContDiffOn ℝ 1 f B →
      ∀ (g : PlaneCoord → x.raw.target.E) (W : FloerColumns x.raw),
        P.WeakColumns g W → (∀ᵐ z ∂(volume.restrict Z), g z = f (reflectAt b z)) →
        ∀ d' : Fin 2, ∀ᵐ z ∂(volume.restrict Z),
          W d' z = fderiv ℝ f (reflectAt b z) (FloerBridge.reflIso b (planeDir d')) := by
    intro f hfC g W hW hgf d'
    have hi : ∀ i : Fin A.n, ∀ᵐ z ∂(volume.restrict Z), e (W d' z) i =
        e (fderiv ℝ f (reflectAt b z) (FloerBridge.reflIso b (planeDir d'))) i := by
      intro i
      set fz : PlaneCoord → ℝ := fun z => e (f (FloerBridge.reflIso b z)) i with hfz
      have hfzC : ContDiffOn ℝ 1 fz Z := by
        have h1 : ContDiffOn ℝ 1 (fun z => f (FloerBridge.reflIso b z)) Z :=
          hfC.comp (FloerBridge.reflIso b).toContinuousLinearEquiv.contDiff.contDiffOn hRmaps
        exact ((ContinuousLinearMap.proj i).comp
          (e : x.raw.target.E →L[ℝ] (Fin A.n → ℝ))).contDiff.comp_contDiffOn h1
      have h1 := Elliptic.Normalization.extClassical_weak (U := Z) (v := planeDir d')
        isOpen_ball hfzC
      have h2 : fz =ᵐ[volume.restrict Z] fun z => e (g z) i := by
        filter_upwards [hgf] with z hz
        rw [hfz]
        simp only [FloerBridge.reflIso_apply, hz]
      have h3 := deriv_congr h1 h2 EventuallyEq.rfl
      have h4 := chartWeakDeriv.ae_unique isOpen_ball (hW d' i) h3
      filter_upwards [h4, ae_restrict_mem (μ := volume) (s := Z) isOpen_ball.measurableSet]
        with z hz hzZ
      rw [hz]
      have hyB : reflectAt b z ∈ B := hZB z hzZ
      have hfd : HasFDerivAt f (fderiv ℝ f (reflectAt b z)) (FloerBridge.reflIso b z) := by
        rw [FloerBridge.reflIso_apply]
        exact ((hfC.contDiffAt (hBo.mem_nhds hyB)).differentiableAt le_rfl).hasFDerivAt
      have hchain : HasFDerivAt fz (((ContinuousLinearMap.proj i).comp
          (e : x.raw.target.E →L[ℝ] (Fin A.n → ℝ))).comp ((fderiv ℝ f (reflectAt b z)).comp
          ((FloerBridge.reflIso b).toContinuousLinearEquiv :
            PlaneCoord →L[ℝ] PlaneCoord))) z :=
        ((ContinuousLinearMap.proj i).comp
          (e : x.raw.target.E →L[ℝ] (Fin A.n → ℝ))).hasFDerivAt.comp z
          (hfd.comp z (FloerBridge.reflIso b).toContinuousLinearEquiv.hasFDerivAt)
      rw [hchain.fderiv]
      rfl
    filter_upwards [ae_all_iff.2 hi] with z hz
    exact e.injective (funext hz)
  have hU := key uc hucC P.uCoord U hjet.1
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Z) isOpen_ball.measurableSet] with z hz
      exact huZ z hz)
  have hV := key vt hvtC (P.vCoord ξ) V hjet.2 hvZ
  have hUB : ∀ᵐ y ∂(volume.restrict B), ∀ d' : Fin 2,
      U d' (reflectAt b y) = fderiv ℝ uc y (FloerBridge.reflIso b (planeDir d')) := by
    have h := hmp.quasiMeasurePreserving.ae (ae_all_iff.2 hU)
    filter_upwards [h] with y hy d'
    have := hy d'
    rwa [FloerBridge.reflIso_apply, reflect_reflect] at this
  have hVB : ∀ᵐ y ∂(volume.restrict B), ∀ d' : Fin 2,
      V d' (reflectAt b y) = fderiv ℝ vt y (FloerBridge.reflIso b (planeDir d')) := by
    have h := hmp.quasiMeasurePreserving.ae (ae_all_iff.2 hV)
    filter_upwards [h] with y hy d'
    have := hy d'
    rwa [FloerBridge.reflIso_apply, reflect_reflect] at this
  have hfB : ∀ᵐ y ∂(volume.restrict B), ∀ v : PlaneCoord,
      x.raw.toCoords a (x.raw.liftMap (reflectAt b y)) (η (reflectAt b y) v) =
        floerPrincipalValue C .trajectory a (floerTS (reflectAt b y))
          (P.vCoord ξ (reflectAt b y)) (FloerColumns.atPoint (F := x.raw) U (reflectAt b y))
          (FloerColumns.atPoint (F := x.raw) V (reflectAt b y)) (floerTS v) := by
    have h := hmp.quasiMeasurePreserving.ae hf
    filter_upwards [h] with y hy v
    have := hy v
    rwa [FloerBridge.reflIso_apply] at this
  -- the weak derivatives of the tube coordinates
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by simp [chartMultiIndices]
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by
    simp [chartMultiIndices]; omega
  have h01 : ((0, 1) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by
    simp [chartMultiIndices]; omega
  have hG0 : ∀ᵐ y ∂(volume.restrict B), ∀ i, χt y i = G i (0, 0) y := by
    refine ae_all_iff.2 fun i => ?_
    have h : (fun y => χ y i) =ᵐ[volume.restrict (endStrip ct.cut)] G i (0, 0) := hG i (0, 0) h00
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBN h, hRae i] with y h1 h2
    exact h2.symm.trans h1
  have hGd : ∀ (ab : ℕ × ℕ) (d' : Fin 2), ab ∈ chartMultiIndices x.raw.k →
      chartDirectionWord ab = [planeDir d'] →
      ∀ᵐ y ∂(volume.restrict B), ∀ i, fderiv ℝ χt y (planeDir d') i = G i ab y := by
    intro ab d' hab hword
    refine ae_all_iff.2 fun i => ?_
    have h := hG i ab hab
    unfold chartWeakDerivMulti at h
    rw [hword] at h
    obtain ⟨h0, hh0, hd⟩ := h
    have hdB := weak_restrict hBo (FloerEndMap.isOpen_endStrip ct.cut) hBN hd
    have hh0B : h0 =ᵐ[volume.restrict B] R i := by
      have h1 : (fun y => χ y i) =ᵐ[volume.restrict (endStrip ct.cut)] h0 := hh0
      have h1' : (fun y => χ y i) =ᵐ[volume.restrict B] h0 :=
        ae_restrict_of_ae_restrict_of_subset hBN h1
      exact h1'.symm.trans (hRae i)
    have h2 := deriv_congr hdB hh0B EventuallyEq.rfl
    have h3 := Elliptic.Normalization.extClassical_weak (U := B) (v := planeDir d') hBo
      ((hRc i).of_le (m := 1) (by norm_num))
    have h4 := chartWeakDeriv.ae_unique hBo h3 h2
    filter_upwards [h4, ae_restrict_mem hBo.measurableSet] with y hy hyB
    have hdi : ∀ j, DifferentiableAt ℝ (R j) y := fun j =>
      ((hRc j).contDiffAt (hBo.mem_nhds hyB)).differentiableAt (by norm_num)
    have e1 : fderiv ℝ χt y = ContinuousLinearMap.pi fun j => fderiv ℝ (R j) y :=
      fderiv_pi hdi
    rw [e1]
    exact hy
  have hG1 := hGd (1, 0) 0 h10 (by simp [chartDirectionWord])
  have hG2 := hGd (0, 1) 1 h01 (by simp [chartDirectionWord])
  -- assembly
  filter_upwards [hUB, hVB, hfB, hvBeq, hG0, hG1, hG2,
    ae_restrict_mem hBo.measurableSet] with y hUy hVy hfy hvy h0y h1y h2y hy
  have hyO := hBO hy
  have hmem := hOW y hyO
  have hyN : y ∈ endStrip ct.cut := hON hyO
  have hwd : DifferentiableAt ℝ w y :=
    (hwC.contDiffAt ((FloerEndMap.isOpen_endStrip ct.cut).mem_nhds hyN)).differentiableAt
      (by norm_num)
  have hbsd : HasFDerivAt bs (ContinuousLinearMap.prod
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fderiv ℝ w y)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.prod hwd.hasFDerivAt
  have hEd : DifferentiableAt ℝ (expC a A) (bs y) :=
    ((contDiffOn_expC a A).contDiffAt ((isOpen_tubeDom a A).mem_nhds hmem)).differentiableAt
      (by exact_mod_cast le_top)
  have hMd : DifferentiableAt ℝ (mM a A) (bs y) :=
    ((contDiffOn_mM a A).contDiffAt ((isOpen_tubeDom a A).mem_nhds hmem)).differentiableAt
      (by exact_mod_cast le_top)
  have hχd : DifferentiableAt ℝ χt y :=
    (hχtC.contDiffAt (hBo.mem_nhds hy)).differentiableAt le_rfl
  have hDu : ∀ v : PlaneCoord, fderiv ℝ uc y v =
      fderiv ℝ (expC a A) (bs y) (v 0, fderiv ℝ w y v) := by
    intro v
    have h : HasFDerivAt uc ((fderiv ℝ (expC a A) (bs y)).comp (ContinuousLinearMap.prod
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fderiv ℝ w y))) y :=
      hEd.hasFDerivAt.comp y hbsd
    rw [h.fderiv]
    rfl
  have hDv : ∀ v : PlaneCoord, fderiv ℝ vt y v =
      fderiv ℝ (mM a A) (bs y) (v 0, fderiv ℝ w y v) (χt y) +
        mM a A (bs y) (fderiv ℝ χt y v) := by
    intro v
    have h : HasFDerivAt (fun y => mM a A (bs y)) ((fderiv ℝ (mM a A) (bs y)).comp
        (ContinuousLinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fderiv ℝ w y)))
        y := hMd.hasFDerivAt.comp y hbsd
    have h' := (h.clm_apply hχd.hasFDerivAt).fderiv
    change fderiv ℝ vt y = _ at h'
    rw [h']
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    exact add_comm _ _
  set hh : Fin (A.n + (A.n + A.n)) → ℝ := Fin.append (w y)
    (Fin.append (fderiv ℝ w y (planeDir 0)) (fderiv ℝ w y (planeDir 1))) with hhh
  set gg : Fin (A.n + (A.n + A.n)) → ℝ := Fin.append (fun i => G i (0, 0) y)
    (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y)) with hgg
  have hbq : baseOf A (y 0, hh) = bs y := by
    simp only [baseOf, hhh, leftCLM_append]
    rfl
  have hw0 : w0Of A (y 0, hh) = fderiv ℝ w y (planeDir 0) := by
    simp only [w0Of, hhh, rightCLM_append, leftCLM_append]
  have hw1 : w1Of A (y 0, hh) = fderiv ℝ w y (planeDir 1) := by
    simp only [w1Of, hhh, rightCLM_append]
  have hp : pchi A gg = χt y := by
    simp only [pchi, hgg, leftCLM_append]
    exact funext fun i => (h0y i).symm
  have hp0 : pchi0 A gg = fderiv ℝ χt y (planeDir 0) := by
    simp only [pchi0, ContinuousLinearMap.comp_apply, hgg, rightCLM_append, leftCLM_append]
    exact funext fun i => (h1y i).symm
  have hp1 : pchi1 A gg = fderiv ℝ χt y (planeDir 1) := by
    simp only [pchi1, ContinuousLinearMap.comp_apply, hgg, rightCLM_append]
    exact funext fun i => (h2y i).symm
  have hd00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have hd10 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have hU0 : U 0 (reflectAt b y) =
      fderiv ℝ (expC a A) (bs y) (1, fderiv ℝ w y (planeDir 0)) := by
    rw [hUy 0, hσe.1, hDu, hd00]
  have hU1 : U 1 (reflectAt b y) =
      σ • fderiv ℝ (expC a A) (bs y) (0, fderiv ℝ w y (planeDir 1)) := by
    rw [hUy 1, hσe.2, _root_.map_smul, hDu, hd10]
  have hV0 : V 0 (reflectAt b y) =
      fderiv ℝ (mM a A) (bs y) (1, fderiv ℝ w y (planeDir 0)) (χt y) +
        mM a A (bs y) (fderiv ℝ χt y (planeDir 0)) := by
    rw [hVy 0, hσe.1, hDv, hd00]
  have hV1 : V 1 (reflectAt b y) =
      σ • (fderiv ℝ (mM a A) (bs y) (0, fderiv ℝ w y (planeDir 1)) (χt y) +
        mM a A (bs y) (fderiv ℝ χt y (planeDir 1))) := by
    rw [hVy 1, hσe.2, _root_.map_smul, hDv, hd10]
  have hz1 : (reflectAt b y) 1 = σ * y 1 := hσ y
  have hzt : (floerTS (reflectAt b y)).1 = y 0 := hz0 y
  have hzs : (floerTS (reflectAt b y)).2 = σ * y 1 := hz1
  have hzz : floerTS (reflectAt b y) = (y 0, σ * y 1) := Prod.ext hzt hzs
  have hyM : x.raw.localMap a (floerTS (reflectAt b y)) = expC a A (bs y) := by
    have hZ' : reflectAt b y ∈ Z := by
      have h : y ∈ FloerBridge.reflIso b ⁻¹' Z := by rw [hpre]; exact hy
      rwa [mem_preimage, FloerBridge.reflIso_apply] at h
    have h := huZ _ hZ'
    rw [reflect_reflect] at h
    exact h
  have hytar : expC a A (bs y) ∈ (x.raw.localChart a).target :=
    (x.raw.localChart a).map_source hmem.2
  have hJ := complexAt_const (hOJ y hyO) a
  have hCr := corrected_const C (hOJ y hyO) a hytar
  have hXc := fieldAt_const (hOH y hyO) a (y 0)
  have hvy' : P.vCoord ξ (reflectAt b y) = mM a A (bs y) (χt y) := hvy
  have hat : ∀ (W : FloerColumns x.raw), FloerColumns.atPoint (F := x.raw) W (reflectAt b y)
      (1, 0) = W 0 (reflectAt b y) ∧
      FloerColumns.atPoint (F := x.raw) W (reflectAt b y) (0, 1) = W 1 (reflectAt b y) := by
    intro W
    constructor <;> simp [FloerColumns.atPoint]
  have htr : ∀ u v : x.raw.target.E, ∀ z : x.raw.target.E,
      C.corrected (σ * y 1) a z u v + C.torsion (σ * y 1) a z v u =
        C.corrected (σ * y 1) a z v u := fun u v z => by
    rw [FloerConnectionData.torsion_apply]
    abel
  have hval : x.raw.toCoords a (x.raw.liftMap (reflectAt b y))
      (η (reflectAt b y) (planeDir d)) = valT C a A s0 σ d (y 0, hh) gg := by
    rw [hfy (planeDir d)]
    have hcase : d = 0 ∨ d = 1 := by omega
    rcases hcase with rfl | rfl
    · rw [floerTS_time, value_time]
      simp only [valT, if_true, timeT, axisT, hbq, hw0, hw1, hp, hp0, hp1]
      rw [(hat U).1, (hat U).2, (hat V).1, (hat V).2, hU0, hU1, hV0, hV1, hyM, hzz, hvy']
      dsimp only
      have e0 := eq_sub_of_add_eq (htr (fderiv ℝ (expC a A) (bs y) (1, fderiv ℝ w y (planeDir 0)))
        (mM a A (bs y) (χt y)) (expC a A (bs y)))
      have e1 := eq_sub_of_add_eq
        (htr (σ • fderiv ℝ (expC a A) (bs y) (0, fderiv ℝ w y (planeDir 1)))
          (mM a A (bs y) (χt y)) (expC a A (bs y)))
      rw [e0, e1, hJ, hCr, hXc]
      simp only [map_add, map_sub, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_add,
        smul_sub]
      module
    · rw [floerTS_axis, value_axis]
      simp only [valT, if_neg (show (1 : Fin 2) ≠ 0 by decide), timeT, axisT, hbq, hw0, hw1, hp,
        hp0, hp1]
      rw [(hat U).1, (hat U).2, (hat V).1, (hat V).2, hU0, hU1, hV0, hV1, hyM, hzz, hvy']
      dsimp only
      have e0 := eq_sub_of_add_eq (htr (fderiv ℝ (expC a A) (bs y) (1, fderiv ℝ w y (planeDir 0)))
        (mM a A (bs y) (χt y)) (expC a A (bs y)))
      have e1 := eq_sub_of_add_eq
        (htr (σ • fderiv ℝ (expC a A) (bs y) (0, fderiv ℝ w y (planeDir 1)))
          (mM a A (bs y) (χt y)) (expC a A (bs y)))
      rw [e0, e1, hJ, hCr, hXc]
      simp only [map_add, map_sub, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_add,
        smul_sub]
      module
  have htube : x.raw.tubeExpr b A (fun z => η z (planeDir d)) y =
      gG a A (bs y) (x.raw.toCoords a (x.raw.map.outward b y)
        (η (reflectAt b y) (planeDir d))) := hχG y hy _
  rw [htube, coef_apply, hbq]
  have e : x.raw.liftMap (reflectAt b y) = x.raw.map.outward b y := by
    rw [hout, reflect_reflect]
  rw [e] at hval
  rw [hval]

/-! ### Gluing -/

theorem ae_restrict_of_locally {O : Set PlaneCoord} (hO : IsOpen O) {P : PlaneCoord → Prop}
    (h : ∀ y1 ∈ O, ∃ r > 0, ∀ᵐ y ∂(volume.restrict (ball y1 r)), P y) :
    ∀ᵐ y ∂(volume.restrict O), P y := by
  rw [ae_restrict_iff' hO.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun y hy => ?_
  have hyO : y ∈ O := (Classical.not_imp.1 hy).1
  obtain ⟨r, hr, hP⟩ := h y hyO
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hP
  refine ⟨ball y r ∩ {z | ¬(z ∈ O → P z)},
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr)) self_mem_nhdsWithin, ?_⟩
  refine measure_mono_null (fun z hz => ?_) hP
  show ¬(z ∈ ball y r → P z)
  exact fun h' => hz.2 fun _ => h' hz.1

theorem weak_ae_fderiv {N : ℝ} {f g : PlaneCoord → ℝ} {ab : ℕ × ℕ} {v : PlaneCoord}
    (hf : ContDiffOn ℝ 1 f (endStrip N)) (hword : chartDirectionWord ab = [v])
    (h : chartWeakDerivMulti (endStrip N) ab f g) :
    g =ᵐ[volume.restrict (endStrip N)] fun y => fderiv ℝ f y v := by
  unfold chartWeakDerivMulti at h
  rw [hword] at h
  obtain ⟨h0, hh0, hd⟩ := h
  have hO := FloerEndMap.isOpen_endStrip N
  have h1 : f =ᵐ[volume.restrict (endStrip N)] h0 := hh0
  have h2 := deriv_congr hd h1.symm EventuallyEq.rfl
  have h3 := Elliptic.Normalization.extClassical_weak (U := endStrip N) (v := v) hO hf
  exact chartWeakDeriv.ae_unique hO h2 h3

theorem fderiv_periodic {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : PlaneCoord → G} {c : PlaneCoord} (hf : Function.Periodic f c) :
    Function.Periodic (fderiv ℝ f) c := by
  intro y
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := y) c
  have e : (fun z => f (z + c)) = f := funext hf
  rw [e] at h
  exact h.symm

/-- **Weighted tails of weak solutions** (Pardon (C.13.4)). -/
theorem isFloerTail : ∀ (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
    (cs ct : FloerNormChoice x.raw) (ξ : FloerAlong x.raw), ξ ∈ cs.sourceCarrier →
    ∀ η : FloerForms x.raw, IsPeriodicAE η → AntiLinearForm x.raw η →
      FloerWeakEquation C .trajectory ξ η →
      ∀ (d : Fin 2) (b : Bool), IsFloerTail (x.raw.k - 1) x.raw.δ ct.cut
        (x.raw.tubeExpr b (ct.tube b) (fun y => η y (planeDir d))) := by
  intro x C cs ct ξ hξ η hηp _ hw d b
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  have hδ : 0 ≤ x.raw.δ := x.raw.small.2.1.le
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  obtain ⟨m, hm⟩ : ∃ m, x.raw.k - 1 = m := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by omega
  have hmk : m ≤ x.raw.k := by omega
  rw [hm]
  -- periodic representatives
  have hξct : ξ ∈ FloerModels.alongSet x ct x.raw.k :=
    FloerModels.alongSet_change cs ct x.raw.k (by omega) le_rfl hξ
  set ξ' : FloerAlong x.raw := per ξ with hξ'
  have hξξ' : ∀ᵐ y : PlaneCoord, ξ' y = ξ y := per_ae hξct.1
  have hξ'mem := (FloerModels.alongSet_congr hξct hξξ').1
  set η' : FloerAlong x.raw := per (fun y => η y (planeDir d)) with hη'
  have hηd : IsPeriodicAE (fun y => η y (planeDir d)) := by
    show ∀ᵐ y : PlaneCoord, η (y + planeDir 0) (planeDir d) = η y (planeDir d)
    have h : ∀ᵐ y : PlaneCoord, η (y + planeDir 0) = η y := hηp
    filter_upwards [h] with y hy
    rw [hy]
  have hη'η : ∀ᵐ y : PlaneCoord, η' y = η y (planeDir d) := per_ae hηd
  have hη'per : Function.Periodic η' (planeDir 0) := per_periodic _
  have hη'loc : x.raw.IsLocalSobolev m η' := by
    have h := FloerOperatorBound.RegularityLocal.mem_local x C cs ξ hξ η hηp hw d
    rw [hm] at h
    exact local_congr h hη'η
  -- the logarithm and the coordinates of `ξ`
  set w := x.raw.map.logAt b (ct.tube b) with hwdef
  obtain ⟨Gχ, hGχ⟩ := tail_weighted (hξ'mem.2.2 b)
  obtain ⟨R, -, -, -, hcR, -, -, -, -, -, htail, -, -, -, -⟩ :=
    Model.Bound.farGeometry x ct ct x.raw.k (by omega) le_rfl b
  obtain ⟨Gw, hGw⟩ := tail_weighted htail
  have hwC : ContDiffOn ℝ 2 w (endStrip ct.cut) := contDiffOn_logAt x ct b
  have hwp : ∀ i, Function.Periodic (fun y => w y i) (planeDir 0) := fun i =>
    FloerEndMap.Tube.logAt_periodic x.raw b (ct.tube b) i
  have hwpv : Function.Periodic w (planeDir 0) := fun y => funext fun i => hwp i y
  have hwC1 : ∀ i, ContDiffOn ℝ 1 (fun y => w y i) (endStrip ct.cut) := fun i =>
    (contDiffOn_pi.1 hwC i).of_le (by norm_num)
  have hdw : ∀ i (v : PlaneCoord), ∀ y ∈ endStrip ct.cut,
      fderiv ℝ w y v i = fderiv ℝ (fun z => w z i) y v := by
    intro i v y hy
    have hd : ∀ j, DifferentiableAt ℝ (fun z => w z j) y := fun j =>
      ((hwC1 j).contDiffAt ((FloerEndMap.isOpen_endStrip ct.cut).mem_nhds hy)).differentiableAt
        le_rfl
    have e : fderiv ℝ w y = ContinuousLinearMap.pi fun j => fderiv ℝ (fun z => w z j) y :=
      fderiv_pi hd
    rw [e]
    rfl
  set h : PlaneCoord → Fin ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) → ℝ := fun y =>
    Fin.append (w y) (Fin.append (fderiv ℝ w y (planeDir 0)) (fderiv ℝ w y (planeDir 1)))
    with hh
  set g : PlaneCoord → Fin ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) → ℝ := fun y =>
    Fin.append (fun i => Gχ i (0, 0) y)
      (Fin.append (fun i => Gχ i (1, 0) y) (fun i => Gχ i (0, 1) y)) with hg
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by simp [chartMultiIndices]
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by
    simp [chartMultiIndices]; omega
  have h01 : ((0, 1) : ℕ × ℕ) ∈ chartMultiIndices x.raw.k := by
    simp [chartMultiIndices]; omega
  have hh_per : Function.Periodic h (planeDir 0) := by
    intro y
    simp only [hh, hwpv y, fderiv_periodic hwpv y]
  have hh_tail : IsFloerTail m x.raw.δ ct.cut h := by
    rw [FloerBridge.isFloerTail_iff_sob hh_per]
    have h0 : ∀ i, WeightedSob x.raw.δ ct.cut m (fun y => w y i) := fun i => by
      have hS := tail_sob (hGw i) m 0 0 (by omega)
      have e : (fun y => w y i) =ᵐ[volume.restrict (endStrip ct.cut)] Gw i (0, 0) :=
        (hGw i (0, 0) h00).1
      exact sob_congr hS (hwp i) e.symm
    have h1 : ∀ (d' : Fin 2) (a1 a2 : ℕ), chartDirectionWord (a1, a2) = [planeDir d'] →
        a1 + a2 + m ≤ x.raw.k → (a1, a2) ∈ chartMultiIndices x.raw.k →
        ∀ i, WeightedSob x.raw.δ ct.cut m (fun y => fderiv ℝ w y (planeDir d') i) := by
      intro d' a1 a2 hword hab hmem i
      have hS := tail_sob (hGw i) m a1 a2 hab
      have e := weak_ae_fderiv (hwC1 i) hword (hGw i (a1, a2) hmem).1
      refine sob_congr hS (fun y => ?_) ?_
      · show fderiv ℝ w (y + planeDir 0) (planeDir d') i = fderiv ℝ w y (planeDir d') i
        rw [fderiv_periodic hwpv y]
      · filter_upwards [e, ae_restrict_mem
          (FloerEndMap.isOpen_endStrip ct.cut).measurableSet] with y hy hyS
        rw [hdw i _ y hyS]
        exact hy
    intro j
    induction j using Fin.addCases with
    | left i =>
      have e : (fun y => h y (Fin.castAdd _ i)) = fun y => w y i :=
        funext fun y => Fin.append_left _ _ i
      rw [e]
      exact h0 i
    | right j =>
      induction j using Fin.addCases with
      | left i =>
        have e : (fun y => h y (Fin.natAdd _ (Fin.castAdd _ i))) =
            fun y => fderiv ℝ w y (planeDir 0) i := funext fun y => by
          simp only [hh, Fin.append_right, Fin.append_left]
        rw [e]
        exact h1 0 1 0 (by simp [chartDirectionWord]) (by omega) h10 i
      | right i =>
        have e : (fun y => h y (Fin.natAdd _ (Fin.natAdd _ i))) =
            fun y => fderiv ℝ w y (planeDir 1) i := funext fun y => by
          simp only [hh, Fin.append_right]
        rw [e]
        exact h1 1 0 1 (by simp [chartDirectionWord]) (by omega) h01 i
  have hg_per : Function.Periodic g (planeDir 0) := by
    intro y
    have e1 : (fun i => Gχ i (0, 0) (y + planeDir 0)) = fun i => Gχ i (0, 0) y :=
      funext fun i => (hGχ i _ h00).2.1 y
    have e2 : (fun i => Gχ i (1, 0) (y + planeDir 0)) = fun i => Gχ i (1, 0) y :=
      funext fun i => (hGχ i _ h10).2.1 y
    have e3 : (fun i => Gχ i (0, 1) (y + planeDir 0)) = fun i => Gχ i (0, 1) y :=
      funext fun i => (hGχ i _ h01).2.1 y
    simp only [hg, e1, e2, e3]
  have hg_tail : IsFloerTail m x.raw.δ ct.cut g := by
    rw [FloerBridge.isFloerTail_iff_sob hg_per]
    intro j
    induction j using Fin.addCases with
    | left i =>
      have e : (fun y => g y (Fin.castAdd _ i)) = Gχ i (0, 0) :=
        funext fun y => Fin.append_left _ _ i
      rw [e]
      exact tail_sob (hGχ i) m 0 0 (by omega)
    | right j =>
      induction j using Fin.addCases with
      | left i =>
        have e : (fun y => g y (Fin.natAdd _ (Fin.castAdd _ i))) = Gχ i (1, 0) :=
          funext fun y => by simp only [hg, Fin.append_right, Fin.append_left]
        rw [e]
        exact tail_sob (hGχ i) m 1 0 (by omega)
      | right i =>
        have e : (fun y => g y (Fin.natAdd _ (Fin.natAdd _ i))) = Gχ i (0, 1) :=
          funext fun y => by simp only [hg, Fin.append_right]
        rw [e]
        exact tail_sob (hGχ i) m 0 1 (by omega)
  -- bounds far out
  have hfb : ∀ i, ∃ M, ∀ y ∈ endStrip (ct.cut + 2), ‖fderiv ℝ (fun z => w z i) y‖ ≤ M :=
    fun i => fderiv_bounded (k := x.raw.k) (by omega) hδ ct.zero_le_cut
      (contDiffOn_pi.1 hwC i) (hwp i) (hGw i)
  choose M hM using hfb
  obtain ⟨T, ε, ρ, φ, hρ, hφs, hφp, hφ1, hφsupp, hφdom⟩ := exists_cover x.raw (ct.tube b)
  obtain ⟨s0, σ, R2, hσ, hσe, hconst⟩ : ∃ s0 σ R2 : ℝ,
      (∀ y : PlaneCoord, (reflectAt b y) 1 = σ * y 1) ∧
      (FloerBridge.reflIso b (planeDir 0) = planeDir 0 ∧
        FloerBridge.reflIso b (planeDir 1) = σ • planeDir 1) ∧
      ∀ y : PlaneCoord, R2 ≤ y 1 → x.raw.path.J (σ * y 1) = x.raw.path.J s0 ∧
        x.raw.path.H (σ * y 1) = x.raw.path.H s0 := by
    cases b with
    | true =>
      obtain ⟨S, hS⟩ := eventually_atTop.1 x.raw.path.atPlus
      refine ⟨S, 1, S, fun y => by simp [reflectAt], ?_, fun y hy => ?_⟩
      · constructor <;> rw [FloerBridge.reflIso_apply] <;> simp [reflectAt]
      · rw [one_mul]
        exact ⟨(hS _ hy).2.trans (hS S le_rfl).2.symm, (hS _ hy).1.trans (hS S le_rfl).1.symm⟩
    | false =>
      obtain ⟨S, hS⟩ := eventually_atBot.1 x.raw.path.atMinus
      have e0 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
      have e1 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
      refine ⟨S, -1, -S, fun y => ?_, ⟨?_, ?_⟩, fun y hy => ?_⟩
      · show (y - (2 * y 1) • planeDir 1 : PlaneCoord) 1 = -1 * y 1
        rw [PiLp.sub_apply, PiLp.smul_apply, e1, smul_eq_mul]
        ring
      · rw [FloerBridge.reflIso_apply]
        show planeDir 0 - (2 * (planeDir 0 : PlaneCoord) 1) • planeDir 1 = planeDir 0
        rw [e0, mul_zero, zero_smul, sub_zero]
      · rw [FloerBridge.reflIso_apply]
        show planeDir 1 - (2 * (planeDir 1 : PlaneCoord) 1) • planeDir 1 =
          (-1 : ℝ) • planeDir 1
        rw [e1]
        module
      · have h1 : -1 * y 1 ≤ S := by linarith
        exact ⟨(hS _ h1).2.trans (hS S le_rfl).2.symm, (hS _ h1).1.trans (hS S le_rfl).1.symm⟩
  obtain ⟨R1, hR1⟩ := eventually_atTop.1
    (FloerEndMap.Tube.logAt_small x.raw b (ct.tube b) hρ)
  set R3 := max (max (ct.cut + 2) R) (max R1 R2) with hR3
  have hR3c : ct.cut + 2 ≤ R3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR3R1 : R1 ≤ R3 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR3R2 : R2 ≤ R3 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsubR : endStrip R3 ⊆ endStrip ct.cut := fun y hy => by
    have h' : R3 < y 1 := hy
    show ct.cut < y 1
    linarith
  have hwρ : ∀ y ∈ endStrip R3, ‖w y‖ ≤ ρ := fun y hy =>
    (hR1 R1 le_rfl y (le_of_lt (lt_of_le_of_lt hR3R1 hy))).le
  -- the glued coefficient
  set a : ℝ → x.raw.target.M := fun s =>
    (floerOrbitAt x.raw.p x.raw.q b).loop (s : FloerTime) with ha
  set Φ : ℝ × (Fin ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) → ℝ) →
      (Fin ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) → ℝ) →L[ℝ]
        (Fin (ct.tube b).n → ℝ) := fun q =>
    ∑ s ∈ T, φ s q.1 • coef C (a s) (ct.tube b) s0 σ d q with hΦ
  set U : Set (ℝ × (Fin ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) → ℝ)) :=
    {q | ∀ s ∈ T, Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (q.1 - s)) →
      baseOf (ct.tube b) q ∈ tubeDom (a s) (ct.tube b)} with hU
  have hbaseC : Continuous (baseOf (F := x.raw) (ct.tube b)) :=
    continuous_fst.prod_mk ((leftCLM _ _).continuous.comp continuous_snd)
  have hcosC : ∀ s : ℝ, Continuous (fun t : ℝ => Real.cos (2 * Real.pi * (t - s))) := fun s =>
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hUo : IsOpen U := by
    have e : U = ⋂ s ∈ T, ({q | Real.cos (2 * Real.pi * (q.1 - s)) <
        Real.cos (2 * Real.pi * ε s)} ∪ baseOf (ct.tube b) ⁻¹' tubeDom (a s) (ct.tube b)) := by
      ext q
      simp only [hU, mem_setOf_eq, mem_iInter, mem_union, mem_preimage, ← not_le,
        ← imp_iff_not_or]
    rw [e]
    exact isOpen_biInter_finset fun s _ =>
      (isOpen_lt ((hcosC s).comp continuous_fst) continuous_const).union
        ((isOpen_tubeDom (a s) (ct.tube b)).preimage hbaseC)
  have hΦC : ContDiffOn ℝ ∞ Φ U := by
    refine ContDiffOn.sum fun s hs => ?_
    intro q hq
    by_cases hc : Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (q.1 - s))
    · have h1 : ContDiffAt ℝ ∞ (coef C (a s) (ct.tube b) s0 σ d) q :=
        (contDiffOn_coef C (a s) (ct.tube b) s0 σ d).contDiffAt
          (((isOpen_tubeDom (a s) (ct.tube b)).preimage hbaseC).mem_nhds (hq s hs hc))
      exact ((((hφs s).comp contDiff_fst).contDiffAt).smul h1).contDiffWithinAt
    · have h0 : (fun q' => φ s q'.1 • coef C (a s) (ct.tube b) s0 σ d q') =ᶠ[𝓝 q]
          fun _ => 0 := by
        have ho : IsOpen {q' : ℝ × (Fin ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) → ℝ) |
            Real.cos (2 * Real.pi * (q'.1 - s)) < Real.cos (2 * Real.pi * ε s)} :=
          isOpen_lt ((hcosC s).comp continuous_fst) continuous_const
        filter_upwards [ho.mem_nhds (not_le.1 hc)] with q' hq'
        have e : φ s q'.1 = 0 := by
          by_contra hne
          exact lt_asymm hq' (hφsupp s _ hne)
        rw [e, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt
  have hΦp : ∀ t v, Φ (t + 1, v) = Φ (t, v) := by
    intro t v
    show (∑ s ∈ T, φ s (t + 1) • coef C (a s) (ct.tube b) s0 σ d (t + 1, v)) =
      ∑ s ∈ T, φ s t • coef C (a s) (ct.tube b) s0 σ d (t, v)
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hφp s t, coef_add_one]
  have hper : Function.Periodic (fun y => Φ (y 0, h y)) (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
      simp [planeDir]
    show Φ ((y + planeDir 0) 0, h (y + planeDir 0)) = Φ (y 0, h y)
    rw [e0, hh_per y, hΦp]
  set Mb : ℝ := ρ + ∑ i, |M i| with hMb
  have hsum0 : 0 ≤ ∑ i, |M i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set K : Set (ℝ × (Fin ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) → ℝ)) :=
    Icc (-1 : ℝ) 2 ×ˢ (closedBall 0 Mb ∩
      {v | ‖leftCLM (ct.tube b).n ((ct.tube b).n + (ct.tube b).n) v‖ ≤ ρ}) with hKdef
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).inter_right
    (isClosed_le (leftCLM _ _).continuous.norm continuous_const))
  have hKU : K ⊆ U := by
    intro q hq s hs hc
    exact hφdom s hs q.1 hc _ hq.2.2
  have hmem : ∀ y ∈ endStrip R3, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h y) ∈ K := by
    intro y hy h1 h2
    have hyc := hsubR hy
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hMb0 : 0 ≤ Mb := add_nonneg hρ.le hsum0
      have hwi : ∀ i, ‖w y i‖ ≤ Mb := fun i =>
        (norm_le_pi_norm (w y) i).trans ((hwρ y hy).trans (le_add_of_nonneg_right hsum0))
      have hdi : ∀ (d' : Fin 2) i, ‖fderiv ℝ w y (planeDir d') i‖ ≤ Mb := by
        intro d' i
        rw [hdw i _ y hyc]
        have h3 := (fderiv ℝ (fun z => w z i) y).le_opNorm (planeDir d')
        have h4 : ‖(planeDir d' : PlaneCoord)‖ = 1 := by simp [planeDir]
        rw [h4, mul_one] at h3
        have h5 : y ∈ endStrip (ct.cut + 2) := lt_of_le_of_lt hR3c hy
        refine h3.trans ((hM i y h5).trans ((le_abs_self _).trans (le_trans ?_
          (le_add_of_nonneg_left hρ.le))))
        exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      refine (pi_norm_le_iff_of_nonneg hMb0).2 fun j => ?_
      induction j using Fin.addCases with
      | left i =>
        simp only [hh, Fin.append_left]
        exact hwi i
      | right j =>
        induction j using Fin.addCases with
        | left i =>
          simp only [hh, Fin.append_right, Fin.append_left]
          exact hdi 0 i
        | right i =>
          simp only [hh, Fin.append_right]
          exact hdi 1 i
    · show ‖leftCLM _ _ (h y)‖ ≤ ρ
      simp only [hh, leftCLM_append]
      exact hwρ y hy
  have hcont_h : ContinuousOn h (endStrip R3) := by
    have hfd : ContinuousOn (fderiv ℝ w) (endStrip ct.cut) :=
      hwC.continuousOn_fderiv_of_isOpen (FloerEndMap.isOpen_endStrip _) (by norm_num)
    refine continuousOn_pi.2 fun j => ?_
    induction j using Fin.addCases with
    | left i =>
      simp only [hh, Fin.append_left]
      exact continuousOn_pi.1 (hwC.continuousOn.mono hsubR) i
    | right j =>
      induction j using Fin.addCases with
      | left i =>
        simp only [hh, Fin.append_right, Fin.append_left]
        exact continuousOn_pi.1 ((hfd.clm_apply continuousOn_const).mono hsubR) i
      | right i =>
        simp only [hh, Fin.append_right]
        exact continuousOn_pi.1 ((hfd.clm_apply continuousOn_const).mono hsubR) i
  have hR3N : ct.cut ≤ R3 := by linarith
  obtain ⟨Cf, -, hCf⟩ := Model.Bound.farWeightedMultiplier
    ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n))
    ((ct.tube b).n + ((ct.tube b).n + (ct.tube b).n)) (ct.tube b).n m hm4
    x.raw.δ ct.cut R3 hδ ct.zero_le_cut hR3N h U K hUo hK hKU Φ hΦC hh_tail hcont_h hmem hper
  obtain ⟨hqtail, -⟩ := hCf g (fun y => Φ (y 0, h y) (g y)) hg_tail (fun y _ => rfl)
  have hqae : (fun y => Φ (y 0, h y) (g y)) =ᵐ[volume.restrict (endStrip R3)]
      x.raw.tubeExpr b (ct.tube b) η' := by
    have hloc : ∀ s ∈ T, ∀ᵐ y : PlaneCoord,
        y ∈ endStrip R3 ∩ {y : PlaneCoord | Real.cos (2 * Real.pi * ε s) <
          Real.cos (2 * Real.pi * (y 0 - s))} →
        x.raw.tubeExpr b (ct.tube b) (fun z => η z (planeDir d)) y =
          coef C (a s) (ct.tube b) s0 σ d (y 0, h y) (g y) := by
      intro s hs
      set O := endStrip R3 ∩ {y : PlaneCoord | Real.cos (2 * Real.pi * ε s) <
          Real.cos (2 * Real.pi * (y 0 - s))} with hO
      have hOo : IsOpen O := (FloerEndMap.isOpen_endStrip R3).inter
        (isOpen_lt continuous_const
          ((hcosC s).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))
      rw [← ae_restrict_iff' hOo.measurableSet]
      refine ae_restrict_of_locally hOo fun y1 hy1 => ?_
      refine local_identity x C ct ξ η hw b d ξ' hξξ' hξ'mem.2.1 Gχ
        (fun i ab hab => (hGχ i ab hab).1) (a s) s0 σ hσ hσe O hOo ?_ ?_ ?_ ?_ y1 hy1
      · exact fun y hy => hsubR hy.1
      · exact fun y hy => hφdom s hs (y 0) (le_of_lt hy.2) _ (hwρ y hy.1)
      · exact fun y hy => (hconst y (le_of_lt (lt_of_le_of_lt hR3R2 hy.1))).1
      · exact fun y hy => (hconst y (le_of_lt (lt_of_le_of_lt hR3R2 hy.1))).2
    have hall := (Finset.eventually_all T).2 hloc
    rw [Filter.EventuallyEq, ae_restrict_iff' (FloerEndMap.isOpen_endStrip R3).measurableSet]
    filter_upwards [hall, ae_reflect b hη'η] with y hy hηy hyS
    have htube : x.raw.tubeExpr b (ct.tube b) η' y =
        x.raw.tubeExpr b (ct.tube b) (fun z => η z (planeDir d)) y := by
      simp only [FloerCylinderInput.tubeExpr, hηy]
    rw [htube]
    show (∑ s ∈ T, φ s (y 0) • coef C (a s) (ct.tube b) s0 σ d (y 0, h y)) (g y) = _
    rw [ContinuousLinearMap.sum_apply]
    have e : ∀ s ∈ T, (φ s (y 0) • coef C (a s) (ct.tube b) s0 σ d (y 0, h y)) (g y) =
        φ s (y 0) • x.raw.tubeExpr b (ct.tube b) (fun z => η z (planeDir d)) y := by
      intro s hs
      rw [ContinuousLinearMap.smul_apply]
      by_cases h0 : φ s (y 0) = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hy s hs ⟨hyS, hφsupp s _ h0⟩]
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, hφ1, one_smul]
  have hq'tail : IsFloerTail m x.raw.δ (R3 + 1) (x.raw.tubeExpr b (ct.tube b) η') := by
    refine tail_congr ?_ hqtail
    refine ae_restrict_of_ae_restrict_of_subset (fun y hy => ?_) hqae
    have h' : R3 + 1 < y 1 := hy
    show R3 < y 1
    linarith
  obtain ⟨M', hM', hin⟩ := FloerModels.inward ct b
  have hglue : IsFloerTail m x.raw.δ ct.cut (x.raw.tubeExpr b (ct.tube b) η') :=
    FloerModels.tail_glue hδ hM' _ (FloerBridge.tubeExpr_periodic b _ hη'per)
      (fun z hz => FloerModels.tube_local hm4 hmk b _ M' hin η' hη'loc z hz) hq'tail
      (by linarith)
  refine tail_congr ?_ hglue
  rw [Filter.EventuallyEq, ae_restrict_iff' (FloerEndMap.isOpen_endStrip ct.cut).measurableSet]
  filter_upwards [ae_reflect b hη'η] with y hy _
  simp only [FloerCylinderInput.tubeExpr, hy]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail

end
