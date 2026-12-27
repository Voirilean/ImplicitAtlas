import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Coeff
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-!
Pardon, arXiv:1309.2370v6, proof of C.11.1 and B.5: on a patch on which the two maps lie in
fixed target charts, the weak equations for `ξ` along `u` and for the transported section along
`U` give almost everywhere
`toCoords (τ η - η₀) = Ξ (s, t, u, ∂u, U, ∂U) (toCoords ξ)`.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
  (weak_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (outward_cont)
open scoped ContDiff Topology Manifold ENNReal

variable {x : FloerOperatorDatum}

theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

theorem point_cond {k l : ℕ} (h : l + 2 ≤ k) : ChartSobolevPointwiseCondition k l 2 := by
  unfold ChartSobolevPointwiseCondition
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h' : (l : ℝ) + 2 ≤ k := by exact_mod_cast h
  rw [h2]
  linarith

/-- A `W^{k,2}` function with values in a finite dimensional space has a `C²` representative. -/
theorem exists_rep2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set PlaneCoord}
    (hO : IsOpen O) {k n : ℕ} (hk : 4 ≤ k) (e : E ≃L[ℝ] (Fin n → ℝ)) {f : PlaneCoord → E}
    (hf : IsChartSobolevVec O k 2 (fun y => e (f y))) :
    ∃ R : PlaneCoord → E, ContDiffOn ℝ 2 R O ∧ f =ᵐ[volume.restrict O] R := by
  choose R hR hRae using fun i : Fin n =>
    representativeEmbedding O hO k 2 2 two_exp (point_cond (by omega)) _ (hf i)
  refine ⟨fun y => e.symm (fun i => R i y), ?_, ?_⟩
  · exact (e.symm : (Fin n → ℝ) →L[ℝ] E).contDiff.comp_contDiffOn (contDiffOn_pi.2 hR)
  · have h : ∀ᵐ y ∂volume.restrict O, ∀ i, e (f y) i = R i y := ae_all_iff.2 hRae
    filter_upwards [h] with y hy
    have : e (f y) = fun i => R i y := funext hy
    rw [← this, e.symm_apply_apply]

/-- Classical columns of a `C¹` function are weak columns of every a.e. equal function. -/
theorem columns_of_contDiffOn {F : FloerCylinderInput} (P : FloerPatch F)
    (f g : PlaneCoord → F.target.E) (hf : ContDiffOn ℝ 1 f P.region)
    (hg : f =ᵐ[volume.restrict P.region] g) :
    P.WeakColumns g (fun d y => fderiv ℝ f y (planeDir d)) := by
  intro d i
  set L : F.target.E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (P.frame : F.target.E →L[ℝ] (Fin P.dim → ℝ)) with hL
  have hfi : ContDiffOn ℝ 1 (fun y => L (f y)) P.region := L.contDiff.comp_contDiffOn hf
  have h := extClassical_weak (v := planeDir d) P.isOpen_region hfi
  refine weak_congr P.isOpen_region h ?_ ?_
  · filter_upwards [hg] with y hy
    show L (f y) = L (g y)
    rw [hy]
  · filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with y hy
    have hd : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (P.isOpen_region.mem_nhds hy)).differentiableAt le_rfl
    show fderiv ℝ (L ∘ f) y (planeDir d) = L (fderiv ℝ f y (planeDir d))
    rw [(L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl

section Maps

variable (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)

/-- The coordinates of the first map in the chart `a`. -/
def ua (a : x.raw.target.M) (y : PlaneCoord) : x.raw.target.E :=
  x.raw.localChart a (x.raw.liftMap y)

/-- The coordinates of the second map in the chart `b`. -/
def ub (b : x.raw.target.M) (y : PlaneCoord) : x.raw.target.E :=
  x.raw.localChart b (U.outward true y)

def pack (a b : x.raw.target.M) (y : PlaneCoord) : Jet x :=
  (y 1, y 0, ![ua a y, fderiv ℝ (ua a) y (planeDir 0), fderiv ℝ (ua a) y (planeDir 1),
    ub U b y, fderiv ℝ (ub U b) y (planeDir 0), fderiv ℝ (ub U b) y (planeDir 1)])

def zmap (a b : x.raw.target.M) (y : PlaneCoord) : ℝ × x.raw.target.E × x.raw.target.E :=
  (y 1, ua a y, ub U b y)

theorem yv_pack (a b : x.raw.target.M) (y : PlaneCoord) : yv (pack U a b y) = zmap U a b y := rfl

theorem contDiffOn_ub (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true))
    (b : x.raw.target.M) {O : Set PlaneCoord}
    (hOb : O ⊆ U.outward true ⁻¹' (x.raw.localChart b).source) : ContDiffOn ℝ ∞ (ub U b) O := by
  haveI := x.raw.target.σ.manifold
  rw [← contMDiffOn_iff_contDiffOn]
  refine (contMDiffOn_extChartAt (I := x.raw.target.I) (x := b) (n := ∞)).comp
    hsm.contMDiffOn (fun y hy => ?_)
  have h := hOb hy
  rwa [mem_preimage, show x.raw.localChart b = extChartAt x.raw.target.I b from rfl,
    extChartAt_source] at h

theorem contDiffOn_ua (a : x.raw.target.M) {O : Set PlaneCoord} (hO : IsOpen O)
    (hOc : IsCompact (closure O))
    (hOa : closure O ⊆ x.raw.liftMap ⁻¹' (x.raw.localChart a).source) :
    ContDiffOn ℝ 2 (ua a) O := by
  haveI := x.raw.target.σ.finite
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (x.raw.target.E ≃L[ℝ] (Fin n → ℝ)) :=
    ⟨_, ⟨(Module.finBasis ℝ x.raw.target.E).equivFun.toContinuousLinearEquiv⟩⟩
  have hW : IsChartSobolevVec O x.raw.k 2 (fun y => e (ua a y)) :=
    x.weighted.1 a O hO hOc hOa n e
  have hc : ContinuousOn (ua a) O :=
    (continuousOn_extChartAt a).comp (outward_cont x.raw.map true).continuousOn
      (fun y hy => hOa (subset_closure hy))
  have hcoord : ContDiffOn ℝ 2 (fun y => e (ua a y)) O := by
    refine contDiffOn_pi.2 fun i => ?_
    obtain ⟨R, hR, hRae⟩ := representativeEmbedding O hO x.raw.k 2 2 two_exp
      (point_cond (by omega)) _ (hW i)
    have heq : EqOn (fun y => e (ua a y) i) R O :=
      Measure.eqOn_open_of_ae_eq hRae hO
        ((continuous_apply i).comp_continuousOn (e.continuous.comp_continuousOn hc))
        hR.continuousOn
    exact hR.congr heq
  have h := (e.symm : (Fin n → ℝ) →L[ℝ] x.raw.target.E).contDiff.comp_contDiffOn hcoord
  refine h.congr fun y _ => ?_
  exact (e.symm_apply_apply (ua a y)).symm

end Maps

/-- The transport in charts applied to chart coordinates. -/
theorem mC_toCoords (τ : FloerPullbackTransport x.raw) (a b : x.raw.target.M) (s : ℝ)
    {p q : x.raw.target.M} (hp : p ∈ (x.raw.localChart a).source)
    (hq : q ∈ (x.raw.localChart b).source) (Z : x.raw.target.E) :
    mC τ a b (s, x.raw.localChart a p, x.raw.localChart b q)
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a p) Z) =
      (show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords b q)
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from τ.map s p q) Z) := by
  have h1 : (show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.fromCoords a (x.raw.localChart a p))
      ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a p) Z) = Z :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.fromCoords_toCoords
      x.raw a p hp Z
  have key : ∀ p' q' : x.raw.target.M, p' = p → q' = q → ∀ Y : x.raw.target.E,
      (show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords b q')
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from τ.map s p' q') Y) =
      (show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords b q)
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from τ.map s p q) Y) := by
    rintro p' q' rfl rfl Y
    rfl
  refine Eq.trans ?_ (key _ _ ((x.raw.localChart a).left_inv hp)
    ((x.raw.localChart b).left_inv hq) Z)
  exact congrArg
    (fun W : x.raw.target.E =>
      (show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.toCoords b ((x.raw.localChart b).symm (x.raw.localChart b q)))
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from
          τ.map s ((x.raw.localChart a).symm (x.raw.localChart a p))
            ((x.raw.localChart b).symm (x.raw.localChart b q))) W)) h1

/-- The connection data of the first map serve for the second one. -/
def conn0 (C : FloerConnectionData x.raw) (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ) :
    FloerConnectionData (⟨{ x.raw with map := U }, hU⟩ : FloerOperatorDatum).raw :=
  ⟨C.lc, C.smooth, C.changes, C.symmetric, C.metric⟩

theorem ae_identity (C : FloerConnectionData x.raw) (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q) (hU : U.weighted x.raw.k x.raw.δ)
    (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true))
    (hdom : ∀ y, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (a b : x.raw.target.M) {O : Set PlaneCoord} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOa : closure O ⊆ x.raw.liftMap ⁻¹' (x.raw.localChart a).source)
    (hOb : closure O ⊆ U.outward true ⁻¹' (x.raw.localChart b).source)
    (ξ : FloerAlong x.raw) (hξ : x.raw.IsLocalSobolev x.raw.k ξ) (η : FloerForms x.raw)
    (η₀ : FloerForms (⟨{ x.raw with map := U }, hU⟩ : FloerOperatorDatum).raw)
    (hDu : FloerWeakEquation C .trajectory ξ η)
    (hDU : FloerWeakEquation (conn0 C U hU) .trajectory (τ.along U ξ) η₀) :
    ∀ᵐ y ∂volume.restrict O, ∀ d : Fin 2,
      (show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords b (U.outward true y))
          ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U η y) (planeDir d) -
            (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ y) (planeDir d)) =
        xiVal τ C a b d (pack U a b y)
          ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a (x.raw.liftMap y))
            (ξ y)) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  have hk : 6 ≤ x.raw.k := x.raw.small.1
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (x.raw.target.E ≃L[ℝ] (Fin n → ℝ)) :=
    ⟨_, ⟨(Module.finBasis ℝ x.raw.target.E).equivFun.toContinuousLinearEquiv⟩⟩
  set v : PlaneCoord → x.raw.target.E := fun y =>
    (show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a (x.raw.liftMap y)) (ξ y)
    with hv
  set P : FloerPatch x.raw := ⟨a, n, e, O, hO, hOc, hOa⟩ with hP
  have hvW : IsChartSobolevVec O x.raw.k 2 (fun y => e (v y)) := hξ P
  obtain ⟨R, hR, hvR⟩ := exists_rep2 hO (by omega) e hvW
  have hua : ContDiffOn ℝ 2 (ua a) O := contDiffOn_ua a hO hOc hOa
  have hub : ContDiffOn ℝ ∞ (ub U b) O :=
    contDiffOn_ub U hsm b (subset_closure.trans hOb)
  -- the first map
  have hjet : P.IsFirstJet ξ (fun d y => fderiv ℝ (ua a) y (planeDir d))
      (fun d y => fderiv ℝ R y (planeDir d)) :=
    ⟨columns_of_contDiffOn P (ua a) P.uCoord (hua.of_le (by norm_num)) EventuallyEq.rfl,
      columns_of_contDiffOn P R (P.vCoord ξ) (hR.of_le (by norm_num)) hvR.symm⟩
  have h1 := (hDu P).2 _ _ hjet
  -- the second map
  have hz : ContDiffOn ℝ 2 (zmap U a b) O :=
    (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).contDiff).contDiffOn).prod
      (hua.prod (hub.of_le (show (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top)))
  have hzm : MapsTo (zmap U a b) O (mDom τ a b) := by
    intro y hy
    have h2 : x.raw.liftMap y ∈ (x.raw.localChart a).source := hOa (subset_closure hy)
    have h3 : U.outward true y ∈ (x.raw.localChart b).source := hOb (subset_closure hy)
    refine ⟨(x.raw.localChart a).map_source h2, (x.raw.localChart b).map_source h3, ?_⟩
    change ((x.raw.localChart a).symm ((x.raw.localChart a) (x.raw.liftMap y)),
      (x.raw.localChart b).symm ((x.raw.localChart b) (U.outward true y))) ∈ τ.dom
    rw [(x.raw.localChart a).left_inv h2, (x.raw.localChart b).left_inv h3]
    exact hdom y
  set M : PlaneCoord → x.raw.target.E →L[ℝ] x.raw.target.E :=
    fun y => mC τ a b (zmap U a b y) with hMdef
  have hM : ContDiffOn ℝ 2 M O :=
    ((contDiffOn_mC τ a b).of_le (show (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top)).comp hz hzm
  set W : PlaneCoord → x.raw.target.E := fun y => M y (R y) with hW
  have hWc : ContDiffOn ℝ 2 W O := hM.clm_apply hR
  let x0 : FloerOperatorDatum := ⟨{ x.raw with map := U }, hU⟩
  set P0 : FloerPatch x0.raw := ⟨b, n, e, O, hO, hOc, hOb⟩ with hP0
  have hMv : ∀ y ∈ O, (show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords b (U.outward true y)) ((show x.raw.target.E →L[ℝ] x.raw.target.E from
        τ.map (y 1) (x.raw.liftMap y) (U.outward true y)) (ξ y)) = M y (v y) := by
    intro y hy
    exact (mC_toCoords τ a b (y 1) (hOa (subset_closure hy)) (hOb (subset_closure hy))
      (ξ y)).symm
  have hjet0 : P0.IsFirstJet (τ.along U ξ) (fun d y => fderiv ℝ (ub U b) y (planeDir d))
      (fun d y => fderiv ℝ W y (planeDir d)) := by
    refine ⟨columns_of_contDiffOn P0 (ub U b) P0.uCoord (hub.of_le (by exact_mod_cast le_top))
      EventuallyEq.rfl, columns_of_contDiffOn P0 W (P0.vCoord (τ.along U ξ))
      (hWc.of_le (by norm_num)) ?_⟩
    filter_upwards [hvR, ae_restrict_mem hO.measurableSet] with y hy hyO
    show M y (R y) = (show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords b (U.outward true y)) ((show x.raw.target.E →L[ℝ] x.raw.target.E from
        τ.map (y 1) (x.raw.liftMap y) (U.outward true y)) (ξ y))
    rw [hMv y hyO, ← hy]
  have h2 := (hDU P0).2 _ _ hjet0
  filter_upwards [h1, h2, hvR, ae_restrict_mem hO.measurableSet] with y h1y h2y hvy hy d
  have hyO : O ∈ 𝓝 y := hO.mem_nhds hy
  have dua : DifferentiableAt ℝ (ua a) y :=
    (hua.contDiffAt hyO).differentiableAt (by norm_num)
  have dub : DifferentiableAt ℝ (ub U b) y :=
    (hub.contDiffAt hyO).differentiableAt (by exact_mod_cast le_top)
  have dR : DifferentiableAt ℝ R y := (hR.contDiffAt hyO).differentiableAt (by norm_num)
  have dM : DifferentiableAt ℝ (mC τ a b) (zmap U a b y) :=
    ((contDiffOn_mC τ a b).contDiffAt ((isOpen_mDom τ a b).mem_nhds (hzm hy))).differentiableAt
      (by exact_mod_cast le_top)
  set L1 : PlaneCoord →L[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)) with hL1
  have hzd : HasFDerivAt (zmap U a b)
      (L1.prod ((fderiv ℝ (ua a) y).prod (fderiv ℝ (ub U b) y))) y :=
    L1.hasFDerivAt.prod (dua.hasFDerivAt.prod dub.hasFDerivAt)
  have hMd := dM.hasFDerivAt.comp y hzd
  have hWd : ∀ q : PlaneCoord, fderiv ℝ W y q =
      fderiv ℝ (mC τ a b) (zmap U a b y)
        (q 1, fderiv ℝ (ua a) y q, fderiv ℝ (ub U b) y q) (v y) + M y (fderiv ℝ R y q) := by
    intro q
    have h : HasFDerivAt W ((M y).comp (fderiv ℝ R y) +
        ((fderiv ℝ (mC τ a b) (zmap U a b y)).comp
          (L1.prod ((fderiv ℝ (ua a) y).prod (fderiv ℝ (ub U b) y)))).flip (R y)) y :=
      hMd.clm_apply dR.hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.add_apply, add_comm, hvy]
    rfl
  have e1 := h1y (planeDir d)
  have e2 := h2y (planeDir d)
  have hat : ∀ (F : FloerCylinderInput) (G : FloerColumns F),
      G.atPoint y (1, 0) = G 0 y ∧ G.atPoint y (0, 1) = G 1 y := fun F G => by
    simp [FloerColumns.atPoint]
  have eu' : (show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords a (x.raw.liftMap y))
        ((show PlaneCoord →L[ℝ] x.raw.target.E from η y) (planeDir d)) =
      princ C a (y 1) (y 0) (ua a y) (fderiv ℝ (ua a) y (planeDir 0))
        (fderiv ℝ (ua a) y (planeDir 1)) d (v y) (fderiv ℝ R y (planeDir 0))
        (fderiv ℝ R y (planeDir 1)) := by
    refine e1.trans ((principal_eq C a (y 1) (y 0) d (v y)
      (FloerColumns.atPoint (F := x.raw) (fun d y => fderiv ℝ (ua a) y (planeDir d)) y)
      (FloerColumns.atPoint (F := x.raw) (fun d y => fderiv ℝ R y (planeDir d)) y)).trans ?_)
    rw [(hat _ _).1, (hat _ _).2, (hat _ _).1, (hat _ _).2]
    rfl
  have eU' : (show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords b (U.outward true y))
        ((show PlaneCoord →L[ℝ] x.raw.target.E from η₀ y) (planeDir d)) =
      princ C b (y 1) (y 0) (ub U b y) (fderiv ℝ (ub U b) y (planeDir 0))
        (fderiv ℝ (ub U b) y (planeDir 1)) d (M y (v y)) (fderiv ℝ W y (planeDir 0))
        (fderiv ℝ W y (planeDir 1)) := by
    have hvc : P0.vCoord (τ.along U ξ) y = M y (v y) := hMv y hy
    have e2' : (show x.raw.target.E →L[ℝ] x.raw.target.E from
        x.raw.toCoords b (U.outward true y))
          ((show PlaneCoord →L[ℝ] x.raw.target.E from η₀ y) (planeDir d)) =
        floerPrincipalValue (conn0 C U hU) .trajectory b (floerTS y)
          (P0.vCoord (τ.along U ξ) y)
          (FloerColumns.atPoint (F := x0.raw) (fun d y => fderiv ℝ (ub U b) y (planeDir d)) y)
          (FloerColumns.atPoint (F := x0.raw) (fun d y => fderiv ℝ W y (planeDir d)) y)
          (floerTS (planeDir d)) := e2
    rw [hvc] at e2'
    refine e2'.trans ((principal_eq (x := x0) (conn0 C U hU) b (y 1) (y 0) d (M y (v y))
      (FloerColumns.atPoint (F := x0.raw) (fun d y => fderiv ℝ (ub U b) y (planeDir d)) y)
      (FloerColumns.atPoint (F := x0.raw) (fun d y => fderiv ℝ W y (planeDir d)) y)).trans ?_)
    rw [(hat _ _).1, (hat _ _).2, (hat _ _).1, (hat _ _).2]
    rfl
  have hτ : (show x.raw.target.E →L[ℝ] x.raw.target.E from
      x.raw.toCoords b (U.outward true y))
        ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U η y) (planeDir d)) =
      M y ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a (x.raw.liftMap y))
        ((show PlaneCoord →L[ℝ] x.raw.target.E from η y) (planeDir d))) :=
    (mC_toCoords τ a b (y 1) (hOa (subset_closure hy)) (hOb (subset_closure hy)) _).symm
  have hdiff := diff_identity τ C a b (pack U a b y) (hzm hy) d (v y)
    (fderiv ℝ R y (planeDir 0)) (fderiv ℝ R y (planeDir 1))
  have hp0 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have hp1 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  rw [map_sub, hτ, eu', eU', hWd (planeDir 0), hWd (planeDir 1), hp0, hp1]
  exact hdiff

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
