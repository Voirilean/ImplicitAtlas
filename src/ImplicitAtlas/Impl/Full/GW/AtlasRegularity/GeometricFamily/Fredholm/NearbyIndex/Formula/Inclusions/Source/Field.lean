import ImplicitAtlas.Specs.Full.GW.AtlasFredholmInclusionsParts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.Basic

/-!
# Pointwise Field Extraction from Unweighted Nodal Sobolev Sections

Given a compact normalized pullback bundle `B : BundleData I g p` and a Sobolev realization
`RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp`, extracts the unique continuous
point values in every chart, glues them into a linear map `fieldOf` from the closed nodal
subspace `continuousNodalSubspace B.pNode evP evM evQ B.TSub` to `g.Field p`, and establishes
`FieldRealizes`, pointwise continuity, and the stabilizing-divisor tangent condition.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

/-- A `BundleData` induces a `SmoothNormalizedAtlas` on `(fibCurve g p).N`. -/
lemma smoothAtlas_of_bundleData {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) :
    SmoothNormalizedAtlas B.bundle.S B.bundle.T := by
  refine ⟨fun a => ?_, fun a b => ⟨fun r => B.bundle.smoothAtlas r a b, fun r => B.bundle.smoothT r a b⟩⟩
  obtain ⟨hopen, hfwd, hinv⟩ := B.chart_holo a
  refine ⟨hopen, ?_, ?_⟩
  · have hc : ContinuousOn (fun z : (fibCurve g p).N =>
        ((B.bundle.S.chart a z 0 : ℝ) : ℂ) + ((B.bundle.S.chart a z 1 : ℝ) : ℂ) * Complex.I)
        (B.bundle.S.chart a).source := hfwd.continuousOn
    have hre : ContinuousOn (fun z : (fibCurve g p).N => B.bundle.S.chart a z 0)
        (B.bundle.S.chart a).source :=
      (Complex.continuous_re.comp_continuousOn hc).congr fun z _ => by simp
    have him : ContinuousOn (fun z : (fibCurve g p).N => B.bundle.S.chart a z 1)
        (B.bundle.S.chart a).source :=
      (Complex.continuous_im.comp_continuousOn hc).congr fun z _ => by simp
    have hpi : ContinuousOn (fun z : (fibCurve g p).N => (B.bundle.S.chart a z : Fin 2 → ℝ))
        (B.bundle.S.chart a).source := by
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact hre
      · exact him
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpi
  · have hc : ContinuousOn (fun w : ℂ => (B.bundle.S.chart a).symm ![w.re, w.im])
        {w : ℂ | ![w.re, w.im] ∈ (B.bundle.S.chart a).target} := hinv.continuousOn
    let toC : PlaneCoord → ℂ := fun y => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
    have htoC : Continuous toC := by
      have h0 : Continuous (fun y : PlaneCoord => (y 0 : ℝ)) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1 : Continuous (fun y : PlaneCoord => (y 1 : ℝ)) :=
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact (Complex.continuous_ofReal.comp h0).add
        ((Complex.continuous_ofReal.comp h1).mul continuous_const)
    have hmaps : MapsTo toC (B.bundle.S.chart a).target
        {w : ℂ | ![w.re, w.im] ∈ (B.bundle.S.chart a).target} := by
      intro y hy
      have heq : ![(toC y).re, (toC y).im] = y := by
        ext i; fin_cases i <;> simp [toC]
      change ![(toC y).re, (toC y).im] ∈ (B.bundle.S.chart a).target
      rw [heq]; exact hy
    refine (hc.comp htoC.continuousOn hmaps).congr fun y _ => ?_
    have heq : ![(toC y).re, (toC y).im] = y := by
      ext i; fin_cases i <;> simp [toC]
    simp [heq]

lemma standing_pointwise {I : Context} {g : G I} (hg : g.Good) :
    ChartSobolevPointwiseCondition g.D.k 0 2 := by
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  show (2 : ℝ) < ((g.D.k : ℝ) - (0 : ℕ)) * (2 : ℝ≥0∞).toReal
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hk' : (6 : ℝ) ≤ g.D.k := by exact_mod_cast hk
  rw [h2]; simp; linarith

lemma sobolev_exp_two : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, by norm_num⟩

section PointExtraction

variable {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
variable {Wsp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp]
variable (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)

/-- Existence of a unique bounded point value in chart `a` at `z`. -/
lemma exists_ptVal_bound (hg : g.Good) (a : B.A) (z : (fibCurve g p).N)
    (hz : z ∈ (B.bundle.S.chart a).source) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : Wsp, ∃ v : Fin (Module.finrank ℝ I.V) → ℝ,
      IsPointValue B.bundle.S (RW.sec ξ) a z v ∧ ‖v‖ ≤ K * ‖ξ‖ := by
  obtain ⟨K₀, hK₀⟩ := exists_bounded_value B.bundle.S B.bundle.T
    (smoothAtlas_of_bundleData B) g.D.k 2 sobolev_exp_two (standing_pointwise hg) a z hz
  obtain ⟨c₁, c₂, _, hc₂, hne⟩ := RW.norm_equiv
  refine ⟨max K₀ 0 * c₂, mul_nonneg (le_max_right _ _) hc₂.le, fun ξ => ?_⟩
  obtain ⟨v, hv, hbd⟩ := hK₀ ⟨RW.sec ξ, RW.mem ξ⟩
  refine ⟨v, hv, ?_⟩
  have hsn : 0 ≤ sobolevNorm B.bundle.S g.D.k 2 (RW.sec ξ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc ‖v‖ ≤ K₀ * sobolevNorm B.bundle.S g.D.k 2 (RW.sec ξ) := hbd
    _ ≤ max K₀ 0 * sobolevNorm B.bundle.S g.D.k 2 (RW.sec ξ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hsn
    _ ≤ max K₀ 0 * (c₂ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (hne ξ).2 (le_max_right _ _)
    _ = max K₀ 0 * c₂ * ‖ξ‖ := (mul_assoc _ _ _).symm

/-- Canonical point value of `RW.sec ξ` in chart `a` at `z ∈ (chart a).source`. -/
def ptVal (hg : g.Good) (ξ : Wsp) (a : B.A) (z : (fibCurve g p).N) :
    Fin (Module.finrank ℝ I.V) → ℝ := by
  classical
  exact if hz : z ∈ (B.bundle.S.chart a).source then
    ((exists_ptVal_bound B RW hg a z hz).choose_spec.2 ξ).choose
  else 0

lemma isPointValue_ptVal (hg : g.Good) (ξ : Wsp) (a : B.A) (z : (fibCurve g p).N)
    (hz : z ∈ (B.bundle.S.chart a).source) :
    IsPointValue B.bundle.S (RW.sec ξ) a z (ptVal B RW hg ξ a z) := by
  unfold ptVal
  rw [dif_pos hz]
  exact ((exists_ptVal_bound B RW hg a z hz).choose_spec.2 ξ).choose_spec.1

lemma ptVal_eq_of_isPointValue (hg : g.Good) (ξ : Wsp) (a : B.A) (z : (fibCurve g p).N)
    {v : Fin (Module.finrank ℝ I.V) → ℝ} (hv : IsPointValue B.bundle.S (RW.sec ξ) a z v) :
    ptVal B RW hg ξ a z = v :=
  pointValue_unique (isPointValue_ptVal B RW hg ξ a z hv.1) hv

lemma ptVal_change (hg : g.Good) (ξ : Wsp) (a b : B.A) (z : (fibCurve g p).N)
    (ha : z ∈ (B.bundle.S.chart a).source) (hb : z ∈ (B.bundle.S.chart b).source) :
    ptVal B RW hg ξ b z = (B.bundle.T.trans a b z).mulVec (ptVal B RW hg ξ a z) :=
  ptVal_eq_of_isPointValue B RW hg ξ b z
    (pointValue_change B.bundle.S B.bundle.T (smoothAtlas_of_bundleData B)
      (RW.mem ξ).1 a b z _ (isPointValue_ptVal B RW hg ξ a z ha) hb)

lemma ptVal_add (hg : g.Good) (ξ η : Wsp) (a : B.A) (z : (fibCurve g p).N)
    (hz : z ∈ (B.bundle.S.chart a).source) :
    ptVal B RW hg (ξ + η) a z = ptVal B RW hg ξ a z + ptVal B RW hg η a z := by
  have h := pointValue_add B.bundle.S (isPointValue_ptVal B RW hg ξ a z hz)
    (isPointValue_ptVal B RW hg η a z hz)
  rw [← map_add] at h
  exact ptVal_eq_of_isPointValue B RW hg (ξ + η) a z h

lemma ptVal_smul (hg : g.Good) (c : ℝ) (ξ : Wsp) (a : B.A) (z : (fibCurve g p).N)
    (hz : z ∈ (B.bundle.S.chart a).source) :
    ptVal B RW hg (c • ξ) a z = c • ptVal B RW hg ξ a z := by
  have h := pointValue_smul B.bundle.S c (isPointValue_ptVal B RW hg ξ a z hz)
  rw [← _root_.map_smul] at h
  exact ptVal_eq_of_isPointValue B RW hg (c • ξ) a z h

lemma ptVal_bound (hg : g.Good) (a : B.A) (z : (fibCurve g p).N)
    (hz : z ∈ (B.bundle.S.chart a).source) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : Wsp, ‖ptVal B RW hg ξ a z‖ ≤ K * ‖ξ‖ := by
  refine ⟨(exists_ptVal_bound B RW hg a z hz).choose,
    (exists_ptVal_bound B RW hg a z hz).choose_spec.1, fun ξ => ?_⟩
  unfold ptVal
  rw [dif_pos hz]
  exact ((exists_ptVal_bound B RW hg a z hz).choose_spec.2 ξ).choose_spec.2

/-- Tangent vector in `I.V` at `z ∈ (fibCurve g p).N` extracted from `ξ : Wsp`. -/
def vecAt (hg : g.Good) (ξ : Wsp) (z : (fibCurve g p).N) : I.V :=
  let a := (B.bundle.S.core_cover z).choose
  B.e a z (ptVal B RW hg ξ a z)

lemma vecAt_eq (hg : g.Good) (ξ : Wsp) (a : B.A) (z : (fibCurve g p).N)
    (hz : z ∈ (B.bundle.S.chart a).source) :
    vecAt B RW hg ξ z = B.e a z (ptVal B RW hg ξ a z) := by
  dsimp only [vecAt]
  set b := (B.bundle.S.core_cover z).choose
  have hb : z ∈ (B.bundle.S.chart b).source := (B.bundle.S.core_cover z).choose_spec.1
  rw [ptVal_change B RW hg ξ b a z hb hz, B.e_trans b a z hb hz]

lemma vecAt_add (hg : g.Good) (ξ η : Wsp) (z : (fibCurve g p).N) :
    vecAt B RW hg (ξ + η) z = vecAt B RW hg ξ z + vecAt B RW hg η z := by
  obtain ⟨a, ha, _⟩ := B.bundle.S.core_cover z
  rw [vecAt_eq B RW hg (ξ + η) a z ha, vecAt_eq B RW hg ξ a z ha, vecAt_eq B RW hg η a z ha,
    ptVal_add B RW hg ξ η a z ha, map_add]

lemma vecAt_smul (hg : g.Good) (c : ℝ) (ξ : Wsp) (z : (fibCurve g p).N) :
    vecAt B RW hg (c • ξ) z = c • vecAt B RW hg ξ z := by
  obtain ⟨a, ha, _⟩ := B.bundle.S.core_cover z
  rw [vecAt_eq B RW hg (c • ξ) a z ha, vecAt_eq B RW hg ξ a z ha,
    ptVal_smul B RW hg c ξ a z ha, _root_.map_smul]

lemma vecAt_continuous (hg : g.Good) (z : (fibCurve g p).N) :
    Continuous (fun ξ : Wsp => vecAt B RW hg ξ z) := by
  obtain ⟨a, ha, _⟩ := B.bundle.S.core_cover z
  obtain ⟨K, _, hK⟩ := ptVal_bound B RW hg a z ha
  let eCLM : (Fin (Module.finrank ℝ I.V) → ℝ) →L[ℝ] I.V := (B.e a z).toContinuousLinearMap
  let L : Wsp →ₗ[ℝ] I.V :=
    { toFun := fun ξ => vecAt B RW hg ξ z
      map_add' := fun ξ η => vecAt_add B RW hg ξ η z
      map_smul' := fun c ξ => vecAt_smul B RW hg c ξ z }
  have hbd : ∀ ξ : Wsp, ‖L ξ‖ ≤ (‖eCLM‖ * K) * ‖ξ‖ := fun ξ => by
    show ‖vecAt B RW hg ξ z‖ ≤ _
    rw [vecAt_eq B RW hg ξ a z ha, mul_assoc]
    exact (eCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hK ξ) (norm_nonneg _))
  exact (L.mkContinuous (‖eCLM‖ * K) hbd).continuous

/-- On every chart core, `y ↦ ptVal ... ((chart a).symm y)` is continuous and agrees a.e.
with `RW.sec ξ a`. -/
lemma ptVal_continuousOn_and_ae_core (hg : g.Good) (ξ : Wsp) (a : B.A) :
    ContinuousOn (fun y => ptVal B RW hg ξ a ((B.bundle.S.chart a).symm y)) (B.bundle.S.core a) ∧
    RW.sec ξ a =ᵐ[volume.restrict (B.bundle.S.core a)]
      fun y => ptVal B RW hg ξ a ((B.bundle.S.chart a).symm y) := by
  set U := B.bundle.S.core a with hUdef
  have hU : IsOpen U := B.bundle.S.isOpen_core a
  have hUc : U ⊆ (B.bundle.S.chart a).target :=
    subset_closure.trans (B.bundle.S.relCompact_core a).2
  have hsob := (RW.mem ξ).2 a
  have hrep : ∀ i : Fin (Module.finrank ℝ I.V), ∃ G : PlaneCoord → ℝ,
      ContDiffOn ℝ ((0 : ℕ) : ℕ) G U ∧ (fun y => RW.sec ξ a y i) =ᵐ[volume.restrict U] G :=
    fun i => ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.localChartAnalysis.2.2.2.2
      U hU g.D.k 0 2 sobolev_exp_two (standing_pointwise hg) _ (hsob i)
  choose G hGc hGae using hrep
  let F : PlaneCoord → Fin (Module.finrank ℝ I.V) → ℝ := fun y i => G i y
  have hFc : ContinuousOn F U := continuousOn_pi.2 fun i => (hGc i).continuousOn
  have hFae : RW.sec ξ a =ᵐ[volume.restrict U] F := by
    filter_upwards [eventually_all.2 hGae] with y hy
    exact funext hy
  have hFeq : EqOn (fun y => ptVal B RW hg ξ a ((B.bundle.S.chart a).symm y)) F U := by
    intro y hy
    have hz : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart a).source :=
      (B.bundle.S.chart a).map_target (hUc hy)
    have hch : B.bundle.S.chart a ((B.bundle.S.chart a).symm y) = y :=
      (B.bundle.S.chart a).right_inv (hUc hy)
    have hpv : IsPointValue B.bundle.S (RW.sec ξ) a ((B.bundle.S.chart a).symm y) (F y) :=
      ⟨hz, F, U, hU, by rwa [hch], hUc, hFc, hFae, by rw [hch]⟩
    exact ptVal_eq_of_isPointValue B RW hg ξ a _ hpv
  refine ⟨hFc.congr hFeq, hFae.trans ?_⟩
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  exact Eventually.of_forall fun y hy => (hFeq hy).symm

end PointExtraction

section NodalDescent

variable {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
variable {Wsp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp]
variable (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
variable (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
variable (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))

/-- The continuous nodal subspace is closed in `Wsp`. -/
lemma isClosed_continuousNodalSubspace :
    IsClosed (continuousNodalSubspace B.pNode evP evM evQ B.TSub : Set Wsp) := by
  have heq : (continuousNodalSubspace B.pNode evP evM evQ B.TSub : Set Wsp) =
      (⋂ i : Fin (fibCurve g p).numNodes,
        {ξ : Wsp | Matrix.mulVec (B.pNode i).glue (evP i ξ) = evM i ξ}) ∩
      (⋂ j : Fin g.D.S.stab.ℓ, {ξ : Wsp | evQ j ξ ∈ B.TSub j}) := by
    ext ξ
    simp [SetLike.mem_coe, mem_continuousNodalSubspace]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_)
  · have h1 : Continuous (fun ξ : Wsp => Matrix.mulVec (B.pNode i).glue (evP i ξ)) :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (B.pNode i).glue)).continuous.comp
        (evP i).continuous
    exact isClosed_eq h1 (evM i).continuous
  · exact (Submodule.closed_of_finiteDimensional (B.TSub j)).preimage (evQ j).continuous

/-- For a section in the nodal subspace, `vecAt` descends along `(fibCurve g p).ν`. -/
lemma vecAt_descends (hg : g.Good)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    {ξ : Wsp} (hξ : ξ ∈ continuousNodalSubspace B.pNode evP evM evQ B.TSub)
    {z₁ z₂ : (fibCurve g p).N} (hν : (fibCurve g p).ν z₁ = (fibCurve g p).ν z₂) :
    vecAt B RW hg ξ z₁ = vecAt B RW hg ξ z₂ := by
  by_cases h12 : z₁ = z₂
  · subst h12; rfl
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := B.pNode_cover z₁ z₂ h12 hν
  · have hpv : ptVal B RW hg ξ (B.pNode i).plusChart (B.pNode i).plus = evP i ξ :=
      ptVal_eq_of_isPointValue B RW hg ξ _ _ (hevP i ξ)
    have hmv : ptVal B RW hg ξ (B.pNode i).minusChart (B.pNode i).minus = evM i ξ :=
      ptVal_eq_of_isPointValue B RW hg ξ _ _ (hevM i ξ)
    have hmatch : Matrix.mulVec (B.pNode i).glue (evP i ξ) = evM i ξ :=
      ((mem_continuousNodalSubspace B.pNode evP evM evQ B.TSub ξ).1 hξ).1 i
    rw [vecAt_eq B RW hg ξ (B.pNode i).plusChart (B.pNode i).plus (B.pNode i).mem_plus,
      vecAt_eq B RW hg ξ (B.pNode i).minusChart (B.pNode i).minus (B.pNode i).mem_minus,
      hpv, hmv, ← hmatch, B.pNode_glue i (evP i ξ)]
  · have hpv : ptVal B RW hg ξ (B.pNode i).plusChart (B.pNode i).plus = evP i ξ :=
      ptVal_eq_of_isPointValue B RW hg ξ _ _ (hevP i ξ)
    have hmv : ptVal B RW hg ξ (B.pNode i).minusChart (B.pNode i).minus = evM i ξ :=
      ptVal_eq_of_isPointValue B RW hg ξ _ _ (hevM i ξ)
    have hmatch : Matrix.mulVec (B.pNode i).glue (evP i ξ) = evM i ξ :=
      ((mem_continuousNodalSubspace B.pNode evP evM evQ B.TSub ξ).1 hξ).1 i
    rw [vecAt_eq B RW hg ξ (B.pNode i).minusChart (B.pNode i).minus (B.pNode i).mem_minus,
      vecAt_eq B RW hg ξ (B.pNode i).plusChart (B.pNode i).plus (B.pNode i).mem_plus,
      hpv, hmv, ← hmatch, B.pNode_glue i (evP i ξ)]

/-- Chosen preimage in `(fibCurve g p).N` of a point `q : g.D.C p`. -/
def pickN (q : g.D.C p) : (fibCurve g p).N :=
  ((fibCurve g p).ν_surjective ((g.D.S.P.realise (g.D.base p)).symm q)).choose

lemma pickN_spec (q : g.D.C p) :
    g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν (pickN (g := g) (p := p) q)) = q := by
  unfold pickN
  rw [((fibCurve g p).ν_surjective ((g.D.S.P.realise (g.D.base p)).symm q)).choose_spec,
    Homeomorph.apply_symm_apply]

/-- Linear extraction of a `g.Field p` from an element of the continuous nodal subspace. -/
def fieldOf (hg : g.Good) :
    ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub) →ₗ[ℝ] g.Field p where
  toFun ξ q := vecAt B RW hg ξ.val (pickN q)
  map_add' ξ η := funext fun q => vecAt_add B RW hg ξ.val η.val (pickN q)
  map_smul' c ξ := funext fun q => vecAt_smul B RW hg c ξ.val (pickN q)

lemma fieldOf_apply (hg : g.Good)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) (z : (fibCurve g p).N) :
    fieldOf B RW evP evM evQ hg ξ (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z)) =
      vecAt B RW hg ξ.val z := by
  refine vecAt_descends B RW evP evM evQ hg hevP hevM ξ.2 ?_
  exact (g.D.S.P.realise (g.D.base p)).injective (pickN_spec _)

lemma fieldOf_realizes (hg : g.Good)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) :
    FieldRealizes B RW ξ.val (fieldOf B RW evP evM evQ hg ξ) := by
  intro a z hz
  rw [fieldOf_apply B RW evP evM evQ hg hevP hevM ξ z, vecAt_eq B RW hg ξ.val a z hz,
    ContinuousLinearEquiv.symm_apply_apply]
  exact isPointValue_ptVal B RW hg ξ.val a z hz

lemma fieldOf_tip (hg : g.Good)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (hevQ : ∀ j, IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt (evQ j).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) (j : Fin g.D.S.stab.ℓ) :
    fieldOf B RW evP evM evQ hg ξ (g.tip p j) ∈ g.D.S.stab.D.tangent (g.u p (g.tip p j)) := by
  have hval : fieldOf B RW evP evM evQ hg ξ (g.tip p j) =
      B.e (B.qMark j).chart (B.qMark j).pt (evQ j ξ.val) := by
    rw [← B.qMark_ν j, fieldOf_apply B RW evP evM evQ hg hevP hevM ξ (B.qMark j).pt,
      vecAt_eq B RW hg ξ.val (B.qMark j).chart (B.qMark j).pt (B.qMark j).mem,
      ptVal_eq_of_isPointValue B RW hg ξ.val _ _ (hevQ j ξ.val)]
    rfl
  rw [hval]
  exact (B.TSub_eq j (evQ j ξ.val)).1
    (((mem_continuousNodalSubspace B.pNode evP evM evQ B.TSub ξ.val).1 ξ.2).2 j)

lemma fieldOf_continuous_eval (hg : g.Good) (q : g.D.C p) :
    Continuous (fun ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub) =>
      fieldOf B RW evP evM evQ hg ξ q) :=
  (vecAt_continuous B RW hg (pickN q)).comp continuous_subtype_val

end NodalDescent

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source
