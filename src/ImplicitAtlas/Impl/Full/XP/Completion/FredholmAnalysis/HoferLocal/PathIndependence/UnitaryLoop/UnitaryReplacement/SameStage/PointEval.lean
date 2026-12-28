import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Pointwise

/-!
# Continuous point evaluation on `FloerSourceModel`

For any `FloerSourceModel x W` (with `x.raw.k ≥ 6`) and any point `y : PlaneCoord`:

1. Appending a patch `P` around `y` to `m.choice` and applying `FloerSectionAnalysis` gives a
   uniform bound `chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ) ≤ C * ‖w‖`.
2. `LocalChart.Representative.representativeEmbedding` produces the unique continuous
   representative of `P.expr ξ` on `P.region`, and `FloerEndMap.Topo.embed` bounds its value at `y`
   by `C' * ‖w‖`, defining a bounded linear evaluation map `pointEval m y : W →L[ℝ] x.raw.target.E`.
3. `pointEval m` separates nonzero elements of `W` and intertwines continuous fibre transports
   `ξ ↦ (fun z => σ z (ξ z))` via `pointEval m y w' = σ y (pointEval m y w)`.
4. On any finite-dimensional subspace `K ⊆ Aux n × W`, finitely many point evaluations separate
   elements of `K` with vanishing `Aux n` component.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ENNReal ContDiff

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

section PatchBound

variable {x : FloerOperatorDatum} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Append one extra patch `P` to a `FloerNormChoice`. -/
def addPatchChoice (c : FloerNormChoice x.raw) (P : FloerPatch x.raw) : FloerNormChoice x.raw where
  cut := c.cut
  zero_le_cut := c.zero_le_cut
  tube := c.tube
  inTube := c.inTube
  m := c.m + 1
  patch := Fin.snoc c.patch P
  covers := by
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (c.covers hy)
    refine Set.mem_iUnion.mpr ⟨j.castSucc, ?_⟩
    simpa only [Fin.snoc_castSucc] using hj

/-- On any `FloerPatch`, the local `W^{k,2}` patch norm of any representative of `w : W` is
bounded by a constant times `‖w‖`. -/
theorem sourceModel_patch_norm_bound (m : FloerSourceModel x W) (P : FloerPatch x.raw) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : W) (ξ : FloerAlong x.raw), m.rel w ξ →
      chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ) ≤ C * ‖w‖ := by
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  let c' := addPatchChoice m.choice P
  obtain ⟨W', _, _, _, m', hm'⟩ := hsec.2.1 x c'
  obtain ⟨e, he, _⟩ := hsec.2.2.2.1 x W W' m m'
  refine ⟨‖e.toContinuousLinearMap‖, norm_nonneg _, fun w ξ hξ => ?_⟩
  have hrel' : m'.rel (e w) ξ := he w ξ hξ
  have hnorm' : ‖e w‖ = m'.choice.sourceNorm ξ := m'.isRealization.norm_rep (e w) ξ hrel'
  have hle_sum : chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ) ≤
      ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region x.raw.k 2 ((c'.patch j).expr ξ) := by
    have hlast : c'.patch (Fin.last m.choice.m) = P := by simp [c', addPatchChoice]
    calc chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ)
        = chartSobolevNormVec (c'.patch (Fin.last m.choice.m)).region x.raw.k 2
            ((c'.patch (Fin.last m.choice.m)).expr ξ) := by rw [hlast]
      _ ≤ ∑ j : Fin c'.m, chartSobolevNormVec (c'.patch j).region x.raw.k 2 ((c'.patch j).expr ξ) :=
          Finset.single_le_sum
            (f := fun j => chartSobolevNormVec (c'.patch j).region x.raw.k 2 ((c'.patch j).expr ξ))
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (Finset.mem_univ _)
  have htail_nonneg : 0 ≤ ∑ b : Bool, floerTailNorm x.raw.k x.raw.δ c'.cut
      (x.raw.tubeExpr b (c'.tube b) ξ) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hle_c' : chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ) ≤ c'.sourceNorm ξ := by
    unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    linarith
  calc chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ)
      ≤ c'.sourceNorm ξ := hle_c'
    _ = m'.choice.sourceNorm ξ := by rw [hm']
    _ = ‖e w‖ := hnorm'.symm
    _ ≤ ‖e.toContinuousLinearMap‖ * ‖w‖ := e.toContinuousLinearMap.le_opNorm w

private theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem pt_cond (k : ℕ) (hk : 4 ≤ k) : ChartSobolevPointwiseCondition k 0 (2 : ℝ≥0∞) := by
  unfold ChartSobolevPointwiseCondition
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  rw [h2]
  push_cast
  linarith

private theorem continuousOn_eq_of_ae_eq_restrict {U : Set PlaneCoord} (hU : IsOpen U)
    {f g : PlaneCoord → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : EqOn f g U := by
  intro y hy
  by_contra hne
  have hopen : IsOpen {z ∈ U | f z ≠ g z} := by
    have h1 : ContinuousOn (fun z => f z - g z) U := hf.sub hg
    have h2 : IsOpen (U ∩ {z | f z - g z ≠ 0}) :=
      h1.isOpen_inter_preimage hU isOpen_ne
    convert h2 using 1
    ext z
    simp [sub_ne_zero]
  have hpos : 0 < volume {z ∈ U | f z ≠ g z} :=
    hopen.measure_pos volume ⟨y, hy, hne⟩
  have hzero : volume {z ∈ U | f z ≠ g z} = 0 := by
    have hsub : {z ∈ U | f z ≠ g z} ⊆ U ∩ {z | ¬ f z = g z} := fun z hz => hz
    have hmeas : volume.restrict U {z | ¬ f z = g z} = 0 := hae
    rw [Measure.restrict_apply' hU.measurableSet] at hmeas
    have : {z ∈ U | f z ≠ g z} = {z | ¬ f z = g z} ∩ U := by ext z; simp [and_comm]
    rw [this]
    exact hmeas
  exact hpos.ne' hzero

/-- Every `w : W` has a unique continuous representative in `P.region` for `P.expr`. -/
theorem exists_continuous_patch_rep (m : FloerSourceModel x W) (P : FloerPatch x.raw) (w : W) :
    ∃ g : PlaneCoord → Fin P.dim → ℝ, ContinuousOn g P.region ∧
      ∀ ξ : FloerAlong x.raw, m.rel w ξ → P.expr ξ =ᵐ[volume.restrict P.region] g := by
  obtain ⟨ξ₀, hξ₀⟩ := m.isRealization.exists_rep w
  have hsob : IsChartSobolevVec P.region x.raw.k 2 (P.expr ξ₀) :=
    (m.isRealization.rep_mem w ξ₀ hξ₀).2.1 P
  have hk4 : 4 ≤ x.raw.k := le_trans (by norm_num) x.raw.small.1
  have hrep : ∀ i : Fin P.dim, ∃ F : PlaneCoord → ℝ, ContinuousOn F P.region ∧
      (fun z => P.expr ξ₀ z i) =ᵐ[volume.restrict P.region] F := by
    intro i
    obtain ⟨F, hFc, hFae⟩ := representativeEmbedding P.region P.isOpen_region x.raw.k 0 2
      two_exp (pt_cond x.raw.k hk4) (fun z => P.expr ξ₀ z i) (hsob i)
    exact ⟨F, by exact_mod_cast contDiffOn_zero.mp hFc, hFae⟩
  choose F hFc hFae using hrep
  refine ⟨fun z i => F i z, continuousOn_pi.mpr hFc, fun ξ hξ => ?_⟩
  have hae : AEEqOnPlane ξ ξ₀ := sourceModel_rel_ae_eq m hξ hξ₀
  have hae_P : ∀ᵐ z ∂(volume.restrict P.region), P.expr ξ z = P.expr ξ₀ z := by
    filter_upwards [ae_restrict_of_ae hae] with z hz
    simp only [FloerPatch.expr, hz]
  filter_upwards [hae_P, ae_all_iff.mpr hFae] with z hz hF
  funext i
  rw [hz, hF i]

/-- Value in `Fin P.dim → ℝ` of `w : W` at `y ∈ P.region`. -/
def patchPointEvalFun (m : FloerSourceModel x W) (P : FloerPatch x.raw) (y : PlaneCoord)
    (w : W) : Fin P.dim → ℝ :=
  Classical.choose (exists_continuous_patch_rep m P w) y

theorem patchPointEvalFun_eq (m : FloerSourceModel x W) (P : FloerPatch x.raw)
    {y : PlaneCoord} (hy : y ∈ P.region) {w : W} {ξ : FloerAlong x.raw} (hξ : m.rel w ξ)
    {g : PlaneCoord → Fin P.dim → ℝ} (hg : ContinuousOn g P.region)
    (hae : P.expr ξ =ᵐ[volume.restrict P.region] g) :
    patchPointEvalFun m P y w = g y := by
  have hspec := Classical.choose_spec (exists_continuous_patch_rep m P w)
  funext i
  have h1 : ContinuousOn (fun z => Classical.choose (exists_continuous_patch_rep m P w) z i)
      P.region := (continuous_apply i).comp_continuousOn hspec.1
  have h2 : ContinuousOn (fun z => g z i) P.region := (continuous_apply i).comp_continuousOn hg
  have hae' : (fun z => Classical.choose (exists_continuous_patch_rep m P w) z i) =ᵐ[volume.restrict P.region]
      fun z => g z i := by
    filter_upwards [hspec.2 ξ hξ, hae] with z h1z h2z
    rw [← h1z, h2z]
  exact continuousOn_eq_of_ae_eq_restrict P.isOpen_region h1 h2 hae' hy

/-- Bounded linear patch point evaluation `W →L[ℝ] (Fin P.dim → ℝ)` at `y ∈ P.region`. -/
def patchPointEval (m : FloerSourceModel x W) (P : FloerPatch x.raw) (y : PlaneCoord)
    (hy : y ∈ P.region) : W →L[ℝ] (Fin P.dim → ℝ) := by
  let lin : W →ₗ[ℝ] (Fin P.dim → ℝ) :=
    { toFun := patchPointEvalFun m P y
      map_add' := fun w₁ w₂ => by
        obtain ⟨ξ₁, hξ₁⟩ := m.isRealization.exists_rep w₁
        obtain ⟨ξ₂, hξ₂⟩ := m.isRealization.exists_rep w₂
        have h1 := Classical.choose_spec (exists_continuous_patch_rep m P w₁)
        have h2 := Classical.choose_spec (exists_continuous_patch_rep m P w₂)
        have hadd : m.rel (w₁ + w₂) (ξ₁ + ξ₂) := m.isRealization.rel_add w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
        have hae : P.expr (ξ₁ + ξ₂) =ᵐ[volume.restrict P.region]
            fun z => Classical.choose (exists_continuous_patch_rep m P w₁) z +
              Classical.choose (exists_continuous_patch_rep m P w₂) z := by
          filter_upwards [h1.2 ξ₁ hξ₁, h2.2 ξ₂ hξ₂] with z hz1 hz2
          show P.frame (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
            (extChartAt x.raw.target.I P.base) (x.raw.liftMap z) (ξ₁ z + ξ₂ z)) = _
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) hz1 hz2
        exact patchPointEvalFun_eq m P hy hadd (h1.1.add h2.1) hae
      map_smul' := fun r w => by
        obtain ⟨ξ, hξ⟩ := m.isRealization.exists_rep w
        have h1 := Classical.choose_spec (exists_continuous_patch_rep m P w)
        have hsmul : m.rel (r • w) (r • ξ) := m.isRealization.rel_smul r w ξ hξ
        have hae : P.expr (r • ξ) =ᵐ[volume.restrict P.region]
            fun z => r • Classical.choose (exists_continuous_patch_rep m P w) z := by
          filter_upwards [h1.2 ξ hξ] with z hz
          show P.frame (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
            (extChartAt x.raw.target.I P.base) (x.raw.liftMap z) (r • ξ z)) = _
          rw [_root_.map_smul, _root_.map_smul]
          exact congrArg (r • ·) hz
        exact patchPointEvalFun_eq m P hy hsmul (continuousOn_const.smul h1.1) hae }
  have hbound : ∃ C : ℝ, ∀ w : W, ‖lin w‖ ≤ C * ‖w‖ := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 P.isOpen_region y hy
    have hrel : IsChartRelCompact (ball y (r / 2)) P.region := by
      refine ⟨?_, ?_⟩
      · rw [closure_ball y (half_pos hr).ne']
        exact isCompact_closedBall y (r / 2)
      · rw [closure_ball y (half_pos hr).ne']
        exact (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hk4 : 4 ≤ x.raw.k := le_trans (by norm_num) x.raw.small.1
    obtain ⟨Ce, hCe, hemb⟩ := Topo.embed P.isOpen_region isOpen_ball hrel hk4
    obtain ⟨Cp, hCp, hpbound⟩ := sourceModel_patch_norm_bound m P
    refine ⟨Ce * Cp, fun w => ?_⟩
    obtain ⟨ξ, hξ⟩ := m.isRealization.exists_rep w
    have hspec := Classical.choose_spec (exists_continuous_patch_rep m P w)
    have hsob : IsChartSobolevVec P.region x.raw.k 2 (P.expr ξ) :=
      (m.isRealization.rep_mem w ξ hξ).2.1 P
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCe.le hCp) (norm_nonneg w))]
    intro i
    set g := fun z => Classical.choose (exists_continuous_patch_rep m P w) z i
    have hgc : ContinuousOn g P.region := (continuous_apply i).comp_continuousOn hspec.1
    have haei : (fun z => P.expr ξ z i) =ᵐ[volume.restrict P.region] g :=
      (hspec.2 ξ hξ).mono fun z hz => congrFun hz i
    have hni_le : chartSobolevNorm P.region x.raw.k 2 (fun z => P.expr ξ z i) ≤
        chartSobolevNormVec P.region x.raw.k 2 (P.expr ξ) :=
      Finset.single_le_sum
        (f := fun j => chartSobolevNorm P.region x.raw.k 2 (fun z => P.expr ξ z j))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have hne_top : chartSobolevENorm P.region x.raw.k 2 (fun z => P.expr ξ z i) ≠ ⊤ :=
      (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
        x.raw.k 2 two_exp _ _ EventuallyEq.rfl (hsob i)).2.1
    have hen : chartSobolevENorm P.region x.raw.k 2 g ≤ ENNReal.ofReal (Cp * ‖w‖) := by
      rw [← Topo.enorm_congr haei, ← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal (hni_le.trans (hpbound w ξ hξ))
    have hpt := hemb g hgc (Cp * ‖w‖) (mul_nonneg hCp (norm_nonneg w)) hen y (mem_ball_self (half_pos hr))
    rw [Real.norm_eq_abs, mul_assoc]
    exact hpt
  exact lin.mkContinuous (Classical.choose hbound) (Classical.choose_spec hbound)

theorem patchPointEval_apply (m : FloerSourceModel x W) (P : FloerPatch x.raw) (y : PlaneCoord)
    (hy : y ∈ P.region) (w : W) :
    patchPointEval m P y hy w = patchPointEvalFun m P y w := rfl

/-- Build a canonical `FloerPatch` centered at `y : PlaneCoord`. -/
def canonicalPatch (x : FloerOperatorDatum) (y : PlaneCoord) :
    { P : FloerPatch x.raw // y ∈ P.region } := by
  haveI := x.raw.target.σ.finite
  haveI : T2Space x.raw.target.E := t2Space_of_normed
  haveI := x.raw.target.σ.manifold
  let b := x.raw.liftMap y
  have hcont : Continuous x.raw.liftMap := Tube.outward_cont x.raw.map true
  have hopen : IsOpen {z : PlaneCoord | x.raw.liftMap z ∈ (extChartAt x.raw.target.I b).source} :=
    (isOpen_extChartAt_source b).preimage hcont
  let r : ℝ := Classical.choose (Metric.isOpen_iff.1 hopen y (mem_extChartAt_source b))
  have hrspec := Classical.choose_spec (Metric.isOpen_iff.1 hopen y (mem_extChartAt_source b))
  have hr : 0 < r := hrspec.1
  have hsub : ball y r ⊆ {z | x.raw.liftMap z ∈ (extChartAt x.raw.target.I b).source} := hrspec.2
  let d := Module.finrank ℝ x.raw.target.E
  let fr : x.raw.target.E ≃L[ℝ] (Fin d → ℝ) := finEquivCLE
  refine ⟨⟨b, d, fr, ball y (r / 2), isOpen_ball, ?_, ?_⟩, mem_ball_self (half_pos hr)⟩
  · rw [closure_ball y (half_pos hr).ne']
    exact isCompact_closedBall y (r / 2)
  · intro z hz
    rw [closure_ball y (half_pos hr).ne'] at hz
    exact hsub (closedBall_subset_ball (half_lt_self hr) hz)

/-- Geometric point evaluation `pointEval m y : W →L[ℝ] x.raw.target.E`. -/
def pointEval (m : FloerSourceModel x W) (y : PlaneCoord) : W →L[ℝ] x.raw.target.E :=
  let P := (canonicalPatch x y).1
  let hy := (canonicalPatch x y).2
  let da : x.raw.target.E →L[ℝ] x.raw.target.E :=
    mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
      (extChartAt x.raw.target.I P.base (x.raw.liftMap y))
  (da.comp P.frame.symm.toContinuousLinearMap).comp (patchPointEval m P y hy)

/-- `pointEval m y w` agrees with the continuous representative of `w` in ANY patch containing `y`. -/
theorem pointEval_in_patch (m : FloerSourceModel x W) (P : FloerPatch x.raw)
    {y : PlaneCoord} (hy : y ∈ P.region) (w : W) :
    P.frame (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) (extChartAt x.raw.target.I P.base)
      (x.raw.liftMap y) (pointEval m y w)) = patchPointEval m P y hy w := by
  haveI := x.raw.target.σ.manifold
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  let Q := (canonicalPatch x y).1
  let hyQ := (canonicalPatch x y).2
  obtain ⟨ξ, hξ⟩ := m.isRealization.exists_rep w
  have hP := Classical.choose_spec (exists_continuous_patch_rep m P w)
  have hQ := Classical.choose_spec (exists_continuous_patch_rep m Q w)
  let gP := Classical.choose (exists_continuous_patch_rep m P w)
  let gQ := Classical.choose (exists_continuous_patch_rep m Q w)
  let U : Set PlaneCoord := P.region ∩ Q.region
  have hUo : IsOpen U := P.isOpen_region.inter Q.isOpen_region
  have hyU : y ∈ U := ⟨hy, hyQ⟩
  -- Chart transition `floerFibreCoord Q.base P.base (u z) (u z) id` is continuous on `U`
  let tr : PlaneCoord → (x.raw.target.E →L[ℝ] x.raw.target.E) := fun z =>
    floerFibreCoord Q.base P.base (x.raw.liftMap z) (x.raw.liftMap z)
      (ContinuousLinearMap.id ℝ x.raw.target.E)
  have htr_cont : ContinuousOn tr U := by
    have hcont_u : Continuous x.raw.liftMap := Tube.outward_cont x.raw.map true
    let φ : x.raw.target.E → x.raw.target.E :=
      extChartAt x.raw.target.I P.base ∘ (extChartAt x.raw.target.I Q.base).symm
    let D : Set x.raw.target.E := (extChartAt x.raw.target.I Q.base).target ∩
      (extChartAt x.raw.target.I Q.base).symm ⁻¹' (extChartAt x.raw.target.I P.base).source
    have hDo : IsOpen D :=
      (continuousOn_extChartAt_symm (I := x.raw.target.I) Q.base).isOpen_inter_preimage
        (isOpen_extChartAt_target Q.base) (isOpen_extChartAt_source P.base)
    have hφ_smooth : ContDiffOn ℝ (∞ : WithTop ℕ∞) φ D := by
      have hc1 : ContMDiffOn x.raw.target.I 𝓘(ℝ, x.raw.target.E) (∞ : WithTop ℕ∞)
          (extChartAt x.raw.target.I P.base) (extChartAt x.raw.target.I P.base).source := by
        rw [extChartAt_source]; exact contMDiffOn_extChartAt
      have hc2 : ContMDiffOn 𝓘(ℝ, x.raw.target.E) x.raw.target.I (∞ : WithTop ℕ∞)
          (extChartAt x.raw.target.I Q.base).symm D :=
        (contMDiffOn_extChartAt_symm (I := x.raw.target.I) (x := Q.base)).mono inter_subset_left
      exact contMDiffOn_iff_contDiffOn.mp (hc1.comp hc2 (fun z hz => hz.2))
    have hderiv_cont : ContinuousOn (fderiv ℝ φ) D :=
      ((hφ_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).fderiv_of_isOpen hDo
        (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have huQ : ContinuousOn (fun z => extChartAt x.raw.target.I Q.base (x.raw.liftMap z)) U :=
      (continuousOn_extChartAt Q.base).comp hcont_u.continuousOn
        (fun z hz => Q.inPatch (subset_closure hz.2))
    have hmaps : MapsTo (fun z => extChartAt x.raw.target.I Q.base (x.raw.liftMap z)) U D := by
      intro z hz
      have hzQ : x.raw.liftMap z ∈ (extChartAt x.raw.target.I Q.base).source :=
        Q.inPatch (subset_closure hz.2)
      have hzP : x.raw.liftMap z ∈ (extChartAt x.raw.target.I P.base).source :=
        P.inPatch (subset_closure hz.1)
      refine ⟨(extChartAt x.raw.target.I Q.base).map_source hzQ, ?_⟩
      change (extChartAt x.raw.target.I Q.base).symm (extChartAt x.raw.target.I Q.base (x.raw.liftMap z)) ∈
        (extChartAt x.raw.target.I P.base).source
      rwa [(extChartAt x.raw.target.I Q.base).left_inv hzQ]
    refine (hderiv_cont.comp huQ hmaps).congr fun z hz => ?_
    have hzQ : x.raw.liftMap z ∈ (extChartAt x.raw.target.I Q.base).source :=
      Q.inPatch (subset_closure hz.2)
    have hzP : x.raw.liftMap z ∈ (extChartAt x.raw.target.I P.base).source :=
      P.inPatch (subset_closure hz.1)
    have hzQ' : extChartAt x.raw.target.I Q.base (x.raw.liftMap z) ∈
        (extChartAt x.raw.target.I Q.base).target :=
      (extChartAt x.raw.target.I Q.base).map_source hzQ
    have h1 : MDifferentiableAt x.raw.target.I 𝓘(ℝ, x.raw.target.E)
        (extChartAt x.raw.target.I P.base) (x.raw.liftMap z) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source x.raw.target.I P.base])
    have h2 : MDifferentiableAt 𝓘(ℝ, x.raw.target.E) x.raw.target.I
        (extChartAt x.raw.target.I Q.base).symm
        (extChartAt x.raw.target.I Q.base (x.raw.liftMap z)) :=
      ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) Q.base).mdifferentiableOn
        (WithTop.coe_le_coe.mpr le_top) _ hzQ').mdifferentiableAt
        ((isOpen_extChartAt_target Q.base).mem_nhds hzQ')
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, x.raw.target.E)) (I' := x.raw.target.I)
      (I'' := 𝓘(ℝ, x.raw.target.E)) (extChartAt x.raw.target.I Q.base (x.raw.liftMap z))
      (by rwa [(extChartAt x.raw.target.I Q.base).left_inv hzQ]) h2
    rw [(extChartAt x.raw.target.I Q.base).left_inv hzQ, mfderiv_eq_fderiv] at hcomp
    unfold tr floerFibreCoord
    dsimp only
    rw [ContinuousLinearMap.id_comp, ← hcomp]
    rfl
  -- On `U`, `P.expr ξ z = P.frame (tr z (Q.frame.symm (Q.expr ξ z)))` everywhere
  have hpt_eq : ∀ z ∈ U, P.expr ξ z = P.frame (tr z (Q.frame.symm (Q.expr ξ z))) := by
    intro z hz
    have hzQ : x.raw.liftMap z ∈ (extChartAt x.raw.target.I Q.base).source :=
      Q.inPatch (subset_closure hz.2)
    unfold FloerPatch.expr tr floerFibreCoord
    dsimp only
    rw [Q.frame.symm_apply_apply, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply]
    have hid : (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I Q.base).symm
        (extChartAt x.raw.target.I Q.base (x.raw.liftMap z)))
        ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) (extChartAt x.raw.target.I Q.base)
          (x.raw.liftMap z)) (ξ z)) = ξ z :=
      DFunLike.congr_fun
        (mfderiv_extChartAt_symm_comp' (T := x.raw.target) Q.base (x.raw.liftMap z) hzQ) (ξ z)
    exact (congrArg (fun v => P.frame ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
      (extChartAt x.raw.target.I P.base) (x.raw.liftMap z)) v)) hid).symm
  -- Compare continuous functions `gP` and `z ↦ P.frame (tr z (Q.frame.symm (gQ z)))` on `U`
  let hRHS : PlaneCoord → Fin P.dim → ℝ := fun z => P.frame (tr z (Q.frame.symm (gQ z)))
  have hRHS_cont : ContinuousOn hRHS U :=
    P.frame.continuous.comp_continuousOn
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := x.raw.target.E) (F := x.raw.target.E)
        ).continuous.comp_continuousOn
        (htr_cont.prod (Q.frame.symm.continuous.comp_continuousOn (hQ.1.mono inter_subset_right))))
  have hae_U : gP =ᵐ[volume.restrict U] hRHS := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : U ⊆ P.region) (hP.2 ξ hξ)
    have h2 := ae_restrict_of_ae_restrict_of_subset (inter_subset_right : U ⊆ Q.region) (hQ.2 ξ hξ)
    filter_upwards [ae_restrict_mem hUo.measurableSet, h1, h2] with z hzU h1z h2z
    dsimp only [gP, hRHS, gQ]
    rw [← h1z, hpt_eq z hzU, h2z]
  have heq_y : gP y = hRHS y := by
    funext i
    exact continuousOn_eq_of_ae_eq_restrict hUo
      ((continuous_apply i).comp_continuousOn (hP.1.mono inter_subset_left))
      ((continuous_apply i).comp_continuousOn hRHS_cont)
      (hae_U.mono fun z hz => congrFun hz i) hyU
  rw [patchPointEval_apply]
  change P.frame ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) (extChartAt x.raw.target.I P.base)
      (x.raw.liftMap y))
    ((mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I Q.base).symm
      (extChartAt x.raw.target.I Q.base (x.raw.liftMap y))) (Q.frame.symm (patchPointEval m Q y hyQ w)))) = gP y
  rw [patchPointEval_apply]
  exact heq_y.symm

/-- Point evaluation separates nonzero elements of `W`. -/
theorem pointEval_separates (m : FloerSourceModel x W) {w : W}
    (hw : ∀ y : PlaneCoord, pointEval m y w = 0) : w = 0 := by
  obtain ⟨ξ, hξ⟩ := m.isRealization.exists_rep w
  have hae_zero : ∀ᵐ y : PlaneCoord, ξ y = 0 := by
    -- Cover `PlaneCoord` by countably many balls `ball q r` contained in patches
    have hloc : ∀ y : PlaneCoord, ∃ U : Set PlaneCoord, IsOpen U ∧ y ∈ U ∧
        ∀ᵐ z ∂(volume.restrict U), ξ z = 0 := by
      intro y
      let P := (canonicalPatch x y).1
      let hy := (canonicalPatch x y).2
      refine ⟨P.region, P.isOpen_region, hy, ?_⟩
      have hspec := Classical.choose_spec (exists_continuous_patch_rep m P w)
      have hg0 : ∀ z ∈ P.region, Classical.choose (exists_continuous_patch_rep m P w) z = 0 := by
        intro z hz
        have h1 := pointEval_in_patch m P hz w
        rw [hw z, map_zero, map_zero, patchPointEval_apply] at h1
        exact h1.symm
      filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet, hspec.2 ξ hξ] with z hz hze
      have hz0 : P.expr ξ z = 0 := hze.trans (hg0 z hz)
      have hzsrc : x.raw.liftMap z ∈ (extChartAt x.raw.target.I P.base).source :=
        P.inPatch (subset_closure hz)
      have h2 := congrArg P.frame.symm hz0
      rw [map_zero] at h2
      unfold FloerPatch.expr at h2
      rw [P.frame.symm_apply_apply] at h2
      have h3 := congrArg (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I
        (extChartAt x.raw.target.I P.base).symm
        (extChartAt x.raw.target.I P.base (x.raw.liftMap z))) h2
      rw [map_zero] at h3
      have hid := DFunLike.congr_fun
        (mfderiv_extChartAt_symm_comp' (T := x.raw.target) P.base (x.raw.liftMap z) hzsrc) (ξ z)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hid.symm.trans h3
    choose U hUo hyU hUae using hloc
    have hnull_ball : ∀ N : ℕ, volume (closedBall (0 : PlaneCoord) N ∩ {z | ξ z ≠ 0}) = 0 := by
      intro N
      obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : PlaneCoord) N).elim_finite_subcover U hUo
        (fun z _ => Set.mem_iUnion.mpr ⟨z, hyU z⟩)
      have hsub : closedBall (0 : PlaneCoord) N ∩ {z | ξ z ≠ 0} ⊆ ⋃ y ∈ s, (U y ∩ {z | ξ z ≠ 0}) := by
        rintro z ⟨hzB, hz0⟩
        obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hs hzB)
        exact Set.mem_iUnion₂.mpr ⟨y, hy, hzy, hz0⟩
      refine measure_mono_null hsub (measure_biUnion_null_iff s.countable_toSet |>.mpr fun y _ => ?_)
      have h := hUae y
      rw [ae_iff, Measure.restrict_apply' (hUo y).measurableSet] at h
      simpa only [Set.inter_comm] using h
    have hnull : volume {z : PlaneCoord | ξ z ≠ 0} = 0 := by
      have hsub : {z : PlaneCoord | ξ z ≠ 0} ⊆ ⋃ N : ℕ, (closedBall (0 : PlaneCoord) N ∩ {z | ξ z ≠ 0}) := by
        intro z hz
        obtain ⟨N, hN⟩ := exists_nat_ge (dist z 0)
        exact Set.mem_iUnion.mpr ⟨N, mem_closedBall.mpr hN, hz⟩
      exact measure_mono_null hsub (measure_iUnion_null hnull_ball)
    exact ae_iff.mpr hnull
  have hnorm : ‖w‖ = 0 := by
    rw [m.isRealization.norm_rep w ξ hξ]
    exact alongNorm_eq_zero hae_zero
  exact norm_eq_zero.mp hnorm

/-- Point evaluation intertwines continuous fibre transports. -/
theorem pointEval_fibreTransport (m : FloerSourceModel x W) (y : PlaneCoord)
    (σ : PlaneCoord → (x.raw.target.E →L[ℝ] x.raw.target.E))
    (hσ : ∀ x₀ : x.raw.target.M, ContinuousOn
      (fun z : PlaneCoord => floerFibreCoord x₀ x₀ (x.raw.liftMap z) (x.raw.liftMap z) (σ z))
      {z | x.raw.liftMap z ∈ (extChartAt x.raw.target.I x₀).source})
    {w w' : W} {ξ : FloerAlong x.raw}
    (hξ : m.rel w ξ) (hξ' : m.rel w' (fun z => σ z (ξ z))) :
    pointEval m y w' = σ y (pointEval m y w) := by
  let P := (canonicalPatch x y).1
  let hy := (canonicalPatch x y).2
  have hP := Classical.choose_spec (exists_continuous_patch_rep m P w)
  let g := Classical.choose (exists_continuous_patch_rep m P w)
  let M : PlaneCoord → (x.raw.target.E →L[ℝ] x.raw.target.E) := fun z =>
    floerFibreCoord P.base P.base (x.raw.liftMap z) (x.raw.liftMap z) (σ z)
  have hM_cont : ContinuousOn M P.region :=
    (hσ P.base).mono fun z hz => P.inPatch (subset_closure hz)
  let g' : PlaneCoord → Fin P.dim → ℝ := fun z => P.frame (M z (P.frame.symm (g z)))
  have hg'_cont : ContinuousOn g' P.region :=
    P.frame.continuous.comp_continuousOn
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := x.raw.target.E) (F := x.raw.target.E)
        ).continuous.comp_continuousOn
        (hM_cont.prod (P.frame.symm.continuous.comp_continuousOn hP.1)))
  have hae' : P.expr (fun z => σ z (ξ z)) =ᵐ[volume.restrict P.region] g' := by
    filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet, hP.2 ξ hξ] with z hz hze
    have hzsrc : x.raw.liftMap z ∈ (extChartAt x.raw.target.I P.base).source :=
      P.inPatch (subset_closure hz)
    show P.frame (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
      (extChartAt x.raw.target.I P.base) (x.raw.liftMap z) (σ z (ξ z))) =
      P.frame (M z (P.frame.symm (Classical.choose (exists_continuous_patch_rep m P w) z)))
    rw [← hze]
    unfold FloerPatch.expr M floerFibreCoord
    dsimp only
    rw [P.frame.symm_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hid : (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
        (extChartAt x.raw.target.I P.base (x.raw.liftMap z)))
        ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) (extChartAt x.raw.target.I P.base)
          (x.raw.liftMap z)) (ξ z)) = ξ z :=
      DFunLike.congr_fun
        (mfderiv_extChartAt_symm_comp' (T := x.raw.target) P.base (x.raw.liftMap z) hzsrc) (ξ z)
    exact (congrArg (fun v => P.frame ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E)
      (extChartAt x.raw.target.I P.base) (x.raw.liftMap z)) (σ z v))) hid).symm
  have hev' : patchPointEval m P y hy w' = g' y := by
    rw [patchPointEval_apply]
    exact patchPointEvalFun_eq m P hy hξ' hg'_cont hae'
  -- Unfold `pointEval`
  have hysrc : x.raw.liftMap y ∈ (extChartAt x.raw.target.I P.base).source :=
    P.inPatch (subset_closure hy)
  change (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
      (extChartAt x.raw.target.I P.base (x.raw.liftMap y)))
    (P.frame.symm (patchPointEval m P y hy w')) = _
  rw [hev']
  dsimp only [g', M, floerFibreCoord]
  rw [P.frame.symm_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hid : (mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
      (extChartAt x.raw.target.I P.base (x.raw.liftMap y)))
      ((mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) (extChartAt x.raw.target.I P.base)
        (x.raw.liftMap y))
        (σ y ((mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
          (extChartAt x.raw.target.I P.base (x.raw.liftMap y))) (P.frame.symm (g y))))) =
      σ y ((mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
        (extChartAt x.raw.target.I P.base (x.raw.liftMap y))) (P.frame.symm (g y))) :=
    DFunLike.congr_fun
      (mfderiv_extChartAt_symm_comp' (T := x.raw.target) P.base (x.raw.liftMap y) hysrc)
      (σ y ((mfderiv 𝓘(ℝ, x.raw.target.E) x.raw.target.I (extChartAt x.raw.target.I P.base).symm
        (extChartAt x.raw.target.I P.base (x.raw.liftMap y))) (P.frame.symm (g y))))
  exact hid

/-- Convenience wrapper for `pointEval_fibreTransport` applied to a map `A : W → W`. -/
theorem pointEval_intertwine (m : FloerSourceModel x W) (y : PlaneCoord)
    (A : W → W) (σ : PlaneCoord → (x.raw.target.E →L[ℝ] x.raw.target.E))
    (hA : ∀ w ξ, m.rel w ξ → m.rel (A w) (fun z => σ z (ξ z)))
    (hσ : ∀ x₀ : x.raw.target.M, ContinuousOn
      (fun z : PlaneCoord => floerFibreCoord x₀ x₀ (x.raw.liftMap z) (x.raw.liftMap z) (σ z))
      {z | x.raw.liftMap z ∈ (extChartAt x.raw.target.I x₀).source})
    (w : W) :
    pointEval m y (A w) = σ y (pointEval m y w) := by
  obtain ⟨ξ, hξ⟩ := m.isRealization.exists_rep w
  exact pointEval_fibreTransport m y σ hσ hξ (hA w ξ hξ)

/-- Finite separating probe on any finite-dimensional subspace `K ⊆ Aux n × W`. -/
theorem exists_separating_pointEval (m : FloerSourceModel x W) {n : ℕ}
    (K : Submodule ℝ (Aux n × W)) [FiniteDimensional ℝ K] :
    ∃ (N : ℕ) (pts : Fin N → PlaneCoord) (coords : Fin N → (x.raw.target.E →L[ℝ] ℝ)),
      ∀ z ∈ K, z.1 = 0 →
        (∀ j : Fin N, coords j (pointEval m (pts j) z.2) = 0) → z = 0 := by
  classical
  haveI := x.raw.target.σ.finite
  haveI : T2Space x.raw.target.E := t2Space_of_normed
  haveI : NoZeroSMulDivisors ℝ (Aux n × W) :=
    ⟨fun {r v} h => by
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have := congrArg (r⁻¹ • ·) h
        simpa [inv_smul_smul₀ hr] using this⟩
  suffices ∀ (d : ℕ) (S : Submodule ℝ (Aux n × W)) [FiniteDimensional ℝ S],
      Module.finrank ℝ S ≤ d →
      ∃ (N : ℕ) (pts : Fin N → PlaneCoord) (coords : Fin N → (x.raw.target.E →L[ℝ] ℝ)),
        ∀ z ∈ S, z.1 = 0 →
          (∀ j : Fin N, coords j (pointEval m (pts j) z.2) = 0) → z = 0 from
    this (Module.finrank ℝ K) K le_rfl
  intro d
  induction d with
  | zero =>
    intro S _ hS
    refine ⟨0, Fin.elim0, Fin.elim0, fun z hz _ _ => ?_⟩
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    rw [hbot] at hz
    exact hz
  | succ d ih =>
    intro S _ hS
    rcases Classical.em (∀ z ∈ S, z.1 = 0 → z = 0) with hall | hall
    · exact ⟨0, Fin.elim0, Fin.elim0, fun z hz h1 _ => hall z hz h1⟩
    · obtain ⟨z₀, hz₀⟩ := not_forall.mp hall
      obtain ⟨hz₀S, hz₀'⟩ := _root_.not_imp.mp hz₀
      obtain ⟨hz₀1, hz₀ne⟩ := _root_.not_imp.mp hz₀'
      have hw₀ne : z₀.2 ≠ 0 := fun h => hz₀ne (Prod.ext hz₀1 h)
      obtain ⟨y₀, hy₀⟩ : ∃ y : PlaneCoord, pointEval m y z₀.2 ≠ 0 :=
        not_forall.mp fun h => hw₀ne (pointEval_separates m h)
      obtain ⟨φ₀, hφ₀⟩ : ∃ φ : x.raw.target.E →L[ℝ] ℝ, φ (pointEval m y₀ z₀.2) ≠ 0 := by
        let e : x.raw.target.E ≃L[ℝ] (Fin (Module.finrank ℝ x.raw.target.E) → ℝ) := finEquivCLE
        have hne : e (pointEval m y₀ z₀.2) ≠ 0 := fun h0 =>
          hy₀ (e.injective (h0.trans (map_zero e).symm))
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        exact ⟨(ContinuousLinearMap.proj i).comp e.toContinuousLinearMap, hi⟩
      let f₀ : (Aux n × W) →ₗ[ℝ] ℝ := (φ₀.comp (pointEval m y₀)).toLinearMap.comp
        (LinearMap.snd ℝ (Aux n) W)
      let S' : Submodule ℝ (Aux n × W) := S ⊓ LinearMap.ker f₀
      haveI : FiniteDimensional ℝ S' :=
        FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left : S' ≤ S))
          (Submodule.inclusion_injective _)
      have hS'_lt : Module.finrank ℝ S' < Module.finrank ℝ S := by
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq => ?_)
        have hz₀_mem : z₀ ∈ S' := heq.symm ▸ hz₀S
        exact hφ₀ hz₀_mem.2
      have hS'_le : Module.finrank ℝ S' ≤ d := Nat.lt_succ_iff.mp (hS'_lt.trans_le hS)
      obtain ⟨N, pts, coords, hN⟩ := ih S' hS'_le
      refine ⟨N + 1, Fin.cons y₀ pts, Fin.cons φ₀ coords, fun z hz h1 h2 => ?_⟩
      have hzS' : z ∈ S' := ⟨hz, h2 0⟩
      exact hN z hzS' h1 fun j => h2 j.succ

end PatchBound

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
end
