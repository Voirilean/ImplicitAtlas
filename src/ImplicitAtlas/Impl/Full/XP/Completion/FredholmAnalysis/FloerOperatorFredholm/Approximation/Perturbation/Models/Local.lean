import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerDerivativeTransport
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Chart
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

/-!
# Local Sobolev preservation under complex-linear pullback transport

For a smooth complex-linear transport `τ` near the diagonal and a weighted cylinder map `U`
pointwise in `τ.dom`, both `τ.along U` and its inverse preserve local `W^{m,2}` regularity
(`4 ≤ m ≤ k`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
  (leftCLM rightCLM leftCLM_append rightCLM_append sobolev_append continuousOn_append)
open scoped Manifold ContDiff Topology ENNReal

/-- Inverse transport of a section along `U` back to a section along `u`. -/
def invAlong {x : FloerOperatorDatum} (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (ζ : FloerAlong { x.raw with map := U }) : FloerAlong x.raw :=
  fun y => τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)
    (ζ y : TangentSpace x.raw.target.I (U.outward true y))

/-- Inverse transport of a form with values in `U^*TM` back to `u^*TM`. -/
def invForms {x : FloerOperatorDatum} (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (θ : FloerForms { x.raw with map := U }) : FloerForms x.raw :=
  fun y => (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y)).comp
    (θ y : PlaneCoord →L[ℝ] TangentSpace x.raw.target.I (U.outward true y))

private theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

/-- Local `W^{m,2}` around every point of the compact closure of an open set implies `W^{m,2}` on
the open set. -/
theorem isChartSobolev_of_compact_local {O : Set PlaneCoord} (hOo : IsOpen O)
    (hOc : IsCompact (closure O)) {m : ℕ} {f : PlaneCoord → ℝ}
    (hloc : ∀ z ∈ closure O, ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧ IsChartSobolev V m 2 f) :
    IsChartSobolev O m 2 f := by
  choose V hVo hzV hVS using fun z : closure O => hloc z.1 z.2
  classical
  obtain ⟨F, hFcov⟩ := hOc.elim_finite_subcover (fun z : closure O => V z) hVo fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  have hOcov : O ⊆ ⋃ z ∈ F, O ∩ V z := by
    intro y hy
    obtain ⟨z, hzF, hyV⟩ := mem_iUnion₂.1 (hFcov (subset_closure hy))
    exact mem_iUnion₂.2 ⟨z, hzF, hy, hyV⟩
  choose J hJ using fun z : closure O => hVS z
  have hex : ∀ ab : ℕ × ℕ, ∃ g : PlaneCoord → ℝ,
      ab ∈ chartMultiIndices m → chartWeakDerivMulti O ab f g := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices m
    · obtain ⟨g, hg⟩ := word_of_local hOo f (chartDirectionWord ab) fun y hy => by
        obtain ⟨z, _, hyO, hyV⟩ := mem_iUnion₂.1 (hOcov hy)
        exact ⟨O ∩ V z, hOo.inter (hVo z), ⟨hyO, hyV⟩, inter_subset_left, J z ab,
          FloerEndMap.Tube.word_restrict (hOo.inter (hVo z)) (hVo z) inter_subset_right _ _ _ (hJ z ab hab).1⟩
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hab⟩
  choose G hG using hex
  refine ⟨G, fun ab hab => ⟨hG ab hab, ?_⟩⟩
  have hae : ∀ z ∈ F, G ab =ᵐ[volume.restrict (O ∩ V z)] J z ab := by
    intro z _
    have h1 := FloerEndMap.Tube.word_restrict (hOo.inter (hVo z)) hOo inter_subset_left _ _ _ (hG ab hab)
    have h2 := FloerEndMap.Tube.word_restrict (hOo.inter (hVo z)) (hVo z) inter_subset_right _ _ _ (hJ z ab hab).1
    exact word_unique (hOo.inter (hVo z)) _ _ _ _ h1 h2
  refine memL2_of_sq ?_ ?_
  · have hOcov' : O ⊆ ⋃ z : F, O ∩ V z.1 := by
      intro y hy
      obtain ⟨z, hzF, hyO, hyV⟩ := mem_iUnion₂.1 (hOcov hy)
      exact mem_iUnion.2 ⟨⟨z, hzF⟩, hyO, hyV⟩
    refine AEStronglyMeasurable.mono_set hOcov' ?_
    refine aestronglyMeasurable_iUnion_iff.2 fun z => ?_
    exact ((hJ z.1 ab hab).2.1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).congr
      (hae z.1 z.2).symm
  · refine lt_of_le_of_lt (lintegral_mono_set hOcov) ?_
    have hfin : ∀ S : Finset (closure O), S ⊆ F →
        ∫⁻ y in ⋃ z ∈ S, O ∩ V z, ENNReal.ofReal ((G ab y) ^ 2) < ⊤ := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert z S hz ih =>
        intro hSF
        rw [Finset.set_biUnion_insert]
        refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · have heq : ∫⁻ y in O ∩ V z, ENNReal.ofReal ((G ab y) ^ 2) =
              ∫⁻ y in O ∩ V z, ENNReal.ofReal ((J z ab y) ^ 2) := by
            refine lintegral_congr_ae ?_
            filter_upwards [hae z (hSF (Finset.mem_insert_self z S))] with y hy
            rw [hy]
          rw [heq]
          exact lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (sq_finite (hJ z ab hab).2)
        · exact ih (fun w hw => hSF (Finset.mem_insert_of_mem hw))
    exact hfin F Subset.rfl

private theorem ball_sobolev_of_matrix
    {x : FloerOperatorDatum}
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {u₁ u₂ : FloerCylinderMap x.raw.target x.raw.p x.raw.q}
    (hu₁ : u₁.weighted x.raw.k x.raw.δ) (hu₂ : u₂.weighted x.raw.k x.raw.δ)
    {a b : x.raw.target.M} {da db : ℕ}
    (fa : x.raw.target.E ≃L[ℝ] (Fin da → ℝ))
    (fb : x.raw.target.E ≃L[ℝ] (Fin db → ℝ))
    {D : Set (ℝ × x.raw.target.E × x.raw.target.E)} (hDo : IsOpen D)
    {M : ℝ × x.raw.target.E × x.raw.target.E → (x.raw.target.E →L[ℝ] x.raw.target.E)}
    (hMs : ContDiffOn ℝ ∞ M D)
    {z : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (h1in : ∀ y ∈ closedBall z r, u₁.outward true y ∈ (extChartAt x.raw.target.I a).source)
    (h2in : ∀ y ∈ closedBall z r, u₂.outward true y ∈ (extChartAt x.raw.target.I b).source)
    (hDmem : ∀ y ∈ closedBall z r,
      (y 1, extChartAt x.raw.target.I a (u₁.outward true y),
        extChartAt x.raw.target.I b (u₂.outward true y)) ∈ D)
    {g : PlaneCoord → Fin da → ℝ}
    (hg : ∀ i, IsChartSobolev (ball z r) m 2 (fun y => g y i)) :
    ∀ j : Fin db, IsChartSobolev (ball z (r / 2)) m 2 (fun y =>
      fb (M (y 1, extChartAt x.raw.target.I a (u₁.outward true y),
        extChartAt x.raw.target.I b (u₂.outward true y)) (fa.symm (g y))) j) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  have hindex : chartMultiIndices m ⊆ chartMultiIndices x.raw.k := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  have hcl : closure (ball z r) ⊆ closedBall z r := closure_ball_subset_closedBall
  have hcomp : IsCompact (closure (ball z r)) :=
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure hcl
  have h1S : ∀ i, IsChartSobolev (ball z r) m 2
      (fun y => fa (extChartAt x.raw.target.I a (u₁.outward true y)) i) := by
    intro i
    obtain ⟨G, hG⟩ := hu₁.1 a (ball z r) isOpen_ball hcomp (fun y hy => h1in y (hcl hy)) da fa i
    exact ⟨G, fun ab hab => hG ab (hindex hab)⟩
  have h2S : ∀ i, IsChartSobolev (ball z r) m 2
      (fun y => fb (extChartAt x.raw.target.I b (u₂.outward true y)) i) := by
    intro i
    obtain ⟨G, hG⟩ := hu₂.1 b (ball z r) isOpen_ball hcomp (fun y hy => h2in y (hcl hy)) db fb i
    exact ⟨G, fun ab hab => hG ab (hindex hab)⟩
  have hy1S : IsChartSobolev (ball z r) m 2 (fun y : PlaneCoord => y 1) :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.isChartSobolev_of_smoothOn
      isOpen_ball isOpen_univ hcomp subset_closure (subset_univ _)
      (fun n => (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn) _
  let f : PlaneCoord → Fin (1 + (da + db)) → ℝ := fun y =>
    Fin.append (fun _ : Fin 1 => y 1)
      (Fin.append (fa (extChartAt x.raw.target.I a (u₁.outward true y)))
        (fb (extChartAt x.raw.target.I b (u₂.outward true y))))
  have hfS : ∀ i, IsChartSobolev (ball z r) m 2 (fun y => f y i) :=
    sobolev_append (fun _ => hy1S) (sobolev_append h1S h2S)
  have h1c : ContinuousOn (fun y => fa (extChartAt x.raw.target.I a (u₁.outward true y)))
      (closedBall z r) :=
    fa.continuous.comp_continuousOn
      ((continuousOn_extChartAt a).comp (outward_cont u₁ true).continuousOn h1in)
  have h2c : ContinuousOn (fun y => fb (extChartAt x.raw.target.I b (u₂.outward true y)))
      (closedBall z r) :=
    fb.continuous.comp_continuousOn
      ((continuousOn_extChartAt b).comp (outward_cont u₂ true).continuousOn h2in)
  have hfc : ContinuousOn f (closedBall z r) :=
    continuousOn_append
      (continuousOn_pi.2 fun _ =>
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn)
      (continuousOn_append h1c h2c)
  let unpack : ℝ × (Fin (1 + (da + db)) → ℝ) → ℝ × x.raw.target.E × x.raw.target.E :=
    fun q => (leftCLM 1 (da + db) q.2 0,
      fa.symm (leftCLM da db (rightCLM 1 (da + db) q.2)),
      fb.symm (rightCLM da db (rightCLM 1 (da + db) q.2)))
  have hunpack : ContDiff ℝ ∞ unpack :=
    ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp ((leftCLM 1 (da + db)).contDiff.comp contDiff_snd)).prod
      ((fa.symm.toContinuousLinearMap.contDiff.comp
        ((leftCLM da db).contDiff.comp ((rightCLM 1 (da + db)).contDiff.comp contDiff_snd))).prod
      (fb.symm.toContinuousLinearMap.contDiff.comp
        ((rightCLM da db).contDiff.comp ((rightCLM 1 (da + db)).contDiff.comp contDiff_snd))))
  let W : Set (ℝ × (Fin (1 + (da + db)) → ℝ)) := unpack ⁻¹' D
  have hWo : IsOpen W := hDo.preimage hunpack.continuous
  let K : Set (ℝ × (Fin (1 + (da + db)) → ℝ)) := (fun y => (y 0, f y)) '' closedBall z r
  have hKc : IsCompact K :=
    (isCompact_closedBall z r).image_of_continuousOn (cont0.continuousOn.prod hfc)
  have hunpack_f : ∀ y : PlaneCoord,
      unpack (y 0, f y) = (y 1, extChartAt x.raw.target.I a (u₁.outward true y),
        extChartAt x.raw.target.I b (u₂.outward true y)) := by
    intro y
    simp only [unpack, f, leftCLM_append, rightCLM_append,
      ContinuousLinearEquiv.symm_apply_apply]
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    change unpack (y 0, f y) ∈ D
    rw [hunpack_f]
    exact hDmem y hy
  let postL : (x.raw.target.E →L[ℝ] x.raw.target.E) →L[ℝ] ((Fin da → ℝ) →L[ℝ] (Fin db → ℝ)) :=
    ((ContinuousLinearMap.compL ℝ (Fin da → ℝ) x.raw.target.E (Fin db → ℝ)).flip
      fa.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.compL ℝ x.raw.target.E x.raw.target.E (Fin db → ℝ)
        fb.toContinuousLinearMap)
  let Φ : ℝ × (Fin (1 + (da + db)) → ℝ) → (Fin da → ℝ) →L[ℝ] (Fin db → ℝ) :=
    fun q => postL (M (unpack q))
  have hΦs : ContDiffOn ℝ ∞ Φ W :=
    postL.contDiff.comp_contDiffOn (hMs.comp hunpack.contDiffOn fun _ h => h)
  let Rn : ℝ≥0∞ := ∑ i, chartSobolevENorm (ball z r) m 2 (fun y => f y i)
  have hRtop : Rn ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun i _ => lt_top_iff_ne_top.2 ?_).ne
    exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z r) isOpen_ball m 2
      two_exp _ _ EventuallyEq.rfl (hfS i)).2.1
  have hrel : IsChartRelCompact (ball z (r / 2)) (ball z r) :=
    ⟨(isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨_, -, hmul⟩ := Multiplier.linearMultiplier (1 + (da + db)) da db m hm
    (ball z r) (ball z (r / 2)) isOpen_ball isOpen_ball hrel W K hWo hKc hKW Φ hΦs Rn hRtop
  have hres := (hmul f g (hfc.mono ball_subset_closedBall)
    (fun y hy => ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl hg).1
  intro j
  have heq : (fun y => Φ (y 0, f y) (g y) j) =
      fun y => fb (M (y 1, extChartAt x.raw.target.I a (u₁.outward true y),
        extChartAt x.raw.target.I b (u₂.outward true y)) (fa.symm (g y))) j := by
    funext y
    simp only [Φ, postL, hunpack_f, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    rfl
  rw [← heq]
  exact hres j

/-- Forward transport `τ.along U` preserves local `W^{m,2}` regularity (`4 ≤ m ≤ k`). -/
theorem localSobolev_along {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {ξ : FloerAlong x.raw} (hξ : x.raw.IsLocalSobolev m ξ) :
    ({ x.raw with map := U } : FloerCylinderInput).IsLocalSobolev m (τ.along U ξ) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  intro P₀ j
  refine isChartSobolev_of_compact_local P₀.isOpen_region P₀.isCompact_closure fun z hz => ?_
  set a : x.raw.target.M := x.raw.liftMap z with ha
  set b : x.raw.target.M := P₀.base with hb
  set da : ℕ := Module.finrank ℝ x.raw.target.E
  let fa : x.raw.target.E ≃L[ℝ] (Fin da → ℝ) :=
    (Module.finBasis ℝ x.raw.target.E).equivFun.toContinuousLinearEquiv
  have hSo : IsOpen {y : PlaneCoord | x.raw.liftMap y ∈ (extChartAt x.raw.target.I a).source ∧
      U.outward true y ∈ (extChartAt x.raw.target.I b).source} :=
    ((isOpen_extChartAt_source a).preimage (outward_cont x.raw.map true)).inter
      ((isOpen_extChartAt_source b).preimage (outward_cont U true))
  have hzS : z ∈ {y : PlaneCoord | x.raw.liftMap y ∈ (extChartAt x.raw.target.I a).source ∧
      U.outward true y ∈ (extChartAt x.raw.target.I b).source} :=
    ⟨mem_extChartAt_source a, P₀.inPatch hz⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hSo z hzS
  have hclos : closedBall z (r / 2) ⊆
      {y : PlaneCoord | x.raw.liftMap y ∈ (extChartAt x.raw.target.I a).source ∧
        U.outward true y ∈ (extChartAt x.raw.target.I b).source} :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hcl : closure (ball z (r / 2)) ⊆ closedBall z (r / 2) := closure_ball_subset_closedBall
  let Pa : FloerPatch x.raw :=
    { base := a
      dim := da
      frame := fa
      region := ball z (r / 2)
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure hcl
      inPatch := fun y hy => (hclos (hcl hy)).1 }
  let D : Set (ℝ × x.raw.target.E × x.raw.target.E) :=
    {q | q.2.1 ∈ (x.raw.localChart a).target ∧ q.2.2 ∈ (x.raw.localChart b).target ∧
      ((x.raw.localChart a).symm q.2.1, (x.raw.localChart b).symm q.2.2) ∈ τ.dom}
  have hDo : IsOpen D := by
    have h1 : IsOpen {q : ℝ × x.raw.target.E × x.raw.target.E |
        q.2.1 ∈ (x.raw.localChart a).target ∧ q.2.2 ∈ (x.raw.localChart b).target} :=
      ((isOpen_extChartAt_target a).preimage (continuous_fst.comp continuous_snd)).inter
        ((isOpen_extChartAt_target b).preimage (continuous_snd.comp continuous_snd))
    have hcont : ContinuousOn (fun q : ℝ × x.raw.target.E × x.raw.target.E =>
        ((x.raw.localChart a).symm q.2.1, (x.raw.localChart b).symm q.2.2))
        {q | q.2.1 ∈ (x.raw.localChart a).target ∧ q.2.2 ∈ (x.raw.localChart b).target} :=
      ((continuousOn_extChartAt_symm a).comp
        (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.1).prod
      ((continuousOn_extChartAt_symm b).comp
        (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2)
    have hDeq : D = {q | q.2.1 ∈ (x.raw.localChart a).target ∧ q.2.2 ∈ (x.raw.localChart b).target} ∩
        (fun q : ℝ × x.raw.target.E × x.raw.target.E =>
          ((x.raw.localChart a).symm q.2.1, (x.raw.localChart b).symm q.2.2)) ⁻¹' τ.dom := by
      ext q; simp [D, and_assoc]
    rw [hDeq]
    exact hcont.isOpen_inter_preimage h1 τ.isOpen_dom
  let M : ℝ × x.raw.target.E × x.raw.target.E → (x.raw.target.E →L[ℝ] x.raw.target.E) :=
    fun q => (x.raw.toCoords b ((x.raw.localChart b).symm q.2.2)).comp
      ((τ.map q.1 ((x.raw.localChart a).symm q.2.1) ((x.raw.localChart b).symm q.2.2)).comp
        (x.raw.fromCoords a q.2.1))
  have hDmem : ∀ y ∈ closedBall z (r / 2),
      (y 1, extChartAt x.raw.target.I a (x.raw.map.outward true y),
        extChartAt x.raw.target.I b (U.outward true y)) ∈ D := by
    intro y hy
    have h1 := (hclos hy).1
    have h2 := (hclos hy).2
    refine ⟨(extChartAt x.raw.target.I a).map_source h1,
      (extChartAt x.raw.target.I b).map_source h2, ?_⟩
    show ((extChartAt x.raw.target.I a).symm (extChartAt x.raw.target.I a (x.raw.liftMap y)),
      (extChartAt x.raw.target.I b).symm (extChartAt x.raw.target.I b (U.outward true y))) ∈ τ.dom
    rw [(extChartAt x.raw.target.I a).left_inv h1, (extChartAt x.raw.target.I b).left_inv h2]
    exact hdom y
  have hball := ball_sobolev_of_matrix hm hmk x.weighted hU fa P₀.frame hDo (τ.smooth_map a b)
    (by linarith : 0 < r / 2) (fun y hy => (hclos hy).1) (fun y hy => (hclos hy).2) hDmem
    (hξ Pa) j
  refine ⟨ball z (r / 2 / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
  have hae : (fun y => P₀.frame (M (y 1, extChartAt x.raw.target.I a (x.raw.map.outward true y),
      extChartAt x.raw.target.I b (U.outward true y)) (fa.symm (Pa.expr ξ y))) j)
      =ᵐ[volume.restrict (ball z (r / 2 / 2))]
      fun y => P₀.expr (τ.along U ξ) y j := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyc : y ∈ closedBall z (r / 2) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy
    have h1 := (hclos hyc).1
    have h2 := (hclos hyc).2
    have hfa : fa.symm (Pa.expr ξ y) = x.raw.toCoords a (x.raw.liftMap y) (ξ y) :=
      fa.symm_apply_apply _
    have hft : x.raw.fromCoords a (extChartAt x.raw.target.I a (x.raw.liftMap y))
        (x.raw.toCoords a (x.raw.liftMap y) (ξ y)) = ξ y :=
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.fromCoords_toCoords
        x.raw a (x.raw.liftMap y) h1 (ξ y)
    have hleft1 : (x.raw.localChart a).symm (extChartAt x.raw.target.I a (x.raw.liftMap y)) =
        x.raw.liftMap y := (extChartAt x.raw.target.I a).left_inv h1
    have hleft2 : (x.raw.localChart b).symm (extChartAt x.raw.target.I b (U.outward true y)) =
        U.outward true y := (extChartAt x.raw.target.I b).left_inv h2
    change P₀.frame (x.raw.toCoords b
      ((x.raw.localChart b).symm (extChartAt x.raw.target.I b (U.outward true y)))
      (τ.map (y 1)
        ((x.raw.localChart a).symm (extChartAt x.raw.target.I a (x.raw.liftMap y)))
        ((x.raw.localChart b).symm (extChartAt x.raw.target.I b (U.outward true y)))
        (x.raw.fromCoords a (extChartAt x.raw.target.I a (x.raw.liftMap y))
          (fa.symm (Pa.expr ξ y))))) j =
      P₀.frame (x.raw.toCoords b (U.outward true y)
        (τ.map (y 1) (x.raw.liftMap y) (U.outward true y) (ξ y))) j
    rw [hfa, hft, hleft1, hleft2]
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2 / 2))
    isOpen_ball m 2 two_exp _ _ hae hball).1

/-- Inverse transport `invAlong τ U` preserves local `W^{m,2}` regularity (`4 ≤ m ≤ k`). -/
theorem localSobolev_invAlong {x : FloerOperatorDatum}
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
    (hU : U.weighted x.raw.k x.raw.δ)
    (hdom : ∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {ζ : FloerAlong { x.raw with map := U }}
    (hζ : ({ x.raw with map := U } : FloerCylinderInput).IsLocalSobolev m ζ) :
    x.raw.IsLocalSobolev m (invAlong τ U ζ) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  intro P j
  refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z hz => ?_
  set a : x.raw.target.M := P.base with ha
  set b : x.raw.target.M := U.outward true z with hb
  set db : ℕ := Module.finrank ℝ x.raw.target.E
  let fb : x.raw.target.E ≃L[ℝ] (Fin db → ℝ) :=
    (Module.finBasis ℝ x.raw.target.E).equivFun.toContinuousLinearEquiv
  have hSo : IsOpen {y : PlaneCoord | x.raw.liftMap y ∈ (extChartAt x.raw.target.I a).source ∧
      U.outward true y ∈ (extChartAt x.raw.target.I b).source} :=
    ((isOpen_extChartAt_source a).preimage (outward_cont x.raw.map true)).inter
      ((isOpen_extChartAt_source b).preimage (outward_cont U true))
  have hzS : z ∈ {y : PlaneCoord | x.raw.liftMap y ∈ (extChartAt x.raw.target.I a).source ∧
      U.outward true y ∈ (extChartAt x.raw.target.I b).source} :=
    ⟨P.inPatch hz, mem_extChartAt_source b⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hSo z hzS
  have hclos : closedBall z (r / 2) ⊆
      {y : PlaneCoord | x.raw.liftMap y ∈ (extChartAt x.raw.target.I a).source ∧
        U.outward true y ∈ (extChartAt x.raw.target.I b).source} :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hcl : closure (ball z (r / 2)) ⊆ closedBall z (r / 2) := closure_ball_subset_closedBall
  let Pb : FloerPatch { x.raw with map := U } :=
    { base := b
      dim := db
      frame := fb
      region := ball z (r / 2)
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure hcl
      inPatch := fun y hy => (hclos (hcl hy)).2 }
  let D : Set (ℝ × x.raw.target.E × x.raw.target.E) :=
    {q | q.2.2 ∈ (x.raw.localChart a).target ∧ q.2.1 ∈ (x.raw.localChart b).target ∧
      ((x.raw.localChart a).symm q.2.2, (x.raw.localChart b).symm q.2.1) ∈ τ.dom}
  let swap : ℝ × x.raw.target.E × x.raw.target.E → ℝ × x.raw.target.E × x.raw.target.E :=
    fun q => (q.1, q.2.2, q.2.1)
  have hswap : ContDiff ℝ ∞ swap :=
    contDiff_fst.prod ((contDiff_snd.comp contDiff_snd).prod (contDiff_fst.comp contDiff_snd))
  have hDo : IsOpen D := by
    have h1 : IsOpen {q : ℝ × x.raw.target.E × x.raw.target.E |
        q.2.2 ∈ (x.raw.localChart a).target ∧ q.2.1 ∈ (x.raw.localChart b).target} :=
      ((isOpen_extChartAt_target a).preimage (continuous_snd.comp continuous_snd)).inter
        ((isOpen_extChartAt_target b).preimage (continuous_fst.comp continuous_snd))
    have hcont : ContinuousOn (fun q : ℝ × x.raw.target.E × x.raw.target.E =>
        ((x.raw.localChart a).symm q.2.2, (x.raw.localChart b).symm q.2.1))
        {q | q.2.2 ∈ (x.raw.localChart a).target ∧ q.2.1 ∈ (x.raw.localChart b).target} :=
      ((continuousOn_extChartAt_symm a).comp
        (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.1).prod
      ((continuousOn_extChartAt_symm b).comp
        (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.2)
    have hDeq : D = {q | q.2.2 ∈ (x.raw.localChart a).target ∧ q.2.1 ∈ (x.raw.localChart b).target} ∩
        (fun q : ℝ × x.raw.target.E × x.raw.target.E =>
          ((x.raw.localChart a).symm q.2.2, (x.raw.localChart b).symm q.2.1)) ⁻¹' τ.dom := by
      ext q; simp [D, and_assoc]
    rw [hDeq]
    exact hcont.isOpen_inter_preimage h1 τ.isOpen_dom
  let M : ℝ × x.raw.target.E × x.raw.target.E → (x.raw.target.E →L[ℝ] x.raw.target.E) :=
    fun q => (x.raw.toCoords a ((x.raw.localChart a).symm q.2.2)).comp
      ((τ.inv q.1 ((x.raw.localChart a).symm q.2.2) ((x.raw.localChart b).symm q.2.1)).comp
        (x.raw.fromCoords b q.2.1))
  have hMs : ContDiffOn ℝ ∞ M D :=
    (τ.smooth_inv a b).comp hswap.contDiffOn fun _ h => h
  have hDmem : ∀ y ∈ closedBall z (r / 2),
      (y 1, extChartAt x.raw.target.I b (U.outward true y),
        extChartAt x.raw.target.I a (x.raw.map.outward true y)) ∈ D := by
    intro y hy
    have h1 := (hclos hy).1
    have h2 := (hclos hy).2
    refine ⟨(extChartAt x.raw.target.I a).map_source h1,
      (extChartAt x.raw.target.I b).map_source h2, ?_⟩
    show ((extChartAt x.raw.target.I a).symm (extChartAt x.raw.target.I a (x.raw.liftMap y)),
      (extChartAt x.raw.target.I b).symm (extChartAt x.raw.target.I b (U.outward true y))) ∈ τ.dom
    rw [(extChartAt x.raw.target.I a).left_inv h1, (extChartAt x.raw.target.I b).left_inv h2]
    exact hdom y
  have hball := ball_sobolev_of_matrix hm hmk hU x.weighted fb P.frame hDo hMs
    (by linarith : 0 < r / 2) (fun y hy => (hclos hy).2) (fun y hy => (hclos hy).1) hDmem
    (hζ Pb) j
  refine ⟨ball z (r / 2 / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
  have hae : (fun y => P.frame (M (y 1, extChartAt x.raw.target.I b (U.outward true y),
      extChartAt x.raw.target.I a (x.raw.map.outward true y)) (fb.symm (Pb.expr ζ y))) j)
      =ᵐ[volume.restrict (ball z (r / 2 / 2))]
      fun y => P.expr (invAlong τ U ζ) y j := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hyc : y ∈ closedBall z (r / 2) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy
    have h1 := (hclos hyc).1
    have h2 := (hclos hyc).2
    have hfb : fb.symm (Pb.expr ζ y) = x.raw.toCoords b (U.outward true y) (ζ y) :=
      fb.symm_apply_apply _
    have hft : x.raw.fromCoords b (extChartAt x.raw.target.I b (U.outward true y))
        (x.raw.toCoords b (U.outward true y) (ζ y)) = ζ y :=
      ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.fromCoords_toCoords
        x.raw b (U.outward true y) h2 (ζ y)
    have hleft1 : (x.raw.localChart a).symm (extChartAt x.raw.target.I a (x.raw.liftMap y)) =
        x.raw.liftMap y := (extChartAt x.raw.target.I a).left_inv h1
    have hleft2 : (x.raw.localChart b).symm (extChartAt x.raw.target.I b (U.outward true y)) =
        U.outward true y := (extChartAt x.raw.target.I b).left_inv h2
    change P.frame (x.raw.toCoords a
      ((x.raw.localChart a).symm (extChartAt x.raw.target.I a (x.raw.liftMap y)))
      (τ.inv (y 1)
        ((x.raw.localChart a).symm (extChartAt x.raw.target.I a (x.raw.liftMap y)))
        ((x.raw.localChart b).symm (extChartAt x.raw.target.I b (U.outward true y)))
        (x.raw.fromCoords b (extChartAt x.raw.target.I b (U.outward true y))
          (fb.symm (Pb.expr ζ y))))) j =
      P.frame (x.raw.toCoords a (x.raw.liftMap y)
        (τ.inv (y 1) (x.raw.liftMap y) (U.outward true y) (ζ y))) j
    rw [hfb, hft, hleft1, hleft2]
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2 / 2))
    isOpen_ball m 2 two_exp _ _ hae hball).1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models

end
