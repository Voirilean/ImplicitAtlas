import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitDomainSplit
import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.RemovableExtension
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.Chartwise

/-!
# Continuous cross-ratio cylinder-coordinate maps (`XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_CROSSRATIO`)

Pardon, arXiv:1309.2370v6, §§9.1, B.9, C.9.

Proves `ImplicitAtlas.Full.HF.TrajCompactLimitDomainSplit.TrajCompactLimitDomainCrossRatioStep`:
for each `r > 0` and auxiliary mark `j : Fin r`, we take the canonical 3-mark stabilization map
`Φ := canonicalCrossRatioPt hEU (2 + r) hn t : DM.PointedClasses 0 (2 + r) → AN.RiemannSphere`
associated to the ordered triple `t = (0, 2 + j, 1)` of marks (`x⁻`, `y_j`, `x⁺`).
Continuity of `Φ` with respect to `C.points 0 (2 + r)` follows from `Genus0DMData.atlas` and
`TrajDMUnique.Cont.Basic.proved`. On any `FloerAuxMarks T r` with `qj ∈ T.puncturedNorm pj`
presenting `L.y j`, the explicit piecewise cylinder-ratio map `g₀ (c, x)` descends to a continuous
holomorphic map `T.Curve → AN.RiemannSphere` satisfying `IsThreeMarkMap L.markedCurve.val t`,
so uniqueness of `canonicalThreeMarkMap` identifies `Φ (L.point q)` with `g₀ q` on the nose.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitDomainSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainCrossRatio.Basic

/-! ### Continuity of `canonicalCrossRatioPt` from `Genus0DMData` -/

private lemma total_sigma_eq_of_proj {n : ℕ} (P : DM.CurvePatch 0 n)
    {z : P.T} {b : P.B} (hproj : P.F.proj z = b) :
    (⟨P.obj (P.F.proj z), (P.realise (P.F.proj z)).symm ⟨z, rfl⟩⟩ :
      DM.UniversalCurve (DM.markedRelation 0 n)) =
    ⟨P.obj b, (P.realise b).symm ⟨z, hproj⟩⟩ := by
  cases hproj
  rfl

private lemma range_total_mem_of_range_base {n : ℕ} (P : DM.CurvePatch 0 n)
    (p : DM.PointedClasses 0 n)
    (hx : DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) p ∈ Set.range P.base) :
    p ∈ Set.range P.total := by
  induction p using Quotient.inductionOn with
  | h q =>
    rcases q with ⟨M, z⟩
    obtain ⟨b, hb⟩ := hx
    have hq : DM.DMcoarsePoint (DM.markedRelation 0 n) (P.obj b) =
        DM.DMcoarsePoint (DM.markedRelation 0 n) M := hb
    obtain ⟨f, hf, _hm⟩ := Quotient.exact hq
    obtain ⟨e, _he⟩ := (DM.iso_mem_iff).1 hf
    let z' : P.T := (P.realise b (e.symm.hom z)).val
    have hproj : P.F.proj z' = b := (P.realise b (e.symm.hom z)).property
    refine ⟨z', ?_⟩
    show Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation 0 n))
      ⟨P.obj (P.F.proj z'), (P.realise (P.F.proj z')).symm ⟨z', rfl⟩⟩ =
      Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation 0 n)) ⟨M, z⟩
    rw [total_sigma_eq_of_proj P hproj]
    have hpt_eq : (P.realise b).symm ⟨z', hproj⟩ = e.symm.hom z := by
      have : (⟨z', hproj⟩ : ↥(P.F.fibre b)) = P.realise b (e.symm.hom z) := rfl
      rw [this, Homeomorph.symm_apply_apply]
    rw [hpt_eq]
    exact Quotient.sound ⟨e.hom, (DM.iso_mem_iff).2 ⟨e, rfl⟩, e.hom_mark, by
      show e.hom (e.symm.hom z) = z
      exact e.hom.apply_symm_apply z⟩

private lemma continuousAt_of_open_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {π : X → Y} {g : Y → Z} (hopen : IsOpenMap π) (hcomp : Continuous (g ∘ π))
    {x₀ : X} {y₀ : Y} (hx₀ : π x₀ = y₀) : ContinuousAt g y₀ := by
  rw [ContinuousAt, tendsto_nhds]
  intro U hU hy₀
  have hV_open : IsOpen ((g ∘ π) ⁻¹' U) := hU.preimage hcomp
  have hx₀_V : x₀ ∈ (g ∘ π) ⁻¹' U := by
    simpa only [Set.mem_preimage, Function.comp_apply, hx₀] using hy₀
  refine Filter.mem_of_superset ((hopen _ hV_open).mem_nhds ⟨x₀, hx₀_V, hx₀⟩) ?_
  rintro y ⟨x, hx, rfl⟩
  exact hx

private lemma continuous_canonicalCrossRatioPt (hEU : ThreeMarkMapExistsUnique)
    (hCont : CrossRatioContinuityStep)
    (C : DM.CurveMetrics) (A : DM.CurveCharts) (hData : Genus0DMData C A)
    {r : ℕ} (hr : 0 < r) (t : MarkTriple (2 + r)) :
    letI := C.points 0 (2 + r)
    Continuous (canonicalCrossRatioPt hEU (2 + r) (by omega) t) := by
  letI := C.points 0 (2 + r)
  have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
  have hn : 3 ≤ 2 + r := by omega
  rw [continuous_iff_continuousAt]
  intro p
  set x := DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r)) p
  have hPx := (hData.atlas r hsr).2.2.2.2.2.1 x
  obtain ⟨z₀, hz₀⟩ := range_total_mem_of_range_base (A 0 (2 + r) hsr x) p hPx.1
  exact continuousAt_of_open_comp hPx.2.2.2.2.1 (hCont hEU (2 + r) hn (A 0 (2 + r) hsr x) t) hz₀

/-! ### Complex-analytic helpers on `AN.RiemannSphere` -/

private lemma contMDiff_onePoint_some :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (OnePoint.some : ℂ → AN.RiemannSphere) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  have heq : (chartAt ℂ (OnePoint.some z : AN.RiemannSphere) ∘ OnePoint.some ∘ id) = id := by
    funext w
    rw [Function.comp_apply, Function.comp_apply, id_eq, chartAt_coe, RiemannSphere.chart0_apply,
      RiemannSphere.toC_coe]
  simpa [Function.comp_assoc, extChartAt_apply] using
    (contDiffAt_id : ContDiffAt ℂ ω (id : ℂ → ℂ) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by
        change chartAt ℂ (OnePoint.some z : AN.RiemannSphere) (OnePoint.some w) = w
        rw [chartAt_coe, RiemannSphere.chart0_apply, RiemannSphere.toC_coe])

private lemma contMDiffOn_omega_of_mdifferentiableOn
    {U : Set AN.RiemannSphere} (hU : IsOpen U) {u : AN.RiemannSphere → ℂ}
    (hu : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) u U) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u U := by
  intro x hx
  have hux : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) u x := (hu x hx).mdifferentiableAt (hU.mem_nhds hx)
  refine (ContMDiffAt.contMDiffWithinAt ?_)
  rw [contMDiffAt_iff]
  refine ⟨hux.continuousAt, ?_⟩
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  set e := chartAt ℂ x
  set V : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hV_open : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hxV : e x ∈ V := ⟨e.map_source (mem_chart_source ℂ x), by
    simpa [Set.mem_preimage, e.left_inv (mem_chart_source ℂ x)] using hx⟩
  have hdiffV : DifferentiableOn ℂ (u ∘ e.symm) V := by
    intro w hw
    have he_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).mdifferentiableOn
        (by simp) w hw.1).mdifferentiableAt (e.open_target.mem_nhds hw.1)
    have hu_mdiff : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) u (e.symm w) :=
      (hu (e.symm w) hw.2).mdifferentiableAt (hU.mem_nhds hw.2)
    have hcomp : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (u ∘ e.symm) w := hu_mdiff.comp w he_mdiff
    exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt
  have han : AnalyticAt ℂ (u ∘ e.symm) (e x) := hdiffV.analyticAt (hV_open.mem_nhds hxV)
  simpa [extChartAt_apply, extChartAt_symm_apply] using han.contDiffAt

private lemma riemannSphere_mdiff_const {u : AN.RiemannSphere → ℂ}
    (hu : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) u Set.univ) :
    ∀ x : AN.RiemannSphere, u x = u OnePoint.infty := by
  have hu_at : ∀ x : AN.RiemannSphere, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) u x :=
    fun x => (hu x trivial).mdifferentiableAt Filter.univ_mem
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun x => (hu_at x).continuousAt
  have hf_diff : Differentiable ℂ (u ∘ OnePoint.some) := fun z =>
    mdifferentiableAt_iff_differentiableAt.mp
      ((hu_at (OnePoint.some z)).comp z (contMDiff_onePoint_some.mdifferentiable (by simp) z))
  have hlim : Tendsto (u ∘ OnePoint.some) (cocompact ℂ) (𝓝 (u OnePoint.infty)) := by
    have h1 := OnePoint.continuousAt_infty'.mp hu_cont.continuousAt
    rwa [coclosedCompact_eq_cocompact] at h1
  intro x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact hf_diff.apply_eq_of_tendsto_cocompact z hlim

private lemma contMDiffAt_of_punctured_inj_continuous
    {h : AN.RiemannSphere → AN.RiemannSphere} {x₀ : AN.RiemannSphere}
    {U : Set AN.RiemannSphere} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hcont : ContinuousAt h x₀)
    (hhol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h (U \ {x₀}))
    (hinj : Function.Injective h) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h x₀ := by
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  let φ := sphereToZero x₀
  have hφ0 : φ x₀ = OnePoint.some 0 := sphereToZero_self x₀
  have hφsymm0 : φ.symm (OnePoint.some 0) = x₀ := by
    rw [← hφ0, φ.symm_apply_apply]
  let g : ℂ → AN.RiemannSphere := fun w => h (φ.symm (OnePoint.some w))
  have hcomp_cont : Continuous (fun w : ℂ => φ.symm (OnePoint.some w)) :=
    φ.symm.continuous.comp OnePoint.continuous_coe
  have h0_mem : (fun w : ℂ => φ.symm (OnePoint.some w)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (hU.preimage hcomp_cont).mem_nhds (by simpa [Set.mem_preimage, hφsymm0] using hx₀)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 h0_mem
  have hg_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g (Metric.ball 0 r \ {0}) := by
    have hmap : MapsTo (fun w : ℂ => φ.symm (OnePoint.some w)) (Metric.ball 0 r \ {0}) (U \ {x₀}) := by
      rintro w ⟨hw_ball, hw_ne⟩
      refine ⟨hrsub hw_ball, fun heq => hw_ne ?_⟩
      apply OnePoint.coe_injective
      apply φ.symm.injective
      exact heq.trans hφsymm0.symm
    have hinner : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => φ.symm (OnePoint.some w))
        (Metric.ball 0 r \ {0}) :=
      (φ.symm.contMDiff.comp contMDiff_onePoint_some).contMDiffOn
    exact hhol.comp hinner hmap
  have hg_inj : Set.InjOn g (Metric.ball 0 r \ {0}) := fun w₁ _ w₂ _ heq =>
    OnePoint.coe_injective (φ.symm.injective (hinj heq))
  obtain ⟨v, hv⟩ := riemann_removable_sphere hr hg_hol (Or.inr hg_inj)
  have hg_cont0 : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun w : ℂ => φ.symm (OnePoint.some w)) 0 := hcomp_cont.continuousAt
    have h2 : ContinuousAt h (φ.symm (OnePoint.some 0)) := by rwa [hφsymm0]
    exact ContinuousAt.comp (f := fun w : ℂ => φ.symm (OnePoint.some w)) h2 h1
  have hv_eq : v = g 0 := by
    have hlim1 : Tendsto (Function.update g 0 v) (𝓝[≠] (0 : ℂ)) (𝓝 v) := by
      have h := hv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
      rwa [Function.update_self] at h
    have hlim2 : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
      hg_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have hlim1' : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 v) :=
      hlim1.congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact Function.update_of_ne hw v g)
    exact tendsto_nhds_unique hlim1' hlim2
  have hg_cm0 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g 0 := by
    rwa [hv_eq, Function.update_eq_self] at hv
  have htoC_cm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (RiemannSphere.toC ∘ φ) x₀ := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ (OnePoint.some 0 : AN.RiemannSphere))
        (OnePoint.some 0) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
        ((chartAt ℂ (OnePoint.some 0 : AN.RiemannSphere)).open_source.mem_nhds
          (mem_chart_source ℂ _))
    have h1' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω RiemannSphere.toC (OnePoint.some 0) := by
      rw [chartAt_coe] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        rw [RiemannSphere.chart0_apply])
    rw [← hφ0] at h1'
    exact h1'.comp x₀ (φ.contMDiff x₀)
  have hcomp_cm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (g ∘ (RiemannSphere.toC ∘ φ)) x₀ := by
    have hval : (RiemannSphere.toC ∘ φ) x₀ = 0 := by
      change RiemannSphere.toC (φ x₀) = 0
      rw [hφ0, RiemannSphere.toC_coe]
    rw [← hval] at hg_cm0
    exact hg_cm0.comp x₀ htoC_cm
  refine hcomp_cm.congr_of_eventuallyEq ?_
  have hne_inf : {x : AN.RiemannSphere | φ x ≠ OnePoint.infty} ∈ 𝓝 x₀ :=
    (isOpen_ne.preimage φ.continuous).mem_nhds (by
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hφ0]
      exact OnePoint.coe_ne_infty 0)
  filter_upwards [hne_inf] with x hx
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hx
  simp only [Function.comp_apply, g]
  rw [← hw, RiemannSphere.toC_coe, hw, φ.symm_apply_apply]

private lemma preconnected_riemannSphere : PreconnectedSpace AN.RiemannSphere := by
  have hdense : DenseRange (OnePoint.some : ℂ → AN.RiemannSphere) := OnePoint.denseRange_coe
  have hpre : IsPreconnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image OnePoint.some OnePoint.continuous_coe.continuousOn
  have huniv : (Set.univ : Set AN.RiemannSphere) = closure (Set.range OnePoint.some) :=
    hdense.closure_eq.symm
  exact ⟨by rw [huniv]; exact hpre.closure⟩

/-! ### Explicit cylinder-ratio map on a `FloerCylinderTree` -/

section TreeMap

variable {l : ℕ} (T : AN.FloerCylinderTree l) (pj : Fin l) (zj : ℂ)

private def treeRatioPre (q : T.Preimage) : AN.RiemannSphere :=
  if T.pieceOf q.1 < pj then OnePoint.some 0
  else if pj < T.pieceOf q.1 then OnePoint.infty
  else if q = T.negPoint pj then OnePoint.some 0
  else if q = T.posPoint pj then OnePoint.infty
  else OnePoint.some ((T.cylinder pj q.1 q.2).coord / zj)

private lemma treeRatioPre_lt {q : T.Preimage} (h : T.pieceOf q.1 < pj) :
    treeRatioPre T pj zj q = OnePoint.some 0 := by
  simp [treeRatioPre, h]

private lemma treeRatioPre_gt {q : T.Preimage} (h : pj < T.pieceOf q.1) :
    treeRatioPre T pj zj q = OnePoint.infty := by
  have hnot : ¬ T.pieceOf q.1 < pj := not_lt.2 h.le
  simp [treeRatioPre, hnot, h]

private lemma treeRatioPre_negPoint :
    treeRatioPre T pj zj (T.negPoint pj) = OnePoint.some 0 := by
  have hp : T.pieceOf (T.negPoint pj).1 = pj := T.main_piece pj
  simp [treeRatioPre, hp]

private lemma treeRatioPre_posPoint :
    treeRatioPre T pj zj (T.posPoint pj) = OnePoint.infty := by
  have hp : T.pieceOf (T.posPoint pj).1 = pj := T.main_piece pj
  have hne : T.posPoint pj ≠ T.negPoint pj := fun h =>
    (T.negEnd_ne_posEnd pj) (congrArg Prod.snd h).symm
  simp [treeRatioPre, hp, hne]

private lemma treeRatioPre_punctured {q : T.Preimage} (hq : q ∈ T.puncturedNorm pj) :
    treeRatioPre T pj zj q = OnePoint.some ((T.cylinder pj q.1 q.2).coord / zj) := by
  rcases hq with ⟨hp, hnot⟩
  have hpiece : T.pieceOf q.1 = pj := hp
  have hne_neg : q ≠ T.negPoint pj := fun h => hnot (by simp [h])
  have hne_pos : q ≠ T.posPoint pj := fun h => hnot (by simp [h])
  simp [treeRatioPre, hpiece, hne_neg, hne_pos]

private lemma treeRatioPre_glueRel {p q : T.Preimage} (h : T.GlueRel p q) :
    treeRatioPre T pj zj p = treeRatioPre T pj zj q := by
  rcases h with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · have hpiece : T.pieceOf (T.bubbleNode nd 0).1 = T.pieceOf (T.bubbleNode nd 1).1 :=
      T.bubbleNode_piece nd
    rcases lt_trichotomy (T.pieceOf (T.bubbleNode nd 0).1) pj with hlt | heq | hgt
    · rw [treeRatioPre_lt T pj zj hlt, treeRatioPre_lt T pj zj (hpiece ▸ hlt)]
    · have h0 : T.bubbleNode nd 0 ∈ T.puncturedNorm pj := by
        refine ⟨heq, ?_⟩
        intro hmem
        rcases hmem with hneg | hpos
        · exact (T.ends_ne_bubbleNode pj nd 0).1 hneg.symm
        · exact (T.ends_ne_bubbleNode pj nd 0).2 hpos.symm
      have h1 : T.bubbleNode nd 1 ∈ T.puncturedNorm pj := by
        refine ⟨hpiece.symm.trans heq, ?_⟩
        intro hmem
        rcases hmem with hneg | hpos
        · exact (T.ends_ne_bubbleNode pj nd 1).1 hneg.symm
        · exact (T.ends_ne_bubbleNode pj nd 1).2 hpos.symm
      rw [treeRatioPre_punctured T pj zj h0, treeRatioPre_punctured T pj zj h1]
      have hcyl := T.cylinder_node nd
      rw [heq] at hcyl
      rw [hcyl]
    · rw [treeRatioPre_gt T pj zj hgt, treeRatioPre_gt T pj zj (hpiece ▸ hgt)]
  · let i' : Fin l := ⟨i.val + 1, hi⟩
    have hp_i : T.pieceOf (T.posPoint i).1 = i := T.main_piece i
    have hp_i' : T.pieceOf (T.negPoint i').1 = i' := T.main_piece i'
    rcases lt_trichotomy i pj with hlt | heq | hgt
    · by_cases hlt' : i' < pj
      · rw [treeRatioPre_lt T pj zj (by rw [hp_i]; exact hlt),
            treeRatioPre_lt T pj zj (by rw [hp_i']; exact hlt')]
      · have heq' : i' = pj := by
          apply Fin.ext
          have h1 : i.val < pj.val := hlt
          have h2 : ¬ i.val + 1 < pj.val := hlt'
          show i.val + 1 = pj.val
          omega
        change treeRatioPre T pj zj (T.posPoint i) = treeRatioPre T pj zj (T.negPoint i')
        rw [treeRatioPre_lt T pj zj (by rw [hp_i]; exact hlt), heq', treeRatioPre_negPoint]
    · subst heq
      have hgt' : i < i' := by change i.val < i.val + 1; omega
      rw [treeRatioPre_posPoint, treeRatioPre_gt T i zj (by rw [hp_i']; exact hgt')]
    · have hgt' : pj < i' := lt_trans hgt (by change i.val < i.val + 1; omega)
      rw [treeRatioPre_gt T pj zj (by rw [hp_i]; exact hgt),
          treeRatioPre_gt T pj zj (by rw [hp_i']; exact hgt')]

private def treeRatioCurve : T.Curve → AN.RiemannSphere :=
  Quotient.lift (treeRatioPre T pj zj) fun _ _ h =>
    Relation.EqvGen.rec (fun _ _ hr => treeRatioPre_glueRel T pj zj hr) (fun _ => rfl)
      (fun _ _ _ ih => ih.symm) (fun _ _ _ _ _ ih1 ih2 => ih1.trans ih2) h

private lemma treeRatioPre_branch_const {c : T.Branch} (hc : c ≠ T.main pj) :
    ∀ x y : AN.RiemannSphere, treeRatioPre T pj zj (c, x) = treeRatioPre T pj zj (c, y) := by
  rcases lt_trichotomy (T.pieceOf c) pj with hlt | heq | hgt
  · intro x y
    rw [treeRatioPre_lt T pj zj hlt, treeRatioPre_lt T pj zj hlt]
  · have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd pj c = Set.univ := by
      simp [AN.cylinderDomain, hc]
    have hmdiff : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x => (T.cylinder pj c x).coord) Set.univ := by
      rw [← hdom]
      exact T.cylinder_holomorphic pj c heq
    have hconst := riemannSphere_mdiff_const hmdiff
    intro x y
    have hx : (c, x) ∈ T.puncturedNorm pj := (T.mem_cylinderDomain_iff pj c heq x).1 (by rw [hdom]; trivial)
    have hy : (c, y) ∈ T.puncturedNorm pj := (T.mem_cylinderDomain_iff pj c heq y).1 (by rw [hdom]; trivial)
    rw [treeRatioPre_punctured T pj zj hx, treeRatioPre_punctured T pj zj hy, hconst x, hconst y]
  · intro x y
    rw [treeRatioPre_gt T pj zj hgt, treeRatioPre_gt T pj zj hgt]

private lemma treeRatioPre_main_injective (hzj : zj ≠ 0) :
    Function.Injective (fun x : AN.RiemannSphere => treeRatioPre T pj zj (T.main pj, x)) := by
  intro x y hxy
  dsimp only at hxy
  by_cases hx_neg : x = T.negEnd pj
  · subst hx_neg
    rw [show (T.main pj, T.negEnd pj) = T.negPoint pj from rfl, treeRatioPre_negPoint] at hxy
    by_cases hy_neg : y = T.negEnd pj
    · exact hy_neg.symm
    · by_cases hy_pos : y = T.posEnd pj
      · subst hy_pos
        rw [show (T.main pj, T.posEnd pj) = T.posPoint pj from rfl, treeRatioPre_posPoint] at hxy
        exact (OnePoint.coe_ne_infty (0 : ℂ) hxy).elim
      · have hy : (T.main pj, y) ∈ T.puncturedNorm pj := by
          rw [← T.mem_cylinderDomain_iff pj (T.main pj) (T.main_piece pj) y]
          simp [AN.cylinderDomain, hy_neg, hy_pos]
        rw [treeRatioPre_punctured T pj zj hy] at hxy
        have h0 := OnePoint.coe_injective hxy
        exact (div_ne_zero (Cylinder.coord_ne_zero _) hzj h0.symm).elim
  · by_cases hx_pos : x = T.posEnd pj
    · subst hx_pos
      rw [show (T.main pj, T.posEnd pj) = T.posPoint pj from rfl, treeRatioPre_posPoint] at hxy
      by_cases hy_neg : y = T.negEnd pj
      · subst hy_neg
        rw [show (T.main pj, T.negEnd pj) = T.negPoint pj from rfl, treeRatioPre_negPoint] at hxy
        exact (OnePoint.infty_ne_coe (0 : ℂ) hxy).elim
      · by_cases hy_pos : y = T.posEnd pj
        · exact hy_pos.symm
        · have hy : (T.main pj, y) ∈ T.puncturedNorm pj := by
            rw [← T.mem_cylinderDomain_iff pj (T.main pj) (T.main_piece pj) y]
            simp [AN.cylinderDomain, hy_neg, hy_pos]
          rw [treeRatioPre_punctured T pj zj hy] at hxy
          exact (OnePoint.infty_ne_coe _ hxy).elim
    · have hx : (T.main pj, x) ∈ T.puncturedNorm pj := by
        rw [← T.mem_cylinderDomain_iff pj (T.main pj) (T.main_piece pj) x]
        simp [AN.cylinderDomain, hx_neg, hx_pos]
      rw [treeRatioPre_punctured T pj zj hx] at hxy
      by_cases hy_neg : y = T.negEnd pj
      · subst hy_neg
        rw [show (T.main pj, T.negEnd pj) = T.negPoint pj from rfl, treeRatioPre_negPoint] at hxy
        have h0 := OnePoint.coe_injective hxy
        exact (div_ne_zero (Cylinder.coord_ne_zero _) hzj h0).elim
      · by_cases hy_pos : y = T.posEnd pj
        · subst hy_pos
          rw [show (T.main pj, T.posEnd pj) = T.posPoint pj from rfl, treeRatioPre_posPoint] at hxy
          exact (OnePoint.coe_ne_infty _ hxy).elim
        · have hy : (T.main pj, y) ∈ T.puncturedNorm pj := by
            rw [← T.mem_cylinderDomain_iff pj (T.main pj) (T.main_piece pj) y]
            simp [AN.cylinderDomain, hy_neg, hy_pos]
          rw [treeRatioPre_punctured T pj zj hy] at hxy
          have hdiv := OnePoint.coe_injective hxy
          have hcoord : (T.cylinder pj (T.main pj) x).coord = (T.cylinder pj (T.main pj) y).coord :=
            (div_left_inj' hzj).1 hdiv
          have hcyl : T.cylinder pj (T.main pj) x = T.cylinder pj (T.main pj) y :=
            Cylinder.coord_injective hcoord
          have hsub : (⟨x, hx_neg, hx_pos⟩ : {w : AN.RiemannSphere // w ≠ T.negEnd pj ∧ w ≠ T.posEnd pj}) =
              ⟨y, hy_neg, hy_pos⟩ :=
            (T.cylinder_main_bijective pj).1 hcyl
          exact congrArg Subtype.val hsub

private lemma treeRatioPre_main_contMDiffOn_punctured :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : AN.RiemannSphere => treeRatioPre T pj zj (T.main pj, x))
      ({T.negEnd pj, T.posEnd pj}ᶜ) := by
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  have hopen : IsOpen ({T.negEnd pj, T.posEnd pj}ᶜ : Set AN.RiemannSphere) :=
    (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hmdiff : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun x => (T.cylinder pj (T.main pj) x).coord) ({T.negEnd pj, T.posEnd pj}ᶜ) := by
    have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd pj (T.main pj) =
        ({T.negEnd pj, T.posEnd pj}ᶜ) := by
      simp [AN.cylinderDomain]
    rw [← hdom]
    exact T.cylinder_holomorphic pj (T.main pj) (T.main_piece pj)
  have hcm_coord : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => (T.cylinder pj (T.main pj) x).coord) ({T.negEnd pj, T.posEnd pj}ᶜ) :=
    contMDiffOn_omega_of_mdifferentiableOn hopen hmdiff
  have hcm_div : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => (T.cylinder pj (T.main pj) x).coord / zj) ({T.negEnd pj, T.posEnd pj}ᶜ) := by
    have hdiv_cm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => w / zj) := by
      have : ContDiff ℂ ω (fun w : ℂ => w / zj) := contDiff_id.div_const zj
      exact this.contMDiff
    exact hdiv_cm.comp_contMDiffOn hcm_coord
  have hcm_some : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x => OnePoint.some ((T.cylinder pj (T.main pj) x).coord / zj))
      ({T.negEnd pj, T.posEnd pj}ᶜ) :=
    contMDiff_onePoint_some.comp_contMDiffOn hcm_div
  refine hcm_some.congr fun x hx => ?_
  have hmem : (T.main pj, x) ∈ T.puncturedNorm pj := by
    rw [← T.mem_cylinderDomain_iff pj (T.main pj) (T.main_piece pj) x]
    simpa [AN.cylinderDomain] using hx
  exact treeRatioPre_punctured T pj zj hmem

private lemma treeRatioPre_main_continuousAt_neg :
    ContinuousAt (fun x : AN.RiemannSphere => treeRatioPre T pj zj (T.main pj, x)) (T.negEnd pj) := by
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  have hnorm : Tendsto (fun x => ‖(T.cylinder pj (T.main pj) x).coord‖) (𝓝[≠] T.negEnd pj) (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (T.cylinder_tendsto_neg pj)
    simpa only [Function.comp_def, ← Cylinder.norm_coord] using h
  have hcoord : Tendsto (fun x => (T.cylinder pj (T.main pj) x).coord) (𝓝[≠] T.negEnd pj) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hnorm
  have hdiv : Tendsto (fun x => (T.cylinder pj (T.main pj) x).coord / zj) (𝓝[≠] T.negEnd pj) (𝓝 0) := by
    have h0 : Tendsto (fun w : ℂ => w / zj) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, zero_div] using (continuous_id.div_const zj).tendsto (0 : ℂ)
    exact h0.comp hcoord
  have hsome : Tendsto (fun x => OnePoint.some ((T.cylinder pj (T.main pj) x).coord / zj))
      (𝓝[≠] T.negEnd pj) (𝓝 (OnePoint.some 0)) :=
    (OnePoint.continuous_coe.tendsto 0).comp hdiv
  have hne_pos : ({T.posEnd pj}ᶜ : Set AN.RiemannSphere) ∈ 𝓝[≠] T.negEnd pj :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (T.negEnd_ne_posEnd pj))
  have hlim : Tendsto (fun x => treeRatioPre T pj zj (T.main pj, x))
      (𝓝[≠] T.negEnd pj) (𝓝 (treeRatioPre T pj zj (T.main pj, T.negEnd pj))) := by
    rw [show (T.main pj, T.negEnd pj) = T.negPoint pj from rfl, treeRatioPre_negPoint]
    refine hsome.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne_pos] with x hx_neg hx_pos
    have hmem : (T.main pj, x) ∈ T.puncturedNorm pj := by
      rw [← T.mem_cylinderDomain_iff pj (T.main pj) (T.main_piece pj) x]
      simp only [AN.cylinderDomain, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨hx_neg, hx_pos⟩
    exact (treeRatioPre_punctured T pj zj hmem).symm
  exact continuousWithinAt_compl_self.mp hlim

private lemma treeRatioPre_main_continuousAt_pos (hzj : zj ≠ 0) :
    ContinuousAt (fun x : AN.RiemannSphere => treeRatioPre T pj zj (T.main pj, x)) (T.posEnd pj) := by
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  have hnorm : Tendsto (fun x => ‖(T.cylinder pj (T.main pj) x).coord / zj‖)
      (𝓝[≠] T.posEnd pj) atTop := by
    have h1 : Tendsto (fun x => Real.exp (T.cylinder pj (T.main pj) x).2)
        (𝓝[≠] T.posEnd pj) atTop :=
      Real.tendsto_exp_atTop.comp (T.cylinder_tendsto_pos pj)
    have h2 : Tendsto (fun x => Real.exp (T.cylinder pj (T.main pj) x).2 / ‖zj‖)
        (𝓝[≠] T.posEnd pj) atTop :=
      Filter.Tendsto.atTop_div_const (norm_pos_iff.2 hzj) h1
    refine h2.congr fun x => ?_
    rw [norm_div, Cylinder.norm_coord]
  have hcocomp : Tendsto (fun x => (T.cylinder pj (T.main pj) x).coord / zj)
      (𝓝[≠] T.posEnd pj) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 hnorm
  have hsome : Tendsto (fun x => OnePoint.some ((T.cylinder pj (T.main pj) x).coord / zj))
      (𝓝[≠] T.posEnd pj) (𝓝 OnePoint.infty) :=
    (OnePoint.tendsto_coe_infty (X := ℂ)).comp hcocomp
  have hne_neg : ({T.negEnd pj}ᶜ : Set AN.RiemannSphere) ∈ 𝓝[≠] T.posEnd pj :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (T.negEnd_ne_posEnd pj).symm)
  have hlim : Tendsto (fun x => treeRatioPre T pj zj (T.main pj, x))
      (𝓝[≠] T.posEnd pj) (𝓝 (treeRatioPre T pj zj (T.main pj, T.posEnd pj))) := by
    rw [show (T.main pj, T.posEnd pj) = T.posPoint pj from rfl, treeRatioPre_posPoint]
    refine hsome.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne_neg] with x hx_pos hx_neg
    have hmem : (T.main pj, x) ∈ T.puncturedNorm pj := by
      rw [← T.mem_cylinderDomain_iff pj (T.main pj) (T.main_piece pj) x]
      simp only [AN.cylinderDomain, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨hx_neg, hx_pos⟩
    exact (treeRatioPre_punctured T pj zj hmem).symm
  exact continuousWithinAt_compl_self.mp hlim

private lemma treeRatioPre_main_contMDiff (hzj : zj ≠ 0) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : AN.RiemannSphere => treeRatioPre T pj zj (T.main pj, x)) := by
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  have hpunct := treeRatioPre_main_contMDiffOn_punctured T pj zj
  have hinj := treeRatioPre_main_injective T pj zj hzj
  intro x
  by_cases hx_neg : x = T.negEnd pj
  · subst hx_neg
    refine contMDiffAt_of_punctured_inj_continuous (U := {T.posEnd pj}ᶜ)
      isOpen_ne (T.negEnd_ne_posEnd pj)
      (treeRatioPre_main_continuousAt_neg T pj zj) ?_ hinj
    refine hpunct.mono ?_
    rintro w ⟨hw_pos, hw_neg⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hw_neg, hw_pos⟩
  · by_cases hx_pos : x = T.posEnd pj
    · subst hx_pos
      refine contMDiffAt_of_punctured_inj_continuous (U := {T.negEnd pj}ᶜ)
        isOpen_ne (T.negEnd_ne_posEnd pj).symm
        (treeRatioPre_main_continuousAt_pos T pj zj hzj) ?_ hinj
      refine hpunct.mono ?_
      rintro w ⟨hw_neg, hw_pos⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hw_neg, hw_pos⟩
    · have hopen : IsOpen ({T.negEnd pj, T.posEnd pj}ᶜ : Set AN.RiemannSphere) :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have hx : x ∈ ({T.negEnd pj, T.posEnd pj}ᶜ : Set AN.RiemannSphere) := by
        simp [hx_neg, hx_pos]
      exact hpunct.contMDiffAt (hopen.mem_nhds hx)

private lemma treeRatioPre_branch_contMDiff (hzj : zj ≠ 0) (c : T.Branch) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : AN.RiemannSphere => treeRatioPre T pj zj (c, x)) := by
  by_cases hc : c = T.main pj
  · subst hc
    exact treeRatioPre_main_contMDiff T pj zj hzj
  · have hconst := treeRatioPre_branch_const T pj zj hc
    have heq : (fun x : AN.RiemannSphere => treeRatioPre T pj zj (c, x)) =
        fun _ => treeRatioPre T pj zj (c, OnePoint.infty) := by
      funext x
      exact hconst x OnePoint.infty
    rw [heq]
    exact contMDiff_const

private lemma treeRatioCurve_continuous (hzj : zj ≠ 0) : Continuous (treeRatioCurve T pj zj) := by
  refine continuous_coinduced_dom.2 ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨c, x⟩
  have hbranch : Continuous (fun y : AN.RiemannSphere => treeRatioPre T pj zj (c, y)) :=
    (treeRatioPre_branch_contMDiff T pj zj hzj c).continuous
  have hopen : IsOpen ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
    (isOpen_discrete _).prod isOpen_univ
  have hmem : (c, x) ∈ ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) := ⟨rfl, trivial⟩
  have hcomp : ContinuousAt (fun q : T.Preimage => treeRatioPre T pj zj (c, q.2)) (c, x) :=
    hbranch.continuousAt.comp continuous_snd.continuousAt
  refine hcomp.congr ?_
  filter_upwards [hopen.mem_nhds hmem] with q hq
  have hqc : q.1 = c := hq.1
  rw [← hqc]
  rfl

end TreeMap

/-! ### Verification of `IsThreeMarkMap` on `FloerAuxMarks` -/

private def auxTriple (r : ℕ) (j : Fin r) : MarkTriple (2 + r) :=
  ⟨(Fin.castAdd r (0 : Fin 2), Fin.natAdd 2 j, Fin.castAdd r (1 : Fin 2)), by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hval := congrArg Fin.val h <;> simp at hval <;> omega⟩

private lemma isThreeMarkMap_treeRatio {l r : ℕ} (T : AN.FloerCylinderTree l)
    (L : FloerAuxMarks T r) (j : Fin r) (qj : T.Preimage)
    (hqj : qj ∈ T.puncturedNorm (T.pieceOf qj.1))
    (hyj : L.presentation.curve.symm (T.curveMk qj) = L.y j) :
    let pj := T.pieceOf qj.1
    let zj := (T.cylinder pj qj.1 qj.2).coord
    IsThreeMarkMap L.markedCurve.val (auxTriple r j)
      (treeRatioCurve T pj zj ∘ L.presentation.curve) := by
  intro pj zj
  have hzj : zj ≠ 0 := Cylinder.coord_ne_zero _
  have hcomp_ν : (treeRatioCurve T pj zj ∘ L.presentation.curve) ∘ L.markedCurve.val.curve.ν =
      treeRatioPre T pj zj ∘ L.presentation.normal := by
    funext x
    change treeRatioCurve T pj zj (L.presentation.curve (L.presentation.marked.curve.ν x)) =
      treeRatioPre T pj zj (L.presentation.normal x)
    rw [L.presentation.commute x]
    rfl
  -- Continuity on `L.markedCurve.val.curve.C`
  have hcont : Continuous (treeRatioCurve T pj zj ∘ L.presentation.curve) :=
    (treeRatioCurve_continuous T pj zj hzj).comp L.presentation.curve.continuous
  -- Holomorphy on `L.markedCurve.val.curve.N`
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      ((treeRatioCurve T pj zj ∘ L.presentation.curve) ∘ L.markedCurve.val.curve.ν) := by
    rw [hcomp_ν]
    intro x
    set c := (L.presentation.normal x).1
    have hopen : IsOpen {y : L.presentation.marked.curve.N | (L.presentation.normal y).1 = c} :=
      (isOpen_discrete {c}).preimage (continuous_fst.comp L.presentation.normal.continuous)
    have hfwd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun y : L.presentation.marked.curve.N => (L.presentation.normal y).2) x :=
      (L.presentation.forwardHolomorphic c).contMDiffAt (hopen.mem_nhds rfl)
    have hbr : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun w : AN.RiemannSphere => treeRatioPre T pj zj (c, w)) (L.presentation.normal x).2 :=
      treeRatioPre_branch_contMDiff T pj zj hzj c _
    have hcm := hbr.comp x hfwd
    refine hcm.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds rfl] with y hy
    change treeRatioPre T pj zj (L.presentation.normal y) =
      treeRatioPre T pj zj (c, (L.presentation.normal y).2)
    have hyc : (L.presentation.normal y).1 = c := hy
    rw [← hyc]
  -- Values at the 3 marked points
  have hmark0 : (treeRatioCurve T pj zj ∘ L.presentation.curve)
      (L.markedCurve.val.mark (auxTriple r j).1.1) = OnePoint.some 0 := by
    have hm0 : L.markedCurve.val.mark (Fin.castAdd r (0 : Fin 2)) = L.presentation.marked.mark 0 := by
      change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm)
        (finSumFinEquiv (Sum.inl (0 : Fin 2))) = L.presentation.marked.mark 0
      simp
    simp only [Function.comp_apply, auxTriple, hm0, L.presentation.minus]
    have h0 : (0 : Fin (l + 1)).val < l := by simp only [Fin.val_zero]; have := T.one_le; omega
    change treeRatioCurve T pj zj (if h : (0 : Fin (l + 1)).val < l then
      T.curveMk (T.negPoint ⟨0, h⟩) else _) = OnePoint.some 0
    rw [dif_pos h0]
    change treeRatioPre T pj zj (T.negPoint ⟨0, h0⟩) = OnePoint.some 0
    by_cases hp0 : (⟨0, h0⟩ : Fin l) = pj
    · rw [hp0, treeRatioPre_negPoint]
    · have hlt : T.pieceOf (T.negPoint ⟨0, h0⟩).1 < pj := by
        change T.pieceOf (T.main ⟨0, h0⟩) < pj
        rw [T.main_piece]
        exact lt_of_le_of_ne (Nat.zero_le pj.val) hp0
      exact treeRatioPre_lt T pj zj hlt
  have hmark1 : (treeRatioCurve T pj zj ∘ L.presentation.curve)
      (L.markedCurve.val.mark (auxTriple r j).1.2.1) = OnePoint.some 1 := by
    have hm1 : L.markedCurve.val.mark (Fin.natAdd 2 j) = L.y j := by
      change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm)
        (finSumFinEquiv (Sum.inr j)) = L.y j
      simp
    simp only [Function.comp_apply, auxTriple, hm1]
    rw [← hyj, Homeomorph.apply_symm_apply]
    change treeRatioPre T pj zj qj = OnePoint.some 1
    rw [treeRatioPre_punctured T pj zj hqj, div_self hzj]
  have hmark2 : (treeRatioCurve T pj zj ∘ L.presentation.curve)
      (L.markedCurve.val.mark (auxTriple r j).1.2.2) = OnePoint.infty := by
    have hm2 : L.markedCurve.val.mark (Fin.castAdd r (1 : Fin 2)) = L.presentation.marked.mark 1 := by
      change (Sum.elim L.presentation.marked.mark L.y ∘ finSumFinEquiv.symm)
        (finSumFinEquiv (Sum.inl (1 : Fin 2))) = L.presentation.marked.mark 1
      simp
    simp only [Function.comp_apply, auxTriple, hm2, L.presentation.plus]
    have hnot : ¬ (Fin.last l).val < l := by simp
    change treeRatioCurve T pj zj (if h : (Fin.last l).val < l then _
      else T.curveMk (T.posPoint ⟨l - 1, by have := T.one_le; omega⟩)) = OnePoint.infty
    rw [dif_neg hnot]
    change treeRatioPre T pj zj (T.posPoint ⟨l - 1, by have := T.one_le; omega⟩) = OnePoint.infty
    set ilast : Fin l := ⟨l - 1, by have := T.one_le; omega⟩
    by_cases hpl : ilast = pj
    · rw [hpl, treeRatioPre_posPoint]
    · have hgt : pj < T.pieceOf (T.posPoint ilast).1 := by
        change pj < T.pieceOf (T.main ilast)
        rw [T.main_piece]
        have hle : pj.val ≤ ilast.val := by simp [ilast]; omega
        exact lt_of_le_of_ne hle (Ne.symm hpl)
      exact treeRatioPre_gt T pj zj hgt
  -- Connected components of `N` correspond to `T.Branch`
  haveI : PreconnectedSpace AN.RiemannSphere := preconnected_riemannSphere
  have hcc_iff : ∀ x y : L.presentation.marked.curve.N,
      ConnectedComponents.mk x = ConnectedComponents.mk y ↔
        (L.presentation.normal x).1 = (L.presentation.normal y).1 := by
    intro x y
    constructor
    · intro hxy
      have hcc : connectedComponent x = connectedComponent y := Quotient.exact hxy
      have hy : y ∈ connectedComponent x := hcc ▸ mem_connectedComponent
      have hcont_fst : Continuous (fun z : L.presentation.marked.curve.N =>
          (L.presentation.normal z).1) := continuous_fst.comp L.presentation.normal.continuous
      have him : IsPreconnected ((fun z => (L.presentation.normal z).1) '' connectedComponent x) :=
        (isPreconnected_connectedComponent (x := x)).image _ hcont_fst.continuousOn
      by_contra hne
      rcases him {(L.presentation.normal x).1} {(L.presentation.normal x).1}ᶜ
        (isOpen_discrete _) (isOpen_discrete _)
        (fun b _ => by by_cases hb : b = (L.presentation.normal x).1 <;> simp [hb])
        ⟨(L.presentation.normal x).1, ⟨x, mem_connectedComponent, rfl⟩, rfl⟩
        ⟨(L.presentation.normal y).1, ⟨y, hy, rfl⟩, Ne.symm hne⟩ with ⟨_, _, h1, h2⟩
      exact h2 h1
    · intro hfst
      let c := (L.presentation.normal x).1
      have hpre : IsPreconnected (L.presentation.normal.symm '' ({c} ×ˢ (Set.univ : Set AN.RiemannSphere))) :=
        (isPreconnected_singleton.prod isPreconnected_univ).image _
          L.presentation.normal.symm.continuous.continuousOn
      have hx_mem : x ∈ L.presentation.normal.symm '' ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
        ⟨L.presentation.normal x, ⟨rfl, trivial⟩, L.presentation.normal.symm_apply_apply x⟩
      have hy_mem : y ∈ L.presentation.normal.symm '' ({c} ×ˢ (Set.univ : Set AN.RiemannSphere)) :=
        ⟨L.presentation.normal y, ⟨hfst.symm, trivial⟩, L.presentation.normal.symm_apply_apply y⟩
      exact Quotient.sound (connectedComponent_eq (hpre.subset_connectedComponent hx_mem hy_mem))
  -- Unique connected component `K₀` corresponding to `T.main pj`
  let x_main : L.presentation.marked.curve.N := L.presentation.normal.symm (T.main pj, OnePoint.infty)
  let K₀ : ConnectedComponents L.markedCurve.val.curve.N := ConnectedComponents.mk x_main
  have hx_main_fst : (L.presentation.normal x_main).1 = T.main pj := by
    simp [x_main]
  refine ⟨hcont, hhol, hmark0, hmark1, hmark2, K₀, ⟨?_, ?_⟩, ?_⟩
  · -- Injectivity on `K₀`
    intro x hx y hy hxy
    rw [hcomp_ν] at hxy
    have hxf : (L.presentation.normal x).1 = T.main pj := by
      have := (hcc_iff x x_main).1 hx
      rwa [hx_main_fst] at this
    have hyf : (L.presentation.normal y).1 = T.main pj := by
      have := (hcc_iff y x_main).1 hy
      rwa [hx_main_fst] at this
    have hxy' : treeRatioPre T pj zj (T.main pj, (L.presentation.normal x).2) =
        treeRatioPre T pj zj (T.main pj, (L.presentation.normal y).2) := by
      have h1 : L.presentation.normal x = (T.main pj, (L.presentation.normal x).2) := Prod.ext hxf rfl
      have h2 : L.presentation.normal y = (T.main pj, (L.presentation.normal y).2) := Prod.ext hyf rfl
      rw [← h1, ← h2]
      exact hxy
    have hsnd := treeRatioPre_main_injective T pj zj hzj hxy'
    exact L.presentation.normal.injective (Prod.ext (hxf.trans hyf.symm) hsnd)
  · -- Constancy on every `K' ≠ K₀`
    intro K' hK' x y hx hy
    have hcomp_x : (treeRatioCurve T pj zj ∘ L.presentation.curve) (L.markedCurve.val.curve.ν x) =
        treeRatioPre T pj zj (L.presentation.normal x) := congrFun hcomp_ν x
    have hcomp_y : (treeRatioCurve T pj zj ∘ L.presentation.curve) (L.markedCurve.val.curve.ν y) =
        treeRatioPre T pj zj (L.presentation.normal y) := congrFun hcomp_ν y
    rw [hcomp_x, hcomp_y]
    have hfst : (L.presentation.normal x).1 = (L.presentation.normal y).1 :=
      (hcc_iff x y).1 (hx.trans hy.symm)
    have hne_main : (L.presentation.normal x).1 ≠ T.main pj := by
      intro heq
      apply hK'
      rw [← hx]
      exact (hcc_iff x x_main).2 (heq.trans hx_main_fst.symm)
    have hconst := treeRatioPre_branch_const T pj zj hne_main
      (L.presentation.normal x).2 (L.presentation.normal y).2
    have h2 : L.presentation.normal y = ((L.presentation.normal x).1, (L.presentation.normal y).2) :=
      Prod.ext hfst.symm rfl
    rw [h2]
    exact hconst
  · -- Uniqueness of `K₀`
    intro K₁ ⟨hinj₁, _⟩
    by_contra hne
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep K₁
    have hne_main : (L.presentation.normal x₁).1 ≠ T.main pj := by
      intro heq
      exact hne ((hcc_iff x₁ x_main).2 (heq.trans hx_main_fst.symm))
    set c := (L.presentation.normal x₁).1
    let a : L.presentation.marked.curve.N := L.presentation.normal.symm (c, OnePoint.some 0)
    let b : L.presentation.marked.curve.N := L.presentation.normal.symm (c, OnePoint.infty)
    have ha : ConnectedComponents.mk a = ConnectedComponents.mk x₁ :=
      (hcc_iff a x₁).2 (by simp [a, c])
    have hb : ConnectedComponents.mk b = ConnectedComponents.mk x₁ :=
      (hcc_iff b x₁).2 (by simp [b, c])
    have hab_eq : ((treeRatioCurve T pj zj ∘ L.presentation.curve) ∘ L.markedCurve.val.curve.ν) a =
        ((treeRatioCurve T pj zj ∘ L.presentation.curve) ∘ L.markedCurve.val.curve.ν) b := by
      rw [hcomp_ν]
      simp only [Function.comp_apply, a, b, Homeomorph.apply_symm_apply]
      exact treeRatioPre_branch_const T pj zj hne_main (OnePoint.some 0) OnePoint.infty
    have hab : a = b := hinj₁ ha hb hab_eq
    have hpair := congrArg L.presentation.normal hab
    simp only [a, b, Homeomorph.apply_symm_apply] at hpair
    exact OnePoint.coe_ne_infty (0 : ℂ) (congrArg Prod.snd hpair)

/-! ### Main theorem -/

theorem proved : TrajCompactLimitDomainCrossRatioStep := by
  obtain ⟨hEU, _⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.Basic.proved
  have hCont :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Basic.proved
  intro C A hData _hFib r hr j
  have hn : 3 ≤ 2 + r := by omega
  let t : MarkTriple (2 + r) := auxTriple r j
  refine ⟨canonicalCrossRatioPt hEU (2 + r) hn t,
    continuous_canonicalCrossRatioPt hEU hCont C A hData hr t, ?_⟩
  intro l T L qj hqj hyj
  dsimp only
  set pj := T.pieceOf qj.1
  set zj := (T.cylinder pj qj.1 qj.2).coord
  have hIs : IsThreeMarkMap L.markedCurve.val t
      (treeRatioCurve T pj zj ∘ L.presentation.curve) :=
    isThreeMarkMap_treeRatio T L j qj hqj hyj
  have hEq : treeRatioCurve T pj zj ∘ L.presentation.curve =
      canonicalThreeMarkMap hEU hn L.markedCurve t :=
    canonicalThreeMarkMap_eq_of_is hEU hn L.markedCurve t hIs
  intro q
  have hval : canonicalCrossRatioPt hEU (2 + r) hn t (L.point q) = treeRatioPre T pj zj q := by
    change canonicalThreeMarkMap hEU hn L.markedCurve t
      (L.presentation.curve.symm (T.curveMk q)) = treeRatioPre T pj zj q
    rw [← hEq, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl
  rw [hval]
  exact ⟨fun hlt => treeRatioPre_lt T pj zj hlt,
    fun hgt => treeRatioPre_gt T pj zj hgt,
    fun hneg => by rw [hneg, treeRatioPre_negPoint],
    fun hpos => by rw [hpos, treeRatioPre_posPoint],
    fun hpunct => treeRatioPre_punctured T pj zj hpunct⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainCrossRatio.Basic
