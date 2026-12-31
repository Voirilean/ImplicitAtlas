import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.ParamTorus
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.HamiltonianChart

/-!
# Lifted target manifold `LiftTarget n X = Torus n × X` and almost complex structure `liftAC`

Constructs the compact smooth manifold `LiftTarget n X` modeled on `LiftModel n E = TorusModel n × E`,
the smooth lifted Hamiltonian `liftH σ : LiftTarget n X → ℝ`, and the smooth lifted almost complex
structure `liftAC σ` implementing the Gromov graph trick for rescaled Floer trajectories.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.LiftManifold

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.ParamTorus
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence (psi psi_coord psi_injective fderiv_chart
  t2_normed)

attribute [local instance 2000] t2_normed

/-! ### 1. Wrapper manifold `LiftTarget n X` modeled on `LiftModel n E` -/

/-- Model Euclidean space `TorusModel n × E` for the lifted target manifold. -/
abbrev LiftModel (n : ℕ) (E : Type) := TorusModel n × E

/-- Compact smooth target manifold `Torus n × X` for the Gromov graph lift. -/
@[ext]
structure LiftTarget (n : ℕ) (X : Type) where
  torus : Torus n
  pt : X

namespace LiftTarget

variable {n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

instance : TopologicalSpace (LiftTarget n X) :=
  TopologicalSpace.induced (fun z : LiftTarget n X => (z.torus, z.pt)) inferInstance

/-- Canonical homeomorphism `LiftTarget n X ≃ₜ (Torus n × X)`. -/
def homeomorph (n : ℕ) (X : Type) [TopologicalSpace X] : LiftTarget n X ≃ₜ (Torus n × X) where
  toFun z := (z.torus, z.pt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance [CompactSpace X] : CompactSpace (LiftTarget n X) :=
  (homeomorph n X).symm.compactSpace

instance [T2Space X] : T2Space (LiftTarget n X) :=
  (homeomorph n X).isEmbedding.t2Space

variable [ChartedSpace E X]

/-- Product chart on `LiftTarget n X` induced by charts on `Torus n` and `X`. -/
def prodChart (e₁ : PartialHomeomorph (Torus n) (TorusModel n)) (e₂ : PartialHomeomorph X E) :
    PartialHomeomorph (LiftTarget n X) (LiftModel n E) :=
  (homeomorph n X).toPartialHomeomorph.trans (e₁.prod e₂)

omit [NormedSpace ℝ E] [ChartedSpace E X] in
@[simp] theorem prodChart_apply (e₁ : PartialHomeomorph (Torus n) (TorusModel n))
    (e₂ : PartialHomeomorph X E) (z : LiftTarget n X) :
    prodChart e₁ e₂ z = (e₁ z.torus, e₂ z.pt) := rfl

omit [NormedSpace ℝ E] [ChartedSpace E X] in
@[simp] theorem prodChart_symm_apply (e₁ : PartialHomeomorph (Torus n) (TorusModel n))
    (e₂ : PartialHomeomorph X E) (q : LiftModel n E) :
    (prodChart e₁ e₂).symm q = ⟨e₁.symm q.1, e₂.symm q.2⟩ := rfl

omit [NormedSpace ℝ E] [ChartedSpace E X] in
@[simp] theorem prodChart_source (e₁ : PartialHomeomorph (Torus n) (TorusModel n))
    (e₂ : PartialHomeomorph X E) :
    (prodChart e₁ e₂).source = {z : LiftTarget n X | z.torus ∈ e₁.source ∧ z.pt ∈ e₂.source} := by
  ext z
  simp [prodChart, homeomorph]

omit [NormedSpace ℝ E] [ChartedSpace E X] in
@[simp] theorem prodChart_target (e₁ : PartialHomeomorph (Torus n) (TorusModel n))
    (e₂ : PartialHomeomorph X E) :
    (prodChart e₁ e₂).target = e₁.target ×ˢ e₂.target := by
  ext q
  simp [prodChart, homeomorph]

instance : ChartedSpace (LiftModel n E) (LiftTarget n X) where
  atlas := {c | ∃ e₁ ∈ atlas (TorusModel n) (Torus n), ∃ e₂ ∈ atlas E X, c = prodChart e₁ e₂}
  chartAt z := prodChart (chartAt (TorusModel n) z.torus) (chartAt E z.pt)
  mem_chart_source z := by
    rw [prodChart_source]
    exact ⟨mem_chart_source _ z.torus, mem_chart_source _ z.pt⟩
  chart_mem_atlas z :=
    ⟨chartAt (TorusModel n) z.torus, chart_mem_atlas _ z.torus,
      chartAt E z.pt, chart_mem_atlas _ z.pt, rfl⟩

theorem prodChart_transition_mem [IsManifold 𝓘(ℝ, E) ∞ X]
    {e₁ e₁' : PartialHomeomorph (Torus n) (TorusModel n)}
    {e₂ e₂' : PartialHomeomorph X E}
    (he₁ : e₁ ∈ atlas (TorusModel n) (Torus n)) (he₁' : e₁' ∈ atlas (TorusModel n) (Torus n))
    (he₂ : e₂ ∈ atlas E X) (he₂' : e₂' ∈ atlas E X) :
    (prodChart e₁ e₂).symm.trans (prodChart e₁' e₂') ∈ contDiffGroupoid ∞ 𝓘(ℝ, LiftModel n E) := by
  have h1 := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, TorusModel n)) he₁ he₁'
  have h2 := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E)) he₂ he₂'
  have hdir : ∀ (a₁ b₁ : PartialHomeomorph (Torus n) (TorusModel n))
      (a₂ b₂ : PartialHomeomorph X E),
      ContDiffOn ℝ ∞ (a₁.symm.trans b₁) (a₁.symm.trans b₁).source →
      ContDiffOn ℝ ∞ (a₂.symm.trans b₂) (a₂.symm.trans b₂).source →
      ContDiffOn ℝ ∞ ((prodChart a₁ a₂).symm.trans (prodChart b₁ b₂))
        ((prodChart a₁ a₂).symm.trans (prodChart b₁ b₂)).source := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂
    have h1' : ContDiffOn ℝ ∞ (fun q : LiftModel n E => (a₁.symm.trans b₁) q.1)
        ((prodChart a₁ a₂).symm.trans (prodChart b₁ b₂)).source :=
      ha₁.comp contDiffOn_fst fun q hq => by
        simp only [PartialHomeomorph.trans_source, PartialHomeomorph.symm_source,
          prodChart_target, prodChart_source, prodChart_symm_apply, mem_inter_iff,
          mem_prod, mem_preimage, mem_setOf_eq] at hq
        exact ⟨hq.1.1, hq.2.1⟩
    have h2' : ContDiffOn ℝ ∞ (fun q : LiftModel n E => (a₂.symm.trans b₂) q.2)
        ((prodChart a₁ a₂).symm.trans (prodChart b₁ b₂)).source :=
      ha₂.comp contDiffOn_snd fun q hq => by
        simp only [PartialHomeomorph.trans_source, PartialHomeomorph.symm_source,
          prodChart_target, prodChart_source, prodChart_symm_apply, mem_inter_iff,
          mem_prod, mem_preimage, mem_setOf_eq] at hq
        exact ⟨hq.1.2, hq.2.2⟩
    exact h1'.prod h2'
  constructor
  · change ContDiffOn ℝ ∞ ((prodChart e₁ e₂).symm.trans (prodChart e₁' e₂'))
        (((prodChart e₁ e₂).symm.trans (prodChart e₁' e₂')).source ∩ range 𝓘(ℝ, LiftModel n E))
    rw [ModelWithCorners.range_eq_univ, inter_univ]
    exact hdir e₁ e₁' e₂ e₂'
      (by simpa [contDiffGroupoid, contDiffPregroupoid, ModelWithCorners.range_eq_univ] using h1.1)
      (by simpa [contDiffGroupoid, contDiffPregroupoid, ModelWithCorners.range_eq_univ] using h2.1)
  · change ContDiffOn ℝ ∞ ((prodChart e₁' e₂').symm.trans (prodChart e₁ e₂))
        (((prodChart e₁' e₂').symm.trans (prodChart e₁ e₂)).source ∩ range 𝓘(ℝ, LiftModel n E))
    rw [ModelWithCorners.range_eq_univ, inter_univ]
    exact hdir e₁' e₁ e₂' e₂
      (by simpa [contDiffGroupoid, contDiffPregroupoid, ModelWithCorners.range_eq_univ] using h1.2)
      (by simpa [contDiffGroupoid, contDiffPregroupoid, ModelWithCorners.range_eq_univ] using h2.2)

instance [IsManifold 𝓘(ℝ, E) ∞ X] : IsManifold 𝓘(ℝ, LiftModel n E) ∞ (LiftTarget n X) where
  compatible := by
    intro e e' he he'
    rcases he with ⟨e₁, he₁, e₂, he₂, rfl⟩
    rcases he' with ⟨e₁', he₁', e₂', he₂', rfl⟩
    exact prodChart_transition_mem he₁ he₁' he₂ he₂'

theorem extChartAt_apply (z₀ z : LiftTarget n X) :
    extChartAt 𝓘(ℝ, LiftModel n E) z₀ z =
      (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus z.torus, extChartAt 𝓘(ℝ, E) z₀.pt z.pt) := rfl

theorem extChartAt_symm_eq (z₀ : LiftTarget n X) (q : LiftModel n E) :
    (extChartAt 𝓘(ℝ, LiftModel n E) z₀).symm q =
      ⟨Torus.proj n q.1, (extChartAt 𝓘(ℝ, E) z₀.pt).symm q.2⟩ := rfl

theorem extChartAt_source_eq (z₀ : LiftTarget n X) :
    (extChartAt 𝓘(ℝ, LiftModel n E) z₀).source =
      {z : LiftTarget n X | z.torus ∈ (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus).source ∧
        z.pt ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).source} := by
  rw [extChartAt_source, extChartAt_source, extChartAt_source]
  exact prodChart_source _ _

theorem extChartAt_target_eq (z₀ : LiftTarget n X) :
    (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target =
      (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus).target ×ˢ (extChartAt 𝓘(ℝ, E) z₀.pt).target := by
  rw [extChartAt_target, extChartAt_target, extChartAt_target,
    ModelWithCorners.range_eq_univ, ModelWithCorners.range_eq_univ, ModelWithCorners.range_eq_univ,
    inter_univ, inter_univ, inter_univ]
  exact prodChart_target _ _

theorem tangentCoordChange_eq [IsManifold 𝓘(ℝ, E) ∞ X] (z₁ z₂ z : LiftTarget n X)
    (h1 : z.torus ∈ (chartAt (TorusModel n) z₁.torus).source)
    (h2 : z.torus ∈ (chartAt (TorusModel n) z₂.torus).source)
    (hx1 : z.pt ∈ (chartAt E z₁.pt).source)
    (hx2 : z.pt ∈ (chartAt E z₂.pt).source)
    (v : LiftModel n E) :
    tangentCoordChange 𝓘(ℝ, LiftModel n E) z₁ z₂ z v =
      (v.1, tangentCoordChange 𝓘(ℝ, E) z₁.pt z₂.pt z.pt v.2) := by
  set y₁ := extChartAt 𝓘(ℝ, TorusModel n) z₁.torus z.torus
  set y₂ := extChartAt 𝓘(ℝ, E) z₁.pt z.pt
  have hd1 : HasFDerivAt
      (extChartAt 𝓘(ℝ, TorusModel n) z₂.torus ∘ (extChartAt 𝓘(ℝ, TorusModel n) z₁.torus).symm)
      (ContinuousLinearMap.id ℝ (TorusModel n)) y₁ := by
    have htc := Torus.tangentCoordChange_eq_id z₁.torus z₂.torus z.torus h1 h2
    have hdiff : DifferentiableAt ℝ
        (extChartAt 𝓘(ℝ, TorusModel n) z₂.torus ∘ (extChartAt 𝓘(ℝ, TorusModel n) z₁.torus).symm) y₁ := by
      set tr := (chartAt (TorusModel n) z₁.torus).symm.trans (chartAt (TorusModel n) z₂.torus)
      have hmem : y₁ ∈ tr.source := by
        refine ⟨(chartAt (TorusModel n) z₁.torus).map_source h1, ?_⟩
        change (chartAt (TorusModel n) z₁.torus).symm ((chartAt (TorusModel n) z₁.torus) z.torus) ∈
          (chartAt (TorusModel n) z₂.torus).source
        rw [(chartAt (TorusModel n) z₁.torus).left_inv h1]
        exact h2
      have hcomp : ContDiffOn ℝ ∞ tr tr.source := by
        have hg := (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, TorusModel n))
          (chart_mem_atlas _ z₁.torus) (chart_mem_atlas _ z₂.torus)).1
        simpa [contDiffGroupoid, contDiffPregroupoid, ModelWithCorners.range_eq_univ] using hg
      have hcd : ContDiffAt ℝ ∞ tr y₁ := hcomp.contDiffAt (tr.open_source.mem_nhds hmem)
      exact hcd.differentiableAt (by exact_mod_cast le_top)
    have hf := hdiff.hasFDerivAt
    rwa [← fderivWithin_univ, ← ModelWithCorners.range_eq_univ (I := 𝓘(ℝ, TorusModel n)),
      ← tangentCoordChange_def, htc] at hf
  have hd2 : HasFDerivAt
      (extChartAt 𝓘(ℝ, E) z₂.pt ∘ (extChartAt 𝓘(ℝ, E) z₁.pt).symm)
      (tangentCoordChange 𝓘(ℝ, E) z₁.pt z₂.pt z.pt) y₂ := by
    have hdiff : DifferentiableAt ℝ
        (extChartAt 𝓘(ℝ, E) z₂.pt ∘ (extChartAt 𝓘(ℝ, E) z₁.pt).symm) y₂ := by
      set tr := (chartAt E z₁.pt).symm.trans (chartAt E z₂.pt)
      have hmem : y₂ ∈ tr.source := by
        refine ⟨(chartAt E z₁.pt).map_source hx1, ?_⟩
        change (chartAt E z₁.pt).symm ((chartAt E z₁.pt) z.pt) ∈ (chartAt E z₂.pt).source
        rw [(chartAt E z₁.pt).left_inv hx1]
        exact hx2
      have hcomp : ContDiffOn ℝ ∞ tr tr.source := by
        have hg := (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E))
          (chart_mem_atlas _ z₁.pt) (chart_mem_atlas _ z₂.pt)).1
        simpa [contDiffGroupoid, contDiffPregroupoid, ModelWithCorners.range_eq_univ] using hg
      have hcd : ContDiffAt ℝ ∞ tr y₂ := hcomp.contDiffAt (tr.open_source.mem_nhds hmem)
      exact hcd.differentiableAt (by exact_mod_cast le_top)
    have hf := hdiff.hasFDerivAt
    rwa [← fderivWithin_univ, ← ModelWithCorners.range_eq_univ (I := 𝓘(ℝ, E)),
      ← tangentCoordChange_def] at hf
  have hfun_eq : (extChartAt 𝓘(ℝ, LiftModel n E) z₂ ∘ (extChartAt 𝓘(ℝ, LiftModel n E) z₁).symm) =
      fun x : LiftModel n E =>
        ((extChartAt 𝓘(ℝ, TorusModel n) z₂.torus ∘ (extChartAt 𝓘(ℝ, TorusModel n) z₁.torus).symm) x.1,
          (extChartAt 𝓘(ℝ, E) z₂.pt ∘ (extChartAt 𝓘(ℝ, E) z₁.pt).symm) x.2) := by
    funext x
    simp only [Function.comp_apply, extChartAt_apply, extChartAt_symm_eq,
      Torus.extChartAt_symm_eq_proj]
  have hprod : HasFDerivAt
      (extChartAt 𝓘(ℝ, LiftModel n E) z₂ ∘ (extChartAt 𝓘(ℝ, LiftModel n E) z₁).symm)
      (((ContinuousLinearMap.id ℝ (TorusModel n)).comp (ContinuousLinearMap.fst ℝ (TorusModel n) E)).prod
        ((tangentCoordChange 𝓘(ℝ, E) z₁.pt z₂.pt z.pt).comp (ContinuousLinearMap.snd ℝ (TorusModel n) E)))
      (y₁, y₂) := by
    rw [hfun_eq]
    exact (hd1.comp (y₁, y₂) (hasFDerivAt_fst (𝕜 := ℝ))).prod
      (hd2.comp (y₁, y₂) (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hy : extChartAt 𝓘(ℝ, LiftModel n E) z₁ z = (y₁, y₂) := extChartAt_apply z₁ z
  rw [hy, hprod.fderiv]
  rfl

theorem contMDiffOn_mk [IsManifold 𝓘(ℝ, E) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F}
    {f : F → Torus n} {g : F → X}
    (hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, TorusModel n) ∞ f S)
    (hg : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g S) :
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, LiftModel n E) ∞ (fun w => (⟨f w, g w⟩ : LiftTarget n X)) S := by
  intro w hw
  have h1 := (contMDiffWithinAt_iff.mp (hf w hw))
  have h2 := (contMDiffWithinAt_iff.mp (hg w hw))
  rw [contMDiffWithinAt_iff]
  refine ⟨(homeomorph n X).symm.continuous.continuousWithinAt.comp (h1.1.prod h2.1) (mapsTo_univ _ _), ?_⟩
  have hfun : (extChartAt 𝓘(ℝ, LiftModel n E) ⟨f w, g w⟩ ∘ (fun z => (⟨f z, g z⟩ : LiftTarget n X)) ∘
      (extChartAt 𝓘(ℝ, F) w).symm) =
      fun x => ((extChartAt 𝓘(ℝ, TorusModel n) (f w) ∘ f ∘ (extChartAt 𝓘(ℝ, F) w).symm) x,
        (extChartAt 𝓘(ℝ, E) (g w) ∘ g ∘ (extChartAt 𝓘(ℝ, F) w).symm) x) := by
    funext x
    simp only [Function.comp_apply, extChartAt_apply]
  rw [hfun]
  exact h1.2.prod h2.2

theorem hasMFDerivAt_mk [IsManifold 𝓘(ℝ, E) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : F}
    {f : F → Torus n} {g : F → X}
    {df : F →L[ℝ] TorusModel n} {dg : F →L[ℝ] E}
    (hf : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, TorusModel n) f w df)
    (hg : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) g w dg) :
    HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, LiftModel n E) (fun z => (⟨f z, g z⟩ : LiftTarget n X)) w (df.prod dg) := by
  refine ⟨(homeomorph n X).symm.continuous.continuousAt.comp (hf.1.prod hg.1), ?_⟩
  have hfun : writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, LiftModel n E) w (fun z => (⟨f z, g z⟩ : LiftTarget n X)) =
      fun x => (writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, TorusModel n) w f x,
        writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, E) w g x) := by
    funext x
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_apply]
  rw [hfun]
  exact hf.2.prod hg.2

theorem contMDiff_torus [IsManifold 𝓘(ℝ, E) ∞ X] :
    ContMDiff 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, TorusModel n) ∞ (LiftTarget.torus : LiftTarget n X → Torus n) := by
  intro z₀
  rw [contMDiffAt_iff]
  refine ⟨continuous_fst.continuousAt.comp (homeomorph n X).continuous.continuousAt, ?_⟩
  have hfun : (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus ∘ LiftTarget.torus ∘
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).symm) =
      fun q : LiftModel n E => extChartAt 𝓘(ℝ, TorusModel n) z₀.torus (Torus.proj n q.1) := by
    funext q
    simp only [Function.comp_apply, extChartAt_symm_eq]
  rw [hfun, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  obtain ⟨k, hev⟩ := Torus.chartAt_proj_eventuallyEq z₀.torus (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus z₀.torus)
    (by
      rw [← Torus.extChartAt_symm_eq_proj, (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus).left_inv (mem_extChartAt_source _)]
      exact mem_chart_source _ _)
  have hev' : (fun q : LiftModel n E => extChartAt 𝓘(ℝ, TorusModel n) z₀.torus (Torus.proj n q.1)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, LiftModel n E) z₀ z₀)]
      fun q : LiftModel n E => q.1 + k := by
    rw [extChartAt_apply]
    exact (continuous_fst.continuousAt (x := (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus z₀.torus,
      extChartAt 𝓘(ℝ, E) z₀.pt z₀.pt))).eventually hev
  exact ((contDiff_fst.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev'

theorem contMDiff_pt [IsManifold 𝓘(ℝ, E) ∞ X] :
    ContMDiff 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, E) ∞ (LiftTarget.pt : LiftTarget n X → X) := by
  intro z₀
  rw [contMDiffAt_iff]
  refine ⟨continuous_snd.continuousAt.comp (homeomorph n X).continuous.continuousAt, ?_⟩
  have hfun : (extChartAt 𝓘(ℝ, E) z₀.pt ∘ LiftTarget.pt ∘
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).symm) =
      fun q : LiftModel n E => extChartAt 𝓘(ℝ, E) z₀.pt ((extChartAt 𝓘(ℝ, E) z₀.pt).symm q.2) := by
    funext q
    simp only [Function.comp_apply, extChartAt_symm_eq]
  rw [hfun, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hev : (fun q : LiftModel n E => extChartAt 𝓘(ℝ, E) z₀.pt ((extChartAt 𝓘(ℝ, E) z₀.pt).symm q.2)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, LiftModel n E) z₀ z₀)]
      fun q : LiftModel n E => q.2 := by
    rw [extChartAt_apply]
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt).mem_nhds (mem_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt))] with q hq
    exact (extChartAt 𝓘(ℝ, E) z₀.pt).right_inv hq
  exact contDiff_snd.contDiffAt.congr_of_eventuallyEq hev

theorem hasMFDerivAt_pt [IsManifold 𝓘(ℝ, E) ∞ X] (z₀ : LiftTarget n X) :
    HasMFDerivAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, E) (LiftTarget.pt : LiftTarget n X → X) z₀
      (ContinuousLinearMap.snd ℝ (TorusModel n) E) := by
  refine ⟨continuous_snd.continuousAt.comp (homeomorph n X).continuous.continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hev : writtenInExtChartAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, E) z₀ LiftTarget.pt =ᶠ[𝓝 (extChartAt 𝓘(ℝ, LiftModel n E) z₀ z₀)]
      fun q : LiftModel n E => q.2 := by
    rw [extChartAt_apply]
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt).mem_nhds (mem_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt))] with q hq
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_symm_eq]
    exact (extChartAt 𝓘(ℝ, E) z₀.pt).right_inv hq
  exact (hasFDerivAt_snd (𝕜 := ℝ)).congr_of_eventuallyEq hev

theorem contMDiff_mk_right [IsManifold 𝓘(ℝ, E) ∞ X] (p₀ : Torus n) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LiftModel n E) ∞ (fun x : X => (⟨p₀, x⟩ : LiftTarget n X)) := by
  intro x₀
  rw [contMDiffAt_iff]
  refine ⟨((homeomorph n X).symm.continuous.comp (continuous_const.prod_mk continuous_id)).continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hev : (extChartAt 𝓘(ℝ, LiftModel n E) ⟨p₀, x₀⟩ ∘ (fun x : X => (⟨p₀, x⟩ : LiftTarget n X)) ∘
      (extChartAt 𝓘(ℝ, E) x₀).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x₀ x₀)]
      fun y : E => (extChartAt 𝓘(ℝ, TorusModel n) p₀ p₀, y) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℝ, E)) x₀)] with y hy
    simp only [Function.comp_apply, extChartAt_apply]
    exact Prod.ext rfl ((extChartAt 𝓘(ℝ, E) x₀).right_inv hy)
  exact (contDiff_const.prod contDiff_id).contDiffAt.congr_of_eventuallyEq hev

end LiftTarget

/-! ### 2. Smooth lifted Hamiltonian `liftH` and Hamiltonian vector field `liftHamField` -/

section LiftedData

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X} {n : ℕ}
  (σ : AN.FloerHamiltonianSimplex M.symp n)

/-- Lifted time-and-simplex Hamiltonian `LiftTarget n X → ℝ`. -/
def liftH (z : LiftTarget n X) : ℝ :=
  σ.hamiltonian (Torus.torusSimplex n z.torus) z.pt (Torus.yCoord z.torus).val

/-- Chart representation of `liftH` on `TorusModel n × (extChartAt x₀).target`. -/
def chartLiftH (x₀ : X) (q : LiftModel n E) : ℝ :=
  liftH σ ⟨Torus.proj n q.1, (extChartAt 𝓘(ℝ, E) x₀).symm q.2⟩

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_chartLiftH (x₀ : X) :
    ContDiffOn ℝ ∞ (chartLiftH σ x₀) (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  letI := M.symp.manifold
  obtain ⟨F, hF_smooth, hF_eq⟩ := σ.hamiltonian_smooth
  have h1 : ContMDiffOn 𝓘(ℝ, LiftModel n E) (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
      (fun q : LiftModel n E =>
        ((Torus.torusSimplex n (Torus.proj n q.1)).val,
          ((extChartAt 𝓘(ℝ, E) x₀).symm q.2, Torus.dyL n q.1)))
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
    have hsimp : ContMDiff 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun q : LiftModel n E => (Torus.torusSimplex n (Torus.proj n q.1)).val) :=
      (Torus.contMDiff_torusSimplex_val n).comp ((Torus.contMDiff_proj n).comp contDiff_fst.contMDiff)
    have hpt : ContMDiffOn 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, E) ∞
        (fun q : LiftModel n E => (extChartAt 𝓘(ℝ, E) x₀).symm q.2)
        (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).comp
        contDiff_snd.contMDiff.contMDiffOn (fun _ hq => hq.2)
    have hdy : ContMDiff 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, ℝ) ∞
        (fun q : LiftModel n E => Torus.dyL n q.1) :=
      ((Torus.dyL n).contDiff.comp contDiff_fst).contMDiff
    exact hsimp.contMDiffOn.prod_mk (hpt.prod_mk hdy.contMDiffOn)
  have hcomp : ContMDiffOn 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, ℝ) ∞
      (fun q : LiftModel n E =>
        F ((Torus.torusSimplex n (Torus.proj n q.1)).val,
          ((extChartAt 𝓘(ℝ, E) x₀).symm q.2, Torus.dyL n q.1)))
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
    hF_smooth.comp h1 (fun q _ => ⟨(Torus.torusSimplex n (Torus.proj n q.1)).property, trivial⟩)
  have heq : (fun q : LiftModel n E =>
      F ((Torus.torusSimplex n (Torus.proj n q.1)).val,
        ((extChartAt 𝓘(ℝ, E) x₀).symm q.2, Torus.dyL n q.1))) = chartLiftH σ x₀ := by
    funext q
    rw [hF_eq]
    rfl
  rw [heq] at hcomp
  exact contMDiffOn_iff_contDiffOn.mp hcomp

omit [FiniteDimensional ℝ E] in
theorem contMDiff_liftH :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, ℝ) ∞ (liftH σ) := by
  letI := M.symp.manifold
  intro z₀
  rw [contMDiffAt_iff]
  have hcd := (contDiffOn_chartLiftH σ z₀.pt).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt)).mem_nhds
      (x := (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus z₀.torus, extChartAt 𝓘(ℝ, E) z₀.pt z₀.pt))
      ⟨trivial, mem_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt⟩)
  have hfun : (liftH σ ∘ (extChartAt 𝓘(ℝ, LiftModel n E) z₀).symm) = chartLiftH σ z₀.pt := by
    funext q
    simp only [Function.comp_apply, LiftTarget.extChartAt_symm_eq, chartLiftH]
  have hcont : ContinuousAt (liftH σ) z₀ := by
    have hcd0 : ContDiffAt ℝ ∞ (chartLiftH σ z₀.pt) (extChartAt 𝓘(ℝ, LiftModel n E) z₀ z₀) := by
      rw [LiftTarget.extChartAt_apply]
      exact hcd
    have h1 := hcd0.continuousAt.comp (continuousAt_extChartAt (I := 𝓘(ℝ, LiftModel n E)) z₀)
    refine h1.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, LiftModel n E)) z₀] with z hz
    have hleft := (extChartAt 𝓘(ℝ, LiftModel n E) z₀).left_inv hz
    change chartLiftH σ z₀.pt (extChartAt 𝓘(ℝ, LiftModel n E) z₀ z) = liftH σ z
    rw [← hfun]
    simp only [Function.comp_apply, hleft]
  refine ⟨hcont, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_id,
    ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  rw [hfun, LiftTarget.extChartAt_apply]
  exact hcd

omit [FiniteDimensional ℝ E] in
theorem mfderiv_liftH_chart (x₀ : X) (q : LiftModel n E)
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : LiftModel n E) :
    letI := M.symp.manifold
    mfderiv 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, ℝ) (liftH σ)
      ⟨Torus.proj n q.1, (extChartAt 𝓘(ℝ, E) x₀).symm q.2⟩ (v.1, psi x₀ q.2 v.2) =
      fderiv ℝ (chartLiftH σ x₀) q v := by
  letI := M.symp.manifold
  have hg1 : HasMFDerivAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, TorusModel n)
      (fun r : LiftModel n E => Torus.proj n r.1) q
      (ContinuousLinearMap.fst ℝ (TorusModel n) E) := by
    have h := (Torus.hasMFDerivAt_proj n q.1).comp q (hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt
    simpa using h
  have hg2 : HasMFDerivAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, E)
      (fun r : LiftModel n E => (extChartAt 𝓘(ℝ, E) x₀).symm r.2) q
      ((psi x₀ q.2).comp (ContinuousLinearMap.snd ℝ (TorusModel n) E)) := by
    have hsym : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm q.2 :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds hq)).mdifferentiableAt
        (by exact_mod_cast le_top)
    exact hsym.hasMFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt
  have hg : HasMFDerivAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, LiftModel n E)
      (fun r : LiftModel n E => (⟨Torus.proj n r.1, (extChartAt 𝓘(ℝ, E) x₀).symm r.2⟩ : LiftTarget n X)) q
      ((ContinuousLinearMap.fst ℝ (TorusModel n) E).prod
        ((psi x₀ q.2).comp (ContinuousLinearMap.snd ℝ (TorusModel n) E))) :=
    LiftTarget.hasMFDerivAt_mk hg1 hg2
  have hH : MDifferentiableAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, ℝ) (liftH σ)
      ⟨Torus.proj n q.1, (extChartAt 𝓘(ℝ, E) x₀).symm q.2⟩ :=
    (contMDiff_liftH σ _).mdifferentiableAt (by exact_mod_cast le_top)
  have hcomp := hH.hasMFDerivAt.comp q hg
  have hfd : HasFDerivAt (chartLiftH σ x₀) _ q := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  rw [hfd.fderiv]
  rfl

/-- Fiberwise `X`-component of the lifted almost complex structure. -/
def liftJ_X (z : LiftTarget n X) : TangentSpace 𝓘(ℝ, E) z.pt →L[ℝ] TangentSpace 𝓘(ℝ, E) z.pt :=
  (σ.almostComplex (Torus.torusSimplex n z.torus)).endo z.pt

/-- Fiberwise Hamiltonian vector field `X_{H(p, y)}` on `X`. -/
def liftHamField (z : LiftTarget n X) : TangentSpace 𝓘(ℝ, E) z.pt :=
  AN.hamiltonianField M.symp
    (fun q => σ.hamiltonian (Torus.torusSimplex n z.torus) q (Torus.yCoord z.torus).val) z.pt

/-- Chart representation of `liftHamField` in `extChartAt x₀`. -/
def chartLiftHamField (x₀ : X) (q : LiftModel n E) : E :=
  (chartSympForm M x₀ q.2).inverse
    ((fderiv ℝ (chartLiftH σ x₀) q).comp (ContinuousLinearMap.inr ℝ (TorusModel n) E))

theorem contDiffOn_chartLiftHamField (x₀ : X) :
    ContDiffOn ℝ ∞ (chartLiftHamField σ x₀) (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  letI := M.symp.manifold
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := extChartAt 𝓘(ℝ, E) x₀
  have hopen : IsOpen c.target := isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀
  have hopenP : IsOpen (univ ×ˢ c.target : Set (LiftModel n E)) := isOpen_univ.prod hopen
  have hB : ContDiffOn ℝ ∞ (chartSympForm M x₀) c.target := contDiffOn_chartSympForm M x₀
  have hg : ContDiffOn ℝ ∞ (chartLiftH σ x₀) (univ ×ˢ c.target) := contDiffOn_chartLiftH σ x₀
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨L, hL⟩ := chartSympForm_invertible M x₀ q.2 hq.2
  have h1 : ContDiffAt ℝ ∞ (fun r : LiftModel n E => (chartSympForm M x₀ r.2).inverse) q := by
    have hinv := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) L
    rw [hL] at hinv
    exact (hinv.comp q.2 (hB.contDiffAt (hopen.mem_nhds hq.2))).comp q contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun r : LiftModel n E =>
      (fderiv ℝ (chartLiftH σ x₀) r).comp (ContinuousLinearMap.inr ℝ (TorusModel n) E)) q := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (chartLiftH σ x₀)) q :=
      (hg.contDiffAt (hopenP.mem_nhds hq)).fderiv_right (by exact_mod_cast le_rfl)
    exact (ContinuousLinearMap.compL ℝ E (LiftModel n E) ℝ).flip (ContinuousLinearMap.inr ℝ (TorusModel n) E)
      |>.contDiff.contDiffAt.comp q hfd
  exact h1.clm_apply h2

theorem chartLiftHamField_eq_tangentCoordChange (x₀ : X) (q : LiftModel n E)
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    letI := M.symp.manifold
    chartLiftHamField σ x₀ q =
      tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm q.2) x₀
        ((extChartAt 𝓘(ℝ, E) x₀).symm q.2)
        (liftHamField σ ⟨Torus.proj n q.1, (extChartAt 𝓘(ℝ, E) x₀).symm q.2⟩) := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) x₀
  set z : LiftTarget n X := ⟨Torus.proj n q.1, c.symm q.2⟩
  set v : TangentSpace 𝓘(ℝ, E) z.pt := liftHamField σ z
  set w : E := tangentCoordChange 𝓘(ℝ, E) z.pt x₀ z.pt v
  have hsw : psi x₀ q.2 w = v := psi_coord x₀ q.2 hq v
  have hslice_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x : X => σ.hamiltonian (Torus.torusSimplex n z.torus) x (Torus.yCoord z.torus).val) :=
    (contMDiff_liftH σ).comp (LiftTarget.contMDiff_mk_right z.torus)
  have hBw : chartSympForm M x₀ q.2 w =
      (fderiv ℝ (chartLiftH σ x₀) q).comp (ContinuousLinearMap.inr ℝ (TorusModel n) E) := by
    have hopenP : IsOpen (univ ×ˢ c.target : Set (LiftModel n E)) :=
      isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀)
    have hgd : DifferentiableAt ℝ (chartLiftH σ x₀) q :=
      ((contDiffOn_chartLiftH σ x₀).contDiffAt (hopenP.mem_nhds ⟨trivial, hq⟩)).differentiableAt
        (by exact_mod_cast le_top)
    have hinr : HasFDerivAt (fun y : E => (q.1, y)) (ContinuousLinearMap.inr ℝ (TorusModel n) E) q.2 := by
      simpa using (hasFDerivAt_const q.1 q.2).prod (hasFDerivAt_id q.2)
    have hcomp_deriv :
        (fderiv ℝ (chartLiftH σ x₀) q).comp (ContinuousLinearMap.inr ℝ (TorusModel n) E) =
          fderiv ℝ ((fun x : X => σ.hamiltonian (Torus.torusSimplex n z.torus) x
            (Torus.yCoord z.torus).val) ∘ c.symm) q.2 :=
      (hgd.hasFDerivAt.comp q.2 hinr).fderiv.symm
    rw [hcomp_deriv]
    refine ContinuousLinearMap.ext fun b => ?_
    rw [chartSympForm_apply, hsw]
    dsimp only [v, liftHamField]
    rw [AN.hamiltonianField_spec]
    exact (fderiv_chart _ hslice_smooth x₀ q.2 hq b).symm
  obtain ⟨L, hL⟩ := chartSympForm_invertible M x₀ q.2 hq
  unfold chartLiftHamField
  rw [← hBw, ← hL, ContinuousLinearMap.inverse_equiv]
  exact L.symm_apply_apply w

/-- Chart representation of `liftJ_X` on `TorusModel n × (extChartAt x₀).target`. -/
def chartLiftJ_X (x₀ : X) (q : LiftModel n E) : E →L[ℝ] E :=
  letI := M.symp.manifold
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm q.2
  (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp
    ((liftJ_X σ ⟨Torus.proj n q.1, x⟩).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x))

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_chartLiftJ_X_apply (x₀ : X) :
    ContDiffOn ℝ ∞ (fun p : LiftModel n E × E => chartLiftJ_X σ x₀ p.1 p.2)
      ((univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) ×ˢ univ) := by
  letI := M.symp.manifold
  obtain ⟨F, hF_smooth, hF_eq⟩ := σ.complex_smooth
  set c := extChartAt 𝓘(ℝ, E) x₀
  set cT := extChartAt 𝓘(ℝ, E).tangent (⟨x₀, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
  have h1 : ContMDiffOn 𝓘(ℝ, LiftModel n E × E) (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E).tangent) ∞
      (fun p : LiftModel n E × E =>
        ((Torus.torusSimplex n (Torus.proj n p.1.1)).val, cT.symm (p.1.2, p.2)))
      ((univ ×ˢ c.target) ×ˢ univ) := by
    have hsimp : ContMDiff 𝓘(ℝ, LiftModel n E × E) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : LiftModel n E × E => (Torus.torusSimplex n (Torus.proj n p.1.1)).val) :=
      (Torus.contMDiff_torusSimplex_val n).comp
        ((Torus.contMDiff_proj n).comp (contDiff_fst.comp contDiff_fst).contMDiff)
    have htb : ContMDiffOn 𝓘(ℝ, LiftModel n E × E) 𝓘(ℝ, E).tangent ∞
        (fun p : LiftModel n E × E => cT.symm (p.1.2, p.2))
        ((univ ×ˢ c.target) ×ˢ univ) := by
      have hmap : ContMDiff 𝓘(ℝ, LiftModel n E × E) 𝓘(ℝ, E × E) ∞
          (fun p : LiftModel n E × E => ((p.1.2, p.2) : E × E)) :=
        ((contDiff_snd.comp contDiff_fst).prod contDiff_snd).contMDiff
      have hsrc : ∀ p ∈ ((univ ×ˢ c.target) ×ˢ (univ : Set E) : Set (LiftModel n E × E)),
          ((p.1.2, p.2) : E × E) ∈ cT.target := by
        intro p hp
        set x : X := c.symm p.1.2
        have hx1' : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := c.map_target hp.1.2
        have hx2' : x ∈ (extChartAt 𝓘(ℝ, E) x).source := mem_extChartAt_source x
        have hx1 : x ∈ (chartAt E x₀).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
        let w : TangentBundle 𝓘(ℝ, E) X :=
          ⟨x, tangentCoordChange 𝓘(ℝ, E) x₀ x x p.2⟩
        have hw_src : w ∈ cT.source := by
          rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
          exact hx1
        have hw_val : cT w = (p.1.2, p.2) := by
          apply Prod.ext
          · exact c.right_inv hp.1.2
          · change tangentCoordChange 𝓘(ℝ, E) x x₀ x (tangentCoordChange 𝓘(ℝ, E) x₀ x x p.2) = p.2
            have hcomp : tangentCoordChange 𝓘(ℝ, E) x x₀ x (tangentCoordChange 𝓘(ℝ, E) x₀ x x p.2) =
                tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x p.2 :=
              tangentCoordChange_comp (I := 𝓘(ℝ, E)) ⟨⟨hx1', hx2'⟩, hx1'⟩
            rw [hcomp, tangentCoordChange_self (I := 𝓘(ℝ, E)) hx1']
        rw [← hw_val]
        exact cT.map_source hw_src
      exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E).tangent) (n := ∞)
        (⟨x₀, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)).comp hmap.contMDiffOn hsrc
    exact hsimp.contMDiffOn.prod_mk htb
  have hcomp : ContMDiffOn 𝓘(ℝ, LiftModel n E × E) 𝓘(ℝ, E).tangent ∞
      (fun p : LiftModel n E × E =>
        F ((Torus.torusSimplex n (Torus.proj n p.1.1)).val, cT.symm (p.1.2, p.2)))
      ((univ ×ˢ c.target) ×ˢ univ) :=
    hF_smooth.comp h1 (fun p _ => ⟨(Torus.torusSimplex n (Torus.proj n p.1.1)).property, trivial⟩)
  have hchart : ContMDiffOn 𝓘(ℝ, LiftModel n E × E) 𝓘(ℝ, E × E) ∞
      (fun p : LiftModel n E × E =>
        cT (F ((Torus.torusSimplex n (Torus.proj n p.1.1)).val, cT.symm (p.1.2, p.2))))
      ((univ ×ˢ c.target) ×ˢ univ) := by
    have hext : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) ∞ cT cT.source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt (I := 𝓘(ℝ, E).tangent) (n := ∞)
        (x := (⟨x₀, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X))
    refine hext.comp hcomp fun p hp => ?_
    change F ((Torus.torusSimplex n (Torus.proj n p.1.1)).val, cT.symm (p.1.2, p.2)) ∈ cT.source
    have hmem : cT.symm (p.1.2, p.2) =
        (⟨c.symm p.1.2, tangentCoordChange 𝓘(ℝ, E) x₀ (c.symm p.1.2) (c.symm p.1.2) p.2⟩ :
          TangentBundle 𝓘(ℝ, E) X) := rfl
    rw [hmem, hF_eq]
    rw [extChartAt_source, TangentBundle.mem_chart_source_iff, ← extChartAt_source 𝓘(ℝ, E)]
    exact c.map_target hp.1.2
  have hsnd : ContDiffOn ℝ ∞
      (fun p : LiftModel n E × E =>
        (cT (F ((Torus.torusSimplex n (Torus.proj n p.1.1)).val, cT.symm (p.1.2, p.2)))).2)
      ((univ ×ˢ c.target) ×ˢ univ) :=
    contDiffOn_snd.comp (contMDiffOn_iff_contDiffOn.mp hchart) (mapsTo_univ _ _)
  refine hsnd.congr fun p _ => ?_
  have hmem : cT.symm (p.1.2, p.2) =
      (⟨c.symm p.1.2, tangentCoordChange 𝓘(ℝ, E) x₀ (c.symm p.1.2) (c.symm p.1.2) p.2⟩ :
        TangentBundle 𝓘(ℝ, E) X) := rfl
  rw [hmem, hF_eq]
  rfl

/-- Fiberwise lifted almost complex endomorphism on `LiftTarget n X`. -/
def liftEndo (z : LiftTarget n X) :
    TangentSpace 𝓘(ℝ, LiftModel n E) z →L[ℝ] TangentSpace 𝓘(ℝ, LiftModel n E) z :=
  ((Torus.torusEndo n z.torus).comp (ContinuousLinearMap.fst ℝ (TorusModel n) E)).prod
    ((liftJ_X σ z).comp (ContinuousLinearMap.snd ℝ (TorusModel n) E) +
      ((Torus.dxL n).comp (ContinuousLinearMap.fst ℝ (TorusModel n) E)).smulRight (liftHamField σ z) -
      ((Torus.dyL n).comp (ContinuousLinearMap.fst ℝ (TorusModel n) E)).smulRight
        (liftJ_X σ z (liftHamField σ z)))

omit [FiniteDimensional ℝ E] in
theorem liftEndo_apply (z : LiftTarget n X) (v : LiftModel n E) :
    liftEndo σ z v =
      (Torus.torusEndo n z.torus v.1,
        liftJ_X σ z v.2 + Torus.dxL n v.1 • liftHamField σ z -
          Torus.dyL n v.1 • liftJ_X σ z (liftHamField σ z)) := rfl

omit [FiniteDimensional ℝ E] in
theorem liftEndo_sq (z : LiftTarget n X) (v : LiftModel n E) :
    liftEndo σ z (liftEndo σ z v) = -v := by
  rw [liftEndo_apply, liftEndo_apply]
  apply Prod.ext
  · exact Torus.torusEndo_sq n z.torus v.1
  · change liftJ_X σ z (liftJ_X σ z v.2 + Torus.dxL n v.1 • liftHamField σ z -
        Torus.dyL n v.1 • liftJ_X σ z (liftHamField σ z)) +
      Torus.dxL n (Torus.torusEndo n z.torus v.1) • liftHamField σ z -
      Torus.dyL n (Torus.torusEndo n z.torus v.1) • liftJ_X σ z (liftHamField σ z) = -v.2
    unfold liftJ_X
    rw [Torus.dxL_torusEndo, Torus.dyL_torusEndo, map_sub, map_add, _root_.map_smul, _root_.map_smul,
      (σ.almostComplex (Torus.torusSimplex n z.torus)).sq,
      (σ.almostComplex (Torus.torusSimplex n z.torus)).sq]
    module

/-- Local chart expression for the tangent-bundle map induced by `liftEndo`. -/
def chartLiftEndo (x₀ : X) (p : LiftModel n E × LiftModel n E) :
    LiftModel n E × LiftModel n E :=
  (p.1, (Torus.torusEndo n (Torus.proj n p.1.1) p.2.1,
    chartLiftJ_X σ x₀ p.1 p.2.2 +
      Torus.dxL n p.2.1 • chartLiftHamField σ x₀ p.1 -
      Torus.dyL n p.2.1 • chartLiftJ_X σ x₀ p.1 (chartLiftHamField σ x₀ p.1)))

private theorem contDiffOn_linear_comb {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {S : Set F}
    {f₁ f₂ f₃ : F → G} {a b : F → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ S) (hf₂ : ContDiffOn ℝ ∞ f₂ S) (hf₃ : ContDiffOn ℝ ∞ f₃ S)
    (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) :
    ContDiffOn ℝ ∞ (fun p => f₁ p + a p • f₂ p - b p • f₃ p) S :=
  (hf₁.add (ha.smul hf₂)).sub (hb.smul hf₃)

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_chartLiftEndo_tor (S : Set (LiftModel n E × LiftModel n E)) :
    ContDiffOn ℝ ∞
      (fun p : LiftModel n E × LiftModel n E => Torus.torusEndo n (Torus.proj n p.1.1) p.2.1) S := by
  have hpair : ContDiff ℝ ∞ (fun p : LiftModel n E × LiftModel n E => (p.1.1, p.2.1)) :=
    (contDiff_fst.comp contDiff_fst).prod (contDiff_fst.comp contDiff_snd)
  exact ((Torus.contDiff_torusEndo_proj_apply n).comp hpair).contDiffOn

private theorem contDiffOn_comp_pair {A B C D : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : B → C → D} {s : Set A} {t : Set (B × C)}
    {g₁ : A → B} {g₂ : A → C}
    (hF : ContDiffOn ℝ ∞ (fun p : B × C => F p.1 p.2) t)
    (hg₁ : ContDiffOn ℝ ∞ g₁ s) (hg₂ : ContDiffOn ℝ ∞ g₂ s)
    (hst : ∀ a ∈ s, (g₁ a, g₂ a) ∈ t) :
    ContDiffOn ℝ ∞ (fun a => F (g₁ a) (g₂ a)) s :=
  hF.comp (hg₁.prod hg₂) hst

omit [FiniteDimensional ℝ E] in
private theorem contDiffOn_chartLiftEndo_J (x₀ : X) (S : Set (LiftModel n E × LiftModel n E))
    (hS : ∀ p ∈ S, p.1.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffOn ℝ ∞ (fun p : LiftModel n E × LiftModel n E => chartLiftJ_X σ x₀ p.1 p.2.2) S :=
  contDiffOn_comp_pair (F := fun q u => chartLiftJ_X σ x₀ q u)
    (contDiffOn_chartLiftJ_X_apply σ x₀)
    contDiff_fst.contDiffOn
    (contDiff_snd.comp contDiff_snd).contDiffOn
    (fun p hp => ⟨⟨trivial, hS p hp⟩, trivial⟩)

private theorem contDiffOn_chartLiftEndo_X (x₀ : X) (S : Set (LiftModel n E × LiftModel n E))
    (hS : ∀ p ∈ S, p.1.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffOn ℝ ∞ (fun p : LiftModel n E × LiftModel n E => chartLiftHamField σ x₀ p.1) S :=
  (contDiffOn_chartLiftHamField σ x₀).comp contDiff_fst.contDiffOn (fun p hp => ⟨trivial, hS p hp⟩)

private theorem contDiffOn_chartLiftEndo_JX (x₀ : X) (S : Set (LiftModel n E × LiftModel n E))
    (hS : ∀ p ∈ S, p.1.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffOn ℝ ∞
      (fun p : LiftModel n E × LiftModel n E => chartLiftJ_X σ x₀ p.1 (chartLiftHamField σ x₀ p.1)) S :=
  contDiffOn_comp_pair (F := fun q u => chartLiftJ_X σ x₀ q u)
    (contDiffOn_chartLiftJ_X_apply σ x₀)
    contDiff_fst.contDiffOn
    (contDiffOn_chartLiftEndo_X σ x₀ S hS)
    (fun p hp => ⟨⟨trivial, hS p hp⟩, trivial⟩)

private theorem contDiffOn_chartLiftEndo_fib (x₀ : X) (S : Set (LiftModel n E × LiftModel n E))
    (hS : ∀ p ∈ S, p.1.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffOn ℝ ∞
      (fun p : LiftModel n E × LiftModel n E =>
        chartLiftJ_X σ x₀ p.1 p.2.2 +
          Torus.dxL n p.2.1 • chartLiftHamField σ x₀ p.1 -
          Torus.dyL n p.2.1 • chartLiftJ_X σ x₀ p.1 (chartLiftHamField σ x₀ p.1)) S :=
  contDiffOn_linear_comb
    (contDiffOn_chartLiftEndo_J σ x₀ S hS)
    (contDiffOn_chartLiftEndo_X σ x₀ S hS)
    (contDiffOn_chartLiftEndo_JX σ x₀ S hS)
    ((Torus.dxL n).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    ((Torus.dyL n).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffOn

theorem contDiffOn_chartLiftEndo_set (x₀ : X) (S : Set (LiftModel n E × LiftModel n E))
    (hS : ∀ p ∈ S, p.1.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffOn ℝ ∞ (chartLiftEndo σ x₀) S := by
  have hp1 : ContDiffOn ℝ ∞ (fun p : LiftModel n E × LiftModel n E => p.1) S :=
    contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞
      (fun p : LiftModel n E × LiftModel n E => (chartLiftEndo σ x₀ p).2) S :=
    (contDiffOn_chartLiftEndo_tor S).prod (contDiffOn_chartLiftEndo_fib σ x₀ S hS)
  exact hp1.prod hsnd

theorem contDiffOn_chartLiftEndo (z₀ : LiftTarget n X) :
    ContDiffOn ℝ ∞ (chartLiftEndo σ z₀.pt)
      ((extChartAt 𝓘(ℝ, LiftModel n E) z₀).target ×ˢ univ) :=
  contDiffOn_chartLiftEndo_set σ z₀.pt _ fun p hp => by
    have h1 := hp.1
    rw [LiftTarget.extChartAt_target_eq] at h1
    exact h1.2

theorem chart_liftEndo_eq (v₀ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X))
    (p : LiftModel n E × LiftModel n E)
    (hp : p.1 ∈ (extChartAt 𝓘(ℝ, LiftModel n E) v₀.1).target) :
    letI := M.symp.manifold
    extChartAt 𝓘(ℝ, LiftModel n E).tangent
        (⟨v₀.1, liftEndo σ v₀.1 v₀.2⟩ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X))
        ⟨((extChartAt 𝓘(ℝ, LiftModel n E).tangent v₀).symm p).1,
          liftEndo σ ((extChartAt 𝓘(ℝ, LiftModel n E).tangent v₀).symm p).1
            ((extChartAt 𝓘(ℝ, LiftModel n E).tangent v₀).symm p).2⟩ =
      chartLiftEndo σ v₀.1.pt p := by
  letI := M.symp.manifold
  set z₀ := v₀.1
  set c := extChartAt 𝓘(ℝ, E) z₀.pt
  set cZ := extChartAt 𝓘(ℝ, LiftModel n E) z₀
  set z : LiftTarget n X := cZ.symm p.1
  have hp' : p.1.1 ∈ (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus).target ∧ p.1.2 ∈ c.target := by
    rwa [LiftTarget.extChartAt_target_eq] at hp
  have hp2 : p.1.2 ∈ c.target := hp'.2
  have hz_eq : z = ⟨Torus.proj n p.1.1, c.symm p.1.2⟩ := LiftTarget.extChartAt_symm_eq z₀ p.1
  have hmem_z : z ∈ cZ.source := cZ.map_target hp
  rw [LiftTarget.extChartAt_source_eq] at hmem_z
  have hmem_t1 : z.torus ∈ (chartAt (TorusModel n) z₀.torus).source := by
    rw [← extChartAt_source 𝓘(ℝ, TorusModel n)]
    exact hmem_z.1
  have hmem_t2 : z.torus ∈ (chartAt (TorusModel n) z.torus).source := mem_chart_source _ _
  have hmem_x1 : z.pt ∈ (chartAt E z₀.pt).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact hmem_z.2
  have hmem_x2 : z.pt ∈ (chartAt E z.pt).source := mem_chart_source _ _
  have htc_in : tangentCoordChange 𝓘(ℝ, LiftModel n E) z₀ z z p.2 =
      (p.2.1, tangentCoordChange 𝓘(ℝ, E) z₀.pt z.pt z.pt p.2.2) :=
    LiftTarget.tangentCoordChange_eq z₀ z z hmem_t1 hmem_t2 hmem_x1 hmem_x2 p.2
  have htc_out : ∀ w : LiftModel n E,
      tangentCoordChange 𝓘(ℝ, LiftModel n E) z z₀ z w =
        (w.1, tangentCoordChange 𝓘(ℝ, E) z.pt z₀.pt z.pt w.2) :=
    fun w => LiftTarget.tangentCoordChange_eq z z₀ z hmem_t2 hmem_t1 hmem_x2 hmem_x1 w
  have hinv_id : ∀ u : E,
      tangentCoordChange 𝓘(ℝ, E) z₀.pt z.pt z.pt
        (tangentCoordChange 𝓘(ℝ, E) z.pt z₀.pt z.pt u) = u := by
    intro u
    have h : tangentCoordChange 𝓘(ℝ, E) z₀.pt z.pt z.pt
        (tangentCoordChange 𝓘(ℝ, E) z.pt z₀.pt z.pt u) =
        tangentCoordChange 𝓘(ℝ, E) z.pt z.pt z.pt u :=
      tangentCoordChange_comp (I := 𝓘(ℝ, E))
        ⟨⟨by rwa [extChartAt_source], by rwa [extChartAt_source]⟩, by rwa [extChartAt_source]⟩
    rw [tangentCoordChange_self (I := 𝓘(ℝ, E)) (z := z.pt) (by rwa [extChartAt_source])] at h
    exact h
  have hX : chartLiftHamField σ z₀.pt p.1 =
      tangentCoordChange 𝓘(ℝ, E) z.pt z₀.pt z.pt (liftHamField σ z) := by
    have h := chartLiftHamField_eq_tangentCoordChange σ z₀.pt p.1 hp2
    rw [← hz_eq] at h
    exact h
  have hJ_apply : ∀ u : E,
      chartLiftJ_X σ z₀.pt p.1 u =
        tangentCoordChange 𝓘(ℝ, E) z.pt z₀.pt z.pt
          (liftJ_X σ z (tangentCoordChange 𝓘(ℝ, E) z₀.pt z.pt z.pt u)) := by
    intro u
    unfold chartLiftJ_X
    dsimp only [ContinuousLinearMap.comp_apply]
    have hpt : c.symm p.1.2 = z.pt := by rw [hz_eq]
    have hmk : (⟨Torus.proj n p.1.1, c.symm p.1.2⟩ : LiftTarget n X) = z := hz_eq.symm
    rw [hmk, hpt]
    rfl
  have hJX : chartLiftJ_X σ z₀.pt p.1 (chartLiftHamField σ z₀.pt p.1) =
      tangentCoordChange 𝓘(ℝ, E) z.pt z₀.pt z.pt (liftJ_X σ z (liftHamField σ z)) := by
    rw [hX, hJ_apply, hinv_id]
  apply Prod.ext
  · exact cZ.right_inv hp
  · change tangentCoordChange 𝓘(ℝ, LiftModel n E) z z₀ z
        (liftEndo σ z (tangentCoordChange 𝓘(ℝ, LiftModel n E) z₀ z z p.2)) = _
    rw [htc_in, htc_out, liftEndo_apply]
    apply Prod.ext
    · dsimp only [chartLiftEndo]
      rw [congrArg LiftTarget.torus hz_eq]
    · dsimp only [chartLiftEndo]
      rw [map_sub, map_add, _root_.map_smul, _root_.map_smul, hJX, hJ_apply, hX]

theorem smoothOnTangent_liftEndo :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, LiftModel n E).tangent 𝓘(ℝ, LiftModel n E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X) =>
        (⟨v.1, liftEndo σ v.1 v.2⟩ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X))) := by
  letI := M.symp.manifold
  intro v₀
  set z₀ := v₀.1
  set cZ := extChartAt 𝓘(ℝ, LiftModel n E) z₀
  set cTZ := extChartAt 𝓘(ℝ, LiftModel n E).tangent v₀
  set cTZ' := extChartAt 𝓘(ℝ, LiftModel n E).tangent
    (⟨z₀, liftEndo σ z₀ v₀.2⟩ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X))
  have hp0 : cTZ v₀ ∈ cZ.target ×ˢ (univ : Set (LiftModel n E)) :=
    ⟨mem_extChartAt_target (I := 𝓘(ℝ, LiftModel n E)) z₀, trivial⟩
  have hopen : IsOpen (cZ.target ×ˢ (univ : Set (LiftModel n E))) :=
    (isOpen_extChartAt_target (I := 𝓘(ℝ, LiftModel n E)) z₀).prod isOpen_univ
  have hG_at : ContDiffAt ℝ ∞ (chartLiftEndo σ z₀.pt) (cTZ v₀) :=
    (contDiffOn_chartLiftEndo σ z₀).contDiffAt (hopen.mem_nhds hp0)
  have hev : (cTZ' ∘ (fun v : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X) =>
        (⟨v.1, liftEndo σ v.1 v.2⟩ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X))) ∘ cTZ.symm) =ᶠ[𝓝 (cTZ v₀)]
      chartLiftEndo σ z₀.pt := by
    filter_upwards [hopen.mem_nhds hp0] with p hp
    exact chart_liftEndo_eq σ v₀ p hp.1
  have hcont : ContinuousAt
      (fun v : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X) =>
        (⟨v.1, liftEndo σ v.1 v.2⟩ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X))) v₀ := by
    have h1 : ContinuousAt (cTZ'.symm ∘ chartLiftEndo σ z₀.pt ∘ cTZ) v₀ := by
      have hG0 : chartLiftEndo σ z₀.pt (cTZ v₀) = cTZ' ⟨z₀, liftEndo σ z₀ v₀.2⟩ := by
        have h := chart_liftEndo_eq σ v₀ (cTZ v₀) hp0.1
        rw [cTZ.left_inv (mem_extChartAt_source (I := 𝓘(ℝ, LiftModel n E).tangent) v₀)] at h
        exact h.symm
      have hsym : ContinuousAt cTZ'.symm (chartLiftEndo σ z₀.pt (cTZ v₀)) := by
        rw [hG0]
        exact continuousAt_extChartAt_symm (I := 𝓘(ℝ, LiftModel n E).tangent) _
      exact (hsym.comp hG_at.continuousAt).comp (continuousAt_extChartAt (I := 𝓘(ℝ, LiftModel n E).tangent) v₀)
    refine h1.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, LiftModel n E).tangent) v₀] with v hv
    have hpv : (cTZ v).1 ∈ cZ.target := by
      have hv1 : v.1 ∈ cZ.source := by
        rw [extChartAt_source, TangentBundle.mem_chart_source_iff] at hv
        rwa [extChartAt_source]
      exact cZ.map_source hv1
    have h := chart_liftEndo_eq σ v₀ (cTZ v) hpv
    rw [cTZ.left_inv hv] at h
    have hmem' : (⟨v.1, liftEndo σ v.1 v.2⟩ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X)) ∈ cTZ'.source := by
      rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
      rw [extChartAt_source, TangentBundle.mem_chart_source_iff] at hv
      exact hv
    change cTZ'.symm (chartLiftEndo σ z₀.pt (cTZ v)) = ⟨v.1, liftEndo σ v.1 v.2⟩
    rw [← h, cTZ'.left_inv hmem']
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  exact hG_at.congr_of_eventuallyEq hev

/-- The smooth lifted almost complex structure on `LiftTarget n X`. -/
def liftAC : AN.AlmostComplexStructure 𝓘(ℝ, LiftModel n E) (LiftTarget n X) :=
  letI := M.symp.manifold
  { manifold := inferInstance
    finite := inferInstance
    endo := liftEndo σ
    sq := liftEndo_sq σ
    smooth := fun _ hY => (smoothOnTangent_liftEndo σ).comp hY }

end LiftedData

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.LiftManifold
