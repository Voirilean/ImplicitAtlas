import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Smooth fiberwise operations and parametrized tangent maps on tangent bundles

Provides smooth zero sections, fiberwise scalar multiplication, finite fiberwise sums, and
parametrized tangent maps `(t, ⟨c, v⟩) ↦ ⟨F (t, c), mfderiv (F (t, ·)) c v⟩` for boundaryless
smooth manifolds.
-/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

section FiberOps

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]

/-- Extract smoothness of base and trivialization coordinate from a smooth map into `TangentBundle`. -/
private theorem contMDiffWithinAt_tangent_proj_coord {s : Set M} {g : M → TangentBundle IX X} {p : M}
    (hg : ContMDiffWithinAt IM IX.tangent ∞ g s p) :
    ContMDiffWithinAt IM IX ∞ (fun q => (g q).1) s p ∧
    ContMDiffWithinAt IM 𝓘(ℝ, EX) ∞
      (fun q => (trivializationAt EX (TangentSpace IX) (g p).1 (g q)).2) s p := by
  refine ⟨(Bundle.contMDiff_proj (TangentSpace IX)).contMDiffAt.comp_contMDiffWithinAt p hg, ?_⟩
  let triv := trivializationAt EX (TangentSpace IX) (g p).1
  have hmem : g p ∈ triv.source :=
    mem_baseSet_trivializationAt EX (TangentSpace IX) (g p).1
  have htriv : ContMDiffAt IX.tangent (IX.prod 𝓘(ℝ, EX)) ∞ triv (g p) :=
    (Trivialization.contMDiffOn (IB := IX) (n := ∞) triv).contMDiffAt
      (triv.open_source.mem_nhds hmem)
  exact contMDiffAt_snd.comp_contMDiffWithinAt p (htriv.comp_contMDiffWithinAt p hg)

/-- Explicit coercion from `HX × EX` to `ModelProd HX EX` so `ChartedSpace` resolves to `chartedSpaceSelf`. -/
private def toModelProd {α β : Type*} (z : α × β) : ModelProd α β := z

/-- `toModelProd : HX × EX → ModelProd HX EX` is smooth from `prodChartedSpace` to `chartedSpaceSelf`. -/
private theorem contMDiff_toModelProd :
    ContMDiff (IX.prod 𝓘(ℝ, EX)) IX.tangent ∞ (toModelProd (α := HX) (β := EX)) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨continuous_id.continuousAt, ?_⟩
  have hfun : ∀ w ∈ range (IX.prod 𝓘(ℝ, EX)),
      (extChartAt IX.tangent (toModelProd z) ∘
        toModelProd ∘
        (extChartAt (IX.prod 𝓘(ℝ, EX)) z).symm) w = w := by
    rintro w ⟨⟨u₁, u₂⟩, rfl⟩
    change (IX (IX.symm (IX u₁)), u₂) = (IX u₁, u₂)
    rw [IX.left_inv]
  have hmem : extChartAt (IX.prod 𝓘(ℝ, EX)) z z ∈ range (IX.prod 𝓘(ℝ, EX)) :=
    ⟨z, rfl⟩
  exact contDiffWithinAt_id.congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin hfun) (hfun _ hmem)

/-- Build a smooth map into `TangentBundle` from smooth base and trivialization coordinate. -/
private theorem contMDiffWithinAt_tangent_mk {s : Set M} {base : M → X}
    {v : ∀ q, TangentSpace IX (base q)} {p : M}
    (hbase : ContMDiffWithinAt IM IX ∞ base s p)
    (hcoord : ContMDiffWithinAt IM 𝓘(ℝ, EX) ∞
      (fun q => (trivializationAt EX (TangentSpace IX) (base p) ⟨base q, v q⟩).2) s p) :
    ContMDiffWithinAt IM IX.tangent ∞ (fun q => (⟨base q, v q⟩ : TangentBundle IX X)) s p := by
  let y₀ : TangentBundle IX X := ⟨base p, v p⟩
  let triv := trivializationAt EX (TangentSpace IX) (base p)
  let c := chartAt HX (base p)
  have hbase_triv : base p ∈ triv.baseSet :=
    mem_baseSet_trivializationAt EX (TangentSpace IX) (base p)
  have hy₀_triv : y₀ ∈ triv.source := hbase_triv
  have hbase_c : base p ∈ c.source := mem_chart_source HX (base p)
  have hcb : ContMDiffWithinAt IM IX ∞ (fun q => c (base q)) s p :=
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hbase_c)).comp_contMDiffWithinAt p hbase
  have hpair : ContMDiffWithinAt IM IX.tangent ∞
      (fun q => toModelProd (c (base q), (triv ⟨base q, v q⟩).2)) s p :=
    (contMDiff_toModelProd (IX := IX)).contMDiffAt.comp_contMDiffWithinAt p
      (hcb.prod_mk hcoord)
  have hy₀_src : y₀ ∈ (chartAt (ModelProd HX EX) y₀).source :=
    mem_chart_source (ModelProd HX EX) y₀
  have hch_y₀ : chartAt (ModelProd HX EX) y₀ y₀ = toModelProd (c (base p), (triv y₀).2) := by
    change (c (triv y₀).1, (triv y₀).2) = (c (base p), (triv y₀).2)
    rw [triv.coe_fst hy₀_triv]
  have hsymm : ContMDiffAt IX.tangent IX.tangent ∞ (chartAt (ModelProd HX EX) y₀).symm
      (toModelProd (c (base p), (triv y₀).2)) := by
    have h := (contMDiffOn_chart_symm (I := IX.tangent) (n := ∞) (x := y₀)).contMDiffAt
      ((chartAt (ModelProd HX EX) y₀).open_target.mem_nhds
        ((chartAt (ModelProd HX EX) y₀).map_source hy₀_src))
    rwa [hch_y₀] at h
  have hcomp : ContMDiffWithinAt IM IX.tangent ∞
      (fun q => (chartAt (ModelProd HX EX) y₀).symm
        (toModelProd (c (base q), (triv ⟨base q, v q⟩).2))) s p :=
    hsymm.comp_contMDiffWithinAt p hpair
  have hev : ∀ᶠ q in 𝓝[s] p, base q ∈ triv.baseSet ∧ base q ∈ c.source :=
    (hbase.continuousWithinAt.eventually (triv.open_baseSet.mem_nhds hbase_triv)).and
      (hbase.continuousWithinAt.eventually (c.open_source.mem_nhds hbase_c))
  have hfun : (fun q => (⟨base q, v q⟩ : TangentBundle IX X)) =ᶠ[𝓝[s] p]
      fun q => (chartAt (ModelProd HX EX) y₀).symm
        (toModelProd (c (base q), (triv ⟨base q, v q⟩).2)) := by
    filter_upwards [hev] with q hq
    have hq_triv : (⟨base q, v q⟩ : TangentBundle IX X) ∈ triv.source := hq.1
    have hmem : (⟨base q, v q⟩ : TangentBundle IX X) ∈ (chartAt (ModelProd HX EX) y₀).source := by
      simp only [y₀, FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
        PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, mem_inter_iff,
        mem_preimage, mem_prod, mem_univ, and_true]
      refine ⟨hq_triv, ?_⟩
      simpa [triv.coe_fst hq_triv] using hq.2
    have hch : chartAt (ModelProd HX EX) y₀ ⟨base q, v q⟩ =
        toModelProd (c (base q), (triv ⟨base q, v q⟩).2) := by
      change (c (triv ⟨base q, v q⟩).1, (triv ⟨base q, v q⟩).2) =
        (c (base q), (triv ⟨base q, v q⟩).2)
      rw [triv.coe_fst hq_triv]
    rw [← hch, (chartAt (ModelProd HX EX) y₀).left_inv hmem]
  have hpt : (⟨base p, v p⟩ : TangentBundle IX X) =
      (chartAt (ModelProd HX EX) y₀).symm (toModelProd (c (base p), (triv y₀).2)) := by
    rw [← hch_y₀, (chartAt (ModelProd HX EX) y₀).left_inv hy₀_src]
  exact hcomp.congr_of_eventuallyEq hfun hpt

theorem contMDiffOn_tangent_zero {s : Set M} {base : M → X}
    (hbase : ContMDiffOn IM IX ∞ base s) :
    ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, 0⟩ : TangentBundle IX X)) s := by
  intro p hp
  refine contMDiffWithinAt_tangent_mk (hbase p hp) ?_
  let triv := trivializationAt EX (TangentSpace IX) (base p)
  have hbase_mem : base p ∈ triv.baseSet := mem_baseSet_trivializationAt EX (TangentSpace IX) (base p)
  have hev : ∀ᶠ q in 𝓝[s] p, base q ∈ triv.baseSet :=
    (hbase p hp).continuousWithinAt.eventually (triv.open_baseSet.mem_nhds hbase_mem)
  have hfun : (fun q => (triv ⟨base q, (0 : TangentSpace IX (base q))⟩).2) =ᶠ[𝓝[s] p]
      fun _ => (0 : EX) := by
    filter_upwards [hev] with q hq
    exact (triv.linear ℝ hq).map_zero
  exact contMDiffWithinAt_const.congr_of_eventuallyEq hfun (triv.linear ℝ hbase_mem).map_zero

theorem contMDiffOn_tangent_smul {s : Set M} {base : M → X}
    {f : M → ℝ} {v : ∀ q, TangentSpace IX (base q)}
    (hf : ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ f s)
    (hg : ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, v q⟩ : TangentBundle IX X)) s) :
    ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, f q • v q⟩ : TangentBundle IX X)) s := by
  intro p hp
  have hgp := contMDiffWithinAt_tangent_proj_coord (hg p hp)
  refine contMDiffWithinAt_tangent_mk hgp.1 ?_
  let triv := trivializationAt EX (TangentSpace IX) (base p)
  have hbase_mem : base p ∈ triv.baseSet := mem_baseSet_trivializationAt EX (TangentSpace IX) (base p)
  have hev : ∀ᶠ q in 𝓝[s] p, base q ∈ triv.baseSet :=
    hgp.1.continuousWithinAt.eventually (triv.open_baseSet.mem_nhds hbase_mem)
  have hfun : (fun q => (triv ⟨base q, f q • v q⟩).2) =ᶠ[𝓝[s] p]
      fun q => f q • (triv ⟨base q, v q⟩).2 := by
    filter_upwards [hev] with q hq
    exact (triv.linear ℝ hq).map_smul (f q) (v q)
  have hsm : ContMDiffWithinAt IM 𝓘(ℝ, EX) ∞ (fun q => f q • (triv ⟨base q, v q⟩).2) s p :=
    (hf p hp).smul hgp.2
  exact hsm.congr_of_eventuallyEq hfun ((triv.linear ℝ hbase_mem).map_smul (f p) (v p))

theorem contMDiffOn_tangent_add {s : Set M} {base : M → X}
    {v₁ v₂ : ∀ q, TangentSpace IX (base q)}
    (hg₁ : ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, v₁ q⟩ : TangentBundle IX X)) s)
    (hg₂ : ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, v₂ q⟩ : TangentBundle IX X)) s) :
    ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, v₁ q + v₂ q⟩ : TangentBundle IX X)) s := by
  intro p hp
  have hg₁p := contMDiffWithinAt_tangent_proj_coord (hg₁ p hp)
  have hg₂p := contMDiffWithinAt_tangent_proj_coord (hg₂ p hp)
  refine contMDiffWithinAt_tangent_mk hg₁p.1 ?_
  let triv := trivializationAt EX (TangentSpace IX) (base p)
  have hbase_mem : base p ∈ triv.baseSet := mem_baseSet_trivializationAt EX (TangentSpace IX) (base p)
  have hev : ∀ᶠ q in 𝓝[s] p, base q ∈ triv.baseSet :=
    hg₁p.1.continuousWithinAt.eventually (triv.open_baseSet.mem_nhds hbase_mem)
  have hfun : (fun q => (triv ⟨base q, v₁ q + v₂ q⟩).2) =ᶠ[𝓝[s] p]
      fun q => (triv ⟨base q, v₁ q⟩).2 + (triv ⟨base q, v₂ q⟩).2 := by
    filter_upwards [hev] with q hq
    exact (triv.linear ℝ hq).map_add (v₁ q) (v₂ q)
  have hsm : ContMDiffWithinAt IM 𝓘(ℝ, EX) ∞
      (fun q => (triv ⟨base q, v₁ q⟩).2 + (triv ⟨base q, v₂ q⟩).2) s p :=
    hg₁p.2.add hg₂p.2
  exact hsm.congr_of_eventuallyEq hfun ((triv.linear ℝ hbase_mem).map_add (v₁ p) (v₂ p))

theorem contMDiffOn_tangent_sum {ι : Type*} [DecidableEq ι] {s : Set M} {base : M → X}
    (S : Finset ι) {v : ι → ∀ q, TangentSpace IX (base q)}
    (hbase : ContMDiffOn IM IX ∞ base s)
    (hv : ∀ i ∈ S, ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, v i q⟩ : TangentBundle IX X)) s) :
    ContMDiffOn IM IX.tangent ∞ (fun q => (⟨base q, ∑ i ∈ S, v i q⟩ : TangentBundle IX X)) s := by
  induction S using Finset.induction_on with
  | empty => simpa using contMDiffOn_tangent_zero hbase
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact contMDiffOn_tangent_add (hv a (Finset.mem_insert_self a S))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

end FiberOps

section ParamTangent

variable {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

/-- Smooth embedding `(t, ⟨c, v⟩) ↦ ⟨(t, c), (0, v)⟩` into the tangent bundle of a product. -/
theorem contMDiff_embed_snd_tangent :
    ContMDiff (I₁.prod I₂.tangent) (I₁.prod I₂).tangent ∞
      (fun q : M₁ × TangentBundle I₂ M₂ =>
        (⟨(q.1, q.2.1), ((0 : TangentSpace I₁ q.1), q.2.2)⟩ :
          TangentBundle (I₁.prod I₂) (M₁ × M₂))) := by
  intro q₀
  rcases q₀ with ⟨t₀, ⟨c₀, v₀⟩⟩
  have hsnd_at : ContMDiffAt (I₁.prod I₂.tangent) I₂.tangent ∞
      (Prod.snd : M₁ × TangentBundle I₂ M₂ → TangentBundle I₂ M₂) (t₀, ⟨c₀, v₀⟩) :=
    contMDiffAt_snd
  have hsnd := contMDiffWithinAt_tangent_proj_coord (hsnd_at.contMDiffWithinAt (s := univ))
  rw [← contMDiffWithinAt_univ]
  refine contMDiffWithinAt_tangent_mk (contMDiffWithinAt_fst.prod_mk hsnd.1) ?_
  let trivP := trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) (t₀, c₀)
  let triv₂ := trivializationAt E₂ (TangentSpace I₂) c₀
  have hmem₁ : t₀ ∈ (chartAt H₁ t₀).source := mem_chart_source H₁ t₀
  have hmem₂ : c₀ ∈ (chartAt H₂ c₀).source := mem_chart_source H₂ c₀
  have hev : ∀ᶠ q : M₁ × TangentBundle I₂ M₂ in 𝓝[univ] (t₀, ⟨c₀, v₀⟩),
      q.1 ∈ (chartAt H₁ t₀).source ∧ q.2.1 ∈ (chartAt H₂ c₀).source := by
    rw [nhdsWithin_univ]
    have h1 : ∀ᶠ q : M₁ × TangentBundle I₂ M₂ in 𝓝 (t₀, ⟨c₀, v₀⟩),
        q.1 ∈ (chartAt H₁ t₀).source :=
      continuous_fst.continuousAt.eventually ((chartAt H₁ t₀).open_source.mem_nhds hmem₁)
    have h2 : ∀ᶠ q : M₁ × TangentBundle I₂ M₂ in 𝓝 (t₀, ⟨c₀, v₀⟩),
        q.2.1 ∈ (chartAt H₂ c₀).source :=
      (hsnd.1.contMDiffAt univ_mem).continuousAt.eventually
        ((chartAt H₂ c₀).open_source.mem_nhds hmem₂)
    exact h1.and h2
  have hcoord : ∀ q : M₁ × TangentBundle I₂ M₂,
      q.1 ∈ (chartAt H₁ t₀).source → q.2.1 ∈ (chartAt H₂ c₀).source →
      (trivP ⟨(q.1, q.2.1), ((0 : TangentSpace I₁ q.1), q.2.2)⟩).2 =
        ((0 : E₁), (triv₂ q.2).2) := by
    intro ⟨t, ⟨c, v⟩⟩ ht hc
    change (trivializationAt (E₁ × E₂) (TangentSpace (I₁.prod I₂)) (t₀, c₀)
        ⟨(t, c), ((0 : TangentSpace I₁ t), v)⟩).2 =
      ((0 : E₁), (trivializationAt E₂ (TangentSpace I₂) c₀ ⟨c, v⟩).2)
    rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
    have hdiff₁ : DifferentiableAt ℝ (extChartAt I₁ t₀ ∘ (extChartAt I₁ t).symm)
        (extChartAt I₁ t t) := by
      have h := (contDiffWithinAt_ext_coord_change (I := I₁) (n := ∞) (x := t₀) (x' := t)
        (y := extChartAt I₁ t t) ⟨mem_extChartAt_target t, by
          simpa [extChartAt_source] using ht⟩).differentiableWithinAt (by simp)
      rwa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at h
    have hdiff₂ : DifferentiableAt ℝ (extChartAt I₂ c₀ ∘ (extChartAt I₂ c).symm)
        (extChartAt I₂ c c) := by
      have h := (contDiffWithinAt_ext_coord_change (I := I₂) (n := ∞) (x := c₀) (x' := c)
        (y := extChartAt I₂ c c) ⟨mem_extChartAt_target c, by
          simpa [extChartAt_source] using hc⟩).differentiableWithinAt (by simp)
      rwa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at h
    have hprod : (extChartAt (I₁.prod I₂) (t₀, c₀) ∘ (extChartAt (I₁.prod I₂) (t, c)).symm) =
        Prod.map (extChartAt I₁ t₀ ∘ (extChartAt I₁ t).symm)
          (extChartAt I₂ c₀ ∘ (extChartAt I₂ c).symm) := by
      ext ⟨x₁, x₂⟩ <;> rfl
    simp only [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    have hf := (hdiff₁.hasFDerivAt.prodMap (extChartAt I₁ t t, extChartAt I₂ c c)
      hdiff₂.hasFDerivAt).fderiv
    change fderiv ℝ (extChartAt (I₁.prod I₂) (t₀, c₀) ∘ (extChartAt (I₁.prod I₂) (t, c)).symm)
        (extChartAt I₁ t t, extChartAt I₂ c c) (0, v) =
      (0, fderiv ℝ (extChartAt I₂ c₀ ∘ (extChartAt I₂ c).symm) (extChartAt I₂ c c) v)
    rw [hprod, hf]
    simp [ContinuousLinearMap.prodMap]
  have hfun : (fun q : M₁ × TangentBundle I₂ M₂ =>
        (trivP ⟨(q.1, q.2.1), ((0 : TangentSpace I₁ q.1), q.2.2)⟩).2) =ᶠ[𝓝[univ] (t₀, ⟨c₀, v₀⟩)]
      fun q => ((0 : E₁), (triv₂ q.2).2) := by
    filter_upwards [hev] with q hq
    exact hcoord q hq.1 hq.2
  have hsm : ContMDiffWithinAt (I₁.prod I₂.tangent) 𝓘(ℝ, E₁ × E₂) ∞
      (fun q : M₁ × TangentBundle I₂ M₂ => ((0 : E₁), (triv₂ q.2).2)) univ (t₀, ⟨c₀, v₀⟩) :=
    contMDiffWithinAt_const.prod_mk_space hsnd.2
  exact hsm.congr_of_eventuallyEq hfun (hcoord (t₀, ⟨c₀, v₀⟩) hmem₁ hmem₂)

omit [IN.Boundaryless] in
/-- For a smooth map `F : M₁ × M₂ → N` on an open set `U`, the parametrized fiber derivative
`(t, ⟨c, v⟩) ↦ ⟨F (t, c), mfderiv (F (t, ·)) c v⟩` is smooth on `{q | (q.1, q.2.1) ∈ U}`. -/
theorem contMDiffOn_param_tangentMap {U : Set (M₁ × M₂)} (hU : IsOpen U)
    {F : M₁ × M₂ → N} (hF : ContMDiffOn (I₁.prod I₂) IN ∞ F U) :
    ContMDiffOn (I₁.prod I₂.tangent) IN.tangent ∞
      (fun q : M₁ × TangentBundle I₂ M₂ =>
        (⟨F (q.1, q.2.1), mfderiv I₂ IN (fun c => F (q.1, c)) q.2.1 q.2.2⟩ :
          TangentBundle IN N))
      {q | (q.1, q.2.1) ∈ U} := by
  have htm : ContMDiffOn (I₁.prod I₂).tangent IN.tangent ∞
      (tangentMapWithin (I₁.prod I₂) IN F U) (Bundle.TotalSpace.proj ⁻¹' U) := by
    have h := hF.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
    simpa using h
  have hcomp : ContMDiffOn (I₁.prod I₂.tangent) IN.tangent ∞
      (tangentMapWithin (I₁.prod I₂) IN F U ∘
        fun q : M₁ × TangentBundle I₂ M₂ =>
          (⟨(q.1, q.2.1), ((0 : TangentSpace I₁ q.1), q.2.2)⟩ :
            TangentBundle (I₁.prod I₂) (M₁ × M₂)))
      {q | (q.1, q.2.1) ∈ U} :=
    htm.comp contMDiff_embed_snd_tangent.contMDiffOn fun q hq => hq
  refine hcomp.congr fun q hq => ?_
  rcases q with ⟨t, ⟨c, v⟩⟩
  have hF_diff : MDifferentiableAt (I₁.prod I₂) IN F (t, c) :=
    (hF.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  have htm_eq : mfderivWithin (I₁.prod I₂) IN F U (t, c) = mfderiv (I₁.prod I₂) IN F (t, c) :=
    mfderivWithin_eq_mfderiv (hU.uniqueMDiffWithinAt hq) hF_diff
  have hins : HasMFDerivAt I₂ (I₁.prod I₂) (fun c' : M₂ => (t, c')) c
      (ContinuousLinearMap.inr ℝ (TangentSpace I₁ t) (TangentSpace I₂ c)) := by
    refine ⟨(continuous_const.prod_mk continuous_id).continuousAt, ?_⟩
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ]
    have h1 : HasFDerivAt (fun _ : E₂ => extChartAt I₁ t t) (0 : E₂ →L[ℝ] E₁) (extChartAt I₂ c c) :=
      hasFDerivAt_const _ _
    have h2 : HasFDerivAt (fun y : E₂ => y) (ContinuousLinearMap.id ℝ E₂) (extChartAt I₂ c c) :=
      hasFDerivAt_id _
    refine (h1.prod h2).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 (extChartAt I₂ c c), y ∈ (extChartAt I₂ c).target :=
      (isOpen_extChartAt_target c).mem_nhds (mem_extChartAt_target c)
    filter_upwards [hev] with y hy
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe,
      Prod.map_apply, (extChartAt I₂ c).right_inv hy]
  have hcomp_deriv := (hF_diff.hasMFDerivAt.comp c hins).mfderiv
  ext
  · rfl
  · simp only [Function.comp_apply, tangentMapWithin, htm_eq]
    exact heq_of_eq (congrArg (fun L => L v) hcomp_deriv)

end ParamTangent

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
