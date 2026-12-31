import ImplicitAtlas.Specs.Full.GW.AtlasFamilyCoreCalculus

/-!
# Smoothness of base exponential map, target almost complex structure, and frames on core disks

Provides local coordinate smoothness helpers on `disk 2` for `exp`, `tube.pt`, `I.J.ac.endo`,
and the forward frame `g.frame i z` (obtained by inverting the smooth inverse frame `(g.frame i z).symm`
after parallel-transporting to a fixed base fibre).
-/

noncomputable section

open scoped Manifold ContDiff
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

set_option maxHeartbeats 1200000

section TangentHelpers

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma fderiv_chart_comp_symm_self
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] (x₁ : X) :
    fderiv ℝ ((chartAt V x₁) ∘ (chartAt V x₁).symm) (chartAt V x₁ x₁) =
      ContinuousLinearMap.id ℝ V := by
  have hcomp : ((chartAt V x₁) ∘ (chartAt V x₁).symm) =ᶠ[𝓝 (chartAt V x₁ x₁)] id :=
    Filter.eventually_of_mem ((chartAt V x₁).open_target.mem_nhds (mem_chart_target V x₁))
      fun y hy => (chartAt V x₁).right_inv hy
  rw [hcomp.fderiv_eq, fderiv_id]

/-- Projection from the tangent bundle to the base manifold is smooth. -/
lemma contMDiff_tangentProj {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] :
    ContMDiff 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun p : TangentBundle 𝓘(ℝ, V) X => p.1) := by
  intro p₀
  rw [contMDiffAt_iff]
  refine ⟨(FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V))).continuousAt, ?_⟩
  have hmem : (extChartAt 𝓘(ℝ, V).tangent p₀).target ∈
      𝓝 (extChartAt 𝓘(ℝ, V).tangent p₀ p₀) :=
    (isOpen_extChartAt_target (I := 𝓘(ℝ, V).tangent) p₀).mem_nhds (mem_extChartAt_target p₀)
  have heq : (↑(extChartAt 𝓘(ℝ, V) p₀.1) ∘ (fun p : TangentBundle 𝓘(ℝ, V) X => p.1) ∘
      ↑(extChartAt 𝓘(ℝ, V).tangent p₀).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, V).tangent p₀ p₀)]
      Prod.fst := by
    filter_upwards [hmem] with q hq
    have hq1 : q.1 ∈ (chartAt V p₀.1).target := by
      have h' : q ∈ (chartAt (ModelProd V V) p₀).target := hq.2
      simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_target,
        PartialHomeomorph.prod_target, PartialHomeomorph.refl_target, Set.mem_inter_iff,
        Set.mem_prod] at h'
      exact h'.1.1
    have hmem_src : (chartAt V p₀.1).symm q.1 ∈ (chartAt V p₀.1).source :=
      (chartAt V p₀.1).map_target hq1
    have hbase : (chartAt V p₀.1).symm q.1 ∈
        (trivializationAt V (TangentSpace 𝓘(ℝ, V)) p₀.1).baseSet := by
      simpa [tangentBundleCore] using hmem_src
    have hproj : ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) p₀.1).toPartialHomeomorph.symm
        ((chartAt V p₀.1).symm q.1, q.2)).1 = (chartAt V p₀.1).symm q.1 := by
      exact (trivializationAt V (TangentSpace 𝓘(ℝ, V)) p₀.1).proj_symm_apply
        (by simpa [Trivialization.target_eq] using hbase)
    change (chartAt V p₀.1)
      (((trivializationAt V (TangentSpace 𝓘(ℝ, V)) p₀.1).toPartialHomeomorph.symm
        ((chartAt V p₀.1).symm q.1, q.2)).1) = q.1
    rw [hproj]
    exact (chartAt V p₀.1).right_inv hq1
  exact (contDiffAt_fst.congr_of_eventuallyEq heq).contDiffWithinAt

/-- At the base point `x₁`, the tangent bundle trivialization acts as the identity on fibres. -/
private lemma trivializationAt_tangent_apply_self
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] (x₁ : X) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₁)
      (⟨x₁, v⟩ : TangentBundle 𝓘(ℝ, V) X) = (x₁, v) := by
  have hmem : x₁ ∈ (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₁).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' (F := V) (E := TangentSpace 𝓘(ℝ, V)) x₁
  ext
  · exact (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₁).coe_fst hmem
  · exact (tangentBundleCore 𝓘(ℝ, V) X).coordChange_self (achart V x₁) x₁
      (mem_chart_source V x₁) v

/-- For a normed space `F`, the tangent bundle trivialization is the identity everywhere. -/
private lemma trivializationAt_tangent_normedSpace (x₀ x v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀)
      (⟨x, v⟩ : TangentBundle 𝓘(ℝ, F) F) = (x, v) := by
  ext
  · exact (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).coe_fst (by simp [tangentBundleCore])
  · exact (tangentBundleCore 𝓘(ℝ, F) F).coordChange_self (achart F x₀) x
      (Set.mem_univ x) v

/-- A map from a normed space `E` into `TangentBundle 𝓘(ℝ, F) F` is `ContMDiffAt` if both
components are `ContDiffAt`. -/
lemma contMDiffAt_tangentBundle_self {f : E → F} {v : E → F} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f x₀) (hv : ContDiffAt ℝ ∞ v x₀) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞
      (fun x => (⟨f x, v x⟩ : TangentBundle 𝓘(ℝ, F) F)) x₀ := by
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨hf.continuousAt, ?_⟩
    have heq : (fun x => ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) (f x₀))
        (⟨f x, v x⟩ : TangentBundle 𝓘(ℝ, F) F)).2) = v := by
      funext x; exact congrArg Prod.snd (trivializationAt_tangent_normedSpace (f x₀) (f x) (v x))
    rw [heq]
    exact hv.continuousAt
  · have hprod : ContDiffAt ℝ ∞ (fun x => (f x, v x)) x₀ := hf.prod hv
    have heq : (↑(extChartAt 𝓘(ℝ, F).tangent (⟨f x₀, v x₀⟩ : TangentBundle 𝓘(ℝ, F) F)) ∘
        (fun x => (⟨f x, v x⟩ : TangentBundle 𝓘(ℝ, F) F)) ∘
        ↑(extChartAt 𝓘(ℝ, E) x₀).symm) = fun x => (f x, v x) := by
      funext x
      change (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (f x₀))
        (⟨f x, v x⟩ : TangentBundle 𝓘(ℝ, F) F) = (f x, v x)
      exact trivializationAt_tangent_normedSpace (f x₀) (f x) (v x)
    rw [heq]
    exact hprod.contDiffWithinAt

/-- Extracting the `.2` component of a `ContMDiffAt` map into `TangentBundle 𝓘(ℝ, F) F`
gives a `ContDiffAt` map into `F`. -/
lemma contDiffAt_tangentBundle_self_snd {φ : E → TangentBundle 𝓘(ℝ, F) F} {x₀ : E}
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞ φ x₀) :
    ContDiffAt ℝ ∞ (fun x => (φ x).2) x₀ := by
  rw [contMDiffAt_iff] at hφ
  have hmem : range (𝓘(ℝ, E)) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₀ x₀) := by simp
  have h2 := hφ.2.contDiffAt hmem
  have h3 := contDiffAt_snd.comp x₀ (by simpa [extChartAt] using h2)
  have heq : (Prod.snd ∘ ⇑(Bundle.TotalSpace.toProd F F) ∘ φ) = fun x => (φ x).2 := rfl
  simpa [heq] using h3

/-- A `ContMDiffAt` map into `TangentBundle 𝓘(ℝ, V) X` whose base point is constant `x₁`
has `ContDiffAt` fibre coordinate `.2 : V`. -/
lemma contDiffAt_tangentBundle_const_base
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    {x₁ : X} {v : E → V} {x₀ : E}
    (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V).tangent ∞
      (fun x => (⟨x₁, v x⟩ : TangentBundle 𝓘(ℝ, V) X)) x₀) :
    ContDiffAt ℝ ∞ v x₀ := by
  rw [contMDiffAt_iff] at h
  have hmem : range (𝓘(ℝ, E)) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₀ x₀) := by simp
  have h2 := contDiffAt_snd.comp x₀ (by simpa [extChartAt] using h.2.contDiffAt hmem)
  have heq : (Prod.snd ∘ ↑(chartAt (ModelProd V V)
      (⟨x₁, v x₀⟩ : TangentBundle 𝓘(ℝ, V) X)) ∘
      fun x => (⟨x₁, v x⟩ : TangentBundle 𝓘(ℝ, V) X)) = v := by
    funext x
    change (((chartAt V x₁).prod (PartialHomeomorph.refl V))
      ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₁)
        (⟨x₁, v x⟩ : TangentBundle 𝓘(ℝ, V) X))).2 = v x
    rw [trivializationAt_tangent_apply_self (V := V) (X := X)]
    rfl
  rwa [heq] at h2

/-- Conversely, a `ContDiffAt` map `v : E → V` lifts to a `ContMDiffAt` map into the constant
fibre `x₁` of `TangentBundle 𝓘(ℝ, V) X`. -/
lemma contMDiffAt_tangentBundle_const_base
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    {x₁ : X} {v : E → V} {x₀ : E}
    (hv : ContDiffAt ℝ ∞ v x₀) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V).tangent ∞
      (fun x => (⟨x₁, v x⟩ : TangentBundle 𝓘(ℝ, V) X)) x₀ := by
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_const, ?_⟩
    have heq : (fun x => ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₁)
        (⟨x₁, v x⟩ : TangentBundle 𝓘(ℝ, V) X)).2) = v := by
      funext x; exact congrArg Prod.snd (trivializationAt_tangent_apply_self (V := V) (X := X) x₁ (v x))
    rw [heq]
    exact hv.continuousAt
  · have heq : (↑(extChartAt 𝓘(ℝ, V).tangent (⟨x₁, v x₀⟩ : TangentBundle 𝓘(ℝ, V) X)) ∘
        (fun x => (⟨x₁, v x⟩ : TangentBundle 𝓘(ℝ, V) X)) ∘
        ↑(extChartAt 𝓘(ℝ, E) x₀).symm) = fun x => (extChartAt 𝓘(ℝ, V) x₁ x₁, v x) := by
      funext x
      change ((chartAt V x₁).prod (PartialHomeomorph.refl V))
        ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₁)
          (⟨x₁, v x⟩ : TangentBundle 𝓘(ℝ, V) X)) = (chartAt V x₁ x₁, v x)
      rw [trivializationAt_tangent_apply_self (V := V) (X := X)]
      rfl
    rw [heq]
    exact (contDiffAt_const.prod hv).contDiffWithinAt

end TangentHelpers

section CoreGeometry

variable {I : Context} (g : G I)

/-- The base map on core disk `i` (independent of `p ∈ g.D.Ω` by `Preglue`). -/
def basePt (i : Fin g.c.m) (z : PlaneCoord) : I.X :=
  g.u 0 (g.c.pos 0 i z)

/-- The inverse frame as a map into `I.TX`. -/
def frameInvTX (i : Fin g.c.m) (q : PlaneCoord × I.R) : I.TX :=
  ⟨basePt g i q.1, (g.frame i q.1).symm q.2⟩

/-- The exponential chart map `E(z, v) = exp_{b(z)}((frame i z)⁻¹ v)`. -/
def expMap (i : Fin g.c.m) (q : PlaneCoord × I.R) : I.X :=
  g.tube.exp (basePt g i q.1) ((g.frame i q.1).symm q.2)

lemma frameInvTX_contMDiffAt (hg : g.Good) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) (v : I.R) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ (frameInvTX g i) (z, v) := by
  letI := I.J.ac.manifold
  have hpre := hg.2.2.2.2.1.2.1 i
  have hopen : IsOpen (disk 2 ×ˢ (Set.univ : Set I.R)) :=
    Metric.isOpen_ball.prod isOpen_univ
  exact hpre.contMDiffAt (hopen.mem_nhds ⟨hz, mem_univ v⟩)

lemma basePt_contMDiffAt (hg : g.Good) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (basePt g i) z := by
  letI := I.J.ac.manifold
  have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) ∞
      (fun w => (w, (0 : I.R))) z :=
    (contDiffAt_id.prod contDiffAt_const).contMDiffAt
  have h2 := (frameInvTX_contMDiffAt g hg i hz 0).comp z h1
  exact (contMDiff_tangentProj (V := I.V) (X := I.X)).contMDiffAt.comp z h2

lemma expMap_contMDiffAt (hg : g.Good) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) {v : I.R}
    (hsrc : frameInvTX g i (z, v) ∈ g.tube.source) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ (expMap g i) (z, v) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hexp : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => g.tube.exp t.1 t.2) (frameInvTX g i (z, v)) :=
    htube.2.2.1.contMDiffAt (htube.1.mem_nhds hsrc)
  exact hexp.comp (z, v) (frameInvTX_contMDiffAt g hg i hz v)

/-- Parallel transport along `g.tube.pt` preserves `ContMDiffAt` into `I.TX`. -/
lemma tube_pt_contMDiffAt (hg : g.Good)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → I.TX} {ψ : E → I.X} {x₀ : E}
    (hφ : letI := I.J.ac.manifold; ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ φ x₀)
    (hψ : letI := I.J.ac.manifold; ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V) ∞ ψ x₀)
    (htgt : ((φ x₀).1, ψ x₀) ∈ g.tube.target) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
      (fun x => (⟨ψ x, g.tube.pt (φ x).1 (ψ x) (φ x).2⟩ : I.TX)) x₀ := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hproj_cont : Continuous (fun t : I.TX => t.1) :=
    FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))
  have hopen : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
    htube.2.1.preimage ((hproj_cont.comp continuous_fst).prod_mk continuous_snd)
  have hpt : ContMDiffAt (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX)) (φ x₀, ψ x₀) :=
    htube.2.2.2.2.1.contMDiffAt (hopen.mem_nhds htgt)
  exact hpt.comp x₀ (hφ.prod_mk hψ)

/-- Applying `I.J.ac.endo` to a smooth section of `I.TX` is `ContMDiffAt`, proved locally via
`g.tube.pt` conjugation to a fixed base point `x₁ = (φ x₀).1`. -/
lemma endo_contMDiffAt (hg : g.Good)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → I.TX} {x₀ : E}
    (hφ : letI := I.J.ac.manifold; ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ φ x₀) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
      (fun x => (⟨(φ x).1, I.J.ac.endo (φ x).1 (φ x).2⟩ : I.TX)) x₀ := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  set x₁ : I.X := (φ x₀).1
  let endo1 : I.V →L[ℝ] I.V := I.J.ac.endo x₁
  have hdiag : (x₁, x₁) ∈ g.tube.target := by
    have h0 := htube.2.2.2.2.2.1 x₁
    have h1 := htube.2.2.2.2.2.2.1 ⟨x₁, 0⟩ h0.1
    simpa [h0.2.1] using h1.1
  have hφ_base : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V) ∞ (fun x => (φ x).1) x₀ :=
    (contMDiff_tangentProj (V := I.V) (X := I.X)).contMDiffAt.comp x₀ hφ
  have hstep1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
      (fun x => (⟨x₁, g.tube.pt (φ x).1 x₁ (φ x).2⟩ : I.TX)) x₀ :=
    tube_pt_contMDiffAt g hg hφ contMDiffAt_const hdiag
  have hv1 : ContDiffAt ℝ ∞ (fun x => g.tube.pt (φ x).1 x₁ (φ x).2) x₀ :=
    contDiffAt_tangentBundle_const_base hstep1
  have hv2 : ContDiffAt ℝ ∞ (fun x => endo1 (g.tube.pt (φ x).1 x₁ (φ x).2)) x₀ :=
    endo1.contDiff.contDiffAt.comp x₀ hv1
  have hstep2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
      (fun x => (⟨x₁, endo1 (g.tube.pt (φ x).1 x₁ (φ x).2)⟩ : I.TX)) x₀ :=
    contMDiffAt_tangentBundle_const_base hv2
  have hstep3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞
      (fun x => (⟨(φ x).1, g.tube.pt x₁ (φ x).1
        (endo1 (g.tube.pt (φ x).1 x₁ (φ x).2))⟩ : I.TX)) x₀ :=
    tube_pt_contMDiffAt g hg hstep2 hφ_base hdiag
  refine hstep3.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ x in 𝓝 x₀, ((φ x).1, x₁) ∈ g.tube.target :=
    (hφ_base.continuousAt.prod continuousAt_const).eventually (htube.2.1.mem_nhds hdiag)
  filter_upwards [hmem] with x hx
  have hsym := htube.2.2.2.2.2.2.2 (φ x).1 x₁ hx
  have heq : g.tube.pt x₁ (φ x).1 (endo1 (g.tube.pt (φ x).1 x₁ (φ x).2)) =
      I.J.ac.endo (φ x).1 (φ x).2 := by
    have h1 : g.tube.pt (φ x).1 x₁ (I.J.ac.endo (φ x).1 (φ x).2) =
        endo1 (g.tube.pt (φ x).1 x₁ (φ x).2) := (hsym.2.2.2 (φ x).2).2
    have h2 : g.tube.pt x₁ (φ x).1 (g.tube.pt (φ x).1 x₁ (I.J.ac.endo (φ x).1 (φ x).2)) =
        I.J.ac.endo (φ x).1 (φ x).2 := (hsym.2.2.2 (I.J.ac.endo (φ x).1 (φ x).2)).1
    exact (congrArg (g.tube.pt x₁ (φ x).1) h1.symm).trans h2
  exact Bundle.TotalSpace.ext rfl (heq_of_eq heq.symm)

/-- Applying the forward frame `g.frame i (z x)` to a smooth section `x ↦ ⟨b (z x), w x⟩ : I.TX`
is `ContDiffAt ℝ ∞`. -/
lemma frame_apply_contDiffAt (hg : g.Good) (i : Fin g.c.m)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E → PlaneCoord} {w : E → I.V} {x₀ : E}
    (hz : ContDiffAt ℝ ∞ z x₀) (hz2 : z x₀ ∈ disk 2)
    (hw : letI := I.J.ac.manifold
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ (fun x => (⟨basePt g i (z x), w x⟩ : I.TX)) x₀) :
    ContDiffAt ℝ ∞ (fun x => g.frame i (z x) (w x)) x₀ := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have htube := hg.2.2.2.1
  set z₀ : PlaneCoord := z x₀
  set x₁ : I.X := basePt g i z₀
  have hdiag : (x₁, x₁) ∈ g.tube.target := by
    have h0 := htube.2.2.2.2.2.1 x₁
    have h1 := htube.2.2.2.2.2.2.1 ⟨x₁, 0⟩ h0.1
    simpa [h0.2.1] using h1.1
  have hw_x1 : ContDiffAt ℝ ∞ (fun x => g.tube.pt (basePt g i (z x)) x₁ (w x)) x₀ :=
    contDiffAt_tangentBundle_const_base (tube_pt_contMDiffAt g hg hw contMDiffAt_const hdiag)
  let M : PlaneCoord → (I.R →L[ℝ] I.V) := fun u =>
    ((g.tube.pt (basePt g i u) x₁).toLinearMap.comp (g.frame i u).symm.toLinearMap).toContinuousLinearMap
  have hM_apply : ∀ r : I.R, ContDiffAt ℝ ∞ (fun u => M u r) z₀ := by
    intro r
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun u => frameInvTX g i (u, r)) z₀ :=
      (frameInvTX_contMDiffAt g hg i hz2 r).comp z₀
        (contDiffAt_id.prod contDiffAt_const).contMDiffAt
    exact contDiffAt_tangentBundle_const_base (tube_pt_contMDiffAt g hg h1 contMDiffAt_const hdiag)
  have hM_smooth : ContDiffAt ℝ ∞ M z₀ := by
    have hsum : M = fun u =>
        ∑ k : Fin (Module.finrank ℝ I.V),
          (ContinuousLinearMap.proj (R := ℝ) k).smulRight (M u (Pi.single k 1)) := by
      funext u
      ext r
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      conv_lhs => rw [← Finset.univ_sum_single r]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← map_smul]
      congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hsum]
    refine ContDiffAt.sum fun k _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ I.R I.V (ContinuousLinearMap.proj (R := ℝ) k)).contDiff.contDiffAt.comp
      z₀ (hM_apply (Pi.single k 1))
  let e₀ : I.R ≃L[ℝ] I.V :=
    ((g.frame i z₀).symm).toContinuousLinearEquiv
  have hMz0 : M z₀ = e₀.toContinuousLinearMap := by
    ext r
    change g.tube.pt x₁ x₁ ((g.frame i z₀).symm r) = (g.frame i z₀).symm r
    exact (htube.2.2.2.2.2.1 x₁).2.2.2 _
  let A : PlaneCoord → (I.R →L[ℝ] I.R) := fun u => e₀.symm.toContinuousLinearMap.comp (M u)
  have hA_smooth : ContDiffAt ℝ ∞ A z₀ :=
    ((ContinuousLinearMap.compL ℝ I.R I.V I.R) e₀.symm.toContinuousLinearMap).contDiff.contDiffAt.comp
      z₀ hM_smooth
  have hAz0 : A z₀ = 1 := by
    ext r; simp [A, hMz0]
  have hAinv : ContDiffAt ℝ ∞ (fun u => Ring.inverse (A u)) z₀ := by
    have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (I.R →L[ℝ] I.R) → (I.R →L[ℝ] I.R)) (1 : (I.R →L[ℝ] I.R)ˣ) :=
      contDiffAt_ring_inverse ℝ (1 : (I.R →L[ℝ] I.R)ˣ)
    rw [Units.val_one, ← hAz0] at h1
    exact h1.comp z₀ hA_smooth
  have hAinv_x : ContDiffAt ℝ ∞ (fun x => Ring.inverse (A (z x))) x₀ :=
    hAinv.comp x₀ hz
  have hvec : ContDiffAt ℝ ∞ (fun x => e₀.symm (g.tube.pt (basePt g i (z x)) x₁ (w x))) x₀ :=
    e₀.symm.contDiff.contDiffAt.comp x₀ hw_x1
  have hcomb : ContDiffAt ℝ ∞
      (fun x => (Ring.inverse (A (z x))) (e₀.symm (g.tube.pt (basePt g i (z x)) x₁ (w x)))) x₀ :=
    hAinv_x.clm_apply hvec
  refine hcomb.congr_of_eventuallyEq ?_
  have hAunit : ∀ᶠ u in 𝓝 z₀, IsUnit (A u) :=
    hA_smooth.continuousAt.eventually
      (Units.isOpen.mem_nhds (by rw [hAz0]; exact isUnit_one))
  filter_upwards [hz.continuousAt.eventually hAunit] with x hx
  have hAx : A (z x) (g.frame i (z x) (w x)) = e₀.symm (g.tube.pt (basePt g i (z x)) x₁ (w x)) := by
    simp [A, M]
  rw [← hAx]
  have hinv_mul : Ring.inverse (A (z x)) * A (z x) = 1 := Ring.inverse_mul_cancel _ hx
  have hcomp := congrArg (fun f : I.R →L[ℝ] I.R => f (g.frame i (z x) (w x))) hinv_mul
  simpa [ContinuousLinearMap.mul_apply] using hcomp.symm

end CoreGeometry

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
