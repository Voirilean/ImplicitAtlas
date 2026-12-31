import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.CompDerivBound

/-!
# Smoothness of Parallel Transport Matrix (`TransportSmooth`)

Defines `transportMat g j (x, z)` (the parallel transport loop
`node j → exp x → exp z → node j` in the fixed frame `g.nodeFrame j`), proves its smoothness on
a ball around `(0, 0)`, and proves its diagonal/zero identities.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Parallel transport matrix `node j → exp x → exp z → node j` in `g.nodeFrame j`. -/
def transportMat {I : Context} (g : G I) (j : Fin g.D.N) (q : I.V × I.V)
    (i l : G.UnitFrame (I := I)) : ℝ :=
  g.nodeFrame j
    (g.tube.pt (g.tube.exp (g.node j) q.2) (g.node j)
      (g.tube.pt (g.tube.exp (g.node j) q.1) (g.tube.exp (g.node j) q.2)
        (g.tube.pt (g.node j) (g.tube.exp (g.node j) q.1)
          ((g.nodeFrame j).symm (Pi.single l 1))))) i

lemma transportMat_diag {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N)
    {x : I.V} (hx : (⟨g.node j, x⟩ : I.TX) ∈ g.tube.source)
    (i l : G.UnitFrame (I := I)) :
    transportMat g j (x, x) i l = if i = l then 1 else 0 := by
  have htube := hg.2.2.2.1
  have hself := (htube.2.2.2.2.2.1 (g.tube.exp (g.node j) x)).2.2.2
  have htgt := (htube.2.2.2.2.2.2.1 ⟨g.node j, x⟩ hx).1
  have hinv := (htube.2.2.2.2.2.2.2 (g.node j) (g.tube.exp (g.node j) x) htgt).2.2.2
  unfold transportMat
  rw [hself, (hinv _).1, LinearEquiv.apply_symm_apply, Pi.single_apply]

lemma transportMat_zero_right {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N)
    {x : I.V} (hx : (⟨g.node j, x⟩ : I.TX) ∈ g.tube.source)
    (i l : G.UnitFrame (I := I)) :
    transportMat g j (x, 0) i l = if i = l then 1 else 0 := by
  have htube := hg.2.2.2.1
  have hexp0 := (htube.2.2.2.2.2.1 (g.node j)).2.1
  have hself := (htube.2.2.2.2.2.1 (g.node j)).2.2.2
  have htgt := (htube.2.2.2.2.2.2.1 ⟨g.node j, x⟩ hx).1
  have hinv := (htube.2.2.2.2.2.2.2 (g.node j) (g.tube.exp (g.node j) x) htgt).2.2.2
  unfold transportMat
  rw [hexp0, hself, (hinv _).1, LinearEquiv.apply_symm_apply, Pi.single_apply]

lemma transportMat_apply_vec {I : Context} (g : G I) (j : Fin g.D.N) (q : I.V × I.V)
    (v : I.R) (i : G.UnitFrame (I := I)) :
    ∑ l : G.UnitFrame (I := I), transportMat g j q i l * v l =
      g.nodeFrame j
        (g.tube.pt (g.tube.exp (g.node j) q.2) (g.node j)
          (g.tube.pt (g.tube.exp (g.node j) q.1) (g.tube.exp (g.node j) q.2)
            (g.tube.pt (g.node j) (g.tube.exp (g.node j) q.1)
              ((g.nodeFrame j).symm v)))) i := by
  let L : I.R →ₗ[ℝ] I.R :=
    (g.nodeFrame j).toLinearMap.comp
      ((g.tube.pt (g.tube.exp (g.node j) q.2) (g.node j)).toLinearMap.comp
        ((g.tube.pt (g.tube.exp (g.node j) q.1) (g.tube.exp (g.node j) q.2)).toLinearMap.comp
          ((g.tube.pt (g.node j) (g.tube.exp (g.node j) q.1)).toLinearMap.comp
            (g.nodeFrame j).symm.toLinearMap)))
  have hv : v = ∑ l : G.UnitFrame (I := I), v l • (Pi.single l (1 : ℝ) : I.R) := by
    ext l'; simp [Finset.sum_apply, Pi.single_apply]
  change ∑ l, L (Pi.single l (1 : ℝ)) i * v l = L v i
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma contMDiff_tangent_mk_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Context} (x₀ : I.X) {f : E → I.V} (hf : ContDiff ℝ ∞ f) :
    letI := I.J.ac.manifold
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ (fun y => (⟨x₀, f y⟩ : I.TX)) := by
  letI := I.J.ac.manifold
  let p₀ : I.TX := ⟨x₀, 0⟩
  have hmem : ∀ y : E, (⟨x₀, f y⟩ : I.TX) ∈ (chartAt (ModelProd I.V I.V) p₀).source := fun y => by
    simp [FiberBundle.chartedSpace_chartAt, TangentBundle.trivializationAt_source,
      mem_chart_source, p₀]
  have heq : ∀ y : E, chartAt (ModelProd I.V I.V) p₀ (⟨x₀, f y⟩ : I.TX) =
      (chartAt I.V x₀ x₀, f y) := by
    intro y
    change (chartAt I.V x₀ x₀, (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ ⟨x₀, f y⟩).2) = _
    congr 1; rw [TangentBundle.trivializationAt_apply]
    simp only [PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ,
      Function.comp_id, Function.id_comp]
    have hev : (↑(chartAt I.V x₀) ∘ ↑(chartAt I.V x₀).symm) =ᶠ[𝓝 (chartAt I.V x₀ x₀)] id := by
      filter_upwards [(chartAt I.V x₀).open_target.mem_nhds
        ((chartAt I.V x₀).map_source (mem_chart_source I.V x₀))] with z hz
      exact (chartAt I.V x₀).right_inv hz
    rw [hev.fderiv_eq, fderiv_id]; rfl
  have hcont : Continuous (fun y : E => (⟨x₀, f y⟩ : I.TX)) := by
    have hcomp : Continuous (fun y : E => chartAt (ModelProd I.V I.V) p₀ (⟨x₀, f y⟩ : I.TX)) := by
      simpa only [heq] using continuous_const.prod_mk hf.continuous
    exact ((chartAt (ModelProd I.V I.V) p₀).continuousOn_symm.comp_continuous hcomp fun y =>
      (chartAt (ModelProd I.V I.V) p₀).map_source (hmem y)).congr
      fun y => (chartAt (ModelProd I.V I.V) p₀).left_inv (hmem y)
  intro y
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  have heq' : ∀ z : E,
      extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, f y⟩ : I.TX) (⟨x₀, f z⟩ : I.TX) =
        (chartAt I.V x₀ x₀, f z) := fun z => by
    simp only [extChartAt, modelWithCornersSelf_coe, PartialHomeomorph.extend_coe,
      Function.comp_id]
    exact heq z
  exact ((contDiff_const (c := chartAt I.V x₀ x₀)).prod hf).contDiffWithinAt.congr
    (fun z _ => by simp only [Function.comp_apply, extChartAt_self_apply, id_eq]; exact heq' z)
    (by simp only [Function.comp_apply, extChartAt_self_apply, id_eq]; exact heq' y)

/-- `transportMat g j` is smooth on `ball 0 r₀ ×ˢ ball 0 r₀` for some `r₀ > 0`. -/
theorem transportMat_smooth {I : Context} (g : G I) (hg : g.Good) (j : Fin g.D.N) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ x ∈ Metric.ball (0 : I.V) r₀, (⟨g.node j, x⟩ : I.TX) ∈ g.tube.source) ∧
      ∀ i l : G.UnitFrame (I := I),
        ContDiffOn ℝ ∞ (fun q : I.V × I.V => transportMat g j q i l)
          (Metric.ball (0 : I.V) r₀ ×ˢ Metric.ball (0 : I.V) r₀) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have htube := hg.2.2.2.1
  have h0_src : (⟨g.node j, 0⟩ : I.TX) ∈ g.tube.source := (htube.2.2.2.2.2.1 (g.node j)).1
  have h0_exp : g.tube.exp (g.node j) 0 = g.node j := (htube.2.2.2.2.2.1 (g.node j)).2.1
  have h0_tgt : (g.node j, g.node j) ∈ g.tube.target := by
    have h := (htube.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ h0_src).1; rwa [h0_exp] at h
  have hmk : ContMDiff 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞ (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) :=
    contMDiff_tangent_mk_const (g.node j) contDiff_id
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp (htube.1.preimage hmk.continuous) 0 h0_src
  have hexp_smooth : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞
      (fun v : I.V => g.tube.exp (g.node j) v) (Metric.ball 0 r₁) :=
    htube.2.2.1.comp hmk.contMDiffOn fun v hv => hr₁_sub hv
  have hpair_cont : ContinuousOn (fun q : I.V × I.V =>
      (g.tube.exp (g.node j) q.1, g.tube.exp (g.node j) q.2))
      (Metric.ball 0 r₁ ×ˢ Metric.ball 0 r₁) :=
    (hexp_smooth.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1).prod
      (hexp_smooth.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)
  have htgt_open : IsOpen {q ∈ Metric.ball (0 : I.V) r₁ ×ˢ Metric.ball (0 : I.V) r₁ |
      (g.tube.exp (g.node j) q.1, g.tube.exp (g.node j) q.2) ∈ g.tube.target} :=
    hpair_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) htube.2.1
  have h00_mem : ((0 : I.V), (0 : I.V)) ∈ {q ∈ Metric.ball (0 : I.V) r₁ ×ˢ Metric.ball (0 : I.V) r₁ |
      (g.tube.exp (g.node j) q.1, g.tube.exp (g.node j) q.2) ∈ g.tube.target} :=
    ⟨⟨Metric.mem_ball_self hr₁_pos, Metric.mem_ball_self hr₁_pos⟩, by simpa [h0_exp] using h0_tgt⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp htgt_open (0, 0) h00_mem
  let r₀ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  have hr₀_src : ∀ x ∈ Metric.ball (0 : I.V) r₀, (⟨g.node j, x⟩ : I.TX) ∈ g.tube.source :=
    fun x hx => hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hr₀_tgt : ∀ q ∈ Metric.ball (0 : I.V) r₀ ×ˢ Metric.ball (0 : I.V) r₀,
      (g.tube.exp (g.node j) q.1, g.tube.exp (g.node j) q.2) ∈ g.tube.target := fun q hq => by
    have hq2 : q ∈ Metric.ball ((0 : I.V), (0 : I.V)) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_right _ _),
        lt_of_lt_of_le (Metric.mem_ball.mp hq.2) (min_le_right _ _)⟩
    exact (hr₂_sub hq2).2
  refine ⟨r₀, hr₀_pos, hr₀_src, fun i l => ?_⟩
  let U : Set (I.V × I.V) := Metric.ball 0 r₀ ×ˢ Metric.ball 0 r₀
  let e1 : I.V × I.V → I.X := fun q => g.tube.exp (g.node j) q.1
  let e2 : I.V × I.V → I.X := fun q => g.tube.exp (g.node j) q.2
  have he1 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞ e1 U :=
    hexp_smooth.comp contDiff_fst.contMDiff.contMDiffOn fun q hq =>
      Metric.ball_subset_ball (min_le_left _ _) hq.1
  have he2 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞ e2 U :=
    hexp_smooth.comp contDiff_snd.contMDiff.contMDiffOn fun q hq =>
      Metric.ball_subset_ball (min_le_left _ _) hq.2
  have hpt := htube.2.2.2.2.1
  let v₀ : I.V := (g.nodeFrame j).symm (Pi.single l 1)
  have hs1 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun q => (⟨e1 q, g.tube.pt (g.node j) (e1 q) v₀⟩ : I.TX)) U :=
    hpt.comp ((contMDiffOn_const (c := (⟨g.node j, v₀⟩ : I.TX))).prod_mk he1) fun q hq =>
      (htube.2.2.2.2.2.2.1 ⟨g.node j, q.1⟩ (hr₀_src q.1 hq.1)).1
  have hs2 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun q => (⟨e2 q, g.tube.pt (e1 q) (e2 q) (g.tube.pt (g.node j) (e1 q) v₀)⟩ : I.TX)) U :=
    hpt.comp (hs1.prod_mk he2) fun q hq => hr₀_tgt q hq
  have hs3 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun q => (⟨g.node j, g.tube.pt (e2 q) (g.node j)
        (g.tube.pt (e1 q) (e2 q) (g.tube.pt (g.node j) (e1 q) v₀))⟩ : I.TX)) U :=
    hpt.comp (hs2.prod_mk contMDiffOn_const) fun q hq =>
      (htube.2.2.2.2.2.2.2 (g.node j) (e2 q)
        (htube.2.2.2.2.2.2.1 ⟨g.node j, q.2⟩ (hr₀_src q.2 hq.2)).1).1
  let proj : I.V →L[ℝ] ℝ :=
    ⟨(LinearMap.proj i).comp (g.nodeFrame j).toLinearMap,
      LinearMap.continuous_of_finiteDimensional _⟩
  exact proj.contDiff.comp_contDiffOn (contDiffOn_snd_of_contMDiffOn_tangent hs3)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
