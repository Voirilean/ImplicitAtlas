import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic

/-!
# Uniform small-ball constancy for Floer bubble spheres

Proves `exists_small_nhds_bubble_const`: for every `x₀ : X`, there is an open neighborhood `U ∋ x₀`
independent of `p : AN.FloerSimplex n` such that every smooth `(J)`-holomorphic sphere
`AN.RiemannSphere → X` with `J.ac = σ.almostComplex p` landing in `U` is constant.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open scoped Manifold Topology ContDiff RealInnerProductSpace
open Filter Set

open private laplacian_norm_sq_ge strong_max_principle_local from
  ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant

private lemma metric_t2Space {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun {x y} hxy =>
    let r := dist x y / 2
    have hr : 0 < r := half_pos (dist_pos.mpr hxy)
    ⟨Metric.ball x r, Metric.ball y r, Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self hr, Metric.mem_ball_self hr,
      Set.disjoint_left.mpr fun z hzx hzy => by
        have htri := dist_triangle_right x y z
        rw [Metric.mem_ball, dist_comm] at hzx hzy
        dsimp only [r] at hzx hzy
        linarith only [htri, hzx, hzy]⟩⟩

private def modelToEuclidean (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  letI : T2Space E := metric_t2Space
  letI : T2Space (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := metric_t2Space
  ((Module.finBasis ℝ E).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

section UniformBubbleConstancy

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  (σ : AN.FloerHamiltonianSimplex M.symp n)

private def JeOf (x₀ : X) {d : ℕ} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (p : AN.FloerSimplex n) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (e.toContinuousLinearMap.comp (chartRep (σ.almostComplex p).endo x₀ (e.symm w))).comp
    e.symm.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
private theorem exists_smooth_chartRep_ext (x₀ : X) {d : ℕ}
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ Φ : (Fin n → ℝ) × E × E → E,
      (∀ (p : AN.FloerSimplex n) (y : E), y ∈ (extChartAt 𝓘(ℝ, E) x₀).target → ∀ c : E,
        Φ (p.val, y, c) = chartRep (σ.almostComplex p).endo x₀ y c) ∧
      (∀ v₀ : EuclideanSpace ℝ (Fin d),
        ContDiffOn ℝ 1 (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) =>
          e (Φ (q.1, e.symm q.2, e.symm v₀)))
          (AN.floerSimplex n ×ˢ (e.symm ⁻¹' (extChartAt 𝓘(ℝ, E) x₀).target))) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let V_open : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' φ.target
  obtain ⟨F, hF_smooth, hF_eq⟩ := σ.complex_smooth
  let Dψ : E → (E →L[ℝ] E) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
  let Φ : (Fin n → ℝ) × E × E → E := fun q =>
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
      (F (q.1, (⟨φ.symm q.2.1, Dψ q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)))).2
  refine ⟨Φ, ?_, ?_⟩
  · intro p y hy c
    dsimp only [Φ]
    rw [hF_eq p (φ.symm y) (Dψ y c)]
    have hx_src : φ.symm y ∈ (chartAt E x₀).source := by
      have := φ.map_target hy
      simpa [φ, extChartAt_source] using this
    have h2 : chartD x₀ (φ.symm y) = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm y)
        (extChartAt 𝓘(ℝ, E) x₀)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) (φ.symm y) (φ.symm y)) :=
      (mdifferentiableAt_extChartAt hx_src).mfderiv
    rw [TangentBundle.trivializationAt_apply]
    change (fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm y) (extChartAt 𝓘(ℝ, E) x₀))
        (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) (φ.symm y) (φ.symm y)))
        ((σ.almostComplex p).endo (φ.symm y) (Dψ y c)) = _
    rw [← h2]; rfl
  · intro v₀
    rw [← contMDiffOn_iff_contDiffOn]
    intro ⟨s₀, w₀⟩ ⟨hs₀, hw₀⟩
    have hy₀ : e.symm w₀ ∈ φ.target := hw₀
    let x₁ := φ.symm (e.symm w₀)
    have hx₁_src : x₁ ∈ φ.source := φ.map_target hy₀
    let φ₁ := extChartAt 𝓘(ℝ, E) x₁
    let V₁ : Set E := φ.target ∩ φ.symm ⁻¹' φ₁.source
    have hV₁_open : IsOpen V₁ :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x₀) (isOpen_extChartAt_source x₁)
    have hy₀_V₁ : e.symm w₀ ∈ V₁ := ⟨hy₀, mem_extChartAt_source x₁⟩
    let g_tb : E → TangentBundle 𝓘(ℝ, E) X := fun y => ⟨φ.symm y, Dψ y (e.symm v₀)⟩
    have hg_tb : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ g_tb (e.symm w₀) := by
      rw [Bundle.contMDiffAt_totalSpace]
      have hbase : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (e.symm w₀) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hy₀)
      refine ⟨hbase, ?_⟩
      have htrans : ContDiffOn ℝ ∞ (φ₁ ∘ φ.symm) V₁ := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₁)).comp
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).mono inter_subset_left)
          (fun _ hy => by simpa [φ₁, extChartAt_source] using hy.2)
      have hev : (fun y => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (g_tb (e.symm w₀)).1 (g_tb y)).2) =ᶠ[𝓝 (e.symm w₀)]
          fun y => fderiv ℝ (φ₁ ∘ φ.symm) y (e.symm v₀) := by
        filter_upwards [hV₁_open.mem_nhds hy₀_V₁] with y hy
        have hys : φ.symm y ∈ (chartAt E x₁).source := by simpa [φ₁, extChartAt_source] using hy.2
        have hφ₁_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm y) := mdifferentiableAt_extChartAt hys
        have hψ_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds hy.1)).mdifferentiableAt (by simp)
        have hchain : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ₁ ∘ φ.symm) y =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm y)).comp (Dψ y) :=
          mfderiv_comp y hφ₁_m hψ_m
        have hmf_fd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ₁ ∘ φ.symm) y = fderiv ℝ (φ₁ ∘ φ.symm) y :=
          mfderiv_eq_fderiv
        have h2 : chartD x₁ (φ.symm y) = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm y)
            (extChartAt 𝓘(ℝ, E) x₁)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) (φ.symm y) (φ.symm y)) :=
          (mdifferentiableAt_extChartAt hys).mfderiv
        change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (g_tb y)).2 = _
        rw [TangentBundle.trivializationAt_apply]
        have hstep := DFunLike.congr_fun h2 (Dψ y (e.symm v₀))
        exact hstep.symm.trans (DFunLike.congr_fun (hmf_fd.symm.trans hchain) (e.symm v₀)).symm
      exact (contMDiffAt_iff_contDiffAt.mpr
        (((htrans.fderiv_of_isOpen hV₁_open (by simp)).contDiffAt (hV₁_open.mem_nhds hy₀_V₁)).clm_apply
          contDiffAt_const)).congr_of_eventuallyEq hev
    have hcomp_F : ContMDiffWithinAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, E).tangent ∞ (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => F (q.1, g_tb (e.symm q.2)))
        (AN.floerSimplex n ×ˢ V_open) (s₀, w₀) := by
      have harg : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
          (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E).tangent) ∞
          (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => (q.1, g_tb (e.symm q.2))) (s₀, w₀) :=
        contMDiffAt_fst.prod_mk
          ((hg_tb.comp w₀ e.symm.contDiff.contMDiff.contMDiffAt).comp (s₀, w₀) contMDiffAt_snd)
      have hF_at : ContMDiffWithinAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
          F (AN.floerSimplex n ×ˢ Set.univ) (s₀, g_tb (e.symm w₀)) :=
        hF_smooth (s₀, g_tb (e.symm w₀)) ⟨hs₀, trivial⟩
      exact ContMDiffWithinAt.comp (s₀, w₀) hF_at harg.contMDiffWithinAt
        (fun q hq => ⟨hq.1, trivial⟩)
    have hbase_eq : (F (s₀, g_tb (e.symm w₀))).1 = x₁ := by
      have h1 := hF_eq ⟨s₀, hs₀⟩ (φ.symm (e.symm w₀)) (Dψ (e.symm w₀) (e.symm v₀))
      change (F (s₀, ⟨φ.symm (e.symm w₀), Dψ (e.symm w₀) (e.symm v₀)⟩)).1 = x₁
      rw [h1]
    have hF_snd_x1 : ContMDiffWithinAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, E) ∞
        (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) =>
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (F (q.1, g_tb (e.symm q.2)))).2)
        (AN.floerSimplex n ×ˢ V_open) (s₀, w₀) := by
      have h := ((Bundle.contMDiffWithinAt_totalSpace _).mp hcomp_F).2
      rwa [hbase_eq] at h
    let W₁ := φ₁.target ∩ φ₁.symm ⁻¹' φ.source
    have hW₁o : IsOpen W₁ :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x₁) (isOpen_extChartAt_source x₀)
    have hφ₁x₁_W₁ : φ₁ x₁ ∈ W₁ :=
      ⟨mem_extChartAt_target x₁, by
        simp only [mem_preimage, φ₁.left_inv (mem_extChartAt_source x₁)]
        exact hx₁_src⟩
    let trans_back : E → E := fun y => φ (φ₁.symm y)
    let trans_fwd : E → E := fun y => φ₁ (φ.symm y)
    have htrans_back : ContDiffOn ℝ ∞ trans_back W₁ := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).mono inter_subset_left)
        (fun _ hz => by simpa [φ, extChartAt_source] using hz.2)
    have htrans_fwd : ContDiffOn ℝ ∞ trans_fwd V₁ := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₁)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).mono inter_subset_left)
        (fun _ hy => by simpa [φ₁, extChartAt_source] using hy.2)
    have hfwd_q : ContDiffAt ℝ ∞
        (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => trans_fwd (e.symm q.2)) (s₀, w₀) :=
      ContDiffAt.comp (g := trans_fwd)
        (f := fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => e.symm q.2) (s₀, w₀)
        (htrans_fwd.contDiffAt (hV₁_open.mem_nhds hy₀_V₁))
        (e.symm.contDiff.contDiffAt.comp (s₀, w₀) contDiffAt_snd)
    have hDchange : ContDiffAt ℝ ∞
        (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ trans_back (trans_fwd (e.symm q.2))) (s₀, w₀) :=
      ((htrans_back.fderiv_of_isOpen hW₁o (by simp)).contDiffAt (hW₁o.mem_nhds hφ₁x₁_W₁)).comp
        (s₀, w₀) hfwd_q
    have hDchange_m : ContMDiffWithinAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, E →L[ℝ] E) ∞
        (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ trans_back (trans_fwd (e.symm q.2)))
        (AN.floerSimplex n ×ˢ V_open) (s₀, w₀) := by
      rw [contMDiffWithinAt_iff]
      exact ⟨hDchange.continuousAt.continuousWithinAt, by simpa using hDchange.contDiffWithinAt⟩
    have hprod_within : ContMDiffWithinAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, E) ∞
        (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ trans_back (trans_fwd (e.symm q.2))
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (F (q.1, g_tb (e.symm q.2)))).2))
        (AN.floerSimplex n ×ˢ V_open) (s₀, w₀) :=
      hDchange_m.clm_apply hF_snd_x1
    have hcongr : ContMDiffWithinAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, E) ∞
        (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => Φ (q.1, e.symm q.2, e.symm v₀))
        (AN.floerSimplex n ×ˢ V_open) (s₀, w₀) := by
      refine hprod_within.congr_of_eventuallyEq ?_ ?_
      · have hnhds : (Set.univ : Set (Fin n → ℝ)) ×ˢ (e.symm ⁻¹' V₁) ∈ 𝓝 (s₀, w₀) :=
          (isOpen_univ.prod (hV₁_open.preimage e.symm.continuous)).mem_nhds ⟨trivial, hy₀_V₁⟩
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with q hqV hqS
        have hp_mem : q.1 ∈ AN.floerSimplex n := hqS.1
        let p : AN.FloerSimplex n := ⟨q.1, hp_mem⟩
        have hqU : e.symm q.2 ∈ φ.target := hqV.2.1
        have hq1 : φ.symm (e.symm q.2) ∈ φ₁.source := hqV.2.2
        have hq1' : φ.symm (e.symm q.2) ∈ (chartAt E x₁).source := by
          rwa [extChartAt_source] at hq1
        have hq0 : φ.symm (e.symm q.2) ∈ φ.source := φ.map_target hqU
        have hq0' : φ.symm (e.symm q.2) ∈ (chartAt E x₀).source := by
          rwa [extChartAt_source] at hq0
        let x := φ.symm (e.symm q.2)
        let w : E := show E from (σ.almostComplex p).endo x (Dψ (e.symm q.2) (e.symm v₀))
        have hFq : F (q.1, g_tb (e.symm q.2)) = ⟨x, w⟩ :=
          hF_eq p x (Dψ (e.symm q.2) (e.symm v₀))
        dsimp only [Φ]
        change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ (F (q.1, g_tb (e.symm q.2)))).2 = _
        rw [hFq]
        have htriv0 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) X)).2 =
            chartD x₀ x w := by
          have h2 : chartD x₀ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x
              (extChartAt 𝓘(ℝ, E) x₀)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
            (mdifferentiableAt_extChartAt hq0').mfderiv
          rw [h2, TangentBundle.trivializationAt_apply]; rfl
        have htriv1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) X)).2 =
            chartD x₁ x w := by
          have h2 : chartD x₁ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x
              (extChartAt 𝓘(ℝ, E) x₁)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
            (mdifferentiableAt_extChartAt hq1').mfderiv
          rw [h2, TangentBundle.trivializationAt_apply]; rfl
        rw [htriv0, htriv1]
        have hφ₁_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x := mdifferentiableAt_extChartAt hq1'
        have hφ₁s_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.symm (φ₁ x) :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).contMDiffAt
            ((isOpen_extChartAt_target x₁).mem_nhds (φ₁.map_source hq1))).mdifferentiableAt (by simp)
        have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := mdifferentiableAt_extChartAt hq0'
        have hφ_diff' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ₁.symm (φ₁ x)) := by
          rwa [φ₁.left_inv hq1]
        have hev_φ : ((φ ∘ φ₁.symm) ∘ φ₁) =ᶠ[𝓝 x] φ := by
          filter_upwards [(isOpen_extChartAt_source x₁).mem_nhds hq1] with z hz
          simp only [Function.comp_apply, φ₁.left_inv hz]
        have hchain : fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x) (chartD x₁ x w) = chartD x₀ x w := by
          rw [← mfderiv_eq_fderiv]
          have h1 := mfderiv_comp x (hφ_diff'.comp (φ₁ x) hφ₁s_diff) hφ₁_diff
          have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((φ ∘ φ₁.symm) ∘ φ₁) x =
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := hev_φ.mfderiv_eq
          exact (DFunLike.congr_fun (h1.symm.trans h2) w)
        exact hchain.symm
      · have hq0' : x₁ ∈ (chartAt E x₀).source := by rwa [extChartAt_source] at hx₁_src
        have hq1' : x₁ ∈ (chartAt E x₁).source := mem_chart_source E x₁
        let p₀ : AN.FloerSimplex n := ⟨s₀, hs₀⟩
        let w : E := show E from (σ.almostComplex p₀).endo x₁ (Dψ (e.symm w₀) (e.symm v₀))
        have hFq : F (s₀, g_tb (e.symm w₀)) = ⟨x₁, w⟩ :=
          hF_eq p₀ x₁ (Dψ (e.symm w₀) (e.symm v₀))
        dsimp only [Φ]
        change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ (F (s₀, g_tb (e.symm w₀)))).2 = _
        rw [hFq]
        have htriv0 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ (⟨x₁, w⟩ : TangentBundle 𝓘(ℝ, E) X)).2 =
            chartD x₀ x₁ w := by
          have h2 : chartD x₀ x₁ = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x₁
              (extChartAt 𝓘(ℝ, E) x₀)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x₁ x₁) :=
            (mdifferentiableAt_extChartAt hq0').mfderiv
          rw [h2, TangentBundle.trivializationAt_apply]; rfl
        have htriv1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (⟨x₁, w⟩ : TangentBundle 𝓘(ℝ, E) X)).2 =
            chartD x₁ x₁ w := by
          have h2 : chartD x₁ x₁ = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x₁
              (extChartAt 𝓘(ℝ, E) x₁)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x₁ x₁) :=
            (mdifferentiableAt_extChartAt hq1').mfderiv
          rw [h2, TangentBundle.trivializationAt_apply]; rfl
        rw [htriv0, htriv1]
        have hφ₁_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x₁ := mdifferentiableAt_extChartAt hq1'
        have hφ₁s_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.symm (φ₁ x₁) :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).contMDiffAt
            ((isOpen_extChartAt_target x₁).mem_nhds (mem_extChartAt_target x₁))).mdifferentiableAt (by simp)
        have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₁ := mdifferentiableAt_extChartAt hq0'
        have hφ_diff' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ₁.symm (φ₁ x₁)) := by
          rwa [φ₁.left_inv (mem_extChartAt_source x₁)]
        have hev_φ : ((φ ∘ φ₁.symm) ∘ φ₁) =ᶠ[𝓝 x₁] φ := by
          filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₁).mem_nhds
            (mem_extChartAt_source (I := 𝓘(ℝ, E)) x₁)] with z hz
          simp only [Function.comp_apply, φ₁.left_inv hz]
        have hchain : fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x₁) (chartD x₁ x₁ w) = chartD x₀ x₁ w := by
          rw [← mfderiv_eq_fderiv]
          have h1 := mfderiv_comp x₁ (hφ_diff'.comp (φ₁ x₁) hφ₁s_diff) hφ₁_diff
          have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((φ ∘ φ₁.symm) ∘ φ₁) x₁ =
              mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₁ := hev_φ.mfderiv_eq
          exact (DFunLike.congr_fun (h1.symm.trans h2) w)
        exact hchain.symm
    have hres : ContMDiffWithinAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 1
        (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => e (Φ (q.1, e.symm q.2, e.symm v₀)))
        (AN.floerSimplex n ×ˢ V_open) (s₀, w₀) :=
      (e.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt (s₀, w₀) hcongr).of_le
        (WithTop.coe_le_coe.mpr le_top)
    rw [contMDiffWithinAt_iff] at hres ⊢
    exact ⟨hres.1, by simpa [V_open, φ, extChartAt_target] using hres.2⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_uniform_Je_bound (x₀ : X) {d : ℕ} (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    let φ := extChartAt 𝓘(ℝ, E) x₀
    let z₀ := e (φ x₀)
    let V_open := e.symm ⁻¹' φ.target
    (∀ p : AN.FloerSimplex n, ContDiffOn ℝ ∞ (JeOf σ x₀ e p) V_open) ∧
    (∀ (p : AN.FloerSimplex n) (w : EuclideanSpace ℝ (Fin d)), w ∈ V_open →
      ∀ ξ, JeOf σ x₀ e p w (JeOf σ x₀ e p w ξ) = -ξ) ∧
    ∃ r₀ > 0, Metric.closedBall z₀ r₀ ⊆ V_open ∧
      ∃ C > 0, ∀ (p : AN.FloerSimplex n) (w : EuclideanSpace ℝ (Fin d)),
        w ∈ Metric.closedBall z₀ r₀ → ‖fderiv ℝ (JeOf σ x₀ e p) w‖ ≤ C := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let y₀ : E := φ x₀
  let z₀ : EuclideanSpace ℝ (Fin d) := e y₀
  let V_open : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' φ.target
  have hV_open : IsOpen V_open := (isOpen_extChartAt_target x₀).preimage e.symm.continuous
  have hz₀_V : z₀ ∈ V_open := by
    show e.symm (e y₀) ∈ φ.target
    rw [e.symm_apply_apply]
    exact mem_extChartAt_target x₀
  -- Define `Je p w` on `V_open` for every `p : AN.FloerSimplex n`.
  let conj : (E →L[ℝ] E) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E (EuclideanSpace ℝ (Fin d))
      |>.flip e.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.compL ℝ E E (EuclideanSpace ℝ (Fin d)) e.toContinuousLinearMap)
  let Je : AN.FloerSimplex n → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    JeOf σ x₀ e
  have hJe_eq_conj : ∀ p w, Je p w = conj (chartRep (σ.almostComplex p).endo x₀ (e.symm w)) :=
    fun _ _ => rfl
  have hJe_cd : ∀ p : AN.FloerSimplex n, ContDiffOn ℝ ∞ (Je p) V_open := fun p => by
    have hsm : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, (σ.almostComplex p).endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
      obtain ⟨F, hF_smooth, hF_eq⟩ := σ.complex_smooth
      have hfun : (fun v : TangentBundle 𝓘(ℝ, E) X =>
            (⟨v.1, (σ.almostComplex p).endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) =
          fun v => F (p.val, v) := by
        funext ⟨x, v⟩; exact (hF_eq p x v).symm
      rw [hfun]
      have hmap : ContMDiff 𝓘(ℝ, E).tangent (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E).tangent) ∞
          (fun v : TangentBundle 𝓘(ℝ, E) X => (p.val, v)) :=
        contMDiff_const.prod_mk contMDiff_id
      exact hF_smooth.comp_contMDiff hmap (fun _ => ⟨p.property, trivial⟩)
    exact conj.contDiff.comp_contDiffOn
      ((contDiffOn_chartRep (σ.almostComplex p).endo hsm x₀).comp
        e.symm.contDiff.contDiffOn (fun _ hw => hw))
  have hJe_sq : ∀ (p : AN.FloerSimplex n) (w : EuclideanSpace ℝ (Fin d)), w ∈ V_open →
      ∀ ξ, Je p w (Je p w ξ) = -ξ := by
    intro p w hw ξ
    have hx_src : φ.symm (e.symm w) ∈ φ.source := φ.map_target hw
    have h1 : e.symm (Je p w ξ) = chartRep (σ.almostComplex p).endo x₀ (e.symm w) (e.symm ξ) := by
      simp [Je, JeOf]
    have hrep_sq : ∀ v : E,
        chartRep (σ.almostComplex p).endo x₀ (e.symm w)
          (chartRep (σ.almostComplex p).endo x₀ (e.symm w) v) = -v := by
      intro v
      have hback : φ (φ.symm (e.symm w)) = e.symm w := φ.right_inv hw
      let x := φ.symm (e.symm w)
      let Dψ : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (e.symm w)
      have hcomp_id : (chartD x₀ x).comp Dψ = ContinuousLinearMap.id ℝ E := by
        have hφ_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x :=
          mdifferentiableAt_extChartAt (by simpa [φ, extChartAt_source] using hx_src)
        have hψ_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (e.symm w) :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds hw)).mdifferentiableAt (by simp)
        have hev : (φ ∘ φ.symm) =ᶠ[𝓝 (e.symm w)] id := by
          filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hw] with u hu
          exact φ.right_inv hu
        have h2 := mfderiv_comp (e.symm w) (g := φ) (f := φ.symm) hφ_m hψ_m
        have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) (e.symm w) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id (e.symm w) :=
          hev.mfderiv_eq
        rw [mfderiv_id] at h3
        exact h2.symm.trans h3
      have hinv_id : Dψ.comp (chartD x₀ x) = ContinuousLinearMap.id ℝ E := by
        have hφ_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x :=
          mdifferentiableAt_extChartAt (by simpa [φ, extChartAt_source] using hx_src)
        have hψ_m : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (e.symm w) :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
            ((isOpen_extChartAt_target x₀).mem_nhds hw)).mdifferentiableAt (by simp)
        have hev : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
          filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx_src] with z hz
          exact φ.left_inv hz
        have h2 := mfderiv_comp x (g := φ.symm) (f := φ) (by rwa [hback]) hφ_m
        have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x :=
          hev.mfderiv_eq
        rw [mfderiv_id] at h3
        rw [hback] at h2
        exact h2.symm.trans h3
      change chartD x₀ x (show E from (σ.almostComplex p).endo x (Dψ (chartD x₀ x (show E from (σ.almostComplex p).endo x (Dψ v))))) = -v
      have hcancel := DFunLike.congr_fun hinv_id (show E from (σ.almostComplex p).endo x (Dψ v))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcancel
      let dφ : E →L[ℝ] E := chartD x₀ x
      have hstep1 : (show E from (σ.almostComplex p).endo x (Dψ (dφ (show E from (σ.almostComplex p).endo x (Dψ v))))) =
          (show E from (σ.almostComplex p).endo x ((σ.almostComplex p).endo x (Dψ v))) :=
        congrArg (fun w : E => (show E from (σ.almostComplex p).endo x w)) hcancel
      have hstep2 : (show E from (σ.almostComplex p).endo x ((σ.almostComplex p).endo x (Dψ v))) = -(Dψ v) :=
        (σ.almostComplex p).sq x (Dψ v)
      have h1 := congrArg dφ (hstep1.trans hstep2)
      have hneg : dφ (-(Dψ v)) = -(dφ (Dψ v)) := dφ.map_neg (Dψ v)
      have hcancel2 := DFunLike.congr_fun hcomp_id v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcancel2
      exact h1.trans (hneg.trans (congrArg Neg.neg hcancel2))
    show e (chartRep (σ.almostComplex p).endo x₀ (e.symm w) (e.symm (Je p w ξ))) = -ξ
    rw [h1, hrep_sq (e.symm ξ), map_neg, e.apply_symm_apply]
  -- Pick a compact closed ball `closedBall z₀ r₀ ⊆ V_open` and bound `‖fderiv ℝ (Je p) w‖`
  -- UNIFORMLY over `(p, w) ∈ AN.FloerSimplex n × closedBall z₀ r₀` using `σ.complex_smooth`!
  obtain ⟨r₁, hr₁_pos, hball_r₁⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_V
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hcb_sub : Metric.closedBall z₀ r₀ ⊆ V_open :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hball_r₁
  obtain ⟨Φ, hΦ_eq, hG_cd⟩ := exists_smooth_chartRep_ext σ x₀ e
  -- Use local `contDiffOn_succ_iff_hasFDerivWithinAt` + compactness of `AN.floerSimplex n ×ˢ closedBall z₀ r₀`
  -- on each basis vector `v_j = EuclideanSpace.single j 1` to bound `‖fderiv ℝ (Je p) w‖` uniformly!
  have hC_ex : ∃ C : ℝ, 0 < C ∧ ∀ (p : AN.FloerSimplex n) (w : EuclideanSpace ℝ (Fin d)),
      w ∈ Metric.closedBall z₀ r₀ → ‖fderiv ℝ (Je p) w‖ ≤ C := by
    have hcomp_prod : IsCompact (AN.floerSimplex n ×ˢ Metric.closedBall z₀ r₀) := by
      have hsimp_comp : IsCompact (AN.floerSimplex n) := by
        have h1 : AN.floerSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
          fun x hx i _ => hx.2 i
        have hclosed : IsClosed (AN.floerSimplex n) := by
          have hmono : IsClosed {x : Fin n → ℝ | Monotone x} := by
            have heq : {x : Fin n → ℝ | Monotone x} =
                ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j} := by
              ext x; simp [Monotone]
            rw [heq]
            exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
              isClosed_le (continuous_apply i) (continuous_apply j)
          have hbd : IsClosed {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := by
            have heq : {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} =
                ⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j} ∩ {x : Fin n → ℝ | x j ≤ 1} := by
              ext x; simp
            rw [heq]
            exact isClosed_iInter fun j =>
              (isClosed_le continuous_const (continuous_apply j)).inter
                (isClosed_le (continuous_apply j) continuous_const)
          exact hmono.inter hbd
        exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed h1
      exact hsimp_comp.prod (isCompact_closedBall z₀ r₀)
    have hbound_j : ∀ j : Fin d, ∃ M_j : ℝ, 0 ≤ M_j ∧
        ∀ (p : AN.FloerSimplex n) (w : EuclideanSpace ℝ (Fin d)), w ∈ Metric.closedBall z₀ r₀ →
          ‖fderiv ℝ (fun u => Je p u (EuclideanSpace.single j (1 : ℝ))) w‖ ≤ M_j := by
      intro j
      let vj := EuclideanSpace.single j (1 : ℝ)
      let G := fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin d) => e (Φ (q.1, e.symm q.2, e.symm vj))
      have hG_loc := (contDiffOn_succ_iff_hasFDerivWithinAt (𝕜 := ℝ) (n := 0) (by simp)).mp (hG_cd vj)
      have hloc_bd : ∀ q₀ ∈ AN.floerSimplex n ×ˢ Metric.closedBall z₀ r₀,
          ∃ W : Set ((Fin n → ℝ) × EuclideanSpace ℝ (Fin d)), IsOpen W ∧ q₀ ∈ W ∧
            ∃ M : ℝ, 0 ≤ M ∧ ∀ (p : AN.FloerSimplex n) (w : EuclideanSpace ℝ (Fin d)),
              w ∈ Metric.closedBall z₀ r₀ → (p.val, w) ∈ W →
                ‖fderiv ℝ (fun u => Je p u vj) w‖ ≤ M := by
        intro q₀ hq₀
        have hq₀S : q₀ ∈ AN.floerSimplex n ×ˢ V_open := ⟨hq₀.1, hcb_sub hq₀.2⟩
        obtain ⟨u, hu_nhds, _, f', hf'_has, hf'_cd0⟩ := hG_loc q₀ hq₀S
        rw [Set.insert_eq_of_mem hq₀S, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hu_nhds
        obtain ⟨V₀, hV₀_nhds, hV₀_sub⟩ := hu_nhds
        obtain ⟨W₀, hW₀_sub, hW₀_open, hq₀_W₀⟩ := mem_nhds_iff.mp hV₀_nhds
        have hf'_cont : ContinuousWithinAt f' u q₀ :=
          (contDiffOn_zero.mp hf'_cd0).continuousWithinAt (hV₀_sub ⟨hW₀_sub hq₀_W₀, hq₀S⟩)
        have hnorm_cont : ContinuousWithinAt (fun q => ‖f' q‖) u q₀ := hf'_cont.norm
        have hbd_nhds : {q | ‖f' q‖ < ‖f' q₀‖ + 1} ∈ 𝓝[u] q₀ :=
          hnorm_cont (Iio_mem_nhds (lt_add_one _))
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hbd_nhds
        obtain ⟨V₁, hV₁_nhds, hV₁_sub⟩ := hbd_nhds
        obtain ⟨W₁, hW₁_sub, hW₁_open, hq₀_W₁⟩ := mem_nhds_iff.mp hV₁_nhds
        refine ⟨W₀ ∩ W₁, hW₀_open.inter hW₁_open, ⟨hq₀_W₀, hq₀_W₁⟩, ‖f' q₀‖ + 1, by positivity, ?_⟩
        intro p w hw hpw
        have hmem_u : (p.val, w) ∈ u := hV₀_sub ⟨hW₀_sub hpw.1, p.property, hcb_sub hw⟩
        have hhas : HasFDerivWithinAt G (f' (p.val, w)) u (p.val, w) := hf'_has (p.val, w) hmem_u
        have hnorm_le : ‖f' (p.val, w)‖ ≤ ‖f' q₀‖ + 1 :=
          (hV₁_sub ⟨hW₁_sub hpw.2, hmem_u⟩).le
        have hW₀_w : {w' : EuclideanSpace ℝ (Fin d) | (p.val, w') ∈ W₀} ∩ V_open ∈ 𝓝 w :=
          ((hW₀_open.preimage (continuous_const.prod_mk continuous_id)).inter hV_open).mem_nhds
            ⟨hpw.1, hcb_sub hw⟩
        have hinr : HasFDerivWithinAt (fun w' => (p.val, w'))
            (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d)))
            ({w' | (p.val, w') ∈ W₀} ∩ V_open) w :=
          ((hasFDerivAt_const p.val w).prod (hasFDerivAt_id w)).hasFDerivWithinAt
        have hcomp := hhas.comp w hinr (fun w' hw' => hV₀_sub ⟨hW₀_sub hw'.1, p.property, hw'.2⟩)
        have hhas_w : HasFDerivAt (fun w' => G (p.val, w'))
            ((f' (p.val, w)).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d)))) w :=
          hcomp.hasFDerivAt hW₀_w
        have hev_eq : (fun u => Je p u vj) =ᶠ[𝓝 w] fun u => G (p.val, u) := by
          filter_upwards [hV_open.mem_nhds (hcb_sub hw)] with u' hu'
          show e (chartRep (σ.almostComplex p).endo x₀ (e.symm u') (e.symm vj)) =
            e (Φ (p.val, e.symm u', e.symm vj))
          rw [hΦ_eq p (e.symm u') hu' (e.symm vj)]
        have hfd_eq : fderiv ℝ (fun u => Je p u vj) w =
            (f' (p.val, w)).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d))) :=
          (hhas_w.congr_of_eventuallyEq hev_eq).fderiv
        rw [hfd_eq]
        have hinr_norm : ‖ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
          apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          intro x; simp [Prod.norm_def]
        calc
          ‖(f' (p.val, w)).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d)))‖
              ≤ ‖f' (p.val, w)‖ * ‖ContinuousLinearMap.inr ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin d))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖f' (p.val, w)‖ * 1 := by gcongr
          _ = ‖f' (p.val, w)‖ := mul_one _
          _ ≤ ‖f' q₀‖ + 1 := hnorm_le
      choose W hW_open hW_mem M_loc hM_loc_nn hM_loc_le using
        fun q₀ : ↑(AN.floerSimplex n ×ˢ Metric.closedBall z₀ r₀) => hloc_bd q₀.1 q₀.2
      obtain ⟨t, ht_cov⟩ := hcomp_prod.elim_finite_subcover W hW_open
        (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hW_mem ⟨q, hq⟩⟩)
      refine ⟨∑ q ∈ t, M_loc q, Finset.sum_nonneg fun q _ => hM_loc_nn q, fun p w hw => ?_⟩
      have hcov := ht_cov (⟨p.property, hw⟩ : (p.val, w) ∈ AN.floerSimplex n ×ˢ Metric.closedBall z₀ r₀)
      rw [Set.mem_iUnion₂] at hcov
      obtain ⟨q₀, hq₀_t, hpw⟩ := hcov
      exact (hM_loc_le q₀ p w hw hpw).trans
        (Finset.single_le_sum (fun q _ => hM_loc_nn q) hq₀_t)
    choose M_j hM_j_nn hM_j_le using hbound_j
    have hsum_nn : 0 ≤ ∑ j : Fin d, M_j j := Finset.sum_nonneg fun j _ => hM_j_nn j
    refine ⟨1 + ∑ j : Fin d, M_j j, by linarith only [hsum_nn], ?_⟩
    intro p w hw
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hsum_nn])
    intro h_vec
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by linarith only [hsum_nn]) (norm_nonneg h_vec))
    intro ξ
    -- Expand `ξ = ∑ j, ξ j • EuclideanSpace.single j 1`.
    have hξ_sum : ξ = ∑ j : Fin d, (ξ j) • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr ξ).symm
    have hdiff_Je : DifferentiableAt ℝ (Je p) w :=
      ((hJe_cd p).contDiffAt (hV_open.mem_nhds (hcb_sub hw))).differentiableAt (by simp)
    have hfd_eval : ∀ v : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (Je p) w h_vec v = fderiv ℝ (fun u => Je p u v) w h_vec := by
      intro v
      have h1 := (hdiff_Je.hasFDerivAt.clm_apply (hasFDerivAt_const v w)).fderiv
      have h2 := DFunLike.congr_fun h1 h_vec
      simpa using h2.symm
    calc
      ‖fderiv ℝ (Je p) w h_vec ξ‖
          = ‖∑ j : Fin d, (ξ j) • fderiv ℝ (Je p) w h_vec (EuclideanSpace.single j 1)‖ := by
        conv_lhs => rw [hξ_sum]
        rw [map_sum]; simp_rw [map_smul]
      _ ≤ ∑ j : Fin d, ‖(ξ j) • fderiv ℝ (Je p) w h_vec (EuclideanSpace.single j 1)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖ξ‖ * (M_j j * ‖h_vec‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, hfd_eval]
        have h1 : ‖ξ j‖ ≤ ‖ξ‖ := by
          rw [EuclideanSpace.norm_eq]
          exact Real.le_sqrt_of_sq_le
            (Finset.single_le_sum (fun i _ => sq_nonneg ‖ξ i‖) (Finset.mem_univ j))
        have h2 : ‖fderiv ℝ (fun u => Je p u (EuclideanSpace.single j 1)) w h_vec‖ ≤ M_j j * ‖h_vec‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hM_j_le j p w hw) (norm_nonneg h_vec))
        exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ = (∑ j : Fin d, M_j j) * ‖h_vec‖ * ‖ξ‖ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ (1 + ∑ j : Fin d, M_j j) * ‖h_vec‖ * ‖ξ‖ := by
        have hnn : 0 ≤ ‖h_vec‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith only [hnn]
  exact ⟨hJe_cd, hJe_sq, r₀, hr₀_pos, hcb_sub, hC_ex⟩

/-- Uniform small-ball constancy over all `p ∈ AN.FloerSimplex n`: around every `x₀ : X`, there
exists an open neighborhood `U ∋ x₀` (independent of `p`) such that any smooth `J`-holomorphic
sphere `u : AN.RiemannSphere → X` with `J.ac = σ.almostComplex p` and `∀ z, u z ∈ U` is constant. -/
theorem exists_small_nhds_bubble_const (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∀ (p : AN.FloerSimplex n) (J : GW.TameJ M), J.ac = σ.almostComplex p →
        ∀ (u : AN.RiemannSphere → X),
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u →
        (∀ z : AN.RiemannSphere,
          ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.CR J u z) →
        (∀ z : AN.RiemannSphere, u z ∈ U) →
        ∀ z₁ z₂ : AN.RiemannSphere, u z₁ = u z₂ := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  letI : T2Space E := metric_t2Space
  letI : T2Space ℝ := metric_t2Space
  let d : ℕ := Module.finrank ℝ E
  letI : T2Space (EuclideanSpace ℝ (Fin d)) := metric_t2Space
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) := modelToEuclidean E
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let z₀ : EuclideanSpace ℝ (Fin d) := e (φ x₀)
  let V_open : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' φ.target
  have hV_open : IsOpen V_open := (isOpen_extChartAt_target x₀).preimage e.symm.continuous
  let Je := JeOf σ x₀ e
  obtain ⟨hJe_cd, hJe_sq, r₀, hr₀_pos, hcb_sub, C, hC_pos, hC_bound⟩ :=
    exists_uniform_Je_bound σ x₀ e
  let δ : ℝ := min r₀ (1 / (2 * C))
  have hδ_pos : 0 < δ := lt_min hr₀_pos (by positivity)
  let U : Set X := φ.source ∩ φ ⁻¹' (e ⁻¹' Metric.ball z₀ δ)
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      (Metric.isOpen_ball.preimage e.continuous)
  have hx₀_U : x₀ ∈ U := ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hδ_pos⟩
  refine ⟨U, hU_open, hx₀_U, fun p J hJac u hu_smooth hu_cr hu_in => ?_⟩
  -- Define `F_u : AN.RiemannSphere → EuclideanSpace ℝ (Fin d)` by `F_u z = e (φ (u z)) - z₀`.
  let F_u : AN.RiemannSphere → EuclideanSpace ℝ (Fin d) := fun z => e (φ (u z)) - z₀
  have hF_u_cont : Continuous F_u := by
    have h1 : Continuous (fun z => φ (u z)) :=
      (continuousOn_extChartAt x₀).comp_continuous hu_smooth.continuous (fun z => (hu_in z).1)
    exact (e.continuous.comp h1).sub continuous_const
  have hF_u_small : ∀ z : AN.RiemannSphere, ‖F_u z‖ < δ := fun z => by
    have h1 := (hu_in z).2
    simpa [F_u, Metric.mem_ball, dist_eq_norm] using h1
  -- On every complex chart `ψ := extChartAt 𝓘(ℂ, ℂ) p₀` of `AN.RiemannSphere`,
  -- `v := F_u ∘ ψ.symm` satisfies all hypotheses of `laplacian_norm_sq_ge`!
  have hchart_props : ∀ p₀ : AN.RiemannSphere,
      let ψ := extChartAt 𝓘(ℂ, ℂ) p₀
      let W := ψ.target
      let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F_u (ψ.symm w)
      IsOpen W ∧ ψ p₀ ∈ W ∧ ContDiffOn ℝ ∞ v W ∧
      (∀ w ∈ W, v w + z₀ ∈ V_open) ∧
      (∀ w ∈ W, ‖fderiv ℝ (Je p) (v w + z₀)‖ ≤ C) ∧
      (∀ w ∈ W, ‖v w‖ ≤ 1 / (2 * C)) ∧
      (∀ w ∈ W, fderiv ℝ v w 1 + Je p (v w + z₀) (fderiv ℝ v w Complex.I) = 0) := by
    intro p₀
    let ψ := extChartAt 𝓘(ℂ, ℂ) p₀
    let W := ψ.target
    let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F_u (ψ.symm w)
    have hW_open : IsOpen W := isOpen_extChartAt_target p₀
    have hw₀_W : ψ p₀ ∈ W := mem_extChartAt_target p₀
    have hψ_symm_cd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ.symm W :=
      contMDiffOn_extChartAt_symm p₀
    have hψ_symm_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm W := by
      intro w hw
      refine ContMDiffAt.contMDiffWithinAt ?_
      have h1 := hψ_symm_cd.contMDiffAt (hW_open.mem_nhds hw)
      rw [contMDiffAt_iff] at h1 ⊢
      exact ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
    have hv_cd : ContDiffOn ℝ ∞ v W := by
      rw [← contMDiffOn_iff_contDiffOn]
      have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u ∘ ψ.symm) W :=
        hu_smooth.comp_contMDiffOn hψ_symm_real
      have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (φ ∘ (u ∘ ψ.symm)) W :=
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp h1
          (fun w _ => by simpa [φ, extChartAt_source] using (hu_in (ψ.symm w)).1)
      have h3 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
          (fun w => e (φ (u (ψ.symm w))) - z₀) W :=
        (e.contDiff.contMDiff.comp_contMDiffOn h2).sub contMDiffOn_const
      exact h3
    have hv_mem_cb : ∀ w ∈ W, v w + z₀ ∈ Metric.closedBall z₀ r₀ := fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact (hF_u_small (ψ.symm w)).le.trans (min_le_left _ _)
    have hv_mem : ∀ w ∈ W, v w + z₀ ∈ V_open := fun w hw => hcb_sub (hv_mem_cb w hw)
    have hJe_bd : ∀ w ∈ W, ‖fderiv ℝ (Je p) (v w + z₀)‖ ≤ C := fun w hw =>
      hC_bound p _ (hv_mem_cb w hw)
    have hv_small : ∀ w ∈ W, ‖v w‖ ≤ 1 / (2 * C) := fun w _ =>
      (hF_u_small (ψ.symm w)).le.trans (min_le_right _ _)
    have hv_hol : ∀ w ∈ W, fderiv ℝ v w 1 + Je p (v w + z₀) (fderiv ℝ v w Complex.I) = 0 := by
      intro w hw
      let q := ψ.symm w
      have hψ_diff_C : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm w :=
        (hψ_symm_cd.contMDiffAt (hW_open.mem_nhds hw)).mdifferentiableAt (by simp)
      have hψ_diff_R : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w :=
        (hψ_symm_real.contMDiffAt (hW_open.mem_nhds hw)).mdifferentiableAt (by simp)
      let DψC : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm w
      let DψR : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w
      have hDψ_eq : DψR = DψC.restrictScalars ℝ := by
        have hhasC := hψ_diff_C.hasMFDerivAt
        have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w (DψC.restrictScalars ℝ) := by
          refine ⟨hhasC.1, ?_⟩
          have h := hhasC.2
          simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
            modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
            Set.range_id] at h ⊢
          exact h.restrictScalars ℝ
        exact hhasR.mfderiv
      have hdψ_I : DψR Complex.I = Complex.I • DψR 1 := by
        rw [hDψ_eq]
        have h1 : Complex.I • (1 : ℂ) = Complex.I := by simp
        simpa [h1] using map_smul DψC Complex.I (1 : ℂ)
      have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u q) :=
        mdifferentiableAt_extChartAt (by simpa [φ, extChartAt_source] using (hu_in q).1)
      have hu_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u q := (hu_smooth q).mdifferentiableAt (by simp)
      let du : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u q
      have hv_fd : ∀ η : ℂ, fderiv ℝ v w η = e (chartD x₀ (u q) (du (DψR η))) := by
        intro η
        have hcomp1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ψ.symm) w := hu_diff.comp w hψ_diff_R
        have hcomp2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w =
            (chartD x₀ (u q)).comp (du.comp DψR) := by
          let duψ : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ψ.symm) w
          have hcm1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w : ℂ →L[ℝ] E) =
              (chartD x₀ (u q)).comp duψ :=
            mfderiv_comp w hφ_diff hcomp1
          have hcm2 : duψ = du.comp DψR :=
            mfderiv_comp w hu_diff hψ_diff_R
          exact hcm1.trans (congrArg (chartD x₀ (u q)).comp hcm2)
        have hinner : HasFDerivAt (fun t => φ (u (ψ.symm t)))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w) w := by
          have hd := hφ_diff.comp w hcomp1
          rw [mfderiv_eq_fderiv]; exact (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt
        have hv_hd : HasFDerivAt v
            (e.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ (u ∘ ψ.symm)) w)) w := by
          simpa using (e.hasFDerivAt.comp w hinner).sub (hasFDerivAt_const z₀ w)
        rw [hv_hd.fderiv, hcomp2]; rfl
      rw [hv_fd 1, hv_fd Complex.I, hdψ_I]
      have hcr_q : du (Complex.I • DψR 1) = (σ.almostComplex p).endo (u q) (du (DψR 1)) := by
        have h1 := hu_cr q (DψR 1)
        rw [hJac] at h1
        exact h1
      rw [hcr_q]
      have hvw_eq : v w + z₀ = e (φ (u q)) := by simp [v, F_u, q]
      have hJe_eval : Je p (v w + z₀) (e (chartD x₀ (u q) ((σ.almostComplex p).endo (u q) (du (DψR 1))))) =
          e (chartD x₀ (u q) ((σ.almostComplex p).endo (u q) ((σ.almostComplex p).endo (u q) (du (DψR 1))))) := by
        rw [hvw_eq]
        have hrep2 := chartRep_apply (σ.almostComplex p).endo x₀ (hu_in q).1
          ((σ.almostComplex p).endo (u q) (du (DψR 1)))
        simp only [Je, JeOf, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
        rw [← hrep2]
      rw [hJe_eval, (σ.almostComplex p).sq (u q) (du (DψR 1)), map_neg, map_neg, add_neg_cancel]
    exact ⟨hW_open, hw₀_W, hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩
  -- Step A: Strong maximum principle proves `‖F_u‖²` is constant on compact connected `AN.RiemannSphere`.
  have hconn_S : ConnectedSpace AN.RiemannSphere := by
    haveI : ConnectedSpace ℂ := inferInstance
    refine connectedSpace_iff_univ.mpr ⟨⟨OnePoint.infty, Set.mem_univ _⟩, ?_⟩
    have hdense : Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
      intro x
      induction x using OnePoint.rec with
      | coe z => exact subset_closure ⟨z, rfl⟩
      | infty =>
        haveI : NeBot (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, Filter.neBot_iff]
          intro hbot
          have hempty : (∅ : Set ℂ) ∈ Filter.cocompact ℂ := by rw [hbot]; trivial
          rw [Filter.mem_cocompact] at hempty
          obtain ⟨K, hKcomp, hKsub⟩ := hempty
          have hKuniv : K = Set.univ := by
            ext w; simp only [Set.mem_univ, iff_true]; by_contra hw; exact hKsub hw
          obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
          have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R :=
            hR (hKuniv.symm ▸ Set.mem_univ _)
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)] at hmem
          linarith only [hmem, le_max_left R 0]
        exact mem_closure_of_tendsto OnePoint.tendsto_coe_infty
          (Filter.Eventually.of_forall fun z => ⟨z, rfl⟩)
    have hpre : IsPreconnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _ OnePoint.continuous_coe.continuousOn
    have hpre_cl := hpre.closure
    rw [hdense.closure_eq] at hpre_cl
    exact hpre_cl
  let h : AN.RiemannSphere → ℝ := fun z => ‖F_u z‖ ^ 2
  have hh_cont : Continuous h := (hF_u_cont.norm).pow 2
  obtain ⟨z_max, _, hz_max⟩ := isCompact_univ.exists_isMaxOn ⟨OnePoint.infty, trivial⟩ hh_cont.continuousOn
  let M_max := h z_max
  let S_max : Set AN.RiemannSphere := {z | h z = M_max}
  have hS_max_closed : IsClosed S_max := isClosed_eq hh_cont continuous_const
  have hS_max_open : IsOpen S_max := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ hp₀
    obtain ⟨hW_open, hw₀_W, hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩ := hchart_props p₀
    let ψ := extChartAt 𝓘(ℂ, ℂ) p₀
    let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F_u (ψ.symm w)
    have hh_cd : ContDiffOn ℝ 2 (fun w => ‖v w‖ ^ 2) ψ.target := by
      have : (fun w => ‖v w‖ ^ 2) = fun w => inner (𝕜 := ℝ) (v w) (v w) := by
        funext w; exact (real_inner_self_eq_norm_sq (v w)).symm
      rw [this]
      exact (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).inner ℝ
        (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top))
    have hle_W : ∀ w ∈ ψ.target, ‖v w‖ ^ 2 ≤ M_max := fun w _ => hz_max (Set.mem_univ _)
    have heq_w₀ : ‖v (ψ p₀)‖ ^ 2 = M_max := by
      change h (ψ.symm (ψ p₀)) = M_max
      rw [ψ.left_inv (mem_extChartAt_source p₀)]; exact hp₀
    have hsub_W : ∀ w ∈ ψ.target, 0 ≤ laplacian (fun t => ‖v t‖ ^ 2) w := fun w hw =>
      le_trans (by positivity)
        (laplacian_norm_sq_ge hW_open hV_open (hJe_cd p) (hJe_sq p) hC_pos hv_cd hv_mem hv_hol hJe_bd hv_small hw)
    obtain ⟨r, hr_pos, hball_sub, hball_eq⟩ :=
      strong_max_principle_local hW_open hh_cd hw₀_W hle_W heq_w₀ hsub_W
    have hnbhd : ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p₀) r ∈ 𝓝 p₀ :=
      ((continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀)
        Metric.isOpen_ball).mem_nhds ⟨mem_extChartAt_source p₀, Metric.mem_ball_self hr_pos⟩
    filter_upwards [hnbhd] with q ⟨hq_src, hq_ball⟩
    have := hball_eq (ψ q) hq_ball
    change h (ψ.symm (ψ q)) = M_max at this
    rwa [ψ.left_inv hq_src] at this
  have hS_max_univ : S_max = Set.univ :=
    IsClopen.eq_univ ⟨hS_max_closed, hS_max_open⟩ ⟨z_max, rfl⟩
  -- Step B: Since `‖v‖² ≡ M_max` everywhere, `laplacian (‖v‖²) = 0`, so `fderiv ℝ v = 0`, so `F_u` is locally constant!
  have hF_const : ∀ z₁ z₂ : AN.RiemannSphere, F_u z₁ = F_u z₂ := by
    let S_F : Set AN.RiemannSphere := {z | F_u z = F_u OnePoint.infty}
    have hSF_closed : IsClosed S_F := isClosed_eq hF_u_cont continuous_const
    have hSF_open : IsOpen S_F := by
      rw [isOpen_iff_mem_nhds]
      intro p₀ hp₀
      obtain ⟨hW_open, hw₀_W, hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩ := hchart_props p₀
      let ψ := extChartAt 𝓘(ℂ, ℂ) p₀
      let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F_u (ψ.symm w)
      obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hW_open (ψ p₀) hw₀_W
      have hv_fd_zero : ∀ w ∈ Metric.ball (ψ p₀) r, fderiv ℝ v w = 0 := by
        intro w hw
        have hw_W : w ∈ ψ.target := hball_sub hw
        have hlap0 : laplacian (fun t => ‖v t‖ ^ 2) w = 0 := by
          have hconst_sq : (fun t => ‖v t‖ ^ 2) = fun _ => M_max := funext fun t => by
            have hmem : ψ.symm t ∈ S_max := by rw [hS_max_univ]; trivial
            exact hmem
          unfold laplacian
          rw [hconst_sq]
          simp [fderiv_const]
        have hineq := laplacian_norm_sq_ge hW_open hV_open (hJe_cd p) (hJe_sq p) hC_pos
          hv_cd hv_mem hv_hol hJe_bd hv_small hw_W
        rw [hlap0] at hineq
        have h1 : fderiv ℝ v w 1 = 0 := by
          have hsq : ‖fderiv ℝ v w 1‖ ^ 2 = 0 := by nlinarith only [hineq, sq_nonneg ‖fderiv ℝ v w 1‖, sq_nonneg ‖fderiv ℝ v w Complex.I‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        have hI : fderiv ℝ v w Complex.I = 0 := by
          have hsq : ‖fderiv ℝ v w Complex.I‖ ^ 2 = 0 := by nlinarith only [hineq, sq_nonneg ‖fderiv ℝ v w 1‖, sq_nonneg ‖fderiv ℝ v w Complex.I‖]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        ext η
        have hη : η = η.re • (1 : ℂ) + η.im • Complex.I := by simp [Complex.real_smul]
        conv_lhs => rw [hη]
        rw [map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero, add_zero, ContinuousLinearMap.zero_apply]
      have hv_const : ∀ w ∈ Metric.ball (ψ p₀) r, v w = v (ψ p₀) := fun w hw =>
        (convex_ball (ψ p₀) r).is_const_of_fderivWithin_eq_zero
          (fun t ht => ((hv_cd.contDiffAt (hW_open.mem_nhds (hball_sub ht))).differentiableAt (by simp)).differentiableWithinAt)
          (fun t ht => by rw [fderivWithin_of_isOpen Metric.isOpen_ball ht]; exact hv_fd_zero t ht)
          hw (Metric.mem_ball_self hr_pos)
      have hnbhd : ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p₀) r ∈ 𝓝 p₀ :=
        ((continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀)
          Metric.isOpen_ball).mem_nhds ⟨mem_extChartAt_source p₀, Metric.mem_ball_self hr_pos⟩
      filter_upwards [hnbhd] with q ⟨hq_src, hq_ball⟩
      have h1 := hv_const (ψ q) hq_ball
      change F_u (ψ.symm (ψ q)) = F_u (ψ.symm (ψ p₀)) at h1
      rw [ψ.left_inv hq_src, ψ.left_inv (mem_extChartAt_source p₀)] at h1
      exact h1.trans hp₀
    have hSF_univ : S_F = Set.univ := IsClopen.eq_univ ⟨hSF_closed, hSF_open⟩ ⟨OnePoint.infty, rfl⟩
    intro z₁ z₂
    have h1 : F_u z₁ = F_u OnePoint.infty := (hSF_univ ▸ Set.mem_univ z₁ : z₁ ∈ S_F)
    have h2 : F_u z₂ = F_u OnePoint.infty := (hSF_univ ▸ Set.mem_univ z₂ : z₂ ∈ S_F)
    exact h1.trans h2.symm
  intro z₁ z₂
  have h1 : e (φ (u z₁)) = e (φ (u z₂)) := sub_left_inj.mp (hF_const z₁ z₂)
  exact φ.injOn (hu_in z₁).1 (hu_in z₂).1 (e.injective h1)

end UniformBubbleConstancy

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
