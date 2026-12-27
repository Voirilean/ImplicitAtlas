import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Chart representation of smooth tangent bundle endomorphisms

For a smooth endomorphism `P` of the tangent bundle `T X` of a `C^∞` manifold `X`
modelled on a real normed space `E`, we define the chart derivative `chartD x₀ x`
and the local coordinate representation `chartRep P x₀ : E → (E →L[ℝ] E)`, and prove:

1. `contDiffOn_chartRep`: `chartRep P x₀` is `C^∞` on `(extChartAt 𝓘(ℝ, E) x₀).target`,
   by differentiating the `C^∞` evaluation map `(y, c) ↦ chartRep P x₀ y c` in the fiber
   direction at `(y, 0)` (working in arbitrary normed spaces without finite-dimensionality).
2. `chartRep_apply`: `chartD x₀ x (P x v) = chartRep P x₀ (extChartAt 𝓘(ℝ, E) x₀ x) (chartD x₀ x v)`
   for every `x ∈ (extChartAt 𝓘(ℝ, E) x₀).source` and `v : TangentSpace 𝓘(ℝ, E) x`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- The derivative of the extended chart based at `x₀`, evaluated at `x`. -/
def chartD (x₀ x : X) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x

/-- Local coordinate representation of a tangent bundle endomorphism `P` in the chart at `x₀`. -/
def chartRep (P : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (x₀ : X) (y : E) : E →L[ℝ] E :=
  (chartD x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm y)).comp
    ((P ((extChartAt 𝓘(ℝ, E) x₀).symm y)).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y))

variable [IsManifold 𝓘(ℝ, E) ∞ X]

private lemma trivializationAt_snd_eq_chartD (x₀ x : X) (hx : x ∈ (chartAt E x₀).source) (c : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
      (⟨x, c⟩ : TangentBundle 𝓘(ℝ, E) X)).2 = chartD x₀ x c := by
  have h1 := TangentBundle.trivializationAt_continuousLinearMapAt
    (I := 𝓘(ℝ, E)) (b₀ := x₀) (b := x) hx
  have h2 : chartD x₀ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x
      (extChartAt 𝓘(ℝ, E) x₀)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
    (mdifferentiableAt_extChartAt hx).mfderiv
  rw [h2, TangentBundle.trivializationAt_apply]
  congr 1

/-- In the chart based at `x₀`, `chartRep P x₀` computes the action of `P` on chart coordinates. -/
theorem chartRep_apply
    (P : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (x₀ : X) {x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    chartD x₀ x (show E from P x v) =
      chartRep P x₀ (extChartAt 𝓘(ℝ, E) x₀ x) (chartD x₀ x v) := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ_def
  let Dψ : E → (E →L[ℝ] E) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
  have hx_chart : x ∈ (chartAt E x₀).source := by rwa [hφ_def, extChartAt_source] at hx
  have hy : φ x ∈ φ.target := φ.map_source hx
  have hback : φ.symm (φ x) = x := φ.left_inv hx
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := mdifferentiableAt_extChartAt hx_chart
  have hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  have hev : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz
    exact φ.left_inv hz
  have hcomp : (Dψ (φ x)).comp (chartD x₀ x) = ContinuousLinearMap.id ℝ E := by
    have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) :=
      mfderiv_comp x hψ hφ
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x :=
      hev.mfderiv_eq
    rw [mfderiv_id] at h2
    exact h1.symm.trans h2
  have hinv : Dψ (φ x) (chartD x₀ x v) = v := by
    have := DFunLike.congr_fun hcomp v
    simpa [ContinuousLinearMap.comp_apply] using this
  change chartD x₀ x (show E from P x v) =
    chartD x₀ (φ.symm (φ x)) (show E from P (φ.symm (φ x)) (Dψ (φ x) (chartD x₀ x v)))
  rw [hinv, hback]

/-- If `P` is a smooth endomorphism of the tangent bundle, its chart representation `chartRep P x₀`
is `C^∞` on `(extChartAt 𝓘(ℝ, E) x₀).target`. -/
theorem contDiffOn_chartRep
    (P : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hP : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, P v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (x₀ : X) :
    ContDiffOn ℝ ∞ (chartRep P x₀) (extChartAt 𝓘(ℝ, E) x₀).target := by
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  set U := φ.target with hU
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  let Dψ : E → (E →L[ℝ] E) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
  let F : E × E → E := fun p => chartRep P x₀ p.1 p.2
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ (Set.univ : Set E)) := by
    intro p₀ hp₀
    rcases p₀ with ⟨y₀, c₀⟩
    have hy₀ : y₀ ∈ U := hp₀.1
    set x₁ := φ.symm y₀
    set φ₁ := extChartAt 𝓘(ℝ, E) x₁ with hφ₁
    have hx₁_src : x₁ ∈ φ.source := φ.map_target hy₀
    set V := U ∩ φ.symm ⁻¹' φ₁.source
    have hVo : IsOpen V :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).continuousOn.isOpen_inter_preimage
        hUo (isOpen_extChartAt_source x₁)
    have hy₀V : y₀ ∈ V := ⟨hy₀, mem_extChartAt_source x₁⟩
    let g : E × E → TangentBundle 𝓘(ℝ, E) X := fun p => ⟨φ.symm p.1, Dψ p.1 p.2⟩
    have hψ_cmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm y₀ :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt (hUo.mem_nhds hy₀)
    have htrans : ContDiffOn ℝ ∞ (φ₁ ∘ φ.symm) V := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₁)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).mono inter_subset_left)
        (fun _ hy => by simpa [hφ₁, extChartAt_source] using hy.2)
    have hg : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ g (y₀, c₀) := by
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨?_, ?_⟩
      · change ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (φ.symm ∘ Prod.fst) (y₀, c₀)
        exact hψ_cmd.comp (y₀, c₀) contDiffAt_fst.contMDiffAt
      · change ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
          (fun p : E × E => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (g p)).2) (y₀, c₀)
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (φ₁ ∘ φ.symm)) V :=
          htrans.fderiv_of_isOpen hVo (by simp)
        have hmodel : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
            (fun p : E × E => fderiv ℝ (φ₁ ∘ φ.symm) p.1 p.2) (y₀, c₀) :=
          (((hfd.contDiffAt (hVo.mem_nhds hy₀V)).comp (y₀, c₀) contDiffAt_fst).clm_apply
            contDiffAt_snd).contMDiffAt
        refine hmodel.congr_of_eventuallyEq ?_
        have hnhds : V ×ˢ (Set.univ : Set E) ∈ 𝓝 (y₀, c₀) :=
          (hVo.prod isOpen_univ).mem_nhds ⟨hy₀V, mem_univ c₀⟩
        filter_upwards [hnhds] with p hp
        have hpU : p.1 ∈ U := hp.1.1
        have hp1 : φ.symm p.1 ∈ φ₁.source := hp.1.2
        have hp1' : φ.symm p.1 ∈ (chartAt E x₁).source := by
          rwa [hφ₁, extChartAt_source] at hp1
        have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.1 :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
            (hUo.mem_nhds hpU)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm p.1) :=
          mdifferentiableAt_extChartAt hp1'
        rw [trivializationAt_snd_eq_chartD x₁ (φ.symm p.1) hp1']
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ (φ.symm p.1))
            (Dψ p.1 p.2) =
          fderiv ℝ (φ₁ ∘ φ.symm) p.1 p.2
        rw [← mfderiv_eq_fderiv, mfderiv_comp p.1 h2 h1]
        rfl
    let Φ : TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X :=
      fun v => ⟨v.1, P v.1 v.2⟩
    have hΦg : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ (Φ ∘ g) (y₀, c₀) :=
      (hP (g (y₀, c₀))).comp (y₀, c₀) hg
    have hΦg_snd : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞
        (fun p : E × E => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (Φ (g p))).2) (y₀, c₀) :=
      ((Bundle.contMDiffAt_totalSpace (Φ ∘ g) (y₀, c₀)).mp hΦg).2
    -- Change of trivialization from chart at `x₁` back to chart at `x₀`
    set W := φ₁.target ∩ φ₁.symm ⁻¹' φ.source
    have hWo : IsOpen W :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target x₁) (isOpen_extChartAt_source x₀)
    have hφ₁x₁_W : φ₁ x₁ ∈ W :=
      ⟨mem_extChartAt_target x₁, by
        simp only [mem_preimage, φ₁.left_inv (mem_extChartAt_source x₁)]
        exact hx₁_src⟩
    have htrans_back : ContDiffOn ℝ ∞ (φ ∘ φ₁.symm) W := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).mono inter_subset_left)
        (fun _ hz => by simpa [hφ, extChartAt_source] using hz.2)
    have hfd_back : ContDiffOn ℝ ∞ (fderiv ℝ (φ ∘ φ₁.symm)) W :=
      htrans_back.fderiv_of_isOpen hWo (by simp)
    have htrans_at : ContDiffAt ℝ ∞ (fun y : E => φ₁ (φ.symm y)) y₀ :=
      htrans.contDiffAt (hVo.mem_nhds hy₀V)
    have htrans_fst : ContDiffAt ℝ ∞ ((fun y : E => φ₁ (φ.symm y)) ∘ Prod.fst) (y₀, c₀) :=
      htrans_at.comp (y₀, c₀) contDiffAt_fst
    have hDchange : ContDiffAt ℝ ∞
        (fun p : E × E => fderiv ℝ (φ ∘ φ₁.symm) ((φ₁ ∘ φ.symm) p.1)) (y₀, c₀) :=
      (hfd_back.contDiffAt (hWo.mem_nhds hφ₁x₁_W)).comp (y₀, c₀) htrans_fst
    have hF_cmd : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ F (y₀, c₀) := by
      refine (hDchange.contMDiffAt.clm_apply hΦg_snd).congr_of_eventuallyEq ?_
      have hnhds : V ×ˢ (Set.univ : Set E) ∈ 𝓝 (y₀, c₀) :=
        (hVo.prod isOpen_univ).mem_nhds ⟨hy₀V, mem_univ c₀⟩
      filter_upwards [hnhds] with p hp
      have hpU : p.1 ∈ U := hp.1.1
      have hp1 : φ.symm p.1 ∈ φ₁.source := hp.1.2
      have hp1' : φ.symm p.1 ∈ (chartAt E x₁).source := by
        rwa [hφ₁, extChartAt_source] at hp1
      have hp0 : φ.symm p.1 ∈ φ.source := φ.map_target hpU
      have hp0' : φ.symm p.1 ∈ (chartAt E x₀).source := by
        rwa [hφ, extChartAt_source] at hp0
      set x := φ.symm p.1
      set w : E := show E from P x (Dψ p.1 p.2)
      change chartD x₀ x w = fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₁ (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) X)).2)
      rw [trivializationAt_snd_eq_chartD x₁ x hp1']
      have hφ₁_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x := mdifferentiableAt_extChartAt hp1'
      have hφ₁s_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.symm (φ₁ x) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₁).contMDiffAt
          ((isOpen_extChartAt_target x₁).mem_nhds (φ₁.map_source hp1))).mdifferentiableAt (by simp)
      have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := mdifferentiableAt_extChartAt hp0'
      have hφ_diff' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ₁.symm (φ₁ x)) := by
        rwa [φ₁.left_inv hp1]
      have hev : ((φ ∘ φ₁.symm) ∘ φ₁) =ᶠ[𝓝 x] φ := by
        filter_upwards [(isOpen_extChartAt_source x₁).mem_nhds hp1] with z hz
        simp only [Function.comp_apply, φ₁.left_inv hz]
      have hchain : fderiv ℝ (φ ∘ φ₁.symm) (φ₁ x) (chartD x₁ x w) = chartD x₀ x w := by
        rw [← mfderiv_eq_fderiv]
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ₁.symm) (φ₁ x))
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁ x : E →L[ℝ] E) w) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w
        have hcomp_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ₁.symm) (φ₁ x) :=
          hφ_diff'.comp (φ₁ x) hφ₁s_diff
        have h1 := mfderiv_comp x hcomp_diff hφ₁_diff
        have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((φ ∘ φ₁.symm) ∘ φ₁) x =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := hev.mfderiv_eq
        have h3 := DFunLike.congr_fun (h1.symm.trans h2) w
        simpa [ContinuousLinearMap.comp_apply] using h3
      exact hchain.symm
    exact (contMDiffAt_iff_contDiffAt.mp hF_cmd).contDiffWithinAt
  have hFd : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ (Set.univ : Set E)) :=
    hF.fderiv_of_isOpen (hUo.prod isOpen_univ) (by simp)
  have hFd0 : ContDiffOn ℝ ∞ (fun y : E => fderiv ℝ F (y, (0 : E))) U :=
    hFd.comp (contDiffOn_id.prod contDiffOn_const) (fun y hy => ⟨hy, mem_univ 0⟩)
  have hcomp_cd : ContDiffOn ℝ ∞
      (fun y : E => (fderiv ℝ F (y, (0 : E))).comp (ContinuousLinearMap.inr ℝ E E)) U :=
    ((ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)).contDiff.comp_contDiffOn hFd0
  refine hcomp_cd.congr fun y hy => ?_
  have hF_diff : DifferentiableAt ℝ F (y, (0 : E)) :=
    (hF.contDiffAt ((hUo.prod isOpen_univ).mem_nhds ⟨hy, mem_univ 0⟩)).differentiableAt (by simp)
  have hinr : HasFDerivAt (fun c : E => (y, c)) (ContinuousLinearMap.inr ℝ E E) 0 := by
    simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const y (0 : E)).prod (hasFDerivAt_id (0 : E))
  have h1 : HasFDerivAt (fun c : E => F (y, c))
      ((fderiv ℝ F (y, (0 : E))).comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
    hF_diff.hasFDerivAt.comp 0 hinr
  have h2 : HasFDerivAt (fun c : E => F (y, c)) (chartRep P x₀ y) 0 :=
    (chartRep P x₀ y).hasFDerivAt
  exact h2.unique h1

end ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
