import ImplicitAtlas.Specs.Full.HF.TrajCompactLocalSplit
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.GromovLift

/-!
# Construction of `RescaledGraphTarget σ` (`XT3_HF_TRAJ_COMPACT_LOCAL_GRAPH`)

Assembles the global Gromov graph-trick closed symplectic target
`(liftClosedSymp σ K hK_tame, liftTameJ σ K hK_tame)` on `LiftTarget n X = Torus n × X`, proves
the two-sided pointwise energy density comparison up to `+ r^2`, and proves smooth limit descent
`limit_isRescaledFloer` (both the limiting rescaled Floer PDE and compact-set energy convergence
via `GW.GromovLocal.Interior.Basic.proved`).
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.HF.TrajCompactSplit ImplicitAtlas.Full.HF.TrajCompactLocalSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseLift
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.ParamTorus
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.LiftManifold
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.GromovLift
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence (psi psi_coord t2_normed)

attribute [local instance 2000] t2_normed

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X} {n : ℕ}

/-! ### 1. Continuity of `GW.energyDensity` for smooth maps into `LiftTarget n X` -/

theorem continuousOn_energyDensity_liftTameJ (σ : AN.FloerHamiltonianSimplex M.symp n) {K : ℝ}
    (hK_tame : ∀ z : LiftTarget n X, ∀ v : LiftModel n E, v ≠ 0 →
      0 < liftOmega σ K z v (liftEndo σ z v))
    {V : ℂ → LiftTarget n X} {U : Set ℂ} (hU : IsOpen U)
    (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) ∞ V U) :
    ContinuousOn (GW.energyDensity (liftTameJ σ K hK_tame) V) U := by
  letI := M.symp.manifold
  intro w₀ hw₀
  refine ContinuousAt.continuousWithinAt ?_
  set z₀ : LiftTarget n X := V w₀
  set cZ := extChartAt 𝓘(ℝ, LiftModel n E) z₀
  set cX := extChartAt 𝓘(ℝ, E) z₀.pt
  set f : ℂ → LiftModel n E := cZ ∘ V
  have hV_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) ∞ V w₀ := hV.contMDiffAt (hU.mem_nhds hw₀)
  have hf_at : ContDiffAt ℝ ∞ f w₀ := by
    have h1 := (contMDiffAt_iff.mp hV_at).2
    simpa [f, extChartAt_model_space_eq_id, ModelWithCorners.range_eq_univ,
      contDiffWithinAt_univ] using h1
  have hfd_cont : ContinuousAt (fun w : ℂ => fderiv ℝ f w (1 : ℂ)) w₀ :=
    ((ContinuousLinearMap.apply ℝ (LiftModel n E) (1 : ℂ)).continuous.continuousAt).comp
      (hf_at.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).continuousAt
  have hopenZ : IsOpen cZ.target := isOpen_extChartAt_target z₀
  have hopenX : IsOpen cX.target := isOpen_extChartAt_target z₀.pt
  have hopenP : IsOpen (univ ×ˢ cX.target : Set (LiftModel n E)) := isOpen_univ.prod hopenX
  -- Local expression of `GW.energyDensity` in chart `cZ`:
  let g : ℂ → ℝ := fun w =>
    let q := f w
    let v₁ := fderiv ℝ f w (1 : ℂ)
    let v₂ := (chartLiftEndo σ z₀.pt (q, v₁)).2
    Torus.torusOmega n K v₁.1 v₂.1 +
      chartSympForm M z₀.pt q.2 v₁.2 v₂.2 +
      (fderiv ℝ (chartLiftH σ z₀.pt) q v₁ * Torus.dyL n v₂.1 -
        fderiv ℝ (chartLiftH σ z₀.pt) q v₂ * Torus.dyL n v₁.1)
  have hg_cont : ContinuousAt g w₀ := by
    have hf_cont : ContinuousAt f w₀ := hf_at.continuousAt
    have hpair : ContinuousAt (fun w => (f w, fderiv ℝ f w (1 : ℂ))) w₀ := hf_cont.prod hfd_cont
    have hmem0 : (f w₀, fderiv ℝ f w₀ (1 : ℂ)) ∈ cZ.target ×ˢ (univ : Set (LiftModel n E)) :=
      ⟨mem_extChartAt_target z₀, trivial⟩
    have hch_at : ContinuousAt (chartLiftEndo σ z₀.pt) (f w₀, fderiv ℝ f w₀ (1 : ℂ)) :=
      ((contDiffOn_chartLiftEndo σ z₀).contDiffAt ((hopenZ.prod isOpen_univ).mem_nhds hmem0)).continuousAt
    have hv₂_cont : ContinuousAt (fun w => (chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2) w₀ :=
      ContinuousAt.comp (g := Prod.snd) continuous_snd.continuousAt
        (ContinuousAt.comp (f := fun w => (f w, fderiv ℝ f w (1 : ℂ))) hch_at hpair)
    have htor_cont : ContinuousAt (fun w =>
        Torus.torusOmega n K (fderiv ℝ f w (1 : ℂ)).1
          (chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2.1) w₀ := by
      have hbl : Continuous (fun p : TorusModel n × TorusModel n => Torus.torusOmega n K p.1 p.2) := by
        simp_rw [Torus.torusOmega_apply]
        refine (continuous_const.mul
          ((((continuous_apply (Torus.idxX n)).comp continuous_fst).mul
              ((continuous_apply (Torus.idxY n)).comp continuous_snd)).sub
            (((continuous_apply (Torus.idxY n)).comp continuous_fst).mul
              ((continuous_apply (Torus.idxX n)).comp continuous_snd)))).add ?_
        refine continuous_finset_sum _ fun j _ =>
          (((continuous_apply (Torus.idxAngle n j)).comp continuous_fst).mul
              ((continuous_apply (Torus.idxOddAngle n j)).comp continuous_snd)).sub
            (((continuous_apply (Torus.idxOddAngle n j)).comp continuous_fst).mul
              ((continuous_apply (Torus.idxAngle n j)).comp continuous_snd))
      exact hbl.continuousAt.comp
        ((continuous_fst.continuousAt.comp hfd_cont).prod (continuous_fst.continuousAt.comp hv₂_cont))
    have hωX_cont : ContinuousAt (fun w =>
        chartSympForm M z₀.pt (f w).2 (fderiv ℝ f w (1 : ℂ)).2
          (chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2.2) w₀ := by
      have hmemX : (f w₀).2 ∈ cX.target := mem_extChartAt_target z₀.pt
      have h1_at : ContinuousAt (chartSympForm M z₀.pt) (f w₀).2 :=
        ((contDiffOn_chartSympForm M z₀.pt).contDiffAt (hopenX.mem_nhds hmemX)).continuousAt
      have h1 : ContinuousAt (fun w => chartSympForm M z₀.pt (f w).2) w₀ :=
        ContinuousAt.comp (f := fun w => (f w).2) h1_at
          (ContinuousAt.comp (f := f) (g := Prod.snd) continuous_snd.continuousAt hf_cont)
      have h2 : ContinuousAt (fun w => chartSympForm M z₀.pt (f w).2 (fderiv ℝ f w (1 : ℂ)).2) w₀ :=
        ((continuousOn_fst (α := E →L[ℝ] E →L[ℝ] ℝ) (β := E)).clm_apply
          continuousOn_snd).continuousAt univ_mem |>.comp
          (h1.prod (continuous_snd.continuousAt.comp hfd_cont))
      exact ((continuousOn_fst (α := E →L[ℝ] ℝ) (β := E)).clm_apply
        continuousOn_snd).continuousAt univ_mem |>.comp
        (h2.prod (continuous_snd.continuousAt.comp hv₂_cont))
    have hdh_cont : ContinuousAt (fun w => fderiv ℝ (chartLiftH σ z₀.pt) (f w)) w₀ :=
      (((contDiffOn_chartLiftH σ z₀.pt).contDiffAt
        (hopenP.mem_nhds ⟨trivial, mem_extChartAt_target z₀.pt⟩)).fderiv_right
        (m := ∞) (by exact_mod_cast le_rfl)).continuousAt.comp hf_cont
    have hd1_cont : ContinuousAt (fun w =>
        fderiv ℝ (chartLiftH σ z₀.pt) (f w) (fderiv ℝ f w (1 : ℂ)) *
          Torus.dyL n (chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2.1) w₀ :=
      (((continuousOn_fst (α := LiftModel n E →L[ℝ] ℝ) (β := LiftModel n E)).clm_apply
        continuousOn_snd).continuousAt univ_mem |>.comp (hdh_cont.prod hfd_cont)).mul
        ((Torus.dyL n).continuous.continuousAt.comp (continuous_fst.continuousAt.comp hv₂_cont))
    have hd2_cont : ContinuousAt (fun w =>
        fderiv ℝ (chartLiftH σ z₀.pt) (f w) (chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2 *
          Torus.dyL n (fderiv ℝ f w (1 : ℂ)).1) w₀ :=
      (((continuousOn_fst (α := LiftModel n E →L[ℝ] ℝ) (β := LiftModel n E)).clm_apply
        continuousOn_snd).continuousAt univ_mem |>.comp (hdh_cont.prod hv₂_cont)).mul
        ((Torus.dyL n).continuous.continuousAt.comp (continuous_fst.continuousAt.comp hfd_cont))
    exact (htor_cont.add hωX_cont).add (hd1_cont.sub hd2_cont)
  refine hg_cont.congr ?_
  have hmem_nhds : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ V w ∈ cZ.source :=
    Filter.inter_mem (hU.mem_nhds hw₀)
      (hV_at.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds z₀))
  filter_upwards [hmem_nhds] with w ⟨hwU, hwS⟩
  have hfwT : f w ∈ cZ.target := cZ.map_source hwS
  have hfw2 : (f w).2 ∈ cX.target := by
    have h := hfwT
    rw [LiftTarget.extChartAt_target_eq] at h
    exact h.2
  have hleft : cZ.symm (f w) = V w := cZ.left_inv hwS
  have hmfV : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) V w (1 : ℂ) =
      ((fderiv ℝ f w (1 : ℂ)).1, psi z₀.pt (f w).2 (fderiv ℝ f w (1 : ℂ)).2) := by
    have hevV : V =ᶠ[𝓝 w] cZ.symm ∘ f := by
      filter_upwards [(hV.contMDiffAt (hU.mem_nhds hwU)).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source z₀).mem_nhds hwS)] with ζ hζ
      exact (cZ.left_inv hζ).symm
    have hfd_w : HasFDerivAt f (fderiv ℝ f w) w := by
      have hf_w : ContDiffAt ℝ ∞ f w := by
        have h1 := ((contMDiffOn_extChartAt (I := 𝓘(ℝ, LiftModel n E)) (n := ∞) (x := z₀)).contMDiffAt
          (by rw [← extChartAt_source 𝓘(ℝ, LiftModel n E)]; exact (isOpen_extChartAt_source z₀).mem_nhds hwS)).comp
          w (hV.contMDiffAt (hU.mem_nhds hwU))
        exact contMDiffAt_iff_contDiffAt.mp h1
      exact (hf_w.differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have hsym_diff : MDifferentiableAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, LiftModel n E) cZ.symm (f w) :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, LiftModel n E)) (n := ∞) z₀).contMDiffAt
        (hopenZ.mem_nhds hfwT)).mdifferentiableAt (by exact_mod_cast le_top)
    have hcomp := hsym_diff.hasMFDerivAt.comp w hfd_w.hasMFDerivAt
    rw [hevV.mfderiv_eq, hcomp.mfderiv]
    change mfderiv 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, LiftModel n E) cZ.symm (f w) (fderiv ℝ f w (1 : ℂ)) = _
    rw [← mfderivWithin_of_isOpen hopenZ hfwT]
    exact mfderivWithin_extChartAt_symm_liftTarget z₀ (f w) hfwT (fderiv ℝ f w (1 : ℂ))
  have hmfJ : liftEndo σ (V w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) V w (1 : ℂ)) =
      ((chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2.1,
        psi z₀.pt (f w).2 (chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2.2) := by
    set v₁ := fderiv ℝ f w (1 : ℂ)
    set v₀ : TangentBundle 𝓘(ℝ, LiftModel n E) (LiftTarget n X) := ⟨z₀, 0⟩
    have hch := chart_liftEndo_eq σ v₀ (f w, v₁) hfwT
    have hchart_snd := congrArg Prod.snd hch
    have hwS' : (V w).torus ∈ (extChartAt 𝓘(ℝ, TorusModel n) z₀.torus).source ∧
        (V w).pt ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).source := by
      rwa [LiftTarget.extChartAt_source_eq] at hwS
    have hmem_t1 : (V w).torus ∈ (chartAt (TorusModel n) z₀.torus).source := by
      rw [← extChartAt_source 𝓘(ℝ, TorusModel n)]; exact hwS'.1
    have hmem_t2 : (V w).torus ∈ (chartAt (TorusModel n) (V w).torus).source := mem_chart_source _ _
    have hmem_x1 : (V w).pt ∈ (chartAt E z₀.pt).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]; exact hwS'.2
    have hmem_x2 : (V w).pt ∈ (chartAt E (V w).pt).source := mem_chart_source _ _
    have htc_in : tangentCoordChange 𝓘(ℝ, LiftModel n E) z₀ (V w) (V w) v₁ =
        (v₁.1, psi z₀.pt (f w).2 v₁.2) := by
      rw [LiftTarget.tangentCoordChange_eq z₀ (V w) (V w) hmem_t1 hmem_t2 hmem_x1 hmem_x2 v₁]
      refine Prod.ext rfl ?_
      have hpt : cX.symm (f w).2 = (V w).pt := congrArg LiftTarget.pt hleft
      have h1 := psi_coord z₀.pt (f w).2 hfw2
        (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm (f w).2) (cX.symm (f w).2) v₁.2)
      have hx1' : cX.symm (f w).2 ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).source := by
        rw [hpt]; exact hwS'.2
      have hx2' : cX.symm (f w).2 ∈ (extChartAt 𝓘(ℝ, E) (cX.symm (f w).2)).source := mem_extChartAt_source _
      have hcomp : tangentCoordChange 𝓘(ℝ, E) (cX.symm (f w).2) z₀.pt (cX.symm (f w).2)
          (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm (f w).2) (cX.symm (f w).2) v₁.2) =
          tangentCoordChange 𝓘(ℝ, E) z₀.pt z₀.pt (cX.symm (f w).2) v₁.2 :=
        tangentCoordChange_comp (I := 𝓘(ℝ, E)) ⟨⟨hx1', hx2'⟩, hx1'⟩
      rw [tangentCoordChange_self (I := 𝓘(ℝ, E)) hx1'] at hcomp
      rw [hcomp] at h1
      simpa [hpt] using h1.symm
    have htc_out : ∀ y : LiftModel n E,
        tangentCoordChange 𝓘(ℝ, LiftModel n E) (V w) z₀ (V w) y =
          (y.1, tangentCoordChange 𝓘(ℝ, E) (V w).pt z₀.pt (V w).pt y.2) :=
      fun y => LiftTarget.tangentCoordChange_eq (V w) z₀ (V w) hmem_t2 hmem_t1 hmem_x2 hmem_x1 y
    have hval_snd : (chartLiftEndo σ z₀.pt (f w, v₁)).2 =
        tangentCoordChange 𝓘(ℝ, LiftModel n E) (V w) z₀ (V w)
          (liftEndo σ (V w) (v₁.1, psi z₀.pt (f w).2 v₁.2)) := by
      rw [← hchart_snd]
      change tangentCoordChange 𝓘(ℝ, LiftModel n E) (cZ.symm (f w)) z₀ (cZ.symm (f w))
          (liftEndo σ (cZ.symm (f w))
            (tangentCoordChange 𝓘(ℝ, LiftModel n E) z₀ (cZ.symm (f w)) (cZ.symm (f w)) v₁)) = _
      rw [hleft, htc_in]
    rw [hmfV]
    apply Prod.ext
    · have h1 := congrArg Prod.fst hval_snd
      rw [htc_out] at h1
      exact h1.symm
    · have h2 := congrArg Prod.snd hval_snd
      rw [htc_out] at h2
      rw [h2]
      have hpt : cX.symm (f w).2 = (V w).pt := congrArg LiftTarget.pt hleft
      have hpsi := psi_coord z₀.pt (f w).2 hfw2 (liftEndo σ (V w) (v₁.1, psi z₀.pt (f w).2 v₁.2)).2
      rw [hpt] at hpsi
      exact hpsi.symm
  -- Plug `hmfV` and `hmfJ` into `GW.energyDensity`:
  change g w = GW.energyDensity (liftTameJ σ K hK_tame) V w
  unfold GW.energyDensity
  change g w = liftOmega σ K (V w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) V w (1 : ℂ))
    (liftEndo σ (V w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) V w (1 : ℂ)))
  rw [hmfJ, hmfV, liftOmega_apply]
  have hzeq : (⟨Torus.proj n (f w).1, cX.symm (f w).2⟩ : LiftTarget n X) = V w := hleft
  have hpt : cX.symm (f w).2 = (V w).pt := congrArg LiftTarget.pt hleft
  have hd1 := dLiftH_chart σ z₀.pt (f w) hfw2 (fderiv ℝ f w (1 : ℂ))
  have hd2 := dLiftH_chart σ z₀.pt (f w) hfw2 (chartLiftEndo σ z₀.pt (f w, fderiv ℝ f w (1 : ℂ))).2
  rw [hzeq] at hd1 hd2
  rw [hd1, hd2, ← hpt]
  rfl

theorem localEnergy_ne_top_of_contMDiffOn (σ : AN.FloerHamiltonianSimplex M.symp n) {K : ℝ}
    (hK_tame : ∀ z : LiftTarget n X, ∀ v : LiftModel n E, v ≠ 0 →
      0 < liftOmega σ K z v (liftEndo σ z v))
    {V : ℂ → LiftTarget n X} {U : Set ℂ} (hU : IsOpen U)
    (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) ∞ V U)
    {Kc : Set ℂ} (hKc : IsCompact Kc) (hKc_sub : Kc ⊆ U) :
    GW.localEnergy (liftTameJ σ K hK_tame) V Kc ≠ ⊤ := by
  have hcont : ContinuousOn (GW.energyDensity (liftTameJ σ K hK_tame) V) Kc :=
    (continuousOn_energyDensity_liftTameJ σ hK_tame hU hV).mono hKc_sub
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont
  have hle : GW.localEnergy (liftTameJ σ K hK_tame) V Kc ≤ ENNReal.ofReal (max B 0) * volume Kc := by
    calc GW.localEnergy (liftTameJ σ K hK_tame) V Kc
        ≤ ∫⁻ _ in Kc, ENNReal.ofReal (max B 0) :=
          setLIntegral_mono_ae' hKc.measurableSet (ae_of_all _ fun w hw => by
            have hb := hB w hw
            rw [Real.norm_eq_abs] at hb
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb.trans (le_max_left _ _))))
      _ = ENNReal.ofReal (max B 0) * volume Kc := by rw [setLIntegral_const]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne) hle

/-! ### 2. Differentiating identified circle coordinates of a smooth limit map `V` -/

omit [FiniteDimensional ℝ E] in
theorem mfderiv_torus_coord_eq_fderiv [IsManifold 𝓘(ℝ, E) ∞ X]
    {V : ℂ → LiftTarget n X} {U : Set ℂ} (hU : IsOpen U)
    (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) ∞ V U)
    {i : Fin (2 * n + 2)} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (heq : ∀ w ∈ U, (V w).torus.coord i = TimeCircle.proj (g w))
    {w : ℂ} (hw : w ∈ U) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w a i = fderiv ℝ g w a := by
  have htor : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) ∞ (fun ζ => (V ζ).torus) U :=
    LiftTarget.contMDiff_torus.comp_contMDiffOn hV
  have htor_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) ∞ (fun ζ => (V ζ).torus) w :=
    htor.contMDiffAt (hU.mem_nhds hw)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w :=
    htor_at.mdifferentiableAt (by exact_mod_cast le_top)
  set p₀ : Torus n := (V w).torus
  have hmem_i : TimeCircle.proj (g w) ∈ (TimeCircle.chartIoo (Torus.shiftOf p₀ i)).source := by
    rw [← heq w hw, Torus.chartIoo_shiftOf_eq_chartAt p₀ i]
    exact mem_chart_source ℝ (p₀.coord i)
  obtain ⟨k, _, hk⟩ := TimeCircle.chartIoo_proj_eventuallyEq (Torus.shiftOf p₀ i) (g w) hmem_i
  have hev_i : (fun ζ : ℂ => writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) w (fun z => (V z).torus) ζ i) =ᶠ[𝓝 w]
      fun ζ : ℂ => g ζ + k := by
    filter_upwards [Filter.inter_mem (hU.mem_nhds hw) (hg.continuous.continuousAt.eventually hk)] with ζ ⟨hζU, hζk⟩
    change TimeCircle.chartIoo (Torus.shiftOf p₀ i) ((V ζ).torus.coord i) = g ζ + k
    rw [heq ζ hζU]
    exact hζk
  have hfd_written : HasFDerivAt
      (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) w (fun z => (V z).torus))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun z => (V z).torus) w) w := by
    have h := hmd.hasMFDerivAt.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  have hproj_fd : HasFDerivAt
      (fun ζ : ℂ => writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) w (fun z => (V z).torus) ζ i)
      ((@ContinuousLinearMap.proj ℝ _ (Fin (2 * n + 2)) (fun _ => ℝ) _ _ _ i).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun z => (V z).torus) w)) w :=
    (@ContinuousLinearMap.proj ℝ _ (Fin (2 * n + 2)) (fun _ => ℝ) _ _ _ i).hasFDerivAt.comp w hfd_written
  have hg_fd : HasFDerivAt (fun ζ : ℂ => g ζ + k) (fderiv ℝ g w) w := by
    simpa using ((hg.differentiable (by exact_mod_cast le_top) w).hasFDerivAt).add (hasFDerivAt_const k w)
  have huniq := (hproj_fd.congr_of_eventuallyEq hev_i.symm).unique hg_fd
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L a) huniq

/-! ### 3. Construction of `RescaledGraphTarget σ` and proof of `TrajCompactLocalGraphStep` -/

theorem nonempty_rescaledGraphTarget (σ : AN.FloerHamiltonianSimplex M.symp n) :
    Nonempty (RescaledGraphTarget σ) := by
  letI := M.symp.manifold
  haveI := M.compact
  haveI := M.hausdorff
  obtain ⟨K, hK_pos, hK_tame, hK_lo, hK_up⟩ := exists_tame_K σ
  set M_big : ClosedSymplectic (LiftModel n E) (LiftTarget n X) := liftClosedSymp σ K hK_tame
  set J_big : TameJ M_big := liftTameJ σ K hK_tame
  have hInt : GromovInteriorFacts J_big :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic.proved M_big J_big
  set C_up : ℝ := max 1 (2 * K / (2 * Real.pi) ^ 2)
  have hC_up_pos : 0 < C_up := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨{
    E_big := LiftModel n E
    X_big := LiftTarget n X
    instNormedAddCommGroup := inferInstance
    instNormedSpace := inferInstance
    instFiniteDimensional := inferInstance
    instTopologicalSpace := inferInstance
    instChartedSpace := inferInstance
    M_big := M_big
    J_big := J_big
    projX := LiftTarget.pt
    projX_continuous := continuous_snd.comp (LiftTarget.homeomorph n X).continuous
    lift := liftMap n
    projX_lift := fun _ _ _ _ _ => rfl
    lift_holomorphic := fun ℓ t₀ r u U hU hℓ hu =>
      (liftMap_holomorphic_and_energy hK_tame hℓ hU hu).1
    C_upper := C_up
    C_upper_pos := hC_up_pos
    density_upper := fun ℓ t₀ r u U hU hℓ hu w hw => by
      rw [(liftMap_holomorphic_and_energy hK_tame hℓ hU hu).2 w hw]
      have hdens_nn : 0 ≤ rescaledFloerDensity σ ℓ t₀ r u w := by
        rw [rescaledFloerDensity_eq_omega_of_sol hu hw]
        set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
        by_cases hvs : vs = 0
        · simp [hvs]
        · exact (σ.tame (ℓ w.re) (u w) vs hvs).le
      have hforc : (r / (2 * Real.pi)) ^ 2 * forcingTerm σ K (liftMap n ℓ t₀ r u w) ≤
          (2 * K / (2 * Real.pi) ^ 2) * r ^ 2 := by
        calc (r / (2 * Real.pi)) ^ 2 * forcingTerm σ K (liftMap n ℓ t₀ r u w)
            ≤ (r / (2 * Real.pi)) ^ 2 * (2 * K) := mul_le_mul_of_nonneg_left (hK_up _) (sq_nonneg _)
          _ = (2 * K / (2 * Real.pi) ^ 2) * r ^ 2 := by ring
      have h1 : rescaledFloerDensity σ ℓ t₀ r u w ≤ C_up * rescaledFloerDensity σ ℓ t₀ r u w :=
        le_mul_of_one_le_left hdens_nn (le_max_left _ _)
      have h2 : (2 * K / (2 * Real.pi) ^ 2) * r ^ 2 ≤ C_up * r ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      linarith only [hforc, h1, h2]
    C_lower := 1
    C_lower_pos := zero_lt_one
    density_lower := fun ℓ t₀ r u U hU hℓ hu w hw => by
      rw [(liftMap_holomorphic_and_energy hK_tame hℓ hU hu).2 w hw, one_mul]
      have hforc_nn : 0 ≤ (r / (2 * Real.pi)) ^ 2 * forcingTerm σ K (liftMap n ℓ t₀ r u w) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hK_lo (liftMap n ℓ t₀ r u w)])
      linarith only [hforc_nn, sq_nonneg r]
    limit_isRescaledFloer := fun U hU ℓ ℓ₀ t t₀ r r₀ u V hℓ hℓ₀ hr ht hℓ_conv hu hV_hol hV_unif => by
      -- Pointwise convergence `liftMap (ℓ m) (t m) (r m) (u m) w → V w` on `U`:
      have hV_pt : ∀ w ∈ U, Tendsto (fun m => liftMap n (ℓ m) (t m) (r m) (u m) w) atTop (𝓝 (V w)) := by
        intro w hw
        rw [(nhds_basis_opens (V w)).tendsto_right_iff]
        rintro O ⟨hVw, hO⟩
        let N : Set (LiftTarget n X × LiftTarget n X) := (O ×ˢ O) ∪ (({V w}ᶜ) ×ˢ ({V w}ᶜ))
        have hN_open : IsOpen N :=
          (hO.prod hO).union (isClosed_singleton.isOpen_compl.prod isClosed_singleton.isOpen_compl)
        have hN_diag : Set.diagonal (LiftTarget n X) ⊆ N := by
          rintro ⟨a, b⟩ h
          have hab : a = b := h
          subst hab
          by_cases ha : a = V w
          · subst ha; exact Or.inl ⟨hVw, hVw⟩
          · exact Or.inr ⟨ha, ha⟩
        have hev := hV_unif {w} isCompact_singleton (singleton_subset_iff.mpr hw) N hN_open hN_diag
        filter_upwards [hev] with m hm
        rcases hm w (mem_singleton w) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd rfl h2
      -- Identify all observable torus coordinates of `V` on `U`:
      have hV_x : ∀ w ∈ U, Torus.xCoord (V w).torus = TimeCircle.proj ((r₀ / (2 * Real.pi)) * w.re) := by
        intro w hw
        have h1 : Tendsto (fun m => Torus.xCoord (liftMap n (ℓ m) (t m) (r m) (u m) w).torus) atTop
            (𝓝 (Torus.xCoord (V w).torus)) :=
          ((continuous_apply (Torus.idxX n)).comp ((Torus.homeomorph n).continuous.comp
            (continuous_fst.comp (LiftTarget.homeomorph n X).continuous))).continuousAt.tendsto.comp
            (hV_pt w hw)
        have h2 : Tendsto (fun m => TimeCircle.proj ((r m / (2 * Real.pi)) * w.re)) atTop
            (𝓝 (TimeCircle.proj ((r₀ / (2 * Real.pi)) * w.re))) :=
          TimeCircle.continuous_proj.continuousAt.tendsto.comp ((hr.div_const (2 * Real.pi)).mul_const w.re)
        simp_rw [liftMap_xCoord] at h1
        exact tendsto_nhds_unique h1 h2
      have hV_y : ∀ w ∈ U, Torus.yCoord (V w).torus = TimeCircle.proj ((t₀ + r₀ * w.im) / (2 * Real.pi)) := by
        intro w hw
        have h1 : Tendsto (fun m => Torus.yCoord (liftMap n (ℓ m) (t m) (r m) (u m) w).torus) atTop
            (𝓝 (Torus.yCoord (V w).torus)) :=
          ((continuous_apply (Torus.idxY n)).comp ((Torus.homeomorph n).continuous.comp
            (continuous_fst.comp (LiftTarget.homeomorph n X).continuous))).continuousAt.tendsto.comp
            (hV_pt w hw)
        have h2 : Tendsto (fun m => TimeCircle.proj ((t m + r m * w.im) / (2 * Real.pi))) atTop
            (𝓝 (TimeCircle.proj ((t₀ + r₀ * w.im) / (2 * Real.pi)))) :=
          TimeCircle.continuous_proj.continuousAt.tendsto.comp
            ((ht.add (hr.mul_const w.im)).div_const (2 * Real.pi))
        simp_rw [liftMap_yCoord] at h1
        exact tendsto_nhds_unique h1 h2
      have hV_odd : ∀ j : Fin n, ∀ w ∈ U, (V w).torus.coord (Torus.idxOddAngle n j) = TimeCircle.proj 0 := by
        intro j w hw
        have h1 : Tendsto (fun m => (liftMap n (ℓ m) (t m) (r m) (u m) w).torus.coord (Torus.idxOddAngle n j))
            atTop (𝓝 ((V w).torus.coord (Torus.idxOddAngle n j))) :=
          ((continuous_apply (Torus.idxOddAngle n j)).comp ((Torus.homeomorph n).continuous.comp
            (continuous_fst.comp (LiftTarget.homeomorph n X).continuous))).continuousAt.tendsto.comp
            (hV_pt w hw)
        simp_rw [liftMap_oddCoord] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      have hV_simp : ∀ w ∈ U, Torus.torusSimplex n (V w).torus = ℓ₀ w.re := by
        intro w hw
        apply Subtype.ext
        funext j
        have hcont : Continuous (fun z : LiftTarget n X => (Torus.torusSimplex n z.torus).val j) :=
          (continuous_apply j).comp ((Torus.contMDiff_torusSimplex_val n).continuous.comp
            (continuous_fst.comp (LiftTarget.homeomorph n X).continuous))
        have h1 : Tendsto (fun m => (Torus.torusSimplex n (liftMap n (ℓ m) (t m) (r m) (u m) w).torus).val j)
            atTop (𝓝 ((Torus.torusSimplex n (V w).torus).val j)) :=
          hcont.continuousAt.tendsto.comp (hV_pt w hw)
        have heq : (fun m => (Torus.torusSimplex n (liftMap n (ℓ m) (t m) (r m) (u m) w).torus).val j) =
            fun m => (ℓ m w.re).val j := funext fun m =>
          congrArg (fun p : AN.FloerSimplex n => p.val j) (liftMap_torusSimplex (hℓ m) (u m) w)
        rw [heq] at h1
        have h2 : Tendsto (fun m => (ℓ m w.re).val j) atTop (𝓝 ((ℓ₀ w.re).val j)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hℓ_conv {w.re} isCompact_singleton ε hε)
          exact ⟨N, fun m hm => by rw [Real.dist_eq]; exact hN m hm w.re (mem_singleton _) j⟩
        exact tendsto_nhds_unique h1 h2
      -- Differentiate `V = (V.torus, V.pt)` and identify `d(V.torus)`:
      have hV_split : ∀ w ∈ U, ∀ a : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) V w a =
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w a,
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => (V ζ).pt) w a) := by
        intro w hw a
        have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w :=
          ((LiftTarget.contMDiff_torus.comp_contMDiffOn hV_hol.1).contMDiffAt
            (hU.mem_nhds hw)).mdifferentiableAt (by exact_mod_cast le_top)
        have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => (V ζ).pt) w :=
          ((LiftTarget.contMDiff_pt.comp_contMDiffOn hV_hol.1).contMDiffAt
            (hU.mem_nhds hw)).mdifferentiableAt (by exact_mod_cast le_top)
        have hmk := LiftTarget.hasMFDerivAt_mk hd1.hasMFDerivAt hd2.hasMFDerivAt
        have hveq : (fun ζ => (⟨(V ζ).torus, (V ζ).pt⟩ : LiftTarget n X)) = V := funext fun ζ => by
          cases V ζ; rfl
        rw [hveq] at hmk
        rw [hmk.mfderiv]
        rfl
      have hdx1 : ∀ w ∈ U,
          Torus.dxL n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w (1 : ℂ)) =
            r₀ / (2 * Real.pi) := by
        intro w hw
        have hg : ContDiff ℝ ∞ (fun ζ : ℂ => (r₀ / (2 * Real.pi)) * ζ.re) :=
          contDiff_const.mul Complex.reCLM.contDiff
        have h := mfderiv_torus_coord_eq_fderiv hU hV_hol.1 hg hV_x hw (1 : ℂ)
        have hfd : HasFDerivAt (fun ζ : ℂ => (r₀ / (2 * Real.pi)) * ζ.re)
            ((r₀ / (2 * Real.pi)) • Complex.reCLM) w :=
          Complex.reCLM.hasFDerivAt.const_mul (r₀ / (2 * Real.pi))
        rw [hfd.fderiv] at h
        simpa [Torus.dxL] using h
      have hdy1 : ∀ w ∈ U,
          Torus.dyL n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w (1 : ℂ)) = 0 := by
        intro w hw
        have hg : ContDiff ℝ ∞ (fun ζ : ℂ => (t₀ + r₀ * ζ.im) / (2 * Real.pi)) :=
          (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).div_const (2 * Real.pi)
        have h := mfderiv_torus_coord_eq_fderiv hU hV_hol.1 hg hV_y hw (1 : ℂ)
        have hfn : (fun ζ : ℂ => (t₀ + r₀ * ζ.im) / (2 * Real.pi)) =
            fun ζ => t₀ / (2 * Real.pi) + (r₀ / (2 * Real.pi)) * ζ.im := funext fun ζ => by ring
        have hfd : HasFDerivAt (fun ζ : ℂ => (t₀ + r₀ * ζ.im) / (2 * Real.pi))
            ((r₀ / (2 * Real.pi)) • Complex.imCLM) w := by
          rw [hfn]
          simpa using (hasFDerivAt_const (𝕜 := ℝ) (t₀ / (2 * Real.pi)) w).add
            (Complex.imCLM.hasFDerivAt.const_mul (r₀ / (2 * Real.pi)))
        rw [hfd.fderiv] at h
        simpa [Torus.dyL] using h
      have hodd_d : ∀ j : Fin n, ∀ w ∈ U, ∀ a : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w a (Torus.idxOddAngle n j) = 0 := by
        intro j w hw a
        have h := mfderiv_torus_coord_eq_fderiv hU hV_hol.1 (contDiff_const : ContDiff ℝ ∞ (fun _ : ℂ => (0 : ℝ)))
          (hV_odd j) hw a
        rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) w).fderiv] at h
        simpa using h
      -- 1. Prove `IsRescaledFloerOn σ ℓ₀ t₀ r₀ (fun z => (V z).pt) U`:
      have hV_sol : IsRescaledFloerOn σ ℓ₀ t₀ r₀ (fun z => (V z).pt) U := by
        refine ⟨LiftTarget.contMDiff_pt.comp_contMDiffOn hV_hol.1, fun w hw => ?_⟩
        have hhol := hV_hol.2 w hw
        rw [hV_split w hw Complex.I, hV_split w hw (1 : ℂ)] at hhol
        have hsnd := congrArg Prod.snd hhol
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => (V ζ).pt) w Complex.I =
          liftJ_X σ (V w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => (V ζ).pt) w (1 : ℂ)) +
            Torus.dxL n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w (1 : ℂ)) •
              liftHamField σ (V w) -
            Torus.dyL n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w (1 : ℂ)) •
              liftJ_X σ (V w) (liftHamField σ (V w)) at hsnd
        rw [hdx1 w hw, hdy1 w hw, zero_smul, sub_zero] at hsnd
        unfold liftJ_X liftHamField at hsnd
        rw [hV_simp w hw, hV_y w hw] at hsnd
        exact hsnd.symm
      -- Identify the full `1`-derivative of `V.torus` from `hV_hol.2` and `hodd_d`:
      have hV_d1 : ∀ w ∈ U,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) V w (1 : ℂ) =
            ((r₀ / (2 * Real.pi)) • (Torus.exVec n + Torus.torusVel n (V w).torus),
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => (V ζ).pt) w (1 : ℂ)) := by
        intro w hw
        rw [hV_split w hw (1 : ℂ)]
        refine Prod.ext ?_ rfl
        dsimp only
        have hhol := hV_hol.2 w hw
        rw [hV_split w hw Complex.I, hV_split w hw (1 : ℂ)] at hhol
        have hfst := congrArg Prod.fst hhol
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w Complex.I =
          Torus.torusEndo n (V w).torus
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w (1 : ℂ)) at hfst
        funext i
        by_cases h0 : i.val = 0
        · have hi : i = Torus.idxX n := Fin.ext h0
          rw [hi]
          change Torus.dxL n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w (1 : ℂ)) = _
          rw [hdx1 w hw]
          have hvelX : Torus.torusVel n (V w).torus (Torus.idxX n) = 0 := Torus.dxL_torusVel n (V w).torus
          simp [Pi.smul_apply, Pi.add_apply, Torus.exVec, hvelX]
        · by_cases h1 : i.val = 1
          · have hi : i = Torus.idxY n := Fin.ext h1
            rw [hi]
            change Torus.dyL n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (fun ζ => (V ζ).torus) w (1 : ℂ)) = _
            rw [hdy1 w hw]
            have hexY : Torus.exVec n (Torus.idxY n) = 0 := Torus.dyL_exVec n
            have hvelY : Torus.torusVel n (V w).torus (Torus.idxY n) = 0 := Torus.dyL_torusVel n (V w).torus
            simp [Pi.smul_apply, Pi.add_apply, hexY, hvelY]
          · have hi2 : 2 ≤ i.val := by
              cases hv : i.val with
              | zero => exact absurd hv h0
              | succ k =>
                cases k with
                | zero => exact absurd hv h1
                | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
            have hsub := Nat.sub_add_cancel hi2
            have hlt := i.isLt
            let j : Fin n := ⟨(i.val - 2) / 2, Nat.div_lt_of_lt_mul (by linarith only [hsub, hlt])⟩
            have hdm := Nat.div_add_mod (i.val - 2) 2
            by_cases hev : i.val % 2 = 0
            · have hmod : (i.val - 2) % 2 = 0 := by
                have := Nat.add_mod (i.val - 2) 2 2
                rw [hsub, hev] at this; simpa using this.symm
              have hi : i = Torus.idxAngle n j := Fin.ext (by
                change i.val = 2 * ((i.val - 2) / 2) + 2; linarith only [hsub, hdm, hmod])
              rw [hi]
              have hodd_eq := congr_fun hfst (Torus.idxOddAngle n j)
              rw [hodd_d j w hw Complex.I, Torus.torusEndo_idxOddAngle, hdx1 w hw] at hodd_eq
              have hexA : Torus.exVec n (Torus.idxAngle n j) = 0 := by
                have hne : Torus.idxAngle n j ≠ Torus.idxX n := fun h => by
                  have hv := congrArg Fin.val h; change 2 * j.val + 2 = 0 at hv; linarith only [hv]
                exact Pi.single_eq_of_ne hne (1 : ℝ)
              simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hexA, zero_add]
              linarith only [hodd_eq]
            · have hmod1 : i.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one i.val).resolve_left hev
              have hmod : (i.val - 2) % 2 = 1 := by
                have := Nat.add_mod (i.val - 2) 2 2
                rw [hsub, hmod1] at this; simpa using this.symm
              have hi : i = Torus.idxOddAngle n j := Fin.ext (by
                change i.val = 2 * ((i.val - 2) / 2) + 3; linarith only [hsub, hdm, hmod])
              rw [hi, hodd_d j w hw (1 : ℂ)]
              have hexO : Torus.exVec n (Torus.idxOddAngle n j) = 0 := by
                have hne : Torus.idxOddAngle n j ≠ Torus.idxX n := fun h => by
                  have hv := congrArg Fin.val h; change 2 * j.val + 3 = 0 at hv; linarith only [hv]
                exact Pi.single_eq_of_ne hne (1 : ℝ)
              simp [Pi.smul_apply, Pi.add_apply, hexO, Torus.torusVel_idxOddAngle]
      -- 2. Prove compact-set energy convergence via `hInt.limit` and subtraction of forcing integrals:
      refine ⟨hV_sol, fun Kc hKc hKc_sub => ?_⟩
      have hU_hol : ∀ m, GW.HolomorphicOn J_big (liftMap n (ℓ m) (t m) (r m) (u m)) U :=
        fun m => (liftMap_holomorphic_and_energy hK_tame (hℓ m) hU (hu m)).1
      have hU_en_conv : Tendsto (fun m => GW.localEnergy J_big (liftMap n (ℓ m) (t m) (r m) (u m)) Kc)
          atTop (𝓝 (GW.localEnergy J_big V Kc)) :=
        (hInt.limit U hU (fun m => liftMap n (ℓ m) (t m) (r m) (u m)) V hU_hol hV_unif).2 Kc hKc hKc_sub
      let g : ℕ → ℂ → ℝ := fun m w =>
        (r m / (2 * Real.pi)) ^ 2 * forcingTerm σ K (liftMap n (ℓ m) (t m) (r m) (u m) w)
      let g₀ : ℂ → ℝ := fun w =>
        (r₀ / (2 * Real.pi)) ^ 2 * forcingTerm σ K (V w)
      have hg_nn : ∀ m w, 0 ≤ g m w := fun m w =>
        mul_nonneg (sq_nonneg _) (by linarith only [hK_lo (liftMap n (ℓ m) (t m) (r m) (u m) w)])
      have hg₀_nn : ∀ w, 0 ≤ g₀ w := fun w =>
        mul_nonneg (sq_nonneg _) (by linarith only [hK_lo (V w)])
      have hg_le : ∀ m w, g m w ≤ 2 * K := fun m w => by
        have h1 : 0 ≤ r m / (2 * Real.pi) := div_nonneg (hℓ m).1 (by positivity)
        have h2 : r m / (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith only [(hℓ m).2.1, Real.pi_gt_three]
        have hsq : (r m / (2 * Real.pi)) ^ 2 ≤ 1 := by nlinarith only [h1, h2]
        calc g m w ≤ (r m / (2 * Real.pi)) ^ 2 * (2 * K) :=
              mul_le_mul_of_nonneg_left (hK_up _) (sq_nonneg _)
          _ ≤ 1 * (2 * K) := mul_le_mul_of_nonneg_right hsq (by linarith only [hK_pos])
          _ = 2 * K := one_mul _
      have hg_tendsto : Tendsto (fun m => ∫⁻ w in Kc, ENNReal.ofReal (g m w)) atTop
          (𝓝 (∫⁻ w in Kc, ENNReal.ofReal (g₀ w))) := by
        refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal (2 * K))
          (fun m => ?_) (fun m => ?_) ?_ ?_
        · have hcont_g : ContinuousOn (g m) Kc :=
            continuousOn_const.mul ((continuous_forcingTerm σ K).comp_continuousOn
              ((hU_hol m).1.continuousOn.mono hKc_sub))
          exact ENNReal.measurable_ofReal.comp_aemeasurable (hcont_g.aemeasurable hKc.measurableSet)
        · exact (ae_restrict_mem hKc.measurableSet).mono fun w _ =>
            ENNReal.ofReal_le_ofReal (hg_le m w)
        · rw [setLIntegral_const]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne
        · refine (ae_restrict_mem hKc.measurableSet).mono fun w hw => ?_
          apply ENNReal.tendsto_ofReal
          exact ((hr.div_const (2 * Real.pi)).pow 2).mul
            ((continuous_forcingTerm σ K).continuousAt.tendsto.comp (hV_pt w (hKc_sub hw)))
      have hsplit_m : ∀ m,
          GW.localEnergy J_big (liftMap n (ℓ m) (t m) (r m) (u m)) Kc =
            rescaledFloerEnergy σ (ℓ m) (t m) (r m) (u m) Kc +
              ∫⁻ w in Kc, ENNReal.ofReal (g m w) := by
        intro m
        unfold GW.localEnergy rescaledFloerEnergy
        have hcongr : ∫⁻ w in Kc, ENNReal.ofReal (GW.energyDensity J_big (liftMap n (ℓ m) (t m) (r m) (u m)) w) =
            ∫⁻ w in Kc, (ENNReal.ofReal (rescaledFloerDensity σ (ℓ m) (t m) (r m) (u m) w) +
              ENNReal.ofReal (g m w)) := by
          refine setLIntegral_congr_fun hKc.measurableSet (ae_of_all _ fun w hw => ?_)
          rw [(liftMap_holomorphic_and_energy hK_tame (hℓ m) hU (hu m)).2 w (hKc_sub hw)]
          rw [ENNReal.ofReal_add _ (hg_nn m w)]
          rw [rescaledFloerDensity_eq_omega_of_sol (hu m) (hKc_sub hw)]
          set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u m) w (1 : ℂ)
          by_cases hvs : vs = 0
          · simp [hvs]
          · exact (σ.tame (ℓ m w.re) (u m w) vs hvs).le
        rw [hcongr]
        have hcont_g : ContinuousOn (g m) Kc :=
          continuousOn_const.mul ((continuous_forcingTerm σ K).comp_continuousOn
            ((hU_hol m).1.continuousOn.mono hKc_sub))
        exact lintegral_add_right' _ (ENNReal.measurable_ofReal.comp_aemeasurable
          (hcont_g.aemeasurable hKc.measurableSet))
      have hsplit_0 :
          GW.localEnergy J_big V Kc =
            rescaledFloerEnergy σ ℓ₀ t₀ r₀ (fun z => (V z).pt) Kc +
              ∫⁻ w in Kc, ENNReal.ofReal (g₀ w) := by
        unfold GW.localEnergy rescaledFloerEnergy
        have hcongr : ∫⁻ w in Kc, ENNReal.ofReal (GW.energyDensity J_big V w) =
            ∫⁻ w in Kc, (ENNReal.ofReal (rescaledFloerDensity σ ℓ₀ t₀ r₀ (fun z => (V z).pt) w) +
              ENNReal.ofReal (g₀ w)) := by
          refine setLIntegral_congr_fun hKc.measurableSet (ae_of_all _ fun w hw => ?_)
          have hdensV := energyDensity_eq_rescaled_add_forcing hK_tame hV_sol (hKc_sub hw)
            (hV_simp w (hKc_sub hw)) (hV_d1 w (hKc_sub hw))
          rw [hdensV, ENNReal.ofReal_add _ (hg₀_nn w)]
          rw [rescaledFloerDensity_eq_omega_of_sol hV_sol (hKc_sub hw)]
          set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun z => (V z).pt) w (1 : ℂ)
          by_cases hvs : vs = 0
          · simp [hvs]
          · exact (σ.tame (ℓ₀ w.re) ((V w).pt) vs hvs).le
        rw [hcongr]
        have hcont_g₀ : ContinuousOn g₀ Kc :=
          continuousOn_const.mul ((continuous_forcingTerm σ K).comp_continuousOn
            (hV_hol.1.continuousOn.mono hKc_sub))
        exact lintegral_add_right' _ (ENNReal.measurable_ofReal.comp_aemeasurable
          (hcont_g₀.aemeasurable hKc.measurableSet))
      have hV_en_ne_top : GW.localEnergy J_big V Kc ≠ ⊤ :=
        localEnergy_ne_top_of_contMDiffOn σ hK_tame hU hV_hol.1 hKc hKc_sub
      have hUm_en_ne_top : ∀ m, GW.localEnergy J_big (liftMap n (ℓ m) (t m) (r m) (u m)) Kc ≠ ⊤ :=
        fun m => localEnergy_ne_top_of_contMDiffOn σ hK_tame hU (hU_hol m).1 hKc hKc_sub
      have hg₀_ne_top : (∫⁻ w in Kc, ENNReal.ofReal (g₀ w)) ≠ ⊤ :=
        ne_top_of_le_ne_top hV_en_ne_top (by rw [hsplit_0]; exact le_add_self)
      have hE0_ne_top : rescaledFloerEnergy σ ℓ₀ t₀ r₀ (fun z => (V z).pt) Kc ≠ ⊤ :=
        ne_top_of_le_ne_top hV_en_ne_top (by rw [hsplit_0]; exact le_self_add)
      have hEm_ne_top : ∀ m, rescaledFloerEnergy σ (ℓ m) (t m) (r m) (u m) Kc ≠ ⊤ :=
        fun m => ne_top_of_le_ne_top (hUm_en_ne_top m) (by rw [hsplit_m m]; exact le_self_add)
      have hgm_ne_top : ∀ m, (∫⁻ w in Kc, ENNReal.ofReal (g m w)) ≠ ⊤ :=
        fun m => ne_top_of_le_ne_top (hUm_en_ne_top m) (by rw [hsplit_m m]; exact le_add_self)
      have hsub_toReal : Tendsto
          (fun m => (rescaledFloerEnergy σ (ℓ m) (t m) (r m) (u m) Kc).toReal) atTop
          (𝓝 (rescaledFloerEnergy σ ℓ₀ t₀ r₀ (fun z => (V z).pt) Kc).toReal) := by
        have h1 := (ENNReal.tendsto_toReal hV_en_ne_top).comp hU_en_conv
        have h2 := (ENNReal.tendsto_toReal hg₀_ne_top).comp hg_tendsto
        have h3 := h1.sub h2
        have heq_m : ∀ m, (GW.localEnergy J_big (liftMap n (ℓ m) (t m) (r m) (u m)) Kc).toReal -
              (∫⁻ w in Kc, ENNReal.ofReal (g m w)).toReal =
            (rescaledFloerEnergy σ (ℓ m) (t m) (r m) (u m) Kc).toReal := fun m => by
          rw [hsplit_m m, ENNReal.toReal_add (hEm_ne_top m) (hgm_ne_top m)]
          ring
        have heq_0 : (GW.localEnergy J_big V Kc).toReal -
              (∫⁻ w in Kc, ENNReal.ofReal (g₀ w)).toReal =
            (rescaledFloerEnergy σ ℓ₀ t₀ r₀ (fun z => (V z).pt) Kc).toReal := by
          rw [hsplit_0, ENNReal.toReal_add hE0_ne_top hg₀_ne_top]
          ring
        simpa only [Function.comp_def, heq_m, heq_0] using h3
      have hofReal := (ENNReal.continuous_ofReal.tendsto _).comp hsub_toReal
      simpa only [Function.comp_def, ENNReal.ofReal_toReal (hEm_ne_top _),
        ENNReal.ofReal_toReal hE0_ne_top] using hofReal
  }⟩

/-- Main target theorem for `XT3_HF_TRAJ_COMPACT_LOCAL_GRAPH`. -/
theorem proved : TrajCompactLocalGraphStep :=
  fun _ _ _ _ _ _ _ M _ σ => nonempty_rescaledGraphTarget (M := M) σ

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic
end
