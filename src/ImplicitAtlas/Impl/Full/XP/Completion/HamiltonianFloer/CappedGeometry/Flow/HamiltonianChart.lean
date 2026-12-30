import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof

/-!
# Local chart representation of a time-dependent Hamiltonian vector field

Pardon Def. 10.1.2 (arXiv:1309.2370v6, p. 101): in an extended chart `c = extChartAt 𝓘(ℝ, E) p0`
on a closed symplectic manifold `M`, the time-dependent Hamiltonian vector field `X_{H_t}` pushes
forward to a smooth time-dependent vector field `chartHamField M H p0 : ℝ × E → E` on
`ℝ × c.target`, and every `IsFloerSolutionAt` curve passing through `c.source` solves the
pushed-forward ODE in `E`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Pullback of the symplectic form `M.symp.omega` to `E` in the chart at `p0`, packaged as a
continuous linear map `E →L[ℝ] (E →L[ℝ] ℝ)`. -/
def chartSympForm (M : GW.ClosedSymplectic E X) (p0 : X) (y : E) :
    E →L[ℝ] (E →L[ℝ] ℝ) :=
  let c := extChartAt 𝓘(ℝ, E) p0
  LinearMap.toContinuousLinearMap
    { toFun := fun a => LinearMap.toContinuousLinearMap
        ((M.symp.omega (c.symm y) (psi p0 y a)).comp (psi p0 y).toLinearMap)
      map_add' := fun a b => by
        refine ContinuousLinearMap.ext fun w => ?_
        change M.symp.omega (c.symm y) (psi p0 y (a + b)) (psi p0 y w) =
          M.symp.omega (c.symm y) (psi p0 y a) (psi p0 y w) +
            M.symp.omega (c.symm y) (psi p0 y b) (psi p0 y w)
        rw [map_add (psi p0 y)]
        exact DFunLike.congr_fun (map_add (M.symp.omega (c.symm y)) _ _) _
      map_smul' := fun k a => by
        refine ContinuousLinearMap.ext fun w => ?_
        change M.symp.omega (c.symm y) (psi p0 y (k • a)) (psi p0 y w) =
          k • M.symp.omega (c.symm y) (psi p0 y a) (psi p0 y w)
        rw [_root_.map_smul (psi p0 y)]
        exact DFunLike.congr_fun (_root_.map_smul (M.symp.omega (c.symm y)) _ _) _ }

theorem chartSympForm_apply (M : GW.ClosedSymplectic E X) (p0 : X) (y a b : E) :
    chartSympForm M p0 y a b =
      M.symp.omega ((extChartAt 𝓘(ℝ, E) p0).symm y) (psi p0 y a) (psi p0 y b) := rfl

theorem contDiffOn_chartSympForm (M : GW.ClosedSymplectic E X) (p0 : X) :
    ContDiffOn ℝ ∞ (chartSympForm M p0) (extChartAt 𝓘(ℝ, E) p0).target := by
  letI := M.symp.manifold
  refine contDiffOn_clm_apply.mpr fun a => contDiffOn_clm_apply.mpr fun b => ?_
  refine (M.symp.smooth p0 a b).congr fun y hy => ?_
  rw [chartSympForm_apply, chart_form_eq M p0 y hy]

theorem chartSympForm_invertible (M : GW.ClosedSymplectic E X) (p0 : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p0).target) :
    ∃ L : E ≃L[ℝ] (E →L[ℝ] ℝ),
      (L : E →L[ℝ] (E →L[ℝ] ℝ)) = chartSympForm M p0 y := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p0
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
      Subspace.dual_finrank_eq]
  have hinj : Function.Injective (chartSympForm M p0 y).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    have h1 : ∀ w : TangentSpace 𝓘(ℝ, E) (c.symm y),
        M.symp.omega (c.symm y) (psi p0 y a) w = 0 := by
      intro w
      have h := DFunLike.congr_fun ha
        (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w)
      change chartSympForm M p0 y a
        (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w) = 0 at h
      rw [chartSympForm_apply] at h
      have hw : psi p0 y (tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) w) = w :=
        psi_coord p0 y hy w
      rwa [hw] at h
    have h2 : psi p0 y a = 0 := M.symp.nondegenerate (c.symm y) _ h1
    exact psi_injective p0 y hy (h2.trans (map_zero (psi p0 y)).symm)
  exact ⟨(LinearMap.linearEquivOfInjective (chartSympForm M p0 y).toLinearMap
      hinj hdim).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- Product of self-models `𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)` equals `𝓘(ℝ, ℝ × E)`. -/
theorem modelWithCornersSelf_prod_eq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E) : ModelWithCorners ℝ (ℝ × E) (ℝ × E)) = 𝓘(ℝ, ℝ × E) := by
  have h : ∀ I J : ModelWithCorners ℝ (ℝ × E) (ℝ × E),
      I.toPartialEquiv = J.toPartialEquiv → I = J := by
    intro I J hpe
    cases I
    cases J
    cases hpe
    rfl
  refine h _ _ ?_
  refine PartialEquiv.ext (fun _ => rfl) (fun _ => rfl) ?_
  simp [ModelWithCorners.prod]

/-- Pullback of the time-dependent Hamiltonian `H` to `ℝ × E` via `extChartAt 𝓘(ℝ, E) p0`. -/
def chartHamVal (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (p0 : X) (q : ℝ × E) : ℝ :=
  H.value ((extChartAt 𝓘(ℝ, E) p0).symm q.2) (q.1 : AN.FloerTime)

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_chartHamVal (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (p0 : X) :
    ContDiffOn ℝ ∞ (chartHamVal M H p0) (univ ×ˢ (extChartAt 𝓘(ℝ, E) p0).target) := by
  letI := M.symp.manifold
  have hfst : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × E → ℝ) :=
    contDiff_fst.contMDiff
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd : ℝ × E → E) :=
    contDiff_snd.contMDiff
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × E => ((extChartAt 𝓘(ℝ, E) p0).symm q.2, q.1))
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) p0).target) := by
    refine ContMDiffOn.prod_mk ?_ hfst.contMDiffOn
    exact (contMDiffOn_extChartAt_symm p0).comp hsnd.contMDiffOn
      (fun _ hq => hq.2)
  have h2 := H.smooth.comp_contMDiffOn h1
  exact contMDiffOn_iff_contDiffOn.mp h2

omit [FiniteDimensional ℝ E] in
theorem contMDiff_hamiltonian_slice (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (t : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : X => H.value x (t : AN.FloerTime)) :=
  H.smooth.comp (contMDiff_id.prod_mk contMDiff_const)

/-- The time-dependent Hamiltonian vector field pushed forward to `E` in the chart at `p0`. -/
def chartHamField (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (p0 : X) (q : ℝ × E) : E :=
  (chartSympForm M p0 q.2).inverse
    ((fderiv ℝ (chartHamVal M H p0) q).comp (ContinuousLinearMap.inr ℝ ℝ E))

theorem contDiffOn_chartHamField (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (p0 : X) :
    ContDiffOn ℝ ∞ (chartHamField M H p0) (univ ×ˢ (extChartAt 𝓘(ℝ, E) p0).target) := by
  letI := M.symp.manifold
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := extChartAt 𝓘(ℝ, E) p0
  have hopen : IsOpen c.target := isOpen_extChartAt_target p0
  have hopenP : IsOpen (univ ×ˢ c.target : Set (ℝ × E)) := isOpen_univ.prod hopen
  have hB : ContDiffOn ℝ ∞ (chartSympForm M p0) c.target := contDiffOn_chartSympForm M p0
  have hg : ContDiffOn ℝ ∞ (chartHamVal M H p0) (univ ×ˢ c.target) :=
    contDiffOn_chartHamVal M H p0
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨L, hL⟩ := chartSympForm_invertible M p0 q.2 hq.2
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E => (chartSympForm M p0 p.2).inverse) q := by
    have hinv := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) L
    rw [hL] at hinv
    exact (hinv.comp q.2 (hB.contDiffAt (hopen.mem_nhds hq.2))).comp q contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × E =>
      (fderiv ℝ (chartHamVal M H p0) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) q := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (chartHamVal M H p0)) q :=
      (hg.contDiffAt (hopenP.mem_nhds hq)).fderiv_right (by exact_mod_cast le_rfl)
    exact (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)
      |>.contDiff.contDiffAt.comp q hfd
  exact h1.clm_apply h2

theorem chartHamField_eq_tangentCoordChange (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    (p0 : X) (t : ℝ) (y : E) (hy : y ∈ (extChartAt 𝓘(ℝ, E) p0).target) :
    letI := M.symp.manifold
    chartHamField M H p0 (t, y) =
      tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p0).symm y) p0
        ((extChartAt 𝓘(ℝ, E) p0).symm y)
        (AN.hamiltonianField M.symp (fun x => H.value x (t : AN.FloerTime))
          ((extChartAt 𝓘(ℝ, E) p0).symm y)) := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p0
  have hopenP : IsOpen (univ ×ˢ c.target : Set (ℝ × E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target p0)
  have hgd : DifferentiableAt ℝ (chartHamVal M H p0) (t, y) :=
    ((contDiffOn_chartHamVal M H p0).contDiffAt
      (hopenP.mem_nhds ⟨mem_univ t, hy⟩)).differentiableAt (by exact_mod_cast le_top)
  have hcomp_deriv :
      (fderiv ℝ (chartHamVal M H p0) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
        fderiv ℝ ((fun x => H.value x (t : AN.FloerTime)) ∘ c.symm) y := by
    have hinr : HasFDerivAt (fun z : E => (t, z)) (ContinuousLinearMap.inr ℝ ℝ E) y := by
      simpa using (hasFDerivAt_const t y).prod (hasFDerivAt_id y)
    exact (hgd.hasFDerivAt.comp y hinr).fderiv.symm
  set v := AN.hamiltonianField M.symp (fun x => H.value x (t : AN.FloerTime)) (c.symm y)
  set w : E := tangentCoordChange 𝓘(ℝ, E) (c.symm y) p0 (c.symm y) v
  have hsw : psi p0 y w = v := psi_coord p0 y hy v
  have hBw : chartSympForm M p0 y w =
      (fderiv ℝ (chartHamVal M H p0) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    rw [hcomp_deriv]
    refine ContinuousLinearMap.ext fun b => ?_
    rw [chartSympForm_apply, hsw, AN.hamiltonianField_spec]
    exact (fderiv_chart (fun x => H.value x (t : AN.FloerTime))
      (contMDiff_hamiltonian_slice M H t) p0 y hy b).symm
  obtain ⟨L, hL⟩ := chartSympForm_invertible M p0 y hy
  unfold chartHamField
  rw [← hBw, ← hL, ContinuousLinearMap.inverse_equiv]
  exact L.symm_apply_apply w

/-- A Floer ODE solution passing through `chartAt E p0` pushes forward to a solution of
`chartHamField M H p0` in `E`. -/
theorem hasDerivAt_chart_floerSolution (M : GW.ClosedSymplectic E X) (H : Hamiltonian M)
    (p0 : X) (u : ℝ → X) (t : ℝ)
    (hu : AN.IsFloerSolutionAt M.symp H.value u t)
    (hmem : u t ∈ (chartAt E p0).source) :
    HasDerivAt (fun s => extChartAt 𝓘(ℝ, E) p0 (u s))
      (chartHamField M H p0 (t, extChartAt 𝓘(ℝ, E) p0 (u t))) t := by
  letI := M.symp.manifold
  set c := extChartAt 𝓘(ℝ, E) p0
  have hsrc : u t ∈ c.source := by
    rw [extChartAt_source]
    exact hmem
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (u t) :=
    (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hmem).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (AN.hamiltonianField M.symp (fun x => H.value x (t : AN.FloerTime)) (u t))) := by
    have h := hu.1.hasMFDerivAt
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u t =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          (AN.hamiltonianField M.symp (fun x => H.value x (t : AN.FloerTime)) (u t)) := by
      refine ContinuousLinearMap.ext_ring ?_
      exact hu.2.trans (one_smul ℝ _).symm
    rwa [e] at h
  have hcomp := (hasMFDerivAt_iff_hasFDerivAt.mp (hc.hasMFDerivAt.comp t hmf)).hasDerivAt
  refine hcomp.congr_deriv ?_
  rw [chartHamField_eq_tangentCoordChange M H p0 t (c (u t)) (c.map_source hsrc),
    c.left_inv hsrc, mfderiv_chart p0 (u t) hmem]
  change tangentCoordChange 𝓘(ℝ, E) (u t) p0 (u t) ((1 : ℝ) • _) = _
  rw [one_smul]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
end
