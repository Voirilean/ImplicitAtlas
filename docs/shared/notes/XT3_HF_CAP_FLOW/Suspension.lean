import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.TimeCircle
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.HamiltonianChart

/-!
# Global time-dependent Hamiltonian flow via suspension on `TimeCircle × X`

Pardon Def. 10.1.2 (arXiv:1309.2370v6, p. 101): lifts the time-dependent Hamiltonian vector field
`X_{H_t}` on a closed symplectic manifold `M` to the autonomous smooth vector field
`W(θ, x) = (1, X_{H_θ}(x))` on the closed manifold `TimeCircle × X`. Applying the autonomous
compact-manifold flow theorem `GradientFlowExistence.exists_flow` yields a global two-sided smooth
flow `globalFlow H : ℝ → X → X` solving `IsFloerSolutionAt` for all `t : ℝ`, restricting to a
canonical `Flow H`, and automatically satisfying `globalFlow H (s + n) y = globalFlow H s y`
whenever `globalFlow H 1 y = y`.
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

local instance instChartedSpaceTimeCircleProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] :
    ChartedSpace (ℝ × E) (TimeCircle × X) :=
  prodChartedSpace ℝ TimeCircle E X

local instance instIsManifoldTimeCircleProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    IsManifold 𝓘(ℝ, ℝ × E) ∞ (TimeCircle × X) := by
  have h : IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (TimeCircle × X) := inferInstance
  rwa [modelWithCornersSelf_prod_eq E] at h

/-- The autonomous suspension vector field `(1, X_{H_θ}(x))` on `TimeCircle × X`. -/
def suspField (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) (p : TimeCircle × X) :
    TangentSpace 𝓘(ℝ, ℝ × E) p :=
  ((1 : ℝ), AN.hamiltonianField M.symp (fun y => H.value y p.1.val) p.2)

omit [FiniteDimensional ℝ E] in
theorem tangentCoordChange_prod_apply (M : GW.ClosedSymplectic E X)
    (p p0 : TimeCircle × X) (hp : p ∈ (chartAt (ℝ × E) p0).source) (v : ℝ × E) :
    letI := M.symp.manifold
    tangentCoordChange 𝓘(ℝ, ℝ × E) p p0 p v =
      (v.1, tangentCoordChange 𝓘(ℝ, E) p.2 p0.2 p.2 v.2) := by
  letI := M.symp.manifold
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℝ) 1 TimeCircle := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1src : p.1 ∈ (chartAt ℝ p0.1).source := hp.1
  have h2src : p.2 ∈ (chartAt E p0.2).source := hp.2
  have h1self : p.1 ∈ (chartAt ℝ p.1).source := mem_chart_source ℝ p.1
  have h2self : p.2 ∈ (chartAt E p.2).source := mem_chart_source E p.2
  have hfun :
      (extChartAt 𝓘(ℝ, ℝ × E) p0 ∘ (extChartAt 𝓘(ℝ, ℝ × E) p).symm) =
        fun q : ℝ × E =>
          ((extChartAt 𝓘(ℝ, ℝ) p0.1 ∘ (extChartAt 𝓘(ℝ, ℝ) p.1).symm) q.1,
           (extChartAt 𝓘(ℝ, E) p0.2 ∘ (extChartAt 𝓘(ℝ, E) p.2).symm) q.2) := by
    ext q <;> rfl
  have hderiv1 : HasFDerivAt (extChartAt 𝓘(ℝ, ℝ) p0.1 ∘ (extChartAt 𝓘(ℝ, ℝ) p.1).symm)
      (ContinuousLinearMap.id ℝ ℝ) (extChartAt 𝓘(ℝ, ℝ) p.1 p.1) := by
    have ht := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℝ))
      (x := p.1) (y := p0.1) (z := p.1) ⟨mem_extChartAt_source p.1, by rwa [extChartAt_source]⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ,
      TimeCircle.tangentCoordChange_eq_id p.1 p0.1 p.1 h1self h1src] at ht
    exact ht
  have hderiv2 : HasFDerivAt (extChartAt 𝓘(ℝ, E) p0.2 ∘ (extChartAt 𝓘(ℝ, E) p.2).symm)
      (tangentCoordChange 𝓘(ℝ, E) p.2 p0.2 p.2) (extChartAt 𝓘(ℝ, E) p.2 p.2) := by
    have ht := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E))
      (x := p.2) (y := p0.2) (z := p.2) ⟨mem_extChartAt_source p.2, by rwa [extChartAt_source]⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at ht
    exact ht
  have hprod :=
    (hderiv1.comp (extChartAt 𝓘(ℝ, ℝ) p.1 p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E))).prod
      (hderiv2.comp (extChartAt 𝓘(ℝ, ℝ) p.1 p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E)))
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact congrArg (fun L => L v) hprod.fderiv

/-- The suspension vector field `suspField M H` is smooth on `TimeCircle × X`. -/
theorem contMDiff_suspField (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent ∞
      (fun p : TimeCircle × X =>
        (⟨p, suspField M H p⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (TimeCircle × X))) := by
  letI := M.symp.manifold
  intro p0
  rw [Bundle.contMDiffAt_section]
  set c := extChartAt 𝓘(ℝ, ℝ × E) p0
  set e := trivializationAt (ℝ × E) (TangentSpace 𝓘(ℝ, ℝ × E)) p0
  have hopen : IsOpen (univ ×ˢ (extChartAt 𝓘(ℝ, E) p0.2).target : Set (ℝ × E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target p0.2)
  have hq0 : c p0 ∈ (univ ×ˢ (extChartAt 𝓘(ℝ, E) p0.2).target : Set (ℝ × E)) :=
    ⟨mem_univ _, mem_extChartAt_target p0.2⟩
  have hW : ContDiffAt ℝ ∞ (fun q : ℝ × E => ((1 : ℝ), chartHamField M H p0.2 q)) (c p0) :=
    contDiffAt_const.prod ((contDiffOn_chartHamField M H p0.2).contDiffAt (hopen.mem_nhds hq0))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞
      (fun p : TimeCircle × X => ((1 : ℝ), chartHamField M H p0.2 (c p))) p0 :=
    hW.contMDiffAt.comp p0 contMDiffAt_extChartAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ℝ × E) p0).open_source.mem_nhds (mem_chart_source (ℝ × E) p0)] with p hp
  have h1src : p.1 ∈ (extChartAt 𝓘(ℝ, ℝ) p0.1).source := by
    rw [extChartAt_source]; exact hp.1
  have h2src : p.2 ∈ (extChartAt 𝓘(ℝ, E) p0.2).source := by
    rw [extChartAt_source]; exact hp.2
  have hleft1 : TimeCircle.proj (extChartAt 𝓘(ℝ, ℝ) p0.1 p.1) = p.1 := by
    rw [← TimeCircle.extChartAt_symm_eq_proj p0.1]
    exact (extChartAt 𝓘(ℝ, ℝ) p0.1).left_inv h1src
  have hleft2 : (extChartAt 𝓘(ℝ, E) p0.2).symm (extChartAt 𝓘(ℝ, E) p0.2 p.2) = p.2 :=
    (extChartAt 𝓘(ℝ, E) p0.2).left_inv h2src
  have hy : extChartAt 𝓘(ℝ, E) p0.2 p.2 ∈ (extChartAt 𝓘(ℝ, E) p0.2).target :=
    (extChartAt 𝓘(ℝ, E) p0.2).map_source h2src
  have htriv : (e ⟨p, suspField M H p⟩).2 = tangentCoordChange 𝓘(ℝ, ℝ × E) p p0 p (suspField M H p) :=
    rfl
  rw [htriv, tangentCoordChange_prod_apply M p p0 hp (suspField M H p)]
  change ((1 : ℝ), tangentCoordChange 𝓘(ℝ, E) p.2 p0.2 p.2
      (AN.hamiltonianField M.symp (fun y => H.value y p.1.val) p.2)) =
    ((1 : ℝ), chartHamField M H p0.2 (extChartAt 𝓘(ℝ, ℝ) p0.1 p.1, extChartAt 𝓘(ℝ, E) p0.2 p.2))
  congr 1
  rw [chartHamField_eq_tangentCoordChange M H p0.2 (extChartAt 𝓘(ℝ, ℝ) p0.1 p.1)
    (extChartAt 𝓘(ℝ, E) p0.2 p.2) hy, hleft2]
  have hval : ((extChartAt 𝓘(ℝ, ℝ) p0.1 p.1 : ℝ) : AN.FloerTime) = p.1.val :=
    congrArg TimeCircle.val hleft1
  rw [hval]

/-- Existence of a global two-sided smooth time-dependent Hamiltonian flow on `ℝ × X` whose
time-one fixed points yield 1-periodic orbits on all of `ℝ`. -/
theorem exists_global_hamiltonian_flow (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) :
    ∃ Φ : ℝ → X → X,
      (∀ x, Φ 0 x = x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × X => Φ p.1 p.2) ∧
      (∀ x t, AN.IsFloerSolutionAt M.symp H.value (fun s => Φ s x) t) ∧
      (∀ y, Φ 1 y = y → ∀ s : ℝ, Φ (s + 1) y = Φ s y) := by
  letI := M.symp.manifold
  letI := M.compact
  letI := M.hausdorff
  obtain ⟨Ψ, hΨ0, hΨcurve, hΨgroup, hΨsmooth⟩ :=
    exists_flow (E := ℝ × E) (X := TimeCircle × X) (suspField M H) (contMDiff_suspField M H)
  -- First component of every integral curve of `suspField` translates at unit speed.
  have hfst_deriv : ∀ (p : TimeCircle × X) (t : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (Ψ s p).1) t (ContinuousLinearMap.id ℝ ℝ) := by
    intro p t
    have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun s => Ψ s p) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (suspField M H (Ψ t p))) := by
      have h := hΨcurve p t
      rw [← modelWithCornersSelf_prod_eq E] at h
      exact h
    have hcomp := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (x := Ψ t p)).comp t hcurve
    convert hcomp using 1
    apply ContinuousLinearMap.ext_ring
    change (1 : ℝ) = ((1 : ℝ) • suspField M H (Ψ t p)).1
    simp only [one_smul, suspField]
  have hfst_val : ∀ (p : TimeCircle × X) (t : ℝ),
      ((Ψ t p).1).val = p.1.val + (t : AN.FloerTime) := by
    intro p t
    have h := TimeCircle.curve_eq_add_of_deriv_one (fun s => (Ψ s p).1) (hfst_deriv p) t
    simpa [hΨ0 p] using h
  -- Second component starting at `θ = 0` is the global Hamiltonian flow `Φ`.
  let Φ : ℝ → X → X := fun t x => (Ψ t (TimeCircle.proj 0, x)).2
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [Φ, hΨ0]
  · have hΨsmooth' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun z : ℝ × (TimeCircle × X) => Ψ z.1 z.2) := by
      rw [modelWithCornersSelf_prod_eq E]
      exact hΨsmooth
    have hin : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) ∞
        (fun p : ℝ × X => (p.1, (TimeCircle.proj 0, p.2))) :=
      contMDiff_fst.prod_mk (contMDiff_const.prod_mk contMDiff_snd)
    exact contMDiff_snd.comp (hΨsmooth'.comp hin)
  · intro x t
    have hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
        (fun s => Ψ s (TimeCircle.proj 0, x)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (suspField M H (Ψ t (TimeCircle.proj 0, x)))) := by
      have h := hΨcurve (TimeCircle.proj 0, x) t
      rw [← modelWithCornersSelf_prod_eq E] at h
      exact h
    have hcomp := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
      (x := Ψ t (TimeCircle.proj 0, x))).comp t hcurve
    have htime : ((Ψ t (TimeCircle.proj 0, x)).1).val = (t : AN.FloerTime) := by
      have h := hfst_val (TimeCircle.proj 0, x) t
      have h0 : (TimeCircle.proj 0).val = (0 : AN.FloerTime) := rfl
      rw [h0, zero_add] at h
      exact h
    refine ⟨hcomp.mdifferentiableAt, ?_⟩
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Prod.snd ∘ fun s => Ψ s (TimeCircle.proj 0, x)) t (1 : ℝ) = _
    rw [hcomp.mfderiv]
    change ((1 : ℝ) • suspField M H (Ψ t (TimeCircle.proj 0, x))).2 =
      AN.hamiltonianField M.symp (fun y => H.value y (t : AN.FloerTime)) (Φ t x)
    rw [one_smul]
    change AN.hamiltonianField M.symp
      (fun y => H.value y ((Ψ t (TimeCircle.proj 0, x)).1).val)
      (Ψ t (TimeCircle.proj 0, x)).2 =
      AN.hamiltonianField M.symp (fun y => H.value y (t : AN.FloerTime)) (Φ t x)
    rw [htime]
  · intro y hy s
    have hfixed : Ψ 1 (TimeCircle.proj 0, y) = (TimeCircle.proj 0, y) := by
      refine Prod.ext ?_ hy
      ext
      have h := hfst_val (TimeCircle.proj 0, y) 1
      have h0 : (TimeCircle.proj 0).val = (0 : AN.FloerTime) := rfl
      rw [h0, zero_add] at h
      rw [h, h0]
      exact AddCircle.coe_period (1 : ℝ)
    change (Ψ (s + 1) (TimeCircle.proj 0, y)).2 = (Ψ s (TimeCircle.proj 0, y)).2
    rw [hΨgroup s 1 (TimeCircle.proj 0, y), hfixed]

/-- A canonical `Flow H` obtained by restricting a global two-sided Hamiltonian flow to `[0, 1]`. -/
def canonicalFlow (M : GW.ClosedSymplectic E X) (H : Hamiltonian M) : Flow H :=
  let h := exists_global_hamiltonian_flow M H
  let Φ := Classical.choose h
  have hΦ := Classical.choose_spec h
  { evolution := Φ
    initial := hΦ.1
    smooth := hΦ.2.1.contMDiffOn
    solves := fun x t _ => hΦ.2.2.1 x t
    slice := fun _ _ => hΦ.2.1.comp (contMDiff_const.prod_mk contMDiff_id) }

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
end
