import ImplicitAtlas.Impl.Full.AT.ArnoldStatement.SmoothLift
import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.Periodic

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.AT
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]
  (form : LocalTwoForm E X) (H : ℝ → X → ℝ)
  {M : GW.ClosedSymplectic E X} (K : HF.Hamiltonian M)

theorem at_closedInput : ClosedSmoothInput E X :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

/-- Actual raw AT solutions become jointly smooth using precisely
the AT02 smooth dependence obligation, without presupposing
regularity or a Floer calculation. -/
theorem at_flow_smooth (hd : hamiltonFlowSmoothDependence E form H)
    (hform : symplecticInCharts E form) (hH : periodicHamiltonian E H)
    (flow : ℝ → X → X) (hf : solvesHamilton E form H flow) :
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun z : ℝ × X => flow z.1 z.2) := by
  rintro ⟨t,x⟩
  rw [contMDiffAt_iff]
  refine ⟨hf.2.1.continuousAt,?_⟩
  have hs := hd flow (at_closedInput (E := E) (X := X)) hform hH hf
    x (flow t x) t x (mem_chart_source E x) (mem_chart_source E (flow t x))
  simpa [extChartAt,Function.comp_def] using hs.contDiffWithinAt

/-- The actual AT global solution restricts to a HF01 flow and
recovers exactly its two-sided HF08 extension. -/
theorem at_solves_to_globalExtension (hform : symplecticInCharts E form)
    (hH : periodicHamiltonian E H) (hmatch : ArnoldFormMatch E form M)
    (hK : ArnoldHamiltonianMatch E H K)
    (hd : hamiltonFlowSmoothDependence E form H)
    (hshift : ∀ flow, hamiltonFlowIntegerShift E form H flow)
    (flow : ℝ → X → X) (hf : solvesHamilton E form H flow) :
    ∃ F : HF.Flow K, HF.HF08GlobalExtension F flow := by
  have hs := at_flow_smooth form H hd hform hH flow hf
  let F : HF.Flow K :=
    { evolution := flow
      initial := hf.1
      smooth := hs.contMDiffOn
      solves := fun x t _ => at_solves_intrinsic form H K hform hmatch hK hf t x
      slice := fun t _ => hs.comp (contMDiff_const.prod_mk contMDiff_id) }
  refine ⟨F,HF.globalExtension_of_ode F flow (fun _ _ => rfl) hs
    (fun x t => at_solves_intrinsic form H K hform hmatch hK hf t x) ?_⟩
  intro x t
  simpa [F, HF.timeOne] using hshift flow (at_closedInput (E := E) (X := X)) hform hH hf 1 t x

/-- At each point the actual HF vector field is the negative of
the AN positive-contraction field of the original real-time H. -/
theorem at_field_neg (hform : symplecticInCharts E form)
    (hH : periodicHamiltonian E H) (hmatch : ArnoldFormMatch E form M)
    (hK : ArnoldHamiltonianMatch E H K) (t : ℝ) (x : X) :
    AN.hamiltonianField M.symp (fun y => K.value y (t : AN.FloerTime)) x =
      -(AN.hamiltonianField M.symp (H t) x) := by
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (H t) :=
    (at_realHamiltonian_smooth H hH).comp (contMDiff_const.prod_mk contMDiff_id)
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (H t) x :=
    hs.contMDiffAt.mdifferentiableAt (by simp)
  have hneg : ∀ w : E, form x (chartAt E x x) (-(AN.hamiltonianField M.symp (H t) x)) w =
      -(fderiv ℝ (fun z => H t ((chartAt E x).symm z)) (chartAt E x x) w) := by
    intro w
    rw [← hmatch.1 x, map_neg, LinearMap.neg_apply, AN.hamiltonianField_spec]
    simp [mfderiv,hd,writtenInExtChartAt,extChartAt,Function.comp_def]
    rfl
  exact hamiltonVectorUnique E (H := H) hform t x ((chartAt E x).map_source (mem_chart_source E x))
    (at_matchingField form H K hmatch hK t x) hneg

/-- Read the intrinsic HF ODE in the chart centred on the point
of its actual trajectory. -/
theorem hf_intrinsic_centered {u : ℝ → X} {t : ℝ}
    (ho : AN.IsFloerSolutionAt M.symp K.value u t) :
    HasDerivAt (fun r : ℝ => chartAt E (u t) (u r))
      (AN.hamiltonianField M.symp (fun y => K.value y (t : AN.FloerTime)) (u t)) t := by
  have hd := ho.1.differentiableWithinAt_writtenInExtChartAt
  have hd' : DifferentiableAt ℝ (fun r : ℝ => chartAt E (u t) (u r)) t := by
    simpa [writtenInExtChartAt,extChartAt,Function.comp_def,differentiableWithinAt_univ] using hd
  have hfd : HasFDerivAt (fun r : ℝ => chartAt E (u t) (u r))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) u t) t := by
    rw [mfderiv,if_pos ho.1]
    simpa [writtenInExtChartAt,extChartAt,Function.comp_def] using hd'.hasFDerivAt
  rw [← ho.2]
  exact hfd.hasDerivAt

/-- Conversely, an actual HF global extension solves AT02 via
its centred chart equation and actual tangent bundle compatibility.
The original AT02 compatibility statement is a geometric obligation,
not a disguised form of Arnold's inequality. -/
theorem at_globalExtension_to_solves (hform : symplecticInCharts E form)
    (hH : periodicHamiltonian E H) (hmatch : ArnoldFormMatch E form M)
    (hK : ArnoldHamiltonianMatch E H K)
    (hcompat : hamiltonFlowTangentBundleCompat E M.symp form H)
    (flow : ℝ → X → X) (F : HF.Flow K) (hf : HF.HF08GlobalExtension F flow) :
    solvesHamilton E form H flow := by
  have hinit : ∀ x, flow 0 x = x := fun x =>
    (congrFun (hf.1 0 (by simp)) x).trans (F.initial x)
  apply (hcompat hmatch.1 hform (at_realHamiltonian_smooth H hH) flow hinit hf.2.1.continuous).mpr
  intro t x
  have ho := hf_intrinsic_centered K (hf.2.2.1 x t)
  rw [at_field_neg form H K hform hH hmatch hK t (flow t x)] at ho
  exact ho

/-- The stated geometric bridge follows from the original AT01
conversion and AT02 analytic statements. These do not assert
the Floer computation, regularity or any fixed-point count. -/
theorem arnoldFlowBridge_of_AT01_AT02
    (hconv : LocalToGW E X form)
    (hd : hamiltonFlowSmoothDependence E form H)
    (hshift : ∀ flow, hamiltonFlowIntegerShift E form H flow)
    (hcompat : ∀ σ : AN.SymplecticStructure 𝓘(ℝ,E) X, hamiltonFlowTangentBundleCompat E σ form H) :
    ArnoldFlowBridge E form H := by
  intro hform hH
  obtain ⟨σ,hcenter,hchart⟩ := hconv (at_closedInput (E := E) (X := X)) hform
  let M : GW.ClosedSymplectic E X := ⟨inferInstance,inferInstance,σ⟩
  let K := at_toHF M H hH
  have hm : ArnoldFormMatch E form M := ⟨hcenter,hchart⟩
  have hk : ArnoldHamiltonianMatch E H K := at_toHF_matches M H hH
  refine ⟨M,K,hm,hk,?_⟩
  intro flow
  constructor
  · exact at_solves_to_globalExtension form H K hform hH hm hk hd hshift flow
  · rintro ⟨F,hF⟩
    exact at_globalExtension_to_solves form H K hform hH hm hk (hcompat σ) flow F hF

end ImplicitAtlas.Full.AT
end
