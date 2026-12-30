import ImplicitAtlas.Impl.Full.AT.ArnoldLocalToGW.Main
import ImplicitAtlas.Impl.Full.AT.ArnoldTangentCompat.Main
import ImplicitAtlas.Impl.Full.AT.ArnoldStatement.Global
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.PeriodicFlow

/-!
# The chartwise and intrinsic Hamiltonian flows

Pardon, Definition 10.1.2. Compare actual solutions on the whole real
line, using the one-period flow only through its global extension.
-/

open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.AT.ArnoldBridgeFlow

open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Two global trajectories agreeing at zero agree also before zero.
The reversed curves start at parameter one, where their original time is zero. -/
private theorem trajectory_eq (M : GW.ClosedSymplectic E X) (K : HF.Hamiltonian M)
    (u v : ℝ → X)
    (hu : ∀ s, AN.IsFloerSolutionAt M.symp K.value u s)
    (hv : ∀ s, AN.IsFloerSolutionAt M.symp K.value v s)
    (h0 : u 0 = v 0) (t : ℝ) : u t = v t := by
  rcases le_total 0 t with ht | ht
  · exact GlobalFlow.floerSolution_eq_on_Icc M K ht (u := u) (v := v)
      (fun s _ => hu s) (fun s _ => hv s) h0 t ⟨ht, le_rfl⟩
  · have hle : 1 ≤ 1 - t := by linarith
    have h1 : u (1 - 1) = v (1 - 1) := by simpa only [sub_self] using h0
    have heq := GlobalFlow.floerSolution_eq_on_Icc M (GlobalFlow.reverseHamiltonian K)
      hle (u := fun s => u (1 - s)) (v := fun s => v (1 - s))
      (fun s _ => GlobalFlow.isFloerSolutionAt_reverse K u s (hu (1 - s)))
      (fun s _ => GlobalFlow.isFloerSolutionAt_reverse K v s (hv (1 - s)))
      h1 (1 - t) ⟨hle, le_rfl⟩
    simpa only [sub_sub_cancel] using heq

variable [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A single choice of closed target and sign-adjusted Hamiltonian works
for every candidate flow. Uniqueness transfers the full extension to each solution. -/
private theorem bridge_and_flow (form : LocalTwoForm E X) (H : ℝ → X → ℝ)
    (hform : symplecticInCharts E form) (hH : periodicHamiltonian E H) :
    ∃ (M : GW.ClosedSymplectic E X) (K : HF.Hamiltonian M),
      ArnoldFormMatch E form M ∧ ArnoldHamiltonianMatch E H K ∧
      (∀ f : ℝ → X → X, solvesHamilton E form H f ↔
        ∃ F : HF.Flow K, HF.HF08GlobalExtension F f) ∧
      (∃! f : ℝ → X → X, solvesHamilton E form H f) := by
  obtain ⟨σ, hcenter, hchart⟩ :=
    ArnoldLocalToGW.proved E X form (at_closedInput (E := E) (X := X)) hform
  let M : GW.ClosedSymplectic E X := ⟨inferInstance, inferInstance, σ⟩
  let K := at_toHF M H hH
  have hm : ArnoldFormMatch E form M := ⟨hcenter, hchart⟩
  have hk : ArnoldHamiltonianMatch E H K := at_toHF_matches M H hH
  have fromHF := at_globalExtension_to_solves form H K hform hH hm hk
    (ArnoldTangentCompat.proved E X M.symp form H)
  have hflow : HF.FlowStatement M := CappedGeometry.Flow.Basic.proved E X M
  obtain ⟨F⟩ := (hflow K).1
  obtain ⟨g, hg, _⟩ := GlobalFlow.globalFlow_of_flowStatement hflow K F
  have hsol := fromHF g F hg
  have huniq (f : ℝ → X → X) (hf : solvesHamilton E form H f) : f = g := by
    funext t x
    exact trajectory_eq M K (fun s => f s x) (fun s => g s x)
      (fun s => at_solves_intrinsic form H K hform hm hk hf s x)
      (hg.2.2.1 x) ((hf.1 x).trans (hsol.1 x).symm) t
  refine ⟨M, K, hm, hk, ?_, g, hsol, huniq⟩
  intro f
  constructor
  · intro hf
    rw [huniq f hf]
    exact ⟨F, hg⟩
  · rintro ⟨G, hG⟩
    exact fromHF f G hG

end

/-- The geometric input bridge and all-time existence and uniqueness in AT02. -/
theorem proved :
    ArnoldInputBridge ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (X : Type) [TopologicalSpace X] [ChartedSpace E X]
        (form : LocalTwoForm E X) (H : ℝ → X → ℝ),
        hamiltonFlowExistsUnique E form H := by
  constructor
  · intro E _ _ _ X _ _ _ _ _ form H hform hH
    obtain ⟨M, K, hm, hk, hb, _⟩ := bridge_and_flow form H hform hH
    exact ⟨M, K, hm, hk, hb⟩
  · intro E _ _ X _ _ form H hX hform hH
    letI : FiniteDimensional ℝ E := hX.1
    letI : IsManifold 𝓘(ℝ, E) ∞ X := hX.2.1
    letI : CompactSpace X := hX.2.2.1
    letI : T2Space X := hX.2.2.2
    obtain ⟨_, _, _, _, _, h⟩ := bridge_and_flow form H hform hH
    exact h

end ImplicitAtlas.Full.AT.ArnoldBridgeFlow
