import ImplicitAtlas.Specs.Full.AT.HamiltonEquation
import ImplicitAtlas.Specs.Full.HF.FloerCalculation

/-! Pardon Definition 10.1.2 and Corollary 10.7.3. The final
closed Arnold proposition contains existence and uniqueness of the
actual globally defined flow; the fixed-point lower bound is a
conclusion in the nondegenerate case only. -/
noncomputable section
namespace ImplicitAtlas.Full.AT
open scoped Manifold ContDiff Topology

/-- The exact closed Arnold statement in the chartwise presentation.
The geometry and calculation needed in its proof are not premises. -/
def arnoldTheorem : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ),
      symplecticInCharts E sympForm → periodicHamiltonian E H →
        (∃! flow : ℝ → M → M, solvesHamilton E sympForm H flow) ∧
        ∀ flow : ℝ → M → M, solvesHamilton E sympForm H flow →
          HF.contractibleOrbitBound E flow

section Bridge
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  (form : LocalTwoForm E X) (H : ℝ → X → ℝ)

/-- The genuine same form in the AT and GW/AN presentations. Only the
actual open chart target is compared, and the centre comparison
ties the actual tangent bilinear form to AT. -/
def ArnoldFormMatch (M : GW.ClosedSymplectic E X) : Prop :=
  (∀ p v w, M.symp.omega p v w = form p (chartAt E p p) v w) ∧
  ∀ p y, y ∈ (chartAt E p).target → ∀ u v,
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y u v = form p y u v

/-- AT02 chooses ω(X,w) = -dH(w); AN/HF chooses +dH.
The actual HF Hamiltonian is the negative of the AT Hamiltonian
on every lift of circle time, so the two descriptions have the
same geometric vector field, not reversed trajectories. -/
def ArnoldHamiltonianMatch {M : GW.ClosedSymplectic E X} (K : HF.Hamiltonian M) : Prop :=
  ∀ t : ℝ, ∀ x : X, K.value x (t : AN.FloerTime) = -H t x

/-- A bridge of the actual original geometric input and the full
global solution, with no fixed-point bound or homology assumption.
The equivalence is equality of the very same function of time and
position, not a comparison of independent orbit counts. -/
def ArnoldFlowBridge : Prop :=
  symplecticInCharts E form → periodicHamiltonian E H →
    ∃ (M : GW.ClosedSymplectic E X) (K : HF.Hamiltonian M),
      ArnoldFormMatch E form M ∧ ArnoldHamiltonianMatch E H K ∧
      ∀ flow : ℝ → X → X, solvesHamilton E form H flow ↔
        ∃ F : HF.Flow K, HF.HF08GlobalExtension F flow

/-- Closed geometric conversion obligation, independently of
Floer homology and the final inequality. -/
def ArnoldInputBridge : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (form : LocalTwoForm E X) (H : ℝ → X → ℝ), ArnoldFlowBridge E form H

end Bridge
end ImplicitAtlas.Full.AT
end
