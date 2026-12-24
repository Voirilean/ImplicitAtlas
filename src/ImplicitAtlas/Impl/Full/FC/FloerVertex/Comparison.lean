import ImplicitAtlas.Impl.Full.FC.FloerVertex.Readout

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.FC
open FA
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

attribute [local instance] VertexComponent.topY VertexComponent.chartY VertexComponent.connectedY
  VertexComponent.topB VertexComponent.topC VertexComponent.normB VertexComponent.realB
  VertexComponent.topHB VertexComponent.normC VertexComponent.realC VertexComponent.topHC
  VertexComponent.chartB VertexComponent.chartC liftData.finiteI

namespace VertexComponent
variable {X : WT.ClosedTarget} {v : Vertex X} {hs : SphereComparisonStatement X}
  (L : VertexComponent X v hs)

def basisGrade (p : L.periodicOrbits) : ℤ :=
  L.B.P.grade L.vertex (L.capGenerator p)

/-- Actual coefficient vanishing outside its required degree,
using the degree-one MF row and its true recapping shift. -/
theorem componentEntry_degree (p q : L.periodicOrbits) (b : periods X)
    (hb : 2 * firstPair X b ≠ L.basisGrade p + 1 - L.basisGrade q) :
    (L.componentEntry p q).val b = 0 := by
  by_cases h : b ∈ Set.range L.sphereInGlobal
  · obtain ⟨a,rfl⟩ := h
    change extendReadout L.sphereInGlobal (L.translateCap q)
      (mfVertexRow L.mf L.ρ (L.capGenerator p)).val (L.sphereInGlobal a) = 0
    rw [extendReadout_image _ _ L.sphereInGlobal_injective]
    apply mfVertexRow_degree
    rw [L.translateCap_grade q a]
    intro he
    apply hb
    change 2 * firstPair X (L.sphereInGlobal a) + L.B.P.grade L.vertex (L.capGenerator q) =
      L.B.P.grade L.vertex (L.capGenerator p) + 1 at he
    change 2 * firstPair X (L.sphereInGlobal a) =
      L.B.P.grade L.vertex (L.capGenerator p) + 1 - L.B.P.grade L.vertex (L.capGenerator q)
    exact eq_sub_of_add_eq he
  · exact L.componentEntry_outside p q b h

end VertexComponent

variable (X : WT.ClosedTarget) (v : Vertex X) (l : liftData X v)

def orbitGrade (p : orbits X v) : ℤ :=
  (l.component (l.orbitEquiv p).1).basisGrade (l.orbitEquiv p).2

/-- Actual homogeneous degree of the global finite matrix entry.
The degrees are those of the chosen genuine capped sections. -/
theorem countEntry_degree (p q : orbits X v) :
    countEntry X v l p q ∈ (coeffGraded X).piece (orbitGrade X v l p + 1 - orbitGrade X v l q) := by
  refine ⟨(countEntry X v l p q).property,?_⟩
  intro b hb
  change 2 * firstPair X b ≠ _ at hb
  by_cases h : (l.orbitEquiv p).1 = (l.orbitEquiv q).1
  · rw [countEntry_sameComponent X v l p q h]
    apply VertexComponent.componentEntry_degree
    intro he
    apply hb
    have heq : ∀ (i j : l.I) (hij : i = j) (z : (l.component j).periodicOrbits),
      (l.component i).basisGrade (cast (congrArg (fun a => (l.component a).periodicOrbits) hij.symm) z) =
      (l.component j).basisGrade z := by
      intro i j hij z
      subst j
      rfl
    rw [heq _ _ h] at he
    exact he
  · rw [countEntry_otherComponent X v l p q h]
    rfl

/-- The genuine total degree of Novikov chains. -/
def chainDegree (n : ℤ) (c : chains X v) : Prop :=
  ∀ p, c p ∈ (coeffGraded X).piece (n - orbitGrade X v l p)

theorem differential_degree [Fintype (orbits X v)] (n : ℤ) (c : chains X v)
    (hc : chainDegree X v l n c) :
    chainDegree X v l (n+1) (differential X v l c) := by
  intro q
  rw [differential_eval]
  apply AddSubgroup.sum_mem
  intro p _
  have hm := (coeffGraded X).mul_mem (hc p) (countEntry_degree X v l p q)
  convert hm using 1 <;> ring

/-- The geometric MF choice-independence obligation. The comparison
is an actual degree-preserving chain homotopy equivalence between
the specified finite matrices, not an unrelated homology iso,
and no canonical isomorphism is asserted. -/
def MFVertexChoiceIndependence : Prop :=
  ∀ [Fintype (orbits X v)] (l₁ l₂ : liftData X v),
  ∃ (f g h₁ h₂ : chains X v →ₗ[coeff X] chains X v),
    (∀ n c, chainDegree X v l₁ n c → chainDegree X v l₂ n (f c)) ∧
    (∀ n c, chainDegree X v l₂ n c → chainDegree X v l₁ n (g c)) ∧
    (∀ n c, chainDegree X v l₁ n c → chainDegree X v l₁ (n-1) (h₁ c)) ∧
    (∀ n c, chainDegree X v l₂ n c → chainDegree X v l₂ (n-1) (h₂ c)) ∧
    (∀ c, f (differential X v l₁ c) = differential X v l₂ (f c)) ∧
    (∀ c, g (differential X v l₂ c) = differential X v l₁ (g c)) ∧
    (∀ c, g (f c) - c = differential X v l₁ (h₁ c) + h₁ (differential X v l₁ c)) ∧
    (∀ c, f (g c) - c = differential X v l₂ (h₂ c) + h₂ (differential X v l₂ c))

end ImplicitAtlas.Full.FC
end
