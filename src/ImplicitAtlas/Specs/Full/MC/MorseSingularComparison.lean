import ImplicitAtlas.Impl.Full.MC.MorseSingularComparison.Model

/-! Pardon, pp. 111–112, last step of Theorem 10.7.1 and (10.7.5).
The Morse comparison is an external result to prove. The choice of a basis
after tensoring with the rationals carries no continuation naturality claim. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.MC
open MorseOrientation
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {P L : Type} {J : CompatibleJ M} {f : X → ℝ} {obj : P → X × L}

namespace Comparison

/-- Data for the ordinary Morse theorem, independent of any Floer
orientation or slice. The transport acts on the Hessian orientation
lines along actual isolated MC02 descents q → p at one fixed cap. -/
structure Descents (J : CompatibleJ M) (f : X → ℝ) (obj : P → X × L) where
  compact : ∀ q p, vertexIndex E f obj q - vertexIndex E f obj p = 1 →
    CompactSpace (MorseSpace J f 0 L (obj q) (obj p))
  discrete : ∀ q p, vertexIndex E f obj q - vertexIndex E f obj p = 1 →
    DiscreteTopology (MorseSpace J f 0 L (obj q) (obj p))
  basis : ∀ p : P, negativeHessianLine J f (obj p).1 ≃ₗ[ℤ] ℤ
  transport : ∀ q p : P, vertexIndex E f obj q - vertexIndex E f obj p = 1 →
    MorseSpace J f 0 L (obj q) (obj p) →
      (negativeHessianLine J f (obj q).1 ≃ₗ[ℤ] negativeHessianLine J f (obj p).1)

def Descents.data (T : Descents J f obj) : RigidTrajectoryData P (vertexIndex E f obj) where
  space p q _ := MorseSpace J f 0 L (obj q) (obj p)
  instTop p q _ := inferInstanceAs (TopologicalSpace (MorseSpace J f 0 L (obj q) (obj p)))
  instCompact p q h := T.compact q p h
  instDiscrete p q h := T.discrete q p h
  sign p q h u := T.basis p (T.transport q p h u ((T.basis q).symm 1))
  sign_generator p q h u := by
    apply Int.isUnit_iff.mp
    exact generator_change (T.basis q) ((T.transport q p h u).trans (T.basis p))
      ((T.basis q).symm 1) (by simp [IsOrientationGenerator])

variable [Fintype P]

/-- Conclusions to be proved for a specific signed complex, including
the identification with ordinary homology and the graded computation
for every geometric pair of periods. -/
def Computation (M : GW.ClosedSymplectic E X) {ind : P → ℤ} (D : RigidTrajectoryData P ind) : Prop :=
  (∃ hc : CancellationStatement D, Integral D X hc ∧ Duality D hc) ∧
  BettiConditions X (Module.finrank ℝ E) ∧
  ∀ (disk : HF.DiskChain) (x : X) (c : HF.sphereGroup disk x →+ ℤ)
    (a : HF.sphereGroup disk x →+ ℝ),
    HF.ChernPeriod disk M c → HF.AreaPeriod disk M a →
    BaseChange D (sphereGrading c a) X (Module.finrank ℝ E) ∧
    RankFormula D (sphereGrading c a) X (Module.finrank ℝ E)

/-- External Morse theorem used in the final step. Every critical point
occurs exactly once. Compactness of the zero-dimensional spaces, the
orientation transports, cancellation, and a chain comparison are goals. -/
def StandardMorse (M : GW.ClosedSymplectic E X) : Prop :=
  Rationalization ∧ ∀ (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f),
    IsMorseSmale F → (criticalLocus E f).Finite ∧
      ∀ (I A : Type) [Fintype I] (lab : I → X × A) (e : I ≃ ↥(criticalLocus E f)),
        (∀ i, (lab i).1 = (e i).val) → (∀ i j, (lab i).2 = (lab j).2) →
        ∃ T : Descents J f lab, Computation M T.data

theorem rational_result {ind : P → ℤ} (D : RigidTrajectoryData P ind)
    (h : Computation M D) (hr : Rationalization) :
    RationalComparison D X ∧
      (∑ k : Fin (Module.finrank ℝ E + 1), Module.finrank ℚ (QH D k.val)) =
        bettiSum X (Module.finrank ℝ E) := by
  obtain ⟨hc, hi, hd⟩ := h.1
  have eq := rational_of_integral D X hc hi hr hd
  exact ⟨eq, betti_of_comparison D X _ h.2.1 eq⟩

section Vertex
variable {S : SimplexOrientationSystem} {F : FloerOrientationLines P}
  {B : MorseBoundaryMaps J f obj} {τ : CoherentTrivialization F}
  {O : CoherentMorseOrientation S F J f obj B τ} (G : VertexGeometry O)

/-- Express the ordinary system in the original vertex coordinates.
Only the geometric orientation comparison can certify agreement. -/
def atVertex (T : Descents J f obj) : DescendingTransport G where
  basis := T.basis
  transport := T.transport

omit [Fintype P] in
theorem data_of_agrees (T : Descents J f obj) (h : (atVertex G T).Agrees) :
    T.data = G.data := by
  have he : (fun p q (hpq : vertexIndex E f obj q - vertexIndex E f obj p = 1)
      (u : MorseSpace J f 0 L (obj q) (obj p)) =>
        T.basis p (T.transport q p hpq u ((T.basis q).symm 1))) =
      (fun p q (hpq : vertexIndex E f obj q - vertexIndex E f obj p = 1)
      (u : MorseSpace J f 0 L (obj q) (obj p)) =>
        O.sign q p u (G.slice q p hpq u).coord) := by
    funext p q hpq u
    change (atVertex G T).coefficient q p hpq u = _
    unfold DescendingTransport.coefficient
    rw [h q p hpq u, map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id, mul_one]
  unfold Descents.data VertexGeometry.data
  congr 1

theorem computation_of_agrees (T : Descents J f obj) (h : (atVertex G T).Agrees)
    (hc : Computation M T.data) : Computation M G.data := by
  rw [← data_of_agrees G T h]
  exact hc

include G in
theorem exists_descents (hs : StandardMorse M) :
    ∃ T : Descents J f obj, Computation M T.data := by
  exact (hs.2 J f G.flow G.smale).2 P L obj G.critical G.base_eq G.sameLift

end Vertex
end Comparison
end ImplicitAtlas.Full.MC
end
