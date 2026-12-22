import ImplicitAtlas.Impl.Full.MC.SignedMorseDifferential.Boundary

/-! Pardon (7.8.1), Prop. 10.6.2(iii), pp. 111–112 and Prop. C.13.2.
The sign comparison is a geometric obligation. It is expressed on
negative Hessian orientation lines before taking the finite sum. -/
noncomputable section
open scoped Classical Manifold
namespace ImplicitAtlas.Full.MC
open MorseOrientation
variable {P : Type} {S : SimplexOrientationSystem} {F : FloerOrientationLines P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {Λ : Type}
  {obj : P → X × Λ} {B : MorseBoundaryMaps J f obj} {τ : CoherentTrivialization F}
  {O : CoherentMorseOrientation S F J f obj B τ}

/-- Orientation of the determinant of the negative eigenspace, distinct
from the dual translation line at the simplex vertex. -/
abbrev negativeHessianLine (J : CompatibleJ M) (f : X → ℝ) (x : X) :=
  EL.integralOrientation (Module.Dual ℝ (EL.topRealForms ↥(hessianDirections J f x (Set.Iio 0))))

/-- The ordinary descending orientation transport along each isolated
trajectory, written on the two endpoint orientation modules. -/
structure DescendingTransport (G : VertexGeometry O) where
  basis : ∀ p : P, negativeHessianLine J f (obj p).1 ≃ₗ[ℤ] ℤ
  transport : ∀ q p : P, ∀ h : vertexIndex E f obj q - vertexIndex E f obj p = 1,
    G.data.space p q h →
      (negativeHessianLine J f (obj q).1 ≃ₗ[ℤ] negativeHessianLine J f (obj p).1)

namespace DescendingTransport
variable {G : VertexGeometry O} (T : DescendingTransport G)

def coefficient (q p : P) (h : vertexIndex E f obj q - vertexIndex E f obj p = 1)
    (u : G.data.space p q h) : ℤ :=
  T.basis p (T.transport q p h u ((T.basis q).symm 1))

theorem coefficient_unit (q p : P) (h : vertexIndex E f obj q - vertexIndex E f obj p = 1)
    (u : G.data.space p q h) :
    T.coefficient q p h u = 1 ∨ T.coefficient q p h u = -1 := by
  apply Int.isUnit_iff.mp
  exact generator_change (T.basis q) ((T.transport q p h u).trans (T.basis p))
    ((T.basis q).symm 1) (by simp [IsOrientationGenerator])

def count (q p : P) : ℤ :=
  if h : vertexIndex E f obj q - vertexIndex E f obj p = 1 then
    ∑ u : G.data.space p q h, T.coefficient q p h u
  else 0

/-- The Morse restriction of the determinant orientation comparison.
This is not a field of the transport and does not follow from primitivity. -/
def Agrees : Prop :=
  ∀ q p : P, ∀ h : vertexIndex E f obj q - vertexIndex E f obj p = 1,
    ∀ u : G.data.space p q h,
      T.transport q p h u ((T.basis q).symm 1) =
        O.sign q p u (G.slice q p h u).coord • (T.basis p).symm 1

private theorem eval_scaled_generator {A : Type} [AddCommGroup A] [Module ℤ A]
    (e : A ≃ₗ[ℤ] ℤ) (a : ℤ) : e (a • e.symm 1) = a := by
  rw [map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id, mul_one]

theorem count_eq (ha : T.Agrees) : T.count = reverseCount G.data := by
  funext q p
  by_cases h : vertexIndex E f obj q - vertexIndex E f obj p = 1
  · rw [count, dif_pos h, G.descending_count q p h]
    apply Finset.sum_congr rfl
    intro u _
    rw [coefficient, ha q p h u, eval_scaled_generator]
  · rw [count, dif_neg h, reverseCount, morseCoefficient, dif_neg h]

theorem dual_of_agrees [Fintype P] (ha : T.Agrees) : MorseDualStatement G.data T.count := by
  rw [T.count_eq ha]
  exact G.transpose

end DescendingTransport
end ImplicitAtlas.Full.MC
end
