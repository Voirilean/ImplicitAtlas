import ImplicitAtlas.Impl.Full.MC.SignedMorseDifferential.Rigid

/-! Pardon (7.2.4), (7.8.1) and C.13.2. Transposition reverses the
order of the two descending factors. The induced orientation must
be evaluated before multiplying any point signs. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.MC.VertexGeometry
open MorseOrientation
variable {P : Type} {S : SimplexOrientationSystem} {F : FloerOrientationLines P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {Λ : Type}
  {obj : P → X × Λ} {B : MorseBoundaryMaps J f obj} {τ : CoherentTrivialization F}
  {O : CoherentMorseOrientation S F J f obj B τ} (G : VertexGeometry O)

include G in
theorem degree_difference (p q : P) :
    O.gr q - O.gr p = vertexIndex E f obj q - vertexIndex E f obj p := by
  rw [O.gr_eq p, O.gr_eq q, G.sameLift p q]
  exact add_sub_add_right_eq_sub _ _ _

/-- The value of the boundary orientation at the broken descent r → q → p. -/
def brokenSign (p q r : P) (h : vertexIndex E f obj q - vertexIndex E f obj p = 1)
    (k : vertexIndex E f obj r - vertexIndex E f obj q = 1)
    (u : G.data.space p q h) (v : G.data.space q r k) : ℤ :=
  O.boundarySign r q p (B.concat 0 0 le_rfl r q p v u)
    (G.slice r q k v).coord (G.slice q p h u).coord

theorem brokenSign_eq (p q r : P) (h : vertexIndex E f obj q - vertexIndex E f obj p = 1)
    (k : vertexIndex E f obj r - vertexIndex E f obj q = 1)
    (u : G.data.space p q h) (v : G.data.space q r k) :
    G.brokenSign p q r h k u v =
      paritySign (O.gr r) * (G.data.sign p q h u * G.data.sign q r k v) := by
  rw [mul_comm (G.data.sign p q h u), ← mul_assoc]
  exact (O.product_sign r q p v u (G.slice r q k v).coord (G.slice q p h u).coord).symm

variable [Fintype P]

/-- Geometric boundary cancellation, to be proved from the oriented
compact one-manifold and the parametrization of its boundary. -/
def BoundaryVanishes : Prop :=
  ∀ p r : P, ∀ hpr : vertexIndex E f obj r - vertexIndex E f obj p = 2,
    (∑ q : P, if hq : vertexIndex E f obj q - vertexIndex E f obj p = 1 then
      ∑ u : G.data.space p q hq, ∑ v : G.data.space q r (by omega),
        G.brokenSign p q r hq (by omega) u v
    else 0) = 0

theorem cancellation (h : G.BoundaryVanishes) : CancellationStatement G.data := by
  intro p r hpr
  refine (mul_eq_zero.mp ?_).resolve_left (paritySign_ne_zero (O.gr r))
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (h p r hpr)
  intro q _
  by_cases hq : vertexIndex E f obj q - vertexIndex E f obj p = 1
  · simp only [dif_pos hq, Finset.mul_sum, brokenSign_eq]
  · simp only [dif_neg hq, mul_zero]

theorem square_zero (h : G.BoundaryVanishes) (i : ℤ) (x : morseGroup G.data i) :
    morseDifferential G.data (i + 1) (morseDifferential G.data i x) = 0 :=
  morseDifferentialSquare G.data (morseSquare_eq_zero G.data (G.cancellation h)) i x

def complex (h : G.BoundaryVanishes) := morseComplex G.data (G.square_zero h)

theorem transpose : MorseDualStatement G.data (reverseCount G.data) :=
  reverseCount_dual G.data

omit [Fintype P] in
theorem descending_count (q p : P) (h : vertexIndex E f obj q - vertexIndex E f obj p = 1) :
    reverseCount G.data q p =
      ∑ u : G.data.space p q h, O.sign q p u (G.slice q p h u).coord := by
  rw [reverseCount, morseCoefficient, dif_pos h]
  rfl

end ImplicitAtlas.Full.MC.VertexGeometry
end
