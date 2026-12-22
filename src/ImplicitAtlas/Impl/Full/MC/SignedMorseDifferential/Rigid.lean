import ImplicitAtlas.Impl.Full.MC.SignedMorseDifferential.Linear

/-! At one vertex use MC02's descending trajectories. In the cochain
matrix the first subscript is the lower-index critical point. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.MC
open MorseOrientation

theorem discrete_of_corner_zero {Y : Type} [TopologicalSpace Y]
    (A : TopologicalManifoldWithCorners Y 0) : DiscreteTopology Y := by
  refine ⟨le_bot_iff.mp ?_⟩
  intro s _
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨c, _, hc⟩ := A.covers x
  refine ⟨c.e.source, ?_, c.e.open_source, hc⟩
  intro y hy
  have e : y = x := c.e.injOn hy hc (Subsingleton.elim _ _)
  exact e.symm ▸ hx

variable {P : Type} {S : SimplexOrientationSystem} {F : FloerOrientationLines P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {Λ : Type}
  {obj : P → X × Λ} {B : MorseBoundaryMaps J f obj} {τ : CoherentTrivialization F}

/-- An isolated point with its sliced operator and determinant comparison.
The underlying spaces may vary with the trajectory. -/
structure PointSlice (S : SimplexOrientationSystem) (F : FloerOrientationLines P) (q p : P) where
  W : Type
  Y : Type
  [wn : NormedAddCommGroup W]
  [ws : NormedSpace ℝ W]
  [yn : NormedAddCommGroup Y]
  [ys : NormedSpace ℝ Y]
  D : W →L[ℝ] Y
  slice : RigidSlice S F D q p
  [fd : FiniteDimensional ℝ (EL.determinantModel D)]
  rank : Module.finrank ℝ (EL.determinantModel D) = 1

attribute [local instance] PointSlice.wn PointSlice.ws PointSlice.yn PointSlice.ys PointSlice.fd

def PointSlice.coord {q p : P} (R : PointSlice S F q p) :
    totalLine S F 0 q p ≃ₗ[ℤ] ℤ := R.slice.evaluation R.rank

def vertexIndex (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (f : X → ℝ)
    (obj : P → X × Λ) (p : P) : ℤ := morseIndex E f (obj p).1

/-- The finite ordinary critical set is used at a fixed lift.
Regularity and pointwise determinant identifications are inputs, with
no requirement of discreteness in higher dimensions. -/
structure VertexGeometry (O : CoherentMorseOrientation S F J f obj B τ) where
  critical : P ≃ ↥(criticalLocus E f)
  base_eq : ∀ p, (obj p).1 = (critical p).val
  sameLift : ∀ p q, (obj p).2 = (obj q).2
  flow : GradientFlow J f
  smale : IsMorseSmale flow
  regular : ∀ q p, vertexIndex E f obj q - vertexIndex E f obj p = 1 →
    WehrheimStatement J f 0 Λ flow (obj q) (obj p)
  slice : ∀ q p, vertexIndex E f obj q - vertexIndex E f obj p = 1 →
    MorseSpace J f 0 Λ (obj q) (obj p) → PointSlice S F q p

namespace VertexGeometry
variable {O : CoherentMorseOrientation S F J f obj B τ} (G : VertexGeometry O)

include G in
theorem zero_dim (q p : P) (h : vertexIndex E f obj q - vertexIndex E f obj p = 1) :
    CompactSpace (MorseSpace J f 0 Λ (obj q) (obj p)) ∧
      DiscreteTopology (MorseSpace J f 0 Λ (obj q) (obj p)) := by
  have hw := G.regular q p h G.smale
  have hd : trajectoryDimension E f 0 (obj q).1 (obj p).1 = 0 := by
    unfold vertexIndex at h
    simp only [trajectoryDimension, Nat.cast_zero, add_zero, h, sub_self]
  obtain ⟨hc, _, _, A, _⟩ := hw
  rw [hd, show (0 : ℤ).toNat = 0 from rfl] at A
  exact ⟨hc, discrete_of_corner_zero A⟩

def data : RigidTrajectoryData P (vertexIndex E f obj) where
  space p q _ := MorseSpace J f 0 Λ (obj q) (obj p)
  instTop p q _ := inferInstanceAs (TopologicalSpace (MorseSpace J f 0 Λ (obj q) (obj p)))
  instCompact p q h := (G.zero_dim q p h).1
  instDiscrete p q h := (G.zero_dim q p h).2
  sign p q h u := O.sign q p u (G.slice q p h u).coord
  sign_generator p q h u := O.sign_generator q p u (G.slice q p h u).coord

end VertexGeometry
end ImplicitAtlas.Full.MC
end
