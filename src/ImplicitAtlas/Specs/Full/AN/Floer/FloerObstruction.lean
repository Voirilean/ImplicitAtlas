import ImplicitAtlas.Specs.Full.AN.Floer.FloerSlices
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderDeformation

/-! Pardon, Def. 10.3.1(iii), C.1(v), C.1.1, C.1.4.
The coefficient spaces and the common local coordinates for the summands of (C.1.6). -/
noncomputable section
namespace ImplicitAtlas.Full.AN

/-- A finite-dimensional real representation of the permutation group on the
extra markings. The two end markings do not participate. -/
structure FloerObstruction (r : ℕ) where
  carrier : Type
  [add : AddCommGroup carrier]
  [real : Module ℝ carrier]
  [finite : FiniteDimensional ℝ carrier]
  action : Equiv.Perm (Fin r) →* (carrier ≃ₗ[ℝ] carrier)

attribute [instance] FloerObstruction.add FloerObstruction.real FloerObstruction.finite

namespace FloerObstruction
variable {ι : Type} {r : ι → ℕ} (V : ∀ β, FloerObstruction (r β))

/-- The finite direct sum in product coordinates. -/
abbrev Total := ∀ β, (V β).carrier

def projection (β : ι) : Total V →ₗ[ℝ] (V β).carrier := LinearMap.proj β

variable [Fintype ι] {W : Type} [AddCommGroup W] [Module ℝ W]

/-- Assembly works with real tensors, before the target complex projection. -/
def assemble (L : ∀ β, (V β).carrier →ₗ[ℝ] W) : Total V →ₗ[ℝ] W :=
  ∑ β, (L β).comp (projection V β)

theorem assemble_apply (L : ∀ β, (V β).carrier →ₗ[ℝ] W) (e : Total V) :
    assemble V L e = ∑ β, L β (e β) := by
  simp [assemble, LinearMap.sum_apply, projection]

end FloerObstruction

namespace FloerSlices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι] (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p)

abbrev obstructionRanks (β : ι) := (S.thickening β).r
abbrev markCount := ∑ β, S.obstructionRanks β
abbrev Obstructions := ∀ β, FloerObstruction (S.obstructionRanks β)

/-- The branch labels of the moving points are locally constant.
Use product coordinates to test smoothness on the constrained domain. -/
abbrev LambdaCoordinates :=
  (Fin T.nBubble → ℂ) × (Fin (k - 1) → ℝ) × (Fin D.dim → ℝ) × (Fin S.markCount → RiemannSphere)

def lambdaOrigin : S.LambdaCoordinates D :=
  (0, 0, 0, fun a => (S.intersection.pointOf a).2)

def movingMark (z : S.LambdaCoordinates D) (β : ι) (a : Fin (S.obstructionRanks β)) :
    T.Preimage :=
  ((S.intersection.point β a).1, z.2.2.2 (S.intersection.index ⟨β, a⟩))

theorem movingMark_origin (β : ι) (a : Fin (S.obstructionRanks β)) :
    S.movingMark D (S.lambdaOrigin D) β a = S.intersection.point β a := by
  exact congrArg (fun t : (Σ b, Fin (S.thickening b).r) =>
    ((S.intersection.point β a).1, (S.intersection.point t.1 t.2).2))
    (S.intersection.index.symm_apply_apply ⟨β, a⟩)

/-- Necessary parameter conditions. The construction uses a smaller relative
neighbourhood of the origin where the marks descend and stay distinct for each β. -/
def lambdaDomain : Set (S.LambdaCoordinates D) :=
  {z | z.2.1 ∈ Dm.breakParams ∧ z.2.2.1 ∈ D.U}

def gluing (z : S.LambdaCoordinates D) (hz : z ∈ S.lambdaDomain D) :
    GluingParams T.nBubble k := ⟨z.1, z.2.1, hz.1.1⟩

theorem lambdaOrigin_mem : S.lambdaOrigin D ∈ S.lambdaDomain D :=
  ⟨⟨fun _ => le_rfl, fun _ _ => rfl⟩, D.zero_mem⟩

end FloerSlices
end ImplicitAtlas.Full.AN
