import ImplicitAtlas.Specs.Full.HF.SphereNovikovAlgebra
noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

example (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ)
    (a : sphereGroup D x →+ ℝ) (g : Multiplicative (sphereGroup D x)) :
    (HF08SphereGrading D x c a).gr g = 2 * c g.toAdd ∧
    (HF08SphereGrading D x c a).a g = a g.toAdd := ⟨rfl, rfl⟩
example (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ)
    (a : sphereGroup D x →+ ℝ) : HF08Novikov D x c a =
      FA.NovikovRing ℚ (HF08SphereGrading D x c a) := rfl
example (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ) :
    (hfSphereComm D x c a).toRing = (inferInstance : Ring (HF08Novikov D x c a)) := rfl
example (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ) :
    Nontrivial (HF08Novikov D x c a) := hfSphereNontrivial D x c a
end ImplicitAtlas.Full.HF
end
