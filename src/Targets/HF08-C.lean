import ImplicitAtlas.Specs.Full.HF.MFNovikovCalculation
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
section MF
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
  {H : Type} [Group H] (E : FA.EquivariantFlowCategoryDiagram Z P H)
  (A : FA.EquivariantCornerAtlas E)
  (orient : FA.CornerAtlas.EquivariantCoherentOrientation E A)
  (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ))
example (h : HF08MFResolutionStatement E A orient Γ G)
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hG : ∀ k (x : FA.NovikovRing ℚ Γ), x ∈ G.piece k ↔ x.val ∈ FA.novikovPiece ℚ Γ.gr Γ.a k) : ∃ (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
    (π : FA.SemiMap (EQ.mfResolutionSemiBase F) Z)
    (Ht : FA.DgNerveDiagram.{0,1,0} (EQ.mfResolutionSemiBase F) (FA.NovikovRing ℚ Γ) G)
    (e : ∀ v : (EQ.mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ FA.novikovSubmodule ℚ
        (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
    (∀ {n} (ρ : (EQ.mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (FA.topStdSimplex n)) ∧
    FA.boundaryLifting π ∧ FA.hornLifting π ∧
    (∀ v, EQ.IsMFNovikovCarrier E (v.toSemiMap.app 0 (FA.topStdSimplex 0)) (Ht.obj v) (e v)) ∧
    EQ.IsMFResolutionDiagram Ht e := h hΓ hG
end MF

end ImplicitAtlas.Full.HF
end
