import ImplicitAtlas.Specs.Full.HF.AugmentedMFResolution

/-!
# HF08-C2: regression lemmas for the augmented MF resolution statement

Simple projections out of `ImplicitAtlas.Full.HF.HF08MFResolutionStatement`: the existential
form fixed by the locked target, the trivial Kan fibration of the new resolution
(§8.7.4, p. 90) and its Novikov nerve diagram (Definition 7.7.3).  Nothing here constructs a
resolution.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

section MF

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
  {H : Type} [Group H] (E : FA.EquivariantFlowCategoryDiagram Z P H)
  (A : FA.EquivariantCornerAtlas E)
  (orient : FA.CornerAtlas.EquivariantCoherentOrientation E A)
  (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ))

/-- The statement unfolds to exactly the existential form of the locked target (regression of
the definition `HF08MFResolutionStatement` against `src/Targets/HF08-C2.lean`). -/
theorem HF08MFResolutionStatement.unpack (h : HF08MFResolutionStatement E A orient Γ G)
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hG : ∀ k (x : FA.NovikovRing ℚ Γ), x ∈ G.piece k ↔ x.val ∈ FA.novikovPiece ℚ Γ.gr Γ.a k) :
    ∃ (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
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
      EQ.IsMFResolutionDiagram Ht e :=
  h hΓ hG

/-- §8.7.4 (p. 90): the new resolution `Z̃• → Z•` is a trivial Kan fibration. -/
theorem HF08MFResolutionStatement.kanFibration (h : HF08MFResolutionStatement E A orient Γ G)
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hG : ∀ k (x : FA.NovikovRing ℚ Γ), x ∈ G.piece k ↔ x.val ∈ FA.novikovPiece ℚ Γ.gr Γ.a k) :
    ∃ (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
      (π : FA.SemiMap (EQ.mfResolutionSemiBase F) Z),
      FA.boundaryLifting π ∧ FA.hornLifting π := by
  obtain ⟨F, π, Ht, e, hproj, hb, hh, hc, hd⟩ := h hΓ hG
  exact ⟨F, π, hb, hh⟩

/-- §8.7.4 (p. 90) with Definition 7.7.3: the new resolution carries a nerve diagram over the
graded Novikov ring with Novikov carriers. -/
theorem HF08MFResolutionStatement.novikovNerve (h : HF08MFResolutionStatement E A orient Γ G)
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hG : ∀ k (x : FA.NovikovRing ℚ Γ), x ∈ G.piece k ↔ x.val ∈ FA.novikovPiece ℚ Γ.gr Γ.a k) :
    ∃ (F : EQ.MFResolutionFaceData (E := E) (A := A) («ω» := orient) (R := ℚ))
      (Ht : FA.DgNerveDiagram.{0,1,0} (EQ.mfResolutionSemiBase F) (FA.NovikovRing ℚ Γ) G)
      (e : ∀ v : (EQ.mfResolutionSemiBase F).cell 0,
        (Ht.obj v).carrier ≃ FA.novikovSubmodule ℚ
          (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
      (∀ v, EQ.IsMFNovikovCarrier E (v.toSemiMap.app 0 (FA.topStdSimplex 0)) (Ht.obj v) (e v)) ∧
      EQ.IsMFResolutionDiagram Ht e := by
  obtain ⟨F, π, Ht, e, hproj, hb, hh, hc, hd⟩ := h hΓ hG
  exact ⟨F, Ht, e, hc, hd⟩

end MF

end ImplicitAtlas.Full.HF
end
