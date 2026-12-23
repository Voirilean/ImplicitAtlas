import ImplicitAtlas.Specs.Full.WT.RepresentedPush

/-!
# Basic lemmas for `WT02` (`RepresentedPush`)

Elementary structural lemmas on `pushEquations`, `represented`, `singularImage`,
`cechOfFunctional`, and `RepresentedPushStatement`.
-/

noncomputable section
open CategoryTheory
open scoped Classical

namespace ImplicitAtlas.Full.WT

variable (P : Input) (J : Tame P.X) [CompactSpace (maps P J)] [T2Space (maps P J)]

theorem pushEquations_iff (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) (v : SourceCech P J A O →ₗ[ℚ] ℚ)
    (z : SA.SteenrodH ℚ (maps P J) (degree P)) (c : Output P) :
    pushEquations P J A O e v z c ↔
      (∀ η : Output P →ₗ[ℚ] ℚ, η c = v (pullTest P J A O e (stEval P J) η)) ∧
        SA.steenrodPush ℚ (degree P) (stEval P J) z = singularImage P c :=
  Iff.rfl

theorem represented_iff (c : Output P) :
    represented P J c ↔
      ∃ (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
        (e : GA.ChartIdentification A ℚ O) (h : GA.UnitsAt A.lab ℚ)
        (v : SourceCech P J A O →ₗ[ℚ] ℚ) (z : SA.SteenrodH ℚ (maps P J) (degree P)),
        A.boundary = ∅ ∧ atlasRealization P J A O e ∧ VA.IsVFCWith A ℚ h O e v ∧
        realizesLift P J A O e v z ∧ pushEquations P J A O e v z c :=
  Iff.rfl

theorem singularImage_spec {c : Output P}
    (h : ∃! z, SingularMatchesSteenrod P c z) :
    SingularMatchesSteenrod P c (singularImage P c) := by
  unfold singularImage
  rw [dif_pos h]
  exact h.choose_spec.1

theorem singularImage_eq_of_unique {c : Output P}
    {z : SA.SteenrodH ℚ (destination P) (degree P)}
    (h : ∃! z', SingularMatchesSteenrod P c z')
    (hz : SingularMatchesSteenrod P c z) :
    singularImage P c = z := by
  unfold singularImage
  rw [dif_pos h]
  exact (h.choose_spec.2 z hz).symm

theorem pushEquations_unique_of_singularImage_inj
    (hinj : Function.Injective (singularImage P))
    (A : ChartAtlas P J) (O : GA.OrientationSystem (maps P J) ℚ)
    (e : GA.ChartIdentification A ℚ O) (v : SourceCech P J A O →ₗ[ℚ] ℚ)
    (z : SA.SteenrodH ℚ (maps P J) (degree P)) {c₁ c₂ : Output P}
    (h₁ : pushEquations P J A O e v z c₁) (h₂ : pushEquations P J A O e v z c₂) :
    c₁ = c₂ :=
  hinj (h₁.2.symm.trans h₂.2)

end ImplicitAtlas.Full.WT
end
