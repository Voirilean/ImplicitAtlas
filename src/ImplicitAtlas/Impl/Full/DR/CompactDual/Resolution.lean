import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.CompactDual.Alpha
import ImplicitAtlas.Impl.Full.DR.CompactDual.Beta
import ImplicitAtlas.Impl.Full.DR.CompactDual.Gamma

/-!
# The lift of `γ` through `β` (Pardon, proof of Lemma A.9.12, p. 135)

The comparison `β` is an isomorphism in every degree (`CompactDual.Beta`), so the lift of `γ`
is `γ ≫ β⁻¹`, it is unique up to homotopy, and `lift ≫ α` is a quasi-isomorphism as soon as
`γ` is one.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.Resolution

open ImplicitAtlas.Full

/-- Existence, homotopy uniqueness and the quasi-isomorphism property of the lift of `γ`. -/
def Statement : Prop :=
  ∀ {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : SA.DualSetup F M),
    DR.finiteLocalSheaf F →
    (∃ lam, SA.IsResolution S lam) ∧
    (∀ lam lam', SA.IsResolution S lam → SA.IsResolution S lam' → DR.Homotopic lam lam') ∧
    (∀ lam, SA.IsResolution S lam → HA.isQuasiIso (lam ≫ SA.alpha (SA.RigidCech.singleK F)))

variable {R : Type} [CommRing R]

/-- Homotopic chain maps agree on cohomology. -/
theorem homologyMap_eq_of_homotopic {P D : DR.Cochains R} {f g : P ⟶ D} (h : DR.Homotopic f g)
    (q : ℤ) : HomologicalComplex.homologyMap f q = HomologicalComplex.homologyMap g q := by
  obtain ⟨k, e⟩ := h
  have H : Homotopy f g :=
    { hom := fun i j => if j + 1 = i then ModuleCat.ofHom (k i j) else 0
      zero := fun i j hij => if_neg hij
      comm := fun i => by
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1),
          if_pos rfl, if_pos (sub_add_cancel i 1)]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have h1 : f.f i x - g.f i x =
            D.d (i - 1) i (k i (i - 1) x) + k (i + 1) i (P.d i (i + 1) x) := e i x
        show f.f i x =
          k (i + 1) i (P.d i (i + 1) x) + D.d (i - 1) i (k i (i - 1) x) + g.f i x
        rw [add_comm (k (i + 1) i (P.d i (i + 1) x)), ← h1, sub_add_cancel] }
  exact H.homologyMap_eq q

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem isIso_beta (F : HA.CompactModule R X) (hF : DR.finiteLocalSheaf F) :
    IsIso (SA.beta (SA.RigidCech.singleK F)) := by
  have h3 : HA.shKThree F := hF.1.2.2
  have hc : ∀ n, IsIso ((SA.beta (SA.RigidCech.singleK F)).f n) := fun n => by
    have hb : Function.Bijective ((SA.beta (SA.RigidCech.singleK F)).f n).hom :=
      ⟨(injective_iff_map_eq_zero _).mpr fun y hy => Beta.beta_eq_zero F h3 n y hy,
        Beta.beta_surjective F h3 n⟩
    exact (LinearEquiv.ofBijective _ hb).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The statement, given that `γ` is a quasi-isomorphism. -/
theorem of_gamma {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : SA.DualSetup F M)
    (hF : DR.finiteLocalSheaf F) (hγ : HA.isQuasiIso (SA.gamma S.B S.frames)) :
    (∃ lam, SA.IsResolution S lam) ∧
    (∀ lam lam', SA.IsResolution S lam → SA.IsResolution S lam' → DR.Homotopic lam lam') ∧
    (∀ lam, SA.IsResolution S lam → HA.isQuasiIso (lam ≫ SA.alpha (SA.RigidCech.singleK F))) := by
  have hβ := isIso_beta F hF
  set β := SA.beta (SA.RigidCech.singleK F) with hβdef
  have uniq : ∀ lam lam' : SA.complex917 S.B S.frames ⟶ SA.thickColim (SA.RigidCech.singleK F),
      DR.Homotopic (lam ≫ β) (SA.gamma S.B S.frames) →
      DR.Homotopic (lam' ≫ β) (SA.gamma S.B S.frames) → DR.Homotopic lam lam' := by
    intro lam lam' h1 h2
    have h3 : DR.Homotopic (lam ≫ β) (lam' ≫ β) :=
      (DR.homotopySetoid _ _).iseqv.trans h1 ((DR.homotopySetoid _ _).iseqv.symm h2)
    have h4 := DR.nullChain_comp_right h3 (inv β)
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Category.comp_id] at h4
    exact h4
  have ex : DR.Homotopic ((SA.gamma S.B S.frames ≫ inv β) ≫ β) (SA.gamma S.B S.frames) := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (DR.homotopySetoid _ _).iseqv.refl _
  refine ⟨⟨SA.gamma S.B S.frames ≫ inv β, ex⟩, uniq, fun lam h q => ?_⟩
  have h1 : DR.Homotopic lam (SA.gamma S.B S.frames ≫ inv β) := uniq _ _ h ex
  have h2 : DR.Homotopic (lam ≫ SA.alpha (SA.RigidCech.singleK F))
      ((SA.gamma S.B S.frames ≫ inv β) ≫ SA.alpha (SA.RigidCech.singleK F)) := by
    have := DR.nullChain_comp_right h1 (SA.alpha (SA.RigidCech.singleK F))
    rwa [Preadditive.sub_comp] at this
  have hα : HA.isQuasiIso (SA.alpha (SA.RigidCech.singleK F)) := Alpha.proved R X F hF
  have hi : IsIso (HomologicalComplex.homologyMap (inv β) q) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) q).map_isIso (inv β)
  rw [homologyMap_eq_of_homotopic h2 q, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  exact (hα q).comp ((ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (inv β) q)).comp (hγ q))

theorem proved : Statement := by
  intro R _ X _ _ _ F M S hF
  exact of_gamma S hF (Gamma.proved S hF)

end ImplicitAtlas.Full.DR.CompactDual.Resolution
end
