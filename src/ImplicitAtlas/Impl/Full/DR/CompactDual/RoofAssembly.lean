import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.DR.RelativePairing

/-!
# Pardon, Lemma A.9.12: assembling `triangleRoof` from a quasi-isomorphic roof square (CD11)

Pure homological algebra. Given two arrows `i : Y ⟶ X`, `j : B ⟶ A`, an identification
`cmp : mappingCone j ≅ Z`, and a common roof square `(V, U, k, l, r, a, b)` whose legs and
induced maps of mapping cones are quasi-isomorphisms, the homological comparison
`relativeSteenrodH i d ≅ Z.homology (-d)` is the composite of the inverse of one cone map
with the other followed by `cmp`; the compatibilities with the exact triangles are the
naturality statements of the relative Steenrod sequence.
-/

open CategoryTheory CochainComplex HomologicalComplex

noncomputable section

namespace ImplicitAtlas.Full.DR.CompactDual.RoofAssembly

open ImplicitAtlas.Full

/-- A quasi-isomorphic common roof square of the arrows `i` and `j`, together with
quasi-isomorphic induced maps of mapping cones, yields `DR.triangleRoof i j cmp`. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] (X Y A B Z : DR.Cochains R) (i : Y ⟶ X) (j : B ⟶ A)
    (cmp : mappingCone j ≅ Z),
    (∃ (V U : DR.Cochains R) (k : V ⟶ U) (l : V ⟶ Y) (r : V ⟶ B) (a : U ⟶ X) (b : U ⟶ A)
      (h : k ≫ a = l ≫ i) (g : k ≫ b = r ≫ j),
      HA.isQuasiIso l ∧ HA.isQuasiIso r ∧ HA.isQuasiIso a ∧ HA.isQuasiIso b ∧
      HA.isQuasiIso (SA.relativeConeMap R k i l a h) ∧
      HA.isQuasiIso (SA.relativeConeMap R k j r b g)) →
    DR.triangleRoof i j cmp

theorem proved : Statement := by
  intro R _ X Y A B Z i j cmp hroof
  obtain ⟨V, U, k, l, r, a, b, h, g, hl, hr, ha, hb, hki, hkj⟩ := hroof
  refine ⟨V, U, k, l, r, a, b, h, g, hl, hr, ha, hb, hki, hkj, fun d => ?_⟩
  have e₁ : IsIso (homologyMap (SA.relativeConeMap R k i l a h) (-d)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hki (-d))
  have e₂ : IsIso (homologyMap (SA.relativeConeMap R k j r b g) (-d)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hkj (-d))
  let I₁ : SA.relativeSteenrodH R k d ≅ SA.relativeSteenrodH R i d :=
    asIso (homologyMap (SA.relativeConeMap R k i l a h) (-d))
  let I₂ : SA.relativeSteenrodH R k d ≅ SA.relativeSteenrodH R j d :=
    asIso (homologyMap (SA.relativeConeMap R k j r b g) (-d))
  let I₃ : SA.relativeSteenrodH R j d ≅ Z.homology (-d) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) (-d)).mapIso cmp
  refine ⟨⟨I₁.symm ≪≫ I₂ ≪≫ I₃, ?_⟩,
    (SA.steenrodToRelative_naturality R k i l a h d).symm,
    (SA.steenrodToRelative_naturality R k j r b g d).symm,
    SA.relativeSteenrodMap_connecting R k i l a h d,
    SA.relativeSteenrodMap_connecting R k j r b g d⟩
  change I₁.hom ≫ I₁.inv ≫ I₂.hom ≫ I₃.hom = I₂.hom ≫ I₃.hom
  exact Iso.hom_inv_id_assoc I₁ _

end ImplicitAtlas.Full.DR.CompactDual.RoofAssembly

end
