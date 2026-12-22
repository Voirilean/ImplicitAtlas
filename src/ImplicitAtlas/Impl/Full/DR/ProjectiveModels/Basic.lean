import Mathlib
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels

/-!
# Basic properties of homotopy classes of chain maps

The elementary facts about `nullChain`, `Homotopic` and `KHom` of
`ImplicitAtlas.Specs.Full.DR.ProjectiveModels`: the category laws of `KHom.comp`, and the
comparison of the explicit homotopy `nullChain` with Mathlib's `Homotopy` of chain maps
(`HomologicalComplex`), so that the interface can be used with the Mathlib homotopy category.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.Full.DR

variable {R : Type} [CommRing R]

/-! ### Category laws for `KHom` -/

theorem KHom.id_comp {P Q : Cochains R} (f : KHom P Q) : KHom.comp (KHom.mk (𝟙 P)) f = f := by
  obtain ⟨f, rfl⟩ := KHom.exists_rep f
  rw [KHom.comp_mk, Category.id_comp]

theorem KHom.comp_id {P Q : Cochains R} (f : KHom P Q) : KHom.comp f (KHom.mk (𝟙 Q)) = f := by
  obtain ⟨f, rfl⟩ := KHom.exists_rep f
  rw [KHom.comp_mk, Category.comp_id]

theorem KHom.comp_assoc {P Q E F : Cochains R} (f : KHom P Q) (g : KHom Q E) (h : KHom E F) :
    KHom.comp (KHom.comp f g) h = KHom.comp f (KHom.comp g h) := by
  obtain ⟨f, rfl⟩ := KHom.exists_rep f
  obtain ⟨g, rfl⟩ := KHom.exists_rep g
  obtain ⟨h, rfl⟩ := KHom.exists_rep h
  rw [KHom.comp_mk, KHom.comp_mk, KHom.comp_mk, KHom.comp_mk, Category.assoc]

theorem homotopic_refl {P D : Cochains R} (f : P ⟶ D) : Homotopic f f :=
  (homotopySetoid P D).iseqv.refl f

theorem homotopic_symm {P D : Cochains R} {f g : P ⟶ D} (h : Homotopic f g) : Homotopic g f :=
  (homotopySetoid P D).iseqv.symm h

theorem homotopic_trans {P D : Cochains R} {f g k : P ⟶ D} (h₁ : Homotopic f g)
    (h₂ : Homotopic g k) : Homotopic f k :=
  (homotopySetoid P D).iseqv.trans h₁ h₂

theorem Homotopic.comp {P Q E : Cochains R} {f f' : P ⟶ Q} {g g' : Q ⟶ E} (hf : Homotopic f f')
    (hg : Homotopic g g') : Homotopic (f ≫ g) (f' ≫ g') :=
  KHom.mk_eq_mk.1 (by
    rw [← KHom.comp_mk, ← KHom.comp_mk, KHom.mk_eq_mk.2 hf, KHom.mk_eq_mk.2 hg])

/-! ### Comparison with Mathlib's `Homotopy` -/

/-- A chain map is null-homotopic in the sense of `nullChain` iff Mathlib has a homotopy from it
to `0`. -/
theorem nullChain_iff_nonempty_homotopy {P D : Cochains R} (f : P ⟶ D) :
    nullChain f ↔ Nonempty (Homotopy f 0) := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨{ hom := fun i j => if j + 1 = i then ModuleCat.ofHom (h i j) else 0
              zero := ?_
              comm := ?_ }⟩
    · intro i j hij
      have : ¬ (j + 1 = i) := fun h' => hij (by simpa [ComplexShape.up_Rel] using h')
      simp [this]
    · intro i
      have h1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
      have hi : i - 1 + 1 = i := sub_add_cancel i 1
      have h2 : (ComplexShape.up ℤ).Rel (i - 1) i := by
        rw [ComplexShape.up_Rel]; exact hi
      rw [dNext_eq _ h1, prevD_eq _ h2]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx := e i x
      simp [hi]
      rw [hx, add_comm]
  · rintro ⟨hom⟩
    refine ⟨fun i j => (hom.hom i j).hom, fun i x => ?_⟩
    have hc := hom.comm i
    have h1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hi : i - 1 + 1 = i := sub_add_cancel i 1
    have h2 : (ComplexShape.up ℤ).Rel (i - 1) i := by
      rw [ComplexShape.up_Rel]; exact hi
    rw [dNext_eq _ h1, prevD_eq _ h2] at hc
    have hx := congrArg (fun φ : P.X i ⟶ D.X i => φ x) hc
    simp at hx
    rw [hx, add_comm]

end ImplicitAtlas.Full.DR
end
