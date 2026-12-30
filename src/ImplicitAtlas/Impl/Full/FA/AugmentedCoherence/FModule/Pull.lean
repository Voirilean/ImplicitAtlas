import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Factor

/-! Transport the four composition laws through the comparison to a total complex. -/
noncomputable section
open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z}
  {C : Type*} [Category C] [MonoidalCategory C]
  {K M K' M' : FlowTriple P → C}

@[reassoc] theorem slideLeft {A B D E F G : C}
    {f : A ⟶ B} {g : D ⟶ E} {a : A ⟶ D} {b : B ⟶ E}
    (h : f ≫ b = a ≫ g) (c : F ⟶ G) :
    (f ▷ F) ≫ (b ⊗ c) = (a ⊗ c) ≫ (g ▷ G) := by
  rw [← tensorHom_id, ← tensorHom_id, ← tensor_comp, ← tensor_comp,
    Category.id_comp, Category.comp_id, h]

@[reassoc] theorem slideRight {A B D E F G : C}
    {f : A ⟶ B} {g : D ⟶ E} {a : A ⟶ D} {b : B ⟶ E}
    (h : f ≫ b = a ≫ g) (c : F ⟶ G) :
    (F ◁ f) ≫ (c ⊗ b) = (c ⊗ a) ≫ (G ◁ g) := by
  rw [← id_tensorHom, ← id_tensorHom, ← tensor_comp, ← tensor_comp,
    Category.id_comp, Category.comp_id, h]

theorem pullLaws (f : Faces K M) (p : Products K M) (u : ∀ t, M t ⟶ K t)
    (g : Faces K' M') (q : Products K' M') (v : ∀ t, M' t ⟶ K' t)
    (a : ∀ t, K t ⟶ K' t) (b : ∀ t, M t ⟶ M' t)
    (b' : ∀ t, M' t ⟶ M t) (hb : ∀ t, b t ≫ b' t = 𝟙 _)
    (hf : ∀ {T X : FlowTriple P} (e : FaceDatum T X), f e ≫ b T = a X ≫ g e)
    (hp : ∀ {T X Y : FlowTriple P} (d : ProdDatum T X Y), p d ≫ b T = (a X ⊗ a Y) ≫ q d)
    (hu : ∀ t, u t ≫ a t = b t ≫ v t)
    (h : Compositions g q v) : Compositions f p u := by
  have inj {X : C} (t : FlowTriple P) {x y : X ⟶ M t} (e : x ≫ b t = y ≫ b t) : x = y := by
    have hh := congrArg (· ≫ b' t) e
    simpa only [Category.assoc, hb, Category.comp_id] using hh
  have sf {T X : FlowTriple P} (e : FaceDatum T X) :
      (f e ≫ u T) ≫ a T = a X ≫ (g e ≫ v T) := by
    rw [Category.assoc, hu, ← Category.assoc, hf, Category.assoc]
  have sp {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
      (p d ≫ u T) ≫ a T = (a X ⊗ a Y) ≫ (q d ≫ v T) := by
    rw [Category.assoc, hu, ← Category.assoc, hp, Category.assoc]
  refine ⟨?_,?_,?_,?_⟩
  · intro T T₁ T₂ A B D i j k l
    apply inj T
    simp only [Category.assoc, hp]
    rw [slideLeft_assoc (sp i), slideRight_assoc (sp k), h.1 i j k l,
      ← Category.assoc (α_ (K A) (K B) (K D)).hom, ← associator_naturality, Category.assoc]
  · intro T X Y V i j k l h₁ h₂ h₃
    apply inj T
    simp only [Category.assoc, hf]
    rw [← Category.assoc (u X), ← Category.assoc (u Y), hu, hu]
    simp only [Category.assoc]
    rw [← Category.assoc (f k), ← Category.assoc (f l), hf, hf]
    simp only [Category.assoc, h.2.1 i j k l h₁ h₂ h₃]
  · intro T A B X T' d e d' e' h₁ h₂
    apply inj T
    simp only [Category.assoc, hp, hf]
    rw [slideLeft_assoc (sf e), h.2.2.1 d e d' e' h₁ h₂, ← Category.assoc (u T'), hu,
      Category.assoc (b T'), ← Category.assoc (p d'), hp, Category.assoc]
  · intro T A B X T' d e d' e' h₁ h₂
    apply inj T
    simp only [Category.assoc, hp, hf]
    rw [slideRight_assoc (sf e), h.2.2.2 d e d' e' h₁ h₂, ← Category.assoc (u T'), hu,
      Category.assoc (b T'), ← Category.assoc (p d'), hp, Category.assoc]

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
