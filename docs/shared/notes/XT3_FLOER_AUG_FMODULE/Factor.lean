import ImplicitAtlas.Specs.Full.FA.FModuleDef

/-! Pardon (7.3.6)–(7.3.7): composition through the boundary factorization. -/
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
  {C : Type*} [Category C] [MonoidalCategory C]
  {K M L : FlowTriple P → C}

abbrev Faces (K M : FlowTriple P → C) :=
  ∀ {T X : FlowTriple P}, FaceDatum T X → (K X ⟶ M T)

abbrev Products (K M : FlowTriple P → C) :=
  ∀ {T A B : FlowTriple P}, ProdDatum T A B → (K A ⊗ K B ⟶ M T)

def operations (f : Faces K K) (p : Products K K) : FModuleData C P where
  obj := K
  face t k h0 hn := f ⟨k, h0, hn, rfl⟩
  prod t k q hl hr := p ⟨k, q, hl, hr, rfl, rfl⟩

theorem operations_face (f : Faces K K) (p : Products K K)
    {T X : FlowTriple P} (d : FaceDatum T X) :
    (operations f p).faceMap d = f d := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
  rfl

theorem operations_prod (f : Faces K K) (p : Products K K)
    {T A B : FlowTriple P} (d : ProdDatum T A B) :
    (operations f p).prodMap d = p d := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
  rfl

/-- The four comparisons are made before applying the last boundary arrow.
This also applies to obstruction chains, where that arrow is the identity. -/
def Compositions (f : Faces K M) (p : Products K M) (u : ∀ t, M t ⟶ K t) : Prop :=
  (∀ {T T₁ T₂ A B D : FlowTriple P} (a : ProdDatum T₁ A B) (b : ProdDatum T T₁ D)
    (c : ProdDatum T₂ B D) (d : ProdDatum T A T₂),
    ((p a ≫ u T₁) ▷ K D) ≫ p b =
      (α_ (K A) (K B) (K D)).hom ≫ (K A ◁ (p c ≫ u T₂)) ≫ p d) ∧
  (∀ {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
    (c : FaceDatum X V) (d : FaceDatum Y V),
    a.k.val < b.k.val → c.k.val = b.k.val - 1 → d.k.val = a.k.val →
      f c ≫ u X ≫ f a = f d ≫ u Y ≫ f b) ∧
  (∀ {T A B A' T' : FlowTriple P} (d : ProdDatum T A B) (e : FaceDatum A A')
    (d' : ProdDatum T' A' B) (e' : FaceDatum T T'),
    e'.k.val = e.k.val → d'.k.val + 1 = d.k.val →
      ((f e ≫ u A) ▷ K B) ≫ p d = p d' ≫ u T' ≫ f e') ∧
  (∀ {T A B B' T' : FlowTriple P} (d : ProdDatum T A B) (e : FaceDatum B B')
    (d' : ProdDatum T' A B') (e' : FaceDatum T T'),
    d'.k.val = d.k.val → e'.k.val = d.k.val + e.k.val →
      (K A ◁ (f e ≫ u B)) ≫ p d = p d' ≫ u T' ≫ f e')

private theorem left {A B D E F G : C}
    (i : A ⟶ B) (j : D ⟶ E) (m : B ⟶ F) (v : F ⟶ G) :
    ((i ≫ m) ▷ D) ≫ (v ⊗ j) = (i ⊗ j) ≫ ((m ≫ v) ▷ E) := by
  rw [← tensorHom_id, ← tensorHom_id, ← tensor_comp, ← tensor_comp,
    Category.id_comp, Category.comp_id, Category.assoc]

private theorem right {A B D E F G : C}
    (i : A ⟶ B) (j : D ⟶ E) (m : E ⟶ F) (v : F ⟶ G) :
    (A ◁ (j ≫ m)) ≫ (i ⊗ v) = (i ⊗ j) ≫ (B ◁ (m ≫ v)) := by
  rw [← id_tensorHom, ← id_tensorHom, ← tensor_comp, ← tensor_comp,
    Category.id_comp, Category.comp_id, Category.assoc]

variable (f : Faces K M) (p : Products K M) (u : ∀ t, M t ⟶ K t)
  (a : ∀ t, M t ⟶ L t) (b : ∀ t, L t ⟶ K t)


def factorF : Faces L L := fun {T X} d => b X ≫ f d ≫ a T
def factorP : Products L L := fun {T X Y} d => (b X ⊗ b Y) ≫ p d ≫ a T

/-- Any factorization of the intermediate arrow inherits both operations. -/
def factor (hu : Compositions f p u) (ab : ∀ t, a t ≫ b t = u t) : FModule C P where
  toFModuleData := operations (factorF f a b) (factorP p a b)
  assoc d₁ d₂ d₃ d₄ := by
    rw [operations_prod, operations_prod, operations_prod, operations_prod]
    simp only [factorP, operations, ← Category.assoc (( _ ≫ _ ) ▷ _), ← Category.assoc (_ ◁ (_ ≫ _))]
    rw [left, right]
    simp only [Category.assoc]
    simp only [← Category.assoc (a _) (b _), ab]
    rw [← Category.assoc (α_ _ _ _).hom, ← associator_naturality, Category.assoc,
      ← Category.assoc ((_ ≫ _) ▷ _), hu.1 d₁ d₂ d₃ d₄]
    simp only [Category.assoc]
  face_face x y z w h k l := by
    rw [operations_face, operations_face, operations_face, operations_face]
    simp only [factorF, Category.assoc]
    simp only [← Category.assoc (a _) (b _), ab]
    rw [← Category.assoc (u _), ← Category.assoc (f z), hu.2.1 x y z w h k l]
    simp only [Category.assoc]
  prod_face_left d e d' e' h k := by
    rw [operations_face, operations_prod, operations_prod, operations_face]
    simp only [factorF, factorP, operations, ← Category.assoc ((_ ≫ _) ▷ _)]
    rw [left]
    simp only [Category.assoc]
    simp only [← Category.assoc (a _) (b _), ab]
    rw [← Category.assoc ((_ ≫ _) ▷ _), hu.2.2.1 d e d' e' h k]
    simp only [Category.assoc]
  prod_face_right d e d' e' h k := by
    rw [operations_face, operations_prod, operations_prod, operations_face]
    simp only [factorF, factorP, operations, ← Category.assoc (_ ◁ (_ ≫ _))]
    rw [right]
    simp only [Category.assoc]
    simp only [← Category.assoc (a _) (b _), ab]
    rw [← Category.assoc (_ ◁ (_ ≫ _)), hu.2.2.2 d e d' e' h k]
    simp only [Category.assoc]


def inner (hu : Compositions f p u) : FModule C P :=
  factor f p u u (fun _ => 𝟙 _) hu (fun _ => Category.comp_id _)

def outer (hu : Compositions f p u) : FModule C P :=
  factor f p u (fun _ => 𝟙 _) u hu (fun _ => Category.id_comp _)

theorem inner_face (hu : Compositions f p u) {T X : FlowTriple P} (d : FaceDatum T X) :
    (inner f p u hu).toFModuleData.faceMap d = f d ≫ u T := by
  simp only [inner, factor, operations_face]
  exact Category.id_comp _

theorem outer_face (hu : Compositions f p u) {T X : FlowTriple P} (d : FaceDatum T X) :
    (outer f p u hu).toFModuleData.faceMap d = u X ≫ f d := by
  simp only [outer, factor, operations_face]
  simp only [factorF, Category.comp_id]

theorem inner_prod (hu : Compositions f p u) {T A B : FlowTriple P} (d : ProdDatum T A B) :
    (inner f p u hu).toFModuleData.prodMap d = p d ≫ u T := by
  simp only [inner, factor, operations_prod]
  simp only [factorP, tensor_id, Category.id_comp]

theorem outer_prod (hu : Compositions f p u) {T A B : FlowTriple P} (d : ProdDatum T A B) :
    (outer f p u hu).toFModuleData.prodMap d = (u A ⊗ u B) ≫ p d := by
  simp only [outer, factor, operations_prod]
  simp only [factorP, Category.comp_id]

def boundary (hu : Compositions f p u) : FModule.Hom (outer f p u hu) (inner f p u hu) where
  app := u
  comm_prod t k q hl hr := by
    simp only [inner, outer, factor, operations, factorP, tensor_id, Category.id_comp,
      Category.comp_id, Category.assoc]
  comm_face t k h0 hn := by
    simp only [inner, outer, factor, operations, factorF, Category.id_comp,
      Category.comp_id, Category.assoc]
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
