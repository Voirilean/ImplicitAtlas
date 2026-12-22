import ImplicitAtlas.Specs.Full.HA.SheafComparison
import ImplicitAtlas.Specs.Full.HA.FilteredCompactIntersection
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent

/-!
# Sheaf operations, Pardon A.1–3

The imported modules give the underlying diagrams, adjunction, sheaf predicates,
inverse image, extension by zero and operations on local coefficients.
The assertions below are propositions about those constructions.
-/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- A.1.10, equation (A.1.8). Only the third compact sheaf condition is needed. -/
def FilteredIntersectionStatement (R X : Type) [CommRing R] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] : Prop :=
  ∀ G : CompactModule R X, shKThree G → ∀ A : FilteredCompacts X,
    IsIso (filteredComparison G A)

section Proper
variable (f : C(X,Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))

def preK (K : KSet Y) : KSet X := ⟨_, hf K⟩

/-- Proper direct image on morphisms of compact presheaves. -/
def directCompactMap {G H : CompactModule R X} (u : G.Hom H) :
    (directCompact f hf G).Hom (directCompact f hf H) where
  app K := u.app (op (preK f hf K.unop))
  naturality K L i := u.naturality (homOfLE (show preK f hf L.unop ≤ preK f hf K.unop
    from Set.preimage_mono (show L.unop.1 ⊆ K.unop.1 from leOfHom i.unop))).op

/-- A.3.2. Neighbourhoods pulled back from the target suffice. -/
def ProperNeighborhoodStatement [T2Space Y] [LocallyCompactSpace Y] : Prop :=
  ∀ (K : KSet Y) (U : Opens X), (preK f hf K).1 ⊆ U.1 →
    ∃ V : Opens Y, K.1 ⊆ V.1 ∧ f ⁻¹' V.1 ⊆ U.1

variable (F : OpenModule R X)

/-- A.3.4. Send each representative over a neighbourhood of K to its germ
over the inverse image of K. -/
def properGermCocone (K : KSet Y) :
    Cocone (openAroundDiagram (directOpen f F) K.1) where
  pt := aroundSections F (f ⁻¹' K.1)
  ι :=
    { app := fun U => aroundι F (Opens.comap f U.unop.1) (preK f hf K)
        (Set.preimage_mono U.unop.2)
      naturality := by
        intro U V i
        exact (res_aroundι F (Opens.comap f U.unop.1) (Opens.comap f V.unop.1)
          (OrderHomClass.mono (Opens.comap f) (show V.unop.1 ≤ U.unop.1 from leOfHom i.unop)) (preK f hf K)
          (Set.preimage_mono V.unop.2)).trans (Category.comp_id _).symm }

def properGermAt (K : KSet Y) :
    aroundSections (directOpen f F) K.1 ⟶ aroundSections F (preK f hf K).1 :=
  colimit.desc _ (properGermCocone f hf F K)

@[reassoc]
theorem aroundι_properGermAt (U : Opens Y) (K : KSet Y) (h : K.1 ⊆ U.1) :
    aroundι (directOpen f F) U K h ≫ properGermAt f hf F K =
      aroundι F (Opens.comap f U) (preK f hf K) (Set.preimage_mono h) :=
  colimit.ι_desc (properGermCocone f hf F K) (op ⟨U,h⟩)

def properGermComparison :
    (alphaToCompact (directOpen f F)).Hom (directCompact f hf (alphaToCompact F)) where
  app K := properGermAt f hf F K.unop
  naturality := by
    intro K L i
    change (alphaToCompact (directOpen f F)).res K.unop L.unop (leOfHom i.unop) ≫
      properGermAt f hf F L.unop = properGermAt f hf F K.unop ≫
        (alphaToCompact F).res (preK f hf K.unop) (preK f hf L.unop)
          (Set.preimage_mono (show L.unop.1 ⊆ K.unop.1 from leOfHom i.unop))
    apply around_ext (F := directOpen f F) (K := K.unop)
    intro U h
    rw [← Category.assoc, aroundι_res, aroundι_properGermAt,
      ← Category.assoc, aroundι_properGermAt, aroundι_res]

/-- A.3.4. Compatibility with the open-to-compact direction of A.1.8. -/
def ProperSheafComparisonStatement [T2Space X] [LocallyCompactSpace X]
    [T2Space Y] [LocallyCompactSpace Y] : Prop :=
  OpenSheafCondition F → IsIso (properGermComparison f hf F)
end Proper

section Preservation
variable [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  (f : C(X,Y))

/-- A.3.3. The open pushforward is defined without properness. -/
def DirectOpenStatement (F : OpenModule R X) : Prop :=
  OpenSheafCondition F → OpenSheafCondition (directOpen f F)

/-- A.3.3. Each condition separately is preserved. -/
def DirectCompactStatement (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (G : CompactModule R X) : Prop :=
  (shKOne G → shKOne (directCompact f hf G)) ∧
  (shKTwo G → shKTwo (directCompact f hf G)) ∧
  (shKThree G → shKThree (directCompact f hf G))

def DirectKStatement (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (G : KComplex R X) : Prop :=
  (emptyDescent G → emptyDescent (directK f hf G)) ∧
  (mvDescent G → mvDescent (directK f hf G)) ∧
  (compactContinuity G → compactContinuity (directK f hf G))

/-- A.3.6. An injective continuous map need not be an embedding. -/
def InverseKStatement (hi : Function.Injective f) (G : KComplex R Y) : Prop :=
  homK G → homK (inverseK f hi G)
end Preservation

/-! ### The open complex case in A.3.3 -/
abbrev OpenComplex (R X : Type) [CommRing R] [TopologicalSpace X] :=
  (Opens X)ᵒᵖ ⥤ ComplexOf R

def directOpenComplex (f : C(X,Y)) (F : OpenComplex R X) : OpenComplex R Y :=
  (show Monotone (Opens.comap f) from fun _ _ h => OrderHomClass.mono _ h).functor.op ⋙ F

namespace OpenDescent
variable {A : Type} (F : OpenComplex R X) (U : A → Opens X)

/-- For the empty tuple take the union of the family, giving the augmentation. -/
def patch {n : ℕ} (t : Fin n → A) : Opens X :=
  ⟨{x | (∃ a, x ∈ U a) ∧ ∀ j, x ∈ U (t j)}, by
    convert (isOpen_iUnion fun a => (U a).2).inter
      (isOpen_iInter_of_finite fun j => (U (t j)).2) using 1
    ext x
    simp⟩

def total (q : ℤ) := ∀ (n : ℕ) (t : Fin n → A),
  ↥((F.obj (op (patch U t))).X (q - n))

/-- Alternating face sum including restriction from the union at n = 0. -/
def faces (q : ℤ) (z : total F U q) (n : ℕ) (t : Fin (n+1) → A) :
    (F.obj (op (patch U t))).X (q - n) :=
  ∑ i : Fin (n+1), (-1 : ℤ) ^ i.val •
    (F.map (homOfLE (show patch U t ≤ patch U (t ∘ i.succAbove)
      from fun _ hx => ⟨hx.1, fun j => hx.2 (i.succAbove j)⟩)).op).f (q - n)
      (z n (t ∘ i.succAbove))

def horizontal (q : ℤ) (z : total F U q) : total F U (q+1)
  | 0, _ => 0
  | n+1, t => (eqToHom (congrArg (F.obj (op (patch U t))).X
      (show q - (n : ℤ) = q+1 - ((n+1 : ℕ) : ℤ) by omega))) (faces F U q z n t)

def differential (q : ℤ) (z : total F U q) : total F U (q+1) :=
  fun n t => horizontal F U q z n t + (-1 : ℤ) ^ n •
    (F.obj (op (patch U t))).d (q - n) (q + 1 - n) (z n t)
end OpenDescent

/-- A.2.2. Acyclicity of the augmented product totalization for every family. -/
def homOpen (F : OpenComplex R X) : Prop :=
  ∀ (A : Type) (U : A → Opens X) (q : ℤ) (z : OpenDescent.total F U (q+1)),
    (∀ n t, OpenDescent.differential F U (q+1) z n t = 0) →
    ∃ b : OpenDescent.total F U q, OpenDescent.differential F U q b = z

def DirectHomOpenStatement (f : C(X,Y)) (F : OpenComplex R X) : Prop :=
  homOpen F → homOpen (directOpenComplex f F)

end ImplicitAtlas.Full.HA
end
