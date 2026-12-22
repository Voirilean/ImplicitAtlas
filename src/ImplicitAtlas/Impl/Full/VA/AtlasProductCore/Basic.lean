import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore

/-!
# Elementary lemmas on product implicit atlases (card VA08A)

Direct consequences of the definitions of `productLabels`, `productIndex`, `productSupport`,
`productBoundary` and of the product group actions (Pardon, *The implicit atlas theorem*,
Def. 6.3.1).  Everything here is `rfl`, `simp` or a case split.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.VA

/-! ### Product labels -/

section Labels

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

theorem productLabels_Γ_inl (L₁ : GA.Labels ι) (L₂ : GA.Labels κ) (a : ι) :
    (productLabels L₁ L₂).Γ (Sum.inl a) = L₁.Γ a := rfl

theorem productLabels_Γ_inr (L₁ : GA.Labels ι) (L₂ : GA.Labels κ) (b : κ) :
    (productLabels L₁ L₂).Γ (Sum.inr b) = L₂.Γ b := rfl

theorem productLabels_E_inl (L₁ : GA.Labels ι) (L₂ : GA.Labels κ) (a : ι) :
    (productLabels L₁ L₂).E (Sum.inl a) = L₁.E a := rfl

theorem productLabels_E_inr (L₁ : GA.Labels ι) (L₂ : GA.Labels κ) (b : κ) :
    (productLabels L₁ L₂).E (Sum.inr b) = L₂.E b := rfl

variable {R : Type} [CommRing R]

/-- The product labels satisfy `GA.UnitsAt` over `R` exactly when both factors do
(Pardon §4: `|Γ|` invertible in `R`). -/
theorem unitsAt_productLabels {L₁ : GA.Labels ι} {L₂ : GA.Labels κ} :
    GA.UnitsAt (productLabels L₁ L₂) R ↔ GA.UnitsAt L₁ R ∧ GA.UnitsAt L₂ R := by
  constructor
  · intro h
    exact ⟨fun a => h (Sum.inl a), fun b => h (Sum.inr b)⟩
  · rintro ⟨h₁, h₂⟩ x
    cases x with
    | inl a => exact h₁ a
    | inr b => exact h₂ b

end Labels

/-! ### Product index subsets -/

section Index

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

theorem mem_productIndex {I : Finset ι} {J : Finset κ} {x : ι ⊕ κ} :
    x ∈ productIndex I J ↔ (∃ a ∈ I, Sum.inl a = x) ∨ ∃ b ∈ J, Sum.inr b = x := by
  simp [productIndex]

theorem inl_mem_productIndex {I : Finset ι} {J : Finset κ} {a : ι} (ha : a ∈ I) :
    Sum.inl a ∈ productIndex I J :=
  mem_productIndex.2 (Or.inl ⟨a, ha, rfl⟩)

theorem inr_mem_productIndex {I : Finset ι} {J : Finset κ} {b : κ} (hb : b ∈ J) :
    Sum.inr b ∈ productIndex I J :=
  mem_productIndex.2 (Or.inr ⟨b, hb, rfl⟩)

theorem productIndex_union (I₁ I₂ : Finset ι) (J₁ J₂ : Finset κ) :
    productIndex (I₁ ∪ I₂) (J₁ ∪ J₂) = productIndex I₁ J₁ ∪ productIndex I₂ J₂ := by
  simp [productIndex, Finset.image_union, Finset.union_assoc, Finset.union_left_comm]

end Index

/-! ### Product supports and boundaries -/

section Support

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

@[simp] theorem mem_productSupport {K : KSet X} {L : KSet Y} {p : X × Y} :
    p ∈ (productSupport K L).val ↔ p.1 ∈ K.val ∧ p.2 ∈ L.val := Iff.rfl

theorem productSupport_prod (K : Set X) (L : Set Y) (hK : IsCompact K) (hL : IsCompact L) :
    productSupport ⟨K, hK⟩ ⟨L, hL⟩ = ⟨K ×ˢ L, hK.prod hL⟩ := rfl

theorem productSupport_univ (K : KSet X) (L : KSet Y) (hK : K.val = Set.univ)
    (hL : L.val = Set.univ) : (productSupport K L).val = Set.univ := by
  rw [productSupport_val, hK, hL, Set.univ_prod_univ]

variable {S T : Type}

theorem productBoundary_subset {B : Set S} {C : Set T} :
    productBoundary B C ⊆ (B ×ˢ Set.univ) ∪ (Set.univ ×ˢ C) := by
  rintro ⟨s, t⟩ (hs | ht)
  · exact Or.inl ⟨hs, Set.mem_univ _⟩
  · exact Or.inr ⟨Set.mem_univ _, ht⟩

theorem prod_mem_productBoundary {B : Set S} {C : Set T} {s : S} {t : T} (hs : s ∈ B)
    (ht : t ∈ C) : (s, t) ∈ productBoundary B C := Or.inl hs

end Support

end ImplicitAtlas.Full.VA
end
