import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Atlas
import ImplicitAtlas.Specs.Full.GA.Labels
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Specs.Full.VA.RelativePartial
import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Specs.Full.VA.ExteriorDualLine
import ImplicitAtlas.Specs.Full.VA.ExteriorTwistedShuffle
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex

/-!
# Product implicit atlases and the relative exterior product (Pardon §6.3)

Pardon, *The implicit atlas theorem*, Def. 6.3.1 (product implicit atlas `A₁ ⊔ A₂` on the disjoint
union `ι ⊕ κ` of the index sets, p. 50), Def. 6.3.2 (the maps (6.3.1)–(6.3.3), p. 51), and the
cell-like refinement of Def. 6.3.1 (product stratifications `S₁ × S₂` with
`∂(S₁ × S₂) := (∂S₁ × S₂) ∪ (S₁ × ∂S₂)`, orientation lines with the Koszul grading).

Everything below is a definition or a statement (`Prop`).  The elementary lemmas are proved in
`Impl/Full/VA/AtlasProductCore/`.

* The data of the product atlas and the maps of Def. 6.3.2 are pinned to the geometric ones
  (FIX_VA_EXTERIOR_PRODUCT_PINNING): the chart identifications transport all of the chart data
  (`IsProductCharts`), (6.3.2) is the twisted shuffle product on generators
  (`PartialProductFormula`), (6.3.1) is induced by it through Def. A.7.5 (`RelInducedByPartial`),
  and the comparison of the associativity statement is induced by `prodAssoc`
  (`IsAssocComparison`).
* The items left open by the draft are formalised as follows (card VA08A):
  - the group-action compatibility of the product deformation spaces (VA01 `deformAct`) is a
    conjunct of `ProductDeformStatement` (Pardon Def. 6.3.1, "the rest of the data extended in the
    obvious manner");
  - the passage from (6.3.2) to (6.3.1) through Def. A.7.5 (`HA.ezArrow`) is
    `RelativeExteriorProductInducedStatement`;
  - the associativity of (6.3.1) is `RelativeExteriorProductAssocStatement` (an associator for
    `HA.tensorCx` is imposed explicitly, as `HA.tensorCx` carries none);
  - the sheaf-level map `p₁* o_{X₁} ⊗ p₂* o_{X₂} → o_{X₁ × X₂}` is
    `RelativeExteriorProductSheafMap`, and its tautologicality on single points (Lemma 4.3.2) is
    `RelativeExteriorProduct.tautologicalOnPoints`.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.VA

open scoped TensorProduct
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)

/-! ### Boundary of a product -/

section ProductBoundary

variable {S T : Type}

/-- `∂(S₁ × S₂) := (∂S₁ × S₂) ∪ (S₁ × ∂S₂)` (Pardon Def. 6.3.1, p. 50). -/
def productBoundary (B : Set S) (C : Set T) : Set (S × T) :=
  {p : S × T | p.1 ∈ B ∨ p.2 ∈ C}

@[simp] theorem mem_productBoundary {B : Set S} {C : Set T} {p : S × T} :
    p ∈ productBoundary B C ↔ p.1 ∈ B ∨ p.2 ∈ C := Iff.rfl

end ProductBoundary

/-! ### Compact supports of a product -/

section ProductSupport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Product of compact supports, `K₁ × K₂ ⊆ X₁ × X₂` (Pardon (6.3.3)). -/
def productSupport (K : KSet X) (L : KSet Y) : KSet (X × Y) :=
  ⟨K.val ×ˢ L.val, K.property.prod L.property⟩

@[simp] theorem productSupport_val (K : KSet X) (L : KSet Y) :
    (productSupport K L).val = K.val ×ˢ L.val := rfl

theorem productSupport_mono {K L : KSet X} {K' L' : KSet Y} (h₁ : L.val ⊆ K.val)
    (h₂ : L'.val ⊆ K'.val) : (productSupport L L').val ⊆ (productSupport K K').val :=
  Set.prod_mono h₁ h₂

end ProductSupport

/-! ### The product implicit atlas (Pardon Def. 6.3.1) -/

section ProductAtlas

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}

/-- Product of the regular loci:
`(X₁ × X₂)ʳᵉᵍ_{I₁ ⊔ I₂} := (X₁)ʳᵉᵍ_{I₁} × (X₂)ʳᵉᵍ_{I₂}` (Pardon Def. 6.3.1). -/
def productRegular (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (I : Finset ι) (J : Finset κ) :
    Set (A.charts.space I × B.charts.space J) := A.charts.reg I ×ˢ B.charts.reg J

/-- The index subset `I₁ ⊔ I₂ ⊆ ι ⊕ κ` (Pardon Def. 6.3.1). -/
def productIndex (I : Finset ι) (J : Finset κ) : Finset (ι ⊕ κ) :=
  I.image Sum.inl ∪ J.image Sum.inr

@[simp] theorem productIndex_empty :
    productIndex (∅ : Finset ι) (∅ : Finset κ) = ∅ := by
  simp [productIndex]

theorem productIndex_mono {I₁ I₂ : Finset ι} {J₁ J₂ : Finset κ} (h₁ : I₁ ⊆ I₂) (h₂ : J₁ ⊆ J₂) :
    productIndex I₁ J₁ ⊆ productIndex I₂ J₂ := by
  intro x hx
  simp only [productIndex, Finset.mem_union, Finset.mem_image] at hx ⊢
  obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := hx
  · exact Or.inl ⟨a, h₁ ha, rfl⟩
  · exact Or.inr ⟨b, h₂ hb, rfl⟩

/-- Group data on the disjoint union of the index sets: `Γ_{inl a} := Γ_a`, `Γ_{inr b} := Γ'_b`
(Pardon Def. 6.3.1). -/
def productΓ (L₁ : GA.Labels ι) (L₂ : GA.Labels κ) : ι ⊕ κ → Type _
  | Sum.inl a => L₁.Γ a
  | Sum.inr b => L₂.Γ b

/-- Obstruction spaces on the disjoint union of the index sets: `E_{inl a} := E_a`,
`E_{inr b} := E'_b`. -/
def productE (L₁ : GA.Labels ι) (L₂ : GA.Labels κ) : ι ⊕ κ → Type _
  | Sum.inl a => L₁.E a
  | Sum.inr b => L₂.E b

/-- Labels of the product implicit atlas `A₁ ⊔ A₂` (Pardon Def. 6.3.1): the labels of `A₁` on the
`inl`-part and those of `A₂` on the `inr`-part. -/
def productLabels (L₁ : GA.Labels ι) (L₂ : GA.Labels κ) : GA.Labels (ι ⊕ κ) where
  Γ := productΓ L₁ L₂
  group := Sum.rec L₁.group L₂.group
  finiteGroup := Sum.rec L₁.finiteGroup L₂.finiteGroup
  E := productE L₁ L₂
  normed := Sum.rec L₁.normed L₂.normed
  normedSpace := Sum.rec L₁.normedSpace L₂.normedSpace
  finiteDimensional := Sum.rec L₁.finiteDimensional L₂.finiteDimensional
  ρ := Sum.rec L₁.ρ L₂.ρ

variable [Fintype ι] [Fintype κ]

/-- The `inl`-component of a group element `g ∈ Γ_{univ}` of an atlas whose labels are the product
labels `L₁ ⊔ L₂` (Pardon Def. 6.3.1). -/
def productGammaLeft {L₁ : GA.Labels ι} {L₂ : GA.Labels κ} {L : GA.Labels (ι ⊕ κ)}
    (hlab : L = productLabels L₁ L₂) (g : GA.Gamma L Finset.univ) : GA.Gamma L₁ Finset.univ :=
  fun i => cast (congrArg (fun L : GA.Labels (ι ⊕ κ) => L.Γ (Sum.inl i)) hlab)
    (g ⟨Sum.inl i, Finset.mem_univ _⟩)

/-- The `inr`-component of a group element `g ∈ Γ_{univ}` of an atlas whose labels are the product
labels `L₁ ⊔ L₂` (Pardon Def. 6.3.1). -/
def productGammaRight {L₁ : GA.Labels ι} {L₂ : GA.Labels κ} {L : GA.Labels (ι ⊕ κ)}
    (hlab : L = productLabels L₁ L₂) (g : GA.Gamma L Finset.univ) : GA.Gamma L₂ Finset.univ :=
  fun j => cast (congrArg (fun L : GA.Labels (ι ⊕ κ) => L.Γ (Sum.inr j)) hlab)
    (g ⟨Sum.inr j, Finset.mem_univ _⟩)

/-- Pardon Def. 6.3.1, "with the rest of the data extended in the obvious manner": the chart
homeomorphisms `(X₁ × X₂)_{I ⊔ J} ≃ (X₁)_I × (X₂)_J` identify every piece of the chart data of the
product atlas (regular loci, boundary, Kuranishi coordinates, group actions, footprint maps and
base points) with the product of the data of the factors. -/
structure IsProductCharts (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (chart : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J) : Prop where
  lab : P.lab = productLabels A.lab B.lab
  base : ∀ p : X × Y,
    chart ∅ ∅ (cast (congrArg P.charts.space (productIndex_empty (ι := ι) (κ := κ)).symm)
      (P.base p)) = (A.base p.1, B.base p.2)
  reg : ∀ I J z, z ∈ P.charts.reg (productIndex I J) ↔
    (chart I J z).1 ∈ A.charts.reg I ∧ (chart I J z).2 ∈ B.charts.reg J
  bd : ∀ I J z, z ∈ P.charts.bd (productIndex I J) ↔
    (chart I J z).1 ∈ A.charts.bd I ∨ (chart I J z).2 ∈ B.charts.bd J
  coord_left : ∀ I J z (a : ι) (ha : a ∈ I) (ha' : Sum.inl a ∈ productIndex I J),
    HEq (P.charts.coord (productIndex I J) ⟨Sum.inl a, ha'⟩ z)
      (A.charts.coord I ⟨a, ha⟩ (chart I J z).1)
  coord_right : ∀ I J z (b : κ) (hb : b ∈ J) (hb' : Sum.inr b ∈ productIndex I J),
    HEq (P.charts.coord (productIndex I J) ⟨Sum.inr b, hb'⟩ z)
      (B.charts.coord J ⟨b, hb⟩ (chart I J z).2)
  act : ∀ I J (g : GA.Gamma P.lab (productIndex I J)) (g₁ : GA.Gamma A.lab I)
      (g₂ : GA.Gamma B.lab J),
    (∀ (a : ι) (ha : a ∈ I) (ha' : Sum.inl a ∈ productIndex I J),
      HEq (g ⟨Sum.inl a, ha'⟩) (g₁ ⟨a, ha⟩)) →
    (∀ (b : κ) (hb : b ∈ J) (hb' : Sum.inr b ∈ productIndex I J),
      HEq (g ⟨Sum.inr b, hb'⟩) (g₂ ⟨b, hb⟩)) →
    ∀ z, chart I J (P.charts.act (productIndex I J) g z) =
      (A.charts.act I g₁ (chart I J z).1, B.charts.act J g₂ (chart I J z).2)
  foot : ∀ I J I' J' (y : P.charts.space (productIndex I' J'))
      (x : P.charts.space (productIndex I J)),
    GA.Foot P.transitions (productIndex I J) (productIndex I' J') y x ↔
      GA.Foot A.transitions I I' (chart I' J' y).1 (chart I J x).1 ∧
        GA.Foot B.transitions J J' (chart I' J' y).2 (chart I J x).2

/-- Pardon Def. 6.3.1 for a *given* atlas `P` on `X₁ × X₂` with index set `ι ⊕ κ` and dimension
`d + e`: `P` is the product implicit atlas `A ⊔ B` when its labels are `L₁ ⊔ L₂`, its boundary is
`∂(X₁ × X₂) = (∂X₁ × X₂) ∪ (X₁ × ∂X₂)`, and its chart data are identified with the products of the
chart data of `A` and `B` (`IsProductCharts`). -/
def ProductAtlasData (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) : Prop :=
  P.lab = productLabels A.lab B.lab ∧
  P.boundary = productBoundary A.boundary B.boundary ∧
  ∃ chart : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J,
    IsProductCharts A B P chart

theorem productIndex_injective :
    Function.Injective (fun s : Finset ι × Finset κ => productIndex s.1 s.2) := by
  intro s t h
  have hl (a : ι) : a ∈ s.1 ↔ a ∈ t.1 := by
    have := congrArg (fun u => Sum.inl a ∈ u) h
    simpa [productIndex] using this
  have hr (b : κ) : b ∈ s.2 ↔ b ∈ t.2 := by
    have := congrArg (fun u => Sum.inr b ∈ u) h
    simpa [productIndex] using this
  exact Prod.ext (Finset.ext hl) (Finset.ext hr)

theorem productIndex_strictMono :
    StrictMono (fun s : Finset ι × Finset κ => productIndex s.1 s.2) :=
  Monotone.strictMono_of_injective (fun _ _ h => productIndex_mono h.1 h.2) productIndex_injective

/-- Pardon Def. 6.3.1: the product implicit atlas `A ⊔ B` on `X × Y` (index set `ι ⊕ κ`,
dimension `d + e`). -/
def ProductAtlasStatement (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) : Prop :=
  ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ProductAtlasData A B P

/-- Identification of the deformation spaces of the product atlas (VA01 `deform`) with the products
of the deformation spaces of the factors, compatible with `supp`, `boundaryPart`, `deformMap`
(Pardon Def. 6.3.1, "the rest of the data extended in the obvious manner"; the maps (4.2.1)) and
with the group actions (VA01 `deformAct`): `Γ_{I₁ ⊔ I₂} = Γ_{I₁} × Γ_{I₂}` acts on the product of
the deformation spaces componentwise. -/
def ProductDeformStatement (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) : Prop :=
  ∃ hom : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (J₁ : Finset ι) (J₂ : Finset κ),
      ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) ≃ₜ
        ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
    (∀ I₁ I₂ J₁ J₂ (K₁ : KSet X) (K₂ : KSet Y) z,
        z ∈ supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂) ↔
          (hom I₁ I₂ J₁ J₂ z).1 ∈ supp A I₁ J₁ K₁ ∧
            (hom I₁ I₂ J₁ J₂ z).2 ∈ supp B I₂ J₂ K₂) ∧
    (∀ I₁ I₂ J₁ J₂ z,
        z ∈ boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂) ↔
          (hom I₁ I₂ J₁ J₂ z).1 ∈ boundaryPart A I₁ J₁ ∨
            (hom I₁ I₂ J₁ J₂ z).2 ∈ boundaryPart B I₂ J₂) ∧
    (∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
        (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
        (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂)
        z,
        hom I₁' I₂' J₁' J₂'
            (deformMap P (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
              (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂) z) =
          (deformMap A I₁ J₁ h₁ h₁' hj₁ (hom I₁ I₂ J₁ J₂ z).1,
            deformMap B I₂ J₂ h₂ h₂' hj₂ (hom I₁ I₂ J₁ J₂ z).2)) ∧
    ∀ (hlab : P.lab = productLabels A.lab B.lab) (g : GA.Gamma P.lab Finset.univ)
      (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))),
      hom I₁ I₂ J₁ J₂ (deformAct P (productIndex I₁ I₂) (productIndex J₁ J₂) g z) =
        (deformAct A I₁ J₁ (productGammaLeft hlab g) (hom I₁ I₂ J₁ J₂ z).1,
          deformAct B I₂ J₂ (productGammaRight hlab g) (hom I₁ I₂ J₁ J₂ z).2)

end ProductAtlas


/-! ### Cell-like refinements: product stratifications and Koszul orientation lines -/

section ProductStratification

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]

/-- Pardon Def. 6.3.1 (cell-like refinement): for a *given* stratification `σ` of `X₁ × X₂` by
`S₁ × S₂`, it is the product of `σ₁` and `σ₂` when `level (x₁, x₂) = (level x₁, level x₂)`,
`∂(S₁ × S₂) = (∂S₁ × S₂) ∪ (S₁ × ∂S₂)` and `dim (s, t) = dim s + dim t`. -/
def ProductStratificationData (σ₁ : Stratification X S₁) (σ₂ : Stratification Y S₂)
    (σ : Stratification (X × Y) (S₁ × S₂)) : Prop :=
  (∀ p, σ.level p = (σ₁.level p.1, σ₂.level p.2)) ∧
    σ.boundary = productBoundary σ₁.boundary σ₂.boundary ∧
    ∀ p, σ.dim p = σ₁.dim p.1 + σ₂.dim p.2

/-- Pardon Def. 6.3.1: `X₁ × X₂` stratified by `S₁ × S₂`. -/
def ProductStratificationStatement (σ₁ : Stratification X S₁) (σ₂ : Stratification Y S₂) : Prop :=
  ∃ σ : Stratification (X × Y) (S₁ × S₂), ProductStratificationData σ₁ σ₂ σ

variable {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ}

/-- Koszul orientation data of the product stratification (Pardon Def. 6.3.1): for a *given*
coboundary family on the lines `o_{(s,t)} := o_s ⊗ o_t`, the parity rule
`|o_{(s,t)}| = |o_s| + |o_t|` and the two axial formulas (`∂₁ ⊗ 1` along the first factor,
`(-1)^{|o_s|} ⊗ ∂₂` along the second, so that the two directions anticommute). -/
def ProductOrientationData (O₁ : StratumOrientationData S₁ dim₁)
    (O₂ : StratumOrientationData S₂ dim₂)
    (cob : ∀ ⦃p q : S₁ × S₂⦄, p ≤ q → dim₁ q.1 + dim₂ q.2 = dim₁ p.1 + dim₂ p.2 + 1 →
      ((O₁.line p.1).tensor (O₂.line p.2)).carrier ≃ₗ[ℤ]
        ((O₁.line q.1).tensor (O₂.line q.2)).carrier) : Prop :=
  (∀ ⦃p q : S₁ × S₂⦄ (h : p ≤ q) (hd : dim₁ q.1 + dim₂ q.2 = dim₁ p.1 + dim₂ p.2 + 1),
      (O₁.line q.1).parity + (O₂.line q.2).parity = (O₁.line p.1).parity + (O₂.line p.2).parity + 1) ∧
  (∀ ⦃s : S₁⦄ ⦃t : S₂⦄ ⦃s' : S₁⦄ (h : s ≤ s') (hd : dim₁ s' = dim₁ s + 1)
      (x : (O₁.line s).carrier) (y : (O₂.line t).carrier),
      cob (p := (s, t)) (q := (s', t)) (Prod.le_def.2 ⟨h, le_rfl⟩)
        (by have h' : dim₁ s' + dim₂ t = dim₁ s + dim₂ t + 1 := by { rw [hd]; ring }; exact h')
        (TensorProduct.tmul ℤ x y)
        = TensorProduct.tmul ℤ (O₁.coboundary h hd x) y) ∧
  ∀ ⦃s : S₁⦄ ⦃t t' : S₂⦄ (h : t ≤ t') (hd : dim₂ t' = dim₂ t + 1)
      (x : (O₁.line s).carrier) (y : (O₂.line t).carrier),
      cob (p := (s, t)) (q := (s, t')) (Prod.le_def.2 ⟨le_rfl, h⟩)
        (by have h' : dim₁ s + dim₂ t' = dim₁ s + dim₂ t + 1 := by { rw [hd]; ring }; exact h')
        (TensorProduct.tmul ℤ x y)
        = (if (O₁.line s).parity = 0 then (1 : ℤ) else -1) •
            TensorProduct.tmul ℤ x (O₂.coboundary h hd y)

/-- Pardon Def. 6.3.1: the orientation lines of the product stratification, with the Koszul
grading and coboundary maps `∂₁ ⊗ 1` and `(-1)^{|o_s|} ⊗ ∂₂`.  The dimension functions are
strictly monotone (as they are on the nonempty strata of a cell-like stratification, Lemma 6.1.5),
so that a codimension-one incidence of the product moves in exactly one factor. -/
def ProductOrientationStatement (O₁ : StratumOrientationData S₁ dim₁)
    (O₂ : StratumOrientationData S₂ dim₂) : Prop :=
  StrictMono dim₁ → StrictMono dim₂ → ∃ cob, ProductOrientationData O₁ O₂ cob

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ} [Fintype S₁] [Fintype S₂]

/-- Pardon Def. 6.3.1: the product of two stratified implicit atlases is the stratified implicit
atlas on `X₁ × X₂` (by `S₁ × S₂`, with index set `ι ⊕ κ`) whose underlying atlas, stratification
and orientation lines are the product ones.  As in `ProductOrientationStatement`, the dimension
functions are strictly monotone. -/
def ProductStratifiedAtlasStatement (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e) :
    Prop :=
  StrictMono SA.baseStrata.dim → StrictMono SB.baseStrata.dim →
  ∃ SP : StratifiedAtlas (X × Y) (S₁ × S₂) (ι ⊕ κ) (d + e),
    ProductAtlasData SA.atlas SB.atlas SP.atlas ∧
    ProductStratificationData SA.baseStrata SB.baseStrata SP.baseStrata ∧
    ProductOrientationStatement SA.orientData SB.orientData ∧
    ∀ p, SP.orientData.line p = (SA.orientData.line p.1).tensor (SB.orientData.line p.2)

end ProductStratification

/-! ### The geometric exterior product on the partial complexes -/

section Geometric

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  {R : Type} [CommRing R]

/-- `Φ` is the identification `E_𝒜 × E_ℬ ≃ E_{𝒜 ⊔ ℬ}` of the total obstruction spaces. -/
def IsProductObsEquiv {L₁ : GA.Labels ι} {L₂ : GA.Labels κ} {L : GA.Labels (ι ⊕ κ)}
    (Φ : (GA.E L₁ Finset.univ × GA.E L₂ Finset.univ) ≃L[ℝ] GA.E L Finset.univ) : Prop :=
  (∀ v (a : ι), HEq (Φ v ⟨Sum.inl a, Finset.mem_univ _⟩) (v.1 ⟨a, Finset.mem_univ _⟩)) ∧
    ∀ v (b : κ), HEq (Φ v ⟨Sum.inr b, Finset.mem_univ _⟩) (v.2 ⟨b, Finset.mem_univ _⟩)

/-- `ψ (z₁, z₂) = (Φ (e₁, e₂), t₁ ⊔ t₂, chart⁻¹ (x₁, x₂))` on the deformation spaces. -/
def IsProductDeformMap (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (chart : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ)
    (ψ : C(↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
      ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)))) : Prop :=
  ∀ z, (ψ z).val.1 = Φ (z.1.val.1, z.2.val.1) ∧
    (∀ a : ι, (ψ z).val.2.1 (Sum.inl a) = z.1.val.2.1 a) ∧
    (∀ b : κ, (ψ z).val.2.1 (Sum.inr b) = z.2.val.2.1 b) ∧
    chart J₁ J₂ (ψ z).val.2.2 = (z.1.val.2.2, z.2.val.2.2)

/-- (6.3.2) on invariant twisted chains is the twisted shuffle product: the lattice-path product of
the singular chains (pushed forward along the product of the deformation spaces) tensored with the
canonical product of the dual orientation lines, with the sign `(-1)^{m |y| + dim E_𝒜 · e}`, where
`m = d + dim E_𝒜`, `|y| = e + dim E_ℬ - q` is the cochain degree of the second factor and `e` is
its virtual dimension.

`(-1)^{m |y|}` is the Koszul sign of the reverse grading.  The factor `(-1)^{dim E_𝒜 · e}`, constant
in the chain degrees, moves the virtual degrees of `ℬ` past the obstruction line of `𝒜`.  It is
forced by the compatibility of the product with the rest of §4.2:

* enlargement (4.2.14): enlarging the first factor by a cochain `ε` on the obstruction space of new
  indices satisfies `(x · ε) · y = (-1)^{|ε| |y|} (x · y) · ε`;
* the pushforward `s_*` of (4.2.12): `s_* (x · y) = (-1)^{d |y|} s_* x · s_* y`, a sign which
  depends on the virtual degrees only and not on the atlases;
* degree `0`: under `x ⊗ a* ↦ (a ↦ x)` the product of virtual classes is the product of
  orientations `(f ⊠ g) (a × b) = (-1)^{dim E_𝒜 · e} f a × g b`. -/
def PartialProductFormula (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (chart : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂)) :
    Prop :=
  ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
  ∃ (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (ψ : C(↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
      ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))))
    (hψ : Set.MapsTo ψ
      (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ)
      (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ)
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ),
    IsProductObsEquiv Φ ∧ IsProductDeformMap A B P chart Φ I₁ J₁ I₂ J₂ ψ ∧
    ∀ (p q : ℕ) (x : (twistedChains A R I₁ J₁ K₁).X p) (y : (twistedChains B R I₂ J₂ K₂).X q),
      fixedVal R P.lab Finset.univ _ _ (p + q)
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
            (twistedChains P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))
            (p + q)).hom
          ((partialProduct I₁ J₁ I₂ J₂ K₁ K₂).f
            (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ))
            (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂)
              (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ))
              (d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ))
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ))
              (by have := hdim; push_cast; omega)
              ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
                  (twistedChains A R I₁ J₁ K₁) p).inv x ⊗ₜ[R]
                (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
                  (twistedChains B R I₂ J₂ K₂) q).inv y)))) =
      HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
            (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
          (GA.dimE A.lab Finset.univ : ℤ) * e) •
        TensorProduct.map ((HA.pairMap R _ _ ψ hψ).f (p + q)).hom' LinearMap.id
          (TwistedShuffle.tensorPair
            (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q)
            (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
              (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _))
            (fixedVal R A.lab Finset.univ _ _ p x) (fixedVal R B.lab Finset.univ _ _ q y))

/-- Pardon Def. 6.3.2: (6.3.1) is induced by (6.3.2) through the Eilenberg–Zilber arrow of
Def. A.7.5, the totalisation of the diagram morphism with components (6.3.2), and the reindexing
along `(I₁, I₂) ↦ I₁ ⊔ I₂`. -/
def RelInducedByPartial (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (rel : ∀ (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂) ⟶
        (virtualRel P R hP).obj (productSupport K₁ K₂))
    (partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂)) :
    Prop :=
  ∀ (K₁ : KSet X) (K₂ : KSet Y),
    ∃ (h : HA.EZCommutes (relDiagram A R hA K₁) (relDiagram B R hB K₂))
      (u : HA.DiagramHom ((relDiagram A R hA K₁).tensor (relDiagram B R hB K₂))
        (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
          productIndex_strictMono (relDiagram P R hP (productSupport K₁ K₂)))),
      (∀ (a b : Finset ι × Finset κ) (hab : a ≤ b),
        u.app a b hab = partialProduct a.1 b.1 a.2 b.2 K₁ K₂) ∧
      HA.tensorMap (eqToHom (virtualRel_obj A R hA K₁)) (eqToHom (virtualRel_obj B R hB K₂)) ≫
          rel K₁ K₂ =
        HA.ezArrow h ≫ HA.totalMap u ≫
          reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            productIndex_strictMono (relDiagram P R hP (productSupport K₁ K₂)) ≫
          eqToHom (virtualRel_obj P R hP (productSupport K₁ K₂)).symm

end Geometric

/-! ### The relative exterior product (Pardon Def. 6.3.2) -/

section ExteriorProduct

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  {R : Type} [CommRing R]

set_option maxHeartbeats 1000000 in
/-- Pardon Def. 6.3.2: the maps (6.3.1)–(6.3.3) for the product implicit atlas `P = A ⊔ B` and
their compatibilities.  The coefficient ring `R` and the unit hypotheses are those of §§4–5
(`GA.UnitsAt`). -/
structure RelativeExteriorProduct
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R) where
  /-- The identifications `(X₁ × X₂)_{I ⊔ J} ≃ (X₁)_I × (X₂)_J` of the chart spaces. -/
  chart : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J
  /-- They identify all of the chart data of `P` with the product data. -/
  isProduct : IsProductCharts A B P chart
  /-- (6.3.3): `C•vir(K₁ rel ∂; A) ⊗ C•vir(K₂ rel ∂; B) → C•vir(K₁ × K₂ rel ∂; A ⊔ B)`
  for compact `K₁ ⊆ X₁`, `K₂ ⊆ X₂` (arbitrary compact sets). -/
  rel : ∀ (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂) ⟶
      (virtualRel P R hP).obj (productSupport K₁ K₂)
  /-- The absolute analogue of (6.3.3). -/
  abs : ∀ (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorCx ((virtualAbs A R hA).obj K₁) ((virtualAbs B R hB).obj K₂) ⟶
      (virtualAbs P R hP).obj (productSupport K₁ K₂)
  /-- The boundary analogue of (6.3.3). -/
  bd : ∀ (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorCx ((virtualBd A R hA).obj K₁) ((virtualBd B R hB).obj K₂) ⟶
      (virtualBd P R hP).obj (productSupport K₁ K₂)
  /-- (6.3.3) is compatible with restriction ("compatible with restriction, thus inducing a map of
  sheaves `p₁* o_{X₁} ⊗ p₂* o_{X₂} → o_{X₁ × X₂}`"). -/
  rel_restrict : ∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
    HA.tensorMap ((virtualRel A R hA).res K₁ L₁ h₁) ((virtualRel B R hB).res K₂ L₂ h₂) ≫
        rel L₁ L₂ =
      rel K₁ K₂ ≫ (virtualRel P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
        (productSupport_mono h₁ h₂)
  abs_restrict : ∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
    HA.tensorMap ((virtualAbs A R hA).res K₁ L₁ h₁) ((virtualAbs B R hB).res K₂ L₂ h₂) ≫
        abs L₁ L₂ =
      abs K₁ K₂ ≫ (virtualAbs P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
        (productSupport_mono h₁ h₂)
  bd_restrict : ∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
    HA.tensorMap ((virtualBd A R hA).res K₁ L₁ h₁) ((virtualBd B R hB).res K₂ L₂ h₂) ≫
        bd L₁ L₂ =
      bd K₁ K₂ ≫ (virtualBd P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
        (productSupport_mono h₁ h₂)
  /-- Compatibility with the inclusion `C•vir(· rel ∂) → C•vir(·)` (VA02 `virtualIncl`). -/
  incl : ∀ (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorMap ((virtualIncl A R hA).app K₁) ((virtualIncl B R hB).app K₂) ≫ abs K₁ K₂ =
      rel K₁ K₂ ≫ (virtualIncl P R hP).app (productSupport K₁ K₂)
  /-- Compatibility with the boundary arrow `C•vir(∂·) → C•vir(· rel ∂)` (VA04 `virtualBoundaryArrow`). -/
  boundary : ∀ (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorMap ((virtualBoundaryArrow A R hA).app K₁) ((virtualBoundaryArrow B R hB).app K₂) ≫
        rel K₁ K₂ =
      bd K₁ K₂ ≫ (virtualBoundaryArrow P R hP).app (productSupport K₁ K₂)
  /-- (6.3.2): for `I₁ ⊆ J₁` and `I₂ ⊆ J₂`,
  `(X₁)_{I₁,J₁} ⊗ (X₂)_{I₂,J₂} → (X₁ × X₂)_{I₁ ⊔ I₂, J₁ ⊔ J₂}` on the partial complexes
  (VA02 `partialRel`). -/
  partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂)
  /-- (6.3.2) is compatible with the maps (4.2.1) (VA02 `relTransfer`). -/
  partialProduct_transfer : ∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
      (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
      (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂)
      (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
          ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
        partialProduct I₁' J₁' I₂' J₂' K₁ K₂ =
      partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
          (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂)
  /-- (6.3.2) is the geometric exterior product. -/
  partialProduct_formula : PartialProductFormula A B P chart partialProduct
  /-- (6.3.1) is induced by (6.3.2). -/
  rel_induced : RelInducedByPartial A B P hA hB hP rel partialProduct

/-- Pardon Def. 6.3.2: the maps (6.3.1)–(6.3.3) exist with all their compatibilities. -/
def RelativeExteriorProductStatement (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R) : Prop :=
  Nonempty (RelativeExteriorProduct A B P hA hB hP)

/-- Pardon Def. 6.3.2: "It follows using Definition A.7.5 that they [the maps (6.3.2)] induce the
desired map (6.3.1)".  The map (6.3.1) on the virtual complexes is the composite of the
Eilenberg–Zilber arrow of Def. A.7.5 (`HA.ezArrow`) with the totalisation of the diagram morphism
whose components are (6.3.2) and the reindexing along `(I₁, I₂) ↦ I₁ ⊔ I₂`. -/
def RelativeExteriorProductInducedStatement
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (T : RelativeExteriorProduct A B P hA hB hP) : Prop :=
  RelInducedByPartial A B P hA hB hP T.rel T.partialProduct

end ExteriorProduct

/-! ### Associativity of the relative exterior product -/

section ExteriorProductAssoc

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype ι] [Fintype κ] [Fintype μ] {d e f : ℤ}
  {R : Type} [CommRing R]

/-- An associator `α` for `HA.tensorCx` (which carries no associator of its own) is *canonical*
when it sends the generators `(x ⊗ₜ y) ⊗ₜ z` to `x ⊗ₜ (y ⊗ₜ z)`. -/
def tensorCxAssociator (A B C : CochainComplex (ModuleCat R) ℤ)
    (α : HA.tensorCx (HA.tensorCx A B) C ≅ HA.tensorCx A (HA.tensorCx B C)) : Prop :=
  ∀ (n i j k : ℤ) (h : i + j + k = n) (x : ↥(A.X i)) (y : ↥(B.X j)) (z : ↥(C.X k)),
    α.hom.f n (HA.tensorIn (HA.tensorCx A B) C n (i + j) k (by omega)
      (HA.tensorIn A B (i + j) i j (by omega) (TensorProduct.tmul R x y) ⊗ₜ[R] z)) =
      HA.tensorIn A (HA.tensorCx B C) n i (j + k) (by omega)
        (x ⊗ₜ[R] HA.tensorIn B C (j + k) j k (by omega) (TensorProduct.tmul R y z))

section AssocComparison

/-- `I₁, I₂, I₃ ↦ (I₁ ⊔ I₂) ⊔ I₃`. -/
def tripleLeft (s : Finset ι × Finset κ × Finset μ) : Finset ((ι ⊕ κ) ⊕ μ) :=
  productIndex (productIndex s.1 s.2.1) s.2.2

/-- `I₁, I₂, I₃ ↦ I₁ ⊔ (I₂ ⊔ I₃)`. -/
def tripleRight (s : Finset ι × Finset κ × Finset μ) : Finset (ι ⊕ (κ ⊕ μ)) :=
  productIndex s.1 (productIndex s.2.1 s.2.2)

theorem tripleLeft_strictMono : StrictMono (tripleLeft (ι := ι) (κ := κ) (μ := μ)) := by
  refine Monotone.strictMono_of_injective
    (fun a b hab => productIndex_mono (productIndex_mono hab.1 hab.2.1) hab.2.2) ?_
  intro a b hab
  have e1 := productIndex_injective (a₁ := (productIndex a.1 a.2.1, a.2.2))
    (a₂ := (productIndex b.1 b.2.1, b.2.2)) hab
  have e2 := productIndex_injective (a₁ := (a.1, a.2.1)) (a₂ := (b.1, b.2.1))
    (Prod.mk.inj e1).1
  exact Prod.ext (Prod.mk.inj e2).1 (Prod.ext (Prod.mk.inj e2).2 (Prod.mk.inj e1).2)

theorem tripleRight_strictMono : StrictMono (tripleRight (ι := ι) (κ := κ) (μ := μ)) := by
  refine Monotone.strictMono_of_injective
    (fun a b hab => productIndex_mono hab.1 (productIndex_mono hab.2.1 hab.2.2)) ?_
  intro a b hab
  have e1 := productIndex_injective (a₁ := (a.1, productIndex a.2.1 a.2.2))
    (a₂ := (b.1, productIndex b.2.1 b.2.2)) hab
  have e2 := productIndex_injective (a₁ := a.2) (a₂ := b.2) (Prod.mk.inj e1).2
  exact Prod.ext (Prod.mk.inj e1).1 e2

/-- Transport of dual orientation lines along a linear homeomorphism of obstruction spaces. -/
def dualLineMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Ψ : E ≃L[ℝ] F) (n m : ℕ) (h : n = m) :
    Module.Dual R ((HA.singularPair R ({0}ᶜ : Set E)).homology n) →ₗ[R]
      Module.Dual R ((HA.singularPair R ({0}ᶜ : Set F)).homology m) := by
  subst h
  exact (HomologicalComplex.homologyMap (HA.pairMap R ({0}ᶜ : Set F) ({0}ᶜ : Set E)
    ⟨Ψ.symm, Ψ.symm.continuous⟩
    (fun w hw h0 => hw (Ψ.symm.map_eq_zero_iff.mp h0))) n).hom'.dualMap

/-- `Ψ` is the identification `E_{𝒜 ⊔ (ℬ ⊔ 𝒞)} ≃ E_{(𝒜 ⊔ ℬ) ⊔ 𝒞}` of the total obstruction
spaces. -/
def IsAssocObsEquiv {L : GA.Labels (ι ⊕ (κ ⊕ μ))} {L' : GA.Labels ((ι ⊕ κ) ⊕ μ)}
    (Ψ : GA.E L Finset.univ ≃L[ℝ] GA.E L' Finset.univ) : Prop :=
  (∀ v (a : ι), HEq (Ψ v ⟨Sum.inl (Sum.inl a), Finset.mem_univ _⟩)
    (v ⟨Sum.inl a, Finset.mem_univ _⟩)) ∧
  (∀ v (b : κ), HEq (Ψ v ⟨Sum.inl (Sum.inr b), Finset.mem_univ _⟩)
    (v ⟨Sum.inr (Sum.inl b), Finset.mem_univ _⟩)) ∧
  ∀ v (c : μ), HEq (Ψ v ⟨Sum.inr c, Finset.mem_univ _⟩)
    (v ⟨Sum.inr (Sum.inr c), Finset.mem_univ _⟩)

variable (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
  (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
  (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
  (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
  (c₁ : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
  (c₂ : ∀ (I : Finset (ι ⊕ κ)) (J : Finset μ),
    Q.charts.space (productIndex I J) ≃ₜ P.charts.space I × C.charts.space J)
  (c₃ : ∀ (I : Finset κ) (J : Finset μ),
    S.charts.space (productIndex I J) ≃ₜ B.charts.space I × C.charts.space J)
  (c₄ : ∀ (I : Finset ι) (J : Finset (κ ⊕ μ)),
    Q'.charts.space (productIndex I J) ≃ₜ A.charts.space I × S.charts.space J)

/-- The partial component of `w`: push forward along the identification of the deformation spaces
built from the four chart identifications, and transport the dual orientation line. -/
def IsAssocPartial (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
    (a b : Finset ι × Finset κ × Finset μ)
    (g : (partialRel Q' R (tripleRight a) (tripleRight b)).obj KR ⟶
      (partialRel Q R (tripleLeft a) (tripleLeft b)).obj KL) : Prop :=
  ∃ (Ψ : GA.E Q'.lab Finset.univ ≃L[ℝ] GA.E Q.lab Finset.univ)
    (ψ : C(↥(deform Q' (tripleRight a) (tripleRight b)),
      ↥(deform Q (tripleLeft a) (tripleLeft b))))
    (hψ : Set.MapsTo ψ (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ
      (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ)
    (hdim : GA.dimE Q'.lab Finset.univ = GA.dimE Q.lab Finset.univ),
    IsAssocObsEquiv Ψ ∧
    (∀ z, (ψ z).val.1 = Ψ z.val.1 ∧
      (∀ i : ι, (ψ z).val.2.1 (Sum.inl (Sum.inl i)) = z.val.2.1 (Sum.inl i)) ∧
      (∀ j : κ, (ψ z).val.2.1 (Sum.inl (Sum.inr j)) = z.val.2.1 (Sum.inr (Sum.inl j))) ∧
      (∀ k : μ, (ψ z).val.2.1 (Sum.inr k) = z.val.2.1 (Sum.inr (Sum.inr k))) ∧
      (c₁ b.1 b.2.1 (c₂ (productIndex b.1 b.2.1) b.2.2 (ψ z).val.2.2).1).1 =
        (c₄ b.1 (productIndex b.2.1 b.2.2) z.val.2.2).1 ∧
      (c₁ b.1 b.2.1 (c₂ (productIndex b.1 b.2.1) b.2.2 (ψ z).val.2.2).1).2 =
        (c₃ b.2.1 b.2.2 (c₄ b.1 (productIndex b.2.1 b.2.2) z.val.2.2).2).1 ∧
      (c₂ (productIndex b.1 b.2.1) b.2.2 (ψ z).val.2.2).2 =
        (c₃ b.2.1 b.2.2 (c₄ b.1 (productIndex b.2.1 b.2.2) z.val.2.2).2).2) ∧
    ∀ (n : ℕ) (x : (twistedChains Q' R (tripleRight a) (tripleRight b) KR).X n),
      fixedVal R Q.lab Finset.univ _ _ n
        ((HA.regradeIso R (d + e + f + (GA.dimE Q.lab Finset.univ : ℤ))
            (twistedChains Q R (tripleLeft a) (tripleLeft b) KL) n).hom
          (((((partialRel Q R (tripleLeft a) (tripleLeft b)).obj KL).XIsoOfEq
              (show d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ) - (n : ℤ) =
                  d + e + f + (GA.dimE Q.lab Finset.univ : ℤ) - (n : ℤ) by
                have := hdim; omega)).hom
            (g.f (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ) - (n : ℤ))
              ((HA.regradeIso R (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ))
                (twistedChains Q' R (tripleRight a) (tripleRight b) KR) n).inv x))))) =
      TensorProduct.map ((HA.pairMap R _ _ ψ hψ).f n).hom'
        (dualLineMap (R := R) Ψ _ _ hdim)
        (fixedVal R Q'.lab Finset.univ _ _ n x)

/-- `w` is the map of virtual cochain complexes induced by the isomorphism of atlases built from
`prodAssoc` and the reassociation of the index sets. -/
def IsAssocComparison (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R)
    (w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
      Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
        (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL)) : Prop :=
  ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
    (h : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val),
    ∃ v : HA.DiagramHom
        (comapDiagram (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
          (relDiagram Q' R hQ' KR))
        (comapDiagram (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
          (relDiagram Q R hQ KL)),
      (∀ (a b : Finset ι × Finset κ × Finset μ) (hab : a ≤ b),
        IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ KL KR a b (v.app a b hab)) ∧
      reindexTotal (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
          (relDiagram Q' R hQ' KR) ≫ eqToHom (virtualRel_obj Q' R hQ' KR).symm ≫ w KL KR h =
        HA.totalMap v ≫
          reindexTotal (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
            (relDiagram Q R hQ KL) ≫ eqToHom (virtualRel_obj Q R hQ KL).symm

end AssocComparison

/-- Pardon Def. 6.3.2: the map (6.3.1) "is associative".  For `P = A ⊔ B`, `S = B ⊔ C`,
`Q = P ⊔ C` on `(X₁ × X₂) × Z` and `Q' = A ⊔ S` on `X₁ × (Y × Z)`, with `w` the identification of
the virtual complexes under `(x₁, x₂, z) ↦ (x₁, (x₂, z))` on compact sets: the two composites
`(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` agree through a canonical associator.  The comparison `w` is the map
induced by the isomorphism of atlases over `prodAssoc` (`IsAssocComparison`). -/
def RelativeExteriorProductAssocStatement
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
    (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
    (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hC : GA.UnitsAt C.lab R)
    (hP : GA.UnitsAt P.lab R) (hS : GA.UnitsAt S.lab R)
    (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R)
    (T₁ : RelativeExteriorProduct A B P hA hB hP) (T₂ : RelativeExteriorProduct P C Q hP hC hQ)
    (T₃ : RelativeExteriorProduct B C S hB hC hS) (T₄ : RelativeExteriorProduct A S Q' hA hS hQ')
    (w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
      Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
        (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL)) : Prop :=
  IsAssocComparison A B C P S Q Q' T₁.chart T₂.chart T₃.chart T₄.chart hQ hQ' w ∧
  ∀ (K₁ : KSet X) (K₂ : KSet Y) (K₃ : KSet Z)
    (h : Homeomorph.prodAssoc X Y Z '' ((K₁.val ×ˢ K₂.val) ×ˢ K₃.val) =
      K₁.val ×ˢ (K₂.val ×ˢ K₃.val)),
    ∃ α : HA.tensorCx (HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂))
        ((virtualRel C R hC).obj K₃) ≅
      HA.tensorCx ((virtualRel A R hA).obj K₁)
        (HA.tensorCx ((virtualRel B R hB).obj K₂) ((virtualRel C R hC).obj K₃)),
      tensorCxAssociator _ _ _ α ∧
      HA.tensorMap (T₁.rel K₁ K₂) (𝟙 ((virtualRel C R hC).obj K₃)) ≫
          T₂.rel (productSupport K₁ K₂) K₃ =
        α.hom ≫ HA.tensorMap (𝟙 ((virtualRel A R hA).obj K₁)) (T₃.rel K₂ K₃) ≫
          T₄.rel K₁ (productSupport K₂ K₃) ≫
          w (productSupport (productSupport K₁ K₂) K₃) (productSupport K₁ (productSupport K₂ K₃)) h

end ExteriorProductAssoc

/-! ### The relative exterior product as a map of sheaves (Pardon (6.3.3)) -/

section ExteriorProductSheaf

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  {R : Type} [CommRing R]

/-- The external tensor product of two K-complexes `F₁` on `X₁` and `F₂` on `X₂`: a K-complex on
`X₁ × X₂` together with identifications of its values on products of compact sets with `HA.tensorCx`
(Pardon (6.3.3), sheaf level). -/
structure ExtTensorKComplex (F₁ : HA.KComplex R X) (F₂ : HA.KComplex R Y) : Type 1 where
  /-- The external product K-complex on `X₁ × X₂`. -/
  obj : HA.KComplex R (X × Y)
  /-- On a product of compact sets, the external product is the tensor product of complexes. -/
  iso : ∀ (K₁ : KSet X) (K₂ : KSet Y),
    obj.obj (productSupport K₁ K₂) ≅ HA.tensorCx (F₁.obj K₁) (F₂.obj K₂)
  /-- The identifications are compatible with restriction. -/
  iso_naturality : ∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
    obj.res (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂) ≫
        (iso L₁ L₂).hom =
      (iso K₁ K₂).hom ≫ HA.tensorMap (F₁.res K₁ L₁ h₁) (F₂.res K₂ L₂ h₂)

/-- Pardon (6.3.3): "compatible with restriction, thus inducing a map of sheaves
`p₁* o_{X₁} ⊗ p₂* o_{X₂} → o_{X₁ × X₂}`": the external tensor product of the relative virtual
complexes of `A` and `B` maps to that of `P`, and on products of compact sets the map is (6.3.1). -/
structure RelativeExteriorProductSheafMap (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
    (hP : GA.UnitsAt P.lab R) (T : RelativeExteriorProduct A B P hA hB hP) : Type 1 where
  /-- The external product `C•vir(· rel ∂; A) ⊗ C•vir(· rel ∂; B)` as a K-complex on `X₁ × X₂`. -/
  ext : ExtTensorKComplex (virtualRel A R hA) (virtualRel B R hB)
  /-- The map of sheaves `p₁* o_{X₁} ⊗ p₂* o_{X₂} → o_{X₁ × X₂}`. -/
  app : HA.KArrow ext.obj (virtualRel P R hP)
  /-- On products of compact sets the sheaf map is (6.3.1). -/
  app_prod : ∀ (K₁ : KSet X) (K₂ : KSet Y),
    app.app (productSupport K₁ K₂) = (ext.iso K₁ K₂).hom ≫ T.rel K₁ K₂

/-- Pardon (6.3.3): the relative exterior product induces a map of sheaves. -/
def RelativeExteriorProductSheafStatement (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (T : RelativeExteriorProduct A B P hA hB hP) : Prop :=
  Nonempty (RelativeExteriorProductSheafMap A B P hA hB hP T)

/-- Pardon (6.3.3): the induced map `p₁* o_{X₁} ⊗ p₂* o_{X₂} → o_{X₁ × X₂}` "is tautological by
checking locally (`K₁`, `K₂` single points) using Lemma 4.3.2".  Here `j₁`, `j₂`, `j₁₂` are the
identifications of the degree-zero virtual complexes with the orientation complexes (VA04, Prop.
4.3.3), `τ` is the Koszul product of orientation lines, and `κ` is the degree-zero Künneth class
map (the class of `z₁ ⊗ₜ z₂`). -/
def RelativeExteriorProduct.tautologicalOnPoints
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (T : RelativeExteriorProduct A B P hA hB hP)
    (O₁ : GA.OrientationSystem X R) (O₂ : GA.OrientationSystem Y R)
    (O₁₂ : GA.OrientationSystem (X × Y) R)
    (j₁ : HA.KArrow (HA.degreeZero (virtualRel A R hA)) (orientationComplex O₁ A.boundary))
    (j₂ : HA.KArrow (HA.degreeZero (virtualRel B R hB)) (orientationComplex O₂ B.boundary))
    (j₁₂ : HA.KArrow (HA.degreeZero (virtualRel P R hP)) (orientationComplex O₁₂ P.boundary))
    (τ : ∀ (x₁ : X) (x₂ : Y),
      TensorProduct R ↥((orientationSections O₁ A.boundary).obj ⟨{x₁}, isCompact_singleton⟩)
        ↥((orientationSections O₂ B.boundary).obj ⟨{x₂}, isCompact_singleton⟩) →ₗ[R]
        ↥((orientationSections O₁₂ P.boundary).obj
          (productSupport ⟨{x₁}, isCompact_singleton⟩ ⟨{x₂}, isCompact_singleton⟩)))
    (κ : ∀ (K₁ : KSet X) (K₂ : KSet Y),
      TensorProduct R ↥(((virtualRel A R hA).obj K₁).homology 0)
        ↥(((virtualRel B R hB).obj K₂).homology 0) →ₗ[R]
        ↥((HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂)).homology 0)) :
    Prop :=
  ∀ (x₁ : X) (x₂ : Y) (z₁ : ((virtualRel A R hA).obj ⟨{x₁}, isCompact_singleton⟩).homology 0)
    (z₂ : ((virtualRel B R hB).obj ⟨{x₂}, isCompact_singleton⟩).homology 0),
    zerothMap j₁₂ (productSupport ⟨{x₁}, isCompact_singleton⟩ ⟨{x₂}, isCompact_singleton⟩)
        (HomologicalComplex.homologyMap (T.rel ⟨{x₁}, isCompact_singleton⟩
          ⟨{x₂}, isCompact_singleton⟩) 0 (κ _ _ (z₁ ⊗ₜ[R] z₂))) =
      τ x₁ x₂ (zerothMap j₁ ⟨{x₁}, isCompact_singleton⟩ z₁ ⊗ₜ[R]
        zerothMap j₂ ⟨{x₂}, isCompact_singleton⟩ z₂)

end ExteriorProductSheaf

end ImplicitAtlas.Full.VA
end
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open scoped TensorProduct

noncomputable section

def Statement_DEFORM : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e),
    (∀ (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R),
      ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ∃ _ : GA.UnitsAt P.lab R, ProductAtlasData A B P) ∧
    ∀ (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (chart : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (_ : P.boundary = productBoundary A.boundary B.boundary)
      (_ : IsProductCharts A B P chart),
      ∃ Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ,
        IsProductObsEquiv Φ ∧
        ∃ hom : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (J₁ : Finset ι) (J₂ : Finset κ),
            ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂)) ≃ₜ
              ↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
          (∀ I₁ J₁ I₂ J₂, IsProductDeformMap A B P chart Φ I₁ J₁ I₂ J₂
            ⟨(hom I₁ I₂ J₁ J₂).symm, (hom I₁ I₂ J₁ J₂).symm.continuous⟩) ∧
          (∀ I₁ I₂ J₁ J₂ (K₁ : KSet X) (K₂ : KSet Y) z,
            z ∈ supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂) ↔
              (hom I₁ I₂ J₁ J₂ z).1 ∈ supp A I₁ J₁ K₁ ∧
                (hom I₁ I₂ J₁ J₂ z).2 ∈ supp B I₂ J₂ K₂) ∧
          (∀ I₁ I₂ J₁ J₂ z,
            z ∈ boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂) ↔
              (hom I₁ I₂ J₁ J₂ z).1 ∈ boundaryPart A I₁ J₁ ∨
                (hom I₁ I₂ J₁ J₂ z).2 ∈ boundaryPart B I₂ J₂) ∧
          (∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
              (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
              (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) z,
            hom I₁' I₂' J₁' J₂'
                (deformMap P (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
                  (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂) z) =
              (deformMap A I₁ J₁ h₁ h₁' hj₁ (hom I₁ I₂ J₁ J₂ z).1,
                deformMap B I₂ J₂ h₂ h₂' hj₂ (hom I₁ I₂ J₁ J₂ z).2)) ∧
          ∀ (hlab : P.lab = productLabels A.lab B.lab) (g : GA.Gamma P.lab Finset.univ)
              (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ)
              (z : ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))),
            hom I₁ I₂ J₁ J₂ (deformAct P (productIndex I₁ I₂) (productIndex J₁ J₂) g z) =
              (deformAct A I₁ J₁ (productGammaLeft hlab g) (hom I₁ I₂ J₁ J₂ z).1,
                deformAct B I₂ J₂ (productGammaRight hlab g) (hom I₁ I₂ J₁ J₂ z).2)

def Statement_PARTIAL : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (chart : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (_ : P.boundary = productBoundary A.boundary B.boundary)
      (_ : IsProductCharts A B P chart) (hP : GA.UnitsAt P.lab R),
    ∃ partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂),
      (∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
          (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
          (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
              ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
            partialProduct I₁' J₁' I₂' J₂' K₁ K₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
              (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂)) ∧
      (∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
          ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
            partialProduct I₁ J₁ I₂ J₂ L₁ L₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
              (productSupport L₁ L₂) (productSupport_mono h₁ h₂)) ∧
      PartialProductFormula A B P chart partialProduct

def Statement_INDUCED : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
      (partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (_ : ∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
          (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
          (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
              ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
            partialProduct I₁' J₁' I₂' J₂' K₁ K₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
              (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂))
      (_ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
          ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
            partialProduct I₁ J₁ I₂ J₂ L₁ L₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
              (productSupport L₁ L₂) (productSupport_mono h₁ h₂)),
    ∃ rel : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂) ⟶
          (virtualRel P R hP).obj (productSupport K₁ K₂),
      RelInducedByPartial A B P hA hB hP rel partialProduct ∧
      (∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualRel A R hA).res K₁ L₁ h₁) ((virtualRel B R hB).res K₂ L₂ h₂) ≫
            rel L₁ L₂ =
          rel K₁ K₂ ≫ (virtualRel P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂))

def Statement_BOUNDARY : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (chart : ∀ (I : Finset ι) (J : Finset κ),
        P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
      (_ : P.boundary = productBoundary A.boundary B.boundary)
      (_ : IsProductCharts A B P chart) (hP : GA.UnitsAt P.lab R)
      (partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (_ : ∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
          (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
          (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
              ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
            partialProduct I₁' J₁' I₂' J₂' K₁ K₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
              (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂))
      (_ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
          ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
            partialProduct I₁ J₁ I₂ J₂ L₁ L₂ =
          partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
            (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
              (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
      (_ : PartialProductFormula A B P chart partialProduct)
      (rel : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂) ⟶
          (virtualRel P R hP).obj (productSupport K₁ K₂))
      (_ : RelInducedByPartial A B P hA hB hP rel partialProduct)
      (_ : ∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualRel A R hA).res K₁ L₁ h₁) ((virtualRel B R hB).res K₂ L₂ h₂) ≫
            rel L₁ L₂ =
          rel K₁ K₂ ≫ (virtualRel P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂)),
    ∃ (abs : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualAbs A R hA).obj K₁) ((virtualAbs B R hB).obj K₂) ⟶
          (virtualAbs P R hP).obj (productSupport K₁ K₂))
      (bd : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualBd A R hA).obj K₁) ((virtualBd B R hB).obj K₂) ⟶
          (virtualBd P R hP).obj (productSupport K₁ K₂)),
      (∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualAbs A R hA).res K₁ L₁ h₁) ((virtualAbs B R hB).res K₂ L₂ h₂) ≫
            abs L₁ L₂ =
          abs K₁ K₂ ≫ (virtualAbs P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂)) ∧
      (∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualBd A R hA).res K₁ L₁ h₁) ((virtualBd B R hB).res K₂ L₂ h₂) ≫
            bd L₁ L₂ =
          bd K₁ K₂ ≫ (virtualBd P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂)) ∧
      (∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((virtualIncl A R hA).app K₁) ((virtualIncl B R hB).app K₂) ≫ abs K₁ K₂ =
          rel K₁ K₂ ≫ (virtualIncl P R hP).app (productSupport K₁ K₂)) ∧
      ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((virtualBoundaryArrow A R hA).app K₁)
              ((virtualBoundaryArrow B R hB).app K₂) ≫ rel K₁ K₂ =
          bd K₁ K₂ ≫ (virtualBoundaryArrow P R hP).app (productSupport K₁ K₂)

def Statement_SHEAF : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
      (T : RelativeExteriorProduct A B P hA hB hP),
    RelativeExteriorProductSheafStatement A B P hA hB hP T

def Statement_ASSOC : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
      [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (hC : GA.UnitsAt C.lab R) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
      (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
      (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
      (hP : GA.UnitsAt P.lab R) (hS : GA.UnitsAt S.lab R) (hQ : GA.UnitsAt Q.lab R)
      (hQ' : GA.UnitsAt Q'.lab R)
      (T₁ : RelativeExteriorProduct A B P hA hB hP)
      (T₂ : RelativeExteriorProduct P C Q hP hC hQ)
      (T₃ : RelativeExteriorProduct B C S hB hC hS)
      (T₄ : RelativeExteriorProduct A S Q' hA hS hQ'),
    ∃ w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
        Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
          (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL),
      RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w


set_option maxHeartbeats 2000000

/-- The six child statements build a `RelativeExteriorProduct` for every product atlas. -/
theorem exteriorProduct_of
    (hD : Statement_DEFORM) (hPa : Statement_PARTIAL) (hI : Statement_INDUCED)
    (hBd : Statement_BOUNDARY)
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
    [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
    (hdata : ProductAtlasData A B P) :
    Nonempty (RelativeExteriorProduct A B P hA hB hP) := by
  obtain ⟨_, hbd, chart, hc⟩ := hdata
  obtain ⟨pp, htr, hres, hform⟩ := hPa A B R hA hB P chart hbd hc hP
  obtain ⟨rel, hind, hrelres⟩ := hI A B R hA hB P hP pp htr hres
  obtain ⟨abs, bd, habsres, hbdres, hincl, hboundary⟩ :=
    hBd A B R hA hB P chart hbd hc hP pp htr hres hform rel hind hrelres
  exact ⟨{
    chart := chart
    isProduct := hc
    rel := rel
    abs := abs
    bd := bd
    rel_restrict := hrelres
    abs_restrict := habsres
    bd_restrict := hbdres
    incl := hincl
    boundary := hboundary
    partialProduct := pp
    partialProduct_transfer := htr
    partialProduct_formula := hform
    rel_induced := hind }⟩

/-- The parent target from the six child statements. -/
theorem assembly
    (hD : Statement_DEFORM) (hPa : Statement_PARTIAL) (hI : Statement_INDUCED)
    (hBd : Statement_BOUNDARY) (hSh : Statement_SHEAF) (hAs : Statement_ASSOC) :
    (∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    [Fintype ι] [Fintype κ] (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (R : Type) [CommRing R]
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R),
    ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ∃ hP : GA.UnitsAt P.lab R,
    ProductAtlasData A B P ∧ ProductDeformStatement A B P ∧
    ∃ T : RelativeExteriorProduct A B P hA hB hP,
    RelativeExteriorProductInducedStatement A B P hA hB hP T ∧
    RelativeExteriorProductSheafStatement A B P hA hB hP T) ∧
  (∀ {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
    [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
    (hC : GA.UnitsAt C.lab R) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
    (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
    (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f))),
    ProductAtlasData A B P → ProductAtlasData B C S → ProductAtlasData P C Q →
    ProductAtlasData A S Q' →
    ∀ (hP : GA.UnitsAt P.lab R) (hS : GA.UnitsAt S.lab R) (hQ : GA.UnitsAt Q.lab R)
    (hQ' : GA.UnitsAt Q'.lab R),
    ∃ (T₁ : RelativeExteriorProduct A B P hA hB hP)
    (T₂ : RelativeExteriorProduct P C Q hP hC hQ)
    (T₃ : RelativeExteriorProduct B C S hB hC hS)
    (T₄ : RelativeExteriorProduct A S Q' hA hS hQ')
    (w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
    Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
    (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL)),
    RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w) := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ _ _ _ ι κ _ _ d e _ _ A B R _ hA hB
    obtain ⟨hex, hsplit⟩ := hD A B
    obtain ⟨P, hP, hdata⟩ := hex R hA hB
    have hdeform : ProductDeformStatement A B P := by
      obtain ⟨_, hbd, chart, hc⟩ := hdata
      obtain ⟨_, _, hom, _, hsupp, hbdry, hmap, hact⟩ := hsplit P chart hbd hc
      exact ⟨hom, hsupp, hbdry, hmap, hact⟩
    obtain ⟨T⟩ := exteriorProduct_of hD hPa hI hBd A B R hA hB P hP hdata
    exact ⟨P, hP, hdata, hdeform, T, T.rel_induced, hSh A B R hA hB P hP T⟩
  · intro X Y Z _ _ _ _ _ _ _ _ _ ι κ μ _ _ _ _ _ _ d e f A B C R _ hA hB hC P S Q Q'
      dP dS dQ dQ' hP hS hQ hQ'
    obtain ⟨T₁⟩ := exteriorProduct_of hD hPa hI hBd A B R hA hB P hP dP
    obtain ⟨T₂⟩ := exteriorProduct_of hD hPa hI hBd P C R hP hC Q hQ dQ
    obtain ⟨T₃⟩ := exteriorProduct_of hD hPa hI hBd B C R hB hC S hS dS
    obtain ⟨T₄⟩ := exteriorProduct_of hD hPa hI hBd A S R hA hS Q' hQ' dQ'
    obtain ⟨w, hw⟩ := hAs A B C R hA hB hC P S Q Q' hP hS hQ hQ' T₁ T₂ T₃ T₄
    exact ⟨T₁, T₂, T₃, T₄, w, hw⟩

#print axioms assembly

end
