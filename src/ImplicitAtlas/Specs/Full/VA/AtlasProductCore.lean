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

/-!
# Product implicit atlases and the relative exterior product (Pardon §6.3)

Pardon, *The implicit atlas theorem*, Def. 6.3.1 (product implicit atlas `A₁ ⊔ A₂` on the disjoint
union `ι ⊕ κ` of the index sets, p. 50), Def. 6.3.2 (the maps (6.3.1)–(6.3.3), p. 51), and the
cell-like refinement of Def. 6.3.1 (product stratifications `S₁ × S₂` with
`∂(S₁ × S₂) := (∂S₁ × S₂) ∪ (S₁ × ∂S₂)`, orientation lines with the Koszul grading).

Everything below is a definition or a statement (`Prop`).  The elementary lemmas are proved in
`Impl/Full/VA/AtlasProductCore/`.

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

/-- Pardon Def. 6.3.1 for a *given* atlas `P` on `X₁ × X₂` with index set `ι ⊕ κ` and dimension
`d + e`: `P` is the product implicit atlas `A ⊔ B` when its labels are `L₁ ⊔ L₂`, its boundary is
`∂(X₁ × X₂) = (∂X₁ × X₂) ∪ (X₁ × ∂X₂)`, its chart spaces are the products
`(X₁ × X₂)_{I₁ ⊔ I₂} = (X₁)_{I₁} × (X₂)_{I₂}` (through the homeomorphism `e I J`), the regular
loci are the products of the regular loci, and the base point is the pair of base points; the
remaining data (transition footprints, lifts, covering) are those of the implicit atlas `P`. -/
def ProductAtlasData (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) : Prop :=
  P.lab = productLabels A.lab B.lab ∧
  P.boundary = productBoundary A.boundary B.boundary ∧
  ∃ e : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J,
    ∀ I J,
      (∀ z, z ∈ P.charts.reg (productIndex I J) ↔
        (e I J z).1 ∈ A.charts.reg I ∧ (e I J z).2 ∈ B.charts.reg J) ∧
      ∀ p : X × Y, e ∅ ∅
          (cast (congrArg P.charts.space (productIndex_empty (ι := ι) (κ := κ)).symm) (P.base p))
        = (A.base p.1, B.base p.2)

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

/-- Pardon Def. 6.3.2: the maps (6.3.1)–(6.3.3) exist with all their compatibilities. -/
def RelativeExteriorProductStatement (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R) : Prop :=
  Nonempty (RelativeExteriorProduct A B P hA hB hP)

/-- Pardon Def. 6.3.2: "It follows using Definition A.7.5 that they [the maps (6.3.2)] induce the
desired map (6.3.1)".  The map (6.3.1) on the virtual complexes is the composite of the
Eilenberg–Zilber arrow of Def. A.7.5 (`HA.ezArrow`, from the tensor product of the totalisations
of the homotopy diagrams `relDiagram` of partial complexes to the totalisation of their tensor
diagram) with the totalisation of the diagram morphism induced by (6.3.2) and an identification.
`HA.DiagramHom` component conditions are not imposed here. -/
def RelativeExteriorProductInducedStatement
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (T : RelativeExteriorProduct A B P hA hB hP) : Prop :=
  ∀ (K₁ : KSet X) (K₂ : KSet Y),
    ∃ (h : HA.EZCommutes (relDiagram A R hA K₁) (relDiagram B R hB K₂))
      (D : HA.Diagram R (Finset ι × Finset κ))
      (u : HA.DiagramHom ((relDiagram A R hA K₁).tensor (relDiagram B R hB K₂)) D)
      (w : HA.totalDiagram D ≅ (virtualRel P R hP).obj (productSupport K₁ K₂)),
      HA.tensorMap (eqToHom (virtualRel_obj A R hA K₁)) (eqToHom (virtualRel_obj B R hB K₂)) ≫
          T.rel K₁ K₂ =
        HA.ezArrow h ≫ HA.totalMap u ≫ w.hom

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

/-- Pardon Def. 6.3.2: the map (6.3.1) "is associative".  For `P = A ⊔ B`, `S = B ⊔ C`,
`Q = P ⊔ C` on `(X₁ × X₂) × Z` and `Q' = A ⊔ S` on `X₁ × (Y × Z)`, with `w` the identification of
the virtual complexes under `(x₁, x₂, z) ↦ (x₁, (x₂, z))` on compact sets: the two composites
`(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` agree through a canonical associator. -/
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
