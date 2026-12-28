/-
XT3_FLOER_AUG_ACT_PROD, part 3: the relative exterior product (6.3.1) commutes with the
transports of the atlas maps (Pardon, arXiv:1309.2370v6, Definition 6.3.2).
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Partial
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs (prod_square)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

theorem comp_heq_right {C : Type*} [Category C] {X Y Z Z' : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (g' : Y ⟶ Z') (hZ : Z = Z') (h : HEq g g') : HEq (f ≫ g) (f ≫ g') := by
  subst hZ
  cases eq_of_heq h
  rfl

section Transport

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)

theorem partialTransport_heq (I J : Finset ι) {K K' L L' : Finset κ} (hK : K = K') (hL : L = L')
    (h1 : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (h2 : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    (h3 : ∀ a, a ∈ I ↔ φ.idx a ∈ K') (h4 : ∀ a, a ∈ J ↔ φ.idx a ∈ L') :
    HEq (partialTransport φ I J K L h1 h2 R) (partialTransport φ I J K' L' h3 h4 R) := by
  subst hK hL
  rfl

end Transport

section Product

variable {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace Y₁] [CompactSpace Y₁]
  [T2Space Y₁] [TopologicalSpace Y₂] [CompactSpace Y₂] [T2Space Y₂]
  {ι κ ι' κ' : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {d e d' e' : ℤ}
  {A : GA.Atlas X₁ ι d} {B : GA.Atlas X₂ κ e} {P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)}
  {A' : GA.Atlas Y₁ ι' d'} {B' : GA.Atlas Y₂ κ' e'}
  {P' : GA.Atlas (Y₁ × Y₂) (ι' ⊕ κ') (d' + e')}

/-- (6.3.1) on the full supports, as the composite of (A.7.5) and the totalisation of (6.3.2). -/
theorem rel_full {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
    (ext : RelativeExteriorProduct A B P hA hB hP) :
    ∃ (z : HA.EZCommutes (relDiagram A R hA (fullSupport X₁)) (relDiagram B R hB (fullSupport X₂)))
      (u : HA.DiagramHom
        ((relDiagram A R hA (fullSupport X₁)).tensor (relDiagram B R hB (fullSupport X₂)))
        (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
          (relDiagram P R hP (fullSupport (X₁ × X₂))))),
      (∀ (a b : Finset ι × Finset κ) (hab : a ≤ b),
        u.app a b hab =
          ext.partialProduct a.1 b.1 a.2 b.2 (fullSupport X₁) (fullSupport X₂) ≫
            eqToHom (congrArg (partialRel P R (productIndex a.1 a.2) (productIndex b.1 b.2)).obj
              productSupport_fullSupport)) ∧
      ext.rel (fullSupport X₁) (fullSupport X₂) ≫
          eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport) =
        HA.ezArrow z ≫ HA.totalMap u ≫
          reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
            (relDiagram P R hP (fullSupport (X₁ × X₂))) := by
  obtain ⟨z, u, hu, heq⟩ := ext.rel_induced (fullSupport X₁) (fullSupport X₂)
  have key : ∀ (K : KSet (X₁ × X₂)) (hK : K = fullSupport (X₁ × X₂))
      (u : HA.DiagramHom
        ((relDiagram A R hA (fullSupport X₁)).tensor (relDiagram B R hB (fullSupport X₂)))
        (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
          (relDiagram P R hP K)))
      (r : HA.tensorCx ((virtualRel A R hA).obj (fullSupport X₁))
        ((virtualRel B R hB).obj (fullSupport X₂)) ⟶ (virtualRel P R hP).obj K)
      (_ : HA.tensorMap (eqToHom (virtualRel_obj A R hA (fullSupport X₁)))
            (eqToHom (virtualRel_obj B R hB (fullSupport X₂))) ≫ r =
          HA.ezArrow z ≫ HA.totalMap u ≫
            reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
              productIndex_strictMono (relDiagram P R hP K) ≫
            eqToHom (virtualRel_obj P R hP K).symm),
      ∃ (u0 : HA.DiagramHom
          ((relDiagram A R hA (fullSupport X₁)).tensor (relDiagram B R hB (fullSupport X₂)))
          (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
            (relDiagram P R hP (fullSupport (X₁ × X₂))))),
        (∀ (a b : Finset ι × Finset κ) (hab : a ≤ b), HEq (u0.app a b hab) (u.app a b hab)) ∧
        r ≫ eqToHom (congrArg (virtualRel P R hP).obj hK) =
          HA.ezArrow z ≫ HA.totalMap u0 ≫
            reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
              productIndex_strictMono (relDiagram P R hP (fullSupport (X₁ × X₂))) := by
    intro K hK
    subst hK
    intro u r e
    refine ⟨u, fun _ _ _ => HEq.rfl, ?_⟩
    have e' : HA.tensorMap (𝟙 _) (𝟙 _) ≫ r =
        HA.ezArrow z ≫ HA.totalMap u ≫
          reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            productIndex_strictMono (relDiagram P R hP (fullSupport (X₁ × X₂))) ≫ 𝟙 _ := e
    rw [HA.tensorMap_id, Category.id_comp, Category.comp_id] at e'
    rw [eqToHom_refl, Category.comp_id]
    exact e'
  obtain ⟨u0, hu0, hr⟩ := key _ productSupport_fullSupport u _ heq
  refine ⟨z, u0, fun a b hab => ?_, hr⟩
  refine eq_of_heq ((hu0 a b hab).trans ?_)
  rw [hu a b hab]
  exact (comp_eqToHom_heq _ _).symm

theorem rel_nat {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
    {hA' : GA.UnitsAt A'.lab R} {hB' : GA.UnitsAt B'.lab R} {hP' : GA.UnitsAt P'.lab R}
    (ext : RelativeExteriorProduct A B P hA hB hP)
    (ext' : RelativeExteriorProduct A' B' P' hA' hB' hP')
    (χ : AtlasMap P P') (φ : AtlasMap A A') (ψ : AtlasMap B B')
    (hidx : ∀ c₀, χ.idx c₀ = Sum.map φ.idx ψ.idx c₀)
    (hl : ∀ a (v : P.lab.E (Sum.inl a)) (v' : A.lab.E a), HEq v v' →
      HEq (χ.obs (Sum.inl a) v) (φ.obs a v'))
    (hr : ∀ b (v : P.lab.E (Sum.inr b)) (v' : B.lab.E b), HEq v v' →
      HEq (χ.obs (Sum.inr b) v) (ψ.obs b v'))
    (hχc : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (K₁ : Finset ι') (K₂ : Finset κ')
      (hK : ∀ a, a ∈ productIndex I₁ I₂ ↔ χ.idx a ∈ productIndex K₁ K₂)
      (h₁ : ∀ a, a ∈ I₁ ↔ φ.idx a ∈ K₁) (h₂ : ∀ b, b ∈ I₂ ↔ ψ.idx b ∈ K₂)
      (z : P.charts.space (productIndex I₁ I₂)),
      ext'.chart K₁ K₂ (χ.chart (productIndex I₁ I₂) (productIndex K₁ K₂) hK z) =
        (φ.chart I₁ K₁ h₁ (ext.chart I₁ I₂ z).1, ψ.chart I₂ K₂ h₂ (ext.chart I₁ I₂ z).2)) :
    HA.tensorMap (virtualTransport φ R hA hA') (virtualTransport ψ R hB hB') ≫
        ext'.rel (fullSupport Y₁) (fullSupport Y₂) ≫
          eqToHom (congrArg (virtualRel P' R hP').obj productSupport_fullSupport) =
      ext.rel (fullSupport X₁) (fullSupport X₂) ≫
        eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport) ≫
          virtualTransport χ R hP hP' := by
  obtain ⟨z, u, hu, e⟩ := rel_full R ext
  obtain ⟨z', u', hu', e'⟩ := rel_full R ext'
  have hσ : ∀ x : Finset ι × Finset κ, χ.intervalEmb (productIndex x.1 x.2) =
      productIndex (φ.intervalEmb x.1) (ψ.intervalEmb x.2) := by
    intro x
    ext c₁
    obtain ⟨c₀, rfl⟩ := χ.idx.surjective c₁
    rw [← χ.mem_intervalEmb]
    cases c₀ with
    | inl a => rw [hidx, Sum.map_inl, mem_productIndex_inl, mem_productIndex_inl,
        ← φ.mem_intervalEmb]
    | inr b => rw [hidx, Sum.map_inr, mem_productIndex_inr, mem_productIndex_inr,
        ← ψ.mem_intervalEmb]
  have sq := prod_square (R := R) (F₁ := relDiagram A R hA (fullSupport X₁))
    (G₁ := relDiagram B R hB (fullSupport X₂))
    (K₁ := relDiagram P R hP (fullSupport (X₁ × X₂)))
    (F₂ := relDiagram A' R hA' (fullSupport Y₁)) (G₂ := relDiagram B' R hB' (fullSupport Y₂))
    (K₂ := relDiagram P' R hP' (fullSupport (Y₁ × Y₂)))
    φ.intervalEmb φ.intervalEmb.strictMono ψ.intervalEmb ψ.intervalEmb.strictMono
    χ.intervalEmb χ.intervalEmb.strictMono
    (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
    (fun s : Finset ι' × Finset κ' => productIndex s.1 s.2) productIndex_strictMono
    (relDiagramTransport φ R hA hA') (relDiagramTransport ψ R hB hB')
    (relDiagramTransport χ R hP hP') u u' z z' hσ (by
      intro a b h
      have hI : ∀ (s : Finset ι × Finset κ), ∀ c₀, c₀ ∈ productIndex s.1 s.2 ↔
          χ.idx c₀ ∈ productIndex (φ.intervalEmb s.1) (ψ.intervalEmb s.2) := by
        intro s c₀
        rw [← hσ s]
        exact χ.mem_intervalEmb _ c₀
      have nat := pp_nat R χ φ ψ hidx hl hr hχc ext.partialProduct ext.partialProduct_formula
        ext'.partialProduct ext'.partialProduct_formula a.1 b.1 a.2 b.2 (φ.intervalEmb a.1)
        (φ.intervalEmb b.1) (ψ.intervalEmb a.2) (ψ.intervalEmb b.2) (hI a) (hI b)
        (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) (ψ.mem_intervalEmb _) (ψ.mem_intervalEmb _)
      rw [hu a b h, hu' _ _ _]
      change HEq ((ext.partialProduct a.1 b.1 a.2 b.2 (fullSupport X₁) (fullSupport X₂) ≫
          eqToHom _) ≫ partialTransport χ (productIndex a.1 a.2) (productIndex b.1 b.2)
            (χ.intervalEmb (productIndex a.1 a.2)) (χ.intervalEmb (productIndex b.1 b.2))
            (χ.mem_intervalEmb _) (χ.mem_intervalEmb _) R)
        (HA.tensorMap (partialTransport φ a.1 b.1 (φ.intervalEmb a.1) (φ.intervalEmb b.1)
            (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) R)
          (partialTransport ψ a.2 b.2 (ψ.intervalEmb a.2) (ψ.intervalEmb b.2)
            (ψ.mem_intervalEmb _) (ψ.mem_intervalEmb _) R) ≫
          ext'.partialProduct (φ.intervalEmb a.1) (φ.intervalEmb b.1) (ψ.intervalEmb a.2)
            (ψ.intervalEmb b.2) (fullSupport Y₁) (fullSupport Y₂) ≫ eqToHom _)
      rw [nat, Category.assoc]
      refine comp_heq_right _ _ _ (congrArg₂ (fun I J =>
        (partialRel P' R I J).obj (fullSupport (Y₁ × Y₂))) (hσ a) (hσ b)) ?_
      refine comp_heq_right _ _ _ (congrArg₂ (fun I J =>
        (partialRel P' R I J).obj (fullSupport (Y₁ × Y₂))) (hσ a) (hσ b)) ?_
      exact partialTransport_heq R χ _ _ (hσ a) (hσ b) _ _ _ _)
  unfold virtualTransport
  rw [reassoc_of% e, e']
  simp only [Category.assoc] at sq
  exact sq.symm

end Product

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
