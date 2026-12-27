import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc.Basic

/-!
# Associativity of the relative exterior product (Pardon Def. 6.3.2)

The comparison `w` between the virtual complexes over `prodAssoc` is the homotopy colimit of the
morphism of interval diagrams induced by the isomorphism of atlases.  Associativity of (6.3.1)
follows from associativity of the partial products (6.3.2), associativity of the
Eilenberg–Zilber arrow, and naturality of the Eilenberg–Zilber arrow and of reindexing.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Assoc

open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural reindexTotal_isIso)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced (tensorHom ezArrow_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
  (assocIso assocIso_spec tripleHom ez_assoc ezArrow_reindex reindexTotal_id reindexTotal_comp)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

section Chains

universe u w
variable {C : Type u} [Category.{w} C]

theorem chain_left {X0 X1 X2 X3 X4 Y Y3 Y4 V W1 W2 W3 W4 Z4 Z5 : C}
    {L : X0 ⟶ X3} {A1 : X0 ⟶ X1} {B1 : X1 ⟶ X2} {C1 : X2 ⟶ X3} {E : X3 ⟶ X4} {U : X4 ⟶ Y3}
    {P2 : Y3 ⟶ Y4} {E' : X2 ⟶ W1} {R1 : W1 ⟶ X4} {E'' : X1 ⟶ W2} {T : W2 ⟶ W1}
    {a : X0 ⟶ W3} {b : W3 ⟶ W4} {c : W4 ⟶ Z4} {m : Z4 ⟶ Z5} {Rβ : Z5 ⟶ W2} {T1 : Z5 ⟶ Y}
    {Rβ' : Y ⟶ W1} {R2 : Y ⟶ X4} {T2 : Y ⟶ V} {R3 : V ⟶ Y3} {R : V ⟶ Y4}
    (hs : L = A1 ≫ B1 ≫ C1) (h2 : C1 ≫ E = E' ≫ R1) (h3 : B1 ≫ E' = E'' ≫ T)
    (h4 : A1 ≫ E'' = a ≫ b ≫ c ≫ m ≫ Rβ) (h5 : Rβ ≫ T = T1 ≫ Rβ') (h6 : Rβ' ≫ R1 = R2)
    (h7 : R2 ≫ U = T2 ≫ R3) (h8 : R3 ≫ P2 = R) :
    L ≫ E ≫ U ≫ P2 = a ≫ b ≫ c ≫ m ≫ T1 ≫ T2 ≫ R := by
  rw [hs]
  simp only [Category.assoc]
  rw [reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h6,
    reassoc_of% h7, h8]

theorem chain_mid {X0 X1 X2 X3 X4 X5 X6 Y4 Y5 Z : C} {a : X0 ⟶ X1} {b : X1 ⟶ X2}
    {c : X2 ⟶ X3} {m : X3 ⟶ X4} {c1 : X4 ⟶ X5} {c2 : X5 ⟶ X6} {r : X6 ⟶ Z} {t3 : X3 ⟶ Y4}
    {t4 : Y4 ⟶ Y5} {v : Y5 ⟶ X6} (h : m ≫ c1 ≫ c2 = t3 ≫ t4 ≫ v) :
    a ≫ b ≫ c ≫ m ≫ c1 ≫ c2 ≫ r = a ≫ b ≫ c ≫ t3 ≫ t4 ≫ v ≫ r := by
  rw [reassoc_of% h]

end Chains

/-- Transport of the levelwise associativity along equalities of the components. -/
theorem level_of {R : Type} [CommRing R] {A B C AB BC D E : HA.ComplexOf R}
    {x x' : HA.tensorCx A B ⟶ AB} {y y' : HA.tensorCx AB C ⟶ D}
    {z z' : HA.tensorCx B C ⟶ BC} {q q' : HA.tensorCx A BC ⟶ E} {g : E ⟶ D}
    (α : HA.tensorCx (HA.tensorCx A B) C ≅ HA.tensorCx A (HA.tensorCx B C))
    (hx : x' = x) (hy : y' = y) (hz : z' = z) (hq : q' = q)
    (h : HA.tensorMap x (𝟙 C) ≫ y = α.hom ≫ HA.tensorMap (𝟙 A) z ≫ q ≫ g) :
    α.inv ≫ HA.tensorMap x' (𝟙 C) ≫ y' = HA.tensorMap (𝟙 A) z' ≫ q' ≫ g := by
  subst hx hy hz hq
  exact (Iso.inv_comp_eq _).mpr h

section Abstract

variable {R : Type} [CommRing R]

theorem ezC {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (F : HA.Diagram R S) (G : HA.Diagram R T) : HA.EZCommutes F G :=
  ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R S T F G

theorem strictMono_assoc (S T U : Type) [PartialOrder S] [PartialOrder T] [PartialOrder U] :
    StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) :=
  Monotone.strictMono_of_injective (fun _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩)

variable {S₁ S₂ S₃ SP SS SQ SQ' : Type}
  [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂] [Fintype S₂] [PartialOrder S₃] [Fintype S₃]
  [PartialOrder SP] [Fintype SP] [PartialOrder SS] [Fintype SS] [PartialOrder SQ] [Fintype SQ]
  [PartialOrder SQ'] [Fintype SQ']
  (F : HA.Diagram R S₁) (G : HA.Diagram R S₂) (H : HA.Diagram R S₃) (FP : HA.Diagram R SP)
  (FS : HA.Diagram R SS) (FQ : HA.Diagram R SQ) (FQ' : HA.Diagram R SQ')
  (φ₁ : S₁ × S₂ → SP) (hφ₁ : StrictMono φ₁) (φ₂ : SP × S₃ → SQ) (hφ₂ : StrictMono φ₂)
  (φ₃ : S₂ × S₃ → SS) (hφ₃ : StrictMono φ₃) (φ₄ : S₁ × SS → SQ') (hφ₄ : StrictMono φ₄)
  (u₁ : HA.DiagramHom (F.tensor G) (comapDiagram φ₁ hφ₁ FP))
  (u₂ : HA.DiagramHom (FP.tensor H) (comapDiagram φ₂ hφ₂ FQ))
  (u₃ : HA.DiagramHom (G.tensor H) (comapDiagram φ₃ hφ₃ FS))
  (u₄ : HA.DiagramHom (F.tensor FS) (comapDiagram φ₄ hφ₄ FQ'))
  (hτL : StrictMono (fun s : S₁ × S₂ × S₃ => φ₂ (φ₁ (s.1, s.2.1), s.2.2)))
  (hτR : StrictMono (fun s : S₁ × S₂ × S₃ => φ₄ (s.1, φ₃ (s.2.1, s.2.2))))
  (v : HA.DiagramHom (comapDiagram (fun s : S₁ × S₂ × S₃ => φ₄ (s.1, φ₃ (s.2.1, s.2.2))) hτR FQ')
    (comapDiagram (fun s : S₁ × S₂ × S₃ => φ₂ (φ₁ (s.1, s.2.1), s.2.2)) hτL FQ))

include hφ₁ hφ₂ in
/-- The left-hand composite of the associativity square as a single homotopy colimit map. -/
theorem left_eq :
    HA.tensorMap (HA.ezArrow (ezC F G) ≫ HA.totalMap u₁ ≫ reindexTotal φ₁ hφ₁ FP)
          (𝟙 (HA.totalDiagram H)) ≫
        HA.ezArrow (ezC FP H) ≫ HA.totalMap u₂ ≫ reindexTotal φ₂ hφ₂ FQ =
      (assocIso (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H)).hom ≫
        HA.tensorMap (𝟙 _) (HA.ezArrow (ezC G H)) ≫ HA.ezArrow (ezC F (G.tensor H)) ≫
          HA.totalMap (tripleHom F G H (strictMono_assoc S₁ S₂ S₃)) ≫
          HA.totalMap (comapHom _ (strictMono_assoc S₁ S₂ S₃)
            (tensorHom u₁ (HA.DiagramHom.id H))) ≫
          HA.totalMap (comapHom (fun s : S₁ × S₂ × S₃ => (φ₁ (s.1, s.2.1), s.2.2))
            ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃)) u₂) ≫
          reindexTotal (fun s : S₁ × S₂ × S₃ => φ₂ (φ₁ (s.1, s.2.1), s.2.2))
            (hφ₂.comp ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃))) FQ := by
  have hid : (𝟙 (HA.totalDiagram H)) =
      reindexTotal (fun s : S₃ => s) (fun _ _ h => h) H := (reindexTotal_id H _).symm
  have h2 : HA.tensorMap (reindexTotal φ₁ hφ₁ FP) (𝟙 (HA.totalDiagram H)) ≫
        HA.ezArrow (ezC FP H) =
      HA.ezArrow (ezC (comapDiagram φ₁ hφ₁ FP) H) ≫
        reindexTotal (Prod.map φ₁ (fun s : S₃ => s)) (hφ₁.prod_map strictMono_id)
          (FP.tensor H) := by
    rw [hid]
    exact ezArrow_reindex φ₁ hφ₁ (fun s : S₃ => s) (fun _ _ h => h) FP H (ezC _ _) (ezC _ _) _
  have h3 : HA.tensorMap (HA.totalMap u₁) (𝟙 (HA.totalDiagram H)) ≫
        HA.ezArrow (ezC (comapDiagram φ₁ hφ₁ FP) H) =
      HA.ezArrow (ezC (F.tensor G) H) ≫ HA.totalMap (tensorHom u₁ (HA.DiagramHom.id H)) := by
    rw [← HA.totalMap_id H]
    exact ezArrow_natural _ _ _ _
  have h4 := ez_assoc F G H (ezC F G) (ezC G H) (ezC (F.tensor G) H) (ezC F (G.tensor H))
    (strictMono_assoc S₁ S₂ S₃)
  have h5 : reindexTotal (fun s : S₁ × S₂ × S₃ => ((s.1, s.2.1), s.2.2))
          (strictMono_assoc S₁ S₂ S₃) ((F.tensor G).tensor H) ≫
        HA.totalMap (tensorHom u₁ (HA.DiagramHom.id H)) =
      HA.totalMap (comapHom _ (strictMono_assoc S₁ S₂ S₃) (tensorHom u₁ (HA.DiagramHom.id H))) ≫
        reindexTotal (fun s : S₁ × S₂ × S₃ => ((s.1, s.2.1), s.2.2))
          (strictMono_assoc S₁ S₂ S₃) ((comapDiagram φ₁ hφ₁ FP).tensor H) :=
    (reindexTotal_natural _ _ _).symm
  have h6 : reindexTotal (fun s : S₁ × S₂ × S₃ => ((s.1, s.2.1), s.2.2))
          (strictMono_assoc S₁ S₂ S₃) ((comapDiagram φ₁ hφ₁ FP).tensor H) ≫
        reindexTotal (Prod.map φ₁ (fun s : S₃ => s)) (hφ₁.prod_map strictMono_id)
          (FP.tensor H) =
      reindexTotal (fun s : S₁ × S₂ × S₃ => (φ₁ (s.1, s.2.1), s.2.2))
        ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃)) (FP.tensor H) :=
    reindexTotal_comp _ (strictMono_assoc S₁ S₂ S₃) _ (hφ₁.prod_map strictMono_id) _
  have h7 : reindexTotal (fun s : S₁ × S₂ × S₃ => (φ₁ (s.1, s.2.1), s.2.2))
          ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃)) (FP.tensor H) ≫
        HA.totalMap u₂ =
      HA.totalMap (comapHom (fun s : S₁ × S₂ × S₃ => (φ₁ (s.1, s.2.1), s.2.2))
          ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃)) u₂) ≫
        reindexTotal (fun s : S₁ × S₂ × S₃ => (φ₁ (s.1, s.2.1), s.2.2))
          ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃))
          (comapDiagram φ₂ hφ₂ FQ) :=
    (reindexTotal_natural _ _ _).symm
  have h8 : reindexTotal (fun s : S₁ × S₂ × S₃ => (φ₁ (s.1, s.2.1), s.2.2))
          ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃))
          (comapDiagram φ₂ hφ₂ FQ) ≫ reindexTotal φ₂ hφ₂ FQ =
      reindexTotal (fun s : S₁ × S₂ × S₃ => φ₂ (φ₁ (s.1, s.2.1), s.2.2))
        (hφ₂.comp ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃))) FQ :=
    reindexTotal_comp _ _ φ₂ hφ₂ FQ
  have hsplit : HA.tensorMap (HA.ezArrow (ezC F G) ≫ HA.totalMap u₁ ≫ reindexTotal φ₁ hφ₁ FP)
        (𝟙 (HA.totalDiagram H)) =
      HA.tensorMap (HA.ezArrow (ezC F G)) (𝟙 _) ≫ HA.tensorMap (HA.totalMap u₁) (𝟙 _) ≫
        HA.tensorMap (reindexTotal φ₁ hφ₁ FP) (𝟙 _) := by
    rw [← HA.tensorMap_comp, ← HA.tensorMap_comp, Category.comp_id, Category.comp_id]
  exact chain_left hsplit h2 h3 h4 h5 h6 h7 h8

include hφ₃ hφ₄ in
/-- The right-hand composite of the associativity square as a single homotopy colimit map. -/
theorem right_eq [IsIso (reindexTotal (fun s : S₁ × S₂ × S₃ => φ₄ (s.1, φ₃ (s.2.1, s.2.2)))
      hτR FQ')] :
    HA.tensorMap (𝟙 (HA.totalDiagram F))
          (HA.ezArrow (ezC G H) ≫ HA.totalMap u₃ ≫ reindexTotal φ₃ hφ₃ FS) ≫
        (HA.ezArrow (ezC F FS) ≫ HA.totalMap u₄ ≫ reindexTotal φ₄ hφ₄ FQ') ≫
        inv (reindexTotal (fun s : S₁ × S₂ × S₃ => φ₄ (s.1, φ₃ (s.2.1, s.2.2))) hτR FQ') ≫
          HA.totalMap v ≫
          reindexTotal (fun s : S₁ × S₂ × S₃ => φ₂ (φ₁ (s.1, s.2.1), s.2.2)) hτL FQ =
      HA.tensorMap (𝟙 _) (HA.ezArrow (ezC G H)) ≫ HA.ezArrow (ezC F (G.tensor H)) ≫
        HA.totalMap (tensorHom (HA.DiagramHom.id F) u₃) ≫
        HA.totalMap (comapHom (Prod.map (fun s : S₁ => s) φ₃) (strictMono_id.prod_map hφ₃) u₄) ≫
        HA.totalMap v ≫
        reindexTotal (fun s : S₁ × S₂ × S₃ => φ₂ (φ₁ (s.1, s.2.1), s.2.2)) hτL FQ := by
  have hid : (𝟙 (HA.totalDiagram F)) =
      reindexTotal (fun s : S₁ => s) (fun _ _ h => h) F := (reindexTotal_id F _).symm
  have h2 : HA.tensorMap (𝟙 (HA.totalDiagram F)) (reindexTotal φ₃ hφ₃ FS) ≫
        HA.ezArrow (ezC F FS) =
      HA.ezArrow (ezC F (comapDiagram φ₃ hφ₃ FS)) ≫
        reindexTotal (Prod.map (fun s : S₁ => s) φ₃) (strictMono_id.prod_map hφ₃)
          (F.tensor FS) := by
    rw [hid]
    exact ezArrow_reindex (fun s : S₁ => s) (fun _ _ h => h) φ₃ hφ₃ F FS (ezC _ _) (ezC _ _) _
  have h3 : HA.tensorMap (𝟙 (HA.totalDiagram F)) (HA.totalMap u₃) ≫
        HA.ezArrow (ezC F (comapDiagram φ₃ hφ₃ FS)) =
      HA.ezArrow (ezC F (G.tensor H)) ≫ HA.totalMap (tensorHom (HA.DiagramHom.id F) u₃) := by
    rw [← HA.totalMap_id F]
    exact ezArrow_natural _ _ _ _
  have h4 : reindexTotal (Prod.map (fun s : S₁ => s) φ₃) (strictMono_id.prod_map hφ₃)
          (F.tensor FS) ≫ HA.totalMap u₄ =
      HA.totalMap (comapHom (Prod.map (fun s : S₁ => s) φ₃) (strictMono_id.prod_map hφ₃) u₄) ≫
        reindexTotal (Prod.map (fun s : S₁ => s) φ₃) (strictMono_id.prod_map hφ₃)
          (comapDiagram φ₄ hφ₄ FQ') :=
    (reindexTotal_natural _ _ _).symm
  have h5 : reindexTotal (Prod.map (fun s : S₁ => s) φ₃) (strictMono_id.prod_map hφ₃)
          (comapDiagram φ₄ hφ₄ FQ') ≫ reindexTotal φ₄ hφ₄ FQ' =
      reindexTotal (fun s : S₁ × S₂ × S₃ => φ₄ (s.1, φ₃ (s.2.1, s.2.2))) hτR FQ' :=
    reindexTotal_comp _ _ φ₄ hφ₄ FQ'
  have hsplit : HA.tensorMap (𝟙 (HA.totalDiagram F))
        (HA.ezArrow (ezC G H) ≫ HA.totalMap u₃ ≫ reindexTotal φ₃ hφ₃ FS) =
      HA.tensorMap (𝟙 _) (HA.ezArrow (ezC G H)) ≫ HA.tensorMap (𝟙 _) (HA.totalMap u₃) ≫
        HA.tensorMap (𝟙 _) (reindexTotal φ₃ hφ₃ FS) := by
    rw [← HA.tensorMap_comp, ← HA.tensorMap_comp, Category.comp_id, Category.comp_id]
  rw [hsplit]
  simp only [Category.assoc]
  erw [reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5,
    IsIso.hom_inv_id_assoc]

include hφ₁ hφ₂ hφ₃ hφ₄ in
/-- Associativity of the induced products, from associativity of the levelwise products. -/
theorem assemble [IsIso (reindexTotal (fun s : S₁ × S₂ × S₃ => φ₄ (s.1, φ₃ (s.2.1, s.2.2)))
      hτR FQ')]
    (hpp : ∀ (a b : S₁ × S₂ × S₃) (h : a ≤ b),
      (tripleHom F G H (strictMono_assoc S₁ S₂ S₃)).app a b h ≫
          (tensorHom u₁ (HA.DiagramHom.id H)).app (((a.1, a.2.1), a.2.2))
            (((b.1, b.2.1), b.2.2)) ((strictMono_assoc S₁ S₂ S₃).monotone h) ≫
          u₂.app (φ₁ (a.1, a.2.1), a.2.2) (φ₁ (b.1, b.2.1), b.2.2)
            (((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃)).monotone h) =
        (tensorHom (HA.DiagramHom.id F) u₃).app a b h ≫
          u₄.app (a.1, φ₃ a.2) (b.1, φ₃ b.2) ((strictMono_id.prod_map hφ₃).monotone h) ≫
          v.app a b h) :
    HA.tensorMap (HA.ezArrow (ezC F G) ≫ HA.totalMap u₁ ≫ reindexTotal φ₁ hφ₁ FP)
          (𝟙 (HA.totalDiagram H)) ≫
        HA.ezArrow (ezC FP H) ≫ HA.totalMap u₂ ≫ reindexTotal φ₂ hφ₂ FQ =
      (assocIso (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H)).hom ≫
        HA.tensorMap (𝟙 (HA.totalDiagram F))
          (HA.ezArrow (ezC G H) ≫ HA.totalMap u₃ ≫ reindexTotal φ₃ hφ₃ FS) ≫
        (HA.ezArrow (ezC F FS) ≫ HA.totalMap u₄ ≫ reindexTotal φ₄ hφ₄ FQ') ≫
        inv (reindexTotal (fun s : S₁ × S₂ × S₃ => φ₄ (s.1, φ₃ (s.2.1, s.2.2))) hτR FQ') ≫
          HA.totalMap v ≫
          reindexTotal (fun s : S₁ × S₂ × S₃ => φ₂ (φ₁ (s.1, s.2.1), s.2.2)) hτL FQ := by
  have hu : HA.DiagramHom.comp (tripleHom F G H (strictMono_assoc S₁ S₂ S₃))
        (HA.DiagramHom.comp
          (comapHom _ (strictMono_assoc S₁ S₂ S₃) (tensorHom u₁ (HA.DiagramHom.id H)))
          (comapHom (fun s : S₁ × S₂ × S₃ => (φ₁ (s.1, s.2.1), s.2.2))
            ((hφ₁.prod_map strictMono_id).comp (strictMono_assoc S₁ S₂ S₃)) u₂)) =
      HA.DiagramHom.comp (tensorHom (HA.DiagramHom.id F) u₃)
        (HA.DiagramHom.comp
          (comapHom (Prod.map (fun s : S₁ => s) φ₃) (strictMono_id.prod_map hφ₃) u₄) v) :=
    HA.DiagramHom.ext _ _ fun a b h => hpp a b h
  have hu' := congrArg HA.totalMap hu
  simp only [HA.totalMap_comp, Category.assoc] at hu'
  exact (left_eq F G H FP FQ φ₁ hφ₁ φ₂ hφ₂ u₁ u₂).trans ((chain_mid hu').trans
    (congrArg ((assocIso (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H)).hom ≫ ·)
      (right_eq F G H FS FQ FQ' φ₁ φ₂ φ₃ hφ₃ φ₄ hφ₄ u₃ u₄ hτL hτR v)).symm)

end Abstract

section Main

variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
  [Fintype μ]

/-- `I₁, I₂, I₃ ↦ I₁ ⊔ (I₂ ⊔ I₃)` is an isomorphism of posets. -/
def tripleEquiv : (Finset ι × Finset κ × Finset μ) ≃o Finset (ι ⊕ (κ ⊕ μ)) where
  toFun := tripleRight
  invFun t := (Finset.univ.filter (fun i => Sum.inl i ∈ t),
    Finset.univ.filter (fun j => Sum.inr (Sum.inl j) ∈ t),
    Finset.univ.filter (fun k => Sum.inr (Sum.inr k) ∈ t))
  left_inv s := by
    obtain ⟨a, b, c⟩ := s
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext x <;> simp [tripleRight, productIndex]
  right_inv t := by
    ext x
    rcases x with i | j | k <;> simp [tripleRight, productIndex]
  map_rel_iff' {a b} := by
    constructor
    · intro h
      change tripleRight a ≤ tripleRight b at h
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · have : Sum.inl x ∈ tripleRight a := by simpa [tripleRight, productIndex] using hx
        simpa [tripleRight, productIndex] using h this
      · have : Sum.inr (Sum.inl x) ∈ tripleRight a := by
          simpa [tripleRight, productIndex] using hx
        simpa [tripleRight, productIndex] using h this
      · have : Sum.inr (Sum.inr x) ∈ tripleRight a := by
          simpa [tripleRight, productIndex] using hx
        simpa [tripleRight, productIndex] using h this
    · intro h
      exact tripleRight_strictMono.monotone h

end Main

theorem proved :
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
      RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ι κ μ _ _ _ _ _ _ d e f A B C R _ hA hB hC P S Q Q' hP hS hQ hQ'
    T₁ T₂ T₃ T₄
  have hv := fun (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
      (h : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val) =>
    ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison.proved A B C R P S Q Q'
      T₁.chart T₂.chart T₃.chart T₄.chart T₁.isProduct T₂.isProduct T₃.isProduct T₄.isProduct
      hQ hQ' KL KR h
  choose v hv using hv
  have hiso : ∀ KR : KSet (X × (Y × Z)),
      IsIso (reindexTotal (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
        (relDiagram Q' R hQ' KR)) := fun KR =>
    reindexTotal_isIso (tripleEquiv (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono _
  let w₀ : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
      Homeomorph.prodAssoc X Y Z '' KL.val = KR.val →
        (HA.totalDiagram (relDiagram Q' R hQ' KR) ⟶ HA.totalDiagram (relDiagram Q R hQ KL)) :=
    fun KL KR h =>
      haveI := hiso KR
      inv (reindexTotal (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
          (relDiagram Q' R hQ' KR)) ≫
        HA.totalMap (v KL KR h) ≫
        reindexTotal (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
          (relDiagram Q R hQ KL)
  refine ⟨w₀, ?_, ?_⟩
  · intro KL KR h
    refine ⟨v KL KR h, hv KL KR h, ?_⟩
    haveI := hiso KR
    have key : reindexTotal (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
          (relDiagram Q' R hQ' KR) ≫ w₀ KL KR h =
        HA.totalMap (v KL KR h) ≫
          reindexTotal (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
            (relDiagram Q R hQ KL) :=
      IsIso.hom_inv_id_assoc _ _
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key
  · intro K₁ K₂ K₃ h
    refine ⟨assocIso _ _ _, assocIso_spec _ _ _, ?_⟩
    haveI := hiso (productSupport K₁ (productSupport K₂ K₃))
    obtain ⟨h₁, u₁, hu₁, e₁⟩ := T₁.rel_induced K₁ K₂
    obtain ⟨h₂, u₂, hu₂, e₂⟩ := T₂.rel_induced (productSupport K₁ K₂) K₃
    obtain ⟨h₃, u₃, hu₃, e₃⟩ := T₃.rel_induced K₂ K₃
    obtain ⟨h₄, u₄, hu₄, e₄⟩ := T₄.rel_induced K₁ (productSupport K₂ K₃)
    have e₁' : T₁.rel K₁ K₂ =
        (HA.ezArrow (ezC (relDiagram A R hA K₁) (relDiagram B R hB K₂)) ≫ HA.totalMap u₁ ≫
          reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            productIndex_strictMono (relDiagram P R hP (productSupport K₁ K₂)) :
          HA.tensorCx (HA.totalDiagram (relDiagram A R hA K₁))
              (HA.totalDiagram (relDiagram B R hB K₂)) ⟶
            HA.totalDiagram (relDiagram P R hP (productSupport K₁ K₂))) := by
      erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, HA.tensorMap_id, Category.id_comp,
        Category.comp_id] at e₁
      exact e₁
    have e₂' : T₂.rel (productSupport K₁ K₂) K₃ =
        (HA.ezArrow (ezC (relDiagram P R hP (productSupport K₁ K₂)) (relDiagram C R hC K₃)) ≫
          HA.totalMap u₂ ≫
          reindexTotal (fun s : Finset (ι ⊕ κ) × Finset μ => productIndex s.1 s.2)
            productIndex_strictMono
            (relDiagram Q R hQ (productSupport (productSupport K₁ K₂) K₃)) :
          HA.tensorCx (HA.totalDiagram (relDiagram P R hP (productSupport K₁ K₂)))
              (HA.totalDiagram (relDiagram C R hC K₃)) ⟶
            HA.totalDiagram (relDiagram Q R hQ (productSupport (productSupport K₁ K₂) K₃))) := by
      erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, HA.tensorMap_id, Category.id_comp,
        Category.comp_id] at e₂
      exact e₂
    have e₃' : T₃.rel K₂ K₃ =
        (HA.ezArrow (ezC (relDiagram B R hB K₂) (relDiagram C R hC K₃)) ≫ HA.totalMap u₃ ≫
          reindexTotal (fun s : Finset κ × Finset μ => productIndex s.1 s.2)
            productIndex_strictMono (relDiagram S R hS (productSupport K₂ K₃)) :
          HA.tensorCx (HA.totalDiagram (relDiagram B R hB K₂))
              (HA.totalDiagram (relDiagram C R hC K₃)) ⟶
            HA.totalDiagram (relDiagram S R hS (productSupport K₂ K₃))) := by
      erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, HA.tensorMap_id, Category.id_comp,
        Category.comp_id] at e₃
      exact e₃
    have e₄' : T₄.rel K₁ (productSupport K₂ K₃) =
        (HA.ezArrow (ezC (relDiagram A R hA K₁) (relDiagram S R hS (productSupport K₂ K₃))) ≫
          HA.totalMap u₄ ≫
          reindexTotal (fun s : Finset ι × Finset (κ ⊕ μ) => productIndex s.1 s.2)
            productIndex_strictMono
            (relDiagram Q' R hQ' (productSupport K₁ (productSupport K₂ K₃))) :
          HA.tensorCx (HA.totalDiagram (relDiagram A R hA K₁))
              (HA.totalDiagram (relDiagram S R hS (productSupport K₂ K₃))) ⟶
            HA.totalDiagram (relDiagram Q' R hQ'
              (productSupport K₁ (productSupport K₂ K₃)))) := by
      erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, HA.tensorMap_id, Category.id_comp,
        Category.comp_id] at e₄
      exact e₄
    rw [e₁', e₂', e₃', e₄']
    haveI : IsIso (reindexTotal
        (fun s : Finset ι × Finset κ × Finset μ => productIndex s.1 (productIndex s.2.1 s.2.2))
        tripleRight_strictMono
        (relDiagram Q' R hQ' (productSupport K₁ (productSupport K₂ K₃)))) :=
      hiso (productSupport K₁ (productSupport K₂ K₃))
    refine assemble (relDiagram A R hA K₁) (relDiagram B R hB K₂) (relDiagram C R hC K₃)
      (relDiagram P R hP (productSupport K₁ K₂)) (relDiagram S R hS (productSupport K₂ K₃))
      (relDiagram Q R hQ (productSupport (productSupport K₁ K₂) K₃))
      (relDiagram Q' R hQ' (productSupport K₁ (productSupport K₂ K₃)))
      (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
      (fun s : Finset (ι ⊕ κ) × Finset μ => productIndex s.1 s.2) productIndex_strictMono
      (fun s : Finset κ × Finset μ => productIndex s.1 s.2) productIndex_strictMono
      (fun s : Finset ι × Finset (κ ⊕ μ) => productIndex s.1 s.2) productIndex_strictMono
      u₁ u₂ u₃ u₄ tripleLeft_strictMono tripleRight_strictMono
      (v (productSupport (productSupport K₁ K₂) K₃)
        (productSupport K₁ (productSupport K₂ K₃)) h) ?_
    intro a b hab
    have hpp :=
      ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc.proved A B C R P S Q Q'
        T₁.chart T₂.chart T₃.chart T₄.chart T₁.isProduct T₂.isProduct T₃.isProduct T₄.isProduct
        T₁.partialProduct T₂.partialProduct T₃.partialProduct T₄.partialProduct
        T₁.partialProduct_formula T₂.partialProduct_formula T₃.partialProduct_formula
        T₄.partialProduct_formula K₁ K₂ K₃ a b
        ((v (productSupport (productSupport K₁ K₂) K₃)
          (productSupport K₁ (productSupport K₂ K₃)) h).app a b hab)
        (hv _ _ h a b hab) (assocIso _ _ _) (assocIso_spec _ _ _)
    exact level_of (assocIso _ _ _) (hu₁ (a.1, a.2.1) (b.1, b.2.1) _) (hu₂ _ _ _)
      (hu₃ a.2 b.2 _) (hu₄ _ _ _) hpp

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Assoc

end
