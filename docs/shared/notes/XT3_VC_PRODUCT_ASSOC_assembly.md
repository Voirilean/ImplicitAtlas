# XT3_VC_PRODUCT_ASSOC: assembly of the parent from the three child statements

The file below compiled (LEAN check job 88913db0, state PASSED) with the three child statements taken
as hypotheses `HEZ`, `HMAP`, `HPP`.  To finish the parent after the children are merged: import the
three child modules, drop the three `def ...Stmt` blocks, rename `assembly` to `proved`, drop its
three hypotheses, and replace `HEZ R` by `Associator.proved R`, `HMAP ...` by
`Comparison.proved ...`, `HPP ...` by `PartialAssoc.proved ...` (argument order is unchanged).

```lean
import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Transport
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced.Basic

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)

def EZStmt : Prop :=
  ∀ (R : Type) [CommRing R],
    (∀ (A B C : CochainComplex (ModuleCat R) ℤ),
      ∃ α : HA.tensorCx (HA.tensorCx A B) C ≅ HA.tensorCx A (HA.tensorCx B C),
        tensorCxAssociator A B C α) ∧
    (∀ (S : Type) [PartialOrder S] [Fintype S] (G : HA.Diagram R S)
        (h : StrictMono (fun s : S => s)), reindexTotal (fun s => s) h G = 𝟙 _) ∧
    (∀ (S T U : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] [PartialOrder U]
        [Fintype U] (φ : S → T) (hφ : StrictMono φ) (ψ : T → U) (hψ : StrictMono ψ)
        (G : HA.Diagram R U),
      reindexTotal φ hφ (comapDiagram ψ hψ G) ≫ reindexTotal ψ hψ G =
        reindexTotal (fun s => ψ (φ s)) (hψ.comp hφ) G) ∧
    (∀ (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] (e : S ≃o T)
        (G : HA.Diagram R T), IsIso (reindexTotal e e.strictMono G)) ∧
    (∀ (S S' T T' : Type) [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S']
        [PartialOrder T] [Fintype T] [PartialOrder T'] [Fintype T']
        (φ : S' → S) (hφ : StrictMono φ) (ψ : T' → T) (hψ : StrictMono ψ)
        (F : HA.Diagram R S) (G : HA.Diagram R T) (h : HA.EZCommutes F G)
        (h' : HA.EZCommutes (comapDiagram φ hφ F) (comapDiagram ψ hψ G))
        (hm : StrictMono (Prod.map φ ψ)),
      HA.tensorMap (reindexTotal φ hφ F) (reindexTotal ψ hψ G) ≫ HA.ezArrow h =
        HA.ezArrow h' ≫ reindexTotal (Prod.map φ ψ) hm (F.tensor G)) ∧
    (∀ (S T U : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] [PartialOrder U]
        [Fintype U] (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
        (hFG : HA.EZCommutes F G) (hGH : HA.EZCommutes G H)
        (h₁ : HA.EZCommutes (F.tensor G) H) (h₂ : HA.EZCommutes F (G.tensor H))
        (hβ : StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2))),
      ∃ m : HA.DiagramHom (F.tensor (G.tensor H))
          (comapDiagram (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H)),
        (∀ a b hab α, tensorCxAssociator _ _ _ α → m.app a b hab = α.inv) ∧
        ∀ α : HA.tensorCx (HA.tensorCx (HA.totalDiagram F) (HA.totalDiagram G))
              (HA.totalDiagram H) ≅
            HA.tensorCx (HA.totalDiagram F)
              (HA.tensorCx (HA.totalDiagram G) (HA.totalDiagram H)),
          tensorCxAssociator _ _ _ α →
            HA.tensorMap (HA.ezArrow hFG) (𝟙 _) ≫ HA.ezArrow h₁ =
              α.hom ≫ HA.tensorMap (𝟙 _) (HA.ezArrow hGH) ≫ HA.ezArrow h₂ ≫ HA.totalMap m ≫
                reindexTotal (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
                  ((F.tensor G).tensor H))

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison

open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)

def MapStmt : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
      [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
      (R : Type) [CommRing R] (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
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
      (p₁ : IsProductCharts A B P c₁) (p₂ : IsProductCharts P C Q c₂)
      (p₃ : IsProductCharts B C S c₃) (p₄ : IsProductCharts A S Q' c₄)
      (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R)
      (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
      (h : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val),
    ∃ v : HA.DiagramHom
        (comapDiagram (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
          (relDiagram Q' R hQ' KR))
        (comapDiagram (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
          (relDiagram Q R hQ KL)),
      ∀ (a b : Finset ι × Finset κ × Finset μ) (hab : a ≤ b),
        IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ KL KR a b (v.app a b hab)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc

open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)

def PPStmt : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
      [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
      (R : Type) [CommRing R] (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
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
      (p₁ : IsProductCharts A B P c₁) (p₂ : IsProductCharts P C Q c₂)
      (p₃ : IsProductCharts B C S c₃) (p₄ : IsProductCharts A S Q' c₄)
      (pp₁ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (pp₂ : ∀ (I₁ J₁ : Finset (ι ⊕ κ)) (I₂ J₂ : Finset μ) (K₁ : KSet (X × Y)) (K₂ : KSet Z),
        HA.tensorCx ((partialRel P R I₁ J₁).obj K₁) ((partialRel C R I₂ J₂).obj K₂) ⟶
          (partialRel Q R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (pp₃ : ∀ (I₁ J₁ : Finset κ) (I₂ J₂ : Finset μ) (K₁ : KSet Y) (K₂ : KSet Z),
        HA.tensorCx ((partialRel B R I₁ J₁).obj K₁) ((partialRel C R I₂ J₂).obj K₂) ⟶
          (partialRel S R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (pp₄ : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset (κ ⊕ μ)) (K₁ : KSet X) (K₂ : KSet (Y × Z)),
        HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel S R I₂ J₂).obj K₂) ⟶
          (partialRel Q' R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
      (f₁ : PartialProductFormula A B P c₁ pp₁) (f₂ : PartialProductFormula P C Q c₂ pp₂)
      (f₃ : PartialProductFormula B C S c₃ pp₃) (f₄ : PartialProductFormula A S Q' c₄ pp₄)
      (K₁ : KSet X) (K₂ : KSet Y) (K₃ : KSet Z)
      (a b : Finset ι × Finset κ × Finset μ)
      (g : (partialRel Q' R (tripleRight a) (tripleRight b)).obj
            (productSupport K₁ (productSupport K₂ K₃)) ⟶
          (partialRel Q R (tripleLeft a) (tripleLeft b)).obj
            (productSupport (productSupport K₁ K₂) K₃))
      (hg : IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ (productSupport (productSupport K₁ K₂) K₃)
        (productSupport K₁ (productSupport K₂ K₃)) a b g)
      (α : HA.tensorCx (HA.tensorCx ((partialRel A R a.1 b.1).obj K₁)
              ((partialRel B R a.2.1 b.2.1).obj K₂)) ((partialRel C R a.2.2 b.2.2).obj K₃) ≅
          HA.tensorCx ((partialRel A R a.1 b.1).obj K₁)
            (HA.tensorCx ((partialRel B R a.2.1 b.2.1).obj K₂)
              ((partialRel C R a.2.2 b.2.2).obj K₃)))
      (hα : tensorCxAssociator _ _ _ α),
    HA.tensorMap (pp₁ a.1 b.1 a.2.1 b.2.1 K₁ K₂) (𝟙 _) ≫
        pp₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2 (productSupport K₁ K₂) K₃ =
      α.hom ≫ HA.tensorMap (𝟙 _) (pp₃ a.2.1 b.2.1 a.2.2 b.2.2 K₂ K₃) ≫
        pp₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2) K₁
          (productSupport K₂ K₃) ≫ g

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc


namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Assoc

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced (tensorHom ezArrow_natural)

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

section Algebra

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

def idHom (F : HA.Diagram R S) : HA.DiagramHom F F where
  app a b h := 𝟙 _
  naturality h i l r := by rw [Category.comp_id, Category.id_comp]

def compHom {F G H : HA.Diagram R S} (u : HA.DiagramHom F G) (v : HA.DiagramHom G H) :
    HA.DiagramHom F H where
  app a b h := u.app a b h ≫ v.app a b h
  naturality h i l r := by
    rw [← Category.assoc, u.naturality, Category.assoc, v.naturality, Category.assoc]

theorem hom_ext {F G : HA.Diagram R S} {u v : HA.DiagramHom F G}
    (h : ∀ a b hab, u.app a b hab = v.app a b hab) : u = v := by
  cases u; cases v
  congr 1
  funext a b hab
  exact h a b hab

theorem totalMap_ext {F G : HA.Diagram R S} {f g : HA.totalDiagram F ⟶ HA.totalDiagram G}
    (h : ∀ (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p) (x : (HA.flagValue F σ).X (q + (p : ℤ))),
      (f.f q).hom (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) =
        (g.f q).hom (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x))) : f = g := by
  classical
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun p => ?_
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => ?_
  exact h q p σ x

theorem totalMap_in {F G : HA.Diagram R S} (u : HA.DiagramHom F G) (q : ℤ) (p : ℕ)
    (σ : HA.BarFlag S p) (x : (HA.flagValue F σ).X (q + (p : ℤ))) :
    ((HA.totalMap u).f q).hom (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn G p q (HA.flagIn G p (q + (p : ℤ)) σ
        (((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom x)) := by
  change HA.flagSumMap u q (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]

theorem totalMap_id (F : HA.Diagram R S) : HA.totalMap (idHom F) = 𝟙 (HA.totalDiagram F) := by
  refine totalMap_ext fun q p σ x => ?_
  rw [totalMap_in]
  rfl

theorem totalMap_comp {F G H : HA.Diagram R S} (u : HA.DiagramHom F G) (v : HA.DiagramHom G H) :
    HA.totalMap u ≫ HA.totalMap v = HA.totalMap (compHom u v) := by
  refine totalMap_ext fun q p σ x => ?_
  change ((HA.totalMap v).f q).hom (((HA.totalMap u).f q).hom
    (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x))) = _
  rw [totalMap_in, totalMap_in, totalMap_in]
  rfl

theorem glue {TA TB TC TAB TcP TP TPC TcQ TQ TBC TcS TS TAS TcQ' TQ' Tr Tl TcPC TABC TABC' TbABC
    TccQ Tb12 TAcS : CochainComplex (ModuleCat R) ℤ}
    {α : HA.tensorCx (HA.tensorCx TA TB) TC ⟶ HA.tensorCx TA (HA.tensorCx TB TC)}
    {a : HA.tensorCx TA TB ⟶ TAB} {b : TAB ⟶ TcP} {c : TcP ⟶ TP} {d : HA.tensorCx TP TC ⟶ TPC}
    {e : TPC ⟶ TcQ} {f : TcQ ⟶ TQ} {g : HA.tensorCx TB TC ⟶ TBC} {h : TBC ⟶ TcS} {i : TcS ⟶ TS}
    {j : HA.tensorCx TA TS ⟶ TAS} {k : TAS ⟶ TcQ'} {l : TcQ' ⟶ TQ'} {r : Tr ⟶ TQ'} [IsIso r]
    {s : Tr ⟶ Tl} {t : Tl ⟶ TQ}
    {d' : HA.tensorCx TcP TC ⟶ TcPC} {c' : TcPC ⟶ TPC} {d'' : HA.tensorCx TAB TC ⟶ TABC}
    {b' : TABC ⟶ TcPC} {j' : HA.tensorCx TA TBC ⟶ TABC'} {m : TABC' ⟶ TbABC} {β : TbABC ⟶ TABC}
    {e' : TcPC ⟶ TccQ} {c'' : TccQ ⟶ TcQ} {w12 : TABC ⟶ TccQ} {w12' : TbABC ⟶ Tb12}
    {β' : Tb12 ⟶ TccQ} {WL : TABC' ⟶ Tb12}
    {j'' : HA.tensorCx TA TcS ⟶ TAcS} {i' : TAcS ⟶ TAS} {h' : TABC' ⟶ TAcS} {k' : TAcS ⟶ Tr}
    {i'' : Tr ⟶ TcQ'} {WR : TABC' ⟶ Tl} {t' : Tb12 ⟶ TQ} {z : Tb12 = Tl}
    (s1 : HA.tensorMap c (𝟙 TC) ≫ d = d' ≫ c')
    (s2 : HA.tensorMap b (𝟙 TC) ≫ d' = d'' ≫ b')
    (hh : HA.tensorMap a (𝟙 TC) ≫ d'' = α ≫ HA.tensorMap (𝟙 TA) g ≫ j' ≫ m ≫ β)
    (n2 : c' ≫ e = e' ≫ c'')
    (tc1 : b' ≫ e' = w12)
    (nb : β ≫ w12 = w12' ≫ β')
    (tc2 : m ≫ w12' = WL)
    (rL : β' ≫ c'' ≫ f = t')
    (s3 : HA.tensorMap (𝟙 TA) i ≫ j = j'' ≫ i')
    (s4 : HA.tensorMap (𝟙 TA) h ≫ j'' = j' ≫ h')
    (n4 : i' ≫ k = k' ≫ i'')
    (rR : i'' ≫ l = r)
    (tc3 : h' ≫ k' ≫ s = WR)
    (hw : WL ≫ t' = WR ≫ t) :
    HA.tensorMap (a ≫ b ≫ c) (𝟙 TC) ≫ (d ≫ e ≫ f) =
      α ≫ HA.tensorMap (𝟙 TA) (g ≫ h ≫ i) ≫ (j ≫ k ≫ l) ≫ inv r ≫ s ≫ t := by
  have c1 : ∀ {A₁ B₁ D₁ E₁ : CochainComplex (ModuleCat R) ℤ} (f : A₁ ⟶ B₁) (g : B₁ ⟶ D₁),
      HA.tensorMap (f ≫ g) (𝟙 E₁) = HA.tensorMap f (𝟙 E₁) ≫ HA.tensorMap g (𝟙 E₁) := by
    intros; rw [← HA.tensorMap_comp, Category.id_comp]
  have c2 : ∀ {A₁ B₁ D₁ E₁ : CochainComplex (ModuleCat R) ℤ} (f : A₁ ⟶ B₁) (g : B₁ ⟶ D₁),
      HA.tensorMap (𝟙 E₁) (f ≫ g) = HA.tensorMap (𝟙 E₁) f ≫ HA.tensorMap (𝟙 E₁) g := by
    intros; rw [← HA.tensorMap_comp, Category.id_comp]
  have L : HA.tensorMap (a ≫ b ≫ c) (𝟙 TC) ≫ (d ≫ e ≫ f) =
      α ≫ HA.tensorMap (𝟙 TA) g ≫ j' ≫ WL ≫ t' := by
    rw [c1, c1]
    simp only [Category.assoc]
    rw [reassoc_of% s1, reassoc_of% s2, reassoc_of% hh, reassoc_of% n2, reassoc_of% tc1,
      reassoc_of% nb, reassoc_of% tc2, rL]
  have Rr : α ≫ HA.tensorMap (𝟙 TA) (g ≫ h ≫ i) ≫ (j ≫ k ≫ l) ≫ inv r ≫ s ≫ t =
      α ≫ HA.tensorMap (𝟙 TA) g ≫ j' ≫ WR ≫ t := by
    rw [c2, c2]
    simp only [Category.assoc]
    rw [reassoc_of% s3, reassoc_of% s4, reassoc_of% n4, reassoc_of% rR, IsIso.hom_inv_id_assoc,
      reassoc_of% tc3]
  rw [L, Rr, hw]

end Algebra

section Order

variable (ι κ μ : Type) [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
  [Fintype μ]

def tripleIso : Finset ι × Finset κ × Finset μ ≃o Finset (ι ⊕ (κ ⊕ μ)) where
  toFun := tripleRight
  invFun s := (s.toLeft, s.toRight.toLeft, s.toRight.toRight)
  left_inv s := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp [tripleRight, productIndex]
  right_inv s := by
    ext (a | b | c) <;> simp [tripleRight, productIndex]
  map_rel_iff' {a b} := by
    refine ⟨fun h => ?_, fun h => tripleRight_strictMono.monotone h⟩
    change tripleRight a ⊆ tripleRight b at h
    refine ⟨fun i hi => ?_, fun j hj => ?_, fun k hk => ?_⟩
    · have := h (show Sum.inl i ∈ tripleRight a by simp [tripleRight, productIndex, hi])
      simpa [tripleRight, productIndex] using this
    · have := h (show Sum.inr (Sum.inl j) ∈ tripleRight a by simp [tripleRight, productIndex, hj])
      simpa [tripleRight, productIndex] using this
    · have := h (show Sum.inr (Sum.inr k) ∈ tripleRight a by simp [tripleRight, productIndex, hk])
      simpa [tripleRight, productIndex] using this

end Order

theorem assembly (HEZ : ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.EZStmt)
    (HMAP : ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison.MapStmt) (HPP : ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc.PPStmt) :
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
  obtain ⟨hAss, hId, hComp, hIso, hEZnat, hEZ⟩ :=  HEZ R
  have hv := fun (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
      (h : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val) =>
    HMAP A B C R P S Q Q' T₁.chart T₂.chart T₃.chart T₄.chart
      T₁.isProduct T₂.isProduct T₃.isProduct T₄.isProduct hQ hQ' KL KR h
  choose v hv using hv
  have hiso : ∀ KR : KSet (X × (Y × Z)), IsIso (reindexTotal
      (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono (relDiagram Q' R hQ' KR)) :=
    fun KR => hIso _ _ (tripleIso ι κ μ) (relDiagram Q' R hQ' KR)
  refine ⟨fun KL KR h => eqToHom (virtualRel_obj Q' R hQ' KR) ≫
      (haveI := hiso KR
       inv (reindexTotal (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
        (relDiagram Q' R hQ' KR))) ≫
      HA.totalMap (v KL KR h) ≫
      reindexTotal (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
        (relDiagram Q R hQ KL) ≫ eqToHom (virtualRel_obj Q R hQ KL).symm, ?_, ?_⟩
  · intro KL KR h
    refine ⟨v KL KR h, hv KL KR h, ?_⟩
    haveI := hiso KR
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, IsIso.hom_inv_id_assoc]
  · intro K₁ K₂ K₃ h
    obtain ⟨α, hα⟩ := hAss ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂)
      ((virtualRel C R hC).obj K₃)
    refine ⟨α, hα, ?_⟩
    obtain ⟨h₁, u₁, hu₁, e₁⟩ := T₁.rel_induced K₁ K₂
    obtain ⟨h₂, u₂, hu₂, e₂⟩ := T₂.rel_induced (productSupport K₁ K₂) K₃
    obtain ⟨h₃, u₃, hu₃, e₃⟩ := T₃.rel_induced K₂ K₃
    obtain ⟨h₄, u₄, hu₄, e₄⟩ := T₄.rel_induced K₁ (productSupport K₂ K₃)
    have eA : ∀ K, eqToHom (virtualRel_obj A R hA K) = 𝟙 ((virtualRel A R hA).obj K) := fun _ => rfl
    have eB : ∀ K, eqToHom (virtualRel_obj B R hB K) = 𝟙 ((virtualRel B R hB).obj K) := fun _ => rfl
    have eC : ∀ K, eqToHom (virtualRel_obj C R hC K) = 𝟙 ((virtualRel C R hC).obj K) := fun _ => rfl
    have eP : ∀ K, eqToHom (virtualRel_obj P R hP K) = 𝟙 ((virtualRel P R hP).obj K) := fun _ => rfl
    have eS : ∀ K, eqToHom (virtualRel_obj S R hS K) = 𝟙 ((virtualRel S R hS).obj K) := fun _ => rfl
    have eP' : ∀ K, eqToHom (virtualRel_obj P R hP K).symm =
        𝟙 (HA.totalDiagram (relDiagram P R hP K)) := fun _ => rfl
    have eS' : ∀ K, eqToHom (virtualRel_obj S R hS K).symm =
        𝟙 (HA.totalDiagram (relDiagram S R hS K)) := fun _ => rfl
    have eQ' : ∀ K, eqToHom (virtualRel_obj Q R hQ K).symm =
        𝟙 (HA.totalDiagram (relDiagram Q R hQ K)) := fun _ => rfl
    have eQQ : ∀ K, eqToHom (virtualRel_obj Q' R hQ' K).symm =
        𝟙 (HA.totalDiagram (relDiagram Q' R hQ' K)) := fun _ => rfl
    have eQq : ∀ K, eqToHom (virtualRel_obj Q' R hQ' K) =
        𝟙 ((virtualRel Q' R hQ').obj K) := fun _ => rfl
    rw [eA, eB, HA.tensorMap_id] at e₁
    rw [eP, eC, HA.tensorMap_id] at e₂
    rw [eB, eC, HA.tensorMap_id] at e₃
    rw [eA, eS, HA.tensorMap_id] at e₄
    erw [Category.id_comp] at e₁ e₂ e₃ e₄
    erw [eP', Category.comp_id] at e₁
    erw [eQ', Category.comp_id] at e₂
    erw [eS', Category.comp_id] at e₃
    erw [eQQ, Category.comp_id] at e₄
    rw [e₁, e₂, e₃, e₄]
    dsimp only
    erw [eQq, eQ', Category.id_comp, Category.comp_id]
    haveI := hiso (productSupport K₁ (productSupport K₂ K₃))
    -- abbreviations
    let FA := relDiagram A R hA K₁
    let FB := relDiagram B R hB K₂
    let FC := relDiagram C R hC K₃
    let FP := relDiagram P R hP (productSupport K₁ K₂)
    let FS := relDiagram S R hS (productSupport K₂ K₃)
    let FQ := relDiagram Q R hQ (productSupport (productSupport K₁ K₂) K₃)
    let FQ' := relDiagram Q' R hQ' (productSupport K₁ (productSupport K₂ K₃))
    have ez : ∀ {S₁ T₁ : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder T₁] [Fintype T₁]
        (F : HA.Diagram R S₁) (G : HA.Diagram R T₁), HA.EZCommutes F G :=
      fun F G => ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R _ _ F G
    have mP : StrictMono (fun s : Finset ι × Finset κ => productIndex s.1 s.2) :=
      productIndex_strictMono
    have mS : StrictMono (fun s : Finset κ × Finset μ => productIndex s.1 s.2) :=
      productIndex_strictMono
    have mQ : StrictMono (fun s : Finset (ι ⊕ κ) × Finset μ => productIndex s.1 s.2) :=
      productIndex_strictMono
    have mQ' : StrictMono (fun s : Finset ι × Finset (κ ⊕ μ) => productIndex s.1 s.2) :=
      productIndex_strictMono
    have mid : ∀ {W : Type} [PartialOrder W], StrictMono (fun s : W => s) := by
      intro W _
      exact strictMono_id
    have mPid : StrictMono (Prod.map (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
        (fun s : Finset μ => s)) := by
      rintro ⟨a, c⟩ ⟨b, c'⟩ hab
      rcases Prod.lt_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.lt_iff.mpr (Or.inl ⟨mP h1, h2⟩)
      · exact Prod.lt_iff.mpr (Or.inr ⟨mP.monotone h1, h2⟩)
    have midS : StrictMono (Prod.map (fun s : Finset ι => s)
        (fun s : Finset κ × Finset μ => productIndex s.1 s.2)) := by
      rintro ⟨a, c⟩ ⟨b, c'⟩ hab
      rcases Prod.lt_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.lt_iff.mpr (Or.inl ⟨h1, mS.monotone h2⟩)
      · exact Prod.lt_iff.mpr (Or.inr ⟨h1, mS h2⟩)
    have mβ : StrictMono (fun s : Finset ι × Finset κ × Finset μ => ((s.1, s.2.1), s.2.2)) := by
      intro a b hab
      refine lt_of_le_not_le ⟨⟨hab.le.1, hab.le.2.1⟩, hab.le.2.2⟩ fun h => hab.not_le ?_
      exact ⟨h.1.1, h.1.2, h.2⟩
    obtain ⟨m, hm, hEZ'⟩ := hEZ _ _ _ FA FB FC (ez _ _) (ez _ _) (ez _ _) (ez _ _) mβ
    let w12 := compHom (tensorHom u₁ (idHom FC))
      (comapHom (Prod.map (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
        (fun s : Finset μ => s)) mPid u₂)
    let wL := compHom m (comapHom (fun s : Finset ι × Finset κ × Finset μ => ((s.1, s.2.1), s.2.2))
      mβ w12)
    let wR := compHom (compHom (tensorHom (idHom FA) u₃)
      (comapHom (Prod.map (fun s : Finset ι => s)
        (fun s : Finset κ × Finset μ => productIndex s.1 s.2)) midS u₄))
      (v (productSupport (productSupport K₁ K₂) K₃) (productSupport K₁ (productSupport K₂ K₃)) h)
    have hw : wL = wR := by
      refine hom_ext fun a b hab => ?_
      obtain ⟨α', hα'⟩ := hAss ((partialRel A R a.1 b.1).obj K₁)
        ((partialRel B R a.2.1 b.2.1).obj K₂) ((partialRel C R a.2.2 b.2.2).obj K₃)
      have hpp := HPP A B C R P S Q Q' T₁.chart T₂.chart
        T₃.chart T₄.chart T₁.isProduct T₂.isProduct T₃.isProduct T₄.isProduct
        T₁.partialProduct T₂.partialProduct T₃.partialProduct T₄.partialProduct
        T₁.partialProduct_formula T₂.partialProduct_formula T₃.partialProduct_formula
        T₄.partialProduct_formula K₁ K₂ K₃ a b _
        (hv (productSupport (productSupport K₁ K₂) K₃)
          (productSupport K₁ (productSupport K₂ K₃)) h a b hab) α' hα'
      have hm' := hm a b hab α' hα'
      change m.app a b hab ≫ (HA.tensorMap (u₁.app (a.1, a.2.1) (b.1, b.2.1) _) (𝟙 _) ≫
          u₂.app (productIndex a.1 a.2.1, a.2.2) (productIndex b.1 b.2.1, b.2.2) _) =
        (HA.tensorMap (𝟙 _) (u₃.app a.2 b.2 _) ≫
          u₄.app (a.1, productIndex a.2.1 a.2.2) (b.1, productIndex b.2.1 b.2.2) _) ≫ _
      rw [hu₁, hu₂, hu₃, hu₄, hm']
      erw [hpp]
      erw [Iso.inv_hom_id_assoc, Category.assoc]
      rfl
    have s1 : HA.tensorMap (reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2) mP FP)
          (𝟙 (HA.totalDiagram FC)) ≫ HA.ezArrow h₂ =
        HA.ezArrow (ez (comapDiagram _ mP FP) FC) ≫
          reindexTotal (Prod.map (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            (fun s : Finset μ => s)) mPid (FP.tensor FC) := by
      have eid : reindexTotal (fun s => s) mid FC = 𝟙 (HA.totalDiagram FC) := hId _ FC mid
      rw [← eid]
      exact hEZnat _ _ _ _ _ mP _ mid FP FC h₂ (ez _ _) mPid
    have s2 : HA.tensorMap (HA.totalMap u₁) (𝟙 (HA.totalDiagram FC)) ≫
          HA.ezArrow (ez (comapDiagram _ mP FP) FC) =
        HA.ezArrow (ez (FA.tensor FB) FC) ≫ HA.totalMap (tensorHom u₁ (idHom FC)) := by
      rw [← totalMap_id FC]
      exact ezArrow_natural u₁ (idHom FC) _ _
    have s3 : HA.tensorMap (𝟙 (HA.totalDiagram FA))
          (reindexTotal (fun s : Finset κ × Finset μ => productIndex s.1 s.2) mS FS) ≫
          HA.ezArrow h₄ =
        HA.ezArrow (ez FA (comapDiagram _ mS FS)) ≫
          reindexTotal (Prod.map (fun s : Finset ι => s)
            (fun s : Finset κ × Finset μ => productIndex s.1 s.2)) midS (FA.tensor FS) := by
      have eid : reindexTotal (fun s => s) mid FA = 𝟙 (HA.totalDiagram FA) := hId _ FA mid
      rw [← eid]
      exact hEZnat _ _ _ _ _ mid _ mS FA FS h₄ (ez _ _) midS
    have s4 : HA.tensorMap (𝟙 (HA.totalDiagram FA)) (HA.totalMap u₃) ≫
          HA.ezArrow (ez FA (comapDiagram _ mS FS)) =
        HA.ezArrow (ez FA (FB.tensor FC)) ≫ HA.totalMap (tensorHom (idHom FA) u₃) := by
      rw [← totalMap_id FA]
      exact ezArrow_natural (idHom FA) u₃ _ _
    have hh := hEZ' α hα
    have n2 := reindexTotal_natural (Prod.map (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
      (fun s : Finset μ => s)) mPid u₂
    have n4 := reindexTotal_natural (Prod.map (fun s : Finset ι => s)
      (fun s : Finset κ × Finset μ => productIndex s.1 s.2)) midS u₄
    have nβ := reindexTotal_natural
      (fun s : Finset ι × Finset κ × Finset μ => ((s.1, s.2.1), s.2.2)) mβ w12
    have rL : reindexTotal (fun s : Finset ι × Finset κ × Finset μ => ((s.1, s.2.1), s.2.2)) mβ
          (comapDiagram _ mPid (comapDiagram _ mQ FQ)) ≫
        reindexTotal (Prod.map (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
            (fun s : Finset μ => s)) mPid (comapDiagram _ mQ FQ) ≫
          reindexTotal (fun s : Finset (ι ⊕ κ) × Finset μ => productIndex s.1 s.2) mQ FQ =
        reindexTotal (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono FQ := by
      have r1 := hComp _ _ _ _ mPid _ mQ FQ
      have r2 := hComp _ _ _ _ mβ _ (mQ.comp mPid) FQ
      exact (congrArg (_ ≫ ·) r1).trans r2
    have rR : reindexTotal (Prod.map (fun s : Finset ι => s)
            (fun s : Finset κ × Finset μ => productIndex s.1 s.2)) midS (comapDiagram _ mQ' FQ') ≫
          reindexTotal (fun s : Finset ι × Finset (κ ⊕ μ) => productIndex s.1 s.2) mQ' FQ' =
        reindexTotal (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono FQ' :=
      hComp _ _ _ _ midS _ mQ' FQ'
    have tc1 := totalMap_comp (tensorHom u₁ (idHom FC))
      (comapHom (Prod.map (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
        (fun s : Finset μ => s)) mPid u₂)
    have tc2 := totalMap_comp m
      (comapHom (fun s : Finset ι × Finset κ × Finset μ => ((s.1, s.2.1), s.2.2)) mβ w12)
    have tc3 : HA.totalMap (tensorHom (idHom FA) u₃) ≫
          HA.totalMap (comapHom (Prod.map (fun s : Finset ι => s)
            (fun s : Finset κ × Finset μ => productIndex s.1 s.2)) midS u₄) ≫
          HA.totalMap (v (productSupport (productSupport K₁ K₂) K₃)
            (productSupport K₁ (productSupport K₂ K₃)) h) =
        HA.totalMap wR := by
      rw [← Category.assoc, totalMap_comp, totalMap_comp]
    have hw' := congrArg (fun x => HA.totalMap x ≫
      reindexTotal (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono FQ) hw
    exact glue s1 s2 hh n2.symm tc1 nβ.symm tc2 rL s3 s4 n4.symm rR tc3 hw' (z := rfl)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Assoc

end
```
