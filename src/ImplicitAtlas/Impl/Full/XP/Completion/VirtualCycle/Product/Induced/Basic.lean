import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Transport
import ImplicitAtlas.Impl.Full.VA.GlobalObstructionPush.RawPush

/-!
# The exterior product (6.3.1) on the virtual complexes

Pardon Def. 6.3.2: any family (6.3.2) natural in the index sets and in the compact sets induces
(6.3.1) through the Eilenberg–Zilber arrow of Def. A.7.5.  The labels of the atlas on `X × Y`
are the product labels, so that the normalising weights factor.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Naturality of the Eilenberg–Zilber arrow -/

section EZNatural

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
  [Fintype T]

/-- The tensor product of two morphisms of homotopy diagrams. -/
def tensorHom {F F' : HA.Diagram R S} {G G' : HA.Diagram R T} (u : HA.DiagramHom F F')
    (v : HA.DiagramHom G G') : HA.DiagramHom (F.tensor G) (F'.tensor G') where
  app a b h := HA.tensorMap (u.app a.1 b.1 h.1) (v.app a.2 b.2 h.2)
  naturality h i l r := by
    change HA.tensorMap _ _ ≫ HA.tensorMap _ _ = HA.tensorMap _ _ ≫ HA.tensorMap _ _
    rw [← HA.tensorMap_comp, ← HA.tensorMap_comp, u.naturality h.1 i.1 l.1 r.1,
      v.naturality h.2 i.2 l.2 r.2]

theorem ezArrow_natural {F F' : HA.Diagram R S} {G G' : HA.Diagram R T}
    (u : HA.DiagramHom F F') (v : HA.DiagramHom G G') (h : HA.EZCommutes F G)
    (h' : HA.EZCommutes F' G') :
    HA.tensorMap (HA.totalMap u) (HA.totalMap v) ≫ HA.ezArrow h' =
      HA.ezArrow h ≫ HA.totalMap (tensorHom u v) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  change (HA.ezMap F' G' n).comp (HA.tensorMapAux (HA.totalMap u) (HA.totalMap v) n) =
    (HA.flagSumMap (tensorHom u v) n).comp (HA.ezMap F G n)
  refine DirectSum.linearMap_ext R fun ⟨⟨i, j⟩, hij⟩ => ?_
  refine TensorProduct.ext' fun a b => ?_
  change HA.ezMap F' G' n (HA.tensorMapAux (HA.totalMap u) (HA.totalMap v) n
      (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j hij (a ⊗ₜ[R] b))) =
    HA.flagSumMap (tensorHom u v) n (HA.ezMap F G n
      (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j hij (a ⊗ₜ[R] b)))
  rw [HA.tensorMapAux_in]
  change HA.ezMap F' G' n (HA.tensorIn (HA.totalDiagram F') (HA.totalDiagram G') n i j hij
      (HA.flagSumMap u i a ⊗ₜ[R] HA.flagSumMap v j b)) = _
  rw [ImplicitAtlas.Full.XP.EZ.ez_bil, ImplicitAtlas.Full.XP.EZ.ez_bil]
  refine flagSum_induction F i
    (P := fun a => HA.ezBilin F' G' n i j hij (HA.flagSumMap u i a) (HA.flagSumMap v j b) =
      HA.flagSumMap (tensorHom u v) n (HA.ezBilin F G n i j hij a b)) ?_ ?_ ?_ a
  · simp only [map_zero, LinearMap.zero_apply]
  · intro a a' ha ha'
    simp only [map_add, LinearMap.add_apply, ha, ha']
  intro p σ x
  refine flagSum_induction G j
    (P := fun b => HA.ezBilin F' G' n i j hij
        (HA.flagSumMap u i (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x)))
        (HA.flagSumMap v j b) =
      HA.flagSumMap (tensorHom u v) n (HA.ezBilin F G n i j hij
        (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x)) b)) ?_ ?_ ?_ b
  · simp only [map_zero]
  · intro b b' hb hb'
    simp only [map_add, hb, hb']
  intro q τ y
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, HA.flagSumMap_in, HA.flagColumnMap_in,
    ImplicitAtlas.Full.XP.EZ.ez_gen, ImplicitAtlas.Full.XP.EZ.ez_gen, HA.flagSumMap_in]
  congr 1
  simp only [HA.ezTerm, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  refine Eq.trans ?_ (HA.flagColumnMap_in (tensorHom u v) (p + q) (n + ((p + q : ℕ) : ℤ))
    (π.flag σ τ) _).symm
  refine congrArg (HA.flagIn (F'.tensor G') (p + q) (n + ((p + q : ℕ) : ℤ)) (π.flag σ τ)) ?_
  have hn := (tensorHom u v).naturality (a := (σ 0, τ 0)) (b := (σ (Fin.last p), τ (Fin.last q)))
    (c := π.flag σ τ 0) (d := π.flag σ τ (Fin.last (p + q)))
    ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩
    ((π.flag σ τ).monotone (Fin.zero_le _))
    ⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩
    ⟨σ.monotone (Fin.le_last _), τ.monotone (Fin.le_last _)⟩
  have hn' := congrArg (fun m => m.f (n + ((p + q : ℕ) : ℤ))) hn
  have hn'' := congrArg (fun m => m.hom (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ)
    (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) (by omega) (x ⊗ₜ[R] y))) hn'
  refine Eq.trans ?_ hn''.symm
  change _ = (ModuleCat.Hom.hom ((HA.LatticePath.embed F' G' π σ τ).f (n + ((p + q : ℕ) : ℤ))))
    (HA.tensorMapAux (u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)))
      (v.app (τ 0) (τ (Fin.last q)) (τ.monotone (Fin.zero_le _))) (n + ((p + q : ℕ) : ℤ))
      (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ) (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ))
        (j + (q : ℤ)) (by omega) (x ⊗ₜ[R] y)))
  exact congrArg _ (HA.tensorMapAux_in _ _ _ _ _ _ _ _).symm

end EZNatural

/-! ### The induced product -/

section Induced

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (R : Type) [CommRing R]
  (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
  (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
  (hlab : P.lab = productLabels A.lab B.lab)
  (pp : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
  (htr : ∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
      (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
      (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
          ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
        pp I₁' J₁' I₂' J₂' K₁ K₂ =
      pp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
          (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂))
  (hres : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
      ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
    HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
        pp I₁ J₁ I₂ J₂ L₁ L₂ =
      pp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
          (productSupport L₁ L₂) (productSupport_mono h₁ h₂))

theorem card_gamma (I : Finset ι) (J : Finset κ) :
    Nat.card (GA.Gamma (productLabels A.lab B.lab) (productIndex I J)) =
      Nat.card (GA.Gamma A.lab I) * Nat.card (GA.Gamma B.lab J) := by
  have key : ∀ {ν : Type} [DecidableEq ν] (L : GA.Labels.{0,0} ν) (I : Finset ν),
      Nat.card (GA.Gamma L I) = ∏ a ∈ I, Nat.card (L.Γ a) := by
    intro ν _ L I
    rw [Nat.card_pi]
    exact Finset.prod_coe_sort I (fun a => Nat.card (L.Γ a))
  rw [key, key, key]
  unfold productIndex
  rw [Finset.prod_union, Finset.prod_image, Finset.prod_image]
  · rfl
  · exact fun _ _ _ _ h => Sum.inr_injective h
  · exact fun _ _ _ _ h => Sum.inl_injective h
  · rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨b, _, h⟩ := Finset.mem_image.1 h2
    exact Sum.inr_ne_inl h

theorem productIndex_sdiff (I I' : Finset ι) (J J' : Finset κ) :
    productIndex I J \ productIndex I' J' = productIndex (I \ I') (J \ J') := by
  ext (a | b) <;> simp [mem_productIndex]

include hlab in
theorem weight_product (J J' : Finset ι) (K K' : Finset κ) :
    transitionWeight P.lab R hP (productIndex J K)
        (productIndex J' K') =
      transitionWeight A.lab R hA J J' * transitionWeight B.lab R hB K K' := by
  have hc : (Nat.card (GA.Gamma P.lab (productIndex J K \ productIndex J' K')) : R)
      = (Nat.card (GA.Gamma A.lab (J \ J')) : R) * (Nat.card (GA.Gamma B.lab (K \ K')) : R) := by
    rw [productIndex_sdiff, ← Nat.cast_mul]
    rw [hlab]
    exact congrArg _ (card_gamma A B _ _)
  have h₁ := transitionWeight_spec P.lab R hP (productIndex J K)
    (productIndex J' K')
  have h₂ := transitionWeight_spec A.lab R hA J J'
  have h₃ := transitionWeight_spec B.lab R hB K K'
  rw [hc] at h₁
  linear_combination
    (transitionWeight A.lab R hA J J' * transitionWeight B.lab R hB K K') * h₁ -
      (transitionWeight P.lab R hP (productIndex J K)
          (productIndex J' K') * transitionWeight B.lab R hB K K' *
          (Nat.card (GA.Gamma B.lab (K \ K')) : R)) * h₂ -
      transitionWeight P.lab R hP (productIndex J K)
        (productIndex J' K') * h₃

theorem tensorMap_smul {M N M' N' : HA.ComplexOf R} (a b : R) (f : M ⟶ M') (g : N ⟶ N') :
    HA.tensorMap (a • f) (b • g) = (a * b) • HA.tensorMap f g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  change HA.tensorMapAux (a • f) (b • g) n = (a * b) • HA.tensorMapAux f g n
  refine DirectSum.linearMap_ext R fun ⟨⟨i, j⟩, hij⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  change HA.tensorMapAux (a • f) (b • g) n (HA.tensorIn M N n i j hij (x ⊗ₜ[R] y)) =
    (a * b) • HA.tensorMapAux f g n (HA.tensorIn M N n i j hij (x ⊗ₜ[R] y))
  rw [HA.tensorMapAux_in, HA.tensorMapAux_in]
  change HA.tensorIn M' N' n i j hij ((a • f.f i x) ⊗ₜ[R] (b • g.f j y)) = _
  rw [TensorProduct.smul_tmul_smul, map_smul]

include hlab htr in
/-- The components (6.3.2) as a morphism of the interval diagrams. -/
def relHom (K₁ : KSet X) (K₂ : KSet Y) :
    HA.DiagramHom ((relDiagram A R hA K₁).tensor (relDiagram B R hB K₂))
      (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
        (relDiagram P R hP (productSupport K₁ K₂))) where
  app a b _ := pp a.1 b.1 a.2 b.2 K₁ K₂
  naturality {a b c f} h i l r := by
    change HA.tensorMap
          (transitionWeight A.lab R hA b.1 f.1 • (relTransfer A R a.1 b.1 l.1 i.1 r.1).app K₁)
          (transitionWeight B.lab R hB b.2 f.2 • (relTransfer B R a.2 b.2 l.2 i.2 r.2).app K₂) ≫
        pp c.1 f.1 c.2 f.2 K₁ K₂ =
      pp a.1 b.1 a.2 b.2 K₁ K₂ ≫
        (transitionWeight P.lab R hP (productIndex b.1 b.2)
            (productIndex f.1 f.2) •
          (relTransfer P R (productIndex a.1 a.2) (productIndex b.1 b.2)
            (productIndex_mono l.1 l.2) (productIndex_mono i.1 i.2)
            (productIndex_mono r.1 r.2)).app (productSupport K₁ K₂))
    rw [tensorMap_smul, weight_product A B R hA hB P hP hlab, Linear.smul_comp, Linear.comp_smul,
      htr]

theorem ezC (K₁ : KSet X) (K₂ : KSet Y) :
    HA.EZCommutes (relDiagram A R hA K₁) (relDiagram B R hB K₂) :=
  ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R (Finset ι) (Finset κ) _ _

include hlab htr in
/-- (6.3.1), induced by (6.3.2). -/
def relProd (K₁ : KSet X) (K₂ : KSet Y) :
    HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂) ⟶
      (virtualRel P R hP).obj (productSupport K₁ K₂) :=
  HA.ezArrow (ezC A B R hA hB K₁ K₂) ≫ HA.totalMap (relHom A B R hA hB P hP hlab pp htr K₁ K₂) ≫
    reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
      (relDiagram P R hP (productSupport K₁ K₂))

include hlab htr hres in
theorem relProd_restrict ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄
    (h₂ : L₂.val ⊆ K₂.val) :
    HA.tensorMap ((virtualRel A R hA).res K₁ L₁ h₁) ((virtualRel B R hB).res K₂ L₂ h₂) ≫
        relProd A B R hA hB P hP hlab pp htr L₁ L₂ =
      relProd A B R hA hB P hP hlab pp htr K₁ K₂ ≫ (virtualRel P R hP).res
        (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂) := by
  have hu : HA.DiagramHom.comp (tensorHom (relDiagramRes A R hA K₁ L₁ h₁)
        (relDiagramRes B R hB K₂ L₂ h₂)) (relHom A B R hA hB P hP hlab pp htr L₁ L₂) =
      HA.DiagramHom.comp (relHom A B R hA hB P hP hlab pp htr K₁ K₂)
        (comapHom _ productIndex_strictMono (relDiagramRes P R hP
          (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂))) :=
    HA.DiagramHom.ext _ _ fun a b _ =>
      hres a.1 b.1 a.2 b.2 h₁ h₂
  change HA.tensorMap (HA.totalMap (relDiagramRes A R hA K₁ L₁ h₁))
        (HA.totalMap (relDiagramRes B R hB K₂ L₂ h₂)) ≫ relProd A B R hA hB P hP hlab pp htr L₁ L₂ =
      relProd A B R hA hB P hP hlab pp htr K₁ K₂ ≫ HA.totalMap (relDiagramRes P R
        hP (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
  unfold relProd
  rw [← Category.assoc, ezArrow_natural _ _ (ezC A B R hA hB K₁ K₂) (ezC A B R hA hB L₁ L₂),
    Category.assoc, ← Category.assoc (HA.totalMap _), ← HA.totalMap_comp, hu, HA.totalMap_comp,
    Category.assoc, reindexTotal_natural, Category.assoc, Category.assoc]

end Induced

/-- Pardon Def. 6.3.2 / A.7.5: a natural family (6.3.2) induces (6.3.1), compatibly with
restriction. -/
theorem proved :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
      (_ : P.lab = productLabels A.lab B.lab)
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
            (productSupport_mono h₁ h₂)) := by
  intro X Y _ _ _ _ _ _ ι κ _ _ _ _ d e A B R _ hA hB P hP hlab pp htr hres
  refine ⟨relProd A B R hA hB P hP hlab pp htr, fun K₁ K₂ => ?_,
    fun _ _ h₁ _ _ h₂ => relProd_restrict A B R hA hB P hP hlab pp htr hres h₁ h₂⟩
  refine ⟨ezC A B R hA hB K₁ K₂, relHom A B R hA hB P hP hlab pp htr K₁ K₂,
    fun _ _ _ => rfl, ?_⟩
  change HA.tensorMap (𝟙 (HA.totalDiagram (relDiagram A R hA K₁)))
        (𝟙 (HA.totalDiagram (relDiagram B R hB K₂))) ≫
      relProd A B R hA hB P hP hlab pp htr K₁ K₂ = _
  rw [HA.tensorMap_id, Category.id_comp]
  unfold relProd
  refine congrArg _ (congrArg _ ?_)
  exact (Category.comp_id _).symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced
end
