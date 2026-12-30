import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ProductShift
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.FaceShift
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Pin

/-! Move the virtual dimension shift inside the stratum diagram (Pardon §7.3). -/
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

open scoped TensorProduct
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 500000

theorem unshift_split {S : Type} [PartialOrder S] [Fintype S] (a : ℤ) (F : HA.Diagram R S) :
    totalUnshift a F ≫ totalShift a F = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext F (q - a) _ _ fun p σ y => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  erw [FaceShift.totalUnshift_f_in a F q p σ y, FaceShift.totalShift_f_in a F q p σ]
  have H {B : HA.ComplexOf R} {i j : ℤ} (e : i = j) (z : B.X i) :
      HA.castX B e.symm (HA.castX B e z) = z := by subst j; rfl
  exact congrArg (fun z => HA.flagSumIn F p (q-a) (HA.flagIn F p (q-a+p) σ z))
    (H (B := HA.flagValue F σ) (show q-a+p=q+p-a by omega) y)

theorem normalizeFace {C E C' E' : HA.ComplexOf R} {a c : ℤ} (h : c = a + -1)
    (f : C ⟶ C') (g : E ⟶ E') (p : C ⟶ shiftCx (-1) E) (q : C' ⟶ shiftCx (-1) E')
    (he : f ≫ q = p ≫ shiftMap g (-1)) :
    shiftMap f a ≫ shiftedFace a c h q = shiftedFace a c h p ≫ shiftMap g c := by
  unfold shiftedFace
  rw [Category.assoc, unshift_natural, ← Category.assoc, ← shiftMap_comp, he, shiftMap_comp,
    Category.assoc]

theorem tensorShiftNaturality {C E C' E' : HA.ComplexOf R} (a b : ℤ) (f : C ⟶ C') (g : E ⟶ E') :
    HA.tensorMap (shiftMap f a) (shiftMap g b) ≫ shiftTensor a b C' E' =
      shiftTensor a b C E ≫ shiftMap (HA.tensorMap f g) (a+b) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ⟨⟨i,j⟩,h⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  change shiftTensorAux a b C' E' n (HA.tensorMapAux (shiftMap f a) (shiftMap g b) n
      (HA.tensorIn _ _ n i j h (x ⊗ₜ[R] y))) =
    HA.tensorMapAux f g (n-(a+b)) (shiftTensorAux a b C E n (HA.tensorIn _ _ n i j h (x ⊗ₜ[R] y)))
  rw [HA.tensorMapAux_in, shiftTensorAux_in, shiftTensorAux_in, map_smul, HA.tensorMapAux_in]
  rfl

theorem normalizeProd {C E W C' E' W' : HA.ComplexOf R} {a b c : ℤ} (h : c = a + b + -1)
    (f : C ⟶ C') (g : E ⟶ E') (w : W ⟶ W')
    (p : HA.tensorCx C E ⟶ shiftCx (-1) W) (q : HA.tensorCx C' E' ⟶ shiftCx (-1) W')
    (he : HA.tensorMap f g ≫ q = p ≫ shiftMap w (-1)) :
    HA.tensorMap (shiftMap f a) (shiftMap g b) ≫ shiftedProd a b c h q =
      shiftedProd a b c h p ≫ shiftMap w c := by
  unfold shiftedProd
  rw [← Category.assoc, tensorShiftNaturality, Category.assoc, Category.assoc]
  exact congrArg (shiftTensor a b C E ≫ ·) (normalizeFace h _ _ _ _ he)

def diagFace {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (φ : S → T) (hφ : StrictMono φ) (a c : ℤ) (h : c = a + -1)
    (F : HA.Diagram R S) (G : HA.Diagram R T)
    (p : HA.DiagramHom F (comapDiagram φ hφ (shiftDiagram (-1) G))) :
    HA.DiagramHom (shiftDiagram a F) (comapDiagram φ hφ (shiftDiagram c G)) where
  app x y e := shiftedFace a c h (p.app x y e)
  naturality {x y z w} e i l r := normalizeFace h (F.map e i l r)
    (G.map (hφ.monotone e) (hφ.monotone i) (hφ.monotone l) (hφ.monotone r))
    (p.app x y e) (p.app z w i) (p.naturality e i l r)

def diagProd {S T U : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    [PartialOrder U] [Fintype U]
    (φ : S × T → U) (hφ : StrictMono φ) (a b c : ℤ) (h : c = a + b + -1)
    (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
    (p : HA.DiagramHom (F.tensor G) (comapDiagram φ hφ (shiftDiagram (-1) H))) :
    HA.DiagramHom ((shiftDiagram a F).tensor (shiftDiagram b G))
      (comapDiagram φ hφ (shiftDiagram c H)) where
  app x y e := shiftedProd a b c h (p.app x y e)
  naturality {x y z w} e i l r := normalizeProd h (F.map e.1 i.1 l.1 r.1) (G.map e.2 i.2 l.2 r.2)
    (H.map (hφ.monotone e) (hφ.monotone i) (hφ.monotone l) (hφ.monotone r))
    (p.app x y e) (p.app z w i) (p.naturality e i l r)

theorem diagFace_eq {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (φ : S → T) (hφ : StrictMono φ) (a c : ℤ) (h : c = a + -1)
    (F : HA.Diagram R S) (G : HA.Diagram R T)
    (p : HA.DiagramHom F (comapDiagram φ hφ (shiftDiagram (-1) G))) :
    totalUnshift a F ≫ HA.totalMap (diagFace φ hφ a c h F G p) ≫
        reindexTotal φ hφ (shiftDiagram c G) =
      shiftedFace a c h (HA.totalMap p ≫ reindexTotal φ hφ (shiftDiagram (-1) G) ≫
        totalShift (-1) G) ≫ totalUnshift c G := by
  have ht := FaceShift.comparison φ hφ a (-1) c h F (shiftDiagram a F) G G (shiftDiagram c G)
    (HA.DiagramHom.id _) (HA.DiagramHom.id _) (diagFace φ hφ a c h F G p) p
    (HA.DiagramHom.id G) (by
      intro s u e
      dsimp only [HA.DiagramHom.id, diagFace, shiftedFace]
      erw [shiftMap_id, Category.comp_id, Category.comp_id, Category.id_comp])
  simp only [HA.totalMap_id, shiftMap_id, Category.comp_id] at ht
  simpa only [shiftedFace, Category.assoc] using ht

theorem diagProd_eq {S T U : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    [PartialOrder U] [Fintype U]
    (φ : S × T → U) (hφ : StrictMono φ) (a b c : ℤ) (h : -c = -a + -b + -1)
    (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
    (p : HA.DiagramHom (F.tensor G) (comapDiagram φ hφ (shiftDiagram (-1) H)))
    (ez : HA.EZCommutes F G)
    (ez' : HA.EZCommutes (shiftDiagram (-a) F) (shiftDiagram (-b) G)) :
    HA.tensorMap (totalUnshift (-a) F) (totalUnshift (-b) G) ≫ HA.ezArrow ez' ≫
      HA.totalMap (diagProd φ hφ (-a) (-b) (-c) h F G H p) ≫
        reindexTotal φ hφ (shiftDiagram (-c) H) =
      shiftedProd (-a) (-b) (-c) h (HA.ezArrow ez ≫ HA.totalMap p ≫
        reindexTotal φ hφ (shiftDiagram (-1) H) ≫ totalShift (-1) H) ≫ totalUnshift (-c) H := by
  have ht := ProductShift.comparison φ hφ a b c h F G H H
    (shiftDiagram (-a) F) (shiftDiagram (-b) G) (shiftDiagram (-c) H)
    (HA.DiagramHom.id _) (HA.DiagramHom.id _) (HA.DiagramHom.id _)
    (diagProd φ hφ (-a) (-b) (-c) h F G H p) p (HA.DiagramHom.id H) ez ez' (by
      intro s u t v e i
      dsimp only [HA.DiagramHom.id, diagProd, shiftedProd]
      rw [HA.tensorMap_id, Category.id_comp, shiftMap_id]
      erw [Category.comp_id, Category.comp_id])
  simp only [HA.totalMap_id, shiftMap_id, Category.comp_id] at ht
  simpa only [shiftedProd, Category.assoc] using ht

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
