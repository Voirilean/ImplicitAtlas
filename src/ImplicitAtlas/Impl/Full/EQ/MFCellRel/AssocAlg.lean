import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdFormal
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.EZAssoc

/-! Pardon, arXiv:1309.2370v6, §7.3: homotopy colimit bookkeeping for the associativity of the
product maps. The identity of total complexes follows from the identity of diagrams on every
triple of terms. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-- The associator of tensor complexes is natural, in the inverse direction. -/
theorem assocIso_inv_natural {A A' B B' C C' : HA.ComplexOf R} (f : A ⟶ A') (g : B ⟶ B')
    (c : C ⟶ C') :
    (assocIso A B C).inv ≫ HA.tensorMap (HA.tensorMap f g) c =
      HA.tensorMap f (HA.tensorMap g c) ≫ (assocIso A' B' C').inv := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  show HA.tensorMapAux (HA.tensorMap f g) c n (bwdAux A B C n w) =
    bwdAux A' B' C' n (HA.tensorMapAux f (HA.tensorMap g c) n w)
  exact (bwdAux_natural f g c n w).symm

/-- Associativity of the product maps on total complexes, from associativity on diagrams. -/
theorem prodA_abstract {SA SB SC SI SJ : Type} [PartialOrder SA] [Fintype SA] [PartialOrder SB]
    [Fintype SB] [PartialOrder SC] [Fintype SC] [PartialOrder SI] [Fintype SI] [PartialOrder SJ]
    [Fintype SJ] {κ : Type} {X : κ → Type} [∀ i, PartialOrder (X i)] [∀ i, Fintype (X i)]
    (G : ∀ i, HA.Diagram R (X i))
    {F₁ : HA.Diagram R SA} {F₂ : HA.Diagram R SB} {F₃ : HA.Diagram R SC} {U : HA.Diagram R SI}
    {V : HA.Diagram R SJ} (t t' : κ) (ht : t = t') (i : SA × SB → SI) (hi : StrictMono i)
    (j : SI × SC → X t) (hj : StrictMono j) (k : SB × SC → SJ) (hk : StrictMono k)
    (l : SA × SJ → X t') (hl : StrictMono l)
    (a : HA.DiagramHom (F₁.tensor F₂) (comapDiagram i hi U))
    (b : HA.DiagramHom (U.tensor F₃) (comapDiagram j hj (G t)))
    (c : HA.DiagramHom (F₂.tensor F₃) (comapDiagram k hk V))
    (d : HA.DiagramHom (F₁.tensor V) (comapDiagram l hl (G t')))
    (za : HA.EZCommutes F₁ F₂) (zb : HA.EZCommutes U F₃) (zc : HA.EZCommutes F₂ F₃)
    (zd : HA.EZCommutes F₁ V) (r : R)
    (hs : ∀ x y z, HEq (j (i (x, y), z)) (l (x, k (y, z))))
    (hm : ∀ (x x' : SA) (y y' : SB) (z z' : SC) (u : x ≤ x') (v : y ≤ y') (w : z ≤ z'),
      HEq ((assocIso (F₁.obj x x' u) (F₂.obj y y' v) (F₃.obj z z' w)).inv ≫
          HA.tensorMap (a.app (x, y) (x', y') ⟨u, v⟩) (𝟙 _) ≫
            b.app (i (x, y), z) (i (x', y'), z') ⟨hi.monotone ⟨u, v⟩, w⟩)
        (r • (HA.tensorMap (𝟙 _) (c.app (y, z) (y', z') ⟨v, w⟩) ≫
          d.app (x, k (y, z)) (x', k (y', z')) ⟨u, hk.monotone ⟨v, w⟩⟩))) :
    HEq (HA.tensorMap (HA.ezArrow za ≫ HA.totalMap a ≫ reindexTotal i hi U)
          (𝟙 (HA.totalDiagram F₃)) ≫
        HA.ezArrow zb ≫ HA.totalMap b ≫ reindexTotal j hj (G t))
      (r • ((assocIso (HA.totalDiagram F₁) (HA.totalDiagram F₂) (HA.totalDiagram F₃)).hom ≫
        HA.tensorMap (𝟙 _) (HA.ezArrow zc ≫ HA.totalMap c ≫ reindexTotal k hk V) ≫
          HA.ezArrow zd ≫ HA.totalMap d ≫ reindexTotal l hl (G t'))) := by
  subst ht
  have h := ImplicitAtlas.Full.FA.AugmentedCoherence.FM.ezTriple F₁ F₂ F₃ U V (G t) i hi j hj
    k hk l hl a b c (smulHom r d) za zb zc zd (fun x y z => eq_of_heq (hs x y z))
    (fun x x' y y' z z' u v w =>
      (hm x x' y y' z z' u v w).trans (heq_of_eq (Linear.comp_smul _ _ _ _ _ _).symm))
  refine heq_of_eq (h.trans ?_)
  rw [totalMap_smulHom]
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- The identity required of the diagram maps, from the identity of the chain maps on the
terms. -/
theorem assoc_obj_heq {K : Type} (B1 B2 : K → HA.ComplexOf R) (iso : ∀ k, B1 k ≅ B2 k)
    {A cA Bo cB C cC U cU V cV : HA.ComplexOf R}
    (iA : A ≅ cA) (iB : Bo ≅ cB) (iC : C ≅ cC) (iU : U ≅ cU) (iV : V ≅ cV)
    (F12 : HA.tensorCx cA cB ⟶ cU) (F23 : HA.tensorCx cB cC ⟶ cV)
    {k k' : K} (hk : k = k') (F3 : HA.tensorCx cU cC ⟶ B2 k) (F1 : HA.tensorCx cA cV ⟶ B2 k')
    (r : R)
    (hfg : HEq (HA.tensorMap F12 (𝟙 cC) ≫ F3)
      (r • ((assocIso cA cB cC).hom ≫ HA.tensorMap (𝟙 cA) F23 ≫ F1))) :
    HEq ((assocIso A Bo C).inv ≫
        HA.tensorMap (HA.tensorMap iA.hom iB.hom ≫ F12 ≫ iU.inv) (𝟙 C) ≫
          (HA.tensorMap iU.hom iC.hom ≫ F3 ≫ (iso k).inv))
      (r • (HA.tensorMap (𝟙 A) (HA.tensorMap iB.hom iC.hom ≫ F23 ≫ iV.inv) ≫
        (HA.tensorMap iA.hom iV.hom ≫ F1 ≫ (iso k').inv))) := by
  subst hk
  have e := eq_of_heq hfg
  refine heq_of_eq ?_
  have t1 : HA.tensorMap (HA.tensorMap iA.hom iB.hom ≫ F12 ≫ iU.inv) (𝟙 C) ≫
        HA.tensorMap iU.hom iC.hom =
      HA.tensorMap (HA.tensorMap iA.hom iB.hom) iC.hom ≫ HA.tensorMap F12 (𝟙 cC) := by
    rw [← HA.tensorMap_comp, ← HA.tensorMap_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have t2 : HA.tensorMap (𝟙 A) (HA.tensorMap iB.hom iC.hom ≫ F23 ≫ iV.inv) ≫
        HA.tensorMap iA.hom iV.hom =
      HA.tensorMap iA.hom (HA.tensorMap iB.hom iC.hom) ≫ HA.tensorMap (𝟙 cA) F23 := by
    rw [← HA.tensorMap_comp, ← HA.tensorMap_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  rw [← Category.assoc (HA.tensorMap (𝟙 A) (HA.tensorMap iB.hom iC.hom ≫ F23 ≫ iV.inv)), t2,
    ← Category.assoc (HA.tensorMap (HA.tensorMap iA.hom iB.hom ≫ F12 ≫ iU.inv) (𝟙 C)), t1]
  simp only [Category.assoc]
  rw [← Category.assoc (assocIso A Bo C).inv, assocIso_inv_natural, Category.assoc,
    ← Category.assoc (HA.tensorMap F12 (𝟙 cC)) F3, e]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc]

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
