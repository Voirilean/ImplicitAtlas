import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.FlagsSquare
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)

/-- Naturality on all augmented virtual terms, including simultaneous
changes of both lower and both upper endpoints. -/
theorem virtual_natural (pin : ProductInput data d) : ProductCoherent pin := by
  refine ⟨fun {a b c e a' b' c' e'} h i l r h' i' l' r' => ?_⟩
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ⟨⟨m,k⟩,hmk⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  let f := relMap data X h i l r
  let g := relMap data Y h' i' l' r'
  let w := relMap data T (prodStratum_mono D.X d h h') (prodStratum_mono D.X d i i')
    (prodStratum_mono D.X d l l') (prodStratum_mono D.X d r r')
  change ((prodComp pin i i').f n).hom (HA.tensorMapAux f g n
      (HA.tensorIn _ _ n m k hmk (x ⊗ₜ[R] y))) =
    (w.f (n-(-1))).hom (((prodComp pin h h').f n).hom (HA.tensorIn _ _ n m k hmk (x ⊗ₜ[R] y)))
  rw [HA.tensorMapAux_in]
  induction x using DirectSum.induction_on with
  | H_zero => simp only [map_zero,TensorProduct.zero_tmul]
  | H_plus u v hu hv => simp only [map_add,TensorProduct.add_tmul,hu,hv]
  | H_basic p u =>
    induction u using DirectSum.induction_on with
    | H_zero => simp only [map_zero,TensorProduct.zero_tmul]
    | H_plus u v hu hv => simp only [map_add,TensorProduct.add_tmul,hu,hv]
    | H_basic σ x =>
      induction y using DirectSum.induction_on with
      | H_zero => simp only [map_zero,TensorProduct.tmul_zero]
      | H_plus u v hu hv => simp only [map_add,TensorProduct.tmul_add,hu,hv]
      | H_basic q v =>
        induction v using DirectSum.induction_on with
        | H_zero => simp only [map_zero,TensorProduct.tmul_zero]
        | H_plus u v hu hv => simp only [map_add,TensorProduct.tmul_add,hu,hv]
        | H_basic τ y =>
          exact flags_square data d pin h i l r h' i' l' r' σ τ m k n hmk x y

/-- Pardon §7.3, Definitions 7.3.2–3. Product naturality for the two
prescribed chain-level diagrams, for every fixed product input. -/
theorem productNatural :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R)
      {T U V : FlowTriple P} (d : ProdDatum T U V) (pin : AugmentedFlow.ProductInput data d),
      AugmentedFlow.ProductCoherent pin ∧ AugmentedFlow.ObsProdCoherent data pin := by
  intro Z P D A hf R hr data T U V d pin
  exact ⟨virtual_natural data d pin, obstruction data d pin⟩
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
