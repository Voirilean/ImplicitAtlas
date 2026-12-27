import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Specs.Full.VA.VectorFundamental
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.AtlasTransport
import ImplicitAtlas.Impl.Full.VA.VirtualTotal.Product
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Main

open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem verify_XT3_FLOER_CYCLE_PRODUCT :
    (∀ l : IndexLabel, CycleProduct.unitLabels l =
      ({ Γ := fun _ => l.Γ, group := fun _ => l.group, finiteGroup := fun _ => l.finiteGroup,
         E := fun _ => l.E, normed := fun _ => l.normed, normedSpace := fun _ => l.normedSpace,
         finiteDimensional := fun _ => l.finiteDimensional, ρ := fun _ => l.ρ } :
        GA.Labels.{0, 0} Unit)) ∧
    ∀ (R : Type) [CommRing R],
      (∀ (ι : Type) [DecidableEq ι] (L : GA.Labels.{0, 0} ι) (I : Finset ι)
          (x : (vectorMinus R L I).X 0),
        CycleProduct.IsFund R L I x ↔
          ((vectorMinus R L I).d 0 1).hom x = 0 ∧
          ∃ c : (vectorChains R L I).cycles (GA.dimE L I),
            ((vectorChains R L I).iCycles (GA.dimE L I)).hom c =
              (vectorMinusIso R L I (GA.dimE L I)).hom.hom
                (HA.castX (vectorMinus R L I)
                  (show (0 : ℤ) = (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) by omega) x) ∧
            IsVectorFundamental R L I (((vectorChains R L I).homologyπ (GA.dimE L I)).hom c)) ∧
      ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι)
        (s : (i : ι) → (vectorMinus R (CycleProduct.unitLabels (labelAt L i))
            (Finset.univ : Finset Unit)).X 0),
        (GA.UnitsAt L R → ∀ I : Finset ι,
          (∀ i ∈ I, CycleProduct.IsFund R (CycleProduct.unitLabels (labelAt L i))
              Finset.univ (s i)) →
            CycleProduct.IsFund R L I (CycleProduct.cycleProd R L s I)) ∧
        (∀ (i : ι) (ψ : AugmentedFlow.FinIso (CycleProduct.unitLabels (labelAt L i))
              (Finset.univ : Finset Unit) L {i}),
          (∀ (a : (Finset.univ : Finset Unit))
              (g : (CycleProduct.unitLabels (labelAt L i)).Γ a.val), HEq (ψ.gam a g) g) →
          (∀ (a : (Finset.univ : Finset Unit))
              (v : (CycleProduct.unitLabels (labelAt L i)).E a.val), HEq (ψ.obs a v) v) →
          CycleProduct.cycleProd R L s {i} =
            ((AugmentedFlow.vectorTransport ψ R).f 0).hom (s i)) ∧
        (∀ (κ : Type) [DecidableEq κ] [Fintype κ] (M : GA.Labels.{0, 0} κ) (I : Finset ι)
            (K : Finset κ) (ψ : AugmentedFlow.FinIso L I M K),
          (∀ a : I, labelAt M (ψ.idx a).val = labelAt L a.val) →
          (∀ (a : I) (g : L.Γ a.val), HEq (ψ.gam a g) g) →
          (∀ (a : I) (v : L.E a.val), HEq (ψ.obs a v) v) →
          ∀ s' : (j : κ) → (vectorMinus R (CycleProduct.unitLabels (labelAt M j))
              (Finset.univ : Finset Unit)).X 0,
            (∀ a : I, HEq (s' (ψ.idx a).val) (s a.val)) →
            ((AugmentedFlow.vectorTransport ψ R).f 0).hom (CycleProduct.cycleProd R L s I) =
              CycleProduct.cycleProd R M s' K) ∧
        (∀ (S : Set ι) [Fintype ↥S],
          ((vectorProduct R L S).f 0).hom
              (HA.tensorIn _ _ 0 0 0 (add_zero 0)
                (CycleProduct.cycleProd R (L.restrict S) (fun a => s a.val) Finset.univ ⊗ₜ[R]
                  CycleProduct.cycleProd R L s (Finset.univ \ GA.upSet S Finset.univ))) =
            CycleProduct.cycleProd R L s Finset.univ) :=
  CycleProduct.proved
