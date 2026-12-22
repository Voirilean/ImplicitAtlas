import ImplicitAtlas.Specs.Full.VA.ExteriorDeformationProduct

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) :
    HA.tensorCx ((partialRel (A.restrict S g) R I J).obj K) (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶ (partialRel A R (GA.upSet S I) (GA.upSet S J)).obj K := by
  exact adjoinRel A R S g I J e K
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((partialRel (A.restrict S g) R I J).res K L u) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinRel A R S g I J e L = adjoinRel A R S g I J e K ≫
      (partialRel A R (GA.upSet S I) (GA.upSet S J)).res K L u := by
  exact adjoinRel_res A R S g I J e K L u
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (I' J' : Finset ↥S) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) :
    HA.tensorMap ((relTransfer (A.restrict S g) R I J a b c).app K) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinRel A R S g I' J' b K = adjoinRel A R S g I J e K ≫
      (relTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a) (GA.upSet_subset b) (GA.upSet_subset c)).app K := by
  exact adjoinRel_transfer A R S g I J e K I' J' a b c
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) :
    HA.tensorCx ((boundaryK (A.restrict S g) R I J).obj K) (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) ⟶ (boundaryK A R (GA.upSet S I) (GA.upSet S J)).obj K := by
  exact adjoinEdge A R S g I J e K
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (L : KSet X) (u : L.1 ⊆ K.1) :
    HA.tensorMap ((boundaryK (A.restrict S g) R I J).res K L u) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinEdge A R S g I J e L = adjoinEdge A R S g I J e K ≫
      (boundaryK A R (GA.upSet S I) (GA.upSet S J)).res K L u := by
  exact adjoinEdge_res A R S g I J e K L u
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) (I' J' : Finset ↥S) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) :
    HA.tensorMap ((boundaryTransfer (A.restrict S g) R I J a b c).app K) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫
      adjoinEdge A R S g I' J' b K = adjoinEdge A R S g I J e K ≫
      (boundaryTransfer A R (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset a) (GA.upSet_subset b) (GA.upSet_subset c)).app K := by
  exact adjoinEdge_transfer A R S g I J e K I' J' a b c
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) :
    adjoinEdge A R S g I J e K ≫ (boundaryArrow A R (GA.upSet S I) (GA.upSet S J)).app K =
      HA.tensorMap ((boundaryArrow (A.restrict S g) R I J).app K) (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) ≫ adjoinRel A R S g I J e K := by
  exact adjoin_boundary A R S g I J e K
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) :
    ∃ (hk : (d + (GA.dimE A.lab Finset.univ : ℤ)) = (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) + (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) (hf : Set.MapsTo (extendDeformation A S g I J e) (HA.relativeShuffleSet (supp (A.restrict S g) I J K)ᶜ ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ),
      ∀ (p q : ℕ) (x : (twistedChains (A.restrict S g) R I J K).X p) (y : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q),
      fixedVal R A.lab Finset.univ _ (deformChainAct A R (GA.upSet S I) (GA.upSet S J) K) (p+q)
       ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R (GA.upSet S I) (GA.upSet S J) K) (p+q)).hom
         ((adjoinRel A R S g I J e K).f ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ))
           (HA.tensorIn ((HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj (twistedChains (A.restrict S g) R I J K)) ((HA.regradeFunctor R (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).obj (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
             ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ)) ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) - (p:ℤ)) ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ)) (by omega)
             (((HA.regradeIso R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) (twistedChains (A.restrict S g) R I J K) p).inv x) ⊗ₜ[R] ((HA.regradeIso R (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).inv y))))) =
        HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) * ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ))) •
          TensorProduct.map ((HA.pairMap R _ _ (extendDeformation A S g I J e) hf).f (p+q)).hom
            (LinearMap.id (M := Module.Dual R (GA.ObsLine A.lab Finset.univ R)))
            (adjoinRaw A.lab R S (supp (A.restrict S g) I J K)ᶜ p q
              (fixedVal R (A.restrict S g).lab Finset.univ _ (deformChainAct (A.restrict S g) R I J K) p x)
              (fixedVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q y)) := by
  exact adjoinRel_component A R S g I J e K
example (A : GA.Atlas X ι d) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X) :
    ∃ (hk : (d + (GA.dimE A.lab Finset.univ : ℤ)) = (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) + (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)) (hf : Set.MapsTo ((⟨fun z => ⟨extendDeformation A S g I J e (z.1.val,z.2), z.1.property⟩, by fun_prop⟩ : C(↥(boundaryPart (A.restrict S g) I J) × GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι), ↥(boundaryPart A (GA.upSet S I) (GA.upSet S J))))) (HA.relativeShuffleSet (boundarySupport (A.restrict S g) I J K)ᶜ ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) (boundarySupport A (GA.upSet S I) (GA.upSet S J) K)ᶜ),
      ∀ (p q : ℕ) (x : (boundaryChains (A.restrict S g) R I J K).X p) (y : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q),
      fixedVal R A.lab Finset.univ _ (boundaryChainAct A R (GA.upSet S I) (GA.upSet S J) K) (p+q)
       ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ)) (boundaryChains A R (GA.upSet S I) (GA.upSet S J) K) (p+q)).hom
         ((adjoinEdge A R S g I J e K).f ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ))
           (HA.tensorIn ((HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj (boundaryChains (A.restrict S g) R I J K)) ((HA.regradeFunctor R (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).obj (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
             ((d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p+q : ℕ) : ℤ)) ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) - (p:ℤ)) ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ)) (by omega)
             (((HA.regradeIso R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) (boundaryChains (A.restrict S g) R I J K) p).inv x) ⊗ₜ[R] ((HA.regradeIso R (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).inv y))))) =
        HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) * ((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q:ℤ))) •
          TensorProduct.map ((HA.pairMap R _ _ ((⟨fun z => ⟨extendDeformation A S g I J e (z.1.val,z.2), z.1.property⟩, by fun_prop⟩ : C(↥(boundaryPart (A.restrict S g) I J) × GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι), ↥(boundaryPart A (GA.upSet S I) (GA.upSet S J))))) hf).f (p+q)).hom
            (LinearMap.id (M := Module.Dual R (GA.ObsLine A.lab Finset.univ R)))
            (adjoinRaw A.lab R S (boundarySupport (A.restrict S g) I J K)ᶜ p q
              (fixedVal R (A.restrict S g).lab Finset.univ _ (boundaryChainAct (A.restrict S g) R I J K) p x)
              (fixedVal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q y)) := by
  exact adjoinEdge_component A R S g I J e K

end ImplicitAtlas.Full.VA
end
