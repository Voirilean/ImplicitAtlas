import ImplicitAtlas.Specs.Full.VA.VirtualScalars

/-!
The chain-level part of `VirtualComparison` (Pardon, arXiv:1309.2370v6, end of
Definition 4.2.7): every comparison and square of `VirtualComparison` that does not
involve the homotopy colimits `virtualRel` and `virtualAbs`. The fields are copied
verbatim from `VirtualComparison`.
-/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

/-- The comparisons of the obstruction and partial complexes of Definition 4.2.7 with
their versions over `T`, with their formulas and squares. -/
structure PartialVirtualComparison (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (T : Type) [CommRing T] [Algebra R T] where
  orient : ∀ I : Finset ι, OrientationCoeff A.lab I R T
  /-- The obstruction complexes (4.2.3). -/
  obsIso : ∀ I : Finset ι,
    DR.extendComplex T (vectorMinus R A.lab I) ≅ vectorMinus T A.lab I
  obsIso_formula : ∀ (I : Finset ι) (n : ℕ) (z : (vectorChains R A.lab I).X n),
    IsTwistedCoeff ({0}ᶜ : Set (GA.E A.lab I)) (orient I)
      (vectorAction R A.lab I) (vectorAction T A.lab I) n z
      ((vectorMinusIso T A.lab I n).hom
        (scalarImage (obsIso I).hom _ ((vectorMinusIso R A.lab I n).inv z)))
  /-- The relative partial cochains (4.2.4). -/
  rel : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendComplex T ((partialRel A R I J).obj K) ≅ (partialRel A T I J).obj K
  rel_formula : ∀ (I J : Finset ι) (K : KSet X) (n : ℕ) (z : (twistedChains A R I J K).X n),
    IsTwistedCoeff (supp A I J K)ᶜ (orient Finset.univ)
      (deformChainAct A R I J K) (deformChainAct A T I J K) n z
      ((partialRelIso A T I J K n).hom
        (scalarImage (rel I J K).hom _ ((partialRelIso A R I J K n).inv z)))
  /-- The boundary cochains of (4.2.5). -/
  bd : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendComplex T ((boundaryK A R I J).obj K) ≅ (boundaryK A T I J).obj K
  bd_formula : ∀ (I J : Finset ι) (K : KSet X) (n : ℕ) (z : (boundaryChains A R I J K).X n),
    IsTwistedCoeff (boundarySupport A I J K)ᶜ (orient Finset.univ)
      (boundaryChainAct A R I J K) (boundaryChainAct A T I J K) n z
      ((boundaryKIso A T I J K n).hom
        (scalarImage (bd I J K).hom _ ((boundaryKIso A R I J K n).inv z)))
  /-- The absolute partial cochains, the cone (4.2.5). -/
  abs : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendComplex T ((partialAbs A R I J).obj K) ≅ (partialAbs A T I J).obj K
  abs_formula : ∀ (I J : Finset ι) (K : KSet X) (q : ℤ)
    (x : ((boundaryK A R I J).obj K).X (q+1)) (y : ((partialRel A R I J).obj K).X q),
    (scalarImage (abs I J K).hom q
        (((x, y) : ↥(((boundaryK A R I J).obj K).X (q+1)) ×
          ↥(((partialRel A R I J).obj K).X q))) : ((partialAbs A T I J).obj K).X q) =
      ((scalarImage (bd I J K).hom (q+1) x, scalarImage (rel I J K).hom q y) :
        ↥(((boundaryK A T I J).obj K).X (q+1)) × ↥(((partialRel A T I J).obj K).X q))
  rel_res : ∀ (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((partialRel A R I J).res K L k) ≫ (rel I J L).hom =
      (rel I J K).hom ≫ (partialRel A T I J).res K L k
  bd_res : ∀ (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((boundaryK A R I J).res K L k) ≫ (bd I J L).hom =
      (bd I J K).hom ≫ (boundaryK A T I J).res K L k
  abs_res : ∀ (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1),
    DR.extendMap T ((partialAbs A R I J).res K L k) ≫ (abs I J L).hom =
      (abs I J K).hom ≫ (partialAbs A T I J).res K L k
  rel_transfer : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X),
    DR.extendMap T ((relTransfer A R I J a b c).app K) ≫ (rel I' J' K).hom =
      (rel I J K).hom ≫ (relTransfer A T I J a b c).app K
  abs_transfer : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X),
    DR.extendMap T ((absTransfer A R I J a b c).app K) ≫ (abs I' J' K).hom =
      (abs I J K).hom ≫ (absTransfer A T I J a b c).app K
  bd_transfer : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X),
    DR.extendMap T ((boundaryTransfer A R I J a b c).app K) ≫ (bd I' J' K).hom =
      (bd I J K).hom ≫ (boundaryTransfer A T I J a b c).app K
  boundary_arrow : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendMap T ((boundaryArrow A R I J).app K) ≫ (rel I J K).hom =
      (bd I J K).hom ≫ (boundaryArrow A T I J).app K
  partial_incl : ∀ (I J : Finset ι) (K : KSet X),
    DR.extendMap T ((partialIncl A R I J).app K) ≫ (abs I J K).hom =
      (rel I J K).hom ≫ (partialIncl A T I J).app K
  partial_push : ∀ (I J : Finset ι) (q : ℤ)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d + q)),
    scalarImage (obsIso Finset.univ).hom q (((partialPush A R I J).f q).hom x) =
      ((partialPush A T I J).f q).hom
        (scalarImage (rel I J (fullSupport X)).hom (d + q) x)

/-- Forget the two homotopy colimit comparisons. -/
def VirtualComparison.toPartial {A : GA.Atlas X ι d} {R : Type} [CommRing R]
    {h : GA.UnitsAt A.lab R} {T : Type} [CommRing T] [Algebra R T]
    (b : VirtualComparison A R h T) : PartialVirtualComparison A R T where
  orient := b.orient
  obsIso := b.obsIso
  obsIso_formula := b.obsIso_formula
  rel := b.rel
  rel_formula := b.rel_formula
  bd := b.bd
  bd_formula := b.bd_formula
  abs := b.abs
  abs_formula := b.abs_formula
  rel_res := b.rel_res
  bd_res := b.bd_res
  abs_res := b.abs_res
  rel_transfer := b.rel_transfer
  abs_transfer := b.abs_transfer
  bd_transfer := b.bd_transfer
  boundary_arrow := b.boundary_arrow
  partial_incl := b.partial_incl
  partial_push := b.partial_push

end ImplicitAtlas.Full.VA
end
