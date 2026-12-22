import ImplicitAtlas.Impl.Full.VA.BoundaryPartial.Boundary
import ImplicitAtlas.Impl.Full.VA.BoundaryPartial.Cone

/-! Pardon, Definition 4.2.5, equations (4.2.5), (4.2.6), (4.2.8).
The support on the boundary is a preimage, so inclusion defines a map
of relative pairs. Both terms have the full atlas coefficient line. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

def rawBoundaryIncl (K : KSet X) :
    HA.singularPair R (boundarySupport A I J K)ᶜ ⟶ HA.singularPair R (supp A I J K)ᶜ :=
  HA.pairMap R _ _ ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hx => hx)

theorem rawBoundaryIncl_equivariant (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    boundaryChainAct A R I J K g ≫ rawBoundaryIncl A R I J K =
      rawBoundaryIncl A R I J K ≫ deformChainAct A R I J K g := by
  unfold boundaryChainAct rawBoundaryIncl deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

def boundaryChainIncl (K : KSet X) :
    boundaryChains A R I J K ⟶ twistedChains A R I J K :=
  fixedMap R A.lab Finset.univ _ (boundaryChainAct A R I J K) _ (deformChainAct A R I J K)
    (rawBoundaryIncl A R I J K) (rawBoundaryIncl_equivariant A R I J K)

theorem boundaryChainIncl_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    boundaryRestrict A R I J K L h ≫ boundaryChainIncl A R I J L =
      boundaryChainIncl A R I J K ≫ twistedRestrict A R I J K L h := by
  unfold boundaryRestrict boundaryChainIncl twistedRestrict
  rw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold boundaryRawRestrict rawBoundaryIncl rawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

def boundaryArrow : HA.KArrow (boundaryK A R I J) (partialRel A R I J) where
  app K := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (boundaryChainIncl A R I J K)
  naturality K L h := by
    dsimp only [boundaryK, partialRel]
    rw [← Functor.map_comp, ← Functor.map_comp, boundaryChainIncl_res]

/-- (4.2.5). The cone shifts the boundary summand, and only that summand. -/
def partialAbs : HA.KComplex R X := HA.kCone (boundaryArrow A R I J)

/-- The first coordinate at q comes from chain degree m - 1 - q. -/
def partialAbs_boundaryIso (K : KSet X) (n : ℕ) :
    ((boundaryK A R I J).obj K).X
      (d + (GA.dimE A.lab Finset.univ : ℤ) - 1 - (n : ℤ) + 1) ≅
      (boundaryChains A R I J K).X n :=
  eqToIso (congrArg ((boundaryK A R I J).obj K).X (by
    show d + (GA.dimE A.lab Finset.univ : ℤ) - 1 - (n : ℤ) + 1 =
      d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ)
    omega)) ≪≫ boundaryKIso A R I J K n

theorem partialAbs_d (K : KSet X) (q : ℤ)
    (x : ((boundaryK A R I J).obj K).X (q+1)) (y : ((partialRel A R I J).obj K).X q) :
    ((partialAbs A R I J).obj K).d q (q+1) (x,y) =
      ((-((boundaryK A R I J).obj K).d (q+1) (q+1+1) x,
      ((boundaryArrow A R I J).app K).f (q+1) x + ((partialRel A R I J).obj K).d q (q+1) y) :
      ↥(((boundaryK A R I J).obj K).X (q+1+1)) × ↥(((partialRel A R I J).obj K).X (q+1))) := by
  dsimp only [partialAbs, HA.kCone]
  rw [HA.cone_d]
  refine Eq.trans (HA.coneD_apply ((boundaryArrow A R I J).app K) q x y) ?_
  rw [HA.shiftSign_one, neg_one_smul]

/-- (4.2.6), natural over compacta. -/
def partialIncl : HA.KArrow (partialRel A R I J) (partialAbs A R I J) :=
  BoundaryPartial.incl (boundaryArrow A R I J)

variable {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)

theorem boundaryChain_square (K : KSet X) :
    boundaryChainTransfer A R I J a b c K ≫ boundaryChainIncl A R I' J' K =
      boundaryChainIncl A R I J K ≫ twistedTransfer A R I J a b c K := by
  unfold boundaryChainTransfer boundaryChainIncl twistedTransfer
  rw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold boundaryRawTransfer rawBoundaryIncl rawTransfer
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem boundary_square (K : KSet X) :
    (boundaryTransfer A R I J a b c).app K ≫ (boundaryArrow A R I' J').app K =
      (boundaryArrow A R I J).app K ≫ (relTransfer A R I J a b c).app K := by
  dsimp only [boundaryTransfer, boundaryArrow, relTransfer]
  rw [← Functor.map_comp, ← Functor.map_comp, boundaryChain_square]

/-- The unscaled map (4.2.8) on the two summands of (4.2.5). -/
def absTransfer : HA.KArrow (partialAbs A R I J) (partialAbs A R I' J') :=
  BoundaryPartial.square (boundaryArrow A R I J) (boundaryArrow A R I' J')
    (boundaryTransfer A R I J a b c) (relTransfer A R I J a b c)
    (boundary_square A R I J a b c)

theorem partialIncl_apply (K : KSet X) (q : ℤ) (y : ((partialRel A R I J).obj K).X q) :
    ((partialIncl A R I J).app K).f q y =
      ((0,y) : ↥(((boundaryK A R I J).obj K).X (q+1)) × ↥(((partialRel A R I J).obj K).X q)) :=
  HA.coneIncl_apply ((boundaryArrow A R I J).app K) q y

theorem partialIncl_injective (K : KSet X) (q : ℤ) :
    Function.Injective (((partialIncl A R I J).app K).f q) := by
  intro x y h
  exact congrArg (fun z : ↥(((boundaryK A R I J).obj K).X (q+1)) ×
      ↥(((partialRel A R I J).obj K).X q) => z.2) h

theorem absTransfer_apply (K : KSet X) (q : ℤ)
    (x : ((boundaryK A R I J).obj K).X (q+1)) (y : ((partialRel A R I J).obj K).X q) :
    ((absTransfer A R I J a b c).app K).f q (x,y) =
      ((((boundaryTransfer A R I J a b c).app K).f (q+1) x,
        ((relTransfer A R I J a b c).app K).f q y) :
        ↥(((boundaryK A R I' J').obj K).X (q+1)) × ↥(((partialRel A R I' J').obj K).X q)) := rfl

theorem incl_transfer (K : KSet X) :
    (partialIncl A R I J).app K ≫ (absTransfer A R I J a b c).app K =
      (relTransfer A R I J a b c).app K ≫ (partialIncl A R I' J').app K :=
  BoundaryPartial.incl_square _ _ _ _ (boundary_square A R I J a b c) K

theorem absTransfer_id (h : I ⊆ J) :
    absTransfer A R I J (Finset.Subset.refl I) h (Finset.Subset.refl J) =
      HA.KArrow.id (partialAbs A R I J) :=
  BoundaryPartial.square_id _ _ _ _ (boundaryTransfer_id A R I J h) (relTransfer_id A R I J h)

theorem absTransfer_comp {I'' J'' : Finset ι}
    (a' : I' ⊆ I'') (b' : I'' ⊆ J'') (c' : J'' ⊆ J') :
    HA.KArrow.comp (absTransfer A R I J a b c) (absTransfer A R I' J' a' b' c') =
      absTransfer A R I J (a.trans a') b' (c'.trans c) :=
  BoundaryPartial.square_comp _ _ _ _ _ _ _ _ _ _ _ _
    (boundaryTransfer_comp A R I J a b c a' b' c') (relTransfer_comp A R I J a b c a' b' c')

end ImplicitAtlas.Full.VA
end
