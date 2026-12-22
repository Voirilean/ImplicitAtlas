import ImplicitAtlas.Impl.Full.VA.RelativePartial.Basic

/-! Pardon, Definition 4.2.5. Relative partial virtual cochains on compacta,
with the unscaled structure maps for a fixed finite atlas. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

def twistedRestrict (K L : KSet X) (h : L.1 ⊆ K.1) :
    twistedChains A R I J K ⟶ twistedChains A R I J L :=
  fixedMap R A.lab Finset.univ _ (deformChainAct A R I J K)
    _ (deformChainAct A R I J L) (rawRestrict A R I J K L h)
    (rawRestrict_equivariant A R I J K L h)

theorem twistedRestrict_id (K : KSet X) :
    twistedRestrict A R I J K K (Set.Subset.refl _) = 𝟙 _ := by
  refine Eq.trans ?_ (fixedMap_id R A.lab Finset.univ _ (deformChainAct A R I J K))
  apply RelativePartial.fixedCongr
  exact HA.pairMap_id R (supp A I J K)ᶜ (fun _ h => h)

theorem twistedRestrict_comp (K L M : KSet X) (h : L.1 ⊆ K.1) (k : M.1 ⊆ L.1) :
    twistedRestrict A R I J K L h ≫ twistedRestrict A R I J L M k =
      twistedRestrict A R I J K M (k.trans h) := by
  unfold twistedRestrict
  rw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawRestrict
  rw [HA.pairMap_comp]
  rfl

/-- (4.2.4). Degree q corresponds to chain degree d + dim E - q. -/
def partialRel : HA.KComplex R X where
  obj K := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
    (twistedChains A R I J K)
  res K L h := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (twistedRestrict A R I J K L h)
  res_id K := by
    dsimp only
    rw [twistedRestrict_id, CategoryTheory.Functor.map_id]
  res_comp K L M h k := by
    dsimp only
    rw [← Functor.map_comp, twistedRestrict_comp]

theorem partialRel_obj (K : KSet X) :
    (partialRel A R I J).obj K =
      ((chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).extendFunctor (ModuleCat.{0} R)).obj
        (twistedChains A R I J K) := rfl

def partialRelIso (K : KSet X) (n : ℕ) :
    ((partialRel A R I J).obj K).X (d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ)) ≅
      (twistedChains A R I J K).X n :=
  HA.regradeIso R _ (twistedChains A R I J K) n

theorem partialRel_zero (K : KSet X) (q : ℤ) (h : d + (GA.dimE A.lab Finset.univ : ℤ) < q) :
    Limits.IsZero (((partialRel A R I J).obj K).X q) :=
  HA.regrade_isZero_of_lt R _ q (twistedChains A R I J K) h

variable {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)

def twistedTransfer (K : KSet X) :
    twistedChains A R I J K ⟶ twistedChains A R I' J' K :=
  fixedMap R A.lab Finset.univ _ (deformChainAct A R I J K) _ (deformChainAct A R I' J' K)
    (rawTransfer A R I J a b c K) (deformChain_natural A R I J a b c K)

theorem twistedTransfer_naturality (K L : KSet X) (h : L.1 ⊆ K.1) :
    twistedRestrict A R I J K L h ≫ twistedTransfer A R I J a b c L =
      twistedTransfer A R I J a b c K ≫ twistedRestrict A R I' J' K L h := by
  unfold twistedTransfer twistedRestrict
  rw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawTransfer rawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem twistedTransfer_id (h : I ⊆ J) (K : KSet X) :
    twistedTransfer A R I J (Finset.Subset.refl I) h (Finset.Subset.refl J) K = 𝟙 _ := by
  refine Eq.trans ?_ (fixedMap_id R A.lab Finset.univ _ (deformChainAct A R I J K))
  apply RelativePartial.fixedCongr
  refine Eq.trans ?_ (HA.pairMap_id R (supp A I J K)ᶜ (fun _ hx => hx))
  apply RelativePartial.pairCongr
  exact DFunLike.congr_fun (deformMap_id A I J h)

theorem twistedTransfer_comp {I'' J'' : Finset ι}
    (a' : I' ⊆ I'') (b' : I'' ⊆ J'') (c' : J'' ⊆ J') (K : KSet X) :
    twistedTransfer A R I J a b c K ≫ twistedTransfer A R I' J' a' b' c' K =
      twistedTransfer A R I J (a.trans a') b' (c'.trans c) K := by
  unfold twistedTransfer
  rw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawTransfer
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (deformMap_comp A I J a b c a' b' c')

/-- Relative version of (4.2.8), before the scalar in (4.2.9–10). -/
def relTransfer : HA.KArrow (partialRel A R I J) (partialRel A R I' J') where
  app K := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (twistedTransfer A R I J a b c K)
  naturality K L h := by
    dsimp only [partialRel]
    rw [← Functor.map_comp, ← Functor.map_comp, twistedTransfer_naturality]

theorem relTransfer_app (K : KSet X) :
    (relTransfer A R I J a b c).app K =
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
        (fixedMap R A.lab Finset.univ _ (deformChainAct A R I J K) _ (deformChainAct A R I' J' K)
          (HA.pairMap R (supp A I J K)ᶜ (supp A I' J' K)ᶜ (deformMap A I J a b c)
            (fun p hp hx => hp ((deformMap_mem_supp_iff A I J a b c K p).mp hx)))
          (deformChain_natural A R I J a b c K)) := rfl

theorem relTransfer_id (h : I ⊆ J) :
    relTransfer A R I J (Finset.Subset.refl I) h (Finset.Subset.refl J) =
      HA.KArrow.id (partialRel A R I J) := by
  apply HA.KArrow.ext
  intro K
  dsimp only [relTransfer, HA.KArrow.id]
  rw [twistedTransfer_id]
  exact (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map_id _

theorem relTransfer_comp {I'' J'' : Finset ι}
    (a' : I' ⊆ I'') (b' : I'' ⊆ J'') (c' : J'' ⊆ J') :
    HA.KArrow.comp (relTransfer A R I J a b c) (relTransfer A R I' J' a' b' c') =
      relTransfer A R I J (a.trans a') b' (c'.trans c) := by
  apply HA.KArrow.ext
  intro K
  dsimp only [HA.KArrow.comp, relTransfer]
  rw [← Functor.map_comp, twistedTransfer_comp]

end ImplicitAtlas.Full.VA
end

