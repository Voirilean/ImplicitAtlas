import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Geometry
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic

/-!
# The boundary chains are the chains of the boundary atlas

`boundaryK A` is, one degree higher, `partialRel (∂A)`.  This gives a chain map
`Ψ : partialAbs A → partialRel (∂A)` on each compactum (the first component with a sign).
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal (regradeShift regradeShift_eq regradeShift_of_lt
  regradeShift_comp regradeShift_d regradeShift_natural iso_hom_inv eq_zero_of_isZero
  chainIndex_toNat)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]

section Iso

variable (I J : Finset ι) (K : KSet X) (K' : KSet ↥A.boundary)
  (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1)

def fwdRaw : HA.singularPair R (boundarySupport A I J K)ᶜ ⟶
    HA.singularPair R (supp (dA A) I J K')ᶜ :=
  HA.pairMap R _ _ (bdMap A I J)
    (fun p hp h => hp ((bdMap_mem_supp_iff A I J K K' hK p).mp h))

def bwdRaw : HA.singularPair R (supp (dA A) I J K')ᶜ ⟶
    HA.singularPair R (boundarySupport A I J K)ᶜ :=
  HA.pairMap R _ _ (bdInv A I J)
    (fun q hq h => hq (by
      have := (bdMap_mem_supp_iff A I J K K' hK (bdInv A I J q)).mpr h
      rwa [bdMap_bdInv] at this))

theorem fwdRaw_equivariant (g : GA.Gamma A.lab Finset.univ) :
    boundaryChainAct A R I J K g ≫ fwdRaw A R I J K K' hK =
      fwdRaw A R I J K K' hK ≫ deformChainAct (dA A) R I J K' g := by
  unfold boundaryChainAct fwdRaw deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr fun p => (bdMap_act A I J g p).symm

theorem bwdRaw_equivariant (g : GA.Gamma A.lab Finset.univ) :
    deformChainAct (dA A) R I J K' g ≫ bwdRaw A R I J K K' hK =
      bwdRaw A R I J K K' hK ≫ boundaryChainAct A R I J K g := by
  unfold boundaryChainAct bwdRaw deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  refine VA.RelativePartial.pairCongr fun q => ?_
  change bdInv A I J (deformAct (dA A) I J g q) = boundaryAct A I J g (bdInv A I J q)
  have h := bdMap_act A I J g (bdInv A I J q)
  rw [bdMap_bdInv] at h
  rw [h]
  rfl

def chainFwd : boundaryChains A R I J K ⟶ twistedChains (dA A) R I J K' :=
  fixedMap R A.lab Finset.univ _ (boundaryChainAct A R I J K) _
    (deformChainAct (dA A) R I J K') (fwdRaw A R I J K K' hK)
    (fwdRaw_equivariant A R I J K K' hK)

def chainBwd : twistedChains (dA A) R I J K' ⟶ boundaryChains A R I J K :=
  fixedMap R A.lab Finset.univ _ (deformChainAct (dA A) R I J K') _
    (boundaryChainAct A R I J K) (bwdRaw A R I J K K' hK)
    (bwdRaw_equivariant A R I J K K' hK)

theorem chainFwd_bwd : chainFwd A R I J K K' hK ≫ chainBwd A R I J K K' hK = 𝟙 _ := by
  unfold chainFwd chainBwd
  refine (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (fixedMap_id R A.lab Finset.univ _ (boundaryChainAct A R I J K))
  apply VA.RelativePartial.fixedCongr
  unfold fwdRaw bwdRaw
  rw [HA.pairMap_comp]
  refine Eq.trans ?_ (HA.pairMap_id R (boundarySupport A I J K)ᶜ (fun _ h => h))
  exact VA.RelativePartial.pairCongr fun p => bdInv_bdMap A I J p

theorem chainBwd_fwd : chainBwd A R I J K K' hK ≫ chainFwd A R I J K K' hK = 𝟙 _ := by
  unfold chainFwd chainBwd
  refine (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (fixedMap_id R A.lab Finset.univ _ (deformChainAct (dA A) R I J K'))
  apply VA.RelativePartial.fixedCongr
  unfold fwdRaw bwdRaw
  rw [HA.pairMap_comp]
  refine Eq.trans ?_ (HA.pairMap_id R (supp (dA A) I J K')ᶜ (fun _ h => h))
  exact VA.RelativePartial.pairCongr fun q => bdMap_bdInv A I J q

theorem chainFwd_transfer {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) :
    chainFwd A R I J K K' hK ≫ twistedTransfer (dA A) R I J a b c K' =
      boundaryChainTransfer A R I J a b c K ≫ chainFwd A R I' J' K K' hK := by
  unfold chainFwd boundaryChainTransfer twistedTransfer
  refine (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).symm)
  apply VA.RelativePartial.fixedCongr
  unfold fwdRaw boundaryRawTransfer rawTransfer
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr fun p => bdMap_transfer A I J a b c p

/-! ### The cochain level -/

/-- `boundaryK^{n+1} → partialRel(∂A)^n`. -/
def shF (n m : ℤ) (h : m = n + 1) :
    ((boundaryK A R I J).obj K).X m →ₗ[R] ((partialRel (dA A) R I J).obj K').X n :=
  regradeShift (fun i => ((chainFwd A R I J K K' hK).f i).hom)
    (d + (GA.dimE A.lab Finset.univ : ℤ)) (d - 1 + (GA.dimE (dA A).lab Finset.univ : ℤ)) m n
    (by have : GA.dimE (dA A).lab Finset.univ = GA.dimE A.lab Finset.univ := rfl; omega)

/-- The inverse of `shF`. -/
def shB (n m : ℤ) (h : m = n + 1) :
    ((partialRel (dA A) R I J).obj K').X n →ₗ[R] ((boundaryK A R I J).obj K).X m :=
  regradeShift (fun i => ((chainBwd A R I J K K' hK).f i).hom)
    (d - 1 + (GA.dimE (dA A).lab Finset.univ : ℤ)) (d + (GA.dimE A.lab Finset.univ : ℤ)) n m
    (by have : GA.dimE (dA A).lab Finset.univ = GA.dimE A.lab Finset.univ := rfl; omega)

theorem regradeShift_id (C : ChainComplex (ModuleCat.{0} R) ℕ) (n m : ℤ)
    (e : n - m = n - m) (x : ((HA.regradeFunctor R n).obj C).X m) :
    regradeShift (fun i => (LinearMap.id : C.X i →ₗ[R] C.X i)) n n m m e x = x := by
  by_cases h : m ≤ n
  · rw [regradeShift_eq _ n n m m e (n - m).toNat (by omega)]
    exact congrArg (fun f => f.hom x)
      (C.extendXIso (chainIndex n) (i := (n - m).toNat) (i' := m)
        (chainIndex_toNat n m h)).hom_inv_id
  · rw [eq_zero_of_isZero (HA.regrade_isZero_of_lt R n m C (by omega)) x, map_zero]

theorem shB_shF (n m : ℤ) (h : m = n + 1) (x : ((boundaryK A R I J).obj K).X m) :
    shB A R I J K K' hK n m h (shF A R I J K K' hK n m h x) = x := by
  refine (regradeShift_comp _ _ (fun i => LinearMap.id) (fun i y => ?_) _ _
    (d + (GA.dimE A.lab Finset.univ : ℤ)) _ _ m _ _ (by omega) x).trans
    (regradeShift_id R _ _ _ _ x)
  exact congrArg (fun k => (k.f i).hom y) (chainFwd_bwd A R I J K K' hK)

theorem shF_shB (n m : ℤ) (h : m = n + 1) (x : ((partialRel (dA A) R I J).obj K').X n) :
    shF A R I J K K' hK n m h (shB A R I J K K' hK n m h x) = x := by
  refine (regradeShift_comp _ _ (fun i => LinearMap.id) (fun i y => ?_) _ _
    (d - 1 + (GA.dimE (dA A).lab Finset.univ : ℤ)) _ _ n _ _
    (by have : GA.dimE (dA A).lab Finset.univ = GA.dimE A.lab Finset.univ := rfl; omega) x).trans
    (regradeShift_id R _ _ _ _ x)
  exact congrArg (fun k => (k.f i).hom y) (chainBwd_fwd A R I J K K' hK)

theorem shF_d (n m n1 m1 : ℤ) (h : m = n + 1) (h1 : m1 = n1 + 1) (hn : n1 = n + 1)
    (x : ((boundaryK A R I J).obj K).X m) :
    ((partialRel (dA A) R I J).obj K').d n n1 (shF A R I J K K' hK n m h x) =
      shF A R I J K K' hK n1 m1 h1 (((boundaryK A R I J).obj K).d m m1 x) :=
  regradeShift_d _ (fun i j y => congrArg (fun k => k y)
    ((chainFwd A R I J K K' hK).comm i j)) _ _ m n m1 n1 _
    (by have : GA.dimE (dA A).lab Finset.univ = GA.dimE A.lab Finset.univ := rfl; omega)
    (by omega) x

theorem shF_transfer {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (n m : ℤ) (h : m = n + 1) (x : ((boundaryK A R I J).obj K).X m) :
    ((relTransfer (dA A) R I J a b c).app K').f n (shF A R I J K K' hK n m h x) =
      shF A R I' J' K K' hK n m h (((boundaryTransfer A R I J a b c).app K).f m x) :=
  regradeShift_natural _ _ (boundaryChainTransfer A R I J a b c K)
    (twistedTransfer (dA A) R I J a b c K')
    (fun i y => congrArg (fun k => (k.f i).hom y)
      (chainFwd_transfer A R I J K K' hK a b c)) _ _ m n _ x

/-! ### The chain map `Ψ` -/

/-- `(x, y) ↦ (-1)^n x`. -/
def psi : (partialAbs A R I J).obj K ⟶ (partialRel (dA A) R I J).obj K' where
  f n := ModuleCat.ofHom (((n.negOnePow : ℤˣ) : ℤ) •
    (shF A R I J K K' hK n (n + 1) rfl ∘ₗ
      LinearMap.fst R (((boundaryK A R I J).obj K).X (n + 1))
        (((partialRel A R I J).obj K).X n)))
  comm' n m hnm := by
    change n + 1 = m at hnm
    subst hnm
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    obtain ⟨x, y⟩ := (z : ((boundaryK A R I J).obj K).X (n + 1) ×
      ((partialRel A R I J).obj K).X n)
    have hd := partialAbs_d A R I J K n x y
    change ((partialRel (dA A) R I J).obj K').d n (n + 1)
        (((n.negOnePow : ℤˣ) : ℤ) • shF A R I J K K' hK n (n + 1) rfl x) =
      ((((n + 1).negOnePow : ℤˣ) : ℤ) • shF A R I J K K' hK (n + 1) (n + 1 + 1) rfl
        (((partialAbs A R I J).obj K).d n (n + 1) (x, y) :
          ((boundaryK A R I J).obj K).X (n + 1 + 1) ×
            ((partialRel A R I J).obj K).X (n + 1)).1)
    rw [hd]
    change _ = ((((n + 1).negOnePow : ℤˣ) : ℤ) • shF A R I J K K' hK (n + 1) (n + 1 + 1) rfl
        (-((boundaryK A R I J).obj K).d (n + 1) (n + 1 + 1) x))
    rw [map_zsmul, shF_d A R I J K K' hK n (n + 1) (n + 1) (n + 1 + 1) rfl rfl rfl x,
      map_neg, Int.negOnePow_succ, Units.val_neg, neg_smul_neg]

theorem psi_apply (n : ℤ) (x : ((boundaryK A R I J).obj K).X (n + 1))
    (y : ((partialRel A R I J).obj K).X n) :
    (psi A R I J K K' hK).f n (x, y) =
      ((n.negOnePow : ℤˣ) : ℤ) • shF A R I J K K' hK n (n + 1) rfl x := rfl

theorem psi_transfer {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) :
    psi A R I J K K' hK ≫ (relTransfer (dA A) R I J a b c).app K' =
      (absTransfer A R I J a b c).app K ≫ psi A R I' J' K K' hK := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨x, y⟩ := (z : ((boundaryK A R I J).obj K).X (n + 1) ×
    ((partialRel A R I J).obj K).X n)
  change ((relTransfer (dA A) R I J a b c).app K').f n
      (((n.negOnePow : ℤˣ) : ℤ) • shF A R I J K K' hK n (n + 1) rfl x) =
    ((n.negOnePow : ℤˣ) : ℤ) • shF A R I' J' K K' hK n (n + 1) rfl
      (((boundaryTransfer A R I J a b c).app K).f (n + 1) x)
  rw [map_zsmul, shF_transfer A R I J K K' hK a b c n (n + 1) rfl x]

end Iso

end ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
end
