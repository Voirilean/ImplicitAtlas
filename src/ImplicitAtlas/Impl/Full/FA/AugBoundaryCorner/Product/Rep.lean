import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Chain

/-!
# Invariant slice representatives of exterior products
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification (pairMap_f_injective sliceMap_injective)

variable {R : Type} [CommRing R]

theorem map_id_injective {M N D : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup D] [Module R D] (f : M →ₗ[R] N) (hf : Function.Injective f)
    (t : D ≃ₗ[R] R) :
    Function.Injective (TensorProduct.map f (LinearMap.id : D →ₗ[R] D)) := by
  intro a b h
  let E : ∀ (M : Type) [AddCommGroup M] [Module R M], M ⊗[R] D ≃ₗ[R] M := fun M _ _ =>
    (TensorProduct.congr (LinearEquiv.refl R M) t).trans (TensorProduct.rid R M)
  have key : ∀ y : M ⊗[R] D, E N (TensorProduct.map f LinearMap.id y) = f (E M y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c φ =>
      change t φ • f c = f (t φ • c)
      rw [map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  apply (E M).injective
  apply hf
  rw [← key, ← key, h]

section Slice

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)

theorem pushSlice_injective (I : Finset ι) (K : KSet X) (n : ℕ) :
    Function.Injective (pushSlice A R I K n) := by
  obtain ⟨t⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab Finset.univ R
  exact map_id_injective _ (pairMap_f_injective R (sliceSupport A I K)ᶜ (VA.supp A I I K)ᶜ
    (sliceMap A I) (fun _ hm h => hm h) (sliceMap_injective A I) (fun _ h hm => h hm) n)
    (t.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))

theorem diag_pushSlice (I : Finset ι) (K : KSet X) (n : ℕ) (g : GA.Gamma A.lab Finset.univ)
    (z : (HA.singularPair R (sliceSupport A I K)ᶜ).X n ⊗[R]
      Module.Dual R (GA.ObsLine A.lab Finset.univ R)) :
    pushSlice A R I K n (diagonal R A.lab Finset.univ (HA.singularPair R (sliceSupport A I K)ᶜ)
        (sliceChainAct A R I K) n g z) =
      diagonal R A.lab Finset.univ (HA.singularPair R (VA.supp A I I K)ᶜ)
        (deformChainAct A R I I K) n g (pushSlice A R I K n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul c φ =>
    have h := congrArg (fun f => f.f n) (sliceRawMap_equivariant A R I K g)
    simp only [HomologicalComplex.comp_f] at h
    exact congrArg (fun t => t ⊗ₜ[R] dualObs R A.lab Finset.univ g φ)
      (ConcreteCategory.congr_hom h c)

/-- A chain of the deformation space which is, up to a sign, the push of a slice chain with
coefficients comes from an invariant slice chain. -/
theorem exists_slice_of_push (I : Finset ι) (K : KSet X) (n : ℕ) (c : R) (hc : c * c = 1)
    (z : (HA.singularPair R (sliceSupport A I K)ᶜ).X n ⊗[R]
      Module.Dual R (GA.ObsLine A.lab Finset.univ R))
    (out : (twistedChains A R I I K).X n)
    (h : fixedVal R A.lab Finset.univ (HA.singularPair R (VA.supp A I I K)ᶜ)
        (deformChainAct A R I I K) n out = c • pushSlice A R I K n z) :
    ∃ b : (sliceChains A R I K).X n,
      fixedVal R A.lab Finset.univ (HA.singularPair R (sliceSupport A I K)ᶜ)
          (sliceChainAct A R I K) n b = c • z ∧
        ((sliceChainMap A R I K).f n).hom b = out := by
  have hz : pushSlice A R I K n z =
      c • fixedVal R A.lab Finset.univ (HA.singularPair R (VA.supp A I I K)ᶜ)
        (deformChainAct A R I I K) n out := by
    rw [h, smul_smul, hc, one_smul]
  have inv : z ∈ fixedPart R A.lab Finset.univ (HA.singularPair R (sliceSupport A I K)ᶜ)
      (sliceChainAct A R I K) n := by
    intro g
    apply pushSlice_injective A I K n
    rw [diag_pushSlice, hz, map_smul]
    exact congrArg (fun t => c • t) (fixedVal_invariant R A.lab Finset.univ
      (HA.singularPair R (VA.supp A I I K)ᶜ) (deformChainAct A R I I K) n out g)
  let b0 : (sliceChains A R I K).X n := ⟨z, inv⟩
  have hb0 : fixedVal R A.lab Finset.univ (HA.singularPair R (sliceSupport A I K)ᶜ)
      (sliceChainAct A R I K) n b0 = z := rfl
  refine ⟨c • b0, ?_, ?_⟩
  · rw [map_smul, hb0]
  · apply fixedVal_injective R A.lab Finset.univ (HA.singularPair R (VA.supp A I I K)ᶜ)
      (deformChainAct A R I I K) n
    rw [fixedVal_sliceChainMap, map_smul, hb0, map_smul, h]

end Slice

section Product

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {dA dB : ℤ}
  {A : GA.Atlas X ι dA} {B : GA.Atlas Y κ dB} {P : GA.Atlas (X × Y) (ι ⊕ κ) (dA + dB)}
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}

theorem shiftSign_mul_self (n : ℤ) : HA.shiftSign R n * HA.shiftSign R n = 1 := by
  unfold HA.shiftSign
  split_ifs <;> ring

/-- The exterior product of two slice representatives is a slice representative of the
product chart, with the explicit product chain. -/
theorem exists_prod_rep (T : RelativeExteriorProduct A B P hA hB hP) (I : Finset ι)
    (J : Finset κ) (K : KSet X) (L : KSet Y) :
    ∃ (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
      (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ =
        GA.dimE P.lab Finset.univ)
      (hm : Set.MapsTo (sliceProd T.isProduct I J Φ)
        (HA.relativeShuffleSet (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ)
        (sliceSupport P (productIndex I J) (productSupport K L))ᶜ),
      IsProductObsEquiv Φ ∧
      ∀ (p q : ℕ) (x : (sliceChains A R I K).X p) (y : (sliceChains B R J L).X q) (i j k : ℤ)
        (hi : (chainIndex (chainShift A)).f p = i) (hj : (chainIndex (chainShift B)).f q = j)
        (hk : (chainIndex (chainShift P)).f (p + q) = k) (hij : i + j = k),
        ∃ bP : (sliceChains P R (productIndex I J) (productSupport K L)).X (p + q),
          fixedVal R P.lab Finset.univ
              (HA.singularPair R (sliceSupport P (productIndex I J) (productSupport K L))ᶜ)
              (sliceChainAct P R (productIndex I J) (productSupport K L)) (p + q) bP =
            HA.shiftSign R (chainShift A * j + (GA.dimE A.lab Finset.univ : ℤ) * dB) •
              rawProd T.isProduct I J Φ hdim K L hm p q x y ∧
          ((twistedChains P R (productIndex I J) (productIndex I J)
              (productSupport K L)).extendXIso (chainIndex (chainShift P)) hk).inv.hom
              (((sliceChainMap P R (productIndex I J) (productSupport K L)).f (p + q)).hom bP) =
            ((T.partialProduct I I J J K L).f k).hom
              (HA.tensorIn ((partialRel A R I I).obj K) ((partialRel B R J J).obj L) k i j hij
                ((((twistedChains A R I I K).extendXIso (chainIndex (chainShift A)) hi).inv.hom
                    (((sliceChainMap A R I K).f p).hom x)) ⊗ₜ[R]
                  (((twistedChains B R J J L).extendXIso (chainIndex (chainShift B)) hj).inv.hom
                    (((sliceChainMap B R J L).f q).hom y)))) := by
  obtain ⟨Φ, ψ, hψm, hdim, hΦ, hψ, hev⟩ := T.partialProduct_formula I I J J K L
  have hcompat := sliceMap_sliceProd T.isProduct I J Φ hΦ ψ hψ
  have hm := sliceProd_mapsTo T.isProduct I J Φ K L ψ hψm hcompat
  refine ⟨Φ, hdim, hm, hΦ, fun p q x y i j k hi hj hk hij => ?_⟩
  subst hi hj hk
  have hf := hev p q (((sliceChainMap A R I K).f p).hom x) (((sliceChainMap B R J L).f q).hom y)
  have hpush := rawProd_push (R := R) T.isProduct I J Φ hdim K L ψ hψm hcompat hm p q x y
  have hout := hf.trans (congrArg (fun t => HA.shiftSign R
    (chainShift A * (chainIndex (chainShift B)).f q +
      (GA.dimE A.lab Finset.univ : ℤ) * dB) • t) hpush)
  obtain ⟨bP, h1, h2⟩ := exists_slice_of_push P (productIndex I J) (productSupport K L) (p + q)
    _ (shiftSign_mul_self _) _ _ hout
  refine ⟨bP, h1, ?_⟩
  rw [h2]
  exact ConcreteCategory.congr_hom (((twistedChains P R (productIndex I J) (productIndex I J)
    (productSupport K L)).extendXIso (chainIndex (chainShift P)) rfl).hom_inv_id) _

end Product

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
