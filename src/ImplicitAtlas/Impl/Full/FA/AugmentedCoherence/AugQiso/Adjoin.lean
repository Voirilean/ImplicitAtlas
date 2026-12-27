import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Adjoin.Raw
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.ExteriorDeformationProduct
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Flow
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Shift
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

/-!
Pardon, arXiv:1309.2370v6, (4.2.13) and Lemma 4.3.1: exterior multiplication by the
fundamental cycle of the new obstruction coordinates is a quasi-isomorphism at every point of
the regular image of a face of the smaller atlas.

Away from cochain degree zero both stalks vanish by purity, and at atlas boundary points both
degree zero stalks vanish.  At an interior point the question moves to the slice chains, where
the map is computed by the point cross product with the generator of the new coordinates, and
the invariant parts are handled by averaging over the finite group.
-/

open CategoryTheory TopologicalSpace Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.AdjoinAux

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Trivialized coefficient lines -/

section Line
variable (R : Type) [CommRing R]

theorem tmul_untwist {M Λ : Type} [AddCommGroup M] [Module R M] [AddCommGroup Λ] [Module R Λ]
    (θ : Λ ≃ₗ[R] R) (w : M ⊗[R] Λ) :
    PartialPurity.untwist R θ M w ⊗ₜ[R] θ.symm 1 = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m l =>
    have h : PartialPurity.untwist R θ M (m ⊗ₜ l) = θ l • m := by
      simp [PartialPurity.untwist]
    rw [h, TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one, θ.symm_apply_apply]
  | add a b ha hb => rw [map_add, TensorProduct.add_tmul, ha, hb]

theorem untwist_tmul {M Λ : Type} [AddCommGroup M] [Module R M] [AddCommGroup Λ] [Module R Λ]
    (θ : Λ ≃ₗ[R] R) (m : M) (l : Λ) :
    PartialPurity.untwist R θ M (m ⊗ₜ l) = θ l • m := by
  simp [PartialPurity.untwist]

theorem untwist_symm_apply {M Λ : Type} [AddCommGroup M] [Module R M] [AddCommGroup Λ]
    [Module R Λ] (θ : Λ ≃ₗ[R] R) (m : M) :
    (PartialPurity.untwist R θ M).symm m = m ⊗ₜ θ.symm 1 := by
  apply (PartialPurity.untwist R θ M).injective
  rw [LinearEquiv.apply_symm_apply, untwist_tmul, θ.apply_symm_apply, one_smul]

theorem untwist_eq_eval {M Λ : Type} [AddCommGroup M] [Module R M] [AddCommGroup Λ]
    [Module R Λ] (θ : Module.Dual R Λ ≃ₗ[R] R) (v : Λ) (hθ : ∀ φ, θ φ = φ v)
    (w : M ⊗[R] Module.Dual R Λ) :
    PartialPurity.untwist R θ M w =
      TensorProduct.rid R M (TensorProduct.map LinearMap.id (Module.Dual.eval R Λ v) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m l =>
    rw [untwist_tmul, TensorProduct.map_tmul, TensorProduct.rid_tmul, hθ]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A dual element taking the value one somewhere generates the dual of a free line. -/
theorem dual_triv {Λ : Type} [AddCommGroup Λ] [Module R Λ] (e : Λ ≃ₗ[R] R)
    (α : Module.Dual R Λ) (ω : Λ) (h : α ω = 1) :
    ∃ θ : Module.Dual R Λ ≃ₗ[R] R, θ α = 1 := by
  have hα : α = α (e.symm 1) • (e : Λ →ₗ[R] R) := by
    apply LinearMap.ext
    intro v
    have hv : v = e v • e.symm 1 := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    conv_lhs => rw [hv]
    rw [map_smul, smul_eq_mul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hu : IsUnit (α (e.symm 1)) := by
    refine isUnit_of_mul_eq_one _ (e ω) ?_
    have k := congrArg (fun φ : Module.Dual R Λ => φ ω) hα
    exact k.symm.trans h
  refine ⟨(e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)).trans
    (LinearEquiv.smulOfUnit hu.unit⁻¹), ?_⟩
  show (hu.unit⁻¹ : Rˣ) • (α (e.symm 1)) = 1
  rw [Units.smul_def, smul_eq_mul]
  exact hu.val_inv_mul

end Line

/-! ## Averaging onto invariant twisted chains -/

section Average
variable (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (L : GA.Labels.{0,0} κ)
  (J : Finset κ) (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C))
  (θ : Module.Dual R (GA.ObsLine L J R) ≃ₗ[R] R)
  {G : Type} [Group G] [Fintype G] (π : G →* GA.Gamma L J) (hu : IsUnit (Fintype.card G : R))

def pullSum (n : ℕ) : C.X n →ₗ[R] C.X n ⊗[R] Module.Dual R (GA.ObsLine L J R) :=
  (↑hu.unit⁻¹ : R) • ∑ γ : G, VA.diagonal R L J C ρ n (π γ) ∘ₗ
    (PartialPurity.untwist R θ (C.X n)).symm.toLinearMap

theorem pullSum_apply (n : ℕ) (y : C.X n) : pullSum R L J C ρ θ π hu n y =
    (↑hu.unit⁻¹ : R) • ∑ γ : G,
      VA.diagonal R L J C ρ n (π γ) ((PartialPurity.untwist R θ (C.X n)).symm y) := by
  simp [pullSum, LinearMap.sum_apply]

theorem pullSum_fixed (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g) (hπ : Function.Surjective π)
    (n : ℕ) (y : C.X n) :
    ∃ x : (VA.fixedChains R L J C ρ).X n,
      VA.fixedVal R L J C ρ n x = pullSum R L J C ρ θ π hu n y := by
  refine ⟨⟨pullSum R L J C ρ θ π hu n y, ?_⟩, rfl⟩
  intro h
  obtain ⟨h', rfl⟩ := hπ h
  change VA.diagonal R L J C ρ n (π h') (pullSum R L J C ρ θ π hu n y) =
    pullSum R L J C ρ θ π hu n y
  rw [pullSum_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h') _ _ (fun γ => ?_)
  rw [Equiv.coe_mulLeft, map_mul, VA.diagonal_mul R L J C ρ hm]
  rfl

theorem pullSum_d (n m : ℕ) (y : C.X n) :
    TensorProduct.map (C.d n m).hom LinearMap.id (pullSum R L J C ρ θ π hu n y) =
      pullSum R L J C ρ θ π hu m ((C.d n m).hom y) := by
  rw [pullSum_apply, pullSum_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [← PartialPurity.untwist_symm_map R θ (C.d n m).hom]
  have hc : (C.d n m).hom ∘ₗ ((ρ (π γ)).f n).hom = ((ρ (π γ)).f m).hom ∘ₗ (C.d n m).hom := by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (ρ (π γ)).comm n m]
  unfold VA.diagonal
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, hc, LinearMap.id_comp, LinearMap.comp_id]

theorem pullSum_val (n : ℕ) (x : (VA.fixedChains R L J C ρ).X n) :
    pullSum R L J C ρ θ π hu n
        (PartialPurity.untwist R θ (C.X n) (VA.fixedVal R L J C ρ n x)) =
      VA.fixedVal R L J C ρ n x := by
  rw [pullSum_apply, LinearEquiv.symm_apply_apply,
    Finset.sum_congr rfl (fun γ _ => VA.fixedVal_invariant R L J C ρ n x (π γ)),
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    IsUnit.val_inv_mul, one_smul]

/-- A closed invariant chain untwists to a closed chain. -/
theorem untwist_fixed_d (n m : ℕ) (x : (VA.fixedChains R L J C ρ).X n)
    (hx : ((VA.fixedChains R L J C ρ).d n m).hom x = 0) :
    (C.d n m).hom (PartialPurity.untwist R θ (C.X n) (VA.fixedVal R L J C ρ n x)) = 0 := by
  rw [← PartialPurity.untwist_map R θ (C.d n m).hom, ← VA.fixedD, hx, map_zero, map_zero]

theorem untwist_fixed_boundary (n m : ℕ) (x : (VA.fixedChains R L J C ρ).X n) :
    (C.d n m).hom (PartialPurity.untwist R θ (C.X n) (VA.fixedVal R L J C ρ n x)) =
      PartialPurity.untwist R θ (C.X m)
        (VA.fixedVal R L J C ρ m (((VA.fixedChains R L J C ρ).d n m).hom x)) := by
  rw [VA.fixedD, PartialPurity.untwist_map]

end Average

/-! ## Degree zero cycles of regraded chains -/

section Degrees
variable {R : Type} [CommRing R]

theorem iso_inv_hom {P Q : ModuleCat.{0} R} (e : P ≅ Q) (y : P) : e.inv (e.hom y) = y := by
  have := congrArg (fun f : P ⟶ P => f.hom y) e.hom_inv_id
  simpa using this

theorem chain_cycle (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (x : K.X n)
    (hx : ∀ r, (K.d n r).hom x = 0) : ∃ z : K.cycles n, (K.iCycles n).hom z = x :=
  ⟨K.cyclesMk x _ rfl (hx _), K.i_cyclesMk x _ rfl (hx _)⟩

theorem cycle_down (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (h : m - (n : ℤ) = 0) (x : ((HA.regradeFunctor R m).obj K).X 0)
    (hx : (((HA.regradeFunctor R m).obj K).d 0 1).hom x = 0) (r : ℕ) :
    (K.d n r).hom ((PartialPurity.rIso m K n 0 h).hom x) = 0 := by
  by_cases hr : r + 1 = n
  · subst hr
    have hk : m - (r : ℤ) = 1 := by push_cast at h; omega
    have e := PartialPurity.rIso_d m K r 0 1 h hk x
    change (PartialPurity.rIso m K r 1 hk).hom
        ((((HA.regradeFunctor R m).obj K).d 0 1).hom x) =
      (K.d (r+1) r).hom ((PartialPurity.rIso m K (r+1) 0 h).hom x) at e
    rw [← e, hx, map_zero]
  · rw [K.shape n r hr]
    rfl

theorem cycle_up (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (h : m - (n : ℤ) = 0) (x : K.X n) (hx : ∀ r, (K.d n r).hom x = 0) :
    (((HA.regradeFunctor R m).obj K).d 0 1).hom ((PartialPurity.rIso m K n 0 h).inv x) = 0 := by
  rcases n with _ | k
  · have := PartialPurity.regrade_subsingleton m K 1
      (fun ⟨j, hj⟩ => by push_cast at h; omega)
    exact Subsingleton.elim _ _
  · have hk : m - (k : ℤ) = 1 := by push_cast at h; omega
    apply PartialPurity.rIso_hom_injective (K := K) m k 1 hk
    rw [map_zero]
    have e := PartialPurity.rIso_d m K k 0 1 h hk ((PartialPurity.rIso m K (k+1) 0 h).inv x)
    refine e.trans ?_
    rw [PartialPurity.iso_hom_inv]
    exact hx k

end Degrees

/-! ## The slice maps -/

theorem slice_bij {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {κ : Type} [DecidableEq κ] [Fintype κ] {d : ℤ} (B : GA.Atlas X κ d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt B.lab R) (J : Finset κ) (K : KSet X) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (sliceChainMap B R J K) n) := by
  obtain ⟨e⟩ := PartialPurity.obsLine_free B.lab Finset.univ R
  have h : QuasiIso (sliceChainMap B R J K) := by
    refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.quasiIso_fixedMap B.lab
      Finset.univ _ _ (sliceChainAct B R J K) (deformChainAct B R J J K) (sliceRawMap B R J K)
      (sliceRawMap_equivariant B R J K)
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul B R J K)
      (fun g h => deformChainAct_mul B R J J K g h)
      (e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R))
      (PartialPurity.unit_card B R hU) (fun n => ?_)
    exact ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.slice_pair_isoK B R J K _ rfl _ n
  have := (quasiIsoAt_iff_isIso_homologyMap (sliceChainMap B R J K) n).1 inferInstance
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-! ## Equivariance of the raw pairing -/

theorem oldGroup_surjective {κ : Type} [DecidableEq κ] [Fintype κ] (L : GA.Labels.{0,0} κ)
    (S : Set κ) [Fintype ↥S] : Function.Surjective (VA.Adjoin.oldGroup S L) := by
  classical
  intro γ'
  refine ⟨fun a => if h : a.val ∈ S then γ' ⟨⟨a.val, h⟩, Finset.mem_univ _⟩ else 1, ?_⟩
  funext a
  show (if h : a.val.val ∈ S then γ' ⟨⟨a.val.val, h⟩, Finset.mem_univ _⟩ else 1) = γ' a
  rw [dif_pos a.val.property]

section Action
variable (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] [Fintype κ]
  (L : GA.Labels.{0,0} κ) (S : Set κ) [Fintype ↥S]
  {Y : Type} [TopologicalSpace Y] (Z : Set Y)
  (s : GA.Gamma (L.restrict S) Finset.univ → C(Y,Y)) (hs : ∀ γ, Set.MapsTo (s γ) Z Z)
  {Y' : Type} [TopologicalSpace Y'] (Z' : Set Y')
  (t : GA.Gamma L Finset.univ → C(Y',Y')) (ht : ∀ γ, Set.MapsTo (t γ) Z' Z')
  (f : C(Y × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset κ), Y'))
  (hf : Set.MapsTo f (HA.relativeShuffleSet Z
    ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)))) Z')
  (heq : ∀ (γ : GA.Gamma L Finset.univ) (y : Y)
      (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)),
    f (s (VA.Adjoin.oldGroup S L γ) y,
      GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)
        (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) = t γ (f (y,v)))

include heq in
theorem rawPair_action (γ : GA.Gamma L Finset.univ) (p q : ℕ)
    (a : (HA.singularPair R Z).X p ⊗[R]
      Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X q ⊗[R]
      Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset κ) R)) :
    VA.diagonal R L Finset.univ (HA.singularPair R Z')
        (fun γ => HA.pairMap R Z' Z' (t γ) (ht γ)) (p+q) γ
        (DeformationProduct.rawPair R L S Z Z' f hf p q a b) =
      DeformationProduct.rawPair R L S Z Z' f hf p q
        (VA.diagonal R (L.restrict S) Finset.univ (HA.singularPair R Z)
          (fun γ => HA.pairMap R Z Z (s γ) (hs γ)) p (VA.Adjoin.oldGroup S L γ) a)
        (VA.diagonal R L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)
          (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
          (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) q
          (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) b) := by
  have h₁ := adjoinRaw_action L R S Z (s (VA.Adjoin.oldGroup S L γ)) (hs _) γ p q a b
  change TensorProduct.map ((HA.pairMap R Z' Z' (t γ) (ht γ)).f (p+q)).hom'
      (dualObs R L Finset.univ γ)
      (TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+q)).hom' LinearMap.id
        (adjoinRaw L R S Z p q a b)) =
    TensorProduct.map ((HA.pairMap R _ _ f hf).f (p+q)).hom' LinearMap.id
      (adjoinRaw L R S Z p q
        (TensorProduct.map ((HA.pairMap R Z Z (s (VA.Adjoin.oldGroup S L γ)) (hs _)).f p).hom'
          (dualObs R (L.restrict S) Finset.univ (VA.Adjoin.oldGroup S L γ)) a)
        (VA.diagonal R L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)
          (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
          (vectorAction R L (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) q
          (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) b))
  rw [← h₁]
  have e : HA.pairMap R _ _ f hf ≫ HA.pairMap R Z' Z' (t γ) (ht γ) =
      HA.pairMap R _ _ ((s (VA.Adjoin.oldGroup S L γ)).prodMap (GA.rhoMap L
          (Finset.univ \ GA.upSet S Finset.univ : Finset κ)
          (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)))
        (HA.relativeShuffleSet_mapsTo (s (VA.Adjoin.oldGroup S L γ)) _ (hs _)
          (GA.rhoMap_mapsTo L _ _)) ≫ HA.pairMap R _ _ f hf := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    apply RelativePartial.pairCongr
    rintro ⟨y, v⟩
    exact (heq γ y v).symm
  have e' : ((HA.pairMap R Z' Z' (t γ) (ht γ)).f (p+q)).hom' ∘ₗ
        ((HA.pairMap R _ _ f hf).f (p+q)).hom' =
      ((HA.pairMap R _ _ f hf).f (p+q)).hom' ∘ₗ
        ((HA.pairMap R _ _ ((s (VA.Adjoin.oldGroup S L γ)).prodMap (GA.rhoMap L
            (Finset.univ \ GA.upSet S Finset.univ : Finset κ)
            (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)))
          (HA.relativeShuffleSet_mapsTo (s (VA.Adjoin.oldGroup S L γ)) _ (hs _)
            (GA.rhoMap_mapsTo L _ _))).f (p+q)).hom' :=
    congrArg (fun k => (k.f (p+q)).hom') e
  exact DeformationProduct.map_square R _ _ _ _ _ e' _

end Action

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.AdjoinAux

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

open AdjoinAux

/-! ## The quasi-isomorphism -/

theorem adjoin_quasiIso {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (I : Finset ↥S) (x : X) (hx : x ∈ (A.restrict S g).regularImage I)
    (z : VectorCycle R A.lab (Finset.univ \ GA.upSet S Finset.univ)) :
    HA.isQuasiIso (tensorCycle _ _ z.val z.closed ≫
      VA.adjoinRel A R S g I I (Finset.Subset.refl I) ⟨{x}, isCompact_singleton⟩) := by
  intro q
  have hUb : GA.UnitsAt (A.restrict S g).lab R := VA.unitsAt_restrict A S g R hU
  by_cases hq : q ≠ 0 ∨ x ∈ A.boundary
  · have h1 : Subsingleton (((VA.partialRel (A.restrict S g) R I I).obj
        ⟨{x}, isCompact_singleton⟩).homology q) := by
      by_cases h0 : q = 0
      · subst h0
        have hb : x ∈ A.boundary := hq.resolve_left (fun h => h rfl)
        exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.stalk_vanish (R := R)
          (A.restrict S g) I I hUb (Finset.Subset.refl I) x (Or.inr hb)
      · exact (PartialPurity.purity (A.restrict S g) I I R hUb (Finset.Subset.refl I)).1.2.1 x q h0
    have h2 : Subsingleton (((VA.partialRel A R (GA.upSet S I) (GA.upSet S I)).obj
        ⟨{x}, isCompact_singleton⟩).homology q) := by
      by_cases h0 : q = 0
      · subst h0
        have hb : x ∈ A.boundary := hq.resolve_left (fun h => h rfl)
        exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.stalk_vanish (R := R)
          A (GA.upSet S I) (GA.upSet S I) hU (Finset.Subset.refl _) x (Or.inr hb)
      · exact (PartialPurity.purity A (GA.upSet S I) (GA.upSet S I) R hU
          (Finset.Subset.refl _)).1.2.1 x q h0
    exact ⟨fun a b _ => h1.elim a b, fun y => ⟨0, h2.elim _ _⟩⟩
  push_neg at hq
  obtain ⟨rfl, hxb⟩ := hq
  obtain ⟨y0, hy0, _⟩ := hx
  have hxb' : x ∉ (A.restrict S g).boundary := hxb
  -- degrees
  let N : ℕ := GA.regDim (A.restrict S g) I +
    GA.dimE (A.restrict S g).lab (Finset.univ \ I)
  let m : ℕ := GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
  have hsum : GA.dimE (A.restrict S g).lab I + GA.dimE (A.restrict S g).lab (Finset.univ \ I) =
      GA.dimE (A.restrict S g).lab Finset.univ := by
    unfold GA.dimE
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ I)
  have hNZ : d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) - (N : ℤ) = 0 := by
    have hr : (GA.regDim (A.restrict S g) I : ℤ) =
        d + (GA.dimE (A.restrict S g).lab I : ℤ) := by
      unfold GA.regDim
      exact Int.toNat_of_nonneg ((A.restrict S g).regular_dimension I y0 hy0).1
    have hN' : (N : ℤ) = (GA.regDim (A.restrict S g) I : ℤ) +
        (GA.dimE (A.restrict S g).lab (Finset.univ \ I) : ℤ) := by
      exact Nat.cast_add _ _
    have hs' : (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) =
        (GA.dimE (A.restrict S g).lab I : ℤ) +
          (GA.dimE (A.restrict S g).lab (Finset.univ \ I) : ℤ) := by
      rw [← hsum, Nat.cast_add]
    omega
  have hMZ : d + (GA.dimE A.lab Finset.univ : ℤ) - ((N + m : ℕ) : ℤ) = 0 := by
    have h := VA.adjoin_degree A S g
    change _ = _ + (m : ℤ) at h
    rw [Nat.cast_add]
    omega
  have h1 : d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) - ((N+1 : ℕ) : ℤ) = -1 := by
    rw [Nat.cast_add, Nat.cast_one]
    omega
  have h2 : d + (GA.dimE A.lab Finset.univ : ℤ) - ((N+m+1 : ℕ) : ℤ) = -1 := by
    rw [Nat.cast_add, Nat.cast_one]
    omega
  -- orientation lines
  obtain ⟨eB⟩ := PartialPurity.obsLine_free (A.lab.restrict S) Finset.univ R
  obtain ⟨ec⟩ := PartialPurity.obsLine_free A.lab
    (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R
  obtain ⟨eA⟩ := PartialPurity.obsLine_free A.lab Finset.univ R
  let θa : Module.Dual R (GA.ObsLine (A.lab.restrict S) Finset.univ R) ≃ₗ[R] R :=
    eB.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  let θc : Module.Dual R (GA.ObsLine A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R) ≃ₗ[R] R :=
    ec.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  let nl := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    ι X d A R
  obtain ⟨b0, hb0def⟩ : ∃ b : GA.ObsLine A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R, b = ec.symm 1 := ⟨_, rfl⟩
  have hb0 : Function.Bijective fun r : R => r • b0 := by
    have e : (fun r : R => r • b0) = ec.symm := by
      funext r
      rw [hb0def, ← map_smul, smul_eq_mul, mul_one]
    rw [e]
    exact ec.symm.bijective
  obtain ⟨α, hαdef⟩ : ∃ α, α = adjoinDual A.lab R S (θa.symm 1) (θc.symm 1) := ⟨_, rfl⟩
  have hα1 : α (VA.obsCross A R nl (GA.upSet S Finset.univ)
      (VA.obsReindex A.lab S Finset.univ R (eB.symm 1)) b0) = 1 := by
    rw [hαdef, adjoinDual_obsCross]
    have ha : (θa.symm 1) (eB.symm 1) = 1 := θa.apply_symm_apply 1
    have hb : (θc.symm 1) b0 = 1 := by
      rw [hb0def]
      exact θc.apply_symm_apply 1
    rw [ha, hb, one_mul]
  obtain ⟨θω, hθω⟩ := dual_triv R eA α _ hα1
  have hθω' : θω.symm 1 = α := by rw [← hθω, LinearEquiv.symm_apply_apply]
  -- the new fundamental cycle
  obtain ⟨c, hc, hfund⟩ := z.fundamental
  obtain ⟨cz, hczdef⟩ : ∃ cz : (vectorChains R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X m,
      cz = ((vectorChains R A.lab
        (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles m).hom c := ⟨_, rfl⟩
  have key : ∀ (j : ℤ) (p : (0 : ℤ) = j) (p' : (m : ℤ) - (m : ℤ) = j),
      (PartialPurity.rIso (m : ℤ) (vectorChains R A.lab
          (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) m j p').hom
        (HA.castX (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) p
          z.val) =
      (PartialPurity.rIso (m : ℤ) (vectorChains R A.lab
          (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) m 0 (sub_self _)).hom z.val := by
    intro j p p'
    subst p
    rfl
  have hz : z.val = (PartialPurity.rIso (m : ℤ) (vectorChains R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) m 0 (sub_self _)).inv cz := by
    have e : (PartialPurity.rIso (m : ℤ) (vectorChains R A.lab
        (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) m 0 (sub_self _)).hom z.val = cz := by
      rw [hczdef]
      exact (hc.trans (key _ _ _)).symm
    exact (iso_inv_hom _ _).symm.trans (congrArg _ e)
  obtain ⟨zc, hzcdef⟩ : ∃ zc, zc = (HomologicalComplex.cyclesMap
      (vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) b0) m).hom c :=
    ⟨_, rfl⟩
  have hzc : ((vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles
        m).hom zc =
      ((vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) b0).f m).hom cz := by
    rw [hzcdef, hczdef]
    exact congrArg (fun k => k.hom c) (HomologicalComplex.cyclesMap_i
      (vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) b0) m)
  have hπzc : ((vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ
      m).hom zc = b0 := by
    rw [hzcdef]
    refine Eq.trans ?_ (hfund b0)
    exact (congrArg (fun k => k.hom c) (HomologicalComplex.homologyπ_naturality
      (vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) b0) m)).symm
  obtain ⟨fz, hfzdef⟩ : ∃ fz, fz = VA.fixedVal R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      (vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) m cz := ⟨_, rfl⟩
  have huc : PartialPurity.untwist R θc _ fz =
      ((vectorEval R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) b0).f m).hom cz := by
    rw [hfzdef, vectorEval_apply]
    refine untwist_eq_eval R θc b0 (fun φ => ?_) _
    rw [hb0def]
    rfl
  have efz : ((vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles
      m).hom zc ⊗ₜ[R] θc.symm 1 = fz := by
    rw [hzc, ← huc]
    exact tmul_untwist R θc _
  have hγc : ∀ γ, VA.diagonal R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      (vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      (vectorAction R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) m γ fz = fz := by
    intro γ
    rw [hfzdef]
    exact VA.fixedVal_invariant R A.lab _ _ _ m cz γ
  -- the pair of slices
  let K : KSet X := ⟨{x}, isCompact_singleton⟩
  let F := sliceSupport (A.restrict S g) I K
  let F' := sliceSupport A (GA.upSet S I) K
  let pm := HA.pairMap R _ _ (joinMap A S g I) (join_mapsTo A S g I K)
  let Φ : (HA.singularPair R Fᶜ).X N → (HA.singularPair R F'ᶜ).X (N+m) := fun s =>
    (pm.f (N+m)).hom (HA.relativeShuffle R Fᶜ
      ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) N m s
      (((vectorPair R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles m).hom zc))
  have hraw : ∀ s : (HA.singularPair R Fᶜ).X N,
      DeformationProduct.rawPair R A.lab S Fᶜ F'ᶜ (joinMap A S g I) (join_mapsTo A S g I K) N m
        (s ⊗ₜ[R] θa.symm 1) fz = Φ s ⊗ₜ[R] α := by
    intro s
    rw [← efz, hαdef]
    exact rawPair_gen A R S g I K N m s _ _ _
  let Ψ : (HA.singularPair R Fᶜ).homology N → (HA.singularPair R F'ᶜ).homology (N+m) := fun h =>
    (HomologicalComplex.homologyMap pm (N+m)).hom (HA.LocalProduct.relativeCross R Fᶜ
      ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) N m
      nl.leibniz h b0)
  have hΨ : Function.Bijective Ψ :=
    raw_bij A S g I R nl.leibniz x hxb' N m rfl rfl b0 hb0
  have hΨ0 : Ψ 0 = 0 := by
    simp only [Ψ, map_zero, LinearMap.zero_apply]
  have hΨc : ∀ s : (HA.singularPair R Fᶜ).cycles N, ∃ t : (HA.singularPair R F'ᶜ).cycles (N+m),
      ((HA.singularPair R F'ᶜ).iCycles (N+m)).hom t =
          Φ (((HA.singularPair R Fᶜ).iCycles N).hom s) ∧
        ((HA.singularPair R F'ᶜ).homologyπ (N+m)).hom t =
          Ψ (((HA.singularPair R Fᶜ).homologyπ N).hom s) := by
    intro s
    obtain ⟨sc, hsc⟩ : ∃ sc, sc = HA.LocalProduct.shuffleCycle R Fᶜ
        ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) N m
        nl.leibniz s zc := ⟨_, rfl⟩
    refine ⟨(HomologicalComplex.cyclesMap pm (N+m)).hom sc, ?_, ?_⟩
    · have e1 : ((HA.singularPair R F'ᶜ).iCycles (N+m)).hom
            ((HomologicalComplex.cyclesMap pm (N+m)).hom sc) =
          (pm.f (N+m)).hom ((HomologicalComplex.iCycles (HA.singularPair R (HA.relativeShuffleSet Fᶜ
              ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))))
              (N+m)).hom sc) :=
        congrArg (fun k => k.hom sc) (HomologicalComplex.cyclesMap_i pm (N+m))
      refine e1.trans ?_
      rw [hsc]
      exact congrArg (pm.f (N+m)).hom
        (HA.LocalProduct.shuffleCycle_rep R _ _ N m nl.leibniz s zc)
    · have e2 : ((HA.singularPair R F'ᶜ).homologyπ (N+m)).hom
            ((HomologicalComplex.cyclesMap pm (N+m)).hom sc) =
          (HomologicalComplex.homologyMap pm (N+m)).hom
            ((HomologicalComplex.homologyπ (HA.singularPair R (HA.relativeShuffleSet Fᶜ
              ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))))
              (N+m)).hom sc) :=
        (congrArg (fun k => k.hom sc) (HomologicalComplex.homologyπ_naturality pm (N+m))).symm
      refine e2.trans (congrArg (HomologicalComplex.homologyMap pm (N+m)).hom ?_)
      have e := HA.LocalProduct.relativeCross_rep R Fᶜ
        ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) N m
        nl.leibniz s zc
      rw [hπzc, ← hsc] at e
      exact e.symm
  -- the slice complexes
  have hunit := PartialPurity.unit_card A R hU
  have hmB := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul
    (A.restrict S g) R I K
  have hmA := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul
    A R (GA.upSet S I) K
  have hsurj := oldGroup_surjective A.lab S
  obtain ⟨T, hT⟩ : ∃ T : (HA.regradeFunctor R
        (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
          (sliceChains (A.restrict S g) R I K) ⟶
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
          (sliceChains A R (GA.upSet S I) K),
      T = tensorCycle _ (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          z.val z.closed ≫ prodMap A R S g I K := ⟨_, rfl⟩
  have hTf : ∀ w, (T.f 0).hom w = ((prodMap A R S g I K).f 0).hom (HA.tensorIn _
      (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) 0 0 0 (add_zero 0)
      (w ⊗ₜ[R] z.val)) := by
    intro w
    rw [hT]
    rfl
  let iC0 := PartialPurity.rIso (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (sliceChains (A.restrict S g) R I K) N 0 hNZ
  let iC1 := PartialPurity.rIso (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
    (sliceChains (A.restrict S g) R I K) (N+1) (-1) h1
  let iD0 := PartialPurity.rIso (d + (GA.dimE A.lab Finset.univ : ℤ))
    (sliceChains A R (GA.upSet S I) K) (N+m) 0 hMZ
  let iD1 := PartialPurity.rIso (d + (GA.dimE A.lab Finset.univ : ℤ))
    (sliceChains A R (GA.upSet S I) K) (N+m+1) (-1) h2
  have hGval : ∀ y : (sliceChains (A.restrict S g) R I K).X N,
      VA.fixedVal R A.lab Finset.univ (HA.singularPair R F'ᶜ)
          (sliceChainAct A R (GA.upSet S I) K) (N+m) (iD0.hom ((T.f 0).hom (iC0.inv y))) =
        DeformationProduct.rawPair R A.lab S Fᶜ F'ᶜ (joinMap A S g I)
          (join_mapsTo A S g I K) N m
          (VA.fixedVal R (A.lab.restrict S) Finset.univ (HA.singularPair R Fᶜ)
            (sliceChainAct (A.restrict S g) R I K) N y) fz := by
    intro y
    have h := prodMap_component A R S g I K N m 0 0 0 (add_zero 0) hNZ (sub_self (m : ℤ))
      hMZ y cz
    have sign : HA.shiftSign R ((d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) *
        ((m : ℤ) - (m : ℤ))) = 1 := by
      rw [sub_self, mul_zero]
      simp [HA.shiftSign, HA.parityOf]
    rw [hTf, hz, hfzdef]
    refine h.trans ?_
    exact (congrArg (fun k : R => k • _) sign).trans (one_smul _ _)
  have hG : ∀ y : (sliceChains (A.restrict S g) R I K).X N,
      VA.fixedVal R A.lab Finset.univ (HA.singularPair R F'ᶜ)
          (sliceChainAct A R (GA.upSet S I) K) (N+m) (iD0.hom ((T.f 0).hom (iC0.inv y))) =
        Φ (PartialPurity.untwist R θa _ (VA.fixedVal R (A.lab.restrict S) Finset.univ
          (HA.singularPair R Fᶜ) (sliceChainAct (A.restrict S g) R I K) N y)) ⊗ₜ[R] α := by
    intro y
    rw [hGval]
    conv_lhs => rw [← tmul_untwist R θa (VA.fixedVal R (A.lab.restrict S) Finset.univ
      (HA.singularPair R Fᶜ) (sliceChainAct (A.restrict S g) R I K) N y)]
    exact hraw _
  have hGpull : ∀ (s : (HA.singularPair R Fᶜ).X N)
      (y : (sliceChains (A.restrict S g) R I K).X N),
      VA.fixedVal R (A.lab.restrict S) Finset.univ (HA.singularPair R Fᶜ)
          (sliceChainAct (A.restrict S g) R I K) N y =
        pullSum R (A.lab.restrict S) Finset.univ (HA.singularPair R Fᶜ)
          (sliceChainAct (A.restrict S g) R I K) θa (VA.Adjoin.oldGroup S A.lab) hunit N s →
      VA.fixedVal R A.lab Finset.univ (HA.singularPair R F'ᶜ)
          (sliceChainAct A R (GA.upSet S I) K) (N+m) (iD0.hom ((T.f 0).hom (iC0.inv y))) =
        pullSum R A.lab Finset.univ (HA.singularPair R F'ᶜ)
          (sliceChainAct A R (GA.upSet S I) K) θω (MonoidHom.id _) hunit (N+m) (Φ s) := by
    intro s y hy
    rw [hGval, hy, pullSum_apply, pullSum_apply, map_smul, map_sum, LinearMap.smul_apply,
      LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [untwist_symm_apply, untwist_symm_apply, hθω', MonoidHom.id_apply]
    conv_lhs => rw [← hγc (GA.gammaCompl A.lab (Finset.subset_univ (GA.upSet S Finset.univ)) γ)]
    have ha := rawPair_action R A.lab S Fᶜ (sliceAct (A.restrict S g) I)
      (act_mapsTo (A.restrict S g) I K) F'ᶜ (sliceAct A (GA.upSet S I))
      (act_mapsTo A (GA.upSet S I) K) (joinMap A S g I) (join_mapsTo A S g I K)
      (join_equivariant A S g I) γ N m (s ⊗ₜ[R] θa.symm 1) fz
    refine ha.symm.trans ?_
    rw [hraw]
    rfl
  -- degree zero cohomology of the slice product
  have hT0 : Function.Bijective (HomologicalComplex.homologyMap T 0).hom := by
    refine homology_bijective_of_cycles T (-1) 0 1 (by norm_num) (by norm_num) ?_ ?_
    · intro x0 hx0 w hw
      have hx1 := cycle_down (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
        (sliceChains (A.restrict S g) R I K) N hNZ x0 hx0
      obtain ⟨u, hudef⟩ : ∃ u, u = PartialPurity.untwist R θa _
          (VA.fixedVal R (A.lab.restrict S) Finset.univ (HA.singularPair R Fᶜ)
            (sliceChainAct (A.restrict S g) R I K) N (iC0.hom x0)) := ⟨_, rfl⟩
      have hu0 : ∀ r, ((HA.singularPair R Fᶜ).d N r).hom u = 0 := by
        intro r
        rw [hudef]
        exact untwist_fixed_d R _ _ _ _ θa N r _ (hx1 r)
      obtain ⟨s, hs⟩ := chain_cycle _ N u hu0
      obtain ⟨t, ht, hπt⟩ := hΨc s
      have hd : (((sliceChains A R (GA.upSet S I) K).d (N+m+1) (N+m)).hom (iD1.hom w)) =
          iD0.hom ((T.f 0).hom (iC0.inv (iC0.hom x0))) := by
        have e := PartialPurity.rIso_d (d + (GA.dimE A.lab Finset.univ : ℤ))
          (sliceChains A R (GA.upSet S I) K) (N+m) (-1) 0 h2 hMZ w
        refine e.symm.trans (congrArg iD0.hom ?_)
        refine hw.trans ?_
        rw [iso_inv_hom]
      have hb : ((HA.singularPair R F'ᶜ).d (N+m+1) (N+m)).hom
          (PartialPurity.untwist R θω _ (VA.fixedVal R A.lab Finset.univ
            (HA.singularPair R F'ᶜ) (sliceChainAct A R (GA.upSet S I) K) (N+m+1) (iD1.hom w))) =
          ((HA.singularPair R F'ᶜ).iCycles (N+m)).hom t := by
        refine (untwist_fixed_boundary R _ _ _ _ θω (N+m+1) (N+m) _).trans ?_
        refine (congrArg (fun y => PartialPurity.untwist R θω _ (VA.fixedVal R A.lab Finset.univ
          (HA.singularPair R F'ᶜ) (sliceChainAct A R (GA.upSet S I) K) (N+m) y)) hd).trans ?_
        rw [hG, untwist_tmul, hθω, one_smul, ← hudef, ht, hs]
      have hπ0 : ((HA.singularPair R F'ᶜ).homologyπ (N+m)).hom t = 0 :=
        HA.LocalProduct.class_zero _ (N+m) t ⟨N+m+1, _, hb⟩
      have hs0 : ((HA.singularPair R Fᶜ).homologyπ N).hom s = 0 := by
        apply hΨ.1
        rw [hΨ0, ← hπt]
        exact hπ0
      obtain ⟨v', hv'⟩ := HA.LocalProduct.class_zero_rep _ N s hs0
      obtain ⟨v1, hv1⟩ := pullSum_fixed R (A.lab.restrict S) Finset.univ
        (HA.singularPair R Fᶜ) (sliceChainAct (A.restrict S g) R I K) θa
        (VA.Adjoin.oldGroup S A.lab) hunit hmB hsurj (N+1) v'
      have hdv : ((sliceChains (A.restrict S g) R I K).d (N+1) N).hom v1 = iC0.hom x0 := by
        apply VA.fixedVal_injective R (A.lab.restrict S) Finset.univ (HA.singularPair R Fᶜ)
          (sliceChainAct (A.restrict S g) R I K) N
        refine (VA.fixedD R _ _ _ _ (N+1) N v1).trans ?_
        rw [hv1, pullSum_d]
        have hv'' : ((HA.singularPair R Fᶜ).d (N+1) N).hom v' = u := hv'.trans hs
        rw [hv'', hudef]
        exact pullSum_val R _ _ _ _ θa _ hunit N _
      refine ⟨iC1.inv v1, ?_⟩
      apply PartialPurity.rIso_hom_injective (K := sliceChains (A.restrict S g) R I K)
        (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) N 0 hNZ
      have e := PartialPurity.rIso_d (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))
        (sliceChains (A.restrict S g) R I K) N (-1) 0 h1 hNZ (iC1.inv v1)
      refine e.trans ?_
      rw [PartialPurity.iso_hom_inv]
      exact hdv
    · intro y hy
      have hy1 := cycle_down (d + (GA.dimE A.lab Finset.univ : ℤ))
        (sliceChains A R (GA.upSet S I) K) (N+m) hMZ y hy
      obtain ⟨u, hudef⟩ : ∃ u, u = PartialPurity.untwist R θω _
          (VA.fixedVal R A.lab Finset.univ (HA.singularPair R F'ᶜ)
            (sliceChainAct A R (GA.upSet S I) K) (N+m) (iD0.hom y)) := ⟨_, rfl⟩
      have hu0 : ∀ r, ((HA.singularPair R F'ᶜ).d (N+m) r).hom u = 0 := by
        intro r
        rw [hudef]
        exact untwist_fixed_d R _ _ _ _ θω (N+m) r _ (hy1 r)
      obtain ⟨s', hs'⟩ := chain_cycle _ (N+m) u hu0
      obtain ⟨h, hh⟩ := hΨ.2 (((HA.singularPair R F'ᶜ).homologyπ (N+m)).hom s')
      obtain ⟨s, rfl⟩ := HA.LocalProduct.class_surjective (HA.singularPair R Fᶜ) N h
      obtain ⟨t, ht, hπt⟩ := hΨc s
      have hst : ((HA.singularPair R F'ᶜ).homologyπ (N+m)).hom (s' - t) = 0 := by
        rw [map_sub, hπt, hh, sub_self]
      obtain ⟨w', hw'⟩ := HA.LocalProduct.class_zero_rep _ (N+m) (s' - t) hst
      have hw'' : ((HA.singularPair R F'ᶜ).d (N+m+1) (N+m)).hom w' =
          u - Φ (((HA.singularPair R Fᶜ).iCycles N).hom s) := by
        refine hw'.trans ?_
        rw [map_sub, hs', ht]
      have hs0 : ∀ r, ((HA.singularPair R Fᶜ).d N r).hom
          (((HA.singularPair R Fᶜ).iCycles N).hom s) = 0 := fun r =>
        congrArg (fun k => k.hom s) ((HA.singularPair R Fᶜ).iCycles_d N r)
      obtain ⟨x1, hx1⟩ := pullSum_fixed R (A.lab.restrict S) Finset.univ
        (HA.singularPair R Fᶜ) (sliceChainAct (A.restrict S g) R I K) θa
        (VA.Adjoin.oldGroup S A.lab) hunit hmB hsurj N
        (((HA.singularPair R Fᶜ).iCycles N).hom s)
      have hx1d : ∀ r, ((sliceChains (A.restrict S g) R I K).d N r).hom x1 = 0 := by
        intro r
        apply VA.fixedVal_injective R (A.lab.restrict S) Finset.univ (HA.singularPair R Fᶜ)
          (sliceChainAct (A.restrict S g) R I K) r
        refine (VA.fixedD R _ _ _ _ N r x1).trans ?_
        rw [hx1, pullSum_d, hs0, map_zero, map_zero]
      obtain ⟨w1, hw1⟩ := pullSum_fixed R A.lab Finset.univ (HA.singularPair R F'ᶜ)
        (sliceChainAct A R (GA.upSet S I) K) θω (MonoidHom.id _) hunit hmA
        Function.surjective_id (N+m+1) w'
      refine ⟨iC0.inv x1, cycle_up _ _ N hNZ x1 hx1d, iD1.inv w1, ?_⟩
      apply PartialPurity.rIso_hom_injective (K := sliceChains A R (GA.upSet S I) K)
        (d + (GA.dimE A.lab Finset.univ : ℤ)) (N+m) 0 hMZ
      rw [map_add]
      have e := PartialPurity.rIso_d (d + (GA.dimE A.lab Finset.univ : ℤ))
        (sliceChains A R (GA.upSet S I) K) (N+m) (-1) 0 h2 hMZ (iD1.inv w1)
      refine (congrArg _ (e.trans (congrArg _ (PartialPurity.iso_hom_inv iD1 w1)))).trans ?_
      apply VA.fixedVal_injective R A.lab Finset.univ (HA.singularPair R F'ᶜ)
        (sliceChainAct A R (GA.upSet S I) K) (N+m)
      have ed : VA.fixedVal R A.lab Finset.univ (HA.singularPair R F'ᶜ)
            (sliceChainAct A R (GA.upSet S I) K) (N+m)
            (((sliceChains A R (GA.upSet S I) K).d (N+m+1) (N+m)).hom w1) =
          TensorProduct.map ((HA.singularPair R F'ᶜ).d (N+m+1) (N+m)).hom LinearMap.id
            (VA.fixedVal R A.lab Finset.univ (HA.singularPair R F'ᶜ)
              (sliceChainAct A R (GA.upSet S I) K) (N+m+1) w1) :=
        VA.fixedD R _ _ _ _ (N+m+1) (N+m) w1
      rw [map_add, hGpull _ _ hx1]
      refine (congrArg (_ + ·) ed).trans ?_
      rw [hw1, pullSum_d, hw'', ← map_add, add_sub_cancel, hudef]
      exact pullSum_val R _ _ _ _ θω _ hunit (N+m) _
  -- transfer to the invariant cochain stalks
  obtain ⟨f, hf⟩ : ∃ f : (VA.partialRel (A.restrict S g) R I I).obj K ⟶
      (VA.partialRel A R (GA.upSet S I) (GA.upSet S I)).obj K,
      f = tensorCycle _ _ z.val z.closed ≫
        VA.adjoinRel A R S g I I (Finset.Subset.refl I) K := ⟨_, rfl⟩
  change Function.Bijective (HomologicalComplex.homologyMap
    (tensorCycle _ _ z.val z.closed ≫
      VA.adjoinRel A R S g I I (Finset.Subset.refl I) K) 0)
  rw [← hf]
  let β := (HA.regradeFunctor R (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).map
    (sliceChainMap (A.restrict S g) R I K)
  let γ := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (sliceChainMap A R (GA.upSet S I) K)
  have nat : β ≫ tensorCycle ((VA.partialRel (A.restrict S g) R I I).obj K)
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) z.val z.closed =
      tensorCycle _ (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          z.val z.closed ≫
        HA.tensorMap β (𝟙 (vectorMinus R A.lab
          (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    exact (HA.tensorMapAux_in β (𝟙 (vectorMinus R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) n n 0 (add_zero n) y z.val).symm
  have comm : β ≫ f = T ≫ γ := by
    have pn := prodMap_natural A R S g I K
    rw [CategoryTheory.Functor.map_id] at pn
    rw [hf, hT, ← Category.assoc, nat, Category.assoc, Category.assoc]
    exact congrArg (tensorCycle _ (vectorMinus R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) z.val z.closed ≫ ·) pn.symm
  have hβ : Function.Bijective (HomologicalComplex.homologyMap β 0) :=
    PartialPurity.regrade_bijective _ _ (slice_bij (A.restrict S g) R hUb I K) 0
  have hγ : Function.Bijective (HomologicalComplex.homologyMap γ 0) :=
    PartialPurity.regrade_bijective _ _ (slice_bij A R hU (GA.upSet S I) K) 0
  have hcomp : Function.Bijective (fun y => HomologicalComplex.homologyMap f 0
      (HomologicalComplex.homologyMap β 0 y)) := by
    have e : (fun y => HomologicalComplex.homologyMap f 0
        (HomologicalComplex.homologyMap β 0 y)) =
        fun y => HomologicalComplex.homologyMap γ 0 (HomologicalComplex.homologyMap T 0 y) := by
      funext y
      have k := congrArg (fun q => HomologicalComplex.homologyMap q 0) comm
      simp only [HomologicalComplex.homologyMap_comp] at k
      exact congrArg (fun q => q y) k
    rw [e]
    exact hγ.comp hT0
  exact (Function.Bijective.of_comp_iff _ hβ).1 hcomp

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

end
