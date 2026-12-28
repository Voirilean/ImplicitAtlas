/-
XT3_FLOER_AUG_ACT_PROD: transports of the partial complexes in total-degree coordinates
(Pardon, arXiv:1309.2370v6, Definition 6.3.2).
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Sum
import ImplicitAtlas.Specs.Full.VA.VirtualExtension

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA (singularPair pairMap relativeShuffleSet relativeShuffle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc
  (rv rin rv_rin rv_injective exists_rin pm_pm pm_congr formula_free)

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

variable (R : Type) [CommRing R]

/-- The underlying function of a composite of `ModuleCat` morphisms, in `.hom'` form. -/
theorem hom'_comp_apply {M N O : ModuleCat.{0} R} (f : M ⟶ N) (g : N ⟶ O) (x : M) :
    (f ≫ g).hom' x = g.hom' (f.hom' x) := rfl

theorem hom'_eq_concrete {M N : ModuleCat.{0} R} (f : M ⟶ N) (x : M) :
    f.hom' x = ConcreteCategory.hom f x := rfl

/-- Variant of `tensorCx_hom_ext` whose elementwise condition is stated with the explicit
underlying function `.hom'`, avoiding the `ConcreteCategory` coercion during kernel conversion. -/
theorem tensorCx_hom_ext_hom' {A B E : CochainComplex (ModuleCat.{0} R) ℤ}
    (f g : HA.tensorCx A B ⟶ E)
    (h : ∀ (n i j : ℤ) (hij : i + j = n) (a : A.X i) (b : B.X j),
      (f.f n).hom' (HA.tensorIn A B n i j hij (a ⊗ₜ[R] b)) =
        (g.f n).hom' (HA.tensorIn A B n i j hij (a ⊗ₜ[R] b))) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun a b => ?_
  exact h n ij.1.1 ij.1.2 ij.2 a b

theorem tensorCx_hom_ext {A B E : CochainComplex (ModuleCat.{0} R) ℤ}
    (f g : HA.tensorCx A B ⟶ E)
    (h : ∀ (n i j : ℤ) (hij : i + j = n) (a : A.X i) (b : B.X j),
      f.f n (HA.tensorIn A B n i j hij (a ⊗ₜ[R] b)) =
        g.f n (HA.tensorIn A B n i j hij (a ⊗ₜ[R] b))) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun a b => ?_
  exact h n ij.1.1 ij.1.2 ij.2 a b

theorem regrade_transport' {C D : ChainComplex (ModuleCat.{0} R) ℕ} (φ : C ⟶ D) {m m' : ℤ}
    (hm : m' = m) (n : ℕ) (hq : m' - (n : ℤ) = m - (n : ℤ)) (x : C.X n) :
    (HA.regradeIso R m D n).hom
        ((((HA.regradeFunctor R m).obj D).XIsoOfEq hq).hom
          ((((HA.regradeFunctor R m').map φ ≫
              eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj D) hm)).f
            (m' - (n : ℤ))) ((HA.regradeIso R m' C n).inv x))) = φ.f n x := by
  subst hm
  rw [eqToHom_refl, Category.comp_id]
  change (HA.regradeIso R m' D n).hom
    ((HomologicalComplex.extendMap φ (ImplicitAtlas.chainIndex m')).f (m' - (n : ℤ))
      ((HA.regradeIso R m' C n).inv x)) = _
  rw [HomologicalComplex.extendMap_f φ (ImplicitAtlas.chainIndex m') (i := n)
    (i' := m' - (n : ℤ)) rfl]
  change (HA.regradeIso R m' D n).hom ((HA.regradeIso R m' D n).inv
    (φ.f n ((HA.regradeIso R m' C n).hom ((HA.regradeIso R m' C n).inv x)))) = _
  simp

section Transport

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)
  (I J : Finset ι) (K L : Finset κ) (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
  (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)

theorem rv_partialTransport (D : ℤ) (N : ℕ)
    (hD : D = d + (GA.dimE P.lab Finset.univ : ℤ) - (N : ℤ))
    (hD' : D = e + (GA.dimE Q.lab Finset.univ : ℤ) - (N : ℤ))
    (t : ((partialRel P R I J).obj (fullSupport X)).X D) :
    rv R (e + (GA.dimE Q.lab Finset.univ : ℤ)) (twistedChains Q R K L (fullSupport Y)) D N hD'
        ((partialTransport φ I J K L hI hJ R).f D t) =
      (twistedTransport φ I J K L hI hJ R).f N
        (rv R (d + (GA.dimE P.lab Finset.univ : ℤ)) (twistedChains P R I J (fullSupport X)) D N
          hD t) := by
  obtain ⟨x, rfl⟩ := exists_rin R _ _ D N hD t
  rw [rv_rin]
  subst hD
  exact regrade_transport' R (twistedTransport φ I J K L hI hJ R) φ.total_eq N hD' x

theorem partialTransport_rin (D : ℤ) (N : ℕ)
    (hD : D = d + (GA.dimE P.lab Finset.univ : ℤ) - (N : ℤ))
    (hD' : D = e + (GA.dimE Q.lab Finset.univ : ℤ) - (N : ℤ))
    (x : (twistedChains P R I J (fullSupport X)).X N) :
    (partialTransport φ I J K L hI hJ R).f D
        (rin R (d + (GA.dimE P.lab Finset.univ : ℤ)) (twistedChains P R I J (fullSupport X)) D N
          hD x) =
      rin R (e + (GA.dimE Q.lab Finset.univ : ℤ)) (twistedChains Q R K L (fullSupport Y)) D N hD'
        ((twistedTransport φ I J K L hI hJ R).f N x) := by
  apply rv_injective R _ _ D N hD'
  erw [rv_partialTransport R φ I J K L hI hJ D N hD hD', rv_rin, rv_rin]

theorem twisted_val (N : ℕ) (w : (twistedChains P R I J (fullSupport X)).X N) :
    fixedVal R Q.lab Finset.univ _ (deformChainAct Q R K L (fullSupport Y)) N
        ((twistedTransport φ I J K L hI hJ R).f N w) =
      TensorProduct.map ((rawTransport φ I J K L hI hJ R).f N).hom
        (dualObsMap (φ.fin _ _ φ.mem_univ) R)
        (fixedVal R P.lab Finset.univ _ (deformChainAct P R I J (fullSupport X)) N w) := rfl

theorem fixedVal_rv_eqToHom (P : GA.Atlas X ι d) (I J : Finset ι) {K₀ K₁ : KSet X} (h : K₀ = K₁)
    (hm : Set.MapsTo (ContinuousMap.id ↥(deform P I J)) (supp P I J K₀)ᶜ (supp P I J K₁)ᶜ)
    (D : ℤ) (N : ℕ) (hD : D = d + (GA.dimE P.lab Finset.univ : ℤ) - (N : ℤ))
    (t : ((partialRel P R I J).obj K₀).X D) :
    fixedVal R P.lab Finset.univ _ (deformChainAct P R I J K₁) N
        (rv R (d + (GA.dimE P.lab Finset.univ : ℤ)) (twistedChains P R I J K₁) D N hD
          ((eqToHom (congrArg (partialRel P R I J).obj h)).f D t)) =
      TensorProduct.map ((HA.pairMap R _ _ (ContinuousMap.id _) hm).f N).hom LinearMap.id
        (fixedVal R P.lab Finset.univ _ (deformChainAct P R I J K₀) N
          (rv R (d + (GA.dimE P.lab Finset.univ : ℤ)) (twistedChains P R I J K₀) D N hD t)) := by
  subst h
  have e : HA.pairMap R (supp P I J K₀)ᶜ (supp P I J K₀)ᶜ (ContinuousMap.id _) hm = 𝟙 _ :=
    HA.pairMap_id R _ hm
  rw [e]
  refine Eq.symm ?_
  exact LinearMap.congr_fun
    (show TensorProduct.map ((𝟙 (HA.singularPair R (supp P I J K₀)ᶜ) :
        HA.singularPair R (supp P I J K₀)ᶜ ⟶ _).f N).hom
        (LinearMap.id : Module.Dual R (GA.ObsLine P.lab Finset.univ R) →ₗ[R] _) = LinearMap.id from
      TensorProduct.map_id) _

end Transport


end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
