import Mathlib
import ImplicitAtlas.Specs.Full.VA.StratumTotal

/-!
# The lower strata do not contribute over an open stratum

The last remark of Proposition 6.2.3 of Pardon, *Implicit atlases and integral virtual fundamental
classes*: relative chains of a chart over an empty compact set vanish.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

/-- Relative chains of a pair `(Y, Y)` vanish. -/
theorem isZero_singularPair_of_forall (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y]
    (A : Set Y) (hA : ∀ y, y ∈ A) (i : ℕ) : IsZero ((HA.singularPair R A).X i) := by
  let r : C(Y, ↥A) := ⟨fun y => ⟨y, hA y⟩, continuous_id.subtype_mk _⟩
  have hr : (HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of ↥A) r ≫
      HA.subspaceChain R A = 𝟙 _ := by
    unfold HA.subspaceChain
    refine ((HA.singularFunctor R).map_comp _ _).symm.trans ?_
    refine Eq.trans ?_ ((HA.singularFunctor R).map_id (TopCat.of Y))
    exact congrArg (fun f => (HA.singularFunctor R).map f) rfl
  have : Epi (HA.subspaceChain R A) := epi_of_epi_fac hr
  have h0 : HA.singularPairProj R A = 0 := cokernel.π_of_epi _
  have hepi : Epi ((HA.singularPairProj R A).f i) := by
    infer_instance
  exact IsZero.of_epi_eq_zero ((HA.singularPairProj R A).f i) (by rw [h0]; rfl)

/-- The relative chains of a chart over a compact set with empty support vanish. -/
theorem partialRel_eq_zero_of_supp {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι : Type} [DecidableEq ι] [Fintype ι] {e : ℤ} (A : GA.Atlas Y ι e) (R : Type) [CommRing R]
    (I J : Finset ι) (K : KSet Y) (m : ℤ) (hsupp : ∀ p, p ∉ supp A I J K)
    (x : ((partialRel A R I J).obj K).X m) : x = 0 := by
  have h0 : ∀ i : ℕ, IsZero ((HA.singularPair R (supp A I J K)ᶜ).X i) :=
    isZero_singularPair_of_forall R _ hsupp
  by_cases hm : m ≤ e + (GA.dimE A.lab Finset.univ : ℤ)
  · have hz : IsZero (((partialRel A R I J).obj K).X m) := by
      have hf : (chainIndex (e + (GA.dimE A.lab Finset.univ : ℤ))).f
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat = m := chainIndex_toNat _ _ hm
      refine IsZero.of_iso ?_ (HomologicalComplex.extendXIso (twistedChains A R I J K)
        (chainIndex (e + (GA.dimE A.lab Finset.univ : ℤ))) hf)
      have hsub : Subsingleton (rawChains A R I J K
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat) :=
        ⟨fun a b => (eq_zero_of_isZero (h0 _) a).trans (eq_zero_of_isZero (h0 _) b).symm⟩
      have : Subsingleton ((twistedChains A R I J K).X
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat) := by
        refine ⟨fun a b => ?_⟩
        apply fixedVal_injective R A.lab Finset.univ _ (deformChainAct A R I J K)
        exact Subsingleton.elim (α := rawChains A R I J K _ ⊗[R]
          Module.Dual R (GA.ObsLine A.lab Finset.univ R)) _ _
      exact ModuleCat.isZero_of_subsingleton _
    exact eq_zero_of_isZero hz x
  · exact eq_zero_of_isZero (HA.regrade_isZero_of_lt R _ m (twistedChains A R I J K) (by omega)) x

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

theorem closedK_eq_empty (K : KSet X) (s t : S) (hK : K.1 ⊆ openStratum SA.baseStrata s)
    (hts : t < s) (x : ↥(closedStratum SA.baseStrata t)) : x ∉ (closedK SA K t).1 := by
  intro hx
  have h1 : SA.baseStrata.level x.val = s := hK hx
  have h2 : SA.baseStrata.level x.val ≤ t := x.property
  rw [h1] at h2
  exact absurd hts (not_lt_of_le h2)

variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)

/-- The last remark of Proposition 6.2.3. -/
theorem stratumSupport :
    StratumSupportStatement (SA := SA) (hv := hv) (R := R) (h := h) := by
  intro K s hK t hts q x
  refine flagSum_eq_zero (fun a b _ m y => ?_) q x
  refine partialRel_eq_zero_of_supp (closedAtlas SA hv t) R a b (closedK SA K t) m
    (fun p hp => ?_) y
  obtain ⟨-, z, hz, -⟩ := hp
  exact closedK_eq_empty SA K s t hK hts z hz

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end
