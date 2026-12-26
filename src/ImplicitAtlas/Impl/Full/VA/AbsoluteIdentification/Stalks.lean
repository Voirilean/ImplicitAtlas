import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.Basic

/-!
# Absolute zeroth identifications with their stalk formulas

The construction of `PartialOrientation.Abs.proved` for a given compatible chart identification,
keeping the formulas of the stalk maps at interior and at atlas-boundary points.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.GA.Impl.BoundaryExact (viaEdge)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem Tw_self (A : GA.Atlas X ι d) (R : Type) [CommRing R] (hU : GA.UnitsAt A.lab R)
    (I : Finset ι) (K : KSet X) (z : ((partialAbs A R I I).obj K).homology 0) :
    Tw A R hU I I I I (Finset.Subset.refl I) (Finset.Subset.refl I) (Finset.Subset.refl I) K z =
      z := by
  unfold Tw
  have e : transitionWeight A.lab R hU I I •
        (absTransfer A R I I (Finset.Subset.refl I) (Finset.Subset.refl I)
          (Finset.Subset.refl I)).app K = 𝟙 _ := by
    rw [transitionWeight_self, one_smul, absTransfer_id A R I I (Finset.Subset.refl I)]
    rfl
  rw [e, HomologicalComplex.homologyMap_id]
  rfl

theorem hK_point (A : GA.Atlas X ι d) (x : X) (hx : x ∈ A.boundary) (z : ↥A.boundary) :
    z ∈ ({⟨x, hx⟩} : Set ↥A.boundary) ↔ z.val ∈ ({x} : Set X) := by
  simp only [Set.mem_singleton_iff, Subtype.ext_iff]

theorem abs_data (A : GA.Atlas X ι d) (R : Type) [CommRing R] (hU : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable A) (u : GA.NormalProductLaws A R)
    (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e) :
    ∃ loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (partialAbs A R I J))
        (orientationComplex O (outsideFoot A I J)),
      (∀ I J (hIJ : I ⊆ J), ZerothIso (loc I J hIJ)) ∧
      (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
          (hsub : outsideFoot A I' J' ⊆ outsideFoot A I J)
          (K : KSet X) (z : ((partialAbs A R I J).obj K).homology 0),
          zerothMap (loc I' J' b) K
              (HomologicalComplex.homologyMap
                (transitionWeight A.lab R hU J J' • (absTransfer A R I J a b c).app K) 0 z) =
            (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)
              (zerothMap (loc I J hIJ) K z)) ∧
      ∃ θd : ∀ (I : Finset ι) (x : X),
          ((partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            HA.openStalk (vanishingOpen O (outsideFoot A I I ∪ A.boundary)) x,
      (∀ I : Finset ι,
      ∀ (x : X) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
          (hy : y.val ∉ A.charts.bd I)
          (hN : (chainIndex (VA.chainShift A)).f
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
          (c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
          (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
          (HomologicalComplex.homologyMap
              (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
                  (VA.obsCross A R u I w v) ≫
                VA.toPoint (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
                  (VA.slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
            HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
              (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
                (e I x y p
                  ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
                    (θd I x
                      (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                          (chainIndex (VA.chainShift A)) hN).inv.hom
                        ((HomologicalComplex.homologyMap
                          (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v)) ∧
      ∃ (Obd : GA.OrientationSystem ↥A.boundary R)
        (eb : GA.OrientationIdentification (BdStalk.dA A) R Obd)
        (_ : GA.CompatibleIdentification (BdStalk.dA A) R Obd eb)
        (ub : GA.NormalProductLaws (BdStalk.dA A) R)
        (τ : ∀ x : ↥A.boundary, O.fiber x.val ≃ₗ[R] Obd.fiber x),
      (∀ (x : ↥A.boundary) (I : Finset ι) (y : (BdStalk.dA A).Regular I)
        (p : GA.Foot (BdStalk.dA A).transitions ∅ I y.val ((BdStalk.dA A).base x)),
        τ x = viaEdge A (GA.boundaryRestrictionValid A) O Obd e eb x I y p) ∧
      ∃ θB : ∀ (I : Finset ι) (x : ↥A.boundary),
          ((VA.partialRel (BdStalk.dA A) R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
            HA.openStalk (VA.vanishingOpen Obd
              (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) x,
      (∀ I : Finset ι,
      ∀ (x : ↥A.boundary) (y : (BdStalk.dA A).Regular I)
          (p : GA.Foot (BdStalk.dA A).transitions ∅ I y.val ((BdStalk.dA A).base x))
          (hy : y.val ∉ (BdStalk.dA A).charts.bd I)
          (hN : (chainIndex (VA.chainShift (BdStalk.dA A))).f
            (GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I)) = 0)
          (c : (VA.sliceChains (BdStalk.dA A) R I ⟨{x}, isCompact_singleton⟩).homology
            (GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I)))
          (w : GA.ObsLine (BdStalk.dA A).lab I R)
          (v : GA.ObsLine (BdStalk.dA A).lab (Finset.univ \ I) R),
          (HomologicalComplex.homologyMap
              (VA.evalChains (BdStalk.dA A).lab Finset.univ _
                  (VA.sliceChainAct (BdStalk.dA A) R I ⟨{x}, isCompact_singleton⟩)
                  (VA.obsCross (BdStalk.dA A) R ub I w v) ≫
                VA.toPoint (VA.sliceSupport (BdStalk.dA A) I ⟨{x}, isCompact_singleton⟩) (y, 0)
                  (VA.slice_point_mem (BdStalk.dA A) I ⟨{x}, isCompact_singleton⟩ x rfl y p))
              (GA.regDim (BdStalk.dA A) I + GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))).hom c =
            HA.pointCross R ub.leibniz y (0 : GA.E (BdStalk.dA A).lab (Finset.univ \ I))
              (GA.regDim (BdStalk.dA A) I) (GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd (BdStalk.dA A) I y hy R)).hom
                (eb I x y p
                  ((HA.aroundStalkMap (VA.vanishingIncl Obd
                      (VA.outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {x}).hom
                    (θB I x
                      (((VA.twistedChains (BdStalk.dA A) R I I
                            ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                          (chainIndex (VA.chainShift (BdStalk.dA A))) hN).inv.hom
                        ((HomologicalComplex.homologyMap
                          (VA.sliceChainMap (BdStalk.dA A) R I ⟨{x}, isCompact_singleton⟩)
                          (GA.regDim (BdStalk.dA A) I +
                            GA.dimE (BdStalk.dA A).lab (Finset.univ \ I))).hom c)))) w)
                  ⊗ₜ[R] v)) ∧
      ∀ (I : Finset ι) (x : X), ∃ ρ : ((partialAbs A R I I).obj
          ⟨{x}, isCompact_singleton⟩).homology 0 →ₗ[R] O.fiber x,
        (∀ (K : KSet X) (hx : x ∈ K.1) (s : ((partialAbs A R I I).obj K).homology 0),
          (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I)) {x}).hom
              (((HA.alphaToCompact (vanishingOpen O (outsideFoot A I I))).res K
                ⟨{x}, isCompact_singleton⟩ (Set.singleton_subset_iff.2 hx)).hom
                  ((zerothMap (loc I I (Finset.Subset.refl I)) K).hom s)) =
            ρ ((HA.resH (partialAbs A R I I) 0 K ⟨{x}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hx)).hom s)) ∧
        (∀ (hx : x ∈ A.boundary) z, τ ⟨x, hx⟩ (ρ z) =
          (HA.aroundStalkMap (vanishingIncl Obd
              (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary))
              {(⟨x, hx⟩ : ↥A.boundary)}).hom
            (θB I ⟨x, hx⟩ (HP A R I I ⟨{x}, isCompact_singleton⟩
              ⟨{⟨x, hx⟩}, isCompact_singleton⟩ (hK_point A x hx) z))) ∧
        (x ∉ A.boundary → ∀ w, ρ (PI A R I I ⟨{x}, isCompact_singleton⟩ w) =
          (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {x}).hom
            (θd I x w)) := by
  classical
  have hO' : GA.IsOrientation A R O := ⟨e, he⟩
  choose θd hcontd hdesc using fun I : Finset ι =>
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Diag.proved X ι d A R hU O hlo u e he I
  have hex : GA.OrientationExists A R := fun _ _ => ⟨O, e, he⟩
  obtain ⟨Obd, eb, heb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.boundaryOrientationExists
      ι X d A R (GA.boundaryRestrictionValid A) hex hex (BdStalk.dA_locallyOrientable A hlo)
  obtain ⟨τ, hτ, -⟩ := ImplicitAtlas.Full.GA.Impl.BoundaryExact.stalkIso A
    (GA.boundaryRestrictionValid A) O Obd e he eb heb
  have ub : GA.NormalProductLaws (BdStalk.dA A) R :=
    normalProductLaws ι ↥A.boundary (d - 1) (BdStalk.dA A) R
  choose θdB hcontB hdescB using fun I : Finset ι =>
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Diag.proved
      ↥A.boundary ι (d - 1) (BdStalk.dA A) R hU Obd (BdStalk.dA_locallyOrientable A hlo) ub eb
      heb I
  have hK : ∀ (x : X) (hx : x ∈ A.boundary) (z : ↥A.boundary),
      z ∈ ({⟨x, hx⟩} : Set ↥A.boundary) ↔ z.val ∈ ({x} : Set X) := by
    intro x hx z
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  have closedX : ∀ I J : Finset ι, IsClosed (outsideFoot A I J ∪ A.boundary) := fun I J =>
    (((A.regularImage_open I).inter (A.regularImage_open J)).isClosed_compl).union
      A.boundary_closed
  have closedO : ∀ I J : Finset ι, IsClosed (outsideFoot A I J) := fun I J =>
    ((A.regularImage_open I).inter (A.regularImage_open J)).isClosed_compl
  have closedB : ∀ I J : Finset ι,
      IsClosed (outsideFoot (BdStalk.dA A) I J ∪ (BdStalk.dA A).boundary) := fun I J =>
    ((((BdStalk.dA A).regularImage_open I).inter
      ((BdStalk.dA A).regularImage_open J)).isClosed_compl).union (BdStalk.dA A).boundary_closed
  have notB : ∀ (I : Finset ι) (x : X) (hx : x ∈ A.boundary), x ∈ A.regularImage I →
      (⟨x, hx⟩ : ↥A.boundary) ∉ outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary := by
    intro I x hx hI h
    rcases h with h | h
    · exact h ⟨(BdStalk.dA_regularImage_iff A I ⟨x, hx⟩).mpr hI,
        (BdStalk.dA_regularImage_iff A I ⟨x, hx⟩).mpr hI⟩
    · exact h
  have hpt : ∀ x : X, x ∉ A.boundary →
      ∀ z ∈ (⟨{x}, isCompact_singleton⟩ : KSet X).1, z ∉ A.boundary := by
    intro x hx z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact hx
  -- the stalk maps of the diagonal complexes
  have key0 : ∀ (I : Finset ι) (x : X),
      ∃ ρx : ((partialAbs A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 →ₗ[R] O.fiber x,
        (∀ (hx : x ∈ A.boundary) z, τ ⟨x, hx⟩ (ρx z) =
          (HA.aroundStalkMap (vanishingIncl Obd
              (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary))
              {(⟨x, hx⟩ : ↥A.boundary)}).hom
            (θdB I ⟨x, hx⟩ (HP A R I I ⟨{x}, isCompact_singleton⟩
              ⟨{⟨x, hx⟩}, isCompact_singleton⟩ (hK x hx) z))) ∧
        (x ∉ A.boundary → ∀ w, ρx (PI A R I I ⟨{x}, isCompact_singleton⟩ w) =
          (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {x}).hom
            (θd I x w)) ∧
        (x ∈ A.regularImage I → Function.Bijective ρx) := by
    intro I x
    by_cases hx : x ∈ A.boundary
    · let x' : ↥A.boundary := ⟨x, hx⟩
      let Ψ := HP A R I I ⟨{x}, isCompact_singleton⟩ ⟨{x'}, isCompact_singleton⟩ (hK x hx)
      let ι' := (HA.aroundStalkMap (vanishingIncl Obd
          (outsideFoot (BdStalk.dA A) I I ∪ (BdStalk.dA A).boundary)) {x'}).hom
      let f : ((partialAbs A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 →ₗ[R]
          Obd.fiber x' := ι'.comp ((θdB I x').toLinearMap.comp Ψ)
      refine ⟨(τ x').symm.toLinearMap.comp f, fun _ z => (τ x').apply_symm_apply (f z),
        fun h => absurd hx h, fun hI => ?_⟩
      have h0 : Subsingleton (((partialRel A R I I).obj
          ⟨{x}, isCompact_singleton⟩).homology 0) :=
        (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved X ι d A R hU hlo I I
          (Finset.Subset.refl I) x).2 (Or.inr hx)
      have h1 : Subsingleton (((partialRel A R I I).obj
          ⟨{x}, isCompact_singleton⟩).homology (0 + 1)) :=
        (ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo I I
          (Finset.Subset.refl I)).1.2.1 x (0 + 1) (by norm_num)
      have hΨ : Function.Bijective Ψ :=
        BdStalk.psi_bijective A R I I _ _ (hK x hx) h0 h1
      have hι : Function.Bijective ι' :=
        ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.vanishing_stalk_bijective
          R Obd _ (closedB I I) x' (notB I x hx hI)
      exact (τ x').symm.bijective.comp (hι.comp ((θdB I x').bijective.comp hΨ))
    · let φ := LinearEquiv.ofBijective _
        (PI_bijective A R I I ⟨{x}, isCompact_singleton⟩ (hpt x hx))
      let ι0 := (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I ∪ A.boundary)) {x}).hom
      let f : ((partialAbs A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 →ₗ[R]
          O.fiber x := ι0.comp ((θd I x).toLinearMap.comp φ.symm.toLinearMap)
      refine ⟨f, fun h => absurd h hx, fun _ w => ?_, fun hI => ?_⟩
      · show ι0 (θd I x (φ.symm (φ w))) = ι0 (θd I x w)
        rw [φ.symm_apply_apply]
      · have hnot : x ∉ outsideFoot A I I ∪ A.boundary := by
          rintro (h | h)
          · exact h ⟨hI, hI⟩
          · exact hx h
        have hι : Function.Bijective ι0 :=
          ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.vanishing_stalk_bijective
            R O _ (closedX I I) x hnot
        exact hι.comp ((θd I x).bijective.comp φ.symm.bijective)
  choose ρ0 hρbd hρint hρbij using key0
  -- transfers to the diagonal
  have htr : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X), x ∈ A.regularImage I →
      x ∈ A.regularImage J → Function.Bijective
        (Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
          ⟨{x}, isCompact_singleton⟩) := by
    intro I J hIJ x hI hJ
    by_cases hx : x ∈ A.boundary
    · exact bij_smul _ _ _ (transitionWeight_unit A.lab R hU J I)
        (fun m => hsmul _ _ 0 m)
        ((BdStalk.proved X ι d A R hU O hlo hO').2.2 I J hIJ x hx hI hJ)
    · have p1 := PI_bijective A R I J ⟨{x}, isCompact_singleton⟩ (hpt x hx)
      have p2 := PI_bijective A R I I ⟨{x}, isCompact_singleton⟩ (hpt x hx)
      have r : Function.Bijective
          (Rw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
            ⟨{x}, isCompact_singleton⟩) :=
        (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved X ι d A R hU hlo I J hIJ
          x).1 ⟨hI, hJ⟩
      constructor
      · intro a b h
        obtain ⟨a', rfl⟩ := p1.2 a
        obtain ⟨b', rfl⟩ := p1.2 b
        rw [Tw_PI, Tw_PI] at h
        exact congrArg _ (r.1 (p2.1 h))
      · intro c
        obtain ⟨c', rfl⟩ := p2.2 c
        obtain ⟨a', ha⟩ := r.2 c'
        exact ⟨PI A R I J _ a', by rw [Tw_PI, ha]⟩
  have hsing : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X), x ∈ outsideFoot A I J →
      Subsingleton (((partialAbs A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0) := by
    intro I J hIJ x hx
    by_cases hxb : x ∈ A.boundary
    · exact (BdStalk.proved X ι d A R hU O hlo hO').2.1 I J hIJ x hxb hx
    · have p := PI_bijective A R I J ⟨{x}, isCompact_singleton⟩ (hpt x hxb)
      have : Subsingleton (((partialRel A R I J).obj
          ⟨{x}, isCompact_singleton⟩).homology 0) :=
        (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.proved X ι d A R hU hlo I J hIJ
          x).2 (Or.inl hx)
      exact (Equiv.ofBijective _ p).symm.subsingleton
  -- the stalk isomorphisms
  have key : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (x : X),
      ∃ θx : ((partialAbs A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (vanishingOpen O (outsideFoot A I J)) x,
        ∀ z, (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I J)) {x}).hom (θx z) =
          ρ0 I x (Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
            ⟨{x}, isCompact_singleton⟩ z) := by
    intro I J hIJ x
    by_cases hx : x ∈ outsideFoot A I J
    · have := hsing I J hIJ x hx
      have := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.stalk_subsingleton
        O (outsideFoot A I J) x hx
      refine ⟨LinearEquiv.ofLinear 0 0 (LinearMap.ext fun _ => Subsingleton.elim _ _)
        (LinearMap.ext fun _ => Subsingleton.elim _ _), fun z => ?_⟩
      rw [Subsingleton.elim z 0]
      simp only [map_zero]
    · have hV : x ∈ A.regularImage I ∧ x ∈ A.regularImage J := by
        by_contra h
        exact hx h
      let σ := LinearEquiv.ofBijective _
        (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.vanishing_stalk_bijective
          R O _ (closedO I J) x hx)
      have hb : Function.Bijective ((ρ0 I x).comp
          (Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
            ⟨{x}, isCompact_singleton⟩)) :=
        (hρbij I x hV.1).comp (htr I J hIJ x hV.1 hV.2)
      let ρ := LinearEquiv.ofBijective _ hb
      exact ⟨ρ.trans σ.symm, fun z => σ.apply_symm_apply (ρ z)⟩
  choose θ hθ using key
  have reduce : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (V : Opens X)
      (a : (vanishingOpen O (outsideFoot A I J)).obj V) (y : X) (hy : y ∈ V)
      (z : ((partialAbs A R I J).obj ⟨{y}, isCompact_singleton⟩).homology 0),
      ρ0 I y (Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
          ⟨{y}, isCompact_singleton⟩ z) = (HA.openGerm O.openModule V y hy).hom a.val →
      θ I J hIJ y z = (HA.openGerm (vanishingOpen O (outsideFoot A I J)) V y hy).hom a := by
    intro I J hIJ V a y hy z h
    apply DiagCont.around_vanishing_injective O (outsideFoot A I J) y
    rw [hθ, DiagCont.around_vanishing_germ]
    exact h
  -- continuity
  have hcont : ∀ (I J : Finset ι) (hIJ : I ⊆ J) (K : KSet X)
      (s : ((partialAbs A R I J).obj K).homology 0) (x0 : X), x0 ∈ K.1 →
      ∃ (V : Opens X) (_ : x0 ∈ V) (a : (vanishingOpen O (outsideFoot A I J)).obj V),
        ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
          θ I J hIJ y ((HA.resH (partialAbs A R I J) 0 K ⟨{y}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hyK)).hom s) =
            (HA.openGerm (vanishingOpen O (outsideFoot A I J)) V y hy).hom a := by
    intro I J hIJ K s x0 hx0
    by_cases hx0o : x0 ∈ outsideFoot A I J
    · have h0 : (HA.resH (partialAbs A R I J) 0 K ⟨{x0}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hx0)).hom s =
          (HA.resH (partialAbs A R I J) 0 K ⟨{x0}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hx0)).hom 0 := by
        have := hsing I J hIJ x0 hx0o
        exact Subsingleton.elim _ _
      obtain ⟨W, hW, h⟩ := res_nhds (partialAbs A R I J)
        (ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo I J hIJ).2
        K s 0 x0 hx0 h0
      refine ⟨W, hW, 0, fun y hyK hy => ?_⟩
      rw [h y hyK hy]
      simp only [map_zero]
    have hV : x0 ∈ A.regularImage I ∧ x0 ∈ A.regularImage J := by
      by_contra h
      exact hx0o h
    by_cases hx0b : x0 ∈ A.boundary
    · obtain ⟨V0, hx0V0, σ, hσ⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.germ_surj
        O.openModule x0 (ρ0 I x0 (Tw A R hU I J I I (Finset.Subset.refl I)
          (Finset.Subset.refl I) hIJ ⟨{x0}, isCompact_singleton⟩
          ((HA.resH (partialAbs A R I J) 0 K ⟨{x0}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hx0)).hom s)))
      obtain ⟨K1, g, V1, hV1, hV1K, hx0V1, hint, hbd⟩ :=
        Stokes.proved_bd X ι d A R hU O hlo u e he I (θd I) (hdesc I) Obd eb heb ub τ hτ
          (θdB I) (hdescB I) x0 hx0b hV.1 V0 hx0V0 σ
      have hg : ∀ (y : X) (hy : y ∈ V1), ρ0 I y
          ((HA.resH (partialAbs A R I I) 0 K1 ⟨{y}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 (hV1K hy))).hom g) =
          (HA.openGerm O.openModule V0 y (hV1 hy)).hom σ := by
        intro y hy
        by_cases hyb : y ∈ A.boundary
        · apply (τ ⟨y, hyb⟩).injective
          rw [hρbd I y hyb]
          exact hbd y hy hyb (hK y hyb)
        · obtain ⟨z, hz1, hz2⟩ := hint y hy hyb
          rw [← hz1]
          exact (hρint I y hyb z).trans hz2
      have hres_t : ∀ (y : X) (hy : y ∈ K.1),
          (HA.resH (partialAbs A R I I) 0 K ⟨{y}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hy)).hom
            (Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ K s) =
          Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
            ⟨{y}, isCompact_singleton⟩
            ((HA.resH (partialAbs A R I J) 0 K ⟨{y}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hy)).hom s) := fun y hy =>
        Tw_res A R hU I J I I _ _ hIJ K _ _ s
      have e0 : (HA.resH (partialAbs A R I I) 0 K1 ⟨{x0}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 (hV1K hx0V1))).hom g =
          (HA.resH (partialAbs A R I I) 0 K ⟨{x0}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hx0)).hom
            (Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ K s) := by
        apply (hρbij I x0 hV.1).1
        rw [hg x0 hx0V1, hres_t x0 hx0]
        exact hσ
      let L : KSet X := ⟨K.1 ∩ K1.1, K.2.inter_right K1.2.isClosed⟩
      have hL1 : L.1 ⊆ K1.1 := Set.inter_subset_right
      have hL : L.1 ⊆ K.1 := Set.inter_subset_left
      have hx0L : x0 ∈ L.1 := ⟨hx0, hV1K hx0V1⟩
      obtain ⟨W, hW, h⟩ := res_nhds (partialAbs A R I I)
        (ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo I I
          (Finset.Subset.refl I)).2 L
        ((HA.resH (partialAbs A R I I) 0 K1 L hL1).hom g)
        ((HA.resH (partialAbs A R I I) 0 K L hL).hom
          (Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ K s))
        x0 hx0L (by rw [res_res, res_res]; exact e0)
      let V : Opens X := V1 ⊓ W ⊓ ⟨(outsideFoot A I J)ᶜ, (closedO I J).isOpen_compl⟩
      have hVV0 : V ≤ V0 := inf_le_left.trans (inf_le_left.trans hV1)
      refine ⟨V, ⟨⟨hx0V1, hW⟩, hx0o⟩, ⟨(O.openModule.res V0 V hVV0).hom σ,
        fun y hy hyB => absurd hyB hy.2⟩, fun y hyK hy => ?_⟩
      apply reduce
      have hyV1 : y ∈ V1 := hy.1.1
      have hyL : y ∈ L.1 := ⟨hyK, hV1K hyV1⟩
      have e1 := h y hyL hy.1.2
      rw [res_res, res_res] at e1
      rw [← hres_t y hyK]
      refine (congrArg (ρ0 I y) e1.symm).trans ((hg y hyV1).trans ?_)
      exact (HA.openGerm_res O.openModule hVV0 y hy σ).symm
    · obtain ⟨N, hN, hxN, hNB⟩ := exists_compact_between (isCompact_singleton (x := x0))
        A.boundary_closed.isOpen_compl (Set.singleton_subset_iff.2 hx0b)
      let L : KSet X := ⟨K.1 ∩ N, K.2.inter_right hN.isClosed⟩
      have hL : L.1 ⊆ K.1 := Set.inter_subset_left
      have hLb : ∀ z ∈ L.1, z ∉ A.boundary := fun z hz => hNB hz.2
      have hx0N : x0 ∈ interior N := hxN rfl
      have hx0L : x0 ∈ L.1 := ⟨hx0, interior_subset hx0N⟩
      obtain ⟨s', hs'⟩ := (PI_bijective A R I J L hLb).2
        ((HA.resH (partialAbs A R I J) 0 K L hL).hom s)
      obtain ⟨s'', hs''⟩ : ∃ s'', s'' =
          Rw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ L s' := ⟨_, rfl⟩
      obtain ⟨V1, hx0V1, a1, ha1⟩ := hcontd I L s'' x0 hx0L
      let V : Opens X := V1 ⊓ ⟨interior N, isOpen_interior⟩ ⊓
        ⟨(outsideFoot A I J)ᶜ, (closedO I J).isOpen_compl⟩
      have hVV1 : V ≤ V1 := inf_le_left.trans inf_le_left
      refine ⟨V, ⟨⟨hx0V1, hx0N⟩, hx0o⟩, ⟨(O.openModule.res V1 V hVV1).hom a1.val,
        fun y hy hyB => absurd hyB hy.2⟩, fun y hyK hy => ?_⟩
      apply reduce
      have hyL : y ∈ L.1 := ⟨hyK, interior_subset hy.1.2⟩
      have hyb : y ∉ A.boundary := hLb y hyL
      have hsy : (HA.resH (partialAbs A R I J) 0 K ⟨{y}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hyK)).hom s =
          PI A R I J ⟨{y}, isCompact_singleton⟩
            ((HA.resH (partialRel A R I J) 0 L ⟨{y}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hyL)).hom s') := by
        rw [← res_res (partialAbs A R I J) K L ⟨{y}, isCompact_singleton⟩ hL
          (Set.singleton_subset_iff.2 hyL) s, ← hs', PI_res]
      have e2 : Rw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
            ⟨{y}, isCompact_singleton⟩
            ((HA.resH (partialRel A R I J) 0 L ⟨{y}, isCompact_singleton⟩
              (Set.singleton_subset_iff.2 hyL)).hom s') =
          (HA.resH (partialRel A R I I) 0 L ⟨{y}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hyL)).hom s'' := by
        rw [hs'']
        exact (Rw_res A R hU I J I I _ _ hIJ L _ _ s').symm
      rw [hsy, Tw_PI, hρint I y hyb, e2, ha1 y hyL hy.1.1, DiagCont.around_vanishing_germ]
      exact (HA.openGerm_res O.openModule hVV1 y hy a1.val).symm
  -- independence of the diagonal
  have star : ∀ (I I' : Finset ι) (a : I ⊆ I') (x : X), x ∈ A.regularImage I →
      x ∈ A.regularImage I' →
      ∀ z : ((partialAbs A R I I').obj ⟨{x}, isCompact_singleton⟩).homology 0,
        ρ0 I' x (Tw A R hU I I' I' I' a (Finset.Subset.refl I') (Finset.Subset.refl I')
            ⟨{x}, isCompact_singleton⟩ z) =
          ρ0 I x (Tw A R hU I I' I I (Finset.Subset.refl I) (Finset.Subset.refl I) a
            ⟨{x}, isCompact_singleton⟩ z) := by
    intro I I' a x hI hI' z
    by_cases hxb : x ∈ A.boundary
    · apply (τ ⟨x, hxb⟩).injective
      rw [hρbd I' x hxb, hρbd I x hxb, HP_Tw, HP_Tw]
      exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.proved
        ↥A.boundary ι (d - 1) (BdStalk.dA A) R hU Obd (BdStalk.dA_locallyOrientable A hlo) ub eb
        heb I I' a ⟨x, hxb⟩
        ⟨(BdStalk.dA_regularImage_iff A I ⟨x, hxb⟩).mpr hI,
          (BdStalk.dA_regularImage_iff A I' ⟨x, hxb⟩).mpr hI'⟩
        (θdB I ⟨x, hxb⟩) (θdB I' ⟨x, hxb⟩)
        (fun y p hy hN c w v => hdescB I ⟨x, hxb⟩ y p hy hN c w v)
        (fun y p hy hN c w v => hdescB I' ⟨x, hxb⟩ y p hy hN c w v) _
    · obtain ⟨w, rfl⟩ := (PI_bijective A R I I' ⟨{x}, isCompact_singleton⟩ (hpt x hxb)).2 z
      rw [Tw_PI, Tw_PI, hρint I' x hxb, hρint I x hxb]
      exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.proved X ι d A R hU O hlo u e
        he I I' a x ⟨hI, hI'⟩ (θd I x) (θd I' x)
        (fun y p hy hN c w v => hdesc I x y p hy hN c w v)
        (fun y p hy hN c w v => hdesc I' x y p hy hN c w v) w
  have compat : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
      (hsub : outsideFoot A I' J' ⊆ outsideFoot A I J) (x : X)
      (w : ((partialAbs A R I J).obj ⟨{x}, isCompact_singleton⟩).homology 0),
      θ I' J' b x (Tw A R hU I J I' J' a b c ⟨{x}, isCompact_singleton⟩ w) =
        (HA.aroundStalkMap (coeffInclusion O hsub) {x}).hom (θ I J hIJ x w) := by
    intro I J I' J' a b c hIJ hsub x w
    by_cases hx : x ∈ outsideFoot A I J
    · have := hsing I J hIJ x hx
      rw [Subsingleton.elim w 0]
      simp only [map_zero]
    have hx' : x ∉ outsideFoot A I' J' := fun h => hx (hsub h)
    have r1 : x ∈ A.regularImage I ∧ x ∈ A.regularImage J := by
      by_contra h
      exact hx h
    have r2 : x ∈ A.regularImage I' ∧ x ∈ A.regularImage J' := by
      by_contra h
      exact hx' h
    apply DiagCont.around_vanishing_injective O (outsideFoot A I' J') x
    rw [hθ I' J' b x, around_incl_coeffInclusion O hsub, hθ I J hIJ x]
    have hI'J : I' ⊆ J := b.trans c
    obtain ⟨z', hz'⟩ : ∃ z', z' = Tw A R hU I J I I' (Finset.Subset.refl I) a hI'J
        ⟨{x}, isCompact_singleton⟩ w := ⟨_, rfl⟩
    have eA : Tw A R hU I' J' I' I' (Finset.Subset.refl I') (Finset.Subset.refl I') b
          ⟨{x}, isCompact_singleton⟩
          (Tw A R hU I J I' J' a b c ⟨{x}, isCompact_singleton⟩ w) =
        Tw A R hU I I' I' I' a (Finset.Subset.refl I') (Finset.Subset.refl I')
          ⟨{x}, isCompact_singleton⟩ z' := by
      rw [hz', Tw_comp, Tw_comp]
    have eB : Tw A R hU I J I I (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ
          ⟨{x}, isCompact_singleton⟩ w =
        Tw A R hU I I' I I (Finset.Subset.refl I) (Finset.Subset.refl I) a
          ⟨{x}, isCompact_singleton⟩ z' := by
      rw [hz', Tw_comp]
    rw [eA, eB]
    exact star I I' a x r1.1 r2.1 z'
  have glue := fun (I J : Finset ι) (hIJ : I ⊆ J) =>
    ImplicitAtlas.Impl.Full.HA.PureStalkGluing.proved R X (partialAbs A R I J)
      (vanishingOpen O (outsideFoot A I J))
      (ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d A R hU hlo I J hIJ).2
      (ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.vanishing_sheaf O _)
      (θ I J hIJ) (hcont I J hIJ)
  choose loc hz hval hsep using glue
  refine ⟨loc, hz, ?_, θd, hdesc, Obd, eb, heb, ub, τ, hτ, θdB, hdescB, fun I x =>
    ⟨ρ0 I x, fun K hx s => ?_, hρbd I x, hρint I x⟩⟩
  rotate_left
  · have h1 := hval I I (Finset.Subset.refl I) K s x hx
    refine (congrArg (HA.aroundStalkMap (vanishingIncl O (outsideFoot A I I)) {x}).hom h1).trans ?_
    refine (hθ I I (Finset.Subset.refl I) x _).trans ?_
    exact congrArg (ρ0 I x) (Tw_self A R hU I _ _)
  intro I J I' J' a b c hIJ hsub K z
  apply hsep I' J' b K
  intro x hx
  have hsx : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 hx
  have hnat := Tw_res A R hU I J I' J' a b c K ⟨{x}, isCompact_singleton⟩ hsx z
  have h1 := hval I' J' b K (Tw A R hU I J I' J' a b c K z) x hx
  have h2 := hval I J hIJ K z x hx
  have h3 := ConcreteCategory.congr_hom
    (HA.aroundRes_stalkMap (coeffInclusion O hsub) hsx)
    ((zerothMap (loc I J hIJ) K).hom z)
  refine h1.trans ?_
  rw [hnat, compat I J I' J' a b c hIJ hsub x]
  refine (congrArg _ h2.symm).trans ?_
  exact h3


end ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification
end
