import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.Basic

/-!
# Change of the orientation identification (Pardon §5.1)

Two orientation data `(O, e)` and `(O', e')` differ by the unique isomorphism of
Definition 4.1.3, and the two virtual fundamental class functionals correspond under it.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- The trace `[E] ↦ 1` is determined by its defining property. -/
theorem trace_unique {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (hu : GA.UnitsAt L R)
    {τ τ' : (vectorMinus R L Finset.univ).homology 0 →ₗ[R] R}
    (hτ : IsObstructionTrace R L τ) (hτ' : IsObstructionTrace R L τ') : τ = τ' := by
  have hv := (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass
    R ι L Finset.univ) hu
  obtain ⟨x0, hx0, -⟩ := hv.1
  apply LinearMap.ext
  intro z
  have hsur : Function.Surjective (vectorTop R L) :=
    (((vectorChains R L Finset.univ).extendHomologyIso
      (chainIndex (GA.dimE L Finset.univ : ℤ))
      (vector_top_index L)).symm.toLinearEquiv).surjective
  obtain ⟨y, rfl⟩ := hsur z
  obtain ⟨r, hr⟩ := (hv.2.1 x0 hx0).2 y
  subst hr
  simp only [map_smul, hτ x0 hx0, hτ' x0 hx0]

section Sheaf
variable {X R : Type} [TopologicalSpace X] [CommRing R] {O O' : GA.OrientationSystem X R}
  (φ : O.openModule.Hom O'.openModule) (B : Set X)

theorem mapVanishing_incl :
    mapVanishing φ B ≫ vanishingIncl O' B = vanishingIncl O B ≫ φ := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

theorem mapVanishing_inverse (ψ : O'.openModule.Hom O.openModule) (h : φ ≫ ψ = 𝟙 _) :
    mapVanishing φ B ≫ mapVanishing ψ B = 𝟙 (vanishingOpen O B).diagram := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have h1 := congrArg (fun f => f.app U) h
  simp only [NatTrans.comp_app, NatTrans.id_app] at h1
  exact ConcreteCategory.congr_hom h1 a.val

end Sheaf

/-- Composition with a morphism of coefficient modules, on `K`-sections. -/
theorem zerothMap_comp_module {R X : Type} [CommRing R] [TopologicalSpace X]
    {F : HA.KComplex R X} {G H : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (u : G.Hom H) (K : KSet X) :
    zerothMap (HA.KArrow.comp j (HA.CompactCech.moduleKArrow u)) K =
      zerothMap j K ≫ u.app (op K) := by
  unfold zerothMap
  change _ ≫ ((j.app K).f 0 ≫
      ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (u.app (op K))).f 0) ≫ _ = _
  rw [HomologicalComplex.single_map_f_self]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

/-- **Change of the orientation identification.** -/
theorem identificationChange {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    IdentificationChangeStatement (A := A) (R := R) (h := h) (O := O) := by
  intro hlo O' e e' he he'
  obtain ⟨φ, ⟨hiso, hresp⟩, -⟩ :=
    ImplicitAtlas.Full.GA.orientation_unique_proof A R O O' e e' he he'
  haveI := hiso
  have hbij : ∀ U : (Opens X)ᵒᵖ, Function.Bijective (φ.app U).hom := fun U => by
    haveI : IsIso (φ.app U) := NatIso.isIso_app_of_isIso φ U
    exact ConcreteCategory.bijective_of_isIso (φ.app U)
  refine ⟨φ, hbij, fun I x y p s => hresp I x y p s, ?_⟩
  intro v v' hv hv' a
  obtain ⟨S, hS⟩ := hv.2.1
  obtain ⟨hr, u, j, c, τ, hj, hc, hτ, hveq⟩ := hv.2.2 S hS
  obtain ⟨_, _, j', c', τ', hj', hc', hτ', hveq'⟩ := hv'.2.2 S hS
  set B := A.restrict (↑S : Set ι) hr with hBdef
  have hB : GA.UnitsAt B.lab R := unitsAt_restrict A (↑S : Set ι) hr R h
  have hframes : ∀ (I : Finset ↥(↑S : Set ι)) (x : X) (y : B.Regular I)
      (p : GA.Foot B.transitions ∅ I y.val (B.base x)) (s : O.fiber x),
      restrictFrames A (↑S : Set ι) hr R O' e' I x y p (HA.aroundStalkMap φ {x} s) =
        restrictFrames A (↑S : Set ι) hr R O e I x y p s := by
    intro I x y p s
    simp only [restrictFrames, LinearEquiv.trans_apply]
    exact congrArg _ (hresp (GA.upSet (↑S : Set ι) I) x y (restrict_foot A (↑S : Set ι) hr p) s)
  set m := mapVanishing φ B.boundary with hm
  set Φ := HA.CompactCech.moduleKArrow (HA.alphaToCompactMap m) with hΦ
  set Ψ := HA.CompactCech.moduleKArrow
    (HA.alphaToCompactMap (mapVanishing (inv φ) B.boundary)) with hΨ
  have h1 : m ≫ mapVanishing (inv φ) B.boundary = 𝟙 (vanishingOpen O B.boundary).diagram :=
    mapVanishing_inverse φ B.boundary (inv φ) (IsIso.hom_inv_id φ)
  have h2 : mapVanishing (inv φ) B.boundary ≫ m = 𝟙 (vanishingOpen O' B.boundary).diagram :=
    mapVanishing_inverse (inv φ) B.boundary φ (IsIso.inv_hom_id φ)
  have hmK : ∀ K : KSet X,
      Function.Bijective ((HA.alphaToCompactMap m).app (op K)).hom := by
    intro K
    haveI : IsIso ((HA.alphaToCompactMap m).app (op K)) := by
      refine ⟨(HA.alphaToCompactMap (mapVanishing (inv φ) B.boundary)).app (op K), ?_, ?_⟩
      · have := congrArg (fun f => (HA.alphaToCompactMap f).app (op K)) h1
        simpa only [HA.alphaToCompactMap_comp, HA.alphaToCompactMap_id, NatTrans.comp_app,
          NatTrans.id_app] using this
      · have := congrArg (fun f => (HA.alphaToCompactMap f).app (op K)) h2
        simpa only [HA.alphaToCompactMap_comp, HA.alphaToCompactMap_id, NatTrans.comp_app,
          NatTrans.id_app] using this
    exact ConcreteCategory.bijective_of_isIso ((HA.alphaToCompactMap m).app (op K))
  have hj₁ : IsRelativeOrientationIdentification B R hB O' u
      (restrictFrames A (↑S : Set ι) hr R O' e') (HA.KArrow.comp j Φ) := by
    refine ⟨fun K => ?_, fun I K x hx y p hy hN c₀ w w' => ?_⟩
    · rw [hΦ, zerothMap_comp_module]
      exact (hmK K).comp (hj.1 K)
    · have hval : ∀ z, valueAt O' B.boundary K x hx (zerothMap (HA.KArrow.comp j Φ) K z) =
          HA.aroundStalkMap φ {x} (valueAt O B.boundary K x hx (zerothMap j K z)) := by
        intro z
        have hx' : ({x} : Set X) ⊆ K.1 := Set.singleton_subset_iff.mpr hx
        have key : (HA.alphaToCompactMap m).app (op K) ≫
              (HA.aroundRes (vanishingOpen O' B.boundary) hx' ≫
                HA.aroundStalkMap (vanishingIncl O' B.boundary) {x}) =
            (HA.aroundRes (vanishingOpen O B.boundary) hx' ≫
              HA.aroundStalkMap (vanishingIncl O B.boundary) {x}) ≫
                HA.aroundStalkMap φ {x} := by
          have nat : HA.aroundStalkMap m K.1 ≫
                HA.aroundRes (vanishingOpen O' B.boundary) hx' =
              HA.aroundRes (vanishingOpen O B.boundary) hx' ≫ HA.aroundStalkMap m {x} :=
            (HA.aroundRes_stalkMap m hx').symm
          change HA.aroundStalkMap m K.1 ≫ _ = _
          rw [← Category.assoc, nat, Category.assoc, Category.assoc,
            ← HA.aroundStalkMap_comp, ← HA.aroundStalkMap_comp, hm, mapVanishing_incl]
        rw [hΦ, zerothMap_comp_module]
        exact ConcreteCategory.congr_hom key (zerothMap j K z)
      have heq : ∀ z, restrictFrames A (↑S : Set ι) hr R O' e' I x y p
            (valueAt O' B.boundary K x hx (zerothMap (HA.KArrow.comp j Φ) K z)) =
          restrictFrames A (↑S : Set ι) hr R O e I x y p
            (valueAt O B.boundary K x hx (zerothMap j K z)) := fun z => by
        rw [hval]
        exact hframes I x y p _
      erw [heq]
      exact hj.2 I K x hx y p hy hN c₀ w w'
  have hid := ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification
    B R hB O' (ImplicitAtlas.Full.GA.UniversalIdent.locallyOrientable_restrict hr hlo) u
    (restrictFrames A (↑S : Set ι) hr R O' e')
    (ImplicitAtlas.Full.GA.UniversalIdent.compatible_restrict hr O' e' he')
  have hjj : j' = HA.KArrow.comp j Φ := hid.1.unique hj' hj₁
  have hΦΨ : HA.KArrow.comp Φ Ψ = HA.KArrow.id _ := by
    rw [hΦ, hΨ]
    apply HA.KArrow.ext
    intro K
    change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map _ ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map _ = 𝟙 _
    rw [← Functor.map_comp]
    have := congrArg (fun f => (HA.alphaToCompactMap f).app (op K)) h1
    simp only [HA.alphaToCompactMap_comp, HA.alphaToCompactMap_id, NatTrans.comp_app,
      NatTrans.id_app] at this
    rw [this]
    exact CategoryTheory.Functor.map_id _ _
  have hΨΦ : HA.KArrow.comp Ψ Φ = HA.KArrow.id _ := by
    rw [hΦ, hΨ]
    apply HA.KArrow.ext
    intro K
    change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map _ ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map _ = 𝟙 _
    rw [← Functor.map_comp]
    have := congrArg (fun f => (HA.alphaToCompactMap f).app (op K)) h2
    simp only [HA.alphaToCompactMap_comp, HA.alphaToCompactMap_id, NatTrans.comp_app,
      NatTrans.id_app] at this
    rw [this]
    exact CategoryTheory.Functor.map_id _ _
  let Φe := LinearEquiv.ofBijective (HA.CompactCech.coefficient Φ d)
    (HA.CompactCech.coefficient_bijective_of_inverse Φ Ψ hΦΨ hΨΦ d)
  have hc'' : comparisonSquare (virtualRel B R hB) (orientationComplex O' B.boundary)
      (HA.KArrow.comp j Φ) d (c.trans Φe) := by
    intro z
    obtain ⟨w, hw1, hw2⟩ := hc z
    refine ⟨w, hw1, ?_⟩
    change HA.CompactCech.coefficient (HA.KArrow.comp j Φ) d w =
      HA.CompactCech.coefficient Φ d (c z)
    rw [HA.CompactCech.coefficient_comp, LinearMap.comp_apply]
    exact congrArg _ hw2
  have hcc : c' = c.trans Φe :=
    (hid.2 _ hj₁).unique (hjj ▸ hc') hc''
  have hττ : τ' = τ := trace_unique B.lab hB hτ' hτ
  subst hveq hveq'
  rw [hcc, hττ]
  have hsymm : (c.trans Φe).symm
      (HA.CompactCech.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (mapVanishing φ A.boundary))) d a) = c.symm a := by
    apply (c.trans Φe).injective
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  change τ (virtualPushClass B R hB ((c.trans Φe).symm
      (HA.CompactCech.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (mapVanishing φ A.boundary))) d a))) =
    τ (virtualPushClass B R hB (c.symm a))
  rw [hsymm]

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
end
