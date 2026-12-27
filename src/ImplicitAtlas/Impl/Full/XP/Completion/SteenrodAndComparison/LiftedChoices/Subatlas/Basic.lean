import Mathlib
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement

/-!
# Subatlas invariance of the lifted virtual class

Pardon, arXiv:1309.2370v6, Lemma 5.2.1 for the lifted class of §5.2: passing to a finite
covering subatlas preserves the class in `H_d(X, ∂X; o^∨)`.

The exterior product with a fundamental cycle of the added obstruction spaces is a map of virtual
cochains from the subatlas to the atlas.  It commutes with the pushforwards (4.2.12), with the
traces `[E] ↦ 1` and with the orientation identifications on `H⁰`, so the independence lemma for
maps of virtual cochains applies.

The comparison on `H⁰` needs local orientability over `ℤ`.  It is not an extra assumption: the
orientation identification of a virtual input intertwines the two stabilizer actions, hence gives
local orientability over `R`, and the invertibility of the group orders lifts this to `ℤ` when
`R` is non-trivial.  Over the zero ring every complex vanishes.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Subatlas

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.FA.RegularMatrixCoefficient
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R} {O : GA.OrientationSystem X R}
  [CompactSpace ↥A.boundary]

/-- The orientation identification of a virtual input intertwines the two stabilizer actions at
every regular zero, so the atlas is locally orientable over the coefficient ring. -/
theorem orientableOver_of_input (I : VirtualInput A R h O) : GA.LocallyOrientableOver A R := by
  intro J x hx g hg f
  let w := (A.transitions.psi ∅ J (Finset.empty_subset J) ⟨x.val, hx⟩).val
  have hfoot : GA.Foot A.transitions ∅ J x.val (A.base (A.base.symm w)) :=
    ⟨Finset.empty_subset J, hx, (A.base.apply_symm_apply w).symm⟩
  obtain ⟨v, hv⟩ := (I.e J (A.base.symm w) x hfoot).surjective f.hom
  have hs := I.compatible.2.1.2 J (A.base.symm w) x hfoot g hg v
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  have h1 := hs ω
  rw [hv] at h1
  exact h1

/-- Over the zero ring every comparison of virtual resolutions holds. -/
theorem sameClass_of_subsingleton [Subsingleton R] {ι' : Type} [DecidableEq ι'] [Fintype ι']
    {A' : GA.Atlas X ι' d} {h' : GA.UnitsAt A'.lab R} [CompactSpace ↥A'.boundary]
    {I : VirtualInput A R h O} {I' : VirtualInput A' R h' O}
    (W : VirtualResolution I) (W' : VirtualResolution I') (hp : I'.pair = I.pair) :
    SameClass W W' hp := by
  have hm : ∀ (P Q : DR.Cochains R) (f g : P ⟶ Q), f = g := fun P Q f g => by
    refine HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    haveI := Module.subsingleton R (Q.X n)
    exact Subsingleton.elim _ _
  have hq : ∀ (P Q : DR.Cochains R) (f : P ⟶ Q), HA.isQuasiIso f := fun P Q f q => by
    haveI := Module.subsingleton R (P.homology q)
    haveI := Module.subsingleton R (Q.homology q)
    exact ⟨fun a b _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨⟨0, hq _ _ _, ?_⟩, fun a _ => congrArg _ (hm _ _ _ _)⟩
  have e : (0 : DR.relativeFiber W'.res ⟶ DR.relativeFiber W.res) ≫ W.φ =
      W'.φ ≫ eqToHom (congrArg DR.relativeCech hp) := hm _ _ _ _
  rw [e]
  exact DR.homotopic_refl _

/-- Lemma 5.2.1 for the lifted class, given local orientability of the large atlas. -/
theorem subatlas_sameClass (hlo : GA.LocallyOrientable A)
    (S : Set ι) [Fintype ↥S] (hv : GA.RestrictionValid A S)
    [CompactSpace ↥(A.restrict S hv).boundary] (I : VirtualInput A R h O)
    (I' : VirtualInput (A.restrict S hv) R (VA.unitsAt_restrict A S hv R h) O)
    (he' : I'.e = VA.restrictFrames A S hv R O I.e)
    (W : VirtualResolution I) (W' : VirtualResolution I') : SameClass W W' rfl := by
  classical
  let h'' := VA.unitsAt_restrict A S hv R h
  obtain ⟨z, hz, hdz⟩ := exists_fundCycle (R := R) A.lab
    (Finset.univ \ GA.upSet S Finset.univ : Finset ι) h
  -- the exterior product with `z`
  let B := vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
  let Φ : HA.KArrow (virtualRel (A.restrict S hv) R h'') (virtualRel A R h) :=
    { app := fun K => tensorRight ((virtualRel (A.restrict S hv) R h'').obj K) B z hdz ≫
        extendVirtualRel A R h S hv h'' K
      naturality := fun K L hKL => by
        have hr := extendVirtualRel_res A R h S hv h'' K L hKL
        have ht : (virtualRel (A.restrict S hv) R h'').res K L hKL ≫
              tensorRight ((virtualRel (A.restrict S hv) R h'').obj L) B z hdz =
            tensorRight ((virtualRel (A.restrict S hv) R h'').obj K) B z hdz ≫
              HA.tensorMap ((virtualRel (A.restrict S hv) R h'').res K L hKL) (𝟙 B) := by
          apply HomologicalComplex.Hom.ext
          funext n
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact (HA.tensorMapAux_in ((virtualRel (A.restrict S hv) R h'').res K L hKL) (𝟙 B) n n 0
            (add_zero n) x z).symm
        rw [← Category.assoc, ht, Category.assoc, hr, Category.assoc] }
  have hΦ : ∀ (K : KSet X) (n : ℤ) (x : ((virtualRel (A.restrict S hv) R h'').obj K).X n),
      (Φ.app K).f n x = ((extendVirtualRel A R h S hv h'' K).f n).hom
        (HA.tensorIn ((virtualRel (A.restrict S hv) R h'').obj K) B n n 0 (add_zero n)
          (x ⊗ₜ[R] z)) := fun _ _ _ => rfl
  have hj' : IsRelativeOrientationIdentification (A.restrict S hv) R h'' O I'.u
      (restrictFrames A S hv R O I.e) I'.j := he' ▸ I'.identifies
  -- compatibility on `H⁰`
  have key : ∀ (K : KSet X) (x : ((virtualRel (A.restrict S hv) R h'').obj K).homology 0),
      (zerothMap I.j K).hom ((HomologicalComplex.homologyMap (Φ.app K) 0).hom x) =
        (zerothMap I'.j K).hom x := by
    intro K x
    obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective
      (((virtualRel (A.restrict S hv) R h'').obj K).homologyπ 0)).mp inferInstance x
    obtain ⟨zc, hzc⟩ := exists_cycle0 B z hdz
    obtain ⟨t, ht, hπz⟩ := fundCycle_class A.lab _ z hz zc hzc
    have hπΦ := congrArg (fun m => m.hom x')
      (HomologicalComplex.homologyπ_naturality (Φ.app K) 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπΦ
    rw [hπΦ]
    refine enlargementComparison X ι d A R h O hlo I.e I.compatible S hv I.u I'.u I.j I'.j
      I.identifies hj' K x' zc ((HomologicalComplex.cyclesMap (Φ.app K) 0).hom x') t
      (hkd _ _) ht hπz ?_
    have hi := congrArg (fun m => m.hom x') (HomologicalComplex.cyclesMap_i (Φ.app K) 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
    rw [hi, hzc]
    exact hΦ K 0 _
  -- the pushforwards
  let Ψ : vectorMinus R (A.restrict S hv).lab Finset.univ ⟶ vectorMinus R A.lab Finset.univ :=
    tensorRight _ B z hdz ≫ vectorProduct R A.lab S
  have hpush : VA.Offset.translateMap d (Φ.app (fullSupport X)) ≫
        ImplicitAtlas.Full.VA.virtualPush A R h =
      ImplicitAtlas.Full.VA.virtualPush (A.restrict S hv) R h'' ≫ Ψ := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hsq := VirtualCycle.Total.EnlargementPush.square A R S hv h h'' n n 0 (add_zero n) x z
    have hs : HA.shiftSign R (d * 0) = 1 := by
      rw [mul_zero]
      rfl
    rw [hs, one_smul] at hsq
    exact hsq
  -- the traces
  have htrace : ∀ y, I.τ ((HomologicalComplex.homologyMap Ψ 0).hom y) = I'.τ y := by
    intro y
    obtain ⟨a, ha, hda⟩ := exists_fundCycle (R := R) (A.restrict S hv).lab Finset.univ h''
    obtain ⟨ca, hca⟩ := exists_cycle0 _ a hda
    obtain ⟨cx, hcx, hbij⟩ := fund_class (A.restrict S hv).lab Finset.univ h'' a ha
    have hcacx : ca = cx := by
      apply (ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono ((vectorMinus R (A.restrict S hv).lab Finset.univ).iCycles 0))
      rw [hca, hcx]
    obtain ⟨r, hr⟩ := hbij.2 y
    have hτ'a := trace_fundCycle (A.restrict S hv).lab I'.τ I'.trace a ha ca hca
    have hτa : I.τ ((HomologicalComplex.homologyMap Ψ 0).hom
        (((vectorMinus R (A.restrict S hv).lab Finset.univ).homologyπ 0).hom ca)) = 1 := by
      have hπ := congrArg (fun m => m.hom ca) (HomologicalComplex.homologyπ_naturality Ψ 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
      rw [hπ]
      refine trace_fundCycle A.lab I.τ I.trace _ (isFundCycle_product A.lab S h a ha z hz) _ ?_
      have hi := congrArg (fun m => m.hom ca) (HomologicalComplex.cyclesMap_i Ψ 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
      rw [hi, hca]
      rfl
    rw [← hr, ← hcacx]
    simp only [map_smul, hτa, hτ'a]
  -- the independence lemma
  have hsub : A.boundary ⊆ (A.restrict S hv).boundary := Set.Subset.rfl
  have hid : coeffInclusion O hsub = 𝟙 (vanishingOpen O A.boundary).diagram := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext rfl
  refine Independence.sameClass_of_map A (A.restrict S hv) h h'' O I I' rfl hsub Φ Ψ ?_ htrace
    ?_ W W'
  · rw [hpush]
    exact DR.homotopic_refl _
  · intro K x
    rw [key K x, hid]
    exact (congrArg (fun m => (m.app (op K)).hom ((zerothMap I'.j K).hom x))
      (HA.alphaToCompactMap_id (vanishingOpen O A.boundary))).symm

/-- **Pardon Lemma 5.2.1, lifted.** -/
theorem proved :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary]
      (_ : VirtualInput A R h O), LiftedSubatlasStatement A R h O := by
  intro R _ X _ _ _ ι _ _ d A h O _ _ S _ hv _ I I' he' W W'
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact sameClass_of_subsingleton W W' rfl
  · exact subatlas_sameClass
      (Independence.PureAugment.orientable_of_over A R h (orientableOver_of_input I))
      S hv I I' he' W W'

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Subatlas

end
