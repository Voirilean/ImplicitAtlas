import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Reduce.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Cech
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Lifting
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic

/-!
Pardon, arXiv:1309.2370v6, Lemma 5.2.1 with diagrams (5.1.2)–(5.1.3): enlarging a finite
covering subatlas does not change the value of the finite formula (5.1.1).

For `S ⊆ T` the formula for `S` is first rewritten inside the finite atlas on `T`.  There the
exterior product with a fundamental cycle of the added obstruction spaces is a morphism of
virtual cochain presheaves.  It commutes with the orientation identifications on `H⁰`, hence
with the comparisons (A.5.1), and it intertwines the pushforwards (4.2.12) with the exterior
product of the obstruction chains, which preserves the traces `[E] ↦ 1`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.RegularMatrixCoefficient
open ImplicitAtlas.Full.HA.CompactCech.PairConnect

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Tensoring with a cycle of degree zero -/

section Tensor

variable {R : Type} [CommRing R]

/-- `x ↦ x ⊗ z` for a cycle `z` of degree zero. -/
def tensorRight (A B : HA.ComplexOf R) (z : B.X 0) (hz : (B.d 0 1).hom z = 0) :
    A ⟶ HA.tensorCx A B where
  f n := ModuleCat.ofHom
    (HA.tensorIn A B n n 0 (add_zero n) ∘ₗ (TensorProduct.mk R (A.X n) (B.X 0)).flip z)
  comm' n m hnm := by
    change n + 1 = m at hnm
    subst hnm
    rw [HA.tensorCx_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change HA.tensorD A B n (HA.tensorIn A B n n 0 (add_zero n) (x ⊗ₜ[R] z)) =
      HA.tensorIn A B (n + 1) (n + 1) 0 (add_zero (n + 1)) (A.d n (n + 1) x ⊗ₜ[R] z)
    rw [HA.tensorD_in]
    have h0 : (B.d 0 (0 + 1)).hom z = 0 := hz
    change _ + HA.shiftSign R n •
      HA.tensorIn A B (n + 1) n (0 + 1) _ (x ⊗ₜ[R] (B.d 0 (0 + 1)).hom z) = _
    rw [h0, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]

theorem tensorRight_f (A B : HA.ComplexOf R) (z : B.X 0) (hz : (B.d 0 1).hom z = 0) (n : ℤ)
    (x : A.X n) :
    (tensorRight A B z hz).f n x = HA.tensorIn A B n n 0 (add_zero n) (x ⊗ₜ[R] z) := rfl

end Tensor

/-! ### The trace on fundamental cycles -/

section Trace

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (L : GA.Labels.{0, 0} ι)

/-- The class of a fundamental cycle is the class of a fundamental class of the twisted
chains. -/
theorem fundCycle_class (I : Finset ι) (y : (vectorMinus R L I).X 0)
    (hy : IsFundCycle L I y) (cy : (vectorMinus R L I).cycles 0)
    (hcy : ((vectorMinus R L I).iCycles 0).hom cy = y) :
    ∃ t : (vectorChains R L I).homology (GA.dimE L I), IsVectorFundamental R L I t ∧
      ((vectorMinus R L I).homologyπ 0).hom cy =
        (((vectorChains R L I).extendHomologyIso (chainIndex (GA.dimE L I : ℤ))
          (hkd L I)).inv).hom t := by
  obtain ⟨c, hc, hf⟩ := hy
  refine ⟨_, hf, ?_⟩
  set K := vectorChains R L I with hK
  set e := chainIndex (GA.dimE L I : ℤ) with he
  have hk : e.f (GA.dimE L I) = 0 := hkd L I
  have h2 : (K.extendCyclesIso e hk).hom.hom cy = c := by
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles (GA.dimE L I)))
    have h1 := congrArg (fun m => m.hom cy)
      (HomologicalComplex.extendCyclesIso_hom_iCycles K e hk)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    refine h1.trans (Eq.trans ?_ hc.symm)
    exact congrArg (K.extendXIso e hk).hom.hom hcy
  have h3 := congrArg (fun m => m.hom cy)
    (HomologicalComplex.homologyπ_extendHomologyIso_hom K e hk)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  have h4 : (K.extendHomologyIso e hk).hom.hom (((vectorMinus R L I).homologyπ 0).hom cy) =
      (K.homologyπ (GA.dimE L I)).hom c :=
    h3.trans (congrArg (K.homologyπ (GA.dimE L I)).hom h2)
  rw [← h4]
  exact (congrArg (fun m => m.hom (((vectorMinus R L I).homologyπ 0).hom cy))
    (K.extendHomologyIso e hk).hom_inv_id).symm

theorem trace_fundCycle [Fintype ι] (τ : (vectorMinus R L Finset.univ).homology 0 →ₗ[R] R)
    (hτ : IsObstructionTrace R L τ) (y : (vectorMinus R L Finset.univ).X 0)
    (hy : IsFundCycle L Finset.univ y) (cy : (vectorMinus R L Finset.univ).cycles 0)
    (hcy : ((vectorMinus R L Finset.univ).iCycles 0).hom cy = y) :
    τ (((vectorMinus R L Finset.univ).homologyπ 0).hom cy) = 1 := by
  obtain ⟨t, ht, e⟩ := fundCycle_class L Finset.univ y hy cy hcy
  rw [e]
  exact hτ t ht

end Trace

/-! ### The comparison is natural for morphisms compatible on `H⁰` -/

section Natural

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem comparison_natural {F F' : HA.KComplex R X} {G : HA.CompactModule R X}
    (u : HA.KArrow F' F) (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G))
    (j' : HA.KArrow (HA.degreeZero F') (HA.CompactCech.moduleKComplex G))
    (hj : HA.KArrow.comp (HA.CompactCech.zeroKMap u) j = j') (q : ℤ)
    (hz : Function.Injective (HA.coefficient (HA.zeroArrow F) q))
    (c : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.CompactCech.compactCechH
      (HA.CompactCech.moduleKComplex G) q)
    (hc : comparisonSquare F (HA.CompactCech.moduleKComplex G) j q c)
    (c' : (F'.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.CompactCech.compactCechH
      (HA.CompactCech.moduleKComplex G) q)
    (hc' : comparisonSquare F' (HA.CompactCech.moduleKComplex G) j' q c')
    (x : (F'.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    c ((HomologicalComplex.homologyMap (u.app ⟨Set.univ, isCompact_univ⟩) q).hom x) = c' x := by
  obtain ⟨w, e1, e2⟩ := hc ((HomologicalComplex.homologyMap
    (u.app ⟨Set.univ, isCompact_univ⟩) q).hom x)
  obtain ⟨w', e1', e2'⟩ := hc' x
  have hw : w = HA.CompactCech.coefficient (HA.CompactCech.zeroKMap u) q w' := by
    apply hz
    refine e1.trans (Eq.symm ((zero_natural u q w').trans ((congrArg _ e1').trans ?_)))
    exact (trunc_natural u q _).trans (congrArg _ (augment_natural u q x))
  refine e2.symm.trans ?_
  rw [hw]
  refine (congrArg (fun f => f w') (HA.CompactCech.coefficient_comp
    (HA.CompactCech.zeroKMap u) j q)).symm.trans ?_
  rw [hj]
  exact e2'

end Natural

/-! ### Enlargement inside a finite atlas -/

section Finite

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)

theorem enlarge_finite (hlo : GA.LocallyOrientable A)
    (e : GA.ChartIdentification A R O) (he : GA.CompatibleIdentification A R O e)
    (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (v w : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
    (u : GA.NormalProductLaws A R)
    (j : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (c : ((virtualRel A R h).obj (fullSupport X)).homology d ≃ₗ[R]
      HA.compactCechH (orientationComplex O A.boundary) d)
    (τ : (vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R)
    (hj : IsRelativeOrientationIdentification A R h O u e j)
    (hcomp : comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) j d c)
    (hτ : IsObstructionTrace R A.lab τ)
    (hw : w = evaluateCycle c (virtualPushClass A R h) τ)
    (u' : GA.NormalProductLaws (A.restrict S g) R)
    (j' : HA.KArrow (HA.degreeZero (virtualRel (A.restrict S g) R
      (unitsAt_restrict A S g R h))) (orientationComplex O A.boundary))
    (c' : ((virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h)).obj
      (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH (orientationComplex O A.boundary) d)
    (τ' : (vectorMinus R (A.restrict S g).lab Finset.univ).homology 0 →ₗ[R] R)
    (hj' : IsRelativeOrientationIdentification (A.restrict S g) R (unitsAt_restrict A S g R h) O
      u' (restrictFrames A S g R O e) j')
    (hcomp' : comparisonSquare (virtualRel (A.restrict S g) R (unitsAt_restrict A S g R h))
      (orientationComplex O A.boundary) j' d c')
    (hτ' : IsObstructionTrace R (A.restrict S g).lab τ')
    (hv : v = evaluateCycle c' (virtualPushClass (A.restrict S g) R (unitsAt_restrict A S g R h))
      τ') : v = w := by
  classical
  let h'' := unitsAt_restrict A S g R h
  obtain ⟨z, hz, hdz⟩ := exists_fundCycle (R := R) A.lab
    (Finset.univ \ GA.upSet S Finset.univ : Finset ι) h
  -- the exterior product with `z`
  let B := vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
  let Φ : HA.KArrow (virtualRel (A.restrict S g) R h'') (virtualRel A R h) :=
    { app := fun K => tensorRight ((virtualRel (A.restrict S g) R h'').obj K) B z hdz ≫
        extendVirtualRel A R h S g h'' K
      naturality := fun K L hKL => by
        have hr := extendVirtualRel_res A R h S g h'' K L hKL
        have ht : (virtualRel (A.restrict S g) R h'').res K L hKL ≫
              tensorRight ((virtualRel (A.restrict S g) R h'').obj L) B z hdz =
            tensorRight ((virtualRel (A.restrict S g) R h'').obj K) B z hdz ≫
              HA.tensorMap ((virtualRel (A.restrict S g) R h'').res K L hKL) (𝟙 B) := by
          apply HomologicalComplex.Hom.ext
          funext n
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          exact (HA.tensorMapAux_in ((virtualRel (A.restrict S g) R h'').res K L hKL) (𝟙 B) n n 0
            (add_zero n) x z).symm
        rw [← Category.assoc, ht, Category.assoc, hr, Category.assoc] }
  have hΦ : ∀ (K : KSet X) (n : ℤ) (x : ((virtualRel (A.restrict S g) R h'').obj K).X n),
      (Φ.app K).f n x = ((extendVirtualRel A R h S g h'' K).f n).hom
        (HA.tensorIn ((virtualRel (A.restrict S g) R h'').obj K) B n n 0 (add_zero n)
          (x ⊗ₜ[R] z)) := fun _ _ _ => rfl
  -- compatibility on `H⁰`
  have hzeroth : HA.KArrow.comp (HA.CompactCech.zeroKMap Φ) j = j' := by
    apply HA.KArrow.ext
    intro K
    have key : ∀ x : (((virtualRel (A.restrict S g) R h'').obj K).homology 0),
        (zerothMap j K).hom ((HomologicalComplex.homologyMap (Φ.app K) 0).hom x) =
          (zerothMap j' K).hom x := by
      intro x
      obtain ⟨x', rfl⟩ := (ModuleCat.epi_iff_surjective
        (((virtualRel (A.restrict S g) R h'').obj K).homologyπ 0)).mp inferInstance x
      obtain ⟨zc, hzc⟩ := exists_cycle0 B z hdz
      obtain ⟨t, ht, hπz⟩ := fundCycle_class A.lab _ z hz zc hzc
      have hπΦ := congrArg (fun m => m.hom x')
        (HomologicalComplex.homologyπ_naturality (Φ.app K) 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπΦ
      rw [hπΦ]
      refine enlargementComparison X ι d A R h O hlo e he S g u u' j j' hj hj' K x' zc
        ((HomologicalComplex.cyclesMap (Φ.app K) 0).hom x') t (hkd _ _) ht hπz ?_
      have hi := congrArg (fun m => m.hom x') (HomologicalComplex.cyclesMap_i (Φ.app K) 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
      rw [hi, hzc]
      exact hΦ K 0 _
    apply HomologicalComplex.from_single_hom_ext
    have e0 : ∀ {F : HA.KComplex R X}
        (k : HA.KArrow (HA.degreeZero F) (orientationComplex O A.boundary)),
        (k.app K).f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ((F.obj K).homology 0)).hom ≫ zerothMap k K ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            ((orientationSections O A.boundary).obj K)).inv := by
      intro F k
      unfold zerothMap
      simp only [Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    have hmap : (((HA.CompactCech.zeroKMap Φ).app K).f 0) =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (((virtualRel (A.restrict S g) R h'').obj K).homology 0)).hom ≫
          HomologicalComplex.homologyMap (Φ.app K) 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (((virtualRel A R h).obj K).homology 0)).inv :=
      HomologicalComplex.single_map_f_self (c := ComplexShape.up ℤ) 0
        (HomologicalComplex.homologyMap (Φ.app K) 0)
    change ((HA.CompactCech.zeroKMap Φ).app K).f 0 ≫ (j.app K).f 0 = (j'.app K).f 0
    have hz' : HomologicalComplex.homologyMap (Φ.app K) 0 ≫ zerothMap j K = zerothMap j' K := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact key
    rw [hmap, e0 j, e0 j', ← hz']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- the comparisons
  have hpure : HA.pureK (virtualRel A R h) :=
    SteenrodAndComparison.VirtualClass.virtualRel_pure A R h O hlo u e he
  have hcmp : HA.comparison (virtualRel A R h) :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R X _ hpure
  have hcn : ∀ x, c ((HomologicalComplex.homologyMap (Φ.app (fullSupport X)) d).hom x) = c' x :=
    fun x => comparison_natural Φ j j' hzeroth d (hcmp d).2.2.1 c hcomp c' hcomp' x
  -- the pushforwards
  let Ψ : vectorMinus R (A.restrict S g).lab Finset.univ ⟶ vectorMinus R A.lab Finset.univ :=
    tensorRight _ B z hdz ≫ vectorProduct R A.lab S
  have hpush : VA.Offset.translateMap d (Φ.app (fullSupport X)) ≫ ImplicitAtlas.Full.VA.virtualPush A R h =
      ImplicitAtlas.Full.VA.virtualPush (A.restrict S g) R h'' ≫ Ψ := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hsq := VirtualCycle.Total.EnlargementPush.square A R S g h h'' n n 0 (add_zero n) x z
    have hs : HA.shiftSign R (d * 0) = 1 := by
      rw [mul_zero]
      rfl
    rw [hs, one_smul] at hsq
    exact hsq
  have hclass : ∀ x, virtualPushClass A R h
        ((HomologicalComplex.homologyMap (Φ.app (fullSupport X)) d).hom x) =
      (HomologicalComplex.homologyMap Ψ 0).hom
        (virtualPushClass (A.restrict S g) R h'' x) := by
    intro x
    have key : (translateHomologyIso ((virtualRel (A.restrict S g) R h'').obj
            (fullSupport X)) d).inv ≫
          HomologicalComplex.homologyMap
            (VA.Offset.translateMap d (Φ.app (fullSupport X))) 0 =
        HomologicalComplex.homologyMap (Φ.app (fullSupport X)) d ≫
          (translateHomologyIso ((virtualRel A R h).obj (fullSupport X)) d).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      apply VirtualCycle.Functional.Shc.translate_natural
    have h2 : HomologicalComplex.homologyMap (Φ.app (fullSupport X)) d ≫
          (translateHomologyIso ((virtualRel A R h).obj (fullSupport X)) d).inv ≫
            HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush A R h) 0 =
        ((translateHomologyIso ((virtualRel (A.restrict S g) R h'').obj
              (fullSupport X)) d).inv ≫
            HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush (A.restrict S g) R h'') 0) ≫
          HomologicalComplex.homologyMap Ψ 0 := by
      rw [← Category.assoc, ← key, Category.assoc, Category.assoc,
        ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hpush]
    exact congrArg (fun m => m.hom x) h2
  -- the traces
  have htrace : ∀ y, τ ((HomologicalComplex.homologyMap Ψ 0).hom y) = τ' y := by
    intro y
    obtain ⟨a, ha, hda⟩ := exists_fundCycle (R := R) (A.restrict S g).lab Finset.univ h''
    obtain ⟨ca, hca⟩ := exists_cycle0 _ a hda
    obtain ⟨cx, hcx, hbij⟩ := fund_class (A.restrict S g).lab Finset.univ h'' a ha
    have hcacx : ca = cx := by
      apply (ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono ((vectorMinus R (A.restrict S g).lab Finset.univ).iCycles 0))
      rw [hca, hcx]
    obtain ⟨r, hr⟩ := hbij.2 y
    have hτ'a := trace_fundCycle (A.restrict S g).lab τ' hτ' a ha ca hca
    have hτa : τ ((HomologicalComplex.homologyMap Ψ 0).hom
        (((vectorMinus R (A.restrict S g).lab Finset.univ).homologyπ 0).hom ca)) = 1 := by
      have hπ := congrArg (fun m => m.hom ca) (HomologicalComplex.homologyπ_naturality Ψ 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hπ
      rw [hπ]
      refine trace_fundCycle A.lab τ hτ _ (isFundCycle_product A.lab S h a ha z hz) _ ?_
      have hi := congrArg (fun m => m.hom ca) (HomologicalComplex.cyclesMap_i Ψ 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
      rw [hi, hca]
      rfl
    rw [← hr, ← hcacx]
    simp only [map_smul, hτa, hτ'a]
  -- conclusion
  apply LinearMap.ext
  intro q
  rw [hv, hw]
  change τ' (virtualPushClass (A.restrict S g) R h'' (c'.symm q)) =
    τ (virtualPushClass A R h (c.symm q))
  have hq : c.symm q = (HomologicalComplex.homologyMap (Φ.app (fullSupport X)) d).hom
      (c'.symm q) := by
    apply c.injective
    rw [c.apply_symm_apply, hcn, c'.apply_symm_apply]
  rw [hq, hclass, htrace]

end Finite

/-! ### Lemma 5.2.1 -/

theorem enlargement :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ e : GA.ChartIdentification A R O, GA.CompatibleIdentification A R O e →
        ∀ (S T : Finset ι) (hS : GA.CoversBy A (↑S : Set ι)) (hT : GA.CoversBy A (↑T : Set ι)),
          S ⊆ T →
          ∀ v w : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R,
            finiteFormula A R h O e S hS v → finiteFormula A R h O e T hT w → v = w := by
  intro X _ _ _ ι _ d A R _ h O hlo e he S T hS hT hST v w hfv hfw
  obtain ⟨hvT, uT, jT, cT, τT, hjT, hcompT, hτT, hwT⟩ := hfw
  obtain ⟨hS', hf'⟩ := enlargementReindex X ι d A R h O hlo e he S T hS hST hvT v hfv
  obtain ⟨hv', u', j', c', τ', hj', hcomp', hτ', hvv⟩ := hf'
  exact enlarge_finite (A.restrict (↑T : Set ι) hvT) R
    (unitsAt_restrict A (↑T : Set ι) hvT R h) O
    (ImplicitAtlas.Full.GA.UniversalIdent.locallyOrientable_restrict hvT hlo)
    (restrictFrames A (↑T : Set ι) hvT R O e)
    (ImplicitAtlas.Full.GA.UniversalIdent.compatible_restrict hvT O e he)
    (↑(S.subtype (fun a => a ∈ (↑T : Set ι))) : Set ↥(↑T : Set ι)) hv' v w
    uT jT cT τT hjT hcompT hτT hwT u' j' c' τ' hj' hcomp' hτ' hvv

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional

end
