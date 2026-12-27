import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.Pull
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.Ident
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.Push
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.ConeHomology

/-!
Pardon arXiv:1309.2370v6, Lemma 5.2.4: existence of the class `b = δ a'` in `Ȟ^d(X; o_{X rel ∂})`
with `⟨[X]^vir, b⟩ = (-1)^{d-1} ⟨[∂X]^vir, a⟩`.

The class `a` is represented by a cycle of the relative virtual cochains of the boundary atlas;
read through `bdIso` it is a boundary virtual cycle of `X`, and `b` is the comparison class of its
image under the first arrow of (4.4.1).  The connecting square (4.4.4) gives `b = δ a'`, and the
pushforward to the obstruction spaces commutes with these maps up to the sign `(-1)^{d-1}`.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.VA.BdClassAux

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist
open ImplicitAtlas.Full.HA.CompactCech.BdPull ImplicitAtlas.Full.VA.BdPushAux

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1000000

theorem shiftSign_eq_sg (R : Type) [CommRing R] (n : ℤ) : HA.shiftSign R n = sg R n := by
  rcases Int.even_or_odd n with hn | hn
  · have h : (n : ZMod 2) = 0 := by
      obtain ⟨k, rfl⟩ := hn
      push_cast
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    simp [HA.shiftSign, HA.parityOf, h, sg, Int.negOnePow_even n hn]
  · have h : (n : ZMod 2) ≠ 0 := by
      obtain ⟨k, rfl⟩ := hn
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl]
      simp
    simp [HA.shiftSign, HA.parityOf, h, sg, Int.negOnePow_odd n hn]

/-- A cycle of a complex of modules from an element killed by the differential. -/
theorem exists_cycle {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ)
    (y : K.X n) (hy : (K.d n (n + 1)).hom y = 0) : ∃ z : K.cycles n, (K.iCycles n).hom z = y := by
  let k : ModuleCat.of R R ⟶ K.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X n) y)
  have hk : k ≫ K.d n (n + 1) = 0 := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change (K.d n (n + 1)).hom ((1 : R) • y) = 0
    rw [one_smul, hy]
  refine ⟨(K.liftCycles k (n + 1) (by simp) hk).hom (1 : R), ?_⟩
  have e := congrArg (fun φ => φ.hom (1 : R)) (K.liftCycles_i k (n + 1) (by simp) hk)
  change (K.iCycles n).hom ((K.liftCycles k (n + 1) (by simp) hk).hom (1 : R)) =
    (1 : R) • y at e
  rw [one_smul] at e
  exact e

theorem homologyπ_surj {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :
    Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem iCycles_inj {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :
    Function.Injective (K.iCycles n).hom :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

section Lemmas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (Obd : GA.OrientationSystem ↥A.boundary R)

/-- `bdIso`, read as a family over the preimages. -/
def bdFam (K : KSet X) : (virtualBoundary A R h).obj K ⟶
    (virtualRel (dA A) R h).obj (preK (GA.boundaryInclusion A) K) :=
  (bdIso A R h K).hom

theorem bdFam_nat (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    (virtualBoundary A R h).res K L hKL ≫ bdFam A R h L =
      bdFam A R h K ≫ (virtualRel (dA A) R h).res (preK (GA.boundaryInclusion A) K)
        (preK (GA.boundaryInclusion A) L) (preK_mono (GA.boundaryInclusion A) hKL) :=
  bdIso_res A R h K L hKL

/-- The sections of `i_* o_{∂X}` around `K` as sections of `o_{∂X}` around `K ∩ ∂X`. -/
def secFam (K : KSet X) : (HA.CompactCech.moduleKComplex (boundarySections A R Obd)).obj K ⟶
    (HA.CompactCech.moduleKComplex (HA.alphaToCompact Obd.openModule)).obj
      (preK (GA.boundaryInclusion A) K) :=
  (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
    (aroundPreimage (GA.boundaryInclusion A) Obd.openModule K.1)

theorem secFam_nat (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    (HA.CompactCech.moduleKComplex (boundarySections A R Obd)).res K L hKL ≫ secFam A R Obd L =
      secFam A R Obd K ≫ (HA.CompactCech.moduleKComplex (HA.alphaToCompact Obd.openModule)).res
        (preK (GA.boundaryInclusion A) K) (preK (GA.boundaryInclusion A) L)
        (preK_mono (GA.boundaryInclusion A) hKL) := by
  change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) hKL) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (aroundPreimage (GA.boundaryInclusion A) Obd.openModule L.1) =
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (aroundPreimage (GA.boundaryInclusion A) Obd.openModule K.1) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
        (HA.aroundRes Obd.openModule (Set.preimage_mono hKL))
  rw [← Functor.map_comp, ← Functor.map_comp, aroundPreimage_res]

/-- Pullback of `Ȟ(X; i_* o_{∂X})` to `∂X`. -/
def secPull (q : ℤ) :=
  pull (GA.boundaryInclusion A) (secFam A R Obd) (secFam_nat A R Obd) q

theorem secPull_pushCorresponds (q : ℤ)
    (a' : HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) q)
    (a : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact Obd.openModule)) q)
    (hpc : PushCorresponds (GA.boundaryInclusion A) Obd.openModule q a' a) :
    secPull A R Obd q a' = a := by
  obtain ⟨n, C, η, η', hη, ha1, ha2⟩ := hpc
  have e1 : (HomologicalComplex.cyclesMap (pullChain (GA.boundaryInclusion A) (secFam A R Obd)
      (secFam_nat A R Obd) C) q).hom η = η' := by
    apply iCycles_inj
    refine (hom_eq_apply (HomologicalComplex.cyclesMap_i (pullChain (GA.boundaryInclusion A)
      (secFam A R Obd) (secFam_nat A R Obd) C) q) η).trans ?_
    refine funext fun p => funext fun T => ?_
    exact (hη p T).symm
  have e2 : (HomologicalComplex.homologyMap (pullChain (GA.boundaryInclusion A) (secFam A R Obd)
        (secFam_nat A R Obd) C) q).hom (((HA.compactTotal C _).homologyπ q).hom η) =
      ((HA.compactTotal (pullbackCover (GA.boundaryInclusion A) C) _).homologyπ q).hom η' := by
    refine (hom_eq_apply (HomologicalComplex.homologyπ_naturality
      (pullChain (GA.boundaryInclusion A) (secFam A R Obd) (secFam_nat A R Obd) C) q) η).trans ?_
    exact congrArg ((HA.compactTotal (pullbackCover (GA.boundaryInclusion A) C)
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact Obd.openModule))).homologyπ q).hom e1
  unfold secPull
  refine (congrArg (pull (GA.boundaryInclusion A) (secFam A R Obd) (secFam_nat A R Obd) q)
    ha1).trans ?_
  refine (pull_in (GA.boundaryInclusion A) (secFam A R Obd) (secFam_nat A R Obd) C q _).trans ?_
  exact (congrArg (fun z => (HA.refinementRelations _ q).mkQ
    (HA.CompactCech.coverIn _ q (pullbackCover (GA.boundaryInclusion A) C) z)) e2).trans
    ha2.symm

theorem fromVanishing_injective (q : ℤ) :
    Function.Injective (fromVanishing A R Obd (dA A).boundary q) := by
  have h1 : vanishingIncl Obd (∅ : Set ↥A.boundary) ≫ vanishingRetract Obd = 𝟙 _ := by
    apply NatTrans.ext
    funext U
    rfl
  have k1 : HA.KArrow.comp (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (vanishingIncl Obd (∅ : Set ↥A.boundary))))
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingRetract Obd))) =
      HA.KArrow.id _ := by
    refine HA.KArrow.ext _ _ fun K => ?_
    change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (HA.aroundStalkMap (vanishingIncl Obd (∅ : Set ↥A.boundary)) K.1) ≫
        (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (HA.aroundStalkMap (vanishingRetract Obd) K.1) = 𝟙 _
    have e : HA.aroundStalkMap (vanishingIncl Obd (∅ : Set ↥A.boundary)) K.1 ≫
        HA.aroundStalkMap (vanishingRetract Obd) K.1 = 𝟙 _ := by
      rw [← HA.aroundStalkMap_comp, h1]
      apply Limits.colimit.hom_ext
      intro U
      rw [HA.aroundStalkMap_ι]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    rw [← Functor.map_comp, e]
    exact (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map_id _
  have c : ∀ z, HA.CompactCech.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (vanishingRetract Obd))) q
        (fromVanishing A R Obd (dA A).boundary q z) = z := by
    intro z
    have e := LinearMap.congr_fun (HA.CompactCech.coefficient_comp
      (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (vanishingIncl Obd (∅ : Set ↥A.boundary))))
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingRetract Obd))) q) z
    rw [k1, HA.CompactCech.coefficient_id] at e
    exact e.symm
  intro y z hyz
  rw [← c y, ← c z, hyz]

/-- The comparison of the boundary virtual cochains of `X` pulls back to the comparison of the
boundary atlas. -/
theorem secPull_comparison
    (j : HA.KArrow (HA.degreeZero (virtualRel (dA A) R h))
      (orientationComplex Obd (dA A).boundary))
    (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)))
    (hjbK : ∀ K : KSet X, zerothMap jb K =
      HomologicalComplex.homologyMap (bdIso A R h K).hom 0 ≫ zerothMap j (bdK A K) ≫
        HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1 ≫
        (pre A Obd.openModule K.1).symm.toModuleIso.hom)
    (q : ℤ)
    (hG : Function.Injective (HA.CompactCech.coefficient
      (HA.CompactCech.zeroArrow (virtualRel (dA A) R h)) q))
    (cb : ((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) q)
    (hcb : comparisonSquare (virtualBoundary A R h)
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) jb q cb)
    (c' : ((virtualRel (dA A) R h).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.compactCechH (orientationComplex Obd (dA A).boundary) q)
    (hc' : comparisonSquare (virtualRel (dA A) R h) (orientationComplex Obd (dA A).boundary)
      j q c')
    (t : ((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    secPull A R Obd q (cb t) =
      fromVanishing A R Obd (dA A).boundary q
        (c' ((HomologicalComplex.homologyMap (bdFam A R h ⟨Set.univ, isCompact_univ⟩) q).hom
          t)) := by
  let ρ := HA.alphaToCompactMap (vanishingIncl Obd (dA A).boundary)
  let jG := HA.KArrow.comp j (HA.CompactCech.moduleKArrow ρ)
  have hjθ : ∀ K : KSet X,
      zeroFam (GA.boundaryInclusion A) (bdFam A R h) K ≫
          jG.app (preK (GA.boundaryInclusion A) K) =
        jb.app K ≫ secFam A R Obd K := by
    intro K
    have e1 : HomologicalComplex.homologyMap (bdFam A R h K) 0 ≫
          zerothMap j (preK (GA.boundaryInclusion A) K) ≫
          ρ.app (op (preK (GA.boundaryInclusion A) K)) =
        zerothMap jb K ≫ aroundPreimage (GA.boundaryInclusion A) Obd.openModule K.1 := by
      rw [hjbK K]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change (HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom
          ((zerothMap j (bdK A K)).hom
            ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom t)) =
        (pre A Obd.openModule K.1) ((pre A Obd.openModule K.1).symm
          ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom
            ((zerothMap j (bdK A K)).hom
              ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom t))))
      rw [LinearEquiv.apply_symm_apply]
    rw [HA.CompactCech.PairConnect.app_eq_single jb K]
    change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (HomologicalComplex.homologyMap (bdFam A R h K) 0) ≫
        (j.app (preK (GA.boundaryInclusion A) K) ≫
          (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
            (ρ.app (op (preK (GA.boundaryInclusion A) K)))) =
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (zerothMap jb K) ≫
        (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (aroundPreimage (GA.boundaryInclusion A) Obd.openModule K.1)
    rw [HA.CompactCech.PairConnect.app_eq_single j (preK (GA.boundaryInclusion A) K),
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ e1
  refine pull_square (GA.boundaryInclusion A) (bdFam A R h) (bdFam_nat A R h) (secFam A R Obd)
    (secFam_nat A R Obd) jb jG hjθ q hG t _ _ (hcb t) ?_
  obtain ⟨w0, hw1, hw2⟩ := hc'
    ((HomologicalComplex.homologyMap (bdFam A R h ⟨Set.univ, isCompact_univ⟩) q).hom t)
  refine ⟨w0, hw1, ?_⟩
  exact (LinearMap.congr_fun (HA.CompactCech.coefficient_comp j
    (HA.CompactCech.moduleKArrow ρ) q) w0).trans
    (congrArg (HA.CompactCech.coefficient (HA.CompactCech.moduleKArrow ρ) q) hw2)

/-- The pushforward class of a relative cycle of `X` which is the image of a boundary virtual
cochain `x'`, against that of the corresponding cycle of the boundary atlas. -/
theorem pushClass_boundary
    (x' : HA.flagSum (bdDiagram A R h (fullSupport X)) (d - 1 + 1))
    (rd : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).cycles d)
    (hrd : HEq ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles d).hom rd)
      (HA.flagSumMap (bdDiagramArrow A R h (fullSupport X)) (d - 1 + 1) x'))
    (ζ : ((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).cycles (d - 1))
    (hζx : (((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).iCycles
      (d - 1)).hom ζ = fwd A R h ⟨Set.univ, isCompact_univ⟩ (d - 1) x') :
    virtualPushClass A R h
        ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ d).hom rd) =
      sg R (d - 1) • virtualPushClass (dA A) R h
        ((((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).homologyπ
          (d - 1)).hom ζ) := by
  obtain ⟨wA, hwA1, hwA2⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.translate_rep
      ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩) d rd
  obtain ⟨wB, hwB1, hwB2⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.translate_rep
      ((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)) (d - 1) ζ
  have e1 : d - 1 + 1 = d + 0 := by omega
  have e2 : d - 1 = d - 1 + 0 := by omega
  have hA : (((Offset.translate d ((virtualRel A R h).obj
        ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom wA) =
      sumCast (relDiagram A R h (fullSupport X)) e1
        (HA.flagSumMap (bdDiagramArrow A R h (fullSupport X)) (d - 1 + 1) x') := by
    apply eq_of_heq
    refine hwA1.trans (hrd.trans ?_)
    exact (sumCast_heq (relDiagram A R h (fullSupport X)) e1
      (HA.flagSumMap (bdDiagramArrow A R h (fullSupport X)) (d - 1 + 1) x')).symm
  have hB : (((Offset.translate (d - 1) ((virtualRel (dA A) R h).obj
        (bdK A ⟨Set.univ, isCompact_univ⟩))).iCycles 0).hom wB) =
      sumCast (relDiagram (dA A) R h (bdK A (fullSupport X))) e2
        (fwd A R h (fullSupport X) (d - 1) x') := by
    apply eq_of_heq
    refine hwB1.trans ((heq_of_eq hζx).trans ?_)
    exact (sumCast_heq (relDiagram (dA A) R h (bdK A (fullSupport X))) e2
      (fwd A R h (fullSupport X) (d - 1) x')).symm
  have hpush : (HomologicalComplex.cyclesMap (virtualPush A R h) 0).hom wA =
      sg R (d - 1) • (HomologicalComplex.cyclesMap (virtualPush (dA A) R h) 0).hom wB := by
    apply iCycles_inj
    rw [map_smul]
    refine (hom_eq_apply (HomologicalComplex.cyclesMap_i (virtualPush A R h) 0) wA).trans ?_
    refine Eq.trans ?_ (congrArg (sg R (d - 1) • ·)
      (hom_eq_apply (HomologicalComplex.cyclesMap_i (virtualPush (dA A) R h) 0) wB)).symm
    exact (congrArg ((virtualPush A R h).f 0).hom hA).trans
      ((push_total A R h e1 e2 x').trans
        (congrArg (fun z => sg R (d - 1) • ((virtualPush (dA A) R h).f 0).hom z) hB.symm))
  have eA : virtualPushClass A R h
        ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ d).hom rd) =
      ((vectorMinus R A.lab Finset.univ).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (virtualPush A R h) 0).hom wA) := by
    change (HomologicalComplex.homologyMap (virtualPush A R h) 0).hom
      ((translateHomologyIso ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩) d).inv.hom
        ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ d).hom rd)) = _
    rw [hwA2]
    exact hom_eq_apply (HomologicalComplex.homologyπ_naturality (virtualPush A R h) 0) wA
  have eB : virtualPushClass (dA A) R h
        ((((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).homologyπ
          (d - 1)).hom ζ) =
      ((vectorMinus R A.lab Finset.univ).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (virtualPush (dA A) R h) 0).hom wB) := by
    change (HomologicalComplex.homologyMap (virtualPush (dA A) R h) 0).hom
      ((translateHomologyIso ((virtualRel (dA A) R h).obj
        (bdK A ⟨Set.univ, isCompact_univ⟩)) (d - 1)).inv.hom
        ((((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).homologyπ
          (d - 1)).hom ζ)) = _
    rw [hwB2]
    exact hom_eq_apply (HomologicalComplex.homologyπ_naturality (virtualPush (dA A) R h) 0) wB
  rw [eA, eB, hpush, map_smul]

end Lemmas

theorem main :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
    GA.LocallyOrientable A →
    ∀ (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
      (w : HA.compactCechH
        (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1) →ₗ[R] R),
      IsVFCWith A R h O e v → IsVFCWith (GA.boundaryAtlas A hb) R h Obd eb w →
      ∀ (a : HA.compactCechH
          (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1))
        (a' : HA.compactCechH
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) (d - 1)),
        PushCorresponds (GA.boundaryInclusion A) Obd.openModule (d - 1) a'
          (fromVanishing A R Obd _ (d - 1) a) →
        ∃ b : HA.compactCechH (orientationComplex O A.boundary) (d - 1 + 1),
          CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) (d - 1) a' b ∧
          ∀ b' : HA.compactCechH (orientationComplex O A.boundary) d,
            HEq b b' → v b' = HA.shiftSign R (d - 1) * w a := by
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb hlo v w hv hw a a' hpc
  have u : GA.NormalProductLaws A R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws ι X d A R
  have ucross : GA.NormalProductLaws (dA A) R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
      ι ↥A.boundary (d - 1) (dA A) R
  obtain ⟨jr, hjr⟩ := (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification
    A R h O hlo u e he).1.exists
  obtain ⟨ja, hja⟩ := (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved
    X ι d A R h O hlo u e he).2.exists
  obtain ⟨j, hj⟩ := (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification
    (dA A) R h Obd (dA_locallyOrientable A hlo) ucross eb heb).1.exists
  obtain ⟨jb, hjb, hjbK⟩ := ident A R h O hb Obd e he eb heb hlo u ucross j hj
  obtain ⟨⟨φ⟩, _⟩ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.proved A R h
  obtain ⟨hl, hr⟩ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.proved
    A R h O hb Obd e he eb heb hlo u jr ja hjr hja φ jb hjb
  have hst := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.orientationShortComplex_stalkExact
    A R O hb Obd e he eb heb
  obtain ⟨hsq, hconn⟩ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.proved
    A R h O hb Obd e he eb heb hlo φ jr ja jb hjr.1 hja.1 hjb.1 hst hl hr
  choose cr hcr using fun q => (hsq q).1
  choose ca hca using fun q => (hsq q).2.1
  choose cb hcb using fun q => (hsq q).2.2
  have crelB : HA.comparison (virtualRel (dA A) R h) :=
    (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
      ↥A.boundary ι (d - 1) (dA A) R h (dA_locallyOrientable A hlo)).2.2.2
  obtain ⟨c', hc'⟩ := HA.CompactCech.PairConnect.exists_square
    (G := orientationSections Obd (dA A).boundary) j crelB hj.1 (d - 1)
  obtain ⟨τ, hτ⟩ := ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.exists_trace
    R A.lab h
  -- both functionals are given by the finite formula on the whole atlas
  have hv' : v = evaluateCycle (cr d) (virtualPushClass A R h) τ := by
    obtain ⟨S, hS⟩ := hv.2.1
    obtain ⟨hvS, u', j', c'', τ', hj', hcomp', hτ', hvf⟩ := hv.2.2 S hS
    exact ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.enlarge_finite
      A R h O hlo e he (↑S) hvS v _ u jr (cr d) τ hjr (hcr d) hτ rfl u' j' c'' τ' hj' hcomp' hτ' hvf
  have hw' : w = evaluateCycle c' (virtualPushClass (dA A) R h) τ := by
    obtain ⟨S, hS⟩ := hw.2.1
    obtain ⟨hvS, u', j', c'', τ', hj', hcomp', hτ', hwf⟩ := hw.2.2 S hS
    exact ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.enlarge_finite
      (dA A) R h Obd (dA_locallyOrientable A hlo) eb heb (↑S) hvS w _ ucross j c' τ hj hc' hτ
      rfl u' j' c'' τ' hj' hcomp' hτ' hwf
  -- the boundary virtual cycle of `a`
  obtain ⟨ζ, hζ⟩ := homologyπ_surj ((virtualRel (dA A) R h).obj
    (bdK A ⟨Set.univ, isCompact_univ⟩)) (d - 1) (c'.symm a)
  let x := (HomologicalComplex.cyclesMap
    (bdIso A R h ⟨Set.univ, isCompact_univ⟩).inv (d - 1)).hom ζ
  let x' := (((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles (d - 1)).hom x
  have hcyc : (HomologicalComplex.cyclesMap (bdIso A R h ⟨Set.univ, isCompact_univ⟩).hom
      (d - 1)).hom x = ζ := by
    have e1 : HomologicalComplex.cyclesMap (bdIso A R h ⟨Set.univ, isCompact_univ⟩).inv (d - 1) ≫
        HomologicalComplex.cyclesMap (bdIso A R h ⟨Set.univ, isCompact_univ⟩).hom (d - 1) =
        𝟙 _ := by
      rw [← HomologicalComplex.cyclesMap_comp, Iso.inv_hom_id, HomologicalComplex.cyclesMap_id]
    exact hom_eq_apply e1 ζ
  have hθx : (HomologicalComplex.homologyMap (bdIso A R h ⟨Set.univ, isCompact_univ⟩).hom
      (d - 1)).hom ((((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ
        (d - 1)).hom x) = c'.symm a := by
    refine (hom_eq_apply (HomologicalComplex.homologyπ_naturality
      (bdIso A R h ⟨Set.univ, isCompact_univ⟩).hom (d - 1)) x).trans ?_
    change (((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).homologyπ
      (d - 1)).hom ((HomologicalComplex.cyclesMap
        (bdIso A R h ⟨Set.univ, isCompact_univ⟩).hom (d - 1)).hom x) = _
    rw [hcyc, hζ]
  have hζx : (((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).iCycles
      (d - 1)).hom ζ = fwd A R h ⟨Set.univ, isCompact_univ⟩ (d - 1) x' := by
    rw [← hcyc]
    exact hom_eq_apply (HomologicalComplex.cyclesMap_i
      (bdIso A R h ⟨Set.univ, isCompact_univ⟩).hom (d - 1)) x
  -- its image in the relative virtual cochains of `X`
  let y := (((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩).f (d - 1 + 1)).hom x'
  have hx'd : (((virtualBd A R h).obj ⟨Set.univ, isCompact_univ⟩).d (d - 1 + 1)
      (d - 1 + 1 + 1)).hom x' = 0 := by
    have h0 : (((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).d (d - 1)
        (d - 1 + 1)).hom x' = 0 :=
      hom_eq_apply (HomologicalComplex.iCycles_d
        ((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩) (d - 1) (d - 1 + 1)) x
    have h1 := HA.CompactCech.NormConeSeq.shiftComplex_d_one_apply
      ((virtualBd A R h).obj ⟨Set.univ, isCompact_univ⟩) (d - 1) x'
    exact neg_eq_zero.mp (h1.symm.trans h0)
  have hyd : (((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).d (d - 1 + 1)
      (d - 1 + 1 + 1)).hom y = 0 := by
    have h0 := hom_eq_apply (((virtualBoundaryArrow A R h).app
      ⟨Set.univ, isCompact_univ⟩).comm (d - 1 + 1) (d - 1 + 1 + 1)) x'
    change (((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).d (d - 1 + 1)
        (d - 1 + 1 + 1)).hom y =
      (((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩).f (d - 1 + 1 + 1)).hom
        ((((virtualBd A R h).obj ⟨Set.univ, isCompact_univ⟩).d (d - 1 + 1)
          (d - 1 + 1 + 1)).hom x') at h0
    rw [h0, hx'd, map_zero]
  obtain ⟨r, hr'⟩ := exists_cycle _ (d - 1 + 1) y hyd
  have hcon := (hconn cr ca cb hcr hca hcb (d - 1)).2.2 x x' r HEq.rfl hr'
  -- the class of `x` is `a'`, by pulling back to `∂X`
  have hG : Function.Injective (HA.CompactCech.coefficient
      (HA.CompactCech.zeroArrow (virtualRel (dA A) R h)) (d - 1)) := (crelB (d - 1)).2.2.1
  have hpull := secPull_comparison A R h Obd j jb hjbK (d - 1) hG (cb (d - 1)) (hcb (d - 1))
    c' hc'
  have hinj : Function.Injective (secPull A R Obd (d - 1)) := by
    intro p q hpq
    obtain ⟨s, rfl⟩ := (cb (d - 1)).surjective p
    obtain ⟨t, rfl⟩ := (cb (d - 1)).surjective q
    rw [hpull, hpull] at hpq
    have h1 := c'.injective (fromVanishing_injective A R Obd (d - 1) hpq)
    have h2 : Function.Injective (HomologicalComplex.homologyMap
        (bdFam A R h ⟨Set.univ, isCompact_univ⟩) (d - 1)).hom :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ)
        (d - 1)).mapIso (bdIso A R h ⟨Set.univ, isCompact_univ⟩)).toLinearEquiv.injective
    rw [h2 h1]
  have hcb' : cb (d - 1) ((((virtualBoundary A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ
      (d - 1)).hom x) = a' := by
    apply hinj
    refine (hpull _).trans (Eq.trans ?_
      (secPull_pushCorresponds A R Obd (d - 1) a' _ hpc).symm)
    refine congrArg (fromVanishing A R Obd (dA A).boundary (d - 1)) ?_
    refine Eq.trans (congrArg c' hθx) ?_
    exact c'.apply_symm_apply a
  rw [hcb'] at hcon
  refine ⟨_, hcon, fun b' hb' => ?_⟩
  -- the value of `v` on `b`
  have key : ∀ (m : ℤ) (hm : m = d)
      (rr : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).cycles m)
      (b' : HA.compactCechH (orientationComplex O A.boundary) d),
      HEq (cr m ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ m).hom rr)) b' →
      ∃ rd : ((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).cycles d,
        HEq ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles d).hom rd)
          ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).iCycles m).hom rr) ∧
        b' = cr d ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ d).hom rd) := by
    intro m hm rr b'' hbb
    subst hm
    exact ⟨rr, HEq.rfl, (eq_of_heq hbb).symm⟩
  obtain ⟨rd, hrd, hbd⟩ := key (d - 1 + 1) (by omega) r b' hb'
  have hvpc := pushClass_boundary A R h x' rd (hrd.trans (heq_of_eq hr')) ζ hζx
  have hva : v b' = sg R (d - 1) * w a := by
    have h1 : v b' = τ (virtualPushClass A R h
        ((((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homologyπ d).hom rd)) := by
      rw [hv', hbd]
      simp only [evaluateCycle, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    have h2 : w a = τ (virtualPushClass (dA A) R h
        ((((virtualRel (dA A) R h).obj (bdK A ⟨Set.univ, isCompact_univ⟩)).homologyπ
          (d - 1)).hom ζ)) := by
      rw [hw', hζ]
      rfl
    rw [h1, h2, hvpc, map_smul, smul_eq_mul]
  rw [hva, shiftSign_eq_sg]

end ImplicitAtlas.Full.VA.BdClassAux

set_option maxHeartbeats 3200000 in
alias ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist.proved :=
  ImplicitAtlas.Full.VA.BdClassAux.main

end
