import Mathlib
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Aux
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Sheaf
import ImplicitAtlas.Impl.Full.HA.StalkKernel

/-!
Pardon, arXiv:1309.2370v6, proof of Lemma 4.3.2: the local identifications of the degree zero
virtual cochains with the orientation sheaf vanishing on the boundary are continuous, i.e. a
class on a compactum is represented near each point by one section of the sheaf.

Near an interior regular point a slice representative `c` of the class on a compact
neighbourhood is fixed.  The sheaf condition of Def. 4.1.3 gives one relief cycle for the germ
of the value of the class at the point; its cross product with the normal class and the
evaluation of `c` agree at the point, hence at all nearby points of the zero section.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Germs of the sections vanishing on a set -/

theorem around_vanishing_germ {X R : Type} [TopologicalSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) (V : Opens X) (x : X) (hx : x ∈ V)
    (b : (vanishingOpen O B).obj V) :
    (HA.aroundStalkMap (vanishingIncl O B) {x}).hom
        ((HA.openGerm (vanishingOpen O B) V x hx).hom b) =
      (HA.openGerm O.openModule V x hx).hom
        (((vanishingIncl O B).app (op V)).hom b) :=
  ConcreteCategory.congr_hom
    (HA.aroundStalkMap_ι (vanishingIncl O B) {x} (op ⟨V, Set.singleton_subset_iff.mpr hx⟩)) b

theorem around_vanishing_injective {X R : Type} [TopologicalSpace X] [T2Space X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X) (x : X) :
    Function.Injective (HA.aroundStalkMap (vanishingIncl O B) {x}).hom := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨V, hx, b, rfl⟩ := germ_surj (vanishingOpen O B) x v
  rw [around_vanishing_germ] at hv
  obtain ⟨W, hxW, hWV, h0⟩ :=
    (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff (F := O.openModule)
      V x hx _).1 hv
  refine (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff
    (F := vanishingOpen O B) V x hx b).2 ⟨W, hxW, hWV, ?_⟩
  exact Subtype.ext h0

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∀ (I : Finset ι) (θ : ∀ x : X, ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x),
      (∀ (x : X),
          ∀ (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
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
                        (θ x
                          (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                              (chainIndex (VA.chainShift A)) hN).inv.hom
                            ((HomologicalComplex.homologyMap
                              (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v)) →
      ∀ (K : KSet X) (s : ((VA.partialRel A R I I).obj K).homology 0) (x0 : X), x0 ∈ K.1 →
          ∃ (V : Opens X) (_ : x0 ∈ V)
            (a : (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)).obj V),
            ∀ (y : X) (hyK : y ∈ K.1) (hy : y ∈ V),
              θ y ((HA.resH (VA.partialRel A R I I) 0 K ⟨{y}, isCompact_singleton⟩
                  (Set.singleton_subset_iff.2 hyK)).hom s) =
                (HA.openGerm (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) V y hy).hom a := by
  intro X _ _ _ ι _ _ d A R _ hU O hlo u e he I θ hθ K s x0 hx0
  have hcc := (ImplicitAtlas.Full.VA.PartialPurity.purity A I I R hU
    (Finset.Subset.refl I)).1.1.2.2
  obtain ⟨L, hL, hKL, b, hb⟩ := (hcc K 0).1 s
  by_cases hx0' : x0 ∈ VA.outsideFoot A I I ∪ A.boundary
  · have hsub := (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagVanish.proved
      X ι d A R hU O hlo I x0 hx0').1
    have hx0L : ({x0} : Set X) ⊆ interior L.1 := Set.singleton_subset_iff.2 (hL hx0)
    obtain ⟨P, hP⟩ : ∃ P : KSet X, P = ⟨{x0}, isCompact_singleton⟩ := ⟨_, rfl⟩
    have hsubP : Subsingleton (((VA.partialRel A R I I).obj P).homology 0) := by
      rw [hP]
      exact hsub
    have hPL : P.1 ⊆ interior L.1 := by
      rw [hP]
      exact hx0L
    have h0 : (HA.resH (VA.partialRel A R I I) 0 L P (hPL.trans interior_subset)).hom b = 0 :=
      Subsingleton.elim _ _
    obtain ⟨M, hM, hML, hMb⟩ := (hcc P 0).2 L hPL (hPL.trans interior_subset) b h0
    have hx0M : x0 ∈ interior M.1 := by
      apply hM
      rw [hP]
      rfl
    refine ⟨⟨interior M.1, isOpen_interior⟩, hx0M, 0, fun y hyK hy => ?_⟩
    obtain ⟨Y, hY⟩ : ∃ Y : KSet X, Y = ⟨{y}, isCompact_singleton⟩ := ⟨_, rfl⟩
    have h1 : Y.1 ⊆ K.1 := by
      rw [hY]
      exact Set.singleton_subset_iff.2 hyK
    have hYM : Y.1 ⊆ M.1 := by
      rw [hY]
      exact Set.singleton_subset_iff.2 (interior_subset hy)
    have e1 : (HA.resH (VA.partialRel A R I I) 0 K Y h1).hom s =
        (HA.resH (VA.partialRel A R I I) 0 L Y (hYM.trans hML)).hom b := by
      have := resH_resH (VA.partialRel A R I I) 0 L K Y hKL h1 b
      rw [show (HA.resH (VA.partialRel A R I I) 0 L K hKL).hom b = s from hb] at this
      exact this
    have e2 : (HA.resH (VA.partialRel A R I I) 0 L Y (hYM.trans hML)).hom b = 0 := by
      have := resH_resH (VA.partialRel A R I I) 0 L M Y hML hYM b
      rw [show (HA.resH (VA.partialRel A R I I) 0 L M hML).hom b = 0 from hMb, map_zero] at this
      exact this.symm
    have e3 : (HA.resH (VA.partialRel A R I I) 0 K ⟨{y}, isCompact_singleton⟩
        (Set.singleton_subset_iff.2 hyK)).hom s = 0 := by
      subst hY
      exact e1.trans e2
    rw [e3, map_zero, map_zero]
  · -- the interior regular case
    have hreg : x0 ∈ A.regularImage I := by
      by_contra hn
      exact hx0' (Or.inl fun hh => hn hh.1)
    have hxb : x0 ∉ A.boundary := fun hb' => hx0' (Or.inr hb')
    obtain ⟨y0, hy0, hfoot0⟩ := hreg
    obtain ⟨Y0, hY0⟩ : ∃ Y0 : A.Regular I, Y0 = ⟨y0, hy0⟩ := ⟨_, rfl⟩
    have hfootY : GA.Foot A.transitions ∅ I Y0.val (A.base x0) := by
      rw [hY0]
      exact hfoot0
    have hY0bd : Y0.val ∉ A.charts.bd I := fun hb' =>
      hxb ((A.compatible.2.2.2.2.2.2 ∅ I _ _ hfootY).1 hb')
    obtain ⟨B0, hB0c, hB0⟩ := exists_compact_mem_nhds x0
    have hx0B : x0 ∈ interior B0 := mem_interior_iff_mem_nhds.2 hB0
    obtain ⟨N, hNdef⟩ : ∃ N : KSet X, N = ⟨K.1 ∩ B0, K.2.inter_right hB0c.isClosed⟩ := ⟨_, rfl⟩
    have hNK : N.1 ⊆ K.1 := by
      rw [hNdef]
      exact Set.inter_subset_left
    have hmemN : ∀ y, y ∈ K.1 → y ∈ interior B0 → y ∈ N.1 := fun y h1 h2 => by
      rw [hNdef]
      exact ⟨h1, interior_subset h2⟩
    have hx0N : x0 ∈ N.1 := hmemN x0 hx0 hx0B
    -- degrees
    have hsum : GA.dimE A.lab (Finset.univ \ I) + GA.dimE A.lab I = GA.dimE A.lab Finset.univ :=
      Finset.sum_sdiff (Finset.subset_univ I)
    have hdim := (A.regular_dimension I y0 hy0).1
    have hN : (chainIndex (VA.chainShift A)).f
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0 := by
      show VA.chainShift A - ((GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0
      unfold VA.chainShift GA.regDim
      omega
    -- a slice representative on `N`
    have hrepN : ∃ cN : (VA.sliceChains A R I N).homology
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)),
        ((VA.twistedChains A R I I N).extendHomologyIso (chainIndex (VA.chainShift A)) hN).inv.hom
            ((HomologicalComplex.homologyMap (VA.sliceChainMap A R I N)
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom cN) =
          (HA.resH (VA.partialRel A R I I) 0 K N hNK).hom s := by
      have hq := slice_quasiIso_K A R I hU N
      have hqi : IsIso (HomologicalComplex.homologyMap (VA.sliceChainMap A R I N)
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))) := by
        have := hq.quasiIsoAt (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
        rwa [quasiIsoAt_iff_isIso_homologyMap] at this
      have hbij := (ConcreteCategory.isIso_iff_bijective _).1 hqi
      obtain ⟨cN, hcN⟩ := hbij.2
        (((VA.twistedChains A R I I N).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN).hom.hom
          ((HA.resH (VA.partialRel A R I I) 0 K N hNK).hom s))
      refine ⟨cN, ?_⟩
      rw [show (HomologicalComplex.homologyMap (VA.sliceChainMap A R I N)
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom cN = _ from hcN]
      exact ConcreteCategory.congr_hom
        ((VA.twistedChains A R I I N).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN).hom_inv_id _
    obtain ⟨cN, hcN⟩ := hrepN
    -- the values of the class in the orientation sheaf
    obtain ⟨val, hval⟩ : ∃ val : ∀ y : X, y ∈ K.1 → O.fiber y, ∀ y (hy : y ∈ K.1),
        val y hy = (HA.aroundStalkMap
          (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {y}).hom
          (θ y ((HA.resH (VA.partialRel A R I I) 0 K ⟨{y}, isCompact_singleton⟩
            (Set.singleton_subset_iff.2 hy)).hom s)) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : GA.ObsLine A.lab I R → GA.ObsLine A.lab (Finset.univ \ I) R →
        (HA.singularPair R (VA.sliceSupport A I N)ᶜ).homology
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)), ∀ w v, κ w v =
        (HomologicalComplex.homologyMap
          (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I N)
            (VA.obsCross A R u I w v))
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom cN := ⟨_, fun _ _ => rfl⟩
    have star : ∀ (y : X) (hyK : y ∈ K.1) (hyN : y ∈ N.1) (y' : A.Regular I)
        (p : GA.Foot A.transitions ∅ I y'.val (A.base y)) (hy' : y'.val ∉ A.charts.bd I)
        (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
        (HomologicalComplex.homologyMap
          (VA.toPoint (VA.sliceSupport A I N) (y', 0)
            (VA.slice_point_mem A I N y hyN y' p))
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom (κ w v) =
          HA.pointCross R u.leibniz y' (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_not_bd A I y' hy' R)).hom
              (e I y y' p (val y hyK) w) ⊗ₜ[R] v) := by
      intro y hyK hyN y' p hy' w v
      have h1 : ({y} : Set X) ⊆ N.1 := Set.singleton_subset_iff.2 hyN
      have rep := rep_restrict A R I N ⟨{y}, isCompact_singleton⟩ h1 _ hN cN _ hcN
      rw [resH_resH] at rep
      have hh := hθ y y' p hy' hN
        ((HomologicalComplex.homologyMap
          (sliceRestrict A R I N ⟨{y}, isCompact_singleton⟩ h1)
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom cN) w v
      have hp := point_restrict A R I N ⟨{y}, isCompact_singleton⟩ h1
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) (VA.obsCross A R u I w v) (y', 0)
        (VA.slice_point_mem A I N y hyN y' p)
        (VA.slice_point_mem A I ⟨{y}, isCompact_singleton⟩ y rfl y' p) cN
      rw [hκ, hval y hyK]
      refine hp.symm.trans (hh.trans ?_)
      exact congrArg (fun z => HA.pointCross R u.leibniz y' (0 : GA.E A.lab (Finset.univ \ I))
        (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
        ((eqToHom (GA.chartLine_of_not_bd A I y' hy' R)).hom
          (e I y y' p ((HA.aroundStalkMap
            (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {y}).hom (θ y z)) w)
          ⊗ₜ[R] v)) rep
    -- the germ of the value at `x0`
    obtain ⟨V0, hx0V0, a1, ha1⟩ := germ_surj O.openModule x0 (val x0 hx0)
    obtain ⟨V1, hV1⟩ : ∃ V1 : Opens X, (V1 : Set X) =
        (V0 : Set X) ∩ A.boundaryᶜ ∩ A.regularImage I ∩ interior B0 :=
      ⟨⟨_, ((V0.2.inter A.boundary_closed.isOpen_compl).inter (A.regularImage_open I)).inter
        isOpen_interior⟩, rfl⟩
    have hV1V0 : V1 ≤ V0 := fun z hz => by
      have hz' : z ∈ (V1 : Set X) := hz
      rw [hV1] at hz'
      exact hz'.1.1.1
    have hx0V1 : x0 ∈ V1 := by
      show x0 ∈ (V1 : Set X)
      rw [hV1]
      exact ⟨⟨⟨hx0V0, hxb⟩, ⟨y0, hy0, hfoot0⟩⟩, hx0B⟩
    obtain ⟨a2, ha2⟩ : ∃ a2 : O.openModule.obj V1, ∀ (y : X) (hy : y ∈ V1),
        (HA.openGerm O.openModule V1 y hy).hom a2 =
          (HA.openGerm O.openModule V0 y (hV1V0 hy)).hom a1 :=
      ⟨(O.openModule.res V0 V1 hV1V0).hom a1, fun y hy =>
        HA.openGerm_res O.openModule hV1V0 y hy a1⟩
    have hS1 : IsOpen {z : GA.RegularZero A I | z.base ∈ V1} :=
      V1.2.preimage (GA.RegularZero.pr₁ A I).continuous
    have hs1 : GA.IsPulledBackSection O
        (fun z : {z : GA.RegularZero A I | z.base ∈ V1} => z.1.base)
        (fun z => (HA.openGerm O.openModule V1 z.1.base z.2).hom a2) :=
      fun t => ⟨⊤, Set.mem_univ _, V1, fun t' => t'.val.2, a2, fun _ => rfl⟩
    have hsec := (he.1 I _ hS1).1 _ hs1
    obtain ⟨Kr, hY0Kr, hcyc⟩ := hsec ⟨⟨x0, Y0, hfootY⟩, hx0V1⟩
    obtain ⟨fI⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab I R
    obtain ⟨fc⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab (Finset.univ \ I) R
    obtain ⟨cyc, hcyc'⟩ := hcyc (fI.symm 1)
    have hbdc : IsClosed {y : A.Regular I | y.val ∈ A.charts.bd I} :=
      (A.charts.bd_closed I).preimage continuous_subtype_val
    obtain ⟨K', hK'c, hY0K', hK'V⟩ := exists_compact_nhd_in A I Y0
      (interior Kr.1 ∩ {y : A.Regular I | y.val ∈ A.charts.bd I}ᶜ)
      (isOpen_interior.inter hbdc.isOpen_compl) ⟨hY0Kr, hY0bd⟩
    have hK'Kr : K' ⊆ Kr.1 := fun z hz => interior_subset (hK'V hz).1
    have hK'bd : ∀ z ∈ K', z.val ∉ A.charts.bd I := fun z hz => (hK'V hz).2
    obtain ⟨b0, hb0⟩ := pr_surj (R := R) Kr.1ᶜ (GA.regDim A I) cyc.chain
    have hmaps : MapsTo (ContinuousMap.id (A.Regular I)) Kr.1ᶜ K'ᶜ :=
      fun z hz hz' => hz (hK'Kr hz')
    have hprK' : (HA.pairMap R Kr.1ᶜ K'ᶜ (ContinuousMap.id _) hmaps).f (GA.regDim A I)
        cyc.chain = pr R K'ᶜ (GA.regDim A I) b0 := by
      rw [← hb0, ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr, push_id]
    have hrel : Rel R K'ᶜ (GA.regDim A I) b0 := by
      have key : ∀ j, j = GA.regDim A I - 1 →
          (HA.singularPair R K'ᶜ).d (GA.regDim A I) j
            (pr R K'ᶜ (GA.regDim A I) b0) = 0 := by
        intro j hj
        subst hj
        rw [← hprK']
        have comm := ConcreteCategory.congr_hom
          ((HA.pairMap R Kr.1ᶜ K'ᶜ (ContinuousMap.id _) hmaps).comm (GA.regDim A I)
            (GA.regDim A I - 1)) cyc.chain
        refine comm.trans ?_
        obtain ⟨a0, ha0⟩ := pr_surj (R := R) (GA.reliefBdSet A I Kr)ᶜ (GA.regDim A I - 1)
          cyc.bdChain
        have hbdK' : (HA.pairMap R Kr.1ᶜ K'ᶜ (ContinuousMap.id _) hmaps).f (GA.regDim A I - 1)
            ((HA.pairMap R (GA.reliefBdSet A I Kr)ᶜ Kr.1ᶜ (GA.bdSetIncl A I)
              (fun _ hy => hy)).f (GA.regDim A I - 1) cyc.bdChain) = 0 := by
          rw [← ha0, ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr,
            ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr, push_id, pr_eq_zero]
          refine chain_induction R _
            (P := fun a => push R (GA.regDim A I - 1) (GA.bdSetIncl A I) a ∈
              ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R K'ᶜ (GA.regDim A I - 1))
            ?_ ?_ ?_ a0
          · simp only [map_zero]
            exact Submodule.zero_mem _
          · intro x y hx hy
            simp only [map_add]
            exact Submodule.add_mem _ hx hy
          · intro σ r
            simp only [push_single]
            refine Finsupp.single_mem_supported R r ?_
            rintro _ ⟨t, rfl⟩ hz
            exact hK'bd _ hz (σ t).2
        refine (congrArg ((HA.pairMap R Kr.1ᶜ K'ᶜ (ContinuousMap.id _) hmaps).f
          (GA.regDim A I - 1)) cyc.boundary_eq).trans ?_
        rw [map_neg, hbdK', neg_zero]
      refine key _ ?_
      generalize GA.regDim A I = n
      cases n <;> simp
    -- the values of the germ on `K'` are the classes of `b0`
    have hrepr : ∀ (y : X) (hy : y ∈ V1) (y' : A.Regular I)
        (p : GA.Foot A.transitions ∅ I y'.val (A.base y)) (hy' : y' ∈ K'),
        Rel R ({y'}ᶜ : Set (A.Regular I)) (GA.regDim A I) b0 ∧
          (eqToHom (GA.chartLine_of_not_bd A I y' (hK'bd y' hy') R)).hom
              (e I y y' p ((HA.openGerm O.openModule V0 y (hV1V0 hy)).hom a1) (fI.symm 1)) =
            cl R ({y'}ᶜ : Set (A.Regular I)) (GA.regDim A I) b0 := by
      intro y hy y' p hy'
      have h := hcyc' ⟨⟨y, y', p⟩, hy⟩ (hK'Kr hy')
      unfold GA.ReliefCycle.Represents at h
      rw [dif_neg (show y'.val ∉ A.charts.bd I from hK'bd y' hy')] at h
      have hpc : cyc.pointChain y' (hK'Kr hy') = pr R {y'}ᶜ (GA.regDim A I) b0 := by
        unfold GA.ReliefCycle.pointChain
        rw [← hb0, ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr, push_id]
      rw [hpc] at h
      have h' := (isClassOf_pr _ _ _ _).1 h
      dsimp only at h'
      rw [ha2 y hy] at h'
      exact h'
    obtain ⟨β, hβrel, hβ⟩ := exists_rep ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ I)))
      (GA.dimE A.lab (Finset.univ \ I)) (fc.symm 1)
    obtain ⟨Z, hZ⟩ : ∃ Z : Set (VA.SliceSpace A I),
        Z = K' ×ˢ ({0} : Set (GA.E A.lab (Finset.univ \ I))) := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c', c' = sh R (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) rfl b0 β := ⟨_, rfl⟩
    have hrel' : Rel R Zᶜ (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) c' := by
      have hs := rel_sh R u.leibniz K'ᶜ ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ I)))
        (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I)) _ rfl b0 β hrel hβrel
      rw [shuffleSet_compl, ← hZ, ← hc'] at hs
      exact hs
    -- the two classes agree on the zero section near `(Y0, 0)`
    obtain ⟨F, hF⟩ : ∃ F : Set (VA.SliceSpace A I), F = Z ∩ VA.sliceSupport A I N := ⟨_, rfl⟩
    have hm1 : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) (VA.sliceSupport A I N)ᶜ Fᶜ :=
      fun q hq hq' => by
        rw [hF] at hq'
        exact hq hq'.2
    have hm2 : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) Zᶜ Fᶜ := fun q hq hq' => by
      rw [hF] at hq'
      exact hq hq'.1
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = pm (R := R) _ Fᶜ (ContinuousMap.id _) hm1 _ (κ (fI.symm 1) (fc.symm 1)) -
        pm Zᶜ Fᶜ (ContinuousMap.id _) hm2 (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
          (cl R Zᶜ _ c') := ⟨_, rfl⟩
    have hpm : ∀ (y : X) (hyK : y ∈ K.1) (hyN : y ∈ N.1) (hyV : y ∈ V1) (y' : A.Regular I)
        (p : GA.Foot A.transitions ∅ I y'.val (A.base y)) (hy' : y' ∈ K')
        (hF' : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) Fᶜ ({(y', 0)}ᶜ)),
        pm Fᶜ {(y', 0)}ᶜ (ContinuousMap.id _) hF'
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) δ =
          HA.pointCross R u.leibniz y' (0 : GA.E A.lab (Finset.univ \ I))
              (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd A I y' (hK'bd y' hy') R)).hom
                (e I y y' p (val y hyK) (fI.symm 1)) ⊗ₜ[R] fc.symm 1) -
            HA.pointCross R u.leibniz y' (0 : GA.E A.lab (Finset.univ \ I))
              (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
              ((eqToHom (GA.chartLine_of_not_bd A I y' (hK'bd y' hy') R)).hom
                (e I y y' p ((HA.openGerm O.openModule V0 y (hV1V0 hyV)).hom a1) (fI.symm 1))
                  ⊗ₜ[R] fc.symm 1) := by
      intro y hyK hyN hyV y' p hy' hF'
      have hcomp : ∀ (S : Set (VA.SliceSpace A I)) (hS : MapsTo (ContinuousMap.id _) Sᶜ Fᶜ)
          (hS' : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) Sᶜ ({(y', 0)}ᶜ)) (z),
          pm (R := R) Fᶜ {(y', 0)}ᶜ (ContinuousMap.id _) hF'
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
              (pm Sᶜ Fᶜ (ContinuousMap.id _) hS _ z) =
            pm Sᶜ {(y', 0)}ᶜ (ContinuousMap.id _) hS' _ z := by
        intro S hS hS' z
        have e0 : HA.pairMap R Sᶜ Fᶜ (ContinuousMap.id _) hS ≫
            HA.pairMap R Fᶜ {(y', 0)}ᶜ (ContinuousMap.id _) hF' =
            HA.pairMap R Sᶜ {(y', 0)}ᶜ (ContinuousMap.id _) hS' := by
          rw [HA.pairMap_comp]
          exact RelativePartial.pairCongr fun _ => rfl
        have e1 := congrArg (fun f => HomologicalComplex.homologyMap f
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))) e0
        simp only [HomologicalComplex.homologyMap_comp] at e1
        exact ConcreteCategory.congr_hom e1 z
      have hq1 : (y', (0 : GA.E A.lab (Finset.univ \ I))) ∈ VA.sliceSupport A I N :=
        VA.slice_point_mem A I N y hyN y' p
      have hq2 : (y', (0 : GA.E A.lab (Finset.univ \ I))) ∈ Z := by
        rw [hZ]
        exact ⟨hy', rfl⟩
      have hS1' : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) (VA.sliceSupport A I N)ᶜ
          ({(y', 0)}ᶜ) := fun q hq hq' => by
        have e' : q = (y', 0) := hq'
        exact hq (e' ▸ hq1)
      have hS2' : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) Zᶜ ({(y', 0)}ᶜ) :=
        fun q hq hq' => by
          have e' : q = (y', 0) := hq'
          exact hq (e' ▸ hq2)
      rw [hδ, map_sub, hcomp _ hm1 hS1', hcomp _ hm2 hS2']
      congr 1
      · exact star y hyK hyN y' p (hK'bd y' hy') (fI.symm 1) (fc.symm 1)
      · have hr := hrepr y hyV y' p hy'
        have hcl := (pm_cl (R := R) (A := Zᶜ) (B := ({(y', 0)}ᶜ : Set (VA.SliceSpace A I)))
          (ContinuousMap.id _) hS2' (k := GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
          hrel').2
        rw [push_id] at hcl
        refine hcl.trans ?_
        rw [hr.2, hβ, hc']
        exact ((pointCross_cl R u.leibniz y' (0 : GA.E A.lab (Finset.univ \ I)) _ _ b0 β
          hr.1 hβrel).2).symm
    have hfoot_mem : (Y0, (0 : GA.E A.lab (Finset.univ \ I))) ∈ F := by
      rw [hF, hZ]
      exact ⟨⟨interior_subset hY0K', rfl⟩, VA.slice_point_mem A I N x0 hx0N Y0 hfootY⟩
    have hδ0 : ∀ hF' : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) Fᶜ ({(Y0, 0)}ᶜ),
        pm Fᶜ {(Y0, 0)}ᶜ (ContinuousMap.id _) hF'
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) δ = 0 := by
      intro hF'
      rw [hpm x0 hx0 hx0N hx0V1 Y0 hfootY (interior_subset hY0K') hF',
        show (HA.openGerm O.openModule V0 x0 (hV1V0 hx0V1)).hom a1 = val x0 hx0 from ha1,
        sub_self]
    obtain ⟨W, hWo, hW0, hW⟩ := local_vanishing F _ δ (Y0, 0) hfoot_mem hδ0
    -- the neighbourhood of `x0`
    have hopen : IsOpen {z : GA.RegularZero A I | z.base ∈ V1 ∧ z.chart ∈ interior K' ∧
        (z.chart, (0 : GA.E A.lab (Finset.univ \ I))) ∈ W} := by
      refine hS1.inter ((isOpen_interior.preimage (GA.RegularZero.pr₂ A I).continuous).inter
        (hWo.preimage ?_))
      exact Continuous.prod_mk (GA.RegularZero.pr₂ A I).continuous continuous_const
    obtain ⟨V, hV⟩ : ∃ V : Opens X, (V : Set X) = GA.RegularZero.pr₁ A I ''
        {z : GA.RegularZero A I | z.base ∈ V1 ∧ z.chart ∈ interior K' ∧
          (z.chart, (0 : GA.E A.lab (Finset.univ \ I))) ∈ W} :=
      ⟨⟨_, GA.RegularZero.pr₁_isOpenMap A I _ hopen⟩, rfl⟩
    have hx0V : x0 ∈ V := by
      show x0 ∈ (V : Set X)
      rw [hV]
      exact ⟨⟨x0, Y0, hfootY⟩, ⟨hx0V1, hY0K', hW0⟩, rfl⟩
    have hVV1 : V ≤ V1 := fun z hz => by
      have hz' : z ∈ (V : Set X) := hz
      rw [hV] at hz'
      obtain ⟨t, ht, rfl⟩ := hz'
      exact ht.1
    have hVB : ∀ z ∈ V1, z ∉ VA.outsideFoot A I I ∪ A.boundary ∧ z ∈ interior B0 := by
      intro z hz
      have hz' : z ∈ (V1 : Set X) := hz
      rw [hV1] at hz'
      refine ⟨fun hc => ?_, hz'.2⟩
      rcases hc with hc | hc
      · exact hc ⟨hz'.1.2, hz'.1.2⟩
      · exact hz'.1.1.2 hc
    have hmem : (O.openModule.res V1 V hVV1).hom a2 ∈
        VA.vanishingSubmodule O (VA.outsideFoot A I I ∪ A.boundary) V :=
      fun z hz hzB => absurd hzB (hVB z (hVV1 hz)).1
    refine ⟨V, hx0V, ⟨_, hmem⟩, fun y hyK hy => ?_⟩
    have hy' : y ∈ (V : Set X) := hy
    rw [hV] at hy'
    obtain ⟨⟨yb, y', p⟩, ⟨hz1, hz2, hz3⟩, hbase⟩ := hy'
    change yb = y at hbase
    subst hbase
    have hyN : yb ∈ N.1 := hmemN yb hyK (hVB yb hz1).2
    have hy'K : y' ∈ K' := interior_subset hz2
    have hq : (y', (0 : GA.E A.lab (Finset.univ \ I))) ∈ F := by
      rw [hF, hZ]
      exact ⟨⟨hy'K, rfl⟩, VA.slice_point_mem A I N yb hyN y' p⟩
    have hF' : MapsTo (ContinuousMap.id (VA.SliceSpace A I)) Fᶜ ({(y', 0)}ᶜ) :=
      fun q hq' hq'' => by
        have e' : q = (y', 0) := hq''
        exact hq' (e' ▸ hq)
    have h0 := hW _ hz3 hq hF'
    rw [hpm yb hyK hyN hz1 y' p hy'K hF', sub_eq_zero] at h0
    have h1 := (cross_interior ι X d A R I Finset.univ y' (hK'bd y' hy'K)).1 h0
    have h2 := congrArg (fun t => (TensorProduct.rid R _)
      (TensorProduct.map LinearMap.id fc.toLinearMap t)) h1
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul, one_smul] at h2
    have h3 : e I yb y' p (val yb hyK) (fI.symm 1) =
        e I yb y' p ((HA.openGerm O.openModule V0 yb (hV1V0 hz1)).hom a1) (fI.symm 1) := by
      have hinj := (ConcreteCategory.isIso_iff_bijective
        (eqToHom (GA.chartLine_of_not_bd A I y' (hK'bd y' hy'K) R))).1 inferInstance
      exact hinj.1 h2
    have h4 : val yb hyK = (HA.openGerm O.openModule V0 yb (hV1V0 hz1)).hom a1 := by
      apply (e I yb y' p).injective
      refine LinearMap.ext fun w => ?_
      have hw : w = fI w • fI.symm 1 := by
        rw [← map_smul, smul_eq_mul, mul_one, fI.symm_apply_apply]
      rw [hw, map_smul, map_smul, h3]
    apply around_vanishing_injective O (VA.outsideFoot A I I ∪ A.boundary) yb
    rw [← hval yb hyK, h4, around_vanishing_germ]
    change _ = (HA.openGerm O.openModule V yb hy).hom ((O.openModule.res V1 V hVV1).hom a2)
    rw [show (HA.openGerm O.openModule V yb hy).hom ((O.openModule.res V1 V hVV1).hom a2) =
        (HA.openGerm O.openModule V1 yb (hVV1 hy)).hom a2 from
      HA.openGerm_res O.openModule hVV1 yb hy a2]
    exact (ha2 yb (hVV1 hy)).symm

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont
