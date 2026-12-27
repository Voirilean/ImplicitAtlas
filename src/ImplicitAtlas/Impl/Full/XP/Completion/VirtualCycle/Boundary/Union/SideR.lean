import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension
import ImplicitAtlas.Impl.Full.GA.Restriction.Union
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Comparison
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonModel
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonComp
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Model
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Atlases

/-!
# Frames of a disjoint union on the second part (Pardon, arXiv:1309.2370v6, Lemma 5.2.3)

The regular locus of a chart of the second atlas is an open subset of the regular locus of the
chart of the union. Relative cycles and local product charts are pushed forward along this
inclusion, as in the shrinking Lemma 5.2.2.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Snd

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι : Type} [DecidableEq ι]
  {d : ℤ} {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab}
  {hP : P.Valid d} {hQ : Q.Valid d} (hU : (P.union Q).Valid d)

/-- The inclusion of the regular locus of the part into that of the union. -/
def g (I : Finset ι) : C((SA hQ).Regular I, (CU hU).Regular I) :=
  ⟨fun y => ⟨Sum.inr y.val, y.property⟩,
    (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩

theorem g_openEmbedding (I : Finset ι) : IsOpenEmbedding (g (hQ := hQ) hU I) := by
  have h1 : IsOpenEmbedding (fun y : (SA hQ).Regular I =>
      (Sum.inr y.val : (CU hU).charts.space I)) :=
    (IsOpenEmbedding.inr).comp ((SA hQ).reg_open I).isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (Subtype.val : (CU hU).Regular I → (CU hU).charts.space I) :=
    ((CU hU).reg_open I).isOpenEmbedding_subtypeVal
  exact (IsOpenEmbedding.of_comp_iff _ h2).mp h1

theorem g_injective (I : Finset ι) : Function.Injective (g (hQ := hQ) hU I) :=
  (g_openEmbedding hU I).injective

theorem g_bd (I : Finset ι) (y : (SA hQ).Regular I) :
    y.val ∈ (SA hQ).charts.bd I ↔ (g hU I y).val ∈ (CU hU).charts.bd I := Iff.rfl

theorem gb_openEmbedding (I : Finset ι) :
    IsOpenEmbedding (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I)) :=
  (g_openEmbedding (hQ := hQ) hU I).restrictPreimage
    {z : (CU hU).Regular I | z.val ∈ (CU hU).charts.bd I}

theorem gb_mapsTo (I : Finset ι) (y : (SA hQ).Regular I)
    (hy : y.val ∈ (SA hQ).charts.bd I) :
    Set.MapsTo (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I))
      ({(⟨y, hy⟩ : BoundaryRegular (SA hQ) I)}ᶜ)
      ({(⟨g hU I y, hy⟩ : BoundaryRegular (CU hU) I)}ᶜ) :=
  fun _ hz h => hz ((gb_openEmbedding hU I).injective h)

theorem g_mapsTo (I : Finset ι) (y : (SA hQ).Regular I) :
    Set.MapsTo (g (hQ := hQ) hU I) ({y}ᶜ) ({g hU I y}ᶜ) :=
  fun _ hz h => hz (g_injective hU I h)

variable (R : Type) [CommRing R]

theorem bijective_eqToHom {L L' : ModuleCat.{0} R} (h : L = L') :
    Function.Bijective (eqToHom h).hom := by
  subst h
  exact Function.bijective_id

theorem chartPush_bijective (I : Finset ι) (y : (SA hQ).Regular I) :
    Function.Bijective (chartPush (SA hQ) (CU hU) R I (g hU I) (g_injective hU I)
      (g_bd hU I) rfl y) := by
  unfold chartPush
  split_ifs with hy
  · simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
    refine (((bijective_eqToHom R _).comp (bijective_eqToHom R _)).comp ?_).comp
      (bijective_eqToHom R _)
    exact HA.Impl.LocalCross.pointMap_bijective (R := R) _ (gb_openEmbedding hU I)
      (⟨y, hy⟩ : BoundaryRegular (SA hQ) I) (⟨g hU I y, hy⟩ : BoundaryRegular (CU hU) I) rfl _
      (gb_mapsTo hU I y hy)
  · simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
    refine (((bijective_eqToHom R _).comp (bijective_eqToHom R _)).comp ?_).comp
      (bijective_eqToHom R _)
    exact HA.Impl.LocalCross.pointMap_bijective (R := R) _ (g_openEmbedding hU I) y (g hU I y)
      rfl _ (g_mapsTo hU I y)

/-- The orientation line of the chart of the part is that of the chart of the union. -/
def kappa (I : Finset ι) (y : (SA hQ).Regular I) :
    chartLine (SA hQ) I y R ≃ₗ[R] chartLine (CU hU) I (g hU I y) R :=
  LinearEquiv.ofBijective _ (chartPush_bijective hU R I y)

variable {R}

theorem eqToHom_cancel {L L' : ModuleCat.{0} R} (h : L = L') (v : L') :
    (eqToHom h).hom ((eqToHom h.symm).hom v) = v := by
  subst h
  rfl

theorem kappa_of_bd (I : Finset ι) (y : (SA hQ).Regular I)
    (hy : y.val ∈ (SA hQ).charts.bd I) (v : chartLine (SA hQ) I y R) :
    kappa hU R I y v = (eqToHom (chartLine_of_bd (CU hU) I (g hU I y) hy R).symm).hom
      (HA.pointMap R (⟨y, hy⟩ : BoundaryRegular (SA hQ) I)
        (⟨g hU I y, hy⟩ : BoundaryRegular (CU hU) I) (regDim (CU hU) I - 1)
        (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I)) (gb_mapsTo hU I y hy)
        ((eqToHom (chartLine_of_bd (SA hQ) I y hy R)).hom v)) := by
  change chartPush (SA hQ) (CU hU) R I (g hU I) (g_injective hU I) (g_bd hU I) rfl y v = _
  unfold chartPush
  rw [dif_pos hy]
  simp only [eqToHom_refl, Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

theorem kappa_of_not_bd (I : Finset ι) (y : (SA hQ).Regular I)
    (hy : y.val ∉ (SA hQ).charts.bd I) (v : chartLine (SA hQ) I y R) :
    kappa hU R I y v = (eqToHom (chartLine_of_not_bd (CU hU) I (g hU I y) hy R).symm).hom
      (HA.pointMap R y (g hU I y) (regDim (CU hU) I) (g hU I) (g_mapsTo hU I y)
        ((eqToHom (chartLine_of_not_bd (SA hQ) I y hy R)).hom v)) := by
  change chartPush (SA hQ) (CU hU) R I (g hU I) (g_injective hU I) (g_bd hU I) rfl y v = _
  unfold chartPush
  rw [dif_neg hy]
  simp only [eqToHom_refl, Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

theorem kappa_transport (I : Finset ι) (y : (SA hQ).Regular I) (γ : Gamma (CU hU).lab I)
    (v : chartLine (SA hQ) I y R) :
    kappa hU R I ((SA hQ).regularAct I γ y)
        (chartTransport (SA hQ) R I y γ v) =
      chartTransport (CU hU) R I (g hU I y) γ (kappa hU R I y v) := by
  by_cases hy : y.val ∈ (SA hQ).charts.bd I
  · have hy' : ((SA hQ).regularAct I γ y).val ∈ (SA hQ).charts.bd I :=
      (regularAct_mem_bd_iff (SA hQ) I y γ).2 hy
    rw [chartTransport_of_bd (SA hQ) R I y hy γ,
      chartTransport_of_bd (CU hU) R I (g hU I y) hy γ]
    simp only [LinearMap.comp_apply]
    rw [kappa_of_bd hU I _ hy', kappa_of_bd hU I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold boundaryTransport
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _))
    rfl
  · have hy' : ((SA hQ).regularAct I γ y).val ∉ (SA hQ).charts.bd I :=
      (regularAct_mem_bd_iff (SA hQ) I y γ).not.2 hy
    rw [chartTransport_of_not_bd (SA hQ) R I y hy γ,
      chartTransport_of_not_bd (CU hU) R I (g hU I y) hy γ]
    simp only [LinearMap.comp_apply]
    rw [kappa_of_not_bd hU I _ hy', kappa_of_not_bd hU I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold interiorTransport
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _ _ _ _))
    rfl

theorem kappa_action (I : Finset ι) (y : (SA hQ).Regular I) (γ : Gamma (CU hU).lab I)
    (h : (SA hQ).charts.act I γ y.val = y.val)
    (h' : (CU hU).charts.act I γ (g (hQ := hQ) hU I y).val = (g hU I y).val)
    (v : chartLine (SA hQ) I y R) :
    kappa hU R I y ((chartLineAction (SA hQ) I y γ h).hom v) =
      (chartLineAction (CU hU) I (g hU I y) γ h').hom (kappa hU R I y v) := by
  by_cases hy : y.val ∈ (SA hQ).charts.bd I
  · have hy' : (g (hQ := hQ) hU I y).val ∈ (CU hU).charts.bd I := hy
    unfold chartLineAction
    rw [dif_pos hy, dif_pos hy']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [kappa_of_bd hU I y hy, kappa_of_bd hU I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold boundaryLineAction
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
      (bdCont_mapsTo (SA hQ) I y hy γ h) (gb_mapsTo hU I y hy) _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
        (gb_mapsTo hU I y hy) (bdCont_mapsTo (CU hU) I (g hU I y) hy' γ h') _))
    rfl
  · have hy' : (g (hQ := hQ) hU I y).val ∉ (CU hU).charts.bd I := hy
    unfold chartLineAction
    rw [dif_neg hy, dif_neg hy']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [kappa_of_not_bd hU I y hy, kappa_of_not_bd hU I y hy, eqToHom_cancel, eqToHom_cancel]
    refine congrArg _ ?_
    unfold interiorLineAction
    refine (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
      (regCont_mapsTo (SA hQ) I y γ h) (g_mapsTo hU I y) _).symm.trans
      (Eq.trans ?_ (HA.Impl.LocalCross.pointMap_comp (R := R) _ _ _ _ _ _
        (g_mapsTo hU I y) (regCont_mapsTo (CU hU) I (g hU I y) γ h') _))
    rfl

/-! ## Footprints -/

theorem foot_incl (I J : Finset ι) (y : Q.charts.space J) (x : Q.charts.space I)
    (p : GA.Foot Q.transitions I J y x) :
    GA.Foot (P.transitions.sum Q.transitions) I J (Sum.inr y) (Sum.inr x) :=
  (GA.foot_sum_inr _ _ y x).2 p

theorem foot_of_incl (I J : Finset ι) (y : Q.charts.space J) (x : Q.charts.space I)
    (p : GA.Foot (P.transitions.sum Q.transitions) I J (Sum.inr y) (Sum.inr x)) :
    GA.Foot Q.transitions I J y x :=
  (GA.foot_sum_inr _ _ y x).1 p

theorem down (I : Finset ι) (x : Y) (y : (SA hQ).Regular I)
    (p : GA.Foot (SA hQ).transitions ∅ I y.val ((SA hQ).base x)) :
    GA.Foot (CU hU).transitions ∅ I (g hU I y).val ((CU hU).base (Sum.inr x)) :=
  foot_incl ∅ I y.val ((SA hQ).base x) p

variable {R : Type} [CommRing R] {I J : Finset ι}

/-- The inclusion of the boundary of the shrunken regular locus. -/
def gbd (I : Finset ι) : C(↥(bdSet (SA hQ) I), ↥(bdSet (CU hU) I)) :=
  ⟨fun y => ⟨g hU I y.1, y.2⟩, ((g hU I).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-! ## Push-forward of relative cycles -/

/-- The image of a compact set of the shrunken regular locus. -/
def imK (K : KSet ((SA hQ).Regular I)) : KSet ((CU hU).Regular I) :=
  ⟨g hU I '' K.1, K.2.image (g hU I).continuous⟩

theorem mapsTo_imK (K : KSet ((SA hQ).Regular I)) :
    Set.MapsTo (g (hQ := hQ) hU I) K.1ᶜ (imK hU K).1ᶜ := by
  rintro y hy ⟨z, hz, e⟩
  exact hy (g_injective hU I e ▸ hz)

theorem mapsTo_imK_bd (K : KSet ((SA hQ).Regular I)) :
    Set.MapsTo (gbd hU I) (reliefBdSet (SA hQ) I K)ᶜ
      (reliefBdSet (CU hU) I (imK hU K))ᶜ := by
  intro y hy h
  obtain ⟨z, hz, e⟩ := h
  have e' : z = y.1 := g_injective hU I e
  exact hy (show y.1 ∈ K.1 from e' ▸ hz)

/-- The push-forward of a relative cycle of the shrunken chart. -/
def pushCycle {K : KSet ((SA hQ).Regular I)} (c : ReliefCycle (SA hQ) I R K) :
    ReliefCycle (CU hU) I R (imK hU K) where
  bdChain := (HA.pairMap R (reliefBdSet (SA hQ) I K)ᶜ (reliefBdSet (CU hU) I (imK hU K))ᶜ
    (gbd hU I) (mapsTo_imK_bd hU K)).f (regDim (CU hU) I - 1) c.bdChain
  chain := (HA.pairMap R K.1ᶜ (imK hU K).1ᶜ (g hU I) (mapsTo_imK hU K)).f (regDim (CU hU) I) c.chain
  bd_closed := by
    refine (chain_map_d _ _ _ _).trans ?_
    exact (congrArg _ c.bd_closed).trans (map_zero _)
  boundary_eq := by
    have sq : HA.pairMap R (reliefBdSet (SA hQ) I K)ᶜ (reliefBdSet (CU hU) I (imK hU K))ᶜ
          (gbd hU I) (mapsTo_imK_bd hU K) ≫
        HA.pairMap R (reliefBdSet (CU hU) I (imK hU K))ᶜ (imK hU K).1ᶜ (bdSetIncl (CU hU) I) (fun _ hy => hy) =
        HA.pairMap R (reliefBdSet (SA hQ) I K)ᶜ K.1ᶜ (bdSetIncl (SA hQ) I)
          (fun _ hy => hy) ≫
        HA.pairMap R K.1ᶜ (imK hU K).1ᶜ (g hU I) (mapsTo_imK hU K) := by
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim (CU hU) I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    refine (chain_map_d _ _ _ _).trans ?_
    refine (congrArg _ c.boundary_eq).trans ?_
    refine (map_neg _ _).trans ?_
    exact congrArg Neg.neg sq'.symm

theorem pointChain_pushCycle {K : KSet ((SA hQ).Regular I)}
    (c : ReliefCycle (SA hQ) I R K) (y : (SA hQ).Regular I) (hy : y ∈ K.1)
    (hy' : g hU I y ∈ (imK hU K).1) :
    (pushCycle hU c).pointChain (g hU I y) hy' =
      (HA.pairMap R ({y}ᶜ : Set ((SA hQ).Regular I)) ({g hU I y}ᶜ : Set ((CU hU).Regular I))
        (g hU I) (g_mapsTo hU I y)).f (regDim (CU hU) I) (c.pointChain y hy) := by
  have sq : HA.pairMap R K.1ᶜ (imK hU K).1ᶜ (g hU I) (mapsTo_imK hU K) ≫
      HA.pairMap R (imK hU K).1ᶜ ({g hU I y}ᶜ : Set ((CU hU).Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton (g hU I y) hy') =
      HA.pairMap R K.1ᶜ ({y}ᶜ : Set ((SA hQ).Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton y hy) ≫
      HA.pairMap R ({y}ᶜ : Set ((SA hQ).Regular I)) ({g hU I y}ᶜ : Set ((CU hU).Regular I))
        (g hU I) (g_mapsTo hU I y) := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom (congrArg (fun f => f.f (regDim (CU hU) I)) sq) c.chain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

theorem pointBdChain_pushCycle {K : KSet ((SA hQ).Regular I)}
    (c : ReliefCycle (SA hQ) I R K) (y : (SA hQ).Regular I)
    (hb : y.val ∈ (SA hQ).charts.bd I) (hy : y ∈ K.1) (hy' : g hU I y ∈ (imK hU K).1) :
    (pushCycle hU c).pointBdChain (g hU I y) hb hy' =
      (HA.pairMap R ({(⟨y, hb⟩ : BoundaryRegular (SA hQ) I)}ᶜ)
        ({(⟨g hU I y, hb⟩ : BoundaryRegular (CU hU) I)}ᶜ)
        (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I)) (gb_mapsTo hU I y hb)).f
        (regDim (CU hU) I - 1) (c.pointBdChain y hb hy) := by
  have sq : HA.pairMap R (reliefBdSet (SA hQ) I K)ᶜ (reliefBdSet (CU hU) I (imK hU K))ᶜ
        (gbd hU I) (mapsTo_imK_bd hU K) ≫
      HA.pairMap R (reliefBdSet (CU hU) I (imK hU K))ᶜ ({(⟨g hU I y, hb⟩ : BoundaryRegular (CU hU) I)}ᶜ)
        (bdSetIdent (CU hU) I) (mapsTo_bd_singleton (g hU I y) hb hy') =
      HA.pairMap R (reliefBdSet (SA hQ) I K)ᶜ
        ({(⟨y, hb⟩ : BoundaryRegular (SA hQ) I)}ᶜ) (bdSetIdent (SA hQ) I)
        (mapsTo_bd_singleton y hb hy) ≫
      HA.pairMap R ({(⟨y, hb⟩ : BoundaryRegular (SA hQ) I)}ᶜ)
        ({(⟨g hU I y, hb⟩ : BoundaryRegular (CU hU) I)}ᶜ)
        (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I)) (gb_mapsTo hU I y hb) := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f (regDim (CU hU) I - 1)) sq) c.bdChain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

theorem represents_pushCycle {K : KSet ((SA hQ).Regular I)}
    (c : ReliefCycle (SA hQ) I R K) (y : (SA hQ).Regular I) (hy : y ∈ K.1)
    (v : chartLine (SA hQ) I y R) (hc : c.Represents y hy v) :
    (pushCycle hU c).Represents (g hU I y) ⟨y, hy, rfl⟩ (kappa hU R I y v) := by
  unfold ReliefCycle.Represents at hc ⊢
  by_cases hb : y.val ∈ (SA hQ).charts.bd I
  · have hb' : (g (hQ := hQ) hU I y).val ∈ (CU hU).charts.bd I := hb
    rw [dif_pos hb] at hc
    rw [dif_pos hb', pointBdChain_pushCycle hU c y hb hy, kappa_of_bd hU I y hb v, eqToHom_cancel]
    exact isClassOf_map R _ _ hc
  · have hb' : (g (hQ := hQ) hU I y).val ∉ (CU hU).charts.bd I := hb
    rw [dif_neg hb] at hc
    rw [dif_neg hb', pointChain_pushCycle hU c y hy, kappa_of_not_bd hU I y hb v, eqToHom_cancel]
    exact isClassOf_map R _ _ hc

/-! ## Excision of relative cycles -/

theorem excise_chains (I : Finset ι) (n : ℕ) (hn0 : n = 0 → IsEmpty ↥(bdSet (CU hU) I))
    (K : KSet ((SA hQ).Regular I))
    (a : singularChain R ↥(bdSet (CU hU) I) (n - 1)) (b : singularChain R ((CU hU).Regular I) n)
    (ha : RelC R (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K.1))ᶜ (n - 1) a)
    (hb : (HA.singularPair R (g hU I '' K.1)ᶜ).d n (n - 1) (pr R (g hU I '' K.1)ᶜ n b) =
      -((HA.pairMap R (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K.1))ᶜ (g hU I '' K.1)ᶜ (bdSetIncl (CU hU) I)
        (fun _ hy => hy)).f (n - 1) (pr R _ (n - 1) a))) :
    ∃ (a' : singularChain R ↥(bdSet (SA hQ) I) (n - 1))
      (b' : singularChain R ((SA hQ).Regular I) n),
      RelC R (reliefBdSet (SA hQ) I K)ᶜ (n - 1) a' ∧
      (HA.singularPair R K.1ᶜ).d n (n - 1) (pr R K.1ᶜ n b') =
        -((HA.pairMap R (reliefBdSet (SA hQ) I K)ᶜ K.1ᶜ (bdSetIncl (SA hQ) I)
          (fun _ hy => hy)).f (n - 1) (pr R _ (n - 1) a')) ∧
      (∀ y ∈ K.1, y.val ∉ (SA hQ).charts.bd I →
        RelC R ({y}ᶜ : Set ((SA hQ).Regular I)) n b' ∧
        RelC R ({g hU I y}ᶜ : Set ((CU hU).Regular I)) n b ∧
        cl R ({g hU I y}ᶜ : Set ((CU hU).Regular I)) n (push R n (g hU I) b') =
          cl R ({g hU I y}ᶜ : Set ((CU hU).Regular I)) n b) ∧
      (∀ x : ↥(bdSet (SA hQ) I), x.1 ∈ K.1 →
        RelC R ({gbd hU I x}ᶜ : Set ↥(bdSet (CU hU) I)) (n - 1) a ∧
        cl R ({gbd hU I x}ᶜ : Set ↥(bdSet (CU hU) I)) (n - 1) (push R (n - 1) (gbd hU I) a') =
          cl R ({gbd hU I x}ᶜ : Set ↥(bdSet (CU hU) I)) (n - 1) a) := by
  have hC : IsCompact (g (hQ := hQ) hU I '' K.1) := K.2.image (g hU I).continuous
  have hT : IsOpen (Set.range (g (hQ := hQ) hU I)) := (g_openEmbedding hU I).isOpen_range
  have hCT : g (hQ := hQ) hU I '' K.1 ⊆ Set.range (g (hQ := hQ) hU I) := Set.image_subset_range _ _
  let h := (embHomeo _ (g_openEmbedding (hQ := hQ) hU I).toIsEmbedding)
  let φ : C(↥(Set.range (g (hQ := hQ) hU I)), (SA hQ).Regular I) :=
    ⟨h.symm, h.symm.continuous⟩
  have hgφ : ∀ t, g hU I (φ t) = t.1 := fun t => congrArg Subtype.val (h.apply_symm_apply t)
  have hgc : (g (hQ := hQ) hU I).comp φ = incl (Set.range (g (hQ := hQ) hU I)) :=
    ContinuousMap.ext hgφ
  have hφC : ∀ t, t.1 ∉ g hU I '' K.1 → φ t ∉ K.1 :=
    fun t ht hc => ht ⟨φ t, hc, hgφ t⟩
  have mφ : Set.MapsTo φ (incl (Set.range (g (hQ := hQ) hU I)) ⁻¹' (g hU I '' K.1)ᶜ) K.1ᶜ :=
    fun t ht => hφC t ht
  cases n with
  | zero =>
    haveI : IsEmpty ↥(bdSet (CU hU) I) := hn0 rfl
    obtain ⟨bT, hbT, hpt⟩ := excision_lift (R := R) _ hT _ hC hCT 0 b (rel_zero _ _)
    refine ⟨0, push R 0 φ bT, rel_zero _ _, ?_, ?_, ?_⟩
    · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp), map_zero]
      erw [map_zero, neg_zero]
      rfl
    · intro y hy _
      obtain ⟨p1, _, p3⟩ := hpt (g hU I y) ⟨y, hy, rfl⟩
      refine ⟨rel_zero _ _, p1, ?_⟩
      rw [← push_comp, hgc]
      exact p3
    · intro x _
      exact (IsEmpty.false (gbd hU I x)).elim
  | succ k =>
    let j := bdSetIncl (CU hU) I
    let jT : C(↥(j ⁻¹' Set.range (g (hQ := hQ) hU I)), ↥(Set.range (g (hQ := hQ) hU I))) :=
      ⟨fun v => ⟨j v.1, v.2⟩,
        Continuous.subtype_mk (j.continuous.comp continuous_subtype_val) _⟩
    have hb' : bd R k b + push R k j a ∈ supp R (g hU I '' K.1)ᶜ k := by
      rw [← pr_eq_zero, map_add]
      have e1 : (HA.singularPair R (g hU I '' K.1)ᶜ).d (k+1) k (pr R (g hU I '' K.1)ᶜ (k+1) b) =
          pr R (g hU I '' K.1)ᶜ k (bd R k b) := proj_d R _ k b
      have e2 : (HA.pairMap R (j ⁻¹' (g hU I '' K.1))ᶜ (g hU I '' K.1)ᶜ j (fun _ hy => hy)).f k
          (pr R _ k a) = pr R (g hU I '' K.1)ᶜ k (push R k j a) := ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ j _ k a
      rw [← e1, ← e2]
      exact add_eq_zero_iff_eq_neg.2 hb
    obtain ⟨aT, bT, haT, hcone, hpint, hpbd⟩ := cone_excision (R := R) j _ hT _ hC hCT jT
      (fun _ => rfl) k a b ha hb'
    let ψ : C(↥(j ⁻¹' Set.range (g (hQ := hQ) hU I)), ↥(bdSet (SA hQ) I)) :=
      ⟨fun t => ⟨φ (jT t), by
        show (g hU I (φ (jT t))).val ∈ (CU hU).charts.bd I
        rw [hgφ]
        exact t.1.2⟩, continuous_induced_rng.2 (φ.continuous.comp jT.continuous)⟩
    have mψ : Set.MapsTo ψ (incl (j ⁻¹' Set.range (g (hQ := hQ) hU I)) ⁻¹' (j ⁻¹' (g hU I '' K.1))ᶜ)
        (reliefBdSet (SA hQ) I K)ᶜ :=
      fun t ht => hφC (jT t) ht
    have hψ : (bdSetIncl (SA hQ) I).comp ψ = φ.comp jT := rfl
    have hψg : (gbd hU I).comp ψ = incl (j ⁻¹' Set.range (g (hQ := hQ) hU I)) :=
      ContinuousMap.ext fun t => Subtype.ext (hgφ (jT t))
    have htot : bd R k (push R (k+1) φ bT) +
        push R k (bdSetIncl (SA hQ) I) (push R k ψ aT) ∈ supp R K.1ᶜ k := by
      rw [push_bd, ← push_comp, hψ, push_comp, ← map_add]
      exact push_supp φ mφ hcone
    have ha' : RelC R (reliefBdSet (SA hQ) I K)ᶜ k (push R k ψ aT) :=
      (pm_cl (R := R) ψ mψ haT).1
    refine ⟨push R k ψ aT, push R (k+1) φ bT, ha', ?_, ?_, ?_⟩
    · have e1 : (HA.singularPair R K.1ᶜ).d (k+1) k (pr R K.1ᶜ (k+1) (push R (k+1) φ bT)) =
          pr R K.1ᶜ k (bd R k (push R (k+1) φ bT)) := proj_d R _ k _
      have e2 : (HA.pairMap R (reliefBdSet (SA hQ) I K)ᶜ K.1ᶜ
          (bdSetIncl (SA hQ) I) (fun _ hy => hy)).f k (pr R _ k (push R k ψ aT)) =
          pr R K.1ᶜ k (push R k (bdSetIncl (SA hQ) I) (push R k ψ aT)) :=
        ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ k _
      refine e1.trans (Eq.trans ?_ (congrArg Neg.neg e2).symm)
      rw [← add_eq_zero_iff_eq_neg, ← map_add, pr_eq_zero]
      exact htot
    · intro y hy hyb
      have hp : g hU I y ∉ Set.range j := by
        rintro ⟨w, hw⟩
        apply hyb
        show (g (hQ := hQ) hU I y).val ∈ (CU hU).charts.bd I
        rw [← hw]
        exact w.2
      obtain ⟨p1, _, p3, _⟩ := hpint (g hU I y) ⟨y, hy, rfl⟩ hp
      refine ⟨?_, p1, ?_⟩
      · rw [rel_succ]
        have h1 : push R k (bdSetIncl (SA hQ) I) (push R k ψ aT) ∈
            supp R ({y}ᶜ : Set ((SA hQ).Regular I)) k := by
          have h0 := push_supp (R := R) (bdSetIncl (SA hQ) I)
            (A := Set.univ) (B := {y}ᶜ) (fun w _ hw => hyb (by
              have e : w.1 = y := hw
              rw [← e]
              exact w.2)) (supp_univ_mem k (push R k ψ aT))
          exact h0
        have h2 : bd R k (push R (k+1) φ bT) +
            push R k (bdSetIncl (SA hQ) I) (push R k ψ aT) ∈
              supp R ({y}ᶜ : Set ((SA hQ).Regular I)) k :=
          ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono
            (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hy)) k htot
        have h3 := sub_mem h2 h1
        rwa [add_sub_cancel_right] at h3
      · rw [← push_comp, hgc]
        exact p3
    · intro x hx
      have hjx : j (gbd hU I x) ∈ g (hQ := hQ) hU I '' K.1 := ⟨x.1, hx, rfl⟩
      obtain ⟨p1, _, p3⟩ := hpbd (gbd hU I x) hjx
      refine ⟨p1, ?_⟩
      erw [← push_comp, hψg]
      exact p3

theorem excise_cycle (K : KSet ((CU hU).Regular I)) (K' : KSet ((SA hQ).Regular I))
    (hKK : g hU I '' K'.1 ⊆ K.1) (c : ReliefCycle (CU hU) I R K) :
    ∃ c' : ReliefCycle (SA hQ) I R K',
      ∀ (y : (SA hQ).Regular I) (hy : y ∈ K'.1)
        (v : chartLine (SA hQ) I y R),
        c.Represents (g hU I y) (hKK ⟨y, hy, rfl⟩) (kappa hU R I y v) → c'.Represents y hy v := by
  obtain ⟨a, ha⟩ := pr_surj (R := R) (reliefBdSet (CU hU) I K)ᶜ (regDim (CU hU) I - 1) c.bdChain
  obtain ⟨b, hb⟩ := pr_surj (R := R) K.1ᶜ (regDim (CU hU) I) c.chain
  have mbd : Set.MapsTo (ContinuousMap.id ↥(bdSet (CU hU) I)) (reliefBdSet (CU hU) I K)ᶜ
      (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K'.1))ᶜ := fun w hw h => hw (hKK h)
  have mch : Set.MapsTo (ContinuousMap.id ((CU hU).Regular I)) K.1ᶜ (g (hQ := hQ) hU I '' K'.1)ᶜ :=
    fun w hw h => hw (hKK h)
  have ha0 : RelC R (reliefBdSet (CU hU) I K)ᶜ (regDim (CU hU) I - 1) a := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [ha]
    exact c.bd_closed
  have ha1 : RelC R (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K'.1))ᶜ (regDim (CU hU) I - 1) a :=
    rel_mono (Set.compl_subset_compl.2 (Set.preimage_mono hKK)) ha0
  have hb1 : (HA.singularPair R (g (hQ := hQ) hU I '' K'.1)ᶜ).d (regDim (CU hU) I) (regDim (CU hU) I - 1)
        (pr R (g hU I '' K'.1)ᶜ (regDim (CU hU) I) b) =
      -((HA.pairMap R (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K'.1))ᶜ (g hU I '' K'.1)ᶜ (bdSetIncl (CU hU) I)
        (fun _ hy => hy)).f (regDim (CU hU) I - 1) (pr R _ (regDim (CU hU) I - 1) a)) := by
    have sq : HA.pairMap R (reliefBdSet (CU hU) I K)ᶜ K.1ᶜ (bdSetIncl (CU hU) I) (fun _ hy => hy) ≫
          HA.pairMap R K.1ᶜ (g hU I '' K'.1)ᶜ (ContinuousMap.id _) mch =
        HA.pairMap R (reliefBdSet (CU hU) I K)ᶜ (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K'.1))ᶜ
          (ContinuousMap.id _) mbd ≫
        HA.pairMap R (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K'.1))ᶜ (g hU I '' K'.1)ᶜ (bdSetIncl (CU hU) I)
          (fun _ hy => hy) := by
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim (CU hU) I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    have eb : (HA.pairMap R K.1ᶜ (g hU I '' K'.1)ᶜ (ContinuousMap.id _) mch).f (regDim (CU hU) I) c.chain =
        pr R (g hU I '' K'.1)ᶜ (regDim (CU hU) I) b := by
      rw [← hb]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b).trans ?_
      rw [push_id]
    have ea : (HA.pairMap R (reliefBdSet (CU hU) I K)ᶜ (bdSetIncl (CU hU) I ⁻¹' (g hU I '' K'.1))ᶜ
          (ContinuousMap.id _) mbd).f (regDim (CU hU) I - 1) c.bdChain =
        pr R _ (regDim (CU hU) I - 1) a := by
      rw [← ha]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ a).trans ?_
      rw [push_id]
    rw [← eb, ← ea]
    refine (chain_map_d _ _ _ _).trans ?_
    refine (congrArg _ c.boundary_eq).trans ?_
    exact (map_neg _ _).trans (congrArg Neg.neg sq')
  have hn0 : regDim (CU hU) I = 0 → IsEmpty ↥(bdSet (CU hU) I) := by
    intro h0
    refine ⟨fun w => ?_⟩
    have h1 := ((CU hU).regular_dimension I w.1.val w.1.property).2 w.2
    unfold regDim at h0
    omega
  obtain ⟨a', b', ha', hb', hint, hbdry⟩ :=
    excise_chains (hQ := hQ) hU I (regDim (CU hU) I) hn0 K' a b ha1 hb1
  refine ⟨⟨pr R _ (regDim (CU hU) I - 1) a', pr R _ (regDim (CU hU) I) b', ha', hb'⟩, ?_⟩
  intro y hy v hc
  unfold ReliefCycle.Represents at hc ⊢
  by_cases hyb : y.val ∈ (SA hQ).charts.bd I
  · have hyb' : (g (hQ := hQ) hU I y).val ∈ (CU hU).charts.bd I := hyb
    rw [dif_pos hyb'] at hc
    rw [dif_pos hyb]
    rw [kappa_of_bd hU I y hyb v, eqToHom_cancel] at hc
    let x : ↥(bdSet (SA hQ) I) := ⟨y, hyb⟩
    obtain ⟨p1, p3⟩ := hbdry x hy
    have mid' : Set.MapsTo (bdSetIdent (SA hQ) I) (reliefBdSet (SA hQ) I K')ᶜ
        ({(⟨y, hyb⟩ : BoundaryRegular (SA hQ) I)}ᶜ) := mapsTo_bd_singleton y hyb hy
    have mid : Set.MapsTo (bdSetIdent (CU hU) I) ({gbd hU I x}ᶜ)
        ({(⟨g hU I y, hyb'⟩ : BoundaryRegular (CU hU) I)}ᶜ) :=
      fun w hw e => hw (Subtype.ext (congrArg (fun u : BoundaryRegular (CU hU) I => u.1) e))
    have e' : (⟨pr R _ (regDim (CU hU) I - 1) a', pr R _ (regDim (CU hU) I) b', ha', hb'⟩ :
          ReliefCycle (SA hQ) I R K').pointBdChain y hyb hy =
        pr R _ (regDim (CU hU) I - 1) (push R (regDim (CU hU) I - 1) (bdSetIdent (SA hQ) I) a') :=
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ a'
    have hrel : RelC R ({(⟨y, hyb⟩ : BoundaryRegular (SA hQ) I)}ᶜ) (regDim (CU hU) I - 1)
        (push R (regDim (CU hU) I - 1) (bdSetIdent (SA hQ) I) a') :=
      (pm_cl (R := R) _ mid' ha').1
    have hcond : (ContinuousMap.comp (bdSetIdent (CU hU) I) (gbd hU I)) =
        (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I)).comp
          (bdSetIdent (SA hQ) I) := rfl
    have e0 : c.pointBdChain (g hU I y) hyb' (hKK ⟨y, hy, rfl⟩) =
        pr R ({(⟨g hU I y, hyb'⟩ : BoundaryRegular (CU hU) I)}ᶜ) (regDim (CU hU) I - 1)
          (push R (regDim (CU hU) I - 1) (bdSetIdent (CU hU) I) a) := by
      unfold ReliefCycle.pointBdChain
      rw [← ha]
      exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ a
    rw [e0] at hc
    have hc2 := (isClassOf_pr (R := R) _ _ _ _).1 hc
    rw [e']
    refine (isClassOf_pr _ _ _ _).2 ⟨hrel, ?_⟩
    have hbij := HA.Impl.LocalCross.pointMap_bijective (R := R) _ (gb_openEmbedding hU I)
      (⟨y, hyb⟩ : BoundaryRegular (SA hQ) I) (⟨g hU I y, hyb⟩ : BoundaryRegular (CU hU) I) rfl
      (regDim (CU hU) I - 1) (gb_mapsTo hU I y hyb)
    refine hbij.1 (hc2.2.trans ?_)
    have h4 := pm_cl (R := R) (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I))
      (gb_mapsTo hU I y hyb) hrel
    refine Eq.trans ?_ h4.2.symm
    have h5 := pm_cl (R := R) (bdSetIdent (CU hU) I) mid p1
    have h6 : RelC R ({gbd hU I x}ᶜ) (regDim (CU hU) I - 1)
        (push R (regDim (CU hU) I - 1) (gbd hU I) a') := by
      have mg : Set.MapsTo (gbd hU I) (reliefBdSet (SA hQ) I K')ᶜ
          ({gbd hU I x}ᶜ) := by
        intro w hw e
        have e1 : w.1 = y := g_injective hU I (congrArg (fun u : ↥(bdSet (CU hU) I) => u.1) e)
        exact hw (show w.1 ∈ K'.1 by rw [e1]; exact hy)
      exact (pm_cl (R := R) _ mg ha').1
    have h7 := pm_cl (R := R) (bdSetIdent (CU hU) I) mid h6
    rw [← push_comp, ← hcond, push_comp, ← h7.2, p3, h5.2]
  · have hyb' : (g (hQ := hQ) hU I y).val ∉ (CU hU).charts.bd I := hyb
    rw [dif_neg hyb'] at hc
    rw [dif_neg hyb]
    rw [kappa_of_not_bd hU I y hyb v, eqToHom_cancel] at hc
    obtain ⟨p0, p1, p3⟩ := hint y hy hyb
    have e' : (⟨pr R _ (regDim (CU hU) I - 1) a', pr R _ (regDim (CU hU) I) b', ha', hb'⟩ :
          ReliefCycle (SA hQ) I R K').pointChain y hy =
        pr R _ (regDim (CU hU) I) b' := by
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b').trans ?_
      rw [push_id]
    have e0 : c.pointChain (g hU I y) (hKK ⟨y, hy, rfl⟩) =
        pr R ({g hU I y}ᶜ : Set ((CU hU).Regular I)) (regDim (CU hU) I) b := by
      unfold ReliefCycle.pointChain
      rw [← hb]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b).trans ?_
      rw [push_id]
    rw [e0] at hc
    have hc2 := (isClassOf_pr (R := R) _ _ _ _).1 hc
    rw [e']
    refine (isClassOf_pr _ _ _ _).2 ⟨p0, ?_⟩
    have hbij := HA.Impl.LocalCross.pointMap_bijective (R := R) _ (g_openEmbedding (hQ := hQ) hU I)
      y (g hU I y) rfl (regDim (CU hU) I) (g_mapsTo hU I y)
    refine hbij.1 (hc2.2.trans ?_)
    have h4 := pm_cl (R := R) (g hU I) (g_mapsTo (hQ := hQ) hU I y) p0
    exact p3.symm.trans h4.2.symm

/-- The push-forward of a normal model of the shrunken atlas. -/
def pushModel (h : I ⊆ J) (y : (SA hQ).Regular I) (z : (SA hQ).Regular J)
    (p : GA.Foot (CU hU).transitions I J (g hU J z).val (g hU I y).val)
    (c : NormalModel (SA hQ) I J y z) : NormalModel (CU hU) I J (g hU I y) (g hU J z) :=
  haveI : Nonempty ((SA hQ).Regular J) := ⟨z⟩
  haveI : Nonempty ((SA hQ).Regular I) := ⟨y⟩
  let eJ := IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hQ := hQ) hU J)
  let eI := IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hQ := hQ) hU I)
  let k : PartialHomeomorph ((CU hU).Regular J) ((CU hU).Regular I × E (CU hU).lab (J \ I)) :=
    eJ.symm.trans (c.chart.trans (eI.prod (PartialHomeomorph.refl (E (CU hU).lab (J \ I)))))
  have hsrc : ∀ w, w ∈ k.source → ∃ z' ∈ c.chart.source, g hU J z' = w := by
    intro w hw
    refine ⟨eJ.symm w, hw.2.1, ?_⟩
    exact eJ.right_inv hw.1
  have hmem : ∀ z' ∈ c.chart.source, g hU J z' ∈ k.source := by
    intro z' hz'
    have e1 : eJ.symm (g hU J z') = z' := eJ.left_inv (Set.mem_univ _)
    refine ⟨eJ.map_source (Set.mem_univ z'), ?_, ?_⟩
    · show eJ.symm (g hU J z') ∈ c.chart.source
      rw [e1]
      exact hz'
    · exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hval : ∀ z' : (SA hQ).Regular J,
      k (g hU J z') = (g hU I (c.chart z').1, (c.chart z').2) := by
    intro z'
    have e1 : eJ.symm (g hU J z') = z' := eJ.left_inv (Set.mem_univ _)
    change (eI (c.chart (eJ.symm (g hU J z'))).1, (c.chart (eJ.symm (g hU J z'))).2) = _
    rw [e1]
    rfl
  { projection := ((CU hU).lifts I J h (g hU J z).val (g hU I y).val p (g hU I y).property).2.1
    chart := k
    atSource := hmem z c.atSource
    atPoint := by
      rw [hval, c.atPoint]
    normal := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      exact c.normal z' hz'
    slice := by
      intro w hw h0
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      exact foot_incl I J z'.val (c.chart z').1.val (c.slice z' hz' h0)
    boundary := by
      intro w hw
      obtain ⟨z', hz', rfl⟩ := hsrc w hw
      rw [hval]
      exact c.boundary z' hz' }

theorem pushModel_apply (h : I ⊆ J) (y : (SA hQ).Regular I)
    (z : (SA hQ).Regular J)
    (p : GA.Foot (CU hU).transitions I J (g hU J z).val (g hU I y).val)
    (c : NormalModel (SA hQ) I J y z) (w : (SA hQ).Regular J) :
    (pushModel hU h y z p c).chart (g hU J w) = (g hU I (c.chart w).1, (c.chart w).2) := by
  haveI : Nonempty ((SA hQ).Regular J) := ⟨z⟩
  haveI : Nonempty ((SA hQ).Regular I) := ⟨y⟩
  have e1 : (IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hQ := hQ) hU J)).symm (g hU J w) =
      w := (IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hQ := hQ) hU J)).left_inv
    (Set.mem_univ _)
  change (IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hQ := hQ) hU I)
      (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hQ := hQ) hU J)).symm
        (g hU J w))).1,
    (c.chart ((IsOpenEmbedding.toPartialHomeomorph _ (g_openEmbedding (hQ := hQ) hU J)).symm
      (g hU J w))).2) = _
  rw [e1]
  rfl

theorem decomposition_natural (uA : NormalProductLaws (CU hU) R)
    (uB : NormalProductLaws (SA hQ) R) (h : I ⊆ J) (y : (SA hQ).Regular I)
    (z : (SA hQ).Regular J)
    (pB : GA.Foot (SA hQ).transitions I J z.val y.val)
    (pA : GA.Foot (CU hU).transitions I J (g hU J z).val (g hU I y).val)
    (c : NormalModel (SA hQ) I J y z) (a : chartLine (SA hQ) I y R)
    (nn : ObsLine (CU hU).lab (J \ I) R) :
    kappa hU R J z ((chartDecomposition (SA hQ) R uB I J h y z pB c).symm (a ⊗ₜ[R] nn)) =
      (chartDecomposition (CU hU) R uA I J h (g hU I y) (g hU J z) pA (pushModel hU h y z pA c)).symm
        (kappa hU R I y a ⊗ₜ[R] nn) := by
  have hbd : z.val ∈ (SA hQ).charts.bd J ↔ y.val ∈ (SA hQ).charts.bd I := by
    have b := c.boundary z c.atSource
    rw [c.atPoint] at b
    exact b
  have hid : ∀ (k : ℕ) (hm : Set.MapsTo (ContinuousMap.id (E (SA hQ).lab (J \ I)))
        {(0 : E (SA hQ).lab (J \ I))}ᶜ {(0 : E (SA hQ).lab (J \ I))}ᶜ)
      (b : HA.pointH R (0 : E (SA hQ).lab (J \ I)) k),
      HA.pointMap R (0 : E (SA hQ).lab (J \ I)) (0 : E (SA hQ).lab (J \ I)) k
        (ContinuousMap.id _) hm b = b :=
    fun k hm b => ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id R
      (0 : E (SA hQ).lab (J \ I)) k (ContinuousMap.id _) (fun _ => rfl) hm b
  by_cases hy : y.val ∈ (SA hQ).charts.bd I
  · have hz : z.val ∈ (SA hQ).charts.bd J := hbd.2 hy
    have hy' : (g (hQ := hQ) hU I y).val ∈ (CU hU).charts.bd I := hy
    have hz' : (g (hQ := hQ) hU J z).val ∈ (CU hU).charts.bd J := hz
    let cA := pushModel hU h y z pA c
    have heB : (⟨z, hz⟩ : BoundaryRegular (SA hQ) J) ∈ (c.edgeAt hz).source :=
      (c.edgeAtSource hz _).2 c.atSource
    have heA : (⟨g hU J z, hz'⟩ : BoundaryRegular (CU hU) J) ∈ (cA.edgeAt hz').source :=
      (cA.edgeAtSource hz' _).2 cA.atSource
    have hqB : (c.edgeAt hz) ⟨z, hz⟩ =
        ((⟨y, hy⟩ : BoundaryRegular (SA hQ) I), (0 : E (CU hU).lab (J \ I))) := by
      have e := (c.edgeAtEq hz _ heB).trans c.atPoint
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext e1) e2
    have hqA : (cA.edgeAt hz') ⟨g hU J z, hz'⟩ =
        ((⟨g hU I y, hy'⟩ : BoundaryRegular (CU hU) I), (0 : E (CU hU).lab (J \ I))) := by
      have e := (cA.edgeAtEq hz' _ heA).trans cA.atPoint
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext e1) e2
    have hedge : ∀ w ∈ (c.edgeAt hz).source,
        boundaryRegularMap (SA hQ) (CU hU) J (g hU J) (g_bd hU J) w ∈ (cA.edgeAt hz').source →
        (cA.edgeAt hz') (boundaryRegularMap (SA hQ) (CU hU) J (g hU J) (g_bd hU J) w) =
          (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I) ((c.edgeAt hz) w).1,
            ((c.edgeAt hz) w).2) := by
      intro w hw hw'
      have e1 := c.edgeAtEq hz w hw
      have e2 := (cA.edgeAtEq hz' _ hw').trans (pushModel_apply hU h y z pA c w.val)
      obtain ⟨e21, e22⟩ := Prod.mk.inj e2
      obtain ⟨e11, e12⟩ := Prod.mk.inj (e1.trans (rfl : c.chart w.val =
        ((c.chart w.val).1, (c.chart w.val).2)))
      refine Prod.ext (Subtype.ext ?_) (e22.trans e12.symm)
      exact e21.trans (congrArg (g hU I) e11.symm)
    have hn : regDim (CU hU) J - 1 = (regDim (CU hU) I - 1) + dimE (CU hU).lab (J \ I) :=
      Impl.BoundaryExact.regDim_split_boundary (CU hU) I J h (g hU I y) hy'
    rw [ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_boundary
        (SA hQ) R uB I J h y z pB c hy hz heB hqB hn,
      ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_boundary (CU hU) R uA I J h
        (g hU I y) (g hU J z) pA cA hy' hz' heA hqA hn]
    rw [kappa_of_bd hU J z hz, eqToHom_cancel]
    refine congrArg _ ?_
    have hsq := ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_cross_square R uA.excision
      uA.leibniz (c.edgeAt hz) (cA.edgeAt hz')
      (boundaryRegularMap (SA hQ) (CU hU) J (g hU J) (g_bd hU J))
      (boundaryRegularMap (SA hQ) (CU hU) I (g hU I) (g_bd hU I)) (ContinuousMap.id _)
      (gb_openEmbedding hU I).injective (fun _ _ e => e) rfl
      (⟨z, hz⟩ : BoundaryRegular (SA hQ) J) heB
      (⟨y, hy⟩ : BoundaryRegular (SA hQ) I) hqB
      (⟨g hU J z, hz'⟩ : BoundaryRegular (CU hU) J) rfl heA (⟨g hU I y, hy'⟩ : BoundaryRegular (CU hU) I) rfl hqA
      (fun w hw hw' => congrArg Prod.snd (hedge w hw hw'))
      (fun w hw hw' _ => congrArg Prod.fst (hedge w hw hw'))
      (regDim (CU hU) J - 1) (regDim (CU hU) I - 1) (dimE (CU hU).lab (J \ I)) hn
      (uB.boundary I J h y z pB c hy) (uA.boundary I J h (g hU I y) (g hU J z) pA cA hy')
      (gb_mapsTo hU J z hz) (gb_mapsTo hU I y hy) (fun _ hx e => hx e)
      ((eqToHom (chartLine_of_bd (SA hQ) I y hy R)).hom a) nn
    refine hsq.trans ?_
    rw [hid, kappa_of_bd hU I y hy, eqToHom_cancel]
  · have hz : z.val ∉ (SA hQ).charts.bd J := fun hz => hy (hbd.1 hz)
    have hy' : (g (hQ := hQ) hU I y).val ∉ (CU hU).charts.bd I := hy
    have hz' : (g (hQ := hQ) hU J z).val ∉ (CU hU).charts.bd J := hz
    let cA := pushModel hU h y z pA c
    have hn : regDim (CU hU) J = regDim (CU hU) I + dimE (CU hU).lab (J \ I) :=
      Impl.BoundaryExact.regDim_split (CU hU) I J h (g hU I y)
    rw [ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_interior
        (SA hQ) R uB I J h y z pB c hy hz hn,
      ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_interior (CU hU) R uA I J h
        (g hU I y) (g hU J z) pA cA hy' hz' hn]
    rw [kappa_of_not_bd hU J z hz, eqToHom_cancel]
    refine congrArg _ ?_
    have hsq := ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_cross_square R uA.excision
      uA.leibniz c.chart cA.chart (g hU J) (g hU I) (ContinuousMap.id _)
      (g_injective (hQ := hQ) hU I) (fun _ _ e => e) rfl z c.atSource y c.atPoint (g hU J z) rfl
      cA.atSource (g hU I y) rfl cA.atPoint
      (fun w _ _ => congrArg Prod.snd (pushModel_apply hU h y z pA c w))
      (fun w _ _ _ => congrArg Prod.fst (pushModel_apply hU h y z pA c w))
      (regDim (CU hU) J) (regDim (CU hU) I) (dimE (CU hU).lab (J \ I)) hn
      (uB.interior I J h y z pB c hy) (uA.interior I J h (g hU I y) (g hU J z) pA cA hy')
      (g_mapsTo hU J z) (g_mapsTo hU I y) (fun _ hx e => hx e)
      ((eqToHom (chartLine_of_not_bd (SA hQ) I y hy R)).hom a) nn
    refine hsq.trans ?_
    rw [hid, kappa_of_not_bd hU I y hy, eqToHom_cancel]

/-! ## The three conditions at the points of the part -/

/-- The inclusion of regular zero sets. -/
def zmap (I : Finset ι) (z : RegularZero (SA hQ) I) : RegularZero (CU hU) I :=
  ⟨Sum.inr z.base, g hU I z.chart, down hU I z.base z.chart z.foot⟩

theorem zmap_injective : Function.Injective (zmap (hQ := hQ) hU I) := by
  intro z w h
  have h1 : z.base = w.base :=
    Sum.inr_injective (congrArg (fun u : RegularZero (CU hU) I => u.base) h)
  have h2 : z.chart = w.chart :=
    g_injective hU I (congrArg (fun u : RegularZero (CU hU) I => u.chart) h)
  cases z
  cases w
  cases h1
  cases h2
  rfl

theorem zmap_continuous : Continuous (zmap (hQ := hQ) hU I) := by
  apply continuous_induced_rng.2
  have h := RegularZero.continuous_toProd (SA hQ) I
  exact (continuous_inr.comp (continuous_fst.comp h)).prod_mk
    ((g hU I).continuous.comp (continuous_snd.comp h))

theorem zmap_isOpenMap : IsOpenMap (zmap (hQ := hQ) hU I) := by
  intro U hUo
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hUo
  have hm : IsOpenMap (Prod.map (Sum.inr : Y → X ⊕ Y) (g (hQ := hQ) hU I)) :=
    (IsOpenEmbedding.inr).isOpenMap.prodMap (g_openEmbedding (hQ := hQ) hU I).isOpenMap
  have key : zmap (hQ := hQ) hU I '' ((fun z : RegularZero (SA hQ) I =>
        (z.base, z.chart)) ⁻¹' V) =
      (fun z : RegularZero (CU hU) I => (z.base, z.chart)) ⁻¹'
        (Prod.map (Sum.inr : Y → X ⊕ Y) (g (hQ := hQ) hU I) '' V) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, rfl⟩
    · rintro ⟨⟨x, c⟩, hxc, e⟩
      obtain ⟨b, c', f⟩ := z
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      dsimp only [Prod.map] at e1 e2
      subst e1
      subst e2
      exact ⟨⟨x, c, foot_of_incl ∅ I c.val ((SA hQ).base x) f⟩, hxc, rfl⟩
  rw [key]
  exact (hm V hV).preimage (RegularZero.continuous_toProd (CU hU) I)

/-- A regular zero of the union over the part comes from the part. -/
theorem exists_zmap (z : RegularZero (CU hU) I)
    (hz : z.base ∈ Set.range (Sum.inr : Y → X ⊕ Y)) :
    ∃ u : RegularZero (SA hQ) I, zmap hU I u = z := by
  obtain ⟨b, c, f⟩ := z
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨c, hc⟩ := c
  have h : c ∈ Set.range (Sum.inr : Q.charts.space I → P.charts.space I ⊕ Q.charts.space I) := by
    rcases c with c | c
    · first
        | exact ⟨c, rfl⟩
        | exact absurd f (GA.not_foot_sum_inl_inr _ _ _ _)
    · first
        | exact ⟨c, rfl⟩
        | exact absurd f (GA.not_foot_sum_inl_inr _ _ _ _)
  obtain ⟨c0, rfl⟩ := h
  exact ⟨⟨x, ⟨c0, hc⟩, foot_of_incl ∅ I c0 ((SA hQ).base x) f⟩, rfl⟩

/-- A regular zero of the union whose chart point comes from the part lies over the part. -/
theorem exists_zmap_of_chart (z : RegularZero (CU hU) I)
    (hz : z.chart ∈ Set.range (g (hQ := hQ) hU I)) :
    ∃ u : RegularZero (SA hQ) I, zmap hU I u = z := by
  obtain ⟨b, c, f⟩ := z
  obtain ⟨c0, rfl⟩ := hz
  have h : b ∈ Set.range (Sum.inr : Y → X ⊕ Y) := by
    rcases b with b | b
    · first
        | exact ⟨b, rfl⟩
        | exact absurd f (GA.not_foot_sum_inr_inl _ _ _ _)
    · first
        | exact ⟨b, rfl⟩
        | exact absurd f (GA.not_foot_sum_inr_inl _ _ _ _)
  obtain ⟨x, rfl⟩ := h
  exact ⟨⟨x, c0, foot_of_incl ∅ I c0.val ((SA hQ).base x) f⟩, rfl⟩

theorem exists_g (x : Y) (y : (CU hU).Regular I)
    (p : GA.Foot (CU hU).transitions ∅ I y.val ((CU hU).base (Sum.inr x))) :
    ∃ y0 : (SA hQ).Regular I, g hU I y0 = y := by
  obtain ⟨u, hu⟩ := exists_zmap (hQ := hQ) hU ⟨Sum.inr x, y, p⟩ ⟨x, rfl⟩
  exact ⟨u.chart, congrArg (fun v : RegularZero (CU hU) I => v.chart) hu⟩

theorem exists_g_of_foot (y : (SA hQ).Regular I) (z : (CU hU).Regular J)
    (p : GA.Foot (CU hU).transitions I J z.val (g hU I y).val) :
    ∃ z0 : (SA hQ).Regular J, g hU J z0 = z := by
  obtain ⟨z, hz⟩ := z
  have h : z ∈ Set.range (Sum.inr : Q.charts.space J → P.charts.space J ⊕ Q.charts.space J) := by
    rcases z with z | z
    · first
        | exact ⟨z, rfl⟩
        | exact absurd p (GA.not_foot_sum_inl_inr _ _ _ _)
    · first
        | exact ⟨z, rfl⟩
        | exact absurd p (GA.not_foot_sum_inl_inr _ _ _ _)
  obtain ⟨z0, rfl⟩ := h
  exact ⟨⟨z0, hz⟩, rfl⟩

section Conditions

variable {O : OrientationSystem X R} {O' : OrientationSystem Y R}
  (e : ChartIdentification (SA hQ) R O')
  (eU : ChartIdentification (CU hU) R (unionSystem O O'))
  (hL : ∀ (I : Finset ι) (x : Y) (y : (SA hQ).Regular I)
    (p : GA.Foot (SA hQ).transitions ∅ I y.val ((SA hQ).base x))
    (p' : GA.Foot (CU hU).transitions ∅ I (g hU I y).val ((CU hU).base (Sum.inr x)))
    (s : (unionSystem O O').fiber (Sum.inr x)) (w : ObsLine lab I R),
    eU I (Sum.inr x) (g hU I y) p' s w = kappa hU R I y (e I x y p (fiberSnd O O' x s) w))

include hL

theorem equivariantTransport_part (he : EquivariantIdentification (SA hQ) R O' e)
    (I : Finset ι) (x : Y) (y : (CU hU).Regular I)
    (p : GA.Foot (CU hU).transitions ∅ I y.val ((CU hU).base (Sum.inr x)))
    (γ : Gamma lab I)
    (p' : GA.Foot (CU hU).transitions ∅ I ((CU hU).regularAct I γ y).val
      ((CU hU).base (Sum.inr x)))
    (v : (unionSystem O O').fiber (Sum.inr x)) (w : ObsLine lab I R) :
    eU I (Sum.inr x) ((CU hU).regularAct I γ y) p' v ((obsLineAction lab I γ).hom w) =
      chartTransport (CU hU) R I y γ (eU I (Sum.inr x) y p v w) := by
  obtain ⟨y0, rfl⟩ := exists_g (hQ := hQ) hU x y p
  have p0 : GA.Foot (SA hQ).transitions ∅ I y0.val ((SA hQ).base x) :=
    foot_of_incl ∅ I y0.val ((SA hQ).base x) p
  have p1 : GA.Foot (SA hQ).transitions ∅ I ((SA hQ).regularAct I γ y0).val
      ((SA hQ).base x) :=
    foot_of_incl ∅ I ((SA hQ).regularAct I γ y0).val ((SA hQ).base x) p'
  refine (hL I x ((SA hQ).regularAct I γ y0) p1 p' v _).trans ?_
  refine Eq.trans ?_ (congrArg _ (hL I x y0 p0 p v w).symm)
  refine Eq.trans ?_ (kappa_transport hU I y0 γ _)
  exact congrArg _ (he.1 I x y0 p0 γ p1 (fiberSnd O O' x v) w)

theorem equivariantStabilizer_part (he : EquivariantIdentification (SA hQ) R O' e)
    (I : Finset ι) (x : Y) (y : (CU hU).Regular I)
    (p : GA.Foot (CU hU).transitions ∅ I y.val ((CU hU).base (Sum.inr x)))
    (γ : Gamma lab I) (h : (CU hU).charts.act I γ y.val = y.val)
    (v : (unionSystem O O').fiber (Sum.inr x)) (w : ObsLine lab I R) :
    eU I (Sum.inr x) y p v ((obsLineAction lab I γ).hom w) =
      (chartLineAction (R := R) (CU hU) I y γ h).hom (eU I (Sum.inr x) y p v w) := by
  obtain ⟨y0, rfl⟩ := exists_g (hQ := hQ) hU x y p
  have p0 : GA.Foot (SA hQ).transitions ∅ I y0.val ((SA hQ).base x) :=
    foot_of_incl ∅ I y0.val ((SA hQ).base x) p
  have h0 : (SA hQ).charts.act I γ y0.val = y0.val := Sum.inr_injective h
  refine (hL I x y0 p0 p v _).trans ?_
  refine Eq.trans ?_ (congrArg _ (hL I x y0 p0 p v w).symm)
  refine Eq.trans ?_ (kappa_action hU I y0 γ h0 h _)
  exact congrArg _ (he.2 I x y0 p0 γ h0 (fiberSnd O O' x v) w)

theorem sheaf_forward_part (he : SheafIdentification (SA hQ) R O' e) (I : Finset ι)
    (S : Set (RegularZero (CU hU) I)) (hS : IsOpen S)
    (s : ∀ z : S, (unionSystem O O').fiber z.1.base)
    (hs : IsPulledBackSection (unionSystem O O') (fun z : S => z.1.base) s)
    (z0 : S) (hz0 : z0.1.base ∈ Set.range (Sum.inr : Y → X ⊕ Y)) :
    ∃ K : KSet ((CU hU).Regular I), z0.1.chart ∈ interior K.1 ∧
      ∀ w : ObsLine lab I R, ∃ c : ReliefCycle (CU hU) I R K,
        ∀ (z : S) (hz : z.1.chart ∈ K.1),
          c.Represents z.1.chart hz (eU I z.1.base z.1.chart z.1.foot (s z) w) := by
  let S1 : Set (RegularZero (SA hQ) I) := zmap hU I ⁻¹' S
  have hS1 : IsOpen S1 := hS.preimage (zmap_continuous hU)
  let φ : C(S1, S) := ⟨fun z => ⟨zmap hU I z.1, z.2⟩,
    ((zmap_continuous hU).comp continuous_subtype_val).subtype_mk _⟩
  let s1 : ∀ z : S1, (O').fiber z.1.base := fun z => fiberSnd O O' z.1.base (s (φ z))
  have hs1 : IsPulledBackSection O' (fun z : S1 => z.1.base) s1 := by
    intro t
    obtain ⟨W, ht, V, hV, a, ha⟩ := hs (φ t)
    refine ⟨W.comap φ, ht, pre inr V, fun t' => hV ⟨φ t'.1, t'.2⟩,
      (a : O.openModule.obj (pre inl V) × O'.openModule.obj (pre inr V)).2, fun t' => ?_⟩
    refine (congrArg (fiberSnd O O' t'.1.1.base) (ha ⟨φ t'.1, t'.2⟩)).trans ?_
    exact fiberSnd_openGerm O O' t'.1.1.base V (hV ⟨φ t'.1, t'.2⟩) a
  have hreg := (he I S1 hS1).1 s1 hs1
  obtain ⟨u0, hu0⟩ := exists_zmap (hQ := hQ) hU z0.1 hz0
  have hu0S : u0 ∈ S1 := by
    show zmap hU I u0 ∈ S
    rw [hu0]
    exact z0.2
  obtain ⟨K, hK, H⟩ := hreg ⟨u0, hu0S⟩
  have hc0 : z0.1.chart = g hU I u0.chart :=
    (congrArg (fun v : RegularZero (CU hU) I => v.chart) hu0).symm
  have hmemK : z0.1.chart ∈ interior (imK hU K).1 := by
    rw [hc0]
    exact interior_maximal (Set.image_subset _ interior_subset)
      ((g_openEmbedding (hQ := hQ) hU I).isOpenMap _ isOpen_interior) ⟨_, hK, rfl⟩
  refine ⟨imK hU K, hmemK, fun w => ?_⟩
  obtain ⟨c, hc⟩ := H w
  refine ⟨pushCycle hU c, fun z hz => ?_⟩
  obtain ⟨u, hu⟩ := exists_zmap_of_chart (hQ := hQ) hU z.1
    (by
      obtain ⟨y, _, ey⟩ := hz
      exact ⟨y, ey⟩)
  obtain ⟨z, hzS⟩ := z
  subst hu
  have hy : u.chart ∈ K.1 := by
    obtain ⟨y, hy, ey⟩ := hz
    have : y = u.chart := g_injective hU I ey
    exact this ▸ hy
  have h3 := represents_pushCycle hU c u.chart hy _ (hc ⟨u, hzS⟩ hy)
  have h4 := hL I u.base u.chart u.foot (zmap hU I u).foot (s ⟨zmap hU I u, hzS⟩) w
  exact h4.symm ▸ h3

theorem sheaf_backward_part (he : SheafIdentification (SA hQ) R O' e) (I : Finset ι)
    (S : Set (RegularZero (CU hU) I)) (hS : IsOpen S)
    (t : ∀ z : S, ObsLine lab I R →ₗ[R] chartLine (CU hU) I z.1.chart R)
    (ht : IsRegularSection (CU hU) I R S t)
    (z0 : S) (hz0 : z0.1.base ∈ Set.range (Sum.inr : Y → X ⊕ Y)) :
    ∃ (W : Opens S) (_ : z0 ∈ W) (V : Opens (X ⊕ Y)) (h : ∀ t' : W, t'.val.1.base ∈ V)
      (a : (unionSystem O O').openModule.obj V),
      ∀ t' : W, (eU I t'.val.1.base t'.val.1.chart t'.val.1.foot).symm (t t'.val) =
        HA.openGerm (unionSystem O O').openModule V t'.val.1.base (h t') a := by
  let S1 : Set (RegularZero (SA hQ) I) := zmap hU I ⁻¹' S
  have hS1 : IsOpen S1 := hS.preimage (zmap_continuous hU)
  let φ : C(S1, S) := ⟨fun z => ⟨zmap hU I z.1, z.2⟩,
    ((zmap_continuous hU).comp continuous_subtype_val).subtype_mk _⟩
  have hφ : IsOpenMap φ := (zmap_isOpenMap (hQ := hQ) hU).restrictPreimage S
  let t1 : ∀ z : S1, ObsLine lab I R →ₗ[R] chartLine (SA hQ) I z.1.chart R := fun z =>
    (kappa hU R I z.1.chart).symm.toLinearMap ∘ₗ t (φ z)
  have hk : ∀ (z : S1) (w : ObsLine lab I R), kappa hU R I z.1.chart (t1 z w) = t (φ z) w :=
    fun z w => LinearEquiv.apply_symm_apply (kappa hU R I z.1.chart) _
  have ht1 : IsRegularSection (SA hQ) I R S1 t1 := by
    intro x0
    obtain ⟨K, hK, H⟩ := ht (φ x0)
    obtain ⟨K', hK'c, hK'y, hK'V⟩ := exists_compact_nhd_in (SA hQ) I x0.1.chart
      (g hU I ⁻¹' interior K.1) (isOpen_interior.preimage (g hU I).continuous) hK
    refine ⟨⟨K', hK'c⟩, hK'y, fun w => ?_⟩
    obtain ⟨c, hc⟩ := H w
    have hKK : g (hQ := hQ) hU I '' K' ⊆ K.1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact interior_subset (s := K.1) (hK'V hx)
    obtain ⟨c', hc'⟩ := excise_cycle (hQ := hQ) hU K ⟨K', hK'c⟩ hKK c
    refine ⟨c', fun z hz => hc' z.1.chart hz _ ?_⟩
    have h3 := hc (φ z) (hKK ⟨z.1.chart, hz, rfl⟩)
    exact (hk z w).symm ▸ h3
  have hb := (he I S1 hS1).2 t1 ht1
  obtain ⟨u0, hu0⟩ := exists_zmap (hQ := hQ) hU z0.1 hz0
  have hu0S : u0 ∈ S1 := by
    show zmap hU I u0 ∈ S
    rw [hu0]
    exact z0.2
  obtain ⟨W, hW, V, hV, a, ha⟩ := hb ⟨u0, hu0S⟩
  have hz0W : z0 ∈ (⟨φ '' W.1, hφ _ W.2⟩ : Opens S) :=
    ⟨⟨u0, hu0S⟩, hW, Subtype.ext hu0⟩
  have hbase : ∀ t' : (⟨φ '' W.1, hφ _ W.2⟩ : Opens S), t'.val.1.base ∈ inrImg V := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨z.1.base, hV ⟨z, hz⟩, rfl⟩
  refine ⟨_, hz0W, inrImg V, hbase, ((0, O'.openModule.res V _ (pre_inr_inrImg V) a) :
      O.openModule.obj (pre inl (inrImg V)) ×
        O'.openModule.obj (pre inr (inrImg V))), fun t' => ?_⟩
  obtain ⟨t', z, hz, rfl⟩ := t'
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun w => ?_
  have p0 : GA.Foot (SA hQ).transitions ∅ I z.1.chart.val ((SA hQ).base z.1.base) := z.1.foot
  have h4 := hL I z.1.base z.1.chart p0 (φ z).1.foot
    (HA.openGerm (unionSystem O O').openModule (inrImg V) (Sum.inr z.1.base)
      (hbase ⟨φ z, z, hz, rfl⟩) ((0, O'.openModule.res V _ (pre_inr_inrImg V) a) :
      O.openModule.obj (pre inl (inrImg V)) ×
        O'.openModule.obj (pre inr (inrImg V)))) w
  refine Eq.trans ?_ h4.symm
  have hg : fiberSnd O O' z.1.base (HA.openGerm (unionSystem O O').openModule (inrImg V)
      (Sum.inr z.1.base) (hbase ⟨φ z, z, hz, rfl⟩) ((0, O'.openModule.res V _ (pre_inr_inrImg V) a) :
      O.openModule.obj (pre inl (inrImg V)) ×
        O'.openModule.obj (pre inr (inrImg V)))) =
      HA.openGerm (O').openModule V z.1.base (hV ⟨z, hz⟩) a := by
    refine (fiberSnd_openGerm O O' z.1.base (inrImg V) (hbase ⟨φ z, z, hz, rfl⟩) ((0, O'.openModule.res V _ (pre_inr_inrImg V) a) :
      O.openModule.obj (pre inl (inrImg V)) ×
        O'.openModule.obj (pre inr (inrImg V)))).trans ?_
    exact HA.openGerm_res (O').openModule (pre_inr_inrImg V) z.1.base (hbase ⟨φ z, z, hz, rfl⟩) a
  rw [hg, ← ha ⟨z, hz⟩, LinearEquiv.apply_symm_apply]
  exact (hk z w).symm

theorem normal_part (uA : NormalComparisonLaws (SA hQ) R)
    (hex : NormalModelExistence (SA hQ))
    (compat : ∀ (I J : Finset ι) (h : I ⊆ J) (y : (SA hQ).Regular I)
      (z : (SA hQ).Regular J) (x : Y)
      (pI : GA.Foot (SA hQ).transitions ∅ I y.val ((SA hQ).base x))
      (pJI : GA.Foot (SA hQ).transitions I J z.val y.val)
      (c : NormalModel (SA hQ) I J y z) (v : (O').fiber x),
      e I x y pI v =
        NormalComparison (SA hQ) R uA I J h y z pJI c
          (e J x z (((SA hQ).compatible.2.1 ∅ I J (Finset.empty_subset I) h z.val
            ((SA hQ).base x)).mpr ⟨y.val, pJI, pI⟩) v))
    (uB : NormalComparisonLaws (CU hU) R)
    (ind : NormalComparisonIndependent (CU hU) R)
    (I J : Finset ι) (h : I ⊆ J) (y : (CU hU).Regular I) (z : (CU hU).Regular J) (x : Y)
    (pI : GA.Foot (CU hU).transitions ∅ I y.val ((CU hU).base (Sum.inr x)))
    (pJI : GA.Foot (CU hU).transitions I J z.val y.val)
    (c : NormalModel (CU hU) I J y z) (v : (unionSystem O O').fiber (Sum.inr x))
    (pJ : GA.Foot (CU hU).transitions ∅ J z.val ((CU hU).base (Sum.inr x))) :
    eU I (Sum.inr x) y pI v =
      NormalComparison (CU hU) R uB I J h y z pJI c (eU J (Sum.inr x) z pJ v) := by
  obtain ⟨y0, rfl⟩ := exists_g (hQ := hQ) hU x y pI
  obtain ⟨z0, rfl⟩ := exists_g_of_foot (hQ := hQ) hU y0 z pJI
  have p0 : GA.Foot (SA hQ).transitions ∅ I y0.val ((SA hQ).base x) :=
    foot_of_incl ∅ I y0.val ((SA hQ).base x) pI
  have pA : GA.Foot (SA hQ).transitions I J z0.val y0.val :=
    foot_of_incl I J z0.val y0.val pJI
  have q0 : GA.Foot (SA hQ).transitions ∅ J z0.val ((SA hQ).base x) :=
    foot_of_incl ∅ J z0.val ((SA hQ).base x) pJ
  obtain ⟨c0⟩ := hex I J h y0 z0 pA
  have key : normalExtension (CU hU) R uB.toNormalProductLaws I J h (g hU I y0) (g hU J z0) pJI
      (pushModel hU h y0 z0 pJI c0) (eU I (Sum.inr x) (g hU I y0) pI v) =
        eU J (Sum.inr x) (g hU J z0) pJ v := by
    apply LinearMap.ext
    intro o
    have hA := compat I J h y0 z0 x p0 pA c0 (fiberSnd O O' x v)
    have hA' : normalExtension (SA hQ) R uA.toNormalProductLaws I J h y0 z0 pA c0
        (e I x y0 p0 (fiberSnd O O' x v)) = e J x z0 q0 (fiberSnd O O' x v) := by
      rw [hA]
      exact (LinearEquiv.ofBijective _
        (uA.extension_bijective I J h y0 z0 pA c0)).apply_symm_apply _
    have hA'' := LinearMap.congr_fun hA' o
    refine Eq.trans ?_ (hL J x z0 q0 pJ v o).symm
    refine Eq.trans ?_ (congrArg (kappa hU R J z0) hA'')
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply,
      ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply]
    have hobs : obsDecomposition (SA hQ) R uA.toNormalProductLaws I J h o =
        obsDecomposition (CU hU) R uB.toNormalProductLaws I J h o := rfl
    rw [hobs]
    generalize obsDecomposition (CU hU) R uB.toNormalProductLaws I J h o = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul w n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      have hw : eU I (Sum.inr x) (g hU I y0) pI v w =
          kappa hU R I y0 (e I x y0 p0 (fiberSnd O O' x v) w) := hL I x y0 p0 pI v w
      rw [hw]
      exact (decomposition_natural hU uB.toNormalProductLaws uA.toNormalProductLaws h y0 z0
        pA pJI c0 _ n).symm
  rw [ind uB I J h (g hU I y0) (g hU J z0) pJI c (pushModel hU h y0 z0 pJI c0), ← key]
  exact ((LinearEquiv.ofBijective _ (uB.extension_bijective I J h (g hU I y0) (g hU J z0) pJI
    (pushModel hU h y0 z0 pJI c0))).symm_apply_apply _).symm

end Conditions

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Snd

end
