import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Transfer.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Model

/-!
# Equivariant local generators for the virtual orientation descent presheaf

Pardon, arXiv:1309.2370v6, Definition 4.1.2–4.1.3 (pp. 34–35) and Appendix A.6.2–A.6.7.
Given algebraic fibre data `F : OrientationFibreData A R u` (constructed from integral local
orientability `LocallyOrientable A` without assuming `UnitsAt A.lab R`), this module:

1. Transports `ReliefCycle`s along the finite group action `Γ_I` (`reliefTransport`,
   `represents_transport`).
2. Stabilizes a local chart frame (`SheafLocal.exists_local_frame`) on a `Γ_I`-slice around a
   regular point over `x₀` using `LocallyOrientableOver A R` (`exists_local_generator`),
   descends it to an open neighbourhood `U ∋ x₀` in `X`, and verifies regularity in every chart `J`
   via `Transfer.ascent` (`I ⊆ I ∪ J`) and `Transfer.descent` (`J ⊆ I ∪ J`).
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Transfer

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-! ## Transport of relief cycles along the group action -/

section ReliefTransport

private theorem pairMap_square {Y1 Y2 Y3 Y4 : Type} [TopologicalSpace Y1] [TopologicalSpace Y2]
    [TopologicalSpace Y3] [TopologicalSpace Y4] (R : Type) [CommRing R]
    {B1 : Set Y1} {B2 : Set Y2} {B3 : Set Y3} {B4 : Set Y4}
    (f1 : C(Y1, Y2)) (hf1 : Set.MapsTo f1 B1 B2)
    (f2 : C(Y2, Y4)) (hf2 : Set.MapsTo f2 B2 B4)
    (g1 : C(Y1, Y3)) (hg1 : Set.MapsTo g1 B1 B3)
    (g2 : C(Y3, Y4)) (hg2 : Set.MapsTo g2 B3 B4)
    (h : f2.comp f1 = g2.comp g1) :
    HA.pairMap R B1 B2 f1 hf1 ≫ HA.pairMap R B2 B4 f2 hf2 =
      HA.pairMap R B1 B3 g1 hg1 ≫ HA.pairMap R B3 B4 g2 hg2 := by
  rw [HA.pairMap_comp, HA.pairMap_comp]
  congr 1

variable (A : ImplicitAtlas.Full.GA.Atlas X ι d) (I : Finset ι) (R : Type) [CommRing R]

/-- The compact image of `K` under `g ∈ Γ_I`. -/
def kSetAct (g : Gamma A.lab I) (K : KSet (A.Regular I)) : KSet (A.Regular I) :=
  ⟨regCont A I g '' K.1, K.2.image (regCont A I g).continuous⟩

/-- The action of `g ∈ Γ_I` on the boundary subset `bdSet A I`. -/
def bdSetAct (g : Gamma A.lab I) : C(↥(bdSet A I), ↥(bdSet A I)) :=
  ⟨fun y => ⟨A.regularAct I g y.1, A.charts.bd_act I g y.1.val y.2⟩,
    ((regCont A I g).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem regCont_mapsTo_compl_kSetAct (g : Gamma A.lab I) (K : KSet (A.Regular I)) :
    Set.MapsTo (regCont A I g) K.1ᶜ (kSetAct A I g K).1ᶜ := by
  intro y hy hy'
  rcases hy' with ⟨z, hz, hzy⟩
  have h : z = y := regCont_injective A I g hzy
  exact hy (h ▸ hz)

theorem bdSetAct_mapsTo_compl_kSetAct (g : Gamma A.lab I) (K : KSet (A.Regular I)) :
    Set.MapsTo (bdSetAct A I g) (reliefBdSet A I K)ᶜ (reliefBdSet A I (kSetAct A I g K))ᶜ := by
  intro y hy hy'
  rcases hy' with ⟨z, hz, hzy⟩
  have h : z = y.1 := regCont_injective A I g hzy
  exact hy (show y.1 ∈ K.1 from h ▸ hz)

/-- Pushforward of a relief cycle along the homeomorphism `act g` (`g ∈ Γ_I`). -/
def reliefTransport (g : Gamma A.lab I) {K : KSet (A.Regular I)} (c : ReliefCycle A I R K) :
    ReliefCycle A I R (kSetAct A I g K) where
  bdChain := (HA.pairMap R (reliefBdSet A I K)ᶜ (reliefBdSet A I (kSetAct A I g K))ᶜ
    (bdSetAct A I g) (bdSetAct_mapsTo_compl_kSetAct A I g K)).f (regDim A I - 1) c.bdChain
  chain := (HA.pairMap R K.1ᶜ (kSetAct A I g K).1ᶜ (regCont A I g)
    (regCont_mapsTo_compl_kSetAct A I g K)).f (regDim A I) c.chain
  bd_closed := by
    rw [chain_map_d, c.bd_closed, map_zero]
  boundary_eq := by
    have sq := pairMap_square R
      (bdSetAct A I g) (bdSetAct_mapsTo_compl_kSetAct A I g K)
      (bdSetIncl A I) (fun _ hy => hy)
      (bdSetIncl A I) (fun _ hy => hy)
      (regCont A I g) (regCont_mapsTo_compl_kSetAct A I g K)
      (by ext y; rfl)
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    rw [chain_map_d, c.boundary_eq, map_neg]
    exact congrArg Neg.neg sq'.symm

theorem mem_interior_kSetAct (g : Gamma A.lab I) {K : KSet (A.Regular I)} {y : A.Regular I}
    (hy : y ∈ interior K.1) : A.regularAct I g y ∈ interior (kSetAct A I g K).1 := by
  have hopen : IsOpen ((regCont A I g⁻¹) ⁻¹' interior K.1) :=
    isOpen_interior.preimage (regCont A I g⁻¹).continuous
  refine interior_maximal ?_ hopen ?_
  · intro w hw
    exact ⟨A.regularAct I g⁻¹ w, interior_subset hw, by
      show A.regularAct I g (A.regularAct I g⁻¹ w) = w
      rw [regularAct_mul, mul_inv_cancel, regularAct_one]⟩
  · show A.regularAct I g⁻¹ (A.regularAct I g y) ∈ interior K.1
    rw [regularAct_inv_cancel]
    exact hy

theorem represents_cast {K : KSet (A.Regular I)} {c : ReliefCycle A I R K}
    {y y' : A.Regular I} (hy : y ∈ K.1) (hy' : y' ∈ K.1) (e : y = y')
    {v : ↥(chartLine A I y R)} (h : c.Represents y hy v) :
    c.Represents y' hy' ((eqToHom (chartLine_congr A I e)).hom v) := by
  subst e
  simpa using h

theorem represents_transport (g : Gamma A.lab I) {K : KSet (A.Regular I)}
    {c : ReliefCycle A I R K} {z : A.Regular I} (hz : z ∈ K.1)
    {v : ↥(chartLine A I z R)} (hc : c.Represents z hz v) :
    (reliefTransport A I R g c).Represents (A.regularAct I g z)
      (show A.regularAct I g z ∈ (kSetAct A I g K).1 from ⟨z, hz, rfl⟩)
      (chartTransport A R I z g v) := by
  have hmem : A.regularAct I g z ∈ (kSetAct A I g K).1 := ⟨z, hz, rfl⟩
  unfold ReliefCycle.Represents at hc ⊢
  by_cases hb : z.val ∈ A.charts.bd I
  · have hbg : (A.regularAct I g z).val ∈ A.charts.bd I := A.charts.bd_act I g z.val hb
    rw [dif_pos hb] at hc
    rw [dif_pos hbg]
    obtain ⟨hd, hv⟩ := hc
    have hpt : (reliefTransport A I R g c).pointBdChain (A.regularAct I g z) hbg hmem =
        (HA.pairMap R ({⟨z, hb⟩} : Set (BoundaryRegular A I))ᶜ
          ({⟨A.regularAct I g z, hbg⟩} : Set (BoundaryRegular A I))ᶜ
          (bdCont A I g) (bdCont_mapsTo_any A I z hb g)).f (regDim A I - 1)
          (c.pointBdChain z hb hz) := by
      have sq := pairMap_square R
        (bdSetAct A I g) (bdSetAct_mapsTo_compl_kSetAct A I g K)
        (bdSetIdent A I) (mapsTo_bd_singleton (A.regularAct I g z) hbg hmem)
        (bdSetIdent A I) (mapsTo_bd_singleton z hb hz)
        (bdCont A I g) (bdCont_mapsTo_any A I z hb g)
        (by ext y; rfl)
      have sq' := ConcreteCategory.congr_hom
        (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
      simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
      exact sq'
    have hval : (eqToHom (chartLine_of_bd A I (A.regularAct I g z) hbg R)).hom
          (chartTransport A R I z g v) =
        boundaryTransport A R I z hb g ((eqToHom (chartLine_of_bd A I z hb R)).hom v) := by
      rw [chartTransport_of_bd A R I z hb g]
      simp only [LinearMap.comp_apply]
      have hcast := ConcreteCategory.congr_hom
        (eqToHom_trans (chartLine_of_bd A I (A.regularAct I g z) hbg R).symm
          (chartLine_of_bd A I (A.regularAct I g z) hbg R))
        (boundaryTransport A R I z hb g ((eqToHom (chartLine_of_bd A I z hb R)).hom v))
      rw [eqToHom_refl] at hcast
      exact hcast
    rw [hpt, hval, hv]
    have hd' : (HA.singularPair R ({⟨A.regularAct I g z, hbg⟩} : Set (BoundaryRegular A I))ᶜ).d
          (regDim A I - 1) ((ComplexShape.down ℕ).next (regDim A I - 1))
          ((HA.pairMap R ({⟨z, hb⟩} : Set (BoundaryRegular A I))ᶜ
            ({⟨A.regularAct I g z, hbg⟩} : Set (BoundaryRegular A I))ᶜ
            (bdCont A I g) (bdCont_mapsTo_any A I z hb g)).f (regDim A I - 1)
            (c.pointBdChain z hb hz)) = 0 := by
      rw [chain_map_d, hd, map_zero]
    refine ⟨hd', ?_⟩
    exact GA.Impl.ReliefStalk.chainClass_map _ (regDim A I - 1) _ _ hd hd'
  · have hbg : (A.regularAct I g z).val ∉ A.charts.bd I :=
      (regularAct_mem_bd_iff A I z g).not.mpr hb
    rw [dif_neg hb] at hc
    rw [dif_neg hbg]
    obtain ⟨hd, hv⟩ := hc
    have hpt : (reliefTransport A I R g c).pointChain (A.regularAct I g z) hmem =
        (HA.pairMap R ({z}ᶜ : Set (A.Regular I)) ({A.regularAct I g z}ᶜ : Set (A.Regular I))
          (regCont A I g) (regCont_mapsTo_any A I z g)).f (regDim A I)
          (c.pointChain z hz) := by
      have sq := pairMap_square R
        (regCont A I g) (regCont_mapsTo_compl_kSetAct A I g K)
        (ContinuousMap.id _) (mapsTo_compl_singleton (A.regularAct I g z) hmem)
        (ContinuousMap.id _) (mapsTo_compl_singleton z hz)
        (regCont A I g) (regCont_mapsTo_any A I z g)
        (by ext y; rfl)
      have sq' := ConcreteCategory.congr_hom
        (congrArg (fun f => f.f (regDim A I)) sq) c.chain
      simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
      exact sq'
    have hval : (eqToHom (chartLine_of_not_bd A I (A.regularAct I g z) hbg R)).hom
          (chartTransport A R I z g v) =
        interiorTransport A R I z g ((eqToHom (chartLine_of_not_bd A I z hb R)).hom v) := by
      rw [chartTransport_of_not_bd A R I z hb g]
      simp only [LinearMap.comp_apply]
      have hcast := ConcreteCategory.congr_hom
        (eqToHom_trans (chartLine_of_not_bd A I (A.regularAct I g z) hbg R).symm
          (chartLine_of_not_bd A I (A.regularAct I g z) hbg R))
        (interiorTransport A R I z g ((eqToHom (chartLine_of_not_bd A I z hb R)).hom v))
      rw [eqToHom_refl] at hcast
      exact hcast
    rw [hpt, hval, hv]
    have hd' : (HA.singularPair R ({A.regularAct I g z}ᶜ : Set (A.Regular I))).d
          (regDim A I) ((ComplexShape.down ℕ).next (regDim A I))
          ((HA.pairMap R ({z}ᶜ : Set (A.Regular I)) ({A.regularAct I g z}ᶜ : Set (A.Regular I))
            (regCont A I g) (regCont_mapsTo_any A I z g)).f (regDim A I)
            (c.pointChain z hz)) = 0 := by
      rw [chain_map_d, hd, map_zero]
    refine ⟨hd', ?_⟩
    exact GA.Impl.ReliefStalk.chainClass_map _ (regDim A I) _ _ hd hd'

/-- Transport of a regular section of `Hom(o_E, o_reg)` by `g ∈ Γ_I`. -/
theorem isRegularSection_transport (g : Gamma A.lab I)
    {S : Set (RegularZero A I)}
    {t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R}
    (ht : IsRegularSection A I R S t)
    {T : Set (RegularZero A I)}
    (hmap : ∀ w : T, (⟨w.1.base, A.regularAct I g⁻¹ w.1.chart,
      footTransport A I w.1.chart w.1.base w.1.foot g⁻¹⟩ : RegularZero A I) ∈ S)
    (s : ∀ w : T, ObsLine A.lab I R →ₗ[R] chartLine A I w.1.chart R)
    (hs : ∀ w : T, ∀ w' : ObsLine A.lab I R,
      s w w' = (eqToHom (chartLine_congr A I (by
          show A.regularAct I g (A.regularAct I g⁻¹ w.1.chart) = w.1.chart
          rw [regularAct_mul, mul_inv_cancel, regularAct_one]))).hom
        (chartTransport A R I (A.regularAct I g⁻¹ w.1.chart) g
          (t ⟨⟨w.1.base, A.regularAct I g⁻¹ w.1.chart,
            footTransport A I w.1.chart w.1.base w.1.foot g⁻¹⟩, hmap w⟩
            ((obsLineAction (R := R) A.lab I g⁻¹).hom w')))) :
    IsRegularSection A I R T s := by
  intro w0
  let z0 : S := ⟨⟨w0.1.base, A.regularAct I g⁻¹ w0.1.chart,
    footTransport A I w0.1.chart w0.1.base w0.1.foot g⁻¹⟩, hmap w0⟩
  obtain ⟨K, hK, hcyc⟩ := ht z0
  refine ⟨kSetAct A I g K, ?_, fun w' => ?_⟩
  · have hmem := mem_interior_kSetAct A I g hK
    have heq : A.regularAct I g z0.1.chart = w0.1.chart := by
      show A.regularAct I g (A.regularAct I g⁻¹ w0.1.chart) = w0.1.chart
      rw [regularAct_mul, mul_inv_cancel, regularAct_one]
    exact heq ▸ hmem
  · obtain ⟨c, hc⟩ := hcyc ((obsLineAction (R := R) A.lab I g⁻¹).hom w')
    refine ⟨reliefTransport A I R g c, fun w hw => ?_⟩
    have hw_mem : w.1.chart ∈ (kSetAct A I g K).1 := hw
    rcases hw with ⟨y, hyK, hyw⟩
    have hy : y = A.regularAct I g⁻¹ w.1.chart := by
      rw [← hyw]
      exact (regularAct_inv_cancel A I y g).symm
    have hzw : A.regularAct I g⁻¹ w.1.chart ∈ K.1 := hy ▸ hyK
    let z : S := ⟨⟨w.1.base, A.regularAct I g⁻¹ w.1.chart,
      footTransport A I w.1.chart w.1.base w.1.foot g⁻¹⟩, hmap w⟩
    have hrep := represents_transport A I R g hzw (hc z hzw)
    have hact : A.regularAct I g (A.regularAct I g⁻¹ w.1.chart) = w.1.chart := by
      rw [regularAct_mul, mul_inv_cancel, regularAct_one]
    rw [hs w w']
    exact represents_cast A I R (K := kSetAct A I g K) (c := reliefTransport A I R g c)
      ⟨A.regularAct I g⁻¹ w.1.chart, hzw, rfl⟩ hw_mem hact hrep

end ReliefTransport

/-! ## Equivariant local generator of `compatibleFamilies` -/

section LocalGenerator

variable (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]

theorem mem_regularImage_iff_good (I : Finset ι) (x : X) :
    x ∈ A.regularImage I ↔ Good A x I := by
  constructor
  · rintro ⟨y, hy, p⟩
    exact ⟨⟨y, hy⟩, p⟩
  · rintro ⟨y, p⟩
    exact ⟨y.val, y.property, p⟩

theorem mem_regularImage_union {I J : Finset ι} {x : X}
    (hI : x ∈ A.regularImage I) (hJ : x ∈ A.regularImage J) :
    x ∈ A.regularImage (I ∪ J) :=
  (mem_regularImage_iff_good A (I ∪ J) x).mpr
    (good_union A ((mem_regularImage_iff_good A I x).mp hI)
      ((mem_regularImage_iff_good A J x).mp hJ))

/-- Stabilizer slice in `A.Regular I`: separates `y₀` from every `g ∈ Γ_I` that does not fix `y₀`. -/
theorem exists_stabilizer_slice (I : Finset ι) (y0 : A.Regular I) :
    ∃ W : Set (A.Regular I), IsOpen W ∧ y0 ∈ W ∧
      ∀ g : Gamma A.lab I, A.regularAct I g y0 ≠ y0 →
        ∀ u ∈ W, ∀ v ∈ W, A.regularAct I g u ≠ v := by
  classical
  haveI : T2Space (A.Regular I) := by
    haveI := A.charts.hausdorff I
    infer_instance
  have hW : ∀ g : Gamma A.lab I, ∃ W : Set (A.Regular I), IsOpen W ∧ y0 ∈ W ∧
      (A.regularAct I g y0 ≠ y0 → ∀ u ∈ W, ∀ v ∈ W, A.regularAct I g u ≠ v) := by
    intro g
    by_cases hg : A.regularAct I g y0 = y0
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun h => (h hg).elim⟩
    · obtain ⟨V, W, hV, hW, hy1, hy2, hdisj⟩ := t2_separation hg
      refine ⟨W ∩ (regCont A I g) ⁻¹' V, hW.inter (hV.preimage (regCont A I g).continuous),
        ⟨hy2, hy1⟩, ?_⟩
      intro _ u hu v hv heq
      have huV : A.regularAct I g u ∈ V := hu.2
      rw [heq] at huV
      exact Set.disjoint_left.mp hdisj huV hv.1
  choose W hWo hWy hWsep using hW
  refine ⟨⋂ g, W g, isOpen_iInter_of_finite hWo, Set.mem_iInter.mpr hWy, ?_⟩
  intro g hg u hu v hv
  exact hWsep g hg u (Set.mem_iInter.mp hu g) v (Set.mem_iInter.mp hv g)

theorem tauAux_eq_of_eq (I : Finset ι) (g : Gamma A.lab I) {y1 y2 z : A.Regular I}
    (e : y1 = y2) (h1 : A.regularAct I g y1 = z) (h2 : A.regularAct I g y2 = z)
    {f1 : HomLine A R I y1} {f2 : HomLine A R I y2} (hf : HEq f1 f2) :
    tauAux A R I g y1 z h1 f1 = tauAux A R I g y2 z h2 f2 := by
  subst e
  cases hf
  rfl

theorem identify_eq_cast {u : NormalComparisonLaws A R} (F : OrientationFibreData A R u)
    (I : Finset ι) (x : X) {y1 y2 : A.Regular I} (e : y1 = y2)
    (p1 : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y1.val (A.base x))
    (p2 : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y2.val (A.base x))
    (v : F.fibre x) (w : ObsLine A.lab I R) :
    F.identify I x y2 p2 v w =
      (eqToHom (chartLine_congr A I e)).hom (F.identify I x y1 p1 v w) := by
  subst e
  simp

/-- Around any regular point `y₀` over `x₀` in chart `I`, there is an open neighbourhood `U ∋ x₀`
and a compatible family `σ₀ ∈ compatibleFamilies A R F U` that freely generates every fibre on `U`,
writes every compatible family over any `V ≤ U` locally as a scalar multiple of `σ₀`, and agrees on
a neighbourhood `W₀ ∋ y₀` with a local chart frame. -/
theorem exists_local_generator
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u)
    (x0 : X) (I : Finset ι) (y0 : A.Regular I)
    (p0 : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y0.val (A.base x0)) :
    ∃ (U : Opens X) (_ : x0 ∈ U) (W0 : Set (A.Regular I)) (_ : IsOpen W0) (_ : y0 ∈ W0)
      (σ0 : compatibleFamilies A R F U),
      (∀ (x : X) (hx : x ∈ U), Function.Bijective (fun r : R => r • σ0.1 ⟨x, hx⟩)) ∧
      (∀ (V : Opens X) (hVU : V ≤ U) (σ : compatibleFamilies A R F V) (x : X), x ∈ V →
        ∃ (V' : Opens X) (_ : x ∈ V') (hV' : V' ≤ V) (r : R),
          ∀ (x' : X) (hx' : x' ∈ V'), σ.1 ⟨x', hV' hx'⟩ = r • σ0.1 ⟨x', hVU (hV' hx')⟩) ∧
      (∀ z : RegularZero A I, z.chart ∈ W0 →
        z.base ∈ U ∧
          ∀ (S : Set (RegularZero A I))
            (t : ∀ z' : S, ObsLine A.lab I R →ₗ[R] chartLine A I z'.1.chart R),
            IsRegularSection A I R S t → ∀ z1 : S, z1.1.chart ∈ W0 →
              ∃ N : Set (A.Regular I), IsOpen N ∧ z1.1.chart ∈ N ∧
                ∃ r : R, ∀ z' : S, z'.1.chart ∈ N → z'.1.chart ∈ W0 →
                  ∃ hz'U : z'.1.base ∈ U,
                    t z' = r • F.identify I z'.1.base z'.1.chart z'.1.foot
                      (σ0.1 ⟨z'.1.base, hz'U⟩)) := by
  classical
  -- Step 1: Local chart frame `(W, τ)` around `y0`
  obtain ⟨W, hWopen, hy0W, τ, hτ_free, hτ_reg, hτ_loc⟩ :=
    exists_local_frame A R hlines I y0
  have hτ_heq : ∀ {y1 y2 : A.Regular I} (e : y1 = y2) (h1 : y1 ∈ W) (h2 : y2 ∈ W),
      HEq (τ y1 h1) (τ y2 h2) := by
    rintro y _ rfl _ _
    exact HEq.rfl
  -- Step 2: Stabilizer slice `Wslice` around `y0`
  obtain ⟨Wslice, hWslice_open, hy0_slice, hslice⟩ := exists_stabilizer_slice A I y0
  -- Step 3: For each stabilizer element `g` fixing `y0`, find an open nhd `N_g` of `y0`
  -- on which `g` acts trivially on `τ` along `RegularZero A I`.
  have hstab_nhd : ∀ g : Gamma A.lab I, ∃ N : Set (A.Regular I), IsOpen N ∧ y0 ∈ N ∧
      (A.regularAct I g y0 = y0 →
        ∀ (z : RegularZero A I) (hzW : z.chart ∈ W) (hzN : z.chart ∈ N)
          (hzgW : A.regularAct I g z.chart ∈ W),
          homTransport A R I z.chart g (τ z.chart hzW) = τ (A.regularAct I g z.chart) hzgW) := by
    intro g
    by_cases hg : A.regularAct I g y0 = y0
    · have hginv : A.regularAct I g⁻¹ y0 = y0 := by
        have e := congrArg (A.regularAct I g⁻¹) hg
        rw [regularAct_inv_cancel] at e
        exact e.symm
      let Wg : Set (A.Regular I) := W ∩ (regCont A I g⁻¹) ⁻¹' W
      have hWg_open : IsOpen Wg := hWopen.inter (hWopen.preimage (regCont A I g⁻¹).continuous)
      have hy0Wg : y0 ∈ Wg := ⟨hy0W, by show A.regularAct I g⁻¹ y0 ∈ W; rw [hginv]; exact hy0W⟩
      let Tg : Set (RegularZero A I) := {z : RegularZero A I | z.chart ∈ Wg}
      let tg : ∀ w : Tg, ObsLine A.lab I R →ₗ[R] chartLine A I w.1.chart R := fun w =>
        tauAux A R I g (A.regularAct I g⁻¹ w.1.chart) w.1.chart
          (by rw [regularAct_mul, mul_inv_cancel, regularAct_one])
          (τ (A.regularAct I g⁻¹ w.1.chart) w.2.2)
      have htg_reg : IsRegularSection A I R Tg tg := by
        refine isRegularSection_transport A I R g hτ_reg
          (T := Tg) (fun w => w.2.2) tg (fun w w' => ?_)
        show (chartMap A R I g (A.regularAct I g⁻¹ w.1.chart) w.1.chart _).hom
            (τ (A.regularAct I g⁻¹ w.1.chart) w.2.2
              ((obsLineAction (R := R) A.lab I g⁻¹).hom w')) = _
        have hcm := chartMap_cast A R I g (A.regularAct I g⁻¹ w.1.chart)
          (A.regularAct I g (A.regularAct I g⁻¹ w.1.chart)) w.1.chart rfl
          (by rw [regularAct_mul, mul_inv_cancel, regularAct_one])
        rw [chartTransport_eq_chartMap]
        exact ConcreteCategory.congr_hom hcm.symm _
      let z0 : Tg := ⟨⟨x0, y0, p0⟩, hy0Wg⟩
      obtain ⟨N, hNopen, hy0N, r, hr⟩ := hτ_loc Tg tg htg_reg z0 hy0W
      -- Evaluate at `z0` to show `r = 1`
      have htz0 : tg z0 = τ y0 hy0W := by
        have h1 : tg z0 = tauAux A R I g (A.regularAct I g⁻¹ y0) y0
            (by rw [regularAct_mul, mul_inv_cancel, regularAct_one])
            (τ (A.regularAct I g⁻¹ y0) z0.2.2) := rfl
        rw [h1]
        have h2 : tauAux A R I g (A.regularAct I g⁻¹ y0) y0
            (by rw [regularAct_mul, mul_inv_cancel, regularAct_one])
            (τ (A.regularAct I g⁻¹ y0) z0.2.2) =
            tauAux A R I g y0 y0 hg (τ y0 hy0W) :=
          tauAux_eq_of_eq A R I g hginv _ hg (hτ_heq hginv z0.2.2 hy0W)
        rw [h2]
        exact tauAux_stab A R hlines.2.2.1 I g y0 p0 hg (τ y0 hy0W)
      have hr1 : r = 1 := by
        have h0 := hr z0 hy0N hy0W
        rw [htz0] at h0
        exact (hτ_free y0 hy0W).1 (h0.symm.trans (one_smul R _).symm)
      subst hr1
      refine ⟨(regCont A I g) ⁻¹' N, hNopen.preimage (regCont A I g).continuous,
        by show A.regularAct I g y0 ∈ N; rw [hg]; exact hy0N, ?_⟩
      intro _ z hzW hzN hzgW
      let w : Tg := ⟨⟨z.base, A.regularAct I g z.chart,
        footTransport A I z.chart z.base z.foot g⟩,
        ⟨hzgW, by show A.regularAct I g⁻¹ (A.regularAct I g z.chart) ∈ W
                  rw [regularAct_inv_cancel]; exact hzW⟩⟩
      have h0 := hr w hzN hzgW
      rw [one_smul] at h0
      rw [← h0]
      show homTransport A R I z.chart g (τ z.chart hzW) =
        tauAux A R I g (A.regularAct I g⁻¹ (A.regularAct I g z.chart))
          (A.regularAct I g z.chart) _ (τ _ _)
      rw [← tauAux_eq_homTransport]
      have hinv := regularAct_inv_cancel A I z.chart g
      exact tauAux_eq_of_eq A R I g hinv.symm rfl _ (hτ_heq hinv.symm hzW _)
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun h => (hg h).elim⟩
  choose Nstab hNstab_open hy0_Nstab hNstab using hstab_nhd
  -- Step 4: Intersect `W`, `Wslice`, and all `Nstab g` to form `W0`.
  let W0 : Set (A.Regular I) := W ∩ Wslice ∩ ⋂ g, Nstab g
  have hW0_open : IsOpen W0 :=
    (hWopen.inter hWslice_open).inter (isOpen_iInter_of_finite hNstab_open)
  have hy0_W0 : y0 ∈ W0 := ⟨⟨hy0W, hy0_slice⟩, Set.mem_iInter.mpr hy0_Nstab⟩
  -- Step 5: Image `U` of `{z | z.chart ∈ W0}` in `X` is open and contains `x0`.
  let Z0 : Set (RegularZero A I) := {z : RegularZero A I | z.chart ∈ W0}
  have hZ0_open : IsOpen Z0 := hW0_open.preimage (RegularZero.pr₂ A I).continuous
  let U : Opens X := ⟨RegularZero.pr₁ A I '' Z0, RegularZero.pr₁_isOpenMap A I Z0 hZ0_open⟩
  have hx0U : x0 ∈ U := ⟨⟨x0, y0, p0⟩, hy0_W0, rfl⟩
  have hU_reg : U.1 ⊆ A.regularImage I := by
    rintro x ⟨z, _, rfl⟩
    exact ⟨z.chart.val, z.chart.property, z.foot⟩
  -- Helper: any two points in `W0` over the same `x` induce the same fibre element.
  have hfibre_eq : ∀ (x : X) (y1 y2 : A.Regular I)
      (p1 : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y1.val (A.base x))
      (p2 : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y2.val (A.base x))
      (h1 : y1 ∈ W0) (h2 : y2 ∈ W0),
      (F.identify I x y1 p1).symm (τ y1 h1.1.1) =
        (F.identify I x y2 p2).symm (τ y2 h2.1.1) := by
    intro x y1 y2 p1 p2 h1 h2
    obtain ⟨g, hg⟩ := exists_act A p1 p2
    have hstab : A.regularAct I g y0 = y0 := by
      by_contra hne
      exact hslice g hne y1 h1.1.2 y2 h2.1.2 hg
    have hτg : homTransport A R I y1 g (τ y1 h1.1.1) =
        τ (A.regularAct I g y1) (hg.symm ▸ h2.1.1) :=
      hNstab g hstab ⟨x, y1, p1⟩ h1.1.1 (Set.mem_iInter.mp h1.2 g) (hg.symm ▸ h2.1.1)
    let v : F.fibre x := (F.identify I x y1 p1).symm (τ y1 h1.1.1)
    symm
    rw [LinearEquiv.symm_apply_eq]
    have hp2' : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I (A.regularAct I g y1).val (A.base x) :=
      hg.symm ▸ p2
    have hident : F.identify I x (A.regularAct I g y1) hp2' v =
        homTransport A R I y1 g (τ y1 h1.1.1) := by
      apply LinearMap.ext
      intro w
      have hinv := LinearMap.congr_fun (obsLineAction_inv_comp A R I g) w
      rw [LinearMap.comp_apply, LinearMap.id_apply] at hinv
      have htr := F.transport I x y1 p1 g hp2' v ((obsLineAction (R := R) A.lab I g⁻¹).hom w)
      rw [hinv] at htr
      have hv1 : F.identify I x y1 p1 v = τ y1 h1.1.1 :=
        (F.identify I x y1 p1).apply_symm_apply _
      rw [htr, hv1]
      rfl
    have hfinal : F.identify I x (A.regularAct I g y1) hp2' v =
        τ (A.regularAct I g y1) (hg.symm ▸ h2.1.1) := hident.trans hτg
    clear hident hτg hstab hslice hNstab
    cases hg
    exact hfinal.symm
  -- Step 6: Define `σ0_fun : ∀ x : U, F.fibre x.1`
  let σ0_fun : ∀ x : U, F.fibre x.1 := fun x =>
    let z := x.2.choose
    let hbase : z.base = x.1 := x.2.choose_spec.2
    (F.identify I x.1 z.chart (hbase ▸ z.foot)).symm
      (τ z.chart x.2.choose_spec.1.1.1)
  have hσ0_on_W0 : ∀ (z : RegularZero A I) (hz : z.chart ∈ W0),
      F.identify I z.base z.chart z.foot (σ0_fun ⟨z.base, ⟨z, hz, rfl⟩⟩) = τ z.chart hz.1.1 := by
    intro z hz
    have heq : σ0_fun ⟨z.base, ⟨z, hz, rfl⟩⟩ =
        (F.identify I z.base z.chart z.foot).symm (τ z.chart hz.1.1) := by
      dsimp only [σ0_fun]
      set hx : z.base ∈ U := ⟨z, hz, rfl⟩
      set z' : RegularZero A I := hx.choose
      have hz'W0 : z'.chart ∈ W0 := hx.choose_spec.1
      have hbase : z'.base = z.base := hx.choose_spec.2
      exact hfibre_eq z.base z'.chart z.chart (hbase ▸ z'.foot) z.foot hz'W0 hz
    rw [heq]
    exact (F.identify I z.base z.chart z.foot).apply_symm_apply _
  -- Step 7: Show `chartFamily A R F U σ0_fun I` is `IsRegularSection` on `overSet A I U`
  have hσ0_I : IsRegularSection A I R (overSet A I U) (chartFamily A R F U σ0_fun I) := by
    intro w0
    obtain ⟨z2, hz2W0, hz2base⟩ := w0.2
    have hp2 : OverPt A w0.1.base I z2.chart := hz2base ▸ z2.foot
    obtain ⟨g, hg⟩ := exists_act A hp2 w0.1.foot
    -- On `T := {w : overSet A I U | w.1.chart ∈ (regCont A I g) '' W0}`, `chartFamily σ0_fun I`
    -- is the `g`-transport of `τ` on `Z0`!
    let Vg : Set (A.Regular I) := (regCont A I g⁻¹) ⁻¹' W0
    have hVg_open : IsOpen Vg := hW0_open.preimage (regCont A I g⁻¹).continuous
    have hw0_Vg : w0.1.chart ∈ Vg := by
      show A.regularAct I g⁻¹ w0.1.chart ∈ W0
      rw [← hg, regularAct_inv_cancel]
      exact hz2W0
    let Tg : Set (RegularZero A I) := {w : RegularZero A I | w.chart ∈ Vg}
    have hTg_sub : Tg ⊆ overSet A I U := by
      intro w hw
      exact ⟨⟨w.base, A.regularAct I g⁻¹ w.chart,
        footTransport A I w.chart w.base w.foot g⁻¹⟩, hw, rfl⟩
    let sg : ∀ w : Tg, ObsLine A.lab I R →ₗ[R] chartLine A I w.1.chart R := fun w =>
      chartFamily A R F U σ0_fun I ⟨w.1, hTg_sub w.2⟩
    have hsg_reg : IsRegularSection A I R Tg sg := by
      have hτ_Z0 : IsRegularSection A I R Z0 (fun z => τ z.1.chart z.2.1.1) :=
        isRegularSection_mono (S := {z : RegularZero A I | z.chart ∈ W}) (S' := Z0)
          (fun _ hz => hz.1.1) hτ_reg
      refine isRegularSection_transport A I R g hτ_Z0 (T := Tg) (fun w => w.2) sg ?_
      intro w w'
      let y' := A.regularAct I g⁻¹ w.1.chart
      let p' : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y'.val (A.base w.1.base) :=
        footTransport A I w.1.chart w.1.base w.1.foot g⁻¹
      let z' : RegularZero A I := ⟨w.1.base, y', p'⟩
      have hz'W0 : z'.chart ∈ W0 := w.2
      have hact : A.regularAct I g y' = w.1.chart := by
        show A.regularAct I g (A.regularAct I g⁻¹ w.1.chart) = w.1.chart
        rw [regularAct_mul, mul_inv_cancel, regularAct_one]
      have htr := F.transport I w.1.base y' p' g (hact.symm ▸ w.1.foot)
        (σ0_fun ⟨w.1.base, hTg_sub w.2⟩) ((obsLineAction (R := R) A.lab I g⁻¹).hom w')
      have hinv := LinearMap.congr_fun (obsLineAction_inv_comp A R I g) w'
      rw [LinearMap.comp_apply, LinearMap.id_apply] at hinv
      rw [hinv] at htr
      have hid := hσ0_on_W0 z' hz'W0
      have hid' : F.identify I w.1.base y' p' (σ0_fun ⟨w.1.base, hTg_sub w.2⟩) =
          τ y' hz'W0.1.1 := hid
      rw [hid'] at htr
      show F.identify I w.1.base w.1.chart w.1.foot (σ0_fun ⟨w.1.base, hTg_sub w.2⟩) w' = _
      rw [identify_eq_cast A R F I w.1.base hact (hact.symm ▸ w.1.foot) w.1.foot, htr]
    obtain ⟨K, hK, hcyc⟩ := hsg_reg ⟨w0.1, hw0_Vg⟩
    obtain ⟨K', hK'c, hK'i, hK'sub⟩ :=
      Glue.SheafCross.exists_compact_nhd_in A I w0.1.chart (interior K.1 ∩ Vg)
        (isOpen_interior.inter hVg_open) ⟨hK, hw0_Vg⟩
    have hK'K : K' ⊆ K.1 := fun y hy => interior_subset (hK'sub hy).1
    refine ⟨⟨K', hK'c⟩, hK'i, fun w' => ?_⟩
    obtain ⟨c, hc⟩ := hcyc w'
    refine ⟨reliefRestrict (K := K) (K' := ⟨K', hK'c⟩) hK'K c, fun z hz => ?_⟩
    have hzVg : z.1.chart ∈ Vg := (hK'sub hz).2
    exact represents_restrict (K := K) (K' := ⟨K', hK'c⟩) hK'K hz
      (hc ⟨z.1, hzVg⟩ (hK'K hz))
  -- Step 8: Show `chartFamily A R F U σ0_fun J` is `IsRegularSection` for EVERY chart `J`
  -- using `Transfer.ascent` (`I ⊆ I ∪ J`) and `Transfer.descent` (`J ⊆ I ∪ J`)!
  have hcomp : ∀ (J1 J2 : Finset ι) (h12 : J1 ⊆ J2),
      Comparable A R u J1 J2 h12 U.1
        (chartFamily A R F U σ0_fun J1) (chartFamily A R F U σ0_fun J2) := by
    intro J1 J2 h12 z w hbase pJI c
    rcases z with ⟨⟨xz, yz, pz⟩, hz1⟩
    rcases w with ⟨⟨xw, yw, pw⟩, hw1⟩
    dsimp at hbase
    subst hbase
    exact (F.square J1 J2 h12 yz yw xw pz pJI c (σ0_fun ⟨xw, hz1⟩)).symm
  have hσ0_mem : σ0_fun ∈ compatibleFamilies A R F U := by
    intro J
    have hIJ : IsRegularSection A (I ∪ J) R (overSet A (I ∪ J) U)
        (chartFamily A R F U σ0_fun (I ∪ J)) :=
      ascent A R hm hlines u hF I (I ∪ J) Finset.subset_union_left U.1
        (chartFamily A R F U σ0_fun I) (chartFamily A R F U σ0_fun (I ∪ J))
        (hcomp I (I ∪ J) Finset.subset_union_left) hU_reg hσ0_I
    refine descent A R hm hlines u hF J (I ∪ J) Finset.subset_union_right U.1
      (chartFamily A R F U σ0_fun J) (chartFamily A R F U σ0_fun (I ∪ J))
      (hcomp J (I ∪ J) Finset.subset_union_right) ?_ hIJ
    intro z
    exact mem_regularImage_union A (hU_reg z.2) ⟨z.1.chart.val, z.1.chart.property, z.1.foot⟩
  let σ0 : compatibleFamilies A R F U := ⟨σ0_fun, hσ0_mem⟩
  refine ⟨U, hx0U, W0, hW0_open, hy0_W0, σ0, ?_, ?_, ?_⟩
  -- Property (1): free generator at every point of `U`
  · intro x hx
    obtain ⟨z, hzW0, hzbase⟩ := hx
    change z.base = x at hzbase
    subst hzbase
    have e : (fun r : R => r • σ0.1 ⟨z.base, ⟨z, hzW0, rfl⟩⟩) =
        (F.identify I z.base z.chart z.foot).symm ∘ (fun r : R => r • τ z.chart hzW0.1.1) := by
      funext r
      calc r • σ0.1 ⟨z.base, ⟨z, hzW0, rfl⟩⟩
          = (F.identify I z.base z.chart z.foot).symm
              (F.identify I z.base z.chart z.foot (r • σ0.1 ⟨z.base, ⟨z, hzW0, rfl⟩⟩)) :=
            ((F.identify I z.base z.chart z.foot).symm_apply_apply _).symm
        _ = (F.identify I z.base z.chart z.foot).symm (r • τ z.chart hzW0.1.1) := by
            rw [map_smul, hσ0_on_W0 z hzW0]
    rw [e]
    exact (F.identify I z.base z.chart z.foot).symm.bijective.comp (hτ_free z.chart hzW0.1.1)
  -- Property (2): every compatible section over `V ≤ U` is locally `r • σ0`
  · intro V hVU σ x hxV
    obtain ⟨z1, hz1W0, hz1base⟩ := hVU hxV
    change z1.base = x at hz1base
    have hz1V : z1.base ∈ V := hz1base.symm ▸ hxV
    let z1' : overSet A I V := ⟨z1, hz1V⟩
    obtain ⟨N, hNopen, hz1N, r, hr⟩ :=
      hτ_loc (overSet A I V) (chartFamily A R F V σ.1 I) (σ.2 I) z1' hz1W0.1.1
    let Z' : Set (RegularZero A I) := {z : RegularZero A I | z.base ∈ V ∧ z.chart ∈ N ∩ W0}
    have hZ'_open : IsOpen Z' :=
      (V.2.preimage (RegularZero.pr₁ A I).continuous).inter
        ((hNopen.inter hW0_open).preimage (RegularZero.pr₂ A I).continuous)
    let V' : Opens X := ⟨RegularZero.pr₁ A I '' Z', RegularZero.pr₁_isOpenMap A I Z' hZ'_open⟩
    have hxV' : x ∈ V' := ⟨z1, ⟨hz1V, hz1N, hz1W0⟩, hz1base⟩
    have hV'V : V' ≤ V := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.1
    refine ⟨V', hxV', hV'V, r, fun x' hx' => ?_⟩
    rcases hx' with ⟨z, ⟨hzV, hzN, hzW0⟩, rfl⟩
    have h0 := hr ⟨z, hzV⟩ hzN hzW0.1.1
    have h1 : F.identify I z.base z.chart z.foot (σ.1 ⟨z.base, hzV⟩) =
        F.identify I z.base z.chart z.foot (r • σ0.1 ⟨z.base, hVU hzV⟩) := by
      rw [map_smul, hσ0_on_W0 z hzW0]
      exact h0
    exact (F.identify I z.base z.chart z.foot).injective h1
  -- Property (3): local frame property on `W0`
  · intro z hzW0
    refine ⟨⟨z, hzW0, rfl⟩, fun S t ht z1 hz1W0 => ?_⟩
    obtain ⟨N, hNopen, hz1N, r, hr⟩ := hτ_loc S t ht z1 hz1W0.1.1
    refine ⟨N, hNopen, hz1N, r, fun z' hz'N hz'W0 => ⟨⟨z', hz'W0, rfl⟩, ?_⟩⟩
    rw [hσ0_on_W0 z' hz'W0]
    exact hr z' hz'N hz'W0.1.1

end LocalGenerator

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation

end
