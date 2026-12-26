import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Relative
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.ConeLift
import ImplicitAtlas.Impl.Full.DR.CompactDual.DualSetup
import ImplicitAtlas.Impl.Full.DR.CompactDual.PairSetup
import ImplicitAtlas.Impl.Full.DR.CompactDual.ChainDuality
import ImplicitAtlas.Impl.Full.DR.CompactDual.Resolution
import ImplicitAtlas.Impl.Full.DR.CompactDual.RelativeDuality
import ImplicitAtlas.Impl.Full.DR.DualTriangle.Proof

/-!
# The derived relative virtual class (Pardon, Definition 5.4.2)

The duality data of Lemma A.9.12 on `(X, ∂X)` exist, the K-projective model of relative Čech
cochains lifts to virtual cochains, the resulting class is unique, and its projection to a
functional is the composite (5.1.1).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

open ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem steenrodMap_isIso (R : Type) [CommRing R]
    {A B C D : CochainComplex (ModuleCat.{0} R) ℤ} (i : A ⟶ B) (j : C ⟶ D) (a : A ≅ C)
    (b : B ≅ D) (h : i ≫ b.hom = a.hom ≫ j) (d : ℤ) :
    IsIso (relativeSteenrodMap R i j a.hom b.hom h d) := by
  have h' : j ≫ b.inv = a.inv ≫ i := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, b.hom_inv_id, Category.comp_id]
  have key : ∀ {A B : CochainComplex (ModuleCat.{0} R) ℤ} (i : A ⟶ B) (a' : A ⟶ A) (b' : B ⟶ B)
      (h'' : i ≫ b' = a' ≫ i), a' = 𝟙 A → b' = 𝟙 B →
      CochainComplex.mappingCone.map i i a' b' h'' = 𝟙 _ := by
    intro A B i a' b' h'' ha hb
    subst ha hb
    exact CochainComplex.mappingCone.map_id i
  have : IsIso (relativeConeMap R i j a.hom b.hom h) := by
    refine ⟨relativeConeMap R j i a.inv b.inv h', ?_, ?_⟩
    · unfold relativeConeMap
      refine (CochainComplex.mappingCone.map_comp i j i a.hom b.hom h a.inv b.inv h').symm.trans ?_
      exact key _ _ _ _ a.hom_inv_id b.hom_inv_id
    · unfold relativeConeMap
      refine (CochainComplex.mappingCone.map_comp j i j a.inv b.inv h' a.hom b.hom h).symm.trans ?_
      exact key _ _ _ _ a.inv_hom_id b.inv_hom_id
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) (-d)).map_isIso
    (relativeConeMap R i j a.hom b.hom h)

section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {R : Type} [CommRing R] {h : GA.UnitsAt A.lab R} {O : GA.OrientationSystem X R}
  [CompactSpace ↥A.boundary]

theorem exists_read (I : VirtualInput A R h O) (P : DR.Cochains R) (hP : DR.isKProjective P)
    (μ : P ⟶ (VA.virtualRel A R h).obj (VA.fullSupport X)) :
    ∃ y : P ⟶ DR.placed (ModuleCat.of R R) d, ReadsVirtual A R h I.τ μ y := by
  have hV := vectorMinus_vanish R A.lab h Finset.univ
  obtain ⟨g', hg'⟩ := DR.KProjective.lift_chain_map
    (kProjective_translate P d hP)
    (truncIncl (VA.vectorMinus R A.lab Finset.univ)) (truncIncl_quasi _ hV)
    (VA.Offset.translateMap d μ ≫ VA.virtualPush A R h)
  obtain ⟨g, hg, hg0⟩ : ∃ g : VA.Offset.translate d P ⟶ VA.vectorMinus R A.lab Finset.univ,
      DR.Homotopic g (VA.Offset.translateMap d μ ≫ VA.virtualPush A R h) ∧
      g.f 0 ≫ (VA.vectorMinus R A.lab Finset.univ).d 0 1 = 0 := by
    refine ⟨g' ≫ truncIncl (VA.vectorMinus R A.lab Finset.univ), hg', ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (g'.f 0 x).2.1 le_rfl
  obtain ⟨y, hy⟩ := exists_cycle_read (VA.vectorMinus R A.lab Finset.univ) I.τ P d g hg0
  exact ⟨y, g, hg, hy⟩

theorem exists_mu (I : VirtualInput A R h O) (hlo : GA.LocallyOrientable A)
    (P : DR.Cochains R) (hP : DR.isKProjective P)
    (ν : P ⟶ RigidCech.kCech (HA.degreeZero (VA.virtualRel A R h))) :
    ∃ μ : P ⟶ (VA.virtualRel A R h).obj (VA.fullSupport X),
      DR.Homotopic (ν ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A R h)))
        (μ ≫ kAug (VA.virtualRel A R h) ≫
          kMap (HA.CompactCech.truncArrow (VA.virtualRel A R h))) := by
  have hF := virtualRel_pure A R h O hlo I.u I.e I.compatible
  obtain ⟨μ, hμ⟩ := DR.KProjective.lift_chain_map hP _ (trunc_aug_quasi _ hF)
    (ν ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A R h)))
  exact ⟨μ, (DR.homotopySetoid _ _).iseqv.symm hμ⟩

theorem exists_mu0 (I : VirtualInput A R h O) (P : DR.Cochains R) (hP : DR.isKProjective P)
    (φ : P ⟶ DR.relativeFiber (DR.closedRestriction I.pair))
    (van : kMap (singleMap (HA.alphaToCompactMap
      (VA.coeffInclusion O (Set.empty_subset A.boundary)))) ≫ DR.closedRestriction I.pair = 0) :
    ∃ μ₀ : P ⟶ RigidCech.kCech (HA.degreeZero (VA.virtualRel A R h)),
      DR.Homotopic φ (μ₀ ≫ kMap I.j ≫
        toFiber (DR.closedRestriction I.pair) (kMap (singleMap (HA.alphaToCompactMap
          (VA.coeffInclusion O (Set.empty_subset A.boundary))))) van) := by
  obtain ⟨ν, hν⟩ := DR.KProjective.lift_chain_map hP
    (toFiber (DR.closedRestriction I.pair) (kMap (singleMap (HA.alphaToCompactMap
      (VA.coeffInclusion O (Set.empty_subset A.boundary))))) van) (rel_quasi O I.pair) φ
  have hj : IsIso (kMap I.j) := kMap_isIso I.j fun K => single_isIso _ (I.identifies.1 K)
  obtain ⟨i, hi⟩ : ∃ i, i ≫ kMap I.j = 𝟙 _ := ⟨inv (kMap I.j), IsIso.inv_hom_id _⟩
  refine ⟨ν ≫ i, (DR.homotopySetoid _ _).iseqv.symm ?_⟩
  have e : (ν ≫ i) ≫ kMap I.j = ν :=
    (Category.assoc _ _ _).trans ((congrArg (fun f => ν ≫ f) hi).trans (Category.comp_id _))
  rw [← Category.assoc, e]
  exact hν

theorem exists_resolution (hlo : GA.LocallyOrientable A) (I : VirtualInput A R h O) :
    Nonempty (VirtualResolution I) := by
  obtain ⟨S⟩ : Nonempty (DualSetup (VA.orientationSections O ∅) (ModuleCat.of R R)) :=
    DR.CompactDual.DualSetup.exists_dualSetup _ _ I.sheaf
  obtain ⟨T⟩ : Nonempty (PairSetup I.pair S) := by
    apply DR.CompactDual.PairSetup.pairSetupExists
  have hFY : DR.finiteLocalSheaf I.pair.source :=
    ⟨DR.DualSheaf.sheaf_on I.pair.coeff I.pair.closed,
      DR.DualSheaf.finiteLocal_on I.pair.coeff.2 I.pair.Y⟩
  obtain ⟨Θ, hΘ, _⟩ := DR.CompactDual.ChainDuality.proved S I.sheaf
  obtain ⟨ΘY, hΘY, _⟩ := DR.CompactDual.ChainDuality.proved T.sub hFY
  obtain ⟨⟨lam, hlam⟩, _, _⟩ := DR.CompactDual.Resolution.proved S I.sheaf
  obtain ⟨⟨lamY, hlamY⟩, _, _⟩ := DR.CompactDual.Resolution.proved T.sub hFY
  obtain ⟨res, commute, pushes, projective, φ, quasi, φp, φc⟩ :=
    DR.CompactDual.RelativeDuality.proved I.pair S T Θ ΘY lam lamY hΘ hΘY hlam hlamY
  obtain ⟨_, t, e, hidt, hcone, _⟩ := DR.DualTriangle.proved R res (ModuleCat.of R R)
  obtain ⟨μ₀, hμ₀⟩ := exists_mu0 I _ projective φ (rel_vanishes O I.pair)
  obtain ⟨μ, hμ⟩ := exists_mu I hlo _ projective μ₀
  obtain ⟨y, hy⟩ := exists_read I _ projective μ
  exact ⟨{
    S := S
    T := T
    Θ := Θ
    ΘY := ΘY
    isDual := hΘ
    isDualY := hΘY
    lam := lam
    lamY := lamY
    isLam := hlam
    isLamY := hlamY
    res := res
    commute := commute
    pushes := pushes
    t := t
    e := e
    identifiesCone := hidt
    coneComparison := hcone
    projective := projective
    φ := φ
    quasi := quasi
    φ_proj := φp
    φ_conn := φc
    vanishes := rel_vanishes O I.pair
    μ := μ
    μ₀ := μ₀
    augments := hμ
    lifts := hμ₀
    y := y
    reads := hy }⟩

variable {I : VirtualInput A R h O}

theorem exists_unique_class (W : VirtualResolution I) : ∃! z, IsVirtualClass W z := by
  have h1 : IsIso (relativeSteenrodMap R (W.T.lift.pushforward R)
      (DR.dualArrow W.res (ModuleCat.of R R)) W.ΘY.hom W.Θ.hom W.pushes d) :=
    steenrodMap_isIso R _ _ W.ΘY W.Θ W.pushes d
  have h2 : IsIso (HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-d)) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) (-d)).map_isIso
      (W.t.hom ≫ W.e.hom)
  exact ((ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-d))).comp
    (ConcreteCategory.bijective_of_isIso (relativeSteenrodMap R (W.T.lift.pushforward R)
      (DR.dualArrow W.res (ModuleCat.of R R)) W.ΘY.hom W.Θ.hom W.pushes d))).existsUnique _

theorem projection (W : VirtualResolution I) : ProjectionStatement W := by
  intro a
  obtain ⟨g, hg, hc⟩ := W.reads
  obtain ⟨c, hc1, hc2⟩ := hc ((DR.relativeFiber W.res).iCycles d a)
  have lhs : DR.projectDerivedDual W.model (ModuleCat.of R R) d
      (DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
        (DR.coefficientZero (ModuleCat.of R R)) (-d) (DR.KHom.mk W.y))
      (HomologicalComplex.homologyMap W.φ d ((DR.relativeFiber W.res).homologyπ d a)) =
      DR.readForm W.y ((DR.relativeFiber W.res).iCycles d a) := by
    have h1 := DR.projection_formula W.model d (ModuleCat.of R R) (DR.HomProduct.cycle W.y) a
    refine h1.trans ?_
    exact congrArg (fun F : DR.HomFamily (DR.relativeFiber W.res)
        (DR.coefficientZero (ModuleCat.of R R)) (-d) =>
      DR.degreeRead (ModuleCat.of R R) d (F d ((DR.relativeFiber W.res).iCycles d a)))
      (DR.HomProduct.cycle_spec W.y)
  rw [lhs, hc2]
  refine congrArg I.τ ?_
  have hx : (VA.Offset.translate d (DR.relativeFiber W.res)).d 0 (0+1)
      (((DR.relativeFiber W.res).XIsoOfEq (add_zero d).symm).hom
        ((DR.relativeFiber W.res).iCycles d a)) = 0 := by
    change (DR.relativeFiber W.res).d (d+0) (d+(0+1))
      (((DR.relativeFiber W.res).XIsoOfEq (add_zero d).symm).hom
        ((DR.relativeFiber W.res).iCycles d a)) = 0
    rw [d_cast (DR.relativeFiber W.res) (add_zero d).symm (show d+1 = d+(0+1) by omega)]
    have z : (DR.relativeFiber W.res).d d (d+1) ((DR.relativeFiber W.res).iCycles d a) = 0 :=
      congrArg (fun f => f a) ((DR.relativeFiber W.res).iCycles_d d (d+1))
    rw [z, map_zero]
  obtain ⟨a', ha'⟩ := DR.HomProduct.lift_exists
    (VA.Offset.translate d (DR.relativeFiber W.res)) 0 _ hx
  have hπ : (VA.translateHomologyIso ((VA.virtualRel A R h).obj (VA.fullSupport X)) d).hom
      ((VA.Offset.translate d ((VA.virtualRel A R h).obj (VA.fullSupport X))).homologyπ 0
        (HomologicalComplex.cyclesMap (VA.Offset.translateMap d W.μ) 0 a')) =
      HomologicalComplex.homologyMap W.μ d ((DR.relativeFiber W.res).homologyπ d a) := by
    have n : HomologicalComplex.homologyMap W.μ d ((DR.relativeFiber W.res).homologyπ d a) =
        ((VA.virtualRel A R h).obj (VA.fullSupport X)).homologyπ d
          (HomologicalComplex.cyclesMap W.μ d a) :=
      congrArg (fun f => f a) (HomologicalComplex.homologyπ_naturality W.μ d)
    rw [n]
    apply translateHomologyIso_cycle
    have e1 : ((VA.virtualRel A R h).obj (VA.fullSupport X)).iCycles d
          (HomologicalComplex.cyclesMap W.μ d a) =
        W.μ.f d ((DR.relativeFiber W.res).iCycles d a) :=
      congrArg (fun f => f a) (HomologicalComplex.cyclesMap_i W.μ d)
    have e2 : (VA.Offset.translate d ((VA.virtualRel A R h).obj (VA.fullSupport X))).iCycles 0
          (HomologicalComplex.cyclesMap (VA.Offset.translateMap d W.μ) 0 a') =
        W.μ.f (d+0) ((VA.Offset.translate d (DR.relativeFiber W.res)).iCycles 0 a') :=
      congrArg (fun f => f a') (HomologicalComplex.cyclesMap_i (VA.Offset.translateMap d W.μ) 0)
    rw [e1, e2, f_cast W.μ (add_zero d), ha', cast_cast]
  have hcyc : HomologicalComplex.cyclesMap g 0 a' = c := by
    apply (ModuleCat.mono_iff_injective _).mp
      (inferInstance : Mono ((VA.vectorMinus R A.lab Finset.univ).iCycles 0))
    have e : (VA.vectorMinus R A.lab Finset.univ).iCycles 0
          (HomologicalComplex.cyclesMap g 0 a') =
        g.f 0 ((VA.Offset.translate d (DR.relativeFiber W.res)).iCycles 0 a') :=
      congrArg (fun f => f a') (HomologicalComplex.cyclesMap_i g 0)
    rw [e, ha', hc1]
  have push : VA.virtualPushClass A R h
        (HomologicalComplex.homologyMap W.μ d ((DR.relativeFiber W.res).homologyπ d a)) =
      HomologicalComplex.homologyMap (VA.virtualPush A R h) 0
        ((VA.Offset.translate d ((VA.virtualRel A R h).obj (VA.fullSupport X))).homologyπ 0
          (HomologicalComplex.cyclesMap (VA.Offset.translateMap d W.μ) 0 a')) := by
    rw [← hπ]
    exact congrArg (fun y => HomologicalComplex.homologyMap (VA.virtualPush A R h) 0 y)
      (congrArg (fun f => f ((VA.Offset.translate d
        ((VA.virtualRel A R h).obj (VA.fullSupport X))).homologyπ 0
          (HomologicalComplex.cyclesMap (VA.Offset.translateMap d W.μ) 0 a')))
        (VA.translateHomologyIso ((VA.virtualRel A R h).obj (VA.fullSupport X)) d).hom_inv_id)
  have comp : HomologicalComplex.homologyMap (VA.virtualPush A R h) 0
        ((VA.Offset.translate d ((VA.virtualRel A R h).obj (VA.fullSupport X))).homologyπ 0
          (HomologicalComplex.cyclesMap (VA.Offset.translateMap d W.μ) 0 a')) =
      HomologicalComplex.homologyMap (VA.Offset.translateMap d W.μ ≫ VA.virtualPush A R h) 0
        ((VA.Offset.translate d (DR.relativeFiber W.res)).homologyπ 0 a') := by
    rw [HomologicalComplex.homologyMap_comp]
    exact congrArg (fun y => HomologicalComplex.homologyMap (VA.virtualPush A R h) 0 y)
      (congrArg (fun f => f a')
        (HomologicalComplex.homologyπ_naturality (VA.Offset.translateMap d W.μ) 0)).symm
  have nat : HomologicalComplex.homologyMap g 0
        ((VA.Offset.translate d (DR.relativeFiber W.res)).homologyπ 0 a') =
      (VA.vectorMinus R A.lab Finset.univ).homologyπ 0 (HomologicalComplex.cyclesMap g 0 a') :=
    congrArg (fun f => f a') (HomologicalComplex.homologyπ_naturality g 0)
  rw [push, comp, ← DR.CompactDual.Resolution.homologyMap_eq_of_homotopic hg 0, nat, hcyc]

end

theorem proved :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) [CompactSpace ↥A.boundary],
      VirtualClassStatement A R h O ∧
        ∀ I : VirtualInput A R h O, ∀ W : VirtualResolution I, ProjectionStatement W := by
  intro R _ X _ _ _ ι _ _ d A h O _
  exact ⟨fun hlo I => ⟨exists_resolution hlo I, fun W => exists_unique_class W⟩,
    fun _ W => projection W⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
