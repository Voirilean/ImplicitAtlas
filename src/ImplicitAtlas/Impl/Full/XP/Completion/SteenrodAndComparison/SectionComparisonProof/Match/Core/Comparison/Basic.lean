import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchCoreStatements
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.PureAugment.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Class
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.Result

/-!
# Comparison-lifting clause of Proposition 5.3.4

For a section atlas `A` (whose boundary is empty), the absolute-to-relative Steenrod map is an
isomorphism in every degree. Comparing any two virtual resolutions via their K-projective lifts
`μ₀` to `kCech (degreeZero (virtualRel A ℚ h'))` and `Naturality.class_naturality` shows that the
virtual class vanishes for one resolution iff it vanishes for the other. Adjusting the canonical
model comparison `Model.sectionModel` at degree `n - r` by a `ℚ`-linear automorphism carrying
`C₀.κ (n - r) z_loc` to `D.canonical.κ (n - r) D.z_loc` yields the required comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Comparison

/-! ### 1. Empty boundary implies `steenrodToRelative` is an isomorphism -/

private theorem transportComplex_subsingleton_of_isEmpty {Y : Type} [TopologicalSpace Y]
    [IsEmpty Y] {P : Pieces Y} (F : NerveTransport ℚ P) (m : ℤ) :
    Subsingleton ((transportComplex ℚ F).X m) := by
  have hface : ∀ p : ℕ, IsEmpty (nerveFaces P p) := fun p =>
    ⟨fun S => let ⟨y, _⟩ := S.2.2; isEmptyElim y⟩
  have hgrp : ∀ p : ℕ, Subsingleton (transportGroup ℚ F p) := fun p => by
    haveI := hface p
    exact ⟨fun a b => by ext S; exact isEmptyElim S⟩
  match m with
  | .ofNat 0 => exact hgrp 0
  | .ofNat (k + 1) => exact inferInstanceAs (Subsingleton (Fin 0 → ℚ))
  | .negSucc p => exact hgrp (p + 1)

private theorem localSteenrod_homology_subsingleton_of_isEmpty {Y : Type} [TopologicalSpace Y]
    [IsEmpty Y] (A : AdaptedPartition ℚ Y) (m : ℤ) :
    Subsingleton ((localSteenrod ℚ A).homology m) := by
  have hX : Subsingleton ((localSteenrod ℚ A).X m) := by
    refine ⟨fun a b => ?_⟩
    funext q σ
    exact (transportComplex_subsingleton_of_isEmpty (A.transport (σ 0)) (m - q)).elim _ _
  have hcyc : Subsingleton ((localSteenrod ℚ A).cycles m) := by
    refine ⟨fun a b => ?_⟩
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono ((localSteenrod ℚ A).iCycles m))
    exact hX.elim _ _
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((localSteenrod ℚ A).homologyπ m)) a
  obtain ⟨b', rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((localSteenrod ℚ A).homologyπ m)) b
  exact congrArg _ (hcyc.elim a' b')

private theorem steenrodToRelative_isIso_of_isEmpty {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [IsEmpty Y] {AY : AdaptedPartition ℚ Y} {AX : AdaptedPartition ℚ X}
    {f : C(Y, X)} {src : AX.Refines →o AY.Refines} (L : LocalLift ℚ AY AX f src) (k : ℤ) :
    IsIso (steenrodToRelative ℚ (L.pushforward ℚ) k) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y hxy
    have h0 : steenrodToRelative ℚ (L.pushforward ℚ) k (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    obtain ⟨_, ex⟩ := steenrod_exact_absolute ℚ (L.pushforward ℚ) k
    obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex (x - y) h0
    haveI := localSteenrod_homology_subsingleton_of_isEmpty AY (-k)
    have hu0 : u = 0 := Subsingleton.elim u 0
    rw [hu0, map_zero] at hu
    exact sub_eq_zero.mp hu.symm
  · intro z
    obtain ⟨_, ex⟩ := steenrod_exact_relative ℚ (L.pushforward ℚ) k
    haveI := localSteenrod_homology_subsingleton_of_isEmpty AY (-(k - 1))
    have hz : steenrodConnecting ℚ (L.pushforward ℚ) k z = 0 := Subsingleton.elim _ _
    exact (ShortComplex.moduleCat_exact_iff _).mp ex z hz

/-! ### 2. Uniqueness of obstruction trace and zero-equivalence of virtual classes -/

private theorem obstructionTrace_eq {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (h : GA.UnitsAt L ℚ)
    {τ₁ τ₂ : (VA.vectorMinus ℚ L Finset.univ).homology 0 →ₗ[ℚ] ℚ}
    (h₁ : VA.IsObstructionTrace ℚ L τ₁) (h₂ : VA.IsObstructionTrace ℚ L τ₂) :
    ∀ x, τ₁ x = τ₂ x := by
  obtain ⟨⟨w, hw, _⟩, hfree, _⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass ℚ ι L Finset.univ h
  intro x
  let eIso := (VA.vectorChains ℚ L Finset.univ).extendHomologyIso
    (chainIndex (GA.dimE L Finset.univ : ℤ)) (VA.vector_top_index L)
  obtain ⟨c, hc⟩ := (hfree w hw).2 (eIso.hom.hom x)
  have hx : x = c • VA.vectorTop ℚ L w := by
    have h1 : eIso.inv.hom (eIso.hom.hom x) = x :=
      ConcreteCategory.congr_hom eIso.hom_inv_id x
    rw [← h1, ← hc]
    exact map_smul eIso.inv.hom c w
  rw [hx, map_smul, map_smul, h₁ w hw, h₂ w hw]

private theorem shiftEquiv_mk_zero (P D : DR.Cochains ℚ) (q : ℤ) :
    DR.HomProduct.shiftEquiv P D q (DR.KHom.mk 0) = 0 := by
  change (DR.derivedHomComplex P D).homologyπ q (DR.HomProduct.cycle (0 : P ⟶ HA.shiftComplex D q)) = 0
  have hcyc : DR.HomProduct.cycle (0 : P ⟶ HA.shiftComplex D q) = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp
      (inferInstance : Mono ((DR.derivedHomComplex P D).iCycles q))
    rw [DR.HomProduct.cycle_spec, map_zero]
    rfl
  rw [hcyc, map_zero]

private theorem isVirtualClass_eq_zero_iff {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
    {h : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I : VirtualInput A ℚ h O} (W : VirtualResolution I)
    {z : ↥(relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) d)} (hV : IsVirtualClass W z) :
    z = 0 ↔ DR.KHom.mk W.y = DR.KHom.mk 0 := by
  let f₁ := relativeSteenrodMap ℚ (W.T.lift.pushforward ℚ)
    (DR.dualArrow W.res (ModuleCat.of ℚ ℚ)) W.ΘY.hom W.Θ.hom W.pushes d
  let f₂ := HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-d)
  haveI : IsIso f₁ := VirtualClass.steenrodMap_isIso ℚ _ _ W.ΘY W.Θ W.pushes d
  haveI : IsIso f₂ :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) (-d)).map_isIso
      (W.t.hom ≫ W.e.hom)
  have hinj : Function.Injective (fun u => f₂ (f₁ u)) :=
    (ConcreteCategory.bijective_of_isIso f₂).1.comp (ConcreteCategory.bijective_of_isIso f₁).1
  have h0 : f₂ (f₁ 0) = 0 := by rw [map_zero, map_zero]
  have hV' : f₂ (f₁ z) = DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
      (DR.coefficientZero (ModuleCat.of ℚ ℚ)) (-d) (DR.KHom.mk W.y) := hV
  constructor
  · intro hz
    have h1 : (0 : _) = DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
        (DR.coefficientZero (ModuleCat.of ℚ ℚ)) (-d) (DR.KHom.mk W.y) := by
      rw [← h0, ← hz]
      exact hV'
    exact (DR.HomProduct.shiftEquiv _ _ _).injective (h1.symm.trans (shiftEquiv_mk_zero _ _ _).symm)
  · intro hy
    apply hinj
    have h1 : DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
        (DR.coefficientZero (ModuleCat.of ℚ ℚ)) (-d) (DR.KHom.mk W.y) = 0 := by
      rw [hy]
      exact shiftEquiv_mk_zero _ _ _
    exact hV'.trans (h1.trans h0.symm)

private theorem mu0_quasi {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
    {h : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I : VirtualInput A ℚ h O} (W : VirtualResolution I) :
    HA.isQuasiIso W.μ₀ := by
  haveI : CompactSpace ↥I.pair.Y := inferInstanceAs (CompactSpace ↥A.boundary)
  haveI : IsIso (kMap I.j) :=
    VirtualClass.kMap_isIso I.j fun K => VirtualClass.single_isIso _ (I.identifies.1 K)
  have hq : HA.isQuasiIso (kMap I.j ≫
      toFiber (DR.closedRestriction I.pair) (kMap (VirtualClass.relMap O I.pair))
        (VirtualClass.rel_vanishes O I.pair)) := fun q => by
    haveI : IsIso (HomologicalComplex.homologyMap (kMap I.j) q) :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) q).map_isIso
        (kMap I.j)
    rw [HomologicalComplex.homologyMap_comp]
    exact (VirtualClass.rel_quasi O I.pair q).comp
      (asIso (HomologicalComplex.homologyMap (kMap I.j) q)).toLinearEquiv.bijective
  intro q
  have e := DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.lifts q
  rw [HomologicalComplex.homologyMap_comp] at e
  have hb : Function.Bijective (HomologicalComplex.homologyMap W.μ₀ q ≫
      HomologicalComplex.homologyMap (kMap I.j ≫
        toFiber (DR.closedRestriction I.pair) (kMap (VirtualClass.relMap O I.pair))
          (VirtualClass.rel_vanishes O I.pair)) q) := by
    rw [← e]
    exact W.quasi q
  exact (Function.Bijective.of_comp_iff' (hq q) _).mp hb

private theorem class_factors_between {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
    {h : GA.UnitsAt A.lab ℚ} {O₁ O₂ : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I₁ : VirtualInput A ℚ h O₁} {I₂ : VirtualInput A ℚ h O₂}
    (W₁ : VirtualResolution I₁) (W₂ : VirtualResolution I₂) :
    ∃ a : DR.relativeFiber W₂.res ⟶ DR.relativeFiber W₁.res,
      DR.KHom.mk W₂.y = DR.KHom.mk (a ≫ W₁.y) := by
  obtain ⟨a, ha⟩ := DR.KProjective.lift_chain_map W₂.projective W₁.μ₀ (mu0_quasi W₁) W₂.μ₀
  have hμ : DR.Homotopic (a ≫ W₁.μ) (W₂.μ ≫ 𝟙 _) := by
    rw [Category.comp_id]
    apply DR.KHom.mk_eq_mk.1
    refine DR.KProjective.comp_quasiIso_injective W₂.projective _
      (LiftedChoices.Independence.PureAugment.proved ℚ A h O₁ I₁) ?_
    rw [DR.KHom.comp_mk, DR.KHom.comp_mk, DR.KHom.mk_eq_mk]
    have e1 : DR.Homotopic ((a ≫ W₁.μ) ≫ kAug (VA.virtualRel A ℚ h) ≫
          kMap (HA.CompactCech.truncArrow (VA.virtualRel A ℚ h)))
        ((a ≫ W₁.μ₀) ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h))) := by
      rw [Category.assoc, Category.assoc]
      exact (DR.homotopic_refl a).comp (DR.homotopic_symm W₁.augments)
    have e2 : DR.Homotopic
        ((a ≫ W₁.μ₀) ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h)))
        (W₂.μ₀ ≫ kMap (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h))) :=
      ha.comp (DR.homotopic_refl _)
    exact DR.homotopic_trans e1 (DR.homotopic_trans e2 W₂.augments)
  have hpush : DR.Homotopic
      (VA.Offset.translateMap d (𝟙 ((VA.virtualRel A ℚ h).obj (VA.fullSupport X))) ≫
        VA.virtualPush A ℚ h)
      (VA.virtualPush A ℚ h ≫ 𝟙 (VA.vectorMinus ℚ A.lab Finset.univ)) := by
    have hid : VA.Offset.translateMap d (𝟙 ((VA.virtualRel A ℚ h).obj (VA.fullSupport X))) =
        𝟙 _ := by
      apply HomologicalComplex.hom_ext
      intro i
      rfl
    rw [hid, Category.id_comp, Category.comp_id]
    exact DR.homotopic_refl _
  have hτ : ∀ x, I₁.τ
      (HomologicalComplex.homologyMap (𝟙 (VA.vectorMinus ℚ A.lab Finset.univ)) 0 x) = I₂.τ x :=
    fun x => by
      rw [HomologicalComplex.homologyMap_id]
      exact obstructionTrace_eq A.lab h I₁.trace I₂.trace x
  exact ⟨a, Naturality.class_naturality W₁ W₂ (𝟙 _) (𝟙 _) a hpush hτ hμ⟩

private theorem khom_zero_iff {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
    {h : GA.UnitsAt A.lab ℚ} {O₁ O₂ : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I₁ : VirtualInput A ℚ h O₁} {I₂ : VirtualInput A ℚ h O₂}
    (W₁ : VirtualResolution I₁) (W₂ : VirtualResolution I₂) :
    DR.KHom.mk W₁.y = DR.KHom.mk 0 ↔ DR.KHom.mk W₂.y = DR.KHom.mk 0 := by
  have imp : ∀ {O₁ O₂ : GA.OrientationSystem X ℚ} {I₁ : VirtualInput A ℚ h O₁}
      {I₂ : VirtualInput A ℚ h O₂} (W₁ : VirtualResolution I₁) (W₂ : VirtualResolution I₂),
      DR.KHom.mk W₁.y = DR.KHom.mk 0 → DR.KHom.mk W₂.y = DR.KHom.mk 0 := by
    intro O₁ O₂ I₁ I₂ W₁ W₂ h1
    obtain ⟨a, ha⟩ := class_factors_between W₁ W₂
    rw [ha, DR.KHom.mk_eq_mk]
    have h1' : DR.Homotopic W₁.y 0 := DR.KHom.mk_eq_mk.1 h1
    have h2 : DR.Homotopic (a ≫ W₁.y) (a ≫ 0) := (DR.homotopic_refl a).comp h1'
    rwa [Limits.comp_zero] at h2
  exact ⟨imp W₁ W₂, imp W₂ W₁⟩

/-! ### 3. Linear automorphism of a `ℚ`-vector space sending `u` to `v` -/

private theorem exists_linearEquiv_send {V : Type} [AddCommGroup V] [Module ℚ V]
    (u v : V) (huv : u = 0 ↔ v = 0) : ∃ φ : V ≃ₗ[ℚ] V, φ u = v := by
  rcases Classical.em (u = 0) with hu | hu
  · exact ⟨LinearEquiv.refl ℚ V, by rw [hu, huv.mp hu]; rfl⟩
  · have hv : v ≠ 0 := fun h => hu (huv.mpr h)
    rcases Classical.em (∃ c : ℚ, v = c • u) with hdep | hdep
    · obtain ⟨c, rfl⟩ := hdep
      have hc : c ≠ 0 := fun h => hv (by rw [h, zero_smul])
      let φ : V ≃ₗ[ℚ] V := LinearEquiv.ofLinear
        (c • (LinearMap.id : V →ₗ[ℚ] V))
        (c⁻¹ • (LinearMap.id : V →ₗ[ℚ] V))
        (by ext x; simp [smul_smul, inv_mul_cancel₀ hc])
        (by ext x; simp [smul_smul, mul_inv_cancel₀ hc])
      exact ⟨φ, rfl⟩
    · let S : Submodule ℚ V := Submodule.span ℚ ({u, v} : Set V)
      have huS : u ∈ S := Submodule.subset_span (Set.mem_insert u {v})
      have hvS : v ∈ S := Submodule.subset_span (Set.mem_insert_of_mem u rfl)
      let φS : (ℚ × ℚ) →ₗ[ℚ] S :=
        { toFun := fun p => ⟨p.1 • u + p.2 • v,
            S.add_mem (S.smul_mem p.1 huS) (S.smul_mem p.2 hvS)⟩
          map_add' := fun p q => by
            ext; simp [add_smul]; abel
          map_smul' := fun r p => by
            ext; simp [smul_add, smul_smul] }
      have hφS_inj : Function.Injective φS := by
        intro p q hpq
        have hsum : (p.1 - q.1) • u + (p.2 - q.2) • v = 0 := by
          have hval : p.1 • u + p.2 • v = q.1 • u + q.2 • v := congrArg Subtype.val hpq
          rw [sub_smul, sub_smul]
          calc p.1 • u - q.1 • u + (p.2 • v - q.2 • v)
              = (p.1 • u + p.2 • v) - (q.1 • u + q.2 • v) := by abel
            _ = 0 := sub_eq_zero.mpr hval
        have h2 : p.2 - q.2 = 0 := by
          by_contra hne
          apply hdep
          refine ⟨-(p.2 - q.2)⁻¹ * (p.1 - q.1), ?_⟩
          have h3 : (p.2 - q.2) • v = -((p.1 - q.1) • u) := eq_neg_of_add_eq_zero_right hsum
          calc v = (p.2 - q.2)⁻¹ • ((p.2 - q.2) • v) := (inv_smul_smul₀ hne v).symm
            _ = (p.2 - q.2)⁻¹ • -((p.1 - q.1) • u) := by rw [h3]
            _ = (-(p.2 - q.2)⁻¹ * (p.1 - q.1)) • u := by
                rw [smul_neg, smul_smul, neg_mul, neg_smul]
        have h1 : p.1 - q.1 = 0 := by
          rw [h2, zero_smul, add_zero] at hsum
          exact (smul_eq_zero.mp hsum).resolve_right hu
        exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
      have hφS_surj : Function.Surjective φS := by
        intro ⟨x, hx⟩
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
        exact ⟨(a, b), Subtype.ext hab⟩
      let eS : (ℚ × ℚ) ≃ₗ[ℚ] S := LinearEquiv.ofBijective φS ⟨hφS_inj, hφS_surj⟩
      let swapPair : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
        { toFun := fun p => (p.2, p.1)
          invFun := fun p => (p.2, p.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let swapS : S ≃ₗ[ℚ] S := eS.symm.trans (swapPair.trans eS)
      obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
      let eProd : (↥S × ↥T) ≃ₗ[ℚ] V := Submodule.prodEquivOfIsCompl S T hT
      let swapProd : (↥S × ↥T) ≃ₗ[ℚ] (↥S × ↥T) :=
        { toFun := fun p => (swapS p.1, p.2)
          invFun := fun p => (swapS.symm p.1, p.2)
          left_inv := fun p => Prod.ext (swapS.symm_apply_apply p.1) rfl
          right_inv := fun p => Prod.ext (swapS.apply_symm_apply p.1) rfl
          map_add' := fun p q => Prod.ext (swapS.map_add p.1 q.1) rfl
          map_smul' := fun r p => Prod.ext (swapS.map_smul r p.1) rfl }
      let φ : V ≃ₗ[ℚ] V := eProd.symm.trans (swapProd.trans eProd)
      refine ⟨φ, ?_⟩
      have hu_eq : eProd (eS (1, 0), 0) = u := by
        change (eS (1, 0) : V) + (0 : T).val = u
        change (1 : ℚ) • u + (0 : ℚ) • v + 0 = u
        simp
      have hv_eq : eProd (eS (0, 1), 0) = v := by
        change (eS (0, 1) : V) + (0 : T).val = v
        change (0 : ℚ) • u + (1 : ℚ) • v + 0 = v
        simp
      rw [← hu_eq]
      change eProd (swapS (eProd.symm (eProd (eS (1, 0), 0))).1,
        (eProd.symm (eProd (eS (1, 0), 0))).2) = v
      rw [eProd.symm_apply_apply]
      have hswap : swapS (eS (1, 0)) = eS (0, 1) := by
        change eS (swapPair (eS.symm (eS (1, 0)))) = eS (0, 1)
        rw [eS.symm_apply_apply]
        rfl
      rw [hswap]
      exact hv_eq

/-! ### 4. Adjusting a `SectionModelComparison` at a single degree -/

section Adjust

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] [Fintype ι]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
  [CompactSpace ↥A.toGA.boundary]
  (h' : GA.UnitsAt A.toGA.lab ℚ) (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
  (I' : VirtualInput A.toGA ℚ h' O') (W : VirtualResolution I')

private def adjustComparison (C₀ : SectionModelComparison s A h' O' I' W) (k₀ : ℤ)
    (φ : ↥(SteenrodH ℚ ↥(VFC.zeros s) k₀) ≃ₗ[ℚ] ↥(SteenrodH ℚ ↥(VFC.zeros s) k₀))
    (hiso : ∀ k, IsIso (steenrodToRelative ℚ (W.T.lift.pushforward ℚ) k)) :
    SectionModelComparison s A h' O' I' W :=
  let κ' : (k : ℤ) → (localSteenrod ℚ W.S.B).homology (-k) ⟶ SteenrodH ℚ ↥(VFC.zeros s) k :=
    fun k =>
      if hk : k = k₀ then
        C₀.κ k ≫ eqToHom (congrArg (SteenrodH ℚ ↥(VFC.zeros s)) hk) ≫
          ModuleCat.ofHom φ.toLinearMap ≫
          eqToHom (congrArg (SteenrodH ℚ ↥(VFC.zeros s)) hk.symm)
      else C₀.κ k
  { κ := κ'
    κrel := fun k =>
      letI := hiso k
      inv (steenrodToRelative ℚ (W.T.lift.pushforward ℚ) k) ≫ κ' k ≫
        steenrodChainsToRelative ℚ A.toGA.boundary k
    iso := fun k => by
      dsimp only [κ']
      split_ifs with hk
      · haveI := C₀.iso k
        haveI : IsIso (ModuleCat.ofHom φ.toLinearMap) :=
          (ConcreteCategory.isIso_iff_bijective _).mpr φ.bijective
        infer_instance
      · exact C₀.iso k
    toRelative := fun k => by
      haveI := hiso k
      simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp] }

private theorem adjustComparison_apply_self (C₀ : SectionModelComparison s A h' O' I' W) (k₀ : ℤ)
    (φ : ↥(SteenrodH ℚ ↥(VFC.zeros s) k₀) ≃ₗ[ℚ] ↥(SteenrodH ℚ ↥(VFC.zeros s) k₀))
    (hiso : ∀ k, IsIso (steenrodToRelative ℚ (W.T.lift.pushforward ℚ) k))
    (z : ↥((localSteenrod ℚ W.S.B).homology (-k₀))) :
    (adjustComparison s A h' O' I' W C₀ k₀ φ hiso).κ k₀ z = φ (C₀.κ k₀ z) := by
  change (if hk : k₀ = k₀ then
      C₀.κ k₀ ≫ eqToHom (congrArg (SteenrodH ℚ ↥(VFC.zeros s)) hk) ≫
        ModuleCat.ofHom φ.toLinearMap ≫
        eqToHom (congrArg (SteenrodH ℚ ↥(VFC.zeros s)) hk.symm)
    else C₀.κ k₀) z = φ (C₀.κ k₀ z)
  rw [dif_pos rfl]
  simp

end Adjust

/-! ### 5. Main theorem -/

theorem proved : SectionMatchComparisonAll := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor hcompact hpert d hdr D
    l O' θ e hst hcf hci h' I' hI W z_rel hV
  haveI : IsEmpty ↥A.toGA.boundary := ⟨fun x => x.2⟩
  haveI : IsEmpty ↥I'.pair.Y := inferInstanceAs (IsEmpty ↥A.toGA.boundary)
  haveI : IsEmpty ↥D.I'.pair.Y := inferInstanceAs (IsEmpty ↥A.toGA.boundary)
  have hiso : ∀ k : ℤ, IsIso (steenrodToRelative ℚ (W.T.lift.pushforward ℚ) k) := fun k =>
    steenrodToRelative_isIso_of_isEmpty W.T.lift k
  have hisoD : ∀ k : ℤ, IsIso (steenrodToRelative ℚ (D.W.T.lift.pushforward ℚ) k) := fun k =>
    steenrodToRelative_isIso_of_isEmpty D.W.T.lift k
  haveI := hiso ((n : ℤ) - r)
  haveI := hisoD ((n : ℤ) - r)
  let z_loc : ↥((localSteenrod ℚ W.S.B).homology (-((n : ℤ) - r))) :=
    inv (steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r)) z_rel
  have hlift : steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r) z_loc = z_rel :=
    ConcreteCategory.congr_hom
      (IsIso.inv_hom_id (steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r))) z_rel
  obtain ⟨C₀⟩ := Model.proved B n r E oB oE ι s A hor hcompact hpert d hdr l O' θ e hst hcf hci
    h' I' hI W
  have hh : h' = D.h' := Subsingleton.elim h' D.h'
  have hzero : z_rel = 0 ↔ D.z_rel = 0 := by
    rw [isVirtualClass_eq_zero_iff W hV, isVirtualClass_eq_zero_iff D.W D.hV]
    cases hh
    exact khom_zero_iff W D.W
  have hzloc_zero : z_loc = 0 ↔ z_rel = 0 := by
    constructor
    · intro h0
      rw [← hlift, h0, map_zero]
    · intro h0
      exact (ConcreteCategory.bijective_of_isIso
        (steenrodToRelative ℚ (W.T.lift.pushforward ℚ) ((n : ℤ) - r))).1
        (hlift.trans (h0.trans (map_zero _).symm))
  have hDzloc_zero : D.z_loc = 0 ↔ D.z_rel = 0 := by
    constructor
    · intro h0
      rw [← D.hlift, h0, map_zero]
    · intro h0
      exact (ConcreteCategory.bijective_of_isIso
        (steenrodToRelative ℚ (D.W.T.lift.pushforward ℚ) ((n : ℤ) - r))).1
        (D.hlift.trans (h0.trans (map_zero _).symm))
  have hu_zero : C₀.κ ((n : ℤ) - r) z_loc = 0 ↔ z_loc = 0 := by
    haveI := C₀.iso ((n : ℤ) - r)
    exact ⟨fun h0 => (ConcreteCategory.bijective_of_isIso (C₀.κ ((n : ℤ) - r))).1
      (h0.trans (map_zero _).symm), fun h0 => by rw [h0, map_zero]⟩
  have hv_zero : D.canonical.κ ((n : ℤ) - r) D.z_loc = 0 ↔ D.z_loc = 0 := by
    haveI := D.canonical.iso ((n : ℤ) - r)
    exact ⟨fun h0 => (ConcreteCategory.bijective_of_isIso (D.canonical.κ ((n : ℤ) - r))).1
      (h0.trans (map_zero _).symm), fun h0 => by rw [h0, map_zero]⟩
  have huv : C₀.κ ((n : ℤ) - r) z_loc = 0 ↔ D.canonical.κ ((n : ℤ) - r) D.z_loc = 0 :=
    hu_zero.trans (hzloc_zero.trans (hzero.trans (hDzloc_zero.symm.trans hv_zero.symm)))
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_send (C₀.κ ((n : ℤ) - r) z_loc)
    (D.canonical.κ ((n : ℤ) - r) D.z_loc) huv
  refine ⟨adjustComparison s A h' O' I' W C₀ ((n : ℤ) - r) φ hiso, z_loc, hlift, ?_⟩
  rw [adjustComparison_apply_self, hφ]
  unfold SectionMatchChoice.z castSteenrodH
  rw [cast_cast, cast_eq]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Comparison
end
