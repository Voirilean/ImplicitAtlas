import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CylInto
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.SplitVFC

/-!
# Čech cohomology naturality for the homotopy case (Pardon §5.3, (5.3.3))

* Invertibility of `VA.vanishingIncl O ∅` on compact Čech cohomology.
* Construction of the comparison sheaf map `ψ~ : homOrientation U ⟶ cylInto_* O~` from
  `IsCylStalkComparison`.
* Naturality of `HA.CompactCech.IsOpenCompactComparison` with `VA.PushCorresponds` along
  continuous maps between compact Hausdorff spaces, and with sheaf morphisms on the same space.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Invertibility of `vanishingIncl` on an empty boundary -/

section VanishingEmpty

variable {X R : Type} [TopologicalSpace X] [CommRing R]

/-- Inverse of `VA.vanishingIncl O B` when `B = ∅`. -/
def vanishingEmptyInv (O : GA.OrientationSystem X R) (B : Set X) (hB : B = ∅) :
    O.openModule.Hom (VA.vanishingOpen O B) where
  app U := ModuleCat.ofHom
    { toFun := fun a => ⟨a, fun _ _ hx => by rw [hB] at hx; exact hx.elim⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

theorem vanishingIncl_comp_emptyInv (O : GA.OrientationSystem X R) (B : Set X) (hB : B = ∅) :
    VA.vanishingIncl O B ≫ vanishingEmptyInv O B hB = 𝟙 (VA.vanishingOpen O B).diagram := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

theorem emptyInv_comp_vanishingIncl (O : GA.OrientationSystem X R) (B : Set X) (hB : B = ∅) :
    vanishingEmptyInv O B hB ≫ VA.vanishingIncl O B = 𝟙 O.openModule.diagram := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

theorem moduleKArrow_comp {F G H : HA.CompactModule R X}
    (u : F.Hom G) (v : G.Hom H) :
    HA.KArrow.comp (HA.CompactCech.moduleKArrow u) (HA.CompactCech.moduleKArrow v) =
      HA.CompactCech.moduleKArrow (u ≫ v) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (u.app (op K)) ≫
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (v.app (op K)) =
    (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (u.app (op K) ≫ v.app (op K))
  rw [CategoryTheory.Functor.map_comp]

theorem moduleKArrow_id (F : HA.CompactModule R X) :
    HA.CompactCech.moduleKArrow (𝟙 F.diagram) = HA.KArrow.id (HA.CompactCech.moduleKComplex F) := by
  refine HA.KArrow.ext _ _ fun K => ?_
  change (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (𝟙 (F.obj K)) = 𝟙 _
  rw [CategoryTheory.Functor.map_id]

theorem alphaToCompactMap_id (F : HA.OpenModule R X) :
    HA.alphaToCompactMap (𝟙 F.diagram) = 𝟙 (HA.alphaToCompact F).diagram := by
  apply NatTrans.ext
  funext K
  change HA.aroundStalkMap (𝟙 F.diagram) K.unop.1 = 𝟙 _
  exact HA.aroundStalkMap_id F K.unop.1

theorem coefficient_id [CompactSpace X] [T2Space X] (F : HA.KComplex R X) (q : ℤ) :
    HA.coefficient (HA.KArrow.id F) q = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine DirectSum.induction_on y (by simp) (fun U z => ?_) (fun a b ha hb => ?_)
  · change HA.coefficient (HA.KArrow.id F) q
        ((HA.CompactCech.refinementRelations F q).mkQ (HA.CompactCech.coverIn F q U.2 z)) =
      (HA.CompactCech.refinementRelations F q).mkQ (HA.CompactCech.coverIn F q U.2 z)
    rw [HA.CompactCech.cechHMap_in]
    congr 2
    have hcech : HA.CompactCech.cechCoeffMap U.2 (HA.KArrow.id F) = 𝟙 _ := by
      apply HomologicalComplex.Hom.ext
      funext i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      funext p T
      rfl
    rw [hcech, HomologicalComplex.homologyMap_id]
    rfl
  · simp only [Submodule.Quotient.mk_add, map_add, ha, hb]

theorem coefficient_comp [CompactSpace X] [T2Space X] {F G H : HA.KComplex R X}
    (u : HA.KArrow F G) (v : HA.KArrow G H) (q : ℤ) :
    HA.coefficient (HA.KArrow.comp u v) q = (HA.coefficient v q).comp (HA.coefficient u q) := by
  classical
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine DirectSum.induction_on y (by simp) (fun U z => ?_) (fun a b ha hb => ?_)
  · change HA.coefficient (HA.KArrow.comp u v) q
        ((HA.CompactCech.refinementRelations F q).mkQ (HA.CompactCech.coverIn F q U.2 z)) =
      HA.coefficient v q (HA.coefficient u q
        ((HA.CompactCech.refinementRelations F q).mkQ (HA.CompactCech.coverIn F q U.2 z)))
    rw [HA.CompactCech.cechHMap_in, HA.CompactCech.cechHMap_in, HA.CompactCech.cechHMap_in]
    congr 2
    have hcech : HA.CompactCech.cechCoeffMap U.2 (HA.KArrow.comp u v) =
        HA.CompactCech.cechCoeffMap U.2 u ≫ HA.CompactCech.cechCoeffMap U.2 v := by
      apply HomologicalComplex.Hom.ext
      funext i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      funext p T
      rfl
    rw [hcech, HomologicalComplex.homologyMap_comp]
    rfl
  · simp only [Submodule.Quotient.mk_add, map_add, ha, hb]

theorem vanishingIncl_bijective [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) (B : Set X) (hB : B = ∅) (q : ℤ) :
    Function.Bijective
      (HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl O B))) q) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (vanishingEmptyInv O B hB))) q, ?_, ?_⟩
  · intro x
    have h := LinearMap.congr_fun (coefficient_comp
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.vanishingIncl O B)))
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingEmptyInv O B hB))) q) x
    rw [moduleKArrow_comp, ← HA.alphaToCompactMap_comp, vanishingIncl_comp_emptyInv O B hB,
      alphaToCompactMap_id, moduleKArrow_id, coefficient_id] at h
    exact h.symm
  · intro x
    have h := LinearMap.congr_fun (coefficient_comp
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingEmptyInv O B hB)))
      (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.vanishingIncl O B))) q) x
    rw [moduleKArrow_comp, ← HA.alphaToCompactMap_comp, emptyInv_comp_vanishingIncl O B hB,
      alphaToCompactMap_id, moduleKArrow_id, coefficient_id] at h
    exact h.symm

/-- Linear equivalence `Ȟ^q(X; o_{X rel B}) ≃ₗ Ȟ^q(X; o_X)` when `B = ∅`. -/
def vanishingEmptyEquiv [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) (B : Set X) (hB : B = ∅) (q : ℤ) :
    HA.compactCechH (VA.orientationComplex O B) q ≃ₗ[R]
      HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) q :=
  LinearEquiv.ofBijective _ (vanishingIncl_bijective O B hB q)

theorem vanishingEmptyEquiv_apply [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) (B : Set X) (hB : B = ∅) (q : ℤ)
    (a : HA.compactCechH (VA.orientationComplex O B) q) :
    vanishingEmptyEquiv O B hB q a =
      HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl O B))) q a := rfl

end VanishingEmpty

/-! ## Comparison sheaf map on the cylinder zero set -/

section CylComparison

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-- Construction of `ψ~ : (o_B ⊗ o_E^∨)|_U → (cylInto)_* o_{X~}` from `IsCylStalkComparison`. -/
theorem exists_cylComparisonHom [T2Space B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (O : GA.OrientationSystem ↥(famZeros S) R)
    (θ : CylFibreComparison R S O) (hθ : IsCylStalkComparison R S O θ)
    (U : Opens B) (hSU : ∀ q : ↥(famZeros S), q.val.1 ∈ U) :
    ∃ ψ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (cylInto S U hSU) O.openModule),
      ∀ (V : Opens U) (σ : homFamilies R n r (E := E) (openIncl U) V)
        (z : ↥(famZeros S)) (hz : cylInto S U hSU z ∈ V),
        θ z (HA.openGerm O.openModule (preOpen (cylInto S U hSU) V) z hz
          ((ψ.app (op V)).hom σ)) = σ.1 ⟨cylInto S U hSU z, hz⟩ := by
  let g : ∀ (V : Opens U) (σ : homFamilies R n r (E := E) (openIncl U) V),
      HA.GermFamily O.openModule (preOpen (cylInto S U hSU) V) := fun V σ z =>
    (θ z.1).symm (σ.1 ⟨cylInto S U hSU z.1, z.2⟩)
  have rep : ∀ V σ, HA.LocallyRepresented O.openModule (preOpen (cylInto S U hSU) V)
      (g V σ) := by
    intro V σ z₀
    let V' : Opens B := ⟨Subtype.val '' (V : Set U), U.2.isOpenMap_subtype_val _ V.2⟩
    have hsub : ∀ b ∈ V', b ∈ U := by
      rintro _ ⟨u, _, rfl⟩
      exact u.2
    have hmem : ∀ b : V', (⟨b.1, hsub b.1 b.2⟩ : U) ∈ V := by
      rintro ⟨_, u, hu, rfl⟩
      exact hu
    let φ : C(V', V) :=
      ⟨fun b => ⟨⟨b.1, hsub b.1 b.2⟩, hmem b⟩,
        (continuous_subtype_val.subtype_mk (fun b : V' => hsub b.1 b.2)).subtype_mk hmem⟩
    have hσ' : IsHomFamily R n r (E := E) (ContinuousMap.id B) V' (fun b => σ.1 (φ b)) := by
      intro e _ e' _ b₀ h h'
      obtain ⟨f, hf⟩ := σ.2 e e' (φ b₀) h h'
      exact ⟨f, φ.continuous.continuousAt.eventually hf⟩
    have hz₀ : z₀.1.val.1 ∈ V' := ⟨_, z₀.2, rfl⟩
    obtain ⟨W, hWV, hzW, a, ha⟩ := hθ V' ⟨_, hσ'⟩ z₀.1 hz₀
    refine ⟨preOpen (cylZeroBase S) W, hzW, a, fun y hy => ?_⟩
    show (θ y.1).symm (σ.1 ⟨cylInto S U hSU y.1, y.2⟩) = _
    rw [LinearEquiv.symm_apply_eq]
    exact (ha y.1 hy).symm
  let G : ∀ V : Opens U, homFamilies R n r (E := E) (openIncl U) V →ₗ[R]
      HA.germSections O.openModule (preOpen (cylInto S U hSU) V) := fun V =>
    { toFun := fun σ => ⟨g V σ, rep V σ⟩
      map_add' := fun σ τ => Subtype.ext (funext fun z => map_add (θ z.1).symm _ _)
      map_smul' := fun a σ => Subtype.ext (funext fun z => map_smul (θ z.1).symm _ _) }
  let bij := fun V : Opens U => LinearEquiv.ofBijective
    (HA.germFamilyMap O.openModule (preOpen (cylInto S U hSU) V))
    (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf _)
  have germ_eq : ∀ (V : Opens U) (σ : homFamilies R n r (E := E) (openIncl U) V)
      (z : ↥(famZeros S)) (hz : cylInto S U hSU z ∈ V),
      HA.openGerm O.openModule (preOpen (cylInto S U hSU) V) z hz ((bij V).symm (G V σ)) =
        (θ z).symm (σ.1 ⟨cylInto S U hSU z, hz⟩) := by
    intro V σ z hz
    have h := (bij V).apply_symm_apply (G V σ)
    exact congrFun (congrArg Subtype.val h) ⟨z, hz⟩
  refine ⟨{ app := fun V => ModuleCat.ofHom ((bij V.unop).symm.toLinearMap ∘ₗ G V.unop)
            naturality := ?_ }, ?_⟩
  · intro V W i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    apply (bij W.unop).injective
    apply Subtype.ext
    funext z
    have h1 := germ_eq W.unop
      (((homOrientation R n r (E := E) (openIncl U)).res V.unop W.unop (leOfHom i.unop)).hom σ)
      z.1 z.2
    have h2 := germ_eq V.unop σ z.1 (leOfHom i.unop z.2)
    have hle : preOpen (cylInto S U hSU) W.unop ≤ preOpen (cylInto S U hSU) V.unop :=
      fun _ hx => leOfHom i.unop hx
    have h3 := HA.openGerm_res O.openModule hle z.1 z.2 ((bij V.unop).symm (G V.unop σ))
    exact (congrArg (HA.openGerm O.openModule (preOpen (cylInto S U hSU) W.unop) z.1 z.2)
      rfl).trans (h1.trans (h2.symm.trans h3.symm))
  · intro V σ z hz
    exact (congrArg (θ z) (germ_eq V σ z hz)).trans ((θ z).apply_symm_apply _)

end CylComparison

/-! ## Naturality of `IsOpenCompactComparison` with `PushCorresponds` and sheaf maps -/

section OpenCompactNatural

variable {R : Type} [CommRing R]

theorem toSpan_comp_d_zero {K : HA.ComplexOf R} (i : ℤ) (c : ↥(K.X i))
    (hc : K.d i (i + 1) c = 0) :
    ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(K.X i) c) ≫ K.d i (i + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (K.d i (i + 1)).hom (r • c) = 0
  rw [map_smul, hc, smul_zero]

theorem liftCycles_apply_one {K : HA.ComplexOf R} (i : ℤ) (c : ↥(K.X i))
    (hc : K.d i (i + 1) c = 0) :
    (K.iCycles i).hom
      ((K.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(K.X i) c)) (i + 1)
        (CochainComplex.next ℤ i) (toSpan_comp_d_zero i c hc)).hom 1) = c := by
  have h := ConcreteCategory.congr_hom
    (K.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(K.X i) c)) (i + 1)
      (CochainComplex.next ℤ i) (toSpan_comp_d_zero i c hc)) 1
  change (K.iCycles i).hom _ = (1 : R) • c at h
  rw [one_smul] at h
  exact h

theorem aroundPreimage_aroundι {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f : C(Y, X)) (F : HA.OpenModule R Y) (U : Opens X) (K : KSet X) (hKU : K.1 ⊆ U.1)
    (s : F.obj (Opens.comap f U)) :
    (VA.aroundPreimage f F K.1).hom
      ((HA.aroundι (HA.directOpen f F) U K hKU).hom s) =
      (HA.aroundι F (Opens.comap f U)
        ⟨f ⁻¹' K.1, (K.2.isClosed.preimage f.continuous).isCompact⟩
        (Set.preimage_mono hKU)).hom s := by
  have h : colimit.ι (HA.openAroundDiagram (HA.directOpen f F) K.1)
        (op (⟨U, hKU⟩ : HA.OpenAround K.1)) ≫ VA.aroundPreimage f F K.1 =
      colimit.ι (HA.openAroundDiagram F (f ⁻¹' K.1))
        (op (⟨Opens.comap f U, Set.preimage_mono hKU⟩ : HA.OpenAround (f ⁻¹' K.1))) :=
    colimit.ι_desc _ (op (⟨U, hKU⟩ : HA.OpenAround K.1))
  exact ConcreteCategory.congr_hom h s

theorem singleObjXIsoOfEq_inv_nat {M N : ModuleCat.{0} R} (f : M ⟶ N)
    (i : ℤ) (hi : i = 0) (x : M) :
    (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map f).f i).hom
        ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M i hi).inv.hom x) =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N i hi).inv.hom (f.hom x) := by
  subst hi
  have h := (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 f)
  have h' : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
        ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map f).f 0 =
      f ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h
  exact ConcreteCategory.congr_hom h' x

theorem aroundStalkMap_aroundι {X : Type} [TopologicalSpace X]
    {G G' : HA.OpenModule R X} (u : G.Hom G') (U : Opens X) (K : KSet X) (hKU : K.1 ⊆ U.1)
    (s : G.obj U) :
    (HA.aroundStalkMap u K.1).hom ((HA.aroundι G U K hKU).hom s) =
      (HA.aroundι G' U K hKU).hom ((u.app (op U)).hom s) := by
  exact ConcreteCategory.congr_hom (HA.aroundStalkMap_ι u K.1 (op (⟨U, hKU⟩ : HA.OpenAround K.1))) s


end OpenCompactNatural

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
