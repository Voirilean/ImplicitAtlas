import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchHomotopyPushParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic

/-!
# Global orientation section and comparison with `boundaryGen`

Constructs the global section `globalSec` of `o_B ⊗ o_E^∨` on any open set `U ⊆ B` determined by
the oriented pair `(oB, oE)`, and proves that under any comparison homomorphism `ψ` for a
`SectionMatchChoice D`, the germs of `ψ(globalSec)` agree with the restrictions of `boundaryGen D`
mapped into `HA.alphaToCompact D.O.openModule`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

section GlobalSec

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

/-- Pointwise canonical linear map `o_{E,x} → o_{B,x}` determined by `(oB, oE)`. -/
def globalPhi
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (x : B) :
    vectorOrientation ℚ r (E x) →ₗ[ℚ] vectorOrientation ℚ n (TangentFibre n B x) :=
  Frame.lineMap (Frame.fibreClass oE x) (Frame.fibreClass_bijective oE x) (Frame.fibreClass oB x)

/-- The global section of `homOrientation ℚ n r (openIncl U)` determined by `(oB, oE)`. -/
def globalSec
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (hor : VFC.orientedPair oB oE) (U : Opens B) :
    homFamilies ℚ n r (E := E) (openIncl U) ⊤ :=
  ⟨fun z => globalPhi oB oE (openIncl U z.1), by
    let oT : ∀ x : B, Orientation ℝ (TangentFibre n B x) (Fin n) := oB
    have hoB : VFC.coherent n oT := hor.1
    have hoE : VFC.coherent r oE := hor.2
    intro e _ e' _ z₀ h₀ h₀'
    obtain ⟨κE, hE⟩ := Frame.locally_const oE hoE e (openIncl U z₀.1) h₀
    obtain ⟨κB, hB⟩ := Frame.locally_const oT hoB e' (openIncl U z₀.1) h₀'
    refine ⟨Frame.lineMap (orientationClass ℚ r κE) (Frame.orientationClass_bijective r κE)
      (orientationClass ℚ n κB), ?_⟩
    have hcont : Continuous (fun z : (⊤ : Opens U) => openIncl U z.1) :=
      (openIncl U).continuous.comp continuous_subtype_val
    filter_upwards [hcont.continuousAt.eventually hE, hcont.continuousAt.eventually hB]
      with z h1 h2 h h' w
    obtain ⟨a, ha⟩ := (Frame.fibreClass_bijective oE (openIncl U z.1)).2 w
    have ha' : a • Frame.fibreClass oE (openIncl U z.1) = w := ha
    subst ha'
    have a1 : (fibreTransport ℚ r e (openIncl U z.1) h).hom
        (a • Frame.fibreClass oE (openIncl U z.1)) = a • orientationClass ℚ r κE := by
      refine ((fibreTransport ℚ r e (openIncl U z.1) h).hom.map_smul a _).trans ?_
      congr 1
      exact (Frame.transport_fibreClass oE (openIncl U z.1) e h).trans (congrArg _ (h1 h))
    have a2 : (fibreTransport ℚ n e' (openIncl U z.1) h').hom
        (a • Frame.fibreClass oT (openIncl U z.1)) = a • orientationClass ℚ n κB := by
      refine ((fibreTransport ℚ n e' (openIncl U z.1) h').hom.map_smul a _).trans ?_
      congr 1
      exact (Frame.transport_fibreClass oT (openIncl U z.1) e' h').trans (congrArg _ (h2 h'))
    have a3 : globalPhi oB oE (openIncl U z.1) (a • Frame.fibreClass oE (openIncl U z.1)) =
        a • Frame.fibreClass oT (openIncl U z.1) := Frame.lineMap_smul _ _ _ a
    change (fibreTransport ℚ n e' (openIncl U z.1) h').hom
        (globalPhi oB oE (openIncl U z.1) (a • Frame.fibreClass oE (openIncl U z.1))) =
      Frame.lineMap _ _ _
        ((fibreTransport ℚ r e (openIncl U z.1) h).hom
          (a • Frame.fibreClass oE (openIncl U z.1)))
    rw [a3, a1, a2, Frame.lineMap_smul]⟩

/-- `orientationMap` of a continuous linear equivalence is injective. -/
theorem orientationMap_inj' (k : ℕ) {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    Function.Injective (orientationMap ℚ k L).hom := by
  intro x y hxy
  have hcomp : orientationMap ℚ k L ≫ orientationMap ℚ k L.symm = 𝟙 _ := by
    rw [← orientationMap_comp' (R := ℚ) (r := k) L L.symm]
    convert orientationMap_refl' (R := ℚ) (r := k) V using 2
    ext v
    exact L.symm_apply_apply v
  have hx := ConcreteCategory.congr_hom hcomp x
  have hy := ConcreteCategory.congr_hom hcomp y
  calc x = (𝟙 (vectorOrientation ℚ k V)) x := rfl
    _ = (orientationMap ℚ k L ≫ orientationMap ℚ k L.symm) x := hx.symm
    _ = (orientationMap ℚ k L.symm).hom ((orientationMap ℚ k L).hom x) := rfl
    _ = (orientationMap ℚ k L.symm).hom ((orientationMap ℚ k L).hom y) := congrArg _ hxy
    _ = (orientationMap ℚ k L ≫ orientationMap ℚ k L.symm) y := rfl
    _ = y := hy

/-- On `Set.univ`, `aroundι F ⊤ univ` is surjective because every open around `univ` equals `⊤`. -/
theorem aroundι_univ_surjective {X : Type} [TopologicalSpace X] [CompactSpace X]
    (F : HA.OpenModule ℚ X) (b : (HA.alphaToCompact F).obj ⟨Set.univ, isCompact_univ⟩) :
    ∃ g₀ : F.obj ⊤,
      (HA.aroundι F ⊤ ⟨Set.univ, isCompact_univ⟩ Set.Subset.rfl).hom g₀ = b := by
  let c : Cocone (HA.openAroundDiagram F (Set.univ : Set X)) :=
    { pt := F.obj ⊤
      ι :=
        { app := fun j => F.res j.unop.1 ⊤ (fun _ _ => j.unop.2 (Set.mem_univ _))
          naturality := fun j k i => by
            dsimp [HA.openAroundDiagram]
            rw [Category.comp_id]
            exact F.res_comp j.unop.1 k.unop.1 ⊤ (leOfHom i.unop) _ } }
  let desc : HA.aroundSections F (Set.univ : Set X) ⟶ F.obj ⊤ := colimit.desc _ c
  refine ⟨desc.hom b, ?_⟩
  have hcomp : desc ≫ HA.aroundι F ⊤ ⟨Set.univ, isCompact_univ⟩ Set.Subset.rfl = 𝟙 _ := by
    apply colimit.hom_ext
    intro j
    dsimp [HA.aroundSections]
    rw [Category.comp_id, ← Category.assoc, colimit.ι_desc]
    exact HA.res_aroundι F j.unop.1 ⊤ (fun _ _ => j.unop.2 (Set.mem_univ _))
      ⟨Set.univ, isCompact_univ⟩ Set.Subset.rfl
  exact ConcreteCategory.congr_hom hcomp b

/-- The global section `boundaryGen D` mapped into `HA.alphaToCompact D.O.openModule`. -/
def globalCompactGen
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
    [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A) :
    (HA.alphaToCompact D.O.openModule).obj ⟨Set.univ, isCompact_univ⟩ :=
  ((HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary)).app
    (op ⟨Set.univ, isCompact_univ⟩)).hom (boundaryGen D)

/-- Under any comparison homomorphism `ψ`, the image of `globalSec` on `⊤` has germ
`globalCompactGen D` along `Set.univ`. -/
theorem aroundι_psi_globalSec
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
    [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A)
    (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (ψ : (homOrientation ℚ n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s U hU) D.O.openModule))
    (hψ : IsComparisonHom ℚ s D.O D.θ U hU ψ) :
    (HA.aroundι D.O.openModule ⊤ ⟨Set.univ, isCompact_univ⟩ Set.Subset.rfl).hom
        ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U)) = globalCompactGen D := by
  obtain ⟨g₀, hg₀⟩ := aroundι_univ_surjective D.O.openModule (globalCompactGen D)
  have hsec : (ψ.app (op ⊤)).hom (globalSec oB oE D.hor U) = g₀ := by
    refine Frame.sections_ext D.O.openModule D.O.sheaf ⊤ _ _ fun x _ => ?_
    apply (D.θ x).injective
    have hL : D.θ x (HA.openGerm D.O.openModule ⊤ x trivial
        ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U))) = globalPhi oB oE x.val :=
      hψ ⊤ (globalSec oB oE D.hor U) x trivial
    have hg₀x : HA.openGerm D.O.openModule ⊤ x trivial g₀ =
        (VA.valueAt D.O ∅ (VA.fullSupport ↥(VFC.zeros s)) x (Set.mem_univ x)).hom D.gen := by
      have h1 : HA.openGerm D.O.openModule ⊤ x trivial g₀ =
          ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩
            ⟨{x}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr (Set.mem_univ x))).hom
            (globalCompactGen D) := by
        rw [← hg₀]
        exact (ConcreteCategory.congr_hom
          (HA.aroundι_res D.O.openModule ⊤ ⟨Set.univ, isCompact_univ⟩ ⟨{x}, isCompact_singleton⟩
            Set.Subset.rfl (Set.singleton_subset_iff.mpr (Set.mem_univ x))) g₀).symm
      rw [h1]
      dsimp [globalCompactGen, boundaryGen, VA.valueAt]
      have hnat1 := ConcreteCategory.congr_hom
        ((HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary)).naturality
          (homOfLE (show ⟨{x}, isCompact_singleton⟩ ≤ (⟨Set.univ, isCompact_univ⟩ :
            KSet ↥(VFC.zeros s)) from Set.singleton_subset_iff.mpr (Set.mem_univ x))).op)
      have hnat2 := ConcreteCategory.congr_hom
        ((HA.alphaToCompactMap (VA.coeffInclusion D.O
          (show A.toGA.boundary ⊆ (∅ : Set ↥(VFC.zeros s)) by
            rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.boundary_eq_empty
              A]))).naturality
          (homOfLE (show ⟨{x}, isCompact_singleton⟩ ≤ (⟨Set.univ, isCompact_univ⟩ :
            KSet ↥(VFC.zeros s)) from Set.singleton_subset_iff.mpr (Set.mem_univ x))).op)
      have hnat1' := hnat1 (boundaryGen D)
      have hnat2' := hnat2 D.gen
      have hcomp_stalk :
          HA.aroundStalkMap (VA.coeffInclusion D.O
            (show A.toGA.boundary ⊆ (∅ : Set ↥(VFC.zeros s)) by
              rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.boundary_eq_empty
                A])) {x} ≫
          HA.aroundStalkMap (VA.vanishingIncl D.O A.toGA.boundary) {x} =
          HA.aroundStalkMap (VA.vanishingIncl D.O ∅) {x} := by
        apply HA.around_ext (K := ⟨{x}, isCompact_singleton⟩)
        intro W hW
        rw [← Category.assoc, HA.aroundι_map, Category.assoc, HA.aroundι_map, ← Category.assoc,
          HA.aroundι_map]
        rfl
      let hsub : (⟨{x}, isCompact_singleton⟩ : KSet ↥(VFC.zeros s)) ≤ ⟨Set.univ, isCompact_univ⟩ :=
        Set.singleton_subset_iff.mpr (Set.mem_univ x)
      calc ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩
              ⟨{x}, isCompact_singleton⟩ hsub).hom
              (((HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary)).app
                (op ⟨Set.univ, isCompact_univ⟩)).hom (boundaryGen D))
          = (HA.aroundStalkMap (VA.vanishingIncl D.O A.toGA.boundary) {x}).hom
              (((VA.orientationSections D.O A.toGA.boundary).res ⟨Set.univ, isCompact_univ⟩
                ⟨{x}, isCompact_singleton⟩ hsub).hom (boundaryGen D)) := hnat1'.symm
        _ = (HA.aroundStalkMap (VA.vanishingIncl D.O A.toGA.boundary) {x}).hom
              ((HA.aroundStalkMap (VA.coeffInclusion D.O
                (show A.toGA.boundary ⊆ (∅ : Set ↥(VFC.zeros s)) by
                  rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Data.boundary_eq_empty
                    A])) {x}).hom
                (((VA.orientationSections D.O ∅).res ⟨Set.univ, isCompact_univ⟩
                  ⟨{x}, isCompact_singleton⟩ hsub).hom D.gen)) :=
            congrArg (HA.aroundStalkMap (VA.vanishingIncl D.O A.toGA.boundary) {x}).hom hnat2'.symm
        _ = (HA.aroundStalkMap (VA.vanishingIncl D.O ∅) {x}).hom
              (((VA.orientationSections D.O ∅).res ⟨Set.univ, isCompact_univ⟩
                ⟨{x}, isCompact_singleton⟩ hsub).hom D.gen) :=
            ConcreteCategory.congr_hom hcomp_stalk _
    have hR : D.θ x (HA.openGerm D.O.openModule ⊤ x trivial g₀) = globalPhi oB oE x.val := by
      rw [hg₀x]
      obtain ⟨_, ε, hεE, hεB⟩ :=
        Classical.choose_spec
          (Frame.proved B n r E oB oE s D.hor D.O D.θ D.hst) x
      have hE := Frame.transport_fibreClass oE x.val (trivializationAt (VFC.Rn r) E x.val)
        (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val)
      have hε : ε = Frame.fibreClass oE x.val :=
        orientationMap_inj' r _ (hεE.trans hE.symm)
      subst hε
      have hB := Frame.transport_fibreClass (F := TangentFibre n B) oB x.val
        (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val)
        (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val)
      have hself : ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
          x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
            x.val)).toLinearEquiv = LinearEquiv.refl ℝ (VFC.Rn n) := by
        apply LinearEquiv.ext
        intro v
        exact tangentCoordChange_self (I := 𝓘(ℝ, VFC.Rn n)) (v := v) (mem_extChartAt_source x.val)
      have hB' : orientationMap ℚ n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
            x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
              x.val))
          (Frame.fibreClass (F := TangentFibre n B) oB x.val) = orientationClass ℚ n (oB x.val) := by
        refine hB.trans ?_
        rw [hself]
        exact congrArg (orientationClass ℚ n)
          (congrArg (fun q : Orientation ℝ (VFC.Rn n) (Fin n) ≃ Orientation ℝ (VFC.Rn n) (Fin n) =>
            q (oB x.val)) (Orientation.map_refl (Fin n)))
      have happ : D.θ x ((VA.valueAt D.O ∅ (VA.fullSupport ↥(VFC.zeros s)) x (Set.mem_univ x)).hom
          D.gen) (Frame.fibreClass oE x.val) = Frame.fibreClass (F := TangentFibre n B) oB x.val :=
        orientationMap_inj' n _ (hεB.trans hB'.symm)
      apply LinearMap.ext
      intro w
      obtain ⟨a, rfl⟩ := (Frame.fibreClass_bijective oE x.val).2 w
      rw [map_smul, happ, globalPhi, Frame.lineMap_smul]
    exact hL.trans hR.symm
  rw [hsec, hg₀]

/-- For any open `W ⊆ U` and compact `K ⊆ zerosInto⁻¹(W)`, the germ along `K` of `ψ(globalSec|_W)`
equals the restriction of `globalCompactGen D` to `K`. -/
theorem aroundι_psi_res_globalSec
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
    [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A)
    (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (ψ : (homOrientation ℚ n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s U hU) D.O.openModule))
    (hψ : IsComparisonHom ℚ s D.O D.θ U hU ψ)
    (W : Opens U) (K : KSet ↥(VFC.zeros s)) (hKW : K.1 ⊆ (preOpen (zerosInto s U hU) W).1) :
    (HA.aroundι D.O.openModule (preOpen (zerosInto s U hU) W) K hKW).hom
        ((ψ.app (op W)).hom
          (((homOrientation ℚ n r (E := E) (openIncl U)).res ⊤ W le_top).hom
            (globalSec oB oE D.hor U))) =
      ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩ K
        (Set.subset_univ _)).hom (globalCompactGen D) := by
  have hnat : (ψ.app (op W)).hom
        (((homOrientation ℚ n r (E := E) (openIncl U)).res ⊤ W le_top).hom
          (globalSec oB oE D.hor U)) =
      (D.O.openModule.res ⊤ (preOpen (zerosInto s U hU) W) le_top).hom
        ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U)) :=
    ConcreteCategory.congr_hom (ψ.naturality (homOfLE (le_top : W ≤ ⊤)).op)
      (globalSec oB oE D.hor U)
  rw [hnat]
  have h1 : (HA.aroundι D.O.openModule (preOpen (zerosInto s U hU) W) K hKW).hom
        ((D.O.openModule.res ⊤ (preOpen (zerosInto s U hU) W) le_top).hom
          ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U))) =
      (HA.aroundι D.O.openModule ⊤ K (Set.subset_univ _)).hom
        ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U)) :=
    ConcreteCategory.congr_hom
      (HA.res_aroundι D.O.openModule ⊤ (preOpen (zerosInto s U hU) W) le_top K hKW)
      ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U))
  rw [h1]
  have h2 : ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩ K
        (Set.subset_univ _)).hom
        ((HA.aroundι D.O.openModule ⊤ ⟨Set.univ, isCompact_univ⟩ Set.Subset.rfl).hom
          ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U))) =
      (HA.aroundι D.O.openModule ⊤ K (Set.subset_univ _)).hom
        ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U)) :=
    ConcreteCategory.congr_hom
      (HA.aroundι_res D.O.openModule ⊤ ⟨Set.univ, isCompact_univ⟩ K Set.Subset.rfl (Set.subset_univ _))
      ((ψ.app (op ⊤)).hom (globalSec oB oE D.hor U))
  rw [← h2, aroundι_psi_globalSec D U hU ψ hψ]

/-- On the empty compact set, any section of `HA.alphaToCompact O.openModule` coming from `⊤` is `0`. -/
theorem compact_res_empty_eq_zero {X : Type} [TopologicalSpace X] [CompactSpace X]
    (O : GA.OrientationSystem X ℚ) (K : KSet X) (hK : K.1 = ∅)
    (b : (HA.alphaToCompact O.openModule).obj ⟨Set.univ, isCompact_univ⟩) :
    ((HA.alphaToCompact O.openModule).res ⟨Set.univ, isCompact_univ⟩ K (Set.subset_univ _)).hom b =
      0 := by
  obtain ⟨g₀, rfl⟩ := aroundι_univ_surjective O.openModule b
  have h1 : ((HA.alphaToCompact O.openModule).res ⟨Set.univ, isCompact_univ⟩ K
        (Set.subset_univ _)).hom
        ((HA.aroundι O.openModule ⊤ ⟨Set.univ, isCompact_univ⟩ Set.Subset.rfl).hom g₀) =
      (HA.aroundι O.openModule ⊤ K (Set.subset_univ _)).hom g₀ :=
    ConcreteCategory.congr_hom
      (HA.aroundι_res O.openModule ⊤ ⟨Set.univ, isCompact_univ⟩ K Set.Subset.rfl (Set.subset_univ _))
      g₀
  rw [h1]
  have hKbot : K.1 ⊆ (⊥ : Opens X).1 := by rw [hK]; exact Set.Subset.rfl
  have h2 : (HA.aroundι O.openModule ⊥ K hKbot).hom ((O.openModule.res ⊤ ⊥ bot_le).hom g₀) =
      (HA.aroundι O.openModule ⊤ K (Set.subset_univ _)).hom g₀ :=
    ConcreteCategory.congr_hom (HA.res_aroundι O.openModule ⊤ ⊥ bot_le K hKbot) g₀
  rw [← h2]
  have hbot : (O.openModule.res ⊤ ⊥ bot_le).hom g₀ = 0 :=
    Frame.sections_ext O.openModule O.sheaf ⊥ _ _ fun _ hx => False.elim hx
  rw [hbot, map_zero]

end GlobalSec

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy
end
