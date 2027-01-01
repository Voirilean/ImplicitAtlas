import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.LocalPartition
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.Basic

/-! # Orientation-stalk helpers and scalar comparison for `stair_coefficient` -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

section StairScalar

theorem valueAt_injective_of_empty_bd {X : Type} [TopologicalSpace X]
    (O : GA.OrientationSystem X ℚ) {B : Set X} (hB : B = ∅) (K : KSet X) (x : X)
    (hK : K.1 = {x}) :
    Function.Injective (VA.valueAt O B K x (hK ▸ Set.mem_singleton x)).hom := by
  have hKeq : K = ⟨{x}, isCompact_singleton⟩ := Subtype.ext hK
  subst hKeq; subst hB
  let inv : O.openModule.Hom (VA.vanishingOpen O ∅) :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s => ⟨s, fun _ _ h => False.elim h⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  have hcomp : VA.vanishingIncl O ∅ ≫ inv = 𝟙 (VA.vanishingOpen O ∅).diagram := by
    ext U s; rfl
  have hid : (HA.aroundStalkMap (VA.vanishingIncl O ∅) {x}) ≫ (HA.aroundStalkMap inv {x}) = 𝟙 _ := by
    rw [← HA.aroundStalkMap_comp, hcomp, HA.aroundStalkMap_id]
  intro a b hab
  have h1 : ((VA.orientationSections O ∅).res ⟨{x}, isCompact_singleton⟩ ⟨{x}, isCompact_singleton⟩
      (Set.singleton_subset_iff.mpr (Set.mem_singleton x))) = 𝟙 _ :=
    (VA.orientationSections O ∅).res_id ⟨{x}, isCompact_singleton⟩
  have hab' : (HA.aroundStalkMap (VA.vanishingIncl O ∅) {x}).hom a =
      (HA.aroundStalkMap (VA.vanishingIncl O ∅) {x}).hom b := by
    simpa [VA.valueAt, h1] using hab
  have := congrArg (HA.aroundStalkMap inv {x}).hom hab'
  have hL := ConcreteCategory.congr_hom hid a
  have hR := ConcreteCategory.congr_hom hid b
  exact hL.symm.trans (this.trans hR)

theorem subsingleton_orientationSections_empty {X : Type} [TopologicalSpace X]
    (O : GA.OrientationSystem X ℚ) (B : Set X) (K : KSet X) (hK : K.1 = ∅) :
    Subsingleton ((VA.orientationSections O B).obj K) := by
  have hKeq : K = ⟨∅, isCompact_empty⟩ := Subtype.ext hK
  subst hKeq
  have hbot : Subsingleton ((VA.vanishingOpen O B).obj ⊥) := by
    have hO : Subsingleton (O.openModule.obj ⊥) := sections_empty O.openModule O.sheaf ⊥ ⟨fun x => x.2⟩
    exact ⟨fun a b => Subtype.ext (hO.elim a.1 b.1)⟩
  have hzero_hom : (𝟙 ((VA.orientationSections O B).obj ⟨∅, isCompact_empty⟩) :
      (VA.orientationSections O B).obj ⟨∅, isCompact_empty⟩ ⟶ _) = 0 := by
    apply Limits.colimit.hom_ext; intro U
    have hle : (⊥ : Opens X) ≤ U.unop.1 := bot_le
    have hw := Limits.colimit.w (HA.openAroundDiagram (VA.vanishingOpen O B) ∅)
      (homOfLE (show (⟨⊥, Set.empty_subset _⟩ : HA.OpenAround ∅) ≤ U.unop from hle)).op
    have h0 : (HA.openAroundDiagram (VA.vanishingOpen O B) ∅).map
        (homOfLE (show (⟨⊥, Set.empty_subset _⟩ : HA.OpenAround ∅) ≤ U.unop from hle)).op = 0 := by
      ext t; exact hbot.elim _ 0
    change Limits.colimit.ι (HA.openAroundDiagram (VA.vanishingOpen O B) ∅) U ≫
        𝟙 (Limits.colimit (HA.openAroundDiagram (VA.vanishingOpen O B) ∅)) =
      Limits.colimit.ι (HA.openAroundDiagram (VA.vanishingOpen O B) ∅) U ≫ 0
    rw [Category.comp_id, Limits.comp_zero, ← hw, h0, Limits.zero_comp]
  exact ⟨fun a b => (ConcreteCategory.congr_hom hzero_hom a).trans (ConcreteCategory.congr_hom hzero_hom b).symm⟩

theorem valueAt_boundaryGen_eq {X : Type} [TopologicalSpace X] [CompactSpace X]
    (O : GA.OrientationSystem X ℚ) {B : Set X} (hB : B = ∅)
    (g : (VA.orientationSections O ∅).obj (VA.fullSupport X)) (K : KSet X) (x : X) (hx : x ∈ K.1) :
    (VA.valueAt O B K x hx).hom
      (((VA.orientationSections O B).res (VA.fullSupport X) K (Set.subset_univ K.1)).hom
        (((HA.alphaToCompactMap (VA.coeffInclusion O (hB.subset : B ⊆ ∅))).app
          (op ⟨Set.univ, isCompact_univ⟩)).hom g)) =
      (VA.valueAt O ∅ (VA.fullSupport X) x (Set.mem_univ x)).hom g := by
  subst hB
  have h1 : (VA.coeffInclusion O (Set.Subset.refl ∅) : (VA.vanishingOpen O ∅).Hom (VA.vanishingOpen O ∅)) =
      𝟙 (VA.vanishingOpen O ∅).diagram := by ext U s; rfl
  have h2 : ((HA.alphaToCompactMap (VA.coeffInclusion O (Set.Subset.refl ∅))).app
      (op ⟨Set.univ, isCompact_univ⟩)).hom g = g := by
    rw [h1]
    exact ConcreteCategory.congr_hom
      (congrArg (fun u => u.app (op ⟨Set.univ, isCompact_univ⟩)) (HA.alphaToCompactMap_id _)) g
  rw [h2]; unfold VA.valueAt
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  exact ConcreteCategory.congr_hom
    ((VA.orientationSections O ∅).res_comp (VA.fullSupport X) K ⟨{x}, isCompact_singleton⟩
      (Set.subset_univ K.1) (Set.singleton_subset_iff.mpr hx)) g

theorem frameSign_sq {m : ℕ} {T : Type} [AddCommGroup T] [Module ℝ T]
    (b : Basis (Fin m) ℝ T) (o : Orientation ℝ T (Fin m)) :
    VFC.frameSign b o * VFC.frameSign b o = 1 := by
  unfold VFC.frameSign; split_ifs <;> norm_num

theorem detSign_sq {m : ℕ} (L : VFC.Rn m ≃L[ℝ] VFC.Rn m) :
    Frame.detSign L * Frame.detSign L = 1 := by
  unfold Frame.detSign; split_ifs <;> norm_num

/-- Compute the scalar comparing `D.θ y t` with `D.θ y g_gen`. -/
theorem stair_scalar_eq
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)} {ι : Type} [DecidableEq ι] [Fintype ι]
    {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)] {A : SectionDataAtlas s ι}
    [CompactSpace ↥A.toGA.boundary] (D : SectionMatchChoice oB oE s A)
    (b : B) (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (L : VFC.Rn n ≃L[ℝ] VFC.Rn n) (y : ↥(VFC.zeros s))
    (hye : y.val ∈ e₀.baseSet) (hyb : y.val ∈ (chartAt (VFC.Rn n) b).source)
    (t : D.O.fiber y)
    (ht : (orientationMap ℚ n L).hom (inFrames ℚ e₀
      (trivializationAt (VFC.Rn n) (TangentFibre n B) b) y.val hye hyb
      (D.θ y t) (standardGenerator ℚ r)) = ((regularSign n r).val : ℚ) • standardGenerator ℚ n) :
    let sE := VFC.frameSign (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
      (Orientation.map (Fin r) (e₀.continuousLinearEquivAt ℝ y.val hye).toLinearEquiv (oE y.val))
    let sB := VFC.frameSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (Orientation.map (Fin n) ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt
        ℝ y.val hyb).toLinearEquiv (oB y.val))
    t = (((regularSign n r).val : ℚ) * Frame.detSign L * sE * sB) •
      (VA.valueAt D.O ∅ (VA.fullSupport ↥(VFC.zeros s)) y (Set.mem_univ y)).hom D.gen := by
  intro sE sB
  let g_y := (VA.valueAt D.O ∅ (VA.fullSupport ↥(VFC.zeros s)) y (Set.mem_univ y)).hom D.gen
  have hspec := Classical.choose_spec
    (Frame.proved B n r E oB oE s D.hor D.O D.θ D.hst) y
  obtain ⟨hbij, ε, hεE, hεB⟩ := hspec
  obtain ⟨lam, hlam⟩ := hbij.2 t
  have hlam' : t = lam • g_y := hlam.symm
  have hE_eq : ε = Frame.fibreClass oE y.val := by
    apply (orientationEquiv ℚ r ((trivializationAt (VFC.Rn r) E y.val).continuousLinearEquivAt
      ℝ y.val (FiberBundle.mem_baseSet_trivializationAt _ _ _))).injective
    exact hεE.trans (Frame.transport_fibreClass oE y.val _ _).symm
  let oT : ∀ z : B, Orientation ℝ (TangentFibre n B z) (Fin n) := fun z => oB z
  have hB_eq : D.θ y g_y ε = Frame.fibreClass oT y.val := by
    apply (orientationEquiv ℚ n ((trivializationAt (VFC.Rn n) (TangentFibre n B) y.val).continuousLinearEquivAt
      ℝ y.val (FiberBundle.mem_baseSet_trivializationAt _ _ _))).injective
    refine hεB.trans ?_
    change orientationClass ℚ n (oB y.val) =
      (orientationMap ℚ n ((trivializationAt (VFC.Rn n) (TangentFibre n B) y.val).continuousLinearEquivAt
        ℝ y.val (FiberBundle.mem_baseSet_trivializationAt _ _ _))).hom (Frame.fibreClass oT y.val)
    rw [Frame.transport_fibreClass oT y.val]
    have hself : ((trivializationAt (VFC.Rn n) (TangentFibre n B) y.val).continuousLinearEquivAt
        ℝ y.val (FiberBundle.mem_baseSet_trivializationAt _ _ _)).toLinearEquiv =
        LinearEquiv.refl ℝ (VFC.Rn n) := by
      apply LinearEquiv.ext; intro v
      exact tangentCoordChange_self (I := 𝓘(ℝ, VFC.Rn n)) (v := v) (mem_extChartAt_source y.val)
    rw [hself]
    exact (congrArg (orientationClass ℚ n) (congrArg (fun q => q (oB y.val)) (Orientation.map_refl (Fin n)))).symm
  have hE0 : orientationMap ℚ r (e₀.continuousLinearEquivAt ℝ y.val hye) ε =
      sE • standardGenerator ℚ r := by
    rw [hE_eq, Frame.transport_fibreClass oE y.val e₀ hye, Frame.orientationClass_frameSign]
  have hB0 : orientationMap ℚ n ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt
      ℝ y.val hyb) (D.θ y g_y ε) = sB • standardGenerator ℚ n := by
    rw [hB_eq, Frame.transport_fibreClass oT y.val _ hyb, Frame.orientationClass_frameSign]
  have hin : inFrames ℚ e₀ (trivializationAt (VFC.Rn n) (TangentFibre n B) b) y.val hye hyb
      (D.θ y g_y) (standardGenerator ℚ r) = (sE * sB) • standardGenerator ℚ n := by
    have hsE_sq : sE * sE = 1 := frameSign_sq _ _
    have h1 : (orientationEquiv ℚ r (e₀.continuousLinearEquivAt ℝ y.val hye)).symm
        (standardGenerator ℚ r) = sE • ε := by
      apply (orientationEquiv ℚ r (e₀.continuousLinearEquivAt ℝ y.val hye)).injective
      rw [LinearEquiv.apply_symm_apply, map_smul]
      change _ = sE • orientationMap ℚ r (e₀.continuousLinearEquivAt ℝ y.val hye) ε
      rw [hE0, smul_smul, hsE_sq, one_smul]
    change (orientationEquiv ℚ n ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt
      ℝ y.val hyb)) (D.θ y g_y ((orientationEquiv ℚ r (e₀.continuousLinearEquivAt ℝ y.val hye)).symm
        (standardGenerator ℚ r))) = _
    rw [h1, map_smul, map_smul]
    change sE • orientationMap ℚ n _ (D.θ y g_y ε) = _
    rw [hB0, smul_smul]
  have hgen_L : (orientationMap ℚ n L).hom (inFrames ℚ e₀
      (trivializationAt (VFC.Rn n) (TangentFibre n B) b) y.val hye hyb
      (D.θ y g_y) (standardGenerator ℚ r)) = (sE * sB * Frame.detSign L) • standardGenerator ℚ n := by
    rw [hin, map_smul, Frame.orientationMap_standardGenerator, smul_smul]
  have hcmp : (lam * (sE * sB * Frame.detSign L)) • standardGenerator ℚ n =
      ((regularSign n r).val : ℚ) • standardGenerator ℚ n := by
    rw [← smul_smul, ← hgen_L, ← map_smul]
    have hlin : inFrames ℚ e₀ (trivializationAt (VFC.Rn n) (TangentFibre n B) b) y.val hye hyb
        (D.θ y t) (standardGenerator ℚ r) =
        lam • inFrames ℚ e₀ (trivializationAt (VFC.Rn n) (TangentFibre n B) b) y.val hye hyb
          (D.θ y g_y) (standardGenerator ℚ r) := by
      rw [hlam', map_smul]; unfold inFrames
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    rw [← hlin]; exact ht
  have hlam_eq : lam * (sE * sB * Frame.detSign L) = ((regularSign n r).val : ℚ) :=
    (standardGenerator_bijective ℚ n).1 hcmp
  have hinv : (sE * sB * Frame.detSign L) * (Frame.detSign L * sE * sB) = 1 := by
    have h1 : sE * sE = 1 := frameSign_sq _ _
    have h2 : sB * sB = 1 := frameSign_sq _ _
    have h3 : Frame.detSign L * Frame.detSign L = 1 := detSign_sq L
    calc (sE * sB * Frame.detSign L) * (Frame.detSign L * sE * sB)
        = (sE * sE) * (sB * sB) * (Frame.detSign L * Frame.detSign L) := by ring
      _ = 1 := by rw [h1, h2, h3]; norm_num
  have hlam_val : lam = ((regularSign n r).val : ℚ) * Frame.detSign L * sE * sB := by
    calc lam = lam * ((sE * sB * Frame.detSign L) * (Frame.detSign L * sE * sB)) := by rw [hinv, mul_one]
      _ = (lam * (sE * sB * Frame.detSign L)) * (Frame.detSign L * sE * sB) := by ring
      _ = ((regularSign n r).val : ℚ) * Frame.detSign L * sE * sB := by rw [hlam_eq]; ring
  rw [hlam', hlam_val]

end StairScalar

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
