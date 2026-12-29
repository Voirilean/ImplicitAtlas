import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCompat
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientExt
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientBwd

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section EndSheafIso

variable {R : Type} [CommRing R]
  {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

local instance (priority := high) : T2Space ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨fun x y hxy => by
    have hne : (x.val : ℝ) ≠ y.val := Subtype.coe_ne_coe.mpr hxy
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        isOpen_Iio.preimage continuous_subtype_val,
        isOpen_Ioi.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show x.val < (x.val + y.val) / 2; linarith
      · show (x.val + y.val) / 2 < y.val; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : z.val < _) (hz2 : _ < z.val) => by linarith
    · refine ⟨Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        isOpen_Ioi.preimage continuous_subtype_val,
        isOpen_Iio.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show (x.val + y.val) / 2 < x.val; linarith
      · show y.val < (x.val + y.val) / 2; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : _ < z.val) (hz2 : z.val < _) => by linarith⟩

local instance (priority := high) : T2Space (B × Set.Icc (0 : ℝ) 1) := Prod.t2Space

/-- Abstract gluing of `φ_end` without unfolding `boundaryAtlas`. -/
private theorem exists_endSheafIso_aux
    {Z_bd : Type} [TopologicalSpace Z_bd]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (t₀ : Set.Icc (0 : ℝ) 1) (s₀ : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s₀)]
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (ι_bd : C(Z_bd, ↥(famZeros S)))
    (j : C(↥(VFC.zeros s₀), Z_bd)) (hj : IsOpenEmbedding j)
    (hj_val : ∀ x : ↥(VFC.zeros s₀), ι_bd (j x) = ⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩)
    (σ : ℤˣ)
    (Otilde : GA.OrientationSystem ↥(famZeros S) R)
    (θtilde : CylFibreComparison R S Otilde)
    (hθtilde : IsCylStalkComparison R S Otilde θtilde)
    (Obd : GA.OrientationSystem Z_bd R)
    (fb : ∀ z : Z_bd, Otilde.fiber (ι_bd z) ≃ₗ[R] Obd.fiber z)
    (ψbd : Otilde.openModule.Hom (HA.directOpen ι_bd Obd.openModule))
    (hψbd : ∀ (U : Opens ↥(famZeros S)) (b : Otilde.openModule.obj U) (z : Z_bd) (hz : ι_bd z ∈ U),
      HA.openGerm Obd.openModule (Opens.comap ι_bd U) z hz ((ψbd.app (op U)).hom b) =
        fb z (HA.openGerm Otilde.openModule U (ι_bd z) hz b))
    (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
    (θ : FibreComparison R s₀ O)
    (hθ : IsStalkComparison R s₀ O θ)
    (τ : ∀ x : ↥(VFC.zeros s₀), (pullbackOrientationSystem j hj Obd).fiber x ≃ₗ[R] O.fiber x)
    (hτ : ∀ x v, θ x (τ x v) = (σ : ℤ) •
      castHomFiber R (n := n) (r := r) (E := E) (congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x))
        (θtilde (ι_bd (j x)) ((fb (j x)).symm
          ((pullbackStalkEquiv j hj Obd.openModule x).symm v)))) :
    let O_end := pullbackOrientationSystem j hj Obd
    ∃ (φ_end : O_end.openModule.Hom O.openModule)
      (φ_inv : O.openModule.Hom O_end.openModule),
      (∀ (U : Opens ↥(VFC.zeros s₀)) (a : O_end.openModule.obj U)
        (x : ↥(VFC.zeros s₀)) (hx : x ∈ U),
        HA.openGerm O.openModule U x hx ((φ_end.app (op U)).hom a) =
          τ x (HA.openGerm O_end.openModule U x hx a)) ∧
      (∀ (U : Opens ↥(VFC.zeros s₀)) (a : O.openModule.obj U)
        (x : ↥(VFC.zeros s₀)) (hx : x ∈ U),
        HA.openGerm O_end.openModule U x hx ((φ_inv.app (op U)).hom a) =
          (τ x).symm (HA.openGerm O.openModule U x hx a)) ∧
      φ_end ≫ φ_inv = 𝟙 O_end.openModule.diagram ∧
      φ_inv ≫ φ_end = 𝟙 O.openModule.diagram := by
  intro O_end
  have hsec_fwd := endSheaf_isSection_fwd S t₀ s₀ hs₀ ι_bd j hj hj_val σ
    Otilde θtilde hθtilde Obd fb ψbd hψbd O θ hθ τ hτ
  have hsec_bwd := endSheaf_isSection_bwd S t₀ s₀ hs₀ ι_bd j hj hj_val σ
    Otilde θtilde hθtilde Obd fb ψbd hψbd O θ hθ τ hτ
  obtain ⟨φ_end, hφ_end, -⟩ :=
    GA.Impl.RelativeVirtualOrientation.glue (ContinuousMap.id _) O_end O τ hsec_fwd
  obtain ⟨φ_inv, hφ_inv, -⟩ :=
    GA.Impl.RelativeVirtualOrientation.glue (ContinuousMap.id _) O O_end (fun x => (τ x).symm) hsec_bwd
  have h1 : φ_end ≫ φ_inv = 𝟙 O_end.openModule.diagram := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply (HA.Impl.GermFamily.germFamilyMap_bijective O_end.sheaf U.unop).injective
    apply Subtype.ext
    funext x
    have hA : HA.openGerm O_end.openModule U.unop x.val x.property
        ((φ_inv.app U).hom ((φ_end.app U).hom a)) =
        (τ x.val).symm (HA.openGerm O.openModule U.unop x.val x.property ((φ_end.app U).hom a)) :=
      hφ_inv U.unop ((φ_end.app U).hom a) x.val x.property
    have hB : HA.openGerm O.openModule U.unop x.val x.property ((φ_end.app U).hom a) =
        τ x.val (HA.openGerm O_end.openModule U.unop x.val x.property a) :=
      hφ_end U.unop a x.val x.property
    exact hA.trans (by rw [hB, (τ x.val).symm_apply_apply]; rfl)
  have h2 : φ_inv ≫ φ_end = 𝟙 O.openModule.diagram := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf U.unop).injective
    apply Subtype.ext
    funext x
    have hA : HA.openGerm O.openModule U.unop x.val x.property
        ((φ_end.app U).hom ((φ_inv.app U).hom a)) =
        τ x.val (HA.openGerm O_end.openModule U.unop x.val x.property ((φ_inv.app U).hom a)) :=
      hφ_end U.unop ((φ_inv.app U).hom a) x.val x.property
    have hB : HA.openGerm O_end.openModule U.unop x.val x.property ((φ_inv.app U).hom a) =
        (τ x.val).symm (HA.openGerm O.openModule U.unop x.val x.property a) :=
      hφ_inv U.unop a x.val x.property
    exact hA.trans (by rw [hB, (τ x.val).apply_symm_apply]; rfl)
  exact ⟨φ_end, φ_inv, hφ_end, hφ_inv, h1, h2⟩

variable {ι : Type} [DecidableEq ι] {d : ℤ}
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (A : GA.Atlas ↥(famZeros S) ι d)
  (hb : GA.BoundaryRestrictionValid A)
  (t₀ : Set.Icc (0 : ℝ) 1)
  (s₀ : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s₀)] (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
  (j : C(↥(VFC.zeros s₀), ↥A.boundary)) (hj : IsOpenEmbedding j)
  (hj_val : ∀ x : ↥(VFC.zeros s₀), (j x).val = ⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩)
  (σ : ℤˣ)
  (Otilde : GA.OrientationSystem ↥(famZeros S) R)
  (θtilde : CylFibreComparison R S Otilde)
  (etilde : GA.OrientationIdentification A R Otilde)
  (hetilde : GA.CompatibleIdentification A R Otilde etilde)
  (Obd : GA.OrientationSystem ↥A.boundary R)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
  (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
  (θ : FibreComparison R s₀ O)


/-- Glued sheaf isomorphism `φ_end : O_end.openModule ⟶ O.openModule` and its inverse. -/
theorem exists_endSheafIso
    (hθtilde : IsCylStalkComparison R S Otilde θtilde)
    (hθ : IsStalkComparison R s₀ O θ) :
    ∃ (φ_end : (pullbackOrientationSystem j hj Obd).openModule.Hom O.openModule)
      (φ_inv : O.openModule.Hom (pullbackOrientationSystem j hj Obd).openModule),
      (∀ (U : Opens ↥(VFC.zeros s₀))
        (a : (pullbackOrientationSystem j hj Obd).openModule.obj U)
        (x : ↥(VFC.zeros s₀)) (hx : x ∈ U),
        HA.openGerm O.openModule U x hx ((φ_end.app (op U)).hom a) =
          endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde Obd eb heb O θ x
            (HA.openGerm (pullbackOrientationSystem j hj Obd).openModule U x hx a)) ∧
      (∀ (U : Opens ↥(VFC.zeros s₀)) (a : O.openModule.obj U)
        (x : ↥(VFC.zeros s₀)) (hx : x ∈ U),
        HA.openGerm (pullbackOrientationSystem j hj Obd).openModule U x hx
            ((φ_inv.app (op U)).hom a) =
          (endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde Obd eb heb O θ x).symm
            (HA.openGerm O.openModule U x hx a)) ∧
      φ_end ≫ φ_inv = 𝟙 (pullbackOrientationSystem j hj Obd).openModule.diagram ∧
      φ_inv ≫ φ_end = 𝟙 O.openModule.diagram :=
  exists_endSheafIso_aux S t₀ s₀ hs₀ (GA.boundaryInclusion A)
    j hj hj_val σ Otilde θtilde hθtilde Obd
    (GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb)
    (GA.boundaryRestriction A hb Otilde Obd etilde hetilde eb heb)
    (GA.boundaryRestriction_germs A hb Otilde Obd etilde hetilde eb heb)
    O θ hθ
    (endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde Obd eb heb O θ)
    (theta_endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde Obd eb heb O θ)

/-- The composed comparison morphism from `U` to the `t = t₀` end, followed by `φ_end`, equals
`(σ : ℤ) • ψ₀`. -/
theorem endComparison_eq
    (U : Opens B) (hSU : ∀ q : ↥(famZeros S), q.val.1 ∈ U)
    (hU₀ : ∀ x : ↥(VFC.zeros s₀), x.val ∈ U)
    (ψtilde : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (cylInto S U hSU) Otilde.openModule))
    (hψtilde : ∀ (V : Opens U) (σf : homFamilies R n r (E := E) (openIncl U) V)
      (z : ↥(famZeros S)) (hz : cylInto S U hSU z ∈ V),
      θtilde z (HA.openGerm Otilde.openModule (preOpen (cylInto S U hSU) V) z hz
        ((ψtilde.app (op V)).hom σf)) = σf.1 ⟨cylInto S U hSU z, hz⟩)
    (ψ₀ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s₀ U hU₀) O.openModule))
    (hψ₀ : IsComparisonHom R s₀ O θ U hU₀ ψ₀)
    (φ_end : (pullbackOrientationSystem j hj Obd).openModule.Hom O.openModule)
    (hφ_end : ∀ (V : Opens ↥(VFC.zeros s₀))
      (a : (pullbackOrientationSystem j hj Obd).openModule.obj V)
      (x : ↥(VFC.zeros s₀)) (hx : x ∈ V),
      HA.openGerm O.openModule V x hx ((φ_end.app (op V)).hom a) =
        endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde Obd eb heb O θ x
          (HA.openGerm (pullbackOrientationSystem j hj Obd).openModule V x hx a))
    (ψ_end : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s₀ U hU₀) (pullbackOrientationSystem j hj Obd).openModule))
    (hψ_end : ∀ (V : Opens U) (α : homFamilies R n r (E := E) (openIncl U) V)
      (x : ↥(VFC.zeros s₀)) (hx : zerosInto s₀ U hU₀ x ∈ V),
      ∃ hx' : cylInto S U hSU (j x).val ∈ V,
        HA.openGerm (pullbackOrientationSystem j hj Obd).openModule
          (preOpen (zerosInto s₀ U hU₀) V) x hx ((ψ_end.app (op V)).hom α) =
        pullbackStalkEquiv j hj Obd.openModule x
          (GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb (j x)
            (HA.openGerm Otilde.openModule (preOpen (cylInto S U hSU) V) (j x).val hx'
              ((ψtilde.app (op V)).hom α)))) :
    ψ_end ≫ VA.directOpenMap (zerosInto s₀ U hU₀) φ_end = (σ : ℤ) • ψ₀ := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  apply (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf
    (preOpen (zerosInto s₀ U hU₀) V.unop)).injective
  apply Subtype.ext
  funext x
  have h1 := hφ_end (preOpen (zerosInto s₀ U hU₀) V.unop) ((ψ_end.app V).hom α) x.val x.property
  obtain ⟨hx', h23⟩ := hψ_end V.unop α x.val x.property
  have h4 := hψtilde V.unop α (j x.val).val hx'
  have h5 := hψ₀ V.unop α x.val x.property
  have hα_tr : castHomFiber R (n := n) (r := r) (E := E)
      (congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x.val))
      (α.1 ⟨cylInto S U hSU (j x.val).val, hx'⟩) =
      α.1 ⟨zerosInto s₀ U hU₀ x.val, x.property⟩ := by
    have aux : ∀ (p₁ p₂ : ↥(famZeros S)) (hp : p₁ = p₂)
        (h1 : cylInto S U hSU p₁ ∈ V.unop) (h2 : cylInto S U hSU p₂ ∈ V.unop),
        castHomFiber R (n := n) (r := r) (E := E)
          (congrArg (fun p : ↥(famZeros S) => p.val.1) hp)
          (α.1 ⟨cylInto S U hSU p₁, h1⟩) =
        α.1 ⟨cylInto S U hSU p₂, h2⟩ := by
      rintro p₁ _ rfl _ _; rfl
    exact aux (j x.val).val ⟨(x.val.val, t₀), (hs₀ x.val.val).trans x.val.property⟩
      (hj_val x.val) hx' x.property
  have h_rhs_smul : ((((σ : ℤ) • ψ₀).app V).hom α) = (σ : ℤ) • ((ψ₀.app V).hom α) :=
    natTrans_zsmul_app σ ψ₀ V α
  have h_germ_smul : HA.openGerm O.openModule (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property
      ((σ : ℤ) • ((ψ₀.app V).hom α)) =
      (σ : ℤ) • HA.openGerm O.openModule (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property
        ((ψ₀.app V).hom α) :=
    map_zsmul_linearMap
      (HA.openGerm O.openModule (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property).hom
      σ ((ψ₀.app V).hom α)
  have hstep1 : (GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb (j x.val)).symm
      ((pullbackStalkEquiv j hj Obd.openModule x.val).symm
        (HA.openGerm (pullbackOrientationSystem j hj Obd).openModule
          (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property ((ψ_end.app V).hom α))) =
      HA.openGerm Otilde.openModule (preOpen (cylInto S U hSU) V.unop) (j x.val).val hx'
        ((ψtilde.app V).hom α) :=
    (congrArg (GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb (j x.val)).symm
      ((congrArg (pullbackStalkEquiv j hj Obd.openModule x.val).symm h23).trans
        ((pullbackStalkEquiv j hj Obd.openModule x.val).symm_apply_apply _))).trans
      ((GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb (j x.val)).symm_apply_apply _)
  have hstep2 : endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde Obd eb heb O θ x.val
      (HA.openGerm (pullbackOrientationSystem j hj Obd).openModule
        (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property ((ψ_end.app V).hom α)) =
      (σ : ℤ) • (θ x.val).symm (α.1 ⟨zerosInto s₀ U hU₀ x.val, x.property⟩) := by
    apply (θ x.val).injective
    have hL := theta_endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde
      Obd eb heb O θ x.val
      (HA.openGerm (pullbackOrientationSystem j hj Obd).openModule
        (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property ((ψ_end.app V).hom α))
    have hR : θ x.val ((σ : ℤ) • (θ x.val).symm (α.1 ⟨zerosInto s₀ U hU₀ x.val, x.property⟩)) =
        (σ : ℤ) • α.1 ⟨zerosInto s₀ U hU₀ x.val, x.property⟩ :=
      (map_zsmul_linearEquiv (θ x.val) σ _).trans
        (congrArg ((σ : ℤ) • ·) ((θ x.val).apply_symm_apply _))
    exact hL.trans ((congrArg ((σ : ℤ) • ·)
      ((congrArg (castHomFiber R (n := n) (r := r) (E := E)
          (congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x.val)))
        ((congrArg (θtilde (j x.val).val) hstep1).trans h4)).trans hα_tr)).trans hR.symm)
  have hstep3 : (θ x.val).symm (α.1 ⟨zerosInto s₀ U hU₀ x.val, x.property⟩) =
      HA.openGerm O.openModule (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property
        ((ψ₀.app V).hom α) := by
    apply (θ x.val).injective
    exact ((θ x.val).apply_symm_apply _).trans h5.symm
  exact h1.trans (hstep2.trans ((congrArg ((σ : ℤ) • ·) hstep3).trans
    (h_germ_smul.symm.trans (congrArg
      (HA.openGerm O.openModule (preOpen (zerosInto s₀ U hU₀) V.unop) x.val x.property).hom
      h_rhs_smul.symm))))

end EndSheafIso

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
