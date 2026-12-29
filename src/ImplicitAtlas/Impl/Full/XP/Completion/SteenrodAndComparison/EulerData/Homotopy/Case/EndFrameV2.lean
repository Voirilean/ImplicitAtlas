import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Specs.Full.GA.RelativeVirtualOrientation
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.AtlasSetup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.ReindexVFC
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrientCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndAtlasMap

/-!
# Abstract and boundary-push helpers for canonical frame matching (`EndFrameV2`)

Provides abstract, kernel-fast helpers for `EndFrameMatch.lean`:
* `tmul_cancel_left_of_equiv`, `map_zsmul_lm`, `atlas_toPre_valid`, `openImageHomeo`
* `endStalkEquiv_symm_theta`: stalkwise inversion of `endStalkEquiv` for an abstract cylinder atlas
* `pointMap_comp_relCast`: functoriality of `HA.pointMap` with degree cast
* `boundaryFiber_edge_cancel` & `piece_cast_push_edge_cancel`: abstract unwinding of
  `pushFrames (castFrames (pullbackFrames piece eb)) τ` along `f3 ∘ f2` to `etilde`
* `endObs_pointMap_eq`, `endBoundaryEmbed`, `cylPoint_endBoundaryEmbed`,
  `endBoundaryEmbed_isOpenEmbedding`
-/

open CategoryTheory TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section AbstractFrameHelpers

variable {R : Type} [CommRing R]

/-- If `g : R ≃ₗ M` and `g 1 ⊗ₜ a = g 1 ⊗ₜ b` in `M ⊗[R] N`, then `a = b`. -/
theorem tmul_cancel_left_of_equiv {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (g : R ≃ₗ[R] M) {a b : N}
    (h : g 1 ⊗ₜ[R] a = g 1 ⊗ₜ[R] b) : a = b := by
  let ψ : M ⊗[R] N ≃ₗ[R] N :=
    (TensorProduct.congr g.symm (LinearEquiv.refl R N)).trans (TensorProduct.lid R N)
  have h1 := congrArg ψ h
  simpa [ψ] using h1

theorem map_zsmul_lm {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (σ : ℤˣ) (m : M) :
    f ((σ : ℤ) • m) = (σ : ℤ) • f m :=
  map_zsmul f (σ : ℤ) m

theorem zsmul_inv_cancel_of_eq {M : Type} [AddCommGroup M] [Module R M]
    (σ : ℤˣ) {a b : M} (h : a = (σ : ℤ) • b) : b = ((σ⁻¹ : ℤˣ) : ℤ) • a := by
  have hinv : ((σ⁻¹ : ℤˣ) : ℤ) * (σ : ℤ) = 1 := by exact_mod_cast Units.inv_mul σ
  calc b = (1 : ℤ) • b := (one_zsmul b).symm
    _ = (((σ⁻¹ : ℤˣ) : ℤ) * (σ : ℤ)) • b := by rw [hinv]
    _ = ((σ⁻¹ : ℤˣ) : ℤ) • ((σ : ℤ) • b) := mul_zsmul _ _ _
    _ = ((σ⁻¹ : ℤˣ) : ℤ) • a := congrArg (((σ⁻¹ : ℤˣ) : ℤ) • ·) h.symm

theorem atlas_toPre_valid {X ι' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι'] {d : ℤ} (A : GA.Atlas X ι' d) : A.toPre.Valid d :=
  ⟨A.compatible, A.reg_open, A.lifts, A.covering⟩

/-- Homeomorphism `M ≃ₜ ⟨f '' M.1, ...⟩` induced by an open embedding `f`. -/
def openImageHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (M : Opens X) :
    M ≃ₜ (⟨f '' M.1, hf.isOpenMap M.1 M.2⟩ : Opens Y) where
  toFun m := ⟨f m.val, ⟨m.val, m.property, rfl⟩⟩
  invFun m :=
    let e' := (Equiv.ofInjective f hf.injective).symm
      ⟨m.val, by obtain ⟨u, _, hu⟩ := m.property; exact ⟨u, hu⟩⟩
    ⟨e', by
      obtain ⟨u, hu, heu⟩ := m.property
      have he : e' = u := hf.injective ((congrArg Subtype.val
        ((Equiv.ofInjective f hf.injective).apply_symm_apply _)).trans heu.symm)
      rw [he]; exact hu⟩
  left_inv m := Subtype.ext (hf.injective (congrArg (Subtype.val : Set.range f → Y)
    ((Equiv.ofInjective f hf.injective).apply_symm_apply ⟨f m.val, ⟨m.val, rfl⟩⟩)))
  right_inv m := Subtype.ext (congrArg (Subtype.val : Set.range f → Y)
    ((Equiv.ofInjective f hf.injective).apply_symm_apply
      ⟨m.val, by obtain ⟨u, _, hu⟩ := m.property; exact ⟨u, hu⟩⟩))
  continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [hf.isInducing.continuous_iff]
    have hcomp : (f ∘ fun m : (⟨f '' M.1, hf.isOpenMap M.1 M.2⟩ : Opens Y) =>
        ((Equiv.ofInjective f hf.injective).symm
          ⟨m.val, by obtain ⟨u, _, hu⟩ := m.property; exact ⟨u, hu⟩⟩ : X)) = Subtype.val := by
      funext m
      exact congrArg Subtype.val ((Equiv.ofInjective f hf.injective).apply_symm_apply
        ⟨m.val, by obtain ⟨u, _, hu⟩ := m.property; exact ⟨u, hu⟩⟩)
    rw [hcomp]
    exact continuous_subtype_val

theorem pointMap_comp_relCast
    {X₁ X₂ X₃ X₄ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace X₃] [TopologicalSpace X₄]
    (g₁ : C(X₁, X₂)) (g₂ : C(X₂, X₄)) (f₁ : C(X₁, X₃)) (f₂ : C(X₃, X₄))
    (hcomp : g₂.comp g₁ = f₂.comp f₁)
    (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (x₄ : X₄)
    (hm_g1 : Set.MapsTo g₁ {x₁}ᶜ {x₂}ᶜ) (hm_g2 : Set.MapsTo g₂ {x₂}ᶜ {x₄}ᶜ)
    (hm_f1 : Set.MapsTo f₁ {x₁}ᶜ {x₃}ᶜ) (hm_f2 : Set.MapsTo f₂ {x₃}ᶜ {x₄}ᶜ)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (u : HA.pointH R x₁ m₁) :
    HA.pointMap R x₂ x₄ m₂ g₂ hm_g2
      (HA.relCast R (congrArg (HA.pointH R x₂) hm) (HA.pointMap R x₁ x₂ m₁ g₁ hm_g1 u)) =
    HA.relCast R (congrArg (HA.pointH R x₄) hm)
      (HA.pointMap R x₃ x₄ m₁ f₂ hm_f2 (HA.pointMap R x₁ x₃ m₁ f₁ hm_f1 u)) := by
  subst hm
  change HA.pointMap R x₂ x₄ m₁ g₂ hm_g2 (HA.pointMap R x₁ x₂ m₁ g₁ hm_g1 u) =
    HA.pointMap R x₃ x₄ m₁ f₂ hm_f2 (HA.pointMap R x₁ x₃ m₁ f₁ hm_f1 u)
  have h1 : HA.pairMap R {x₁}ᶜ {x₂}ᶜ g₁ hm_g1 ≫ HA.pairMap R {x₂}ᶜ {x₄}ᶜ g₂ hm_g2 =
      HA.pairMap R {x₁}ᶜ {x₃}ᶜ f₁ hm_f1 ≫ HA.pairMap R {x₃}ᶜ {x₄}ᶜ f₂ hm_f2 := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact VA.RelativePartial.pairCongr (fun z => congrArg (fun g => g z) hcomp)
  have h2 := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.homologyMap f m₁) h1) u
  simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using h2

theorem obsReindex_eq_pointMap {ι : Type} [DecidableEq ι] (lab : GA.Labels.{0,0} ι) (S : Set ι)
    (I : Finset ↥S) (w : GA.ObsLine (lab.restrict S) I R) :
    VA.obsReindex lab S I R w =
      HA.relCast R (congrArg (HA.pointH R (0 : GA.E lab (GA.upSet S I))) (VA.dimE_restrict lab S I))
        (HA.pointMap R (0 : GA.E (lab.restrict S) I) (0 : GA.E lab (GA.upSet S I))
          (GA.dimE (lab.restrict S) I) (VA.reindexMap lab S I) (VA.reindexMap_mapsTo lab S I) w) :=
  rfl

theorem obsLineIso_eq_pointMap {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {labP : GA.Labels.{0,0} ι} {labQ : GA.Labels.{0,0} κ}
    {I : Finset ι} {K : Finset κ} (f : FinIso labP I labQ K) (w : GA.ObsLine labP I R) :
    (obsLineIso f R).hom w =
      HA.relCast R (congrArg (HA.pointH R (0 : GA.E labQ K)) (dimE_eq f))
        (HA.pointMap R (0 : GA.E labP I) (0 : GA.E labQ K) (GA.dimE labP I)
          ⟨obsEq f, (obsEq f).continuous⟩ (obsMapC_mapsTo f) w) := by
  unfold obsLineIso
  rfl

theorem pointMap_square_relCast
    {X₀ X₁ X₂ X₃ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃]
    (x₀ : X₀) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃)
    (p₁ : C(X₀, X₁)) (p₂ : C(X₁, X₃)) (q₁ : C(X₀, X₂)) (q₂ : C(X₂, X₃))
    (hp1 : Set.MapsTo p₁ {x₀}ᶜ {x₁}ᶜ) (hp2 : Set.MapsTo p₂ {x₁}ᶜ {x₃}ᶜ)
    (hq1 : Set.MapsTo q₁ {x₀}ᶜ {x₂}ᶜ) (hq2 : Set.MapsTo q₂ {x₂}ᶜ {x₃}ᶜ)
    (hsq : p₂.comp p₁ = q₂.comp q₁)
    {d₀ d₁ d₂ d₃ : ℕ} (hd1 : d₀ = d₁) (hd2 : d₀ = d₂) (hd3 : d₂ = d₃) (hd13 : d₁ = d₃)
    (w : HA.pointH R x₀ d₀) :
    HA.pointMap R x₁ x₃ d₁ p₂ hp2
      (HA.relCast R (congrArg (HA.pointH R x₁) hd1) (HA.pointMap R x₀ x₁ d₀ p₁ hp1 w)) =
    HA.relCast R (congrArg (HA.pointH R x₃) hd13.symm)
      (HA.relCast R (congrArg (HA.pointH R x₃) hd3)
        (HA.pointMap R x₂ x₃ d₂ q₂ hq2
          (HA.relCast R (congrArg (HA.pointH R x₂) hd2) (HA.pointMap R x₀ x₂ d₀ q₁ hq1 w)))) := by
  subst hd1; subst hd2; subst hd3
  change HA.pointMap R x₁ x₃ d₀ p₂ hp2 (HA.pointMap R x₀ x₁ d₀ p₁ hp1 w) =
    HA.pointMap R x₂ x₃ d₀ q₂ hq2 (HA.pointMap R x₀ x₂ d₀ q₁ hq1 w)
  have h1 : HA.pairMap R {x₀}ᶜ {x₁}ᶜ p₁ hp1 ≫ HA.pairMap R {x₁}ᶜ {x₃}ᶜ p₂ hp2 =
      HA.pairMap R {x₀}ᶜ {x₂}ᶜ q₁ hq1 ≫ HA.pairMap R {x₂}ᶜ {x₃}ᶜ q₂ hq2 := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact VA.RelativePartial.pairCongr (fun z => congrArg (fun g => g z) hsq)
  have h2 := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.homologyMap f d₀) h1) w
  simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using h2

theorem boundaryFiber_edge_cancel
    {X ι' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι'] {d : ℤ}
    (A : GA.Atlas X ι' d) (hb' : GA.BoundaryRestrictionValid A)
    (Otilde : GA.OrientationSystem X R)
    (etilde : GA.OrientationIdentification A R Otilde)
    (hetilde : GA.CompatibleIdentification A R Otilde etilde)
    (Obd : GA.OrientationSystem ↥A.boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb') R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb') R Obd eb)
    (I : Finset ι') (x : ↥A.boundary)
    (y_bd : (GA.boundaryAtlas A hb').Regular I)
    (hp_bd : GA.Foot (GA.boundaryAtlas A hb').transitions ∅ I y_bd.val ((GA.boundaryAtlas A hb').base x))
    (hp_tilde : GA.Foot A.transitions ∅ I y_bd.val.val (A.base x.val))
    (hfm3 : Set.MapsTo
      (⟨(GA.Impl.BoundaryExact.edgeSwap A hb' I).symm,
        (GA.Impl.BoundaryExact.edgeSwap A hb' I).symm.continuous⟩ :
        C((GA.boundaryAtlas A hb').Regular I, GA.BoundaryRegular A I))
      {y_bd}ᶜ {(⟨⟨y_bd.val.val, y_bd.property⟩, y_bd.val.property⟩ : GA.BoundaryRegular A I)}ᶜ)
    (t_tilde : Otilde.fiber x.val) (w : GA.ObsLine A.lab I R) :
    HA.pointMap R y_bd (⟨⟨y_bd.val.val, y_bd.property⟩, y_bd.val.property⟩ : GA.BoundaryRegular A I)
      (GA.regDim (GA.boundaryAtlas A hb') I)
      ⟨(GA.Impl.BoundaryExact.edgeSwap A hb' I).symm,
        (GA.Impl.BoundaryExact.edgeSwap A hb' I).symm.continuous⟩ hfm3
      ((eqToHom (GA.chartLine_of_not_bd (GA.boundaryAtlas A hb') I y_bd (fun h => h) R)).hom
        (eb I x y_bd hp_bd (GA.boundaryFiber A hb' Otilde Obd etilde hetilde eb heb x t_tilde) w)) =
    HA.relCast R (congrArg (HA.pointH R
        (⟨⟨y_bd.val.val, y_bd.property⟩, y_bd.val.property⟩ : GA.BoundaryRegular A I))
        (GA.Impl.BoundaryExact.regDim_boundaryAtlas A hb' I).symm)
      ((eqToHom (GA.chartLine_of_bd A I ⟨y_bd.val.val, y_bd.property⟩ y_bd.val.property R)).hom
        (etilde I x.val ⟨y_bd.val.val, y_bd.property⟩ hp_tilde t_tilde w)) := by
  let ybd : GA.BoundaryRegular A I := ⟨⟨y_bd.val.val, y_bd.property⟩, y_bd.val.property⟩
  let f3 : C((GA.boundaryAtlas A hb').Regular I, GA.BoundaryRegular A I) :=
    ⟨(GA.Impl.BoundaryExact.edgeSwap A hb' I).symm,
      (GA.Impl.BoundaryExact.edgeSwap A hb' I).symm.continuous⟩
  have hdeg_pt : ∀ {m₁ m₂ : ℕ} (hd : m₁ = m₂) (u : HA.pointH R y_bd m₁),
      HA.pointMap R y_bd ybd m₂ f3 hfm3 (HA.relCast R (congrArg (HA.pointH R y_bd) hd) u) =
        HA.relCast R (congrArg (HA.pointH R ybd) hd) (HA.pointMap R y_bd ybd m₁ f3 hfm3 u) := by
    intro m₁ m₂ hd u; subst hd; rfl
  have h1 : (eb I x y_bd hp_bd (GA.boundaryFiber A hb' Otilde Obd etilde hetilde eb heb x t_tilde)) w =
      GA.Impl.BoundaryExact.edgeLine A hb' R I y_bd (etilde I x.val ybd.val hp_tilde t_tilde w) := by
    rw [GA.boundaryFiber_chart A hb' Otilde Obd etilde hetilde eb heb x I y_bd hp_bd]
    unfold GA.Impl.BoundaryExact.viaEdge
    exact LinearMap.congr_fun ((eb I x y_bd hp_bd).apply_symm_apply _) w
  rw [h1]
  rw [GA.Impl.BoundaryExact.edgeLine_apply A hb' R I y_bd]
  have hstrip : ∀ {M N : ModuleCat.{0} R} (e : M = N) (u : N),
      (eqToHom e).hom (Eq.mpr (congrArg (fun t : ModuleCat.{0} R => ↥t) e) u) = u := by
    intro M N e u; subst e; rfl
  rw [hstrip]
  have hcast_pt : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (a : HA.pointH R y_bd m₁),
      GA.Impl.BoundaryExact.castPt R y_bd hm a = HA.relCast R (congrArg (HA.pointH R y_bd) hm) a := by
    intro m₁ m₂ hm a; subst hm; rfl
  rw [hcast_pt (GA.Impl.BoundaryExact.regDim_boundaryAtlas A hb' I).symm,
    hdeg_pt (GA.Impl.BoundaryExact.regDim_boundaryAtlas A hb' I).symm]
  have hswap_cancel : HA.pointMap R y_bd ybd (GA.regDim A I - 1) f3 hfm3
      (GA.Impl.BoundaryExact.edgeMapPt A hb' R I y_bd
        (Eq.mpr (congrArg (fun t : ModuleCat.{0} R => ↥t)
          (GA.chartLine_of_bd A I ybd.val ybd.property R).symm)
          (etilde I x.val ybd.val hp_tilde t_tilde w))) =
      (eqToHom (GA.chartLine_of_bd A I ybd.val ybd.property R)).hom
        (etilde I x.val ybd.val hp_tilde t_tilde w) := by
    rw [← GA.Impl.BoundaryExact.eqToHom_eq_cast (GA.chartLine_of_bd A I ybd.val ybd.property R)]
    exact (HA.pointHomeomorph R (GA.Impl.BoundaryExact.edgeSwap A hb' I)
      ybd (GA.regDim A I - 1)).symm_apply_apply
      ((eqToHom (GA.chartLine_of_bd A I ybd.val ybd.property R)).hom
        (etilde I x.val ybd.val hp_tilde t_tilde w))
  rw [hswap_cancel]

/-- Purely abstract unwinding of `f3 (f2 (pushFrames (castFrames (pullbackFrames piece eb)) τ ...))`
to `etilde`, with zero concrete cylinder/section atlas definitions in scope. -/
theorem piece_cast_push_edge_cancel
    {X Y ι' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι'] {d d' : ℤ}
    (A : GA.Atlas X ι' d) (hb' : GA.BoundaryRestrictionValid A)
    (P : GA.PreAtlas Y A.lab)
    (hP₁ : P.Valid (d - 1)) (hP₂ : P.Valid d') (hd : d - 1 = d')
    (piece : Union.Piece P (GA.boundaryAtlas A hb').toPre)
    (hbdP : ∀ I, P.charts.bd I = ∅)
    (Otilde : GA.OrientationSystem X R)
    (etilde : GA.OrientationIdentification A R Otilde)
    (hetilde : GA.CompatibleIdentification A R Otilde etilde)
    (Obd : GA.OrientationSystem ↥A.boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb') R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb') R Obd eb)
    (O : GA.OrientationSystem Y R)
    (τ : ∀ x : Y, (pullbackOrientationSystem piece.j piece.hj Obd).fiber x ≃ₗ[R] O.fiber x)
    (I : Finset ι') (x : Y)
    (yE : (GA.Atlas.ofPre P hP₂).Regular I)
    (hpE : GA.Foot (GA.Atlas.ofPre P hP₂).transitions ∅ I yE.val ((GA.Atlas.ofPre P hP₂).base x))
    (hyE_notbd : yE.val ∉ (GA.Atlas.ofPre P hP₂).charts.bd I)
    (s : O.fiber x) (w : GA.ObsLine A.lab I R)
    (hfm2 : Set.MapsTo (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I)
      {yE}ᶜ {piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE}ᶜ)
    (hfm3 : Set.MapsTo
      (⟨(GA.Impl.BoundaryExact.edgeSwap A hb' I).symm,
        (GA.Impl.BoundaryExact.edgeSwap A hb' I).symm.continuous⟩ :
        C((GA.boundaryAtlas A hb').Regular I, GA.BoundaryRegular A I))
      {piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE}ᶜ
      {(⟨⟨(piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.val,
          (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).property⟩,
          (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.property⟩ :
        GA.BoundaryRegular A I)}ᶜ)
    (hregDim_end : GA.regDim A I - 1 = GA.regDim (GA.Atlas.ofPre P hP₂) I)
    (hp_tilde : GA.Foot A.transitions ∅ I
      (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.val
      (A.base (piece.j x).val)) :
    HA.pointMap R
      (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE)
      (⟨⟨(piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.val,
          (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).property⟩,
          (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.property⟩ :
        GA.BoundaryRegular A I)
      (GA.regDim (GA.Atlas.ofPre P hP₂) I)
      ⟨(GA.Impl.BoundaryExact.edgeSwap A hb' I).symm,
        (GA.Impl.BoundaryExact.edgeSwap A hb' I).symm.continuous⟩ hfm3
      (HA.pointMap R yE
        (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE)
        (GA.regDim (GA.Atlas.ofPre P hP₂) I)
        (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I) hfm2
        ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP₂) I yE hyE_notbd R)).hom
          (pushFrames (GA.Atlas.ofPre P hP₂)
            (castFrames hd hP₁ hP₂ (pullbackOrientationSystem piece.j piece.hj Obd)
              (pullbackFrames piece hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) hbdP Obd eb))
            τ I x yE hpE s w))) =
    HA.relCast R (congrArg (HA.pointH R
        (⟨⟨(piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.val,
            (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).property⟩,
            (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.property⟩ :
          GA.BoundaryRegular A I)) hregDim_end)
      ((eqToHom (GA.chartLine_of_bd A I
          ⟨(piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.val,
            (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).property⟩
          (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.property R)).hom
        (etilde I (piece.j x).val
          ⟨(piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).val.val,
            (piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE).property⟩
          hp_tilde
          ((GA.boundaryFiber A hb' Otilde Obd etilde hetilde eb heb (piece.j x)).symm
            ((pullbackStalkEquiv piece.j piece.hj Obd.openModule x).symm ((τ x).symm s)))
          w)) := by
  subst hd
  let y_bd : (GA.boundaryAtlas A hb').Regular I :=
    piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I yE
  let ybd : GA.BoundaryRegular A I := ⟨⟨y_bd.val.val, y_bd.property⟩, y_bd.val.property⟩
  let e_end := pullbackFrames piece hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) hbdP Obd eb
  let f2 := piece.reg hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I
  let f3 : C((GA.boundaryAtlas A hb').Regular I, GA.BoundaryRegular A I) :=
    ⟨(GA.Impl.BoundaryExact.edgeSwap A hb' I).symm,
      (GA.Impl.BoundaryExact.edgeSwap A hb' I).symm.continuous⟩
  let t_tilde : Otilde.fiber (piece.j x).val :=
    (GA.boundaryFiber A hb' Otilde Obd etilde hetilde eb heb (piece.j x)).symm
      ((pullbackStalkEquiv piece.j piece.hj Obd.openModule x).symm ((τ x).symm s))
  have hp_bd : GA.Foot (GA.boundaryAtlas A hb').transitions ∅ I y_bd.val
      ((GA.boundaryAtlas A hb').base (piece.j x)) :=
    piece.reg_foot hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb')) I x yE hpE
  have hpiece := pieceKappa_not_bd (R := R) piece hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb'))
    hbdP I yE hyE_notbd (fun h0 => h0) hfm2 (e_end I x yE hpE ((τ x).symm s) w)
  have hkp : pieceKappa (R := R) piece hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb'))
      hbdP I yE (e_end I x yE hpE ((τ x).symm s) w) =
      eb I (piece.j x) y_bd hp_bd
        ((pullbackStalkEquiv piece.j piece.hj Obd.openModule x).symm ((τ x).symm s)) w :=
    (pieceKappa (R := R) piece hP₁ (atlas_toPre_valid (GA.boundaryAtlas A hb'))
      hbdP I yE).apply_symm_apply _
  have hbf : (pullbackStalkEquiv piece.j piece.hj Obd.openModule x).symm ((τ x).symm s) =
      GA.boundaryFiber A hb' Otilde Obd etilde hetilde eb heb (piece.j x) t_tilde :=
    ((GA.boundaryFiber A hb' Otilde Obd etilde hetilde eb heb (piece.j x)).apply_symm_apply _).symm
  change HA.pointMap R y_bd ybd (GA.regDim (GA.boundaryAtlas A hb') I) f3 hfm3
      (HA.pointMap R yE y_bd (GA.regDim (GA.Atlas.ofPre P hP₁) I) f2 hfm2
        ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP₁) I yE hyE_notbd R)).hom
          (e_end I x yE hpE ((τ x).symm s) w))) =
    HA.relCast R (congrArg (HA.pointH R ybd) hregDim_end)
      ((eqToHom (GA.chartLine_of_bd A I ybd.val ybd.property R)).hom
        (etilde I (piece.j x).val ybd.val hp_tilde t_tilde w))
  rw [← hpiece, hkp, hbf]
  exact boundaryFiber_edge_cancel A hb' Otilde etilde hetilde Obd eb heb
    I (piece.j x) y_bd hp_bd hp_tilde hfm3 t_tilde w

end AbstractFrameHelpers

section ConcreteV2Helpers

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

theorem endStalkEquiv_symm_theta
    {κ' : Type} [DecidableEq κ'] {d : ℤ}
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (A_cyl : GA.Atlas ↥(famZeros S) κ' d)
    (hb' : GA.BoundaryRestrictionValid A_cyl)
    (t₀ : Set.Icc (0 : ℝ) 1)
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (hj_mem : ∀ x : ↥(VFC.zeros s₀),
      (⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩ : ↥(famZeros S)) ∈ A_cyl.boundary)
    (hj_cont : Continuous fun x : ↥(VFC.zeros s₀) =>
      (⟨⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩, hj_mem x⟩ : ↥A_cyl.boundary))
    (hj : IsOpenEmbedding (⟨fun x : ↥(VFC.zeros s₀) =>
      ⟨⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩, hj_mem x⟩, hj_cont⟩ :
      C(↥(VFC.zeros s₀), ↥A_cyl.boundary)))
    (σ : ℤˣ)
    (Otilde : GA.OrientationSystem ↥(famZeros S) R)
    (θtilde : CylFibreComparison R S Otilde)
    (etilde : GA.OrientationIdentification A_cyl R Otilde)
    (hetilde : GA.CompatibleIdentification A_cyl R Otilde etilde)
    (Obd : GA.OrientationSystem ↥A_cyl.boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A_cyl hb') R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A_cyl hb') R Obd eb)
    (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
    (θ : FibreComparison R s₀ O)
    (x : ↥(VFC.zeros s₀)) (s : O.fiber x) :
    let j : C(↥(VFC.zeros s₀), ↥A_cyl.boundary) :=
      ⟨fun z => ⟨⟨(z.val, t₀), (hs₀ z.val).trans z.property⟩, hj_mem z⟩, hj_cont⟩
    let τ := endStalkEquiv S A_cyl hb' t₀ s₀ hs₀ j hj (fun _ => rfl) σ
      Otilde θtilde etilde hetilde Obd eb heb O θ
    let t_tilde := (GA.boundaryFiber A_cyl hb' Otilde Obd etilde hetilde eb heb (j x)).symm
      ((pullbackStalkEquiv j hj Obd.openModule x).symm ((τ x).symm s))
    θtilde (j x).val t_tilde = ((σ⁻¹ : ℤˣ) : ℤ) • θ x s := by
  intro j τ t_tilde
  let u := θtilde (j x).val t_tilde
  have htheta_v : θ x (τ x ((τ x).symm s)) = (σ : ℤ) • u :=
    theta_endStalkEquiv S A_cyl hb' t₀ s₀ hs₀ j hj (fun _ => rfl) σ
      Otilde θtilde etilde hetilde Obd eb heb O θ x ((τ x).symm s)
  have hτ : θ x s = (σ : ℤ) • u :=
    (congrArg (θ x) ((τ x).apply_symm_apply s)).symm.trans htheta_v
  exact zsmul_inv_cancel_of_eq (R := R) σ hτ

variable {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ] [Fintype κ]
  {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
  (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀)
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
  (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
  (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
  (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
  (emb : ↥(↑S₀ : Set ι₀) ↪ κ)
  (hemb : ∀ a : ↥(↑S₀ : Set ι₀), φ (emb a) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum a.val))

/-- Relates the obstruction-line generators `wIκ` and `wKι` via `obsUpEquiv`. -/
theorem endObs_pointMap_eq
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀))
    (I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ))
    (w : GA.ObsLine ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).lab I R) :
    let φm := endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
    let K := φm.intervalEmb I
    let Iκ := GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I
    let Kι := GA.upSet (↑S₀ : Set ι₀) K
    let hIK := φm.mem_intervalEmb I
    let wIκ : GA.ObsLine (boundaryAtlas S φ hv).lab Iκ R :=
      VA.obsReindex (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I R w
    let wKι : GA.ObsLine A₀.toGA.lab Kι R :=
      VA.obsReindex A₀.toGA.lab (↑S₀ : Set ι₀) K R ((obsLineIso (finI φm I) R).hom w)
    have hdimE_eq : GA.dimE (boundaryAtlas S φ hv).lab Iκ = GA.dimE A₀.toGA.lab Kι := by
      have h1 := VA.dimE_restrict (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I
      have h2 := VA.dimE_restrict A₀.toGA.lab (↑S₀ : Set ι₀) K
      have h3 := dimE_eq (finI φm I)
      exact h1.symm.trans (h3.trans h2)
    have hmObs : Set.MapsTo (⟨obsUpEquiv A₀ S₀ φ emb hemb hIK,
          (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩ :
          C(GA.E (boundaryAtlas S φ hv).lab Iκ, GA.E A₀.toGA.lab Kι))
        {(0 : GA.E (boundaryAtlas S φ hv).lab Iκ)}ᶜ {(0 : GA.E A₀.toGA.lab Kι)}ᶜ :=
      fun v hv0 h0 => hv0 (Set.mem_singleton_iff.mpr
        ((obsUpEquiv A₀ S₀ φ emb hemb hIK).map_eq_zero_iff.mp (Set.mem_singleton_iff.mp h0)))
    HA.pointMap R (0 : GA.E (boundaryAtlas S φ hv).lab Iκ) (0 : GA.E A₀.toGA.lab Kι)
      (GA.dimE (boundaryAtlas S φ hv).lab Iκ)
      ⟨obsUpEquiv A₀ S₀ φ emb hemb hIK, (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩ hmObs wIκ =
      HA.relCast R (congrArg (HA.pointH R (0 : GA.E A₀.toGA.lab Kι)) hdimE_eq.symm) wKι := by
  intro φm K Iκ Kι hIK wIκ wKι hdimE_eq hmObs
  have hcomp_obs :
      (⟨obsUpEquiv A₀ S₀ φ emb hemb hIK, (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩ :
        C(GA.E (boundaryAtlas S φ hv).lab Iκ, GA.E A₀.toGA.lab Kι)).comp
        (VA.reindexMap (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I) =
      (VA.reindexMap A₀.toGA.lab (↑S₀ : Set ι₀) K).comp
        ⟨obsEq (finI φm I), (obsEq (finI φm I)).continuous⟩ := by
    ext v b
    let a : ↥Iκ := (upEquiv S₀ emb hIK).symm b
    have hb_eq : upEquiv S₀ emb hIK a = b := (upEquiv S₀ emb hIK).apply_symm_apply b
    rw [← hb_eq]
    change obsUpEquiv A₀ S₀ φ emb hemb hIK (VA.reindex _ _ I v) (upEquiv S₀ emb hIK a) =
      obsEq (finI φm I) v ⟨⟨(upEquiv S₀ emb hIK a).val, _⟩, _⟩
    rw [obsUpEquiv_apply A₀ S₀ φ emb hemb hIK]
    change endObsCastEquiv _ (VA.reindex _ _ I v a) =
      obsEq (finI φm I) v ((finI φm I).idx ⟨⟨a.val, (GA.mem_upSet.mp a.property).1⟩,
        (GA.mem_upSet.mp a.property).2⟩)
    rw [obsEq_apply]
    rfl
  dsimp only [wIκ, wKι]
  rw [obsReindex_eq_pointMap (R := R) (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I w,
    obsReindex_eq_pointMap (R := R) A₀.toGA.lab (↑S₀ : Set ι₀) K ((obsLineIso (finI φm I) R).hom w),
    obsLineIso_eq_pointMap (R := R) (finI φm I) w]
  exact pointMap_square_relCast (R := R)
    (0 : GA.E ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict (↑(endSubFinset S₀ emb) : Set κ) hv_end).lab I)
    (0 : GA.E (boundaryAtlas S φ hv).lab Iκ)
    (0 : GA.E (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).lab K)
    (0 : GA.E A₀.toGA.lab Kι)
    (VA.reindexMap (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I)
    ⟨obsUpEquiv A₀ S₀ φ emb hemb hIK, (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩
    ⟨obsEq (finI φm I), (obsEq (finI φm I)).continuous⟩
    (VA.reindexMap A₀.toGA.lab (↑S₀ : Set ι₀) K)
    (VA.reindexMap_mapsTo _ _ I) hmObs (obsMapC_mapsTo (finI φm I)) (VA.reindexMap_mapsTo _ _ K)
    hcomp_obs
    (VA.dimE_restrict (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab (↑(endSubFinset S₀ emb) : Set κ) I)
    (dimE_eq (finI φm I))
    (VA.dimE_restrict A₀.toGA.lab (↑S₀ : Set ι₀) K)
    hdimE_eq w

/-- Continuous map embedding `A₀.toGA.Regular Kι` into `GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ`
as the `t = t₀` boundary slice. -/
def endBoundaryEmbed
    {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K) :
    C(A₀.toGA.Regular (GA.upSet (↑S₀ : Set ι₀) K),
      GA.BoundaryRegular (boundaryAtlas S φ hv) (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :=
  let hch := endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK
  ⟨fun z =>
    let u := hch.symm z.val
    have hu_reg : u ∈ (endCharts S φ hv hb t₀).reg (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) :=
      (endChartHomeo_reg_iff A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK u).mpr
        (by rw [hch.apply_symm_apply]; exact z.property)
    ⟨⟨u.val.val, hu_reg⟩, u.val.property⟩,
    (((continuous_subtype_val.comp (continuous_subtype_val.comp
      (hch.symm.continuous.comp continuous_subtype_val))).subtype_mk _).subtype_mk _)⟩

theorem cylPoint_endBoundaryEmbed
    {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (z : A₀.toGA.Regular (GA.upSet (↑S₀ : Set ι₀) K)) :
    ((cylPoint S φ hv (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)
        (endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK z).val).1.1,
     (cylPoint S φ hv (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)
        (endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK z).val).2) =
    ((thickPoint s₀ A₀ (GA.upSet (↑S₀ : Set ι₀) K) z).1,
     (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm (thickPoint s₀ A₀ (GA.upSet (↑S₀ : Set ι₀) K) z).2) :=
  rfl

theorem endBoundaryEmbed_isOpenEmbedding
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀))
    (I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) :
    IsOpenEmbedding (endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb
      ((endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀).mem_intervalEmb I)) := by
  let φm := endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
  let hIK := φm.mem_intervalEmb I
  let Iκ := GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I
  let Kι := GA.upSet (↑S₀ : Set ι₀) (φm.intervalEmb I)
  let hch := endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK
  let f1 : A₀.toGA.Regular Kι ≃ₜ (endAtlas' S φ hv hb t₀ ht₀ hs₀).Regular Iκ :=
    { toFun := fun z => ⟨hch.symm z.val, (endChartHomeo_reg_iff A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb
        hIK (hch.symm z.val)).mpr (by rw [hch.apply_symm_apply]; exact z.property)⟩
      invFun := regMap φm I
      left_inv := fun z => Subtype.ext (hch.apply_symm_apply z.val)
      right_inv := fun z => Subtype.ext (hch.symm_apply_apply z.val)
      continuous_toFun := (hch.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (regMap φm I).continuous }
  let f2 : (endAtlas' S φ hv hb t₀ ht₀ hs₀).Regular Iκ →
      (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).Regular Iκ :=
    (endPiece S φ hv hb t₀ ht₀ s₀ hs₀).reg (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
      (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb)) Iκ
  have hf2_open : IsOpenEmbedding f2 :=
    (endPiece S φ hv hb t₀ ht₀ s₀ hs₀).reg_openEmbedding (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
      (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb)) Iκ
  let f3 : (GA.boundaryAtlas (boundaryAtlas S φ hv) hb).Regular Iκ ≃ₜ
      GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ :=
    (GA.Impl.BoundaryExact.edgeSwap (boundaryAtlas S φ hv) hb Iκ).symm
  exact (f3.isOpenEmbedding.comp hf2_open).comp f1.isOpenEmbedding

end ConcreteV2Helpers

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
