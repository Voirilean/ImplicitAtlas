import Mathlib
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderFrame.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechNatural
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechPush
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechHom
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.AtlasSetup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackCompat
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.SplitVFC
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.ReindexVFC
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndAtlasMap
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndFrameMatch
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CompareEnds

/-!
# Pardon §5.3, (5.3.3): smooth homotopy invariance of the section virtual fundamental class

Assembles the cylinder boundary atlas `Ã`, canonical interior and opposite-sign end frames
(`CylinderFrame.proved`, `CylinderEnds.proved`), vanishing of the pushed-forward boundary class
(`Boundary.pushZero`), clopen splitting of `∂Ã` into its bottom and top ends (`SplitVFC`), and
identification of each end functional with `±v` (`CompareEnds`) to prove `v b = v' b'`.
-/

open CategoryTheory TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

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

private theorem coeff_comp_open {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F G H : HA.OpenModule R X} (u : F.Hom G) (v : G.Hom H) (q : ℤ)
    (a : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) q) :
    HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (u ≫ v))) q a =
      HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap v)) q
        (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap u)) q a) := by
  have h1 := LinearMap.congr_fun (coefficient_comp
    (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap u))
    (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap v)) q) a
  dsimp only [LinearMap.comp_apply] at h1
  rw [← h1, moduleKArrow_comp, ← HA.alphaToCompactMap_comp]

private theorem coeff_emptyInv_eq {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) (B : Set X) (hB : B = ∅) (q : ℤ)
    (y : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) q) :
    HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingEmptyInv O B hB))) q y =
      (vanishingEmptyEquiv O B hB q).symm y := by
  apply (vanishingIncl_bijective O B hB q).1
  change _ = vanishingEmptyEquiv O B hB q ((vanishingEmptyEquiv O B hB q).symm y)
  rw [(vanishingEmptyEquiv O B hB q).apply_symm_apply, ← coeff_comp_open,
    emptyInv_comp_vanishingIncl O B hB, alphaToCompactMap_id, moduleKArrow_id, coefficient_id]
  rfl

/-- Push forward `VA.PushCorresponds` along a morphism `u : F₁ ⟶ F₂` of open modules on `Y`. -/
private theorem pushCorresponds_map {R X Y : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f : C(Y, X)) {F₁ F₂ : HA.OpenModule R Y} (u : F₁.Hom F₂) (q : ℤ)
    {aX : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact (HA.directOpen f F₁))) q}
    {aY : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F₁)) q}
    (h : VA.PushCorresponds f F₁ q aX aY) :
    VA.PushCorresponds f F₂ q
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.directOpenMap f u))) q aX)
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap u)) q aY) := by
  obtain ⟨m, C, η, η', h1, h2, h3⟩ := h
  let KX₁ := HA.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact (HA.directOpen f F₁)))
  let KX₂ := HA.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact (HA.directOpen f F₂)))
  let KY₁ := HA.compactTotal (VA.pullbackCover f C) (HA.CompactCech.moduleKComplex (HA.alphaToCompact F₁))
  let KY₂ := HA.compactTotal (VA.pullbackCover f C) (HA.CompactCech.moduleKComplex (HA.alphaToCompact F₂))
  let mapX : KX₁ ⟶ KX₂ :=
    HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.directOpenMap f u)))
  let mapY : KY₁ ⟶ KY₂ :=
    HA.CompactCech.cechCoeffMap (VA.pullbackCover f C) (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap u))
  refine ⟨m, C, (HomologicalComplex.cyclesMap mapX q).hom η,
    (HomologicalComplex.cyclesMap mapY q).hom η', ?_, ?_, ?_⟩
  · intro p T
    have hiY := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i mapY q) η'
    have hiX := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i mapX q) η
    have hY : (((KY₂.iCycles q).hom ((HomologicalComplex.cyclesMap mapY q).hom η')) p T) =
        (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (HA.aroundStalkMap u (f ⁻¹' (C.overlap T.val).1))).f (q - (p : ℤ))).hom
          (((KY₁.iCycles q).hom η') p T) :=
      congrArg (fun z => z p T) hiY
    have hX : (((KX₂.iCycles q).hom ((HomologicalComplex.cyclesMap mapX q).hom η)) p T) =
        (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map
          (HA.aroundStalkMap (VA.directOpenMap f u) (C.overlap T.val).1)).f (q - (p : ℤ))).hom
          (((KX₁.iCycles q).hom η) p T) :=
      congrArg (fun z => z p T) hiX
    have hcomm : VA.aroundPreimage f F₁ (C.overlap T.val).1 ≫
        HA.aroundStalkMap u (f ⁻¹' (C.overlap T.val).1) =
        HA.aroundStalkMap (VA.directOpenMap f u) (C.overlap T.val).1 ≫
          VA.aroundPreimage f F₂ (C.overlap T.val).1 := by
      apply Limits.colimit.hom_ext
      intro U
      unfold VA.aroundPreimage
      rw [← Category.assoc, Limits.colimit.ι_desc, HA.aroundStalkMap_ι,
        ← Category.assoc, HA.aroundStalkMap_ι, Category.assoc, Limits.colimit.ι_desc]
      rfl
    have hsq := congrArg (fun g =>
      (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map g).f (q - (p : ℤ))).hom
        (((KX₁.iCycles q).hom η) p T)) hcomm
    simp only [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply] at hsq
    rw [hY, hX, h1 p T]
    exact hsq
  · rw [h2, HA.CompactCech.cechHMap_in]
    congr 2
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality mapX q) η
  · rw [h3, HA.CompactCech.cechHMap_in]
    congr 2
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality mapY q) η'

/-- Transport `VA.PushCorresponds` along a degree equality `q₁ = q₂`. -/
private theorem pushCorresponds_congr_deg {R X Y : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (f : C(Y, X)) (F : HA.OpenModule R Y) {q₁ q₂ : ℤ} (hq : q₁ = q₂)
    {aX₁ : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact (HA.directOpen f F))) q₁}
    {aX₂ : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact (HA.directOpen f F))) q₂}
    {aY₁ : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) q₁}
    {aY₂ : HA.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) q₂}
    (hX : HEq aX₁ aX₂) (hY : HEq aY₁ aY₂)
    (h : VA.PushCorresponds f F q₁ aX₁ aY₁) :
    VA.PushCorresponds f F q₂ aX₂ aY₂ := by
  subst hq
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hY
  exact h

/-- Helper: `HA.coefficient` commutes with degree casts (`HEq`). -/
private theorem coefficient_heq {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F G : HA.KComplex R X} (u : HA.KArrow F G) {q₁ q₂ : ℤ} (hq : q₁ = q₂)
    {x₁ : HA.compactCechH F q₁} {x₂ : HA.compactCechH F q₂} (hx : HEq x₁ x₂) :
    HEq (HA.coefficient u q₁ x₁) (HA.coefficient u q₂ x₂) := by
  subst hq
  obtain rfl := eq_of_heq hx
  exact HEq.rfl

/-- Abstract `VA.PushCorresponds` for a boundary restriction `(vanishingIncl ≫ u)` applied to
compact Čech classes defined via `vanishingEmptyEquiv.symm (Φ (relPull ... α))`. -/
private theorem pushCorresponds_of_vanishing_empty {R U X Y : Type} [CommRing R]
    [TopologicalSpace U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (g : C(X, U)) (f : C(Y, X)) (H : HA.OpenModule R U)
    (OX : GA.OrientationSystem X R) (OY : GA.OrientationSystem Y R)
    (BX : Set X) (hBX : BX = ∅) (BY : Set Y) (hBY : BY = ∅)
    (ψX : H.Hom (HA.directOpen g OX.openModule))
    (u : OX.openModule.Hom (HA.directOpen f OY.openModule))
    (ψY : H.Hom (HA.directOpen (g.comp f) OY.openModule))
    (hcomp : ψY = ψX ≫ VA.directOpenMap g u)
    (p : ℕ) (d : ℤ) (hd : (p : ℤ) = d)
    (ΦX : HA.openCechH OX.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact OX.openModule)) (p : ℤ))
    (hΦX : HA.CompactCech.IsOpenCompactComparison OX.openModule p ΦX)
    (ΦY : HA.openCechH OY.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact OY.openModule)) (p : ℤ))
    (hΦY : HA.CompactCech.IsOpenCompactComparison OY.openModule p ΦY)
    (α : RelCechH H ⊥ p) :
    let aX_p := (vanishingEmptyEquiv OX BX hBX (p : ℤ)).symm
      (ΦX (toOpenCechH OX.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψX p α)))
    let aY_p := (vanishingEmptyEquiv OY BY hBY (p : ℤ)).symm
      (ΦY (toOpenCechH OY.openModule ⊥ p (relPull (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) ψY p α)))
    let aX := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex OX BX) q) hd aX_p
    let aY := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex OY BY) q) hd aY_p
    VA.PushCorresponds f OY.openModule d
      (HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl OX BX ≫ u))) d aX)
      (HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl OY BY))) d aY) := by
  intro aX_p aY_p aX aY
  have hp_push : VA.PushCorresponds f OY.openModule (p : ℤ)
      (HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl OX BX ≫ u))) (p : ℤ) aX_p)
      (HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl OY BY))) (p : ℤ) aY_p) := by
    have h1 := pushCorresponds_of_relPull g f ψX u ψY hcomp p ΦX hΦX ΦY hΦY α
    have hlhs : HA.coefficient (HA.CompactCech.moduleKArrow
          (HA.alphaToCompactMap (VA.vanishingIncl OX BX ≫ u))) (p : ℤ) aX_p =
        HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap u)) (p : ℤ)
          (ΦX (toOpenCechH OX.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψX p α))) := by
      have hvan : HA.coefficient (HA.CompactCech.moduleKArrow
            (HA.alphaToCompactMap (VA.vanishingIncl OX BX))) (p : ℤ) aX_p =
          ΦX (toOpenCechH OX.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψX p α)) :=
        (vanishingEmptyEquiv OX BX hBX (p : ℤ)).apply_symm_apply _
      rw [← hvan]
      exact coeff_comp_open (VA.vanishingIncl OX BX) u (p : ℤ) aX_p
    have hrhs : HA.coefficient (HA.CompactCech.moduleKArrow
          (HA.alphaToCompactMap (VA.vanishingIncl OY BY))) (p : ℤ) aY_p =
        ΦY (toOpenCechH OY.openModule ⊥ p (relPull (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) ψY p α)) :=
      (vanishingEmptyEquiv OY BY hBY (p : ℤ)).apply_symm_apply _
    rw [hlhs, hrhs]
    exact h1
  exact pushCorresponds_congr_deg f OY.openModule hd
    (coefficient_heq _ hd (linearEquivOfTypeEq_heq R _ hd aX_p))
    (coefficient_heq _ hd (linearEquivOfTypeEq_heq R _ hd aY_p)) hp_push

/-- Abstract `VA.PushCorresponds` into `VA.vanishingOpen OY BY` along
`θ := vanishingIncl OX BX ≫ u ≫ directOpenMap f (vanishingEmptyInv OY BY hBY)`. -/
private theorem pushCorresponds_to_vanishing {R U X Y : Type} [CommRing R]
    [TopologicalSpace U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (g : C(X, U)) (f : C(Y, X)) (H : HA.OpenModule R U)
    (OX : GA.OrientationSystem X R) (OY : GA.OrientationSystem Y R)
    (BX : Set X) (hBX : BX = ∅) (BY : Set Y) (hBY : BY = ∅)
    (ψX : H.Hom (HA.directOpen g OX.openModule))
    (u : OX.openModule.Hom (HA.directOpen f OY.openModule))
    (ψY : H.Hom (HA.directOpen (g.comp f) OY.openModule))
    (hcomp : ψY = ψX ≫ VA.directOpenMap g u)
    (p : ℕ) (d : ℤ) (hd : (p : ℤ) = d)
    (ΦX : HA.openCechH OX.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact OX.openModule)) (p : ℤ))
    (hΦX : HA.CompactCech.IsOpenCompactComparison OX.openModule p ΦX)
    (ΦY : HA.openCechH OY.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact OY.openModule)) (p : ℤ))
    (hΦY : HA.CompactCech.IsOpenCompactComparison OY.openModule p ΦY)
    (α : RelCechH H ⊥ p) :
    let aX_p := (vanishingEmptyEquiv OX BX hBX (p : ℤ)).symm
      (ΦX (toOpenCechH OX.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψX p α)))
    let aY_p := (vanishingEmptyEquiv OY BY hBY (p : ℤ)).symm
      (ΦY (toOpenCechH OY.openModule ⊥ p (relPull (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) ψY p α)))
    let aX := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex OX BX) q) hd aX_p
    let aY := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex OY BY) q) hd aY_p
    let θ : (VA.vanishingOpen OX BX).Hom (HA.directOpen f (VA.vanishingOpen OY BY)) :=
      VA.vanishingIncl OX BX ≫ u ≫ VA.directOpenMap f (vanishingEmptyInv OY BY hBY)
    VA.PushCorresponds f (VA.vanishingOpen OY BY) d
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θ)) d aX) aY := by
  intro aX_p aY_p aX aY θ
  have hp_push : VA.PushCorresponds f (VA.vanishingOpen OY BY) (p : ℤ)
      (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θ)) (p : ℤ) aX_p) aY_p := by
    have h1 := pushCorresponds_of_relPull g f ψX u ψY hcomp p ΦX hΦX ΦY hΦY α
    have h2 := pushCorresponds_map f (vanishingEmptyInv OY BY hBY) (p : ℤ) h1
    have hlhs : HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap θ)) (p : ℤ) aX_p =
        HA.coefficient (HA.CompactCech.moduleKArrow
          (HA.alphaToCompactMap (VA.directOpenMap f (vanishingEmptyInv OY BY hBY)))) (p : ℤ)
          (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap u)) (p : ℤ)
            (ΦX (toOpenCechH OX.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψX p α)))) := by
      have hvan : HA.coefficient (HA.CompactCech.moduleKArrow
            (HA.alphaToCompactMap (VA.vanishingIncl OX BX))) (p : ℤ) aX_p =
          ΦX (toOpenCechH OX.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψX p α)) :=
        (vanishingEmptyEquiv OX BX hBX (p : ℤ)).apply_symm_apply _
      rw [← hvan]
      exact (coeff_comp_open (VA.vanishingIncl OX BX)
        (u ≫ VA.directOpenMap f (vanishingEmptyInv OY BY hBY)) (p : ℤ) aX_p).trans
        (coeff_comp_open u (VA.directOpenMap f (vanishingEmptyInv OY BY hBY)) (p : ℤ) _)
    have hrhs : HA.coefficient (HA.CompactCech.moduleKArrow
          (HA.alphaToCompactMap (vanishingEmptyInv OY BY hBY))) (p : ℤ)
        (ΦY (toOpenCechH OY.openModule ⊥ p
          (relPull (g.comp f) (A := ⊥) (A' := ⊥) (fun _ h => h) ψY p α))) = aY_p :=
      coeff_emptyInv_eq OY BY hBY (p : ℤ) _
    rw [hlhs, ← hrhs]
    exact h2
  exact pushCorresponds_congr_deg f (VA.vanishingOpen OY BY) hd
    (coefficient_heq _ hd (linearEquivOfTypeEq_heq R _ hd aX_p))
    (linearEquivOfTypeEq_heq R _ hd aY_p) hp_push

/-- **(5.3.3) Smooth homotopy case**: boundary relation and canonical orientation cancellation. -/
theorem proved :
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι)
    (s' : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s')]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), t.val ≤ 1 / 3 → S (x, t) = s x) →
    (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), 2 / 3 ≤ t.val → S (x, t) = s' x) →
    IsCompact {q : B × Set.Icc (0 : ℝ) 1 | S q = 0} →
  ∀ (ι' : Type) [DecidableEq ι'] (A' : SectionDataAtlas s' ι') (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)
    (e : GA.OrientationIdentification A.toGA R O)
    (O' : GA.OrientationSystem ↥(VFC.zeros s') R) (θ' : FibreComparison R s' O')
    (e' : GA.OrientationIdentification A'.toGA R O'),
    IsStalkComparison R s O θ → IsCanonicalSectionFrame R s A l O θ e →
    GA.CompatibleIdentification A.toGA R O e →
    IsStalkComparison R s' O' θ' → IsCanonicalSectionFrame R s' A' l O' θ' e' →
    GA.CompatibleIdentification A'.toGA R O' e' →
  ∀ (h : GA.UnitsAt A.toGA.lab R) (h' : GA.UnitsAt A'.toGA.lab R)
    (v : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R)
    (v' : HA.compactCechH (VA.orientationComplex O' A'.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R),
    VA.IsVFCWith A.toGA R h O e v → VA.IsVFCWith A'.toGA R h' O' e' v' →
  ∀ (p : ℕ), p + r = n → ∀ (U : Opens B)
    (_ : ∀ q : B × Set.Icc (0 : ℝ) 1, S q = 0 → q.1 ∈ U)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) (hU' : ∀ x : ↥(VFC.zeros s'), x.val ∈ U)
    ψ ψ' Φ Φ', IsComparisonHom R s O θ U hU ψ → IsComparisonHom R s' O' θ' U hU' ψ' →
    HA.CompactCech.IsOpenCompactComparison O.openModule p Φ →
    HA.CompactCech.IsOpenCompactComparison O'.openModule p Φ' →
  ∀ (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p) a a' b b',
    IsRestriction R s A O U hU p ψ Φ α a → IsRestriction R s' A' O' U hU' p ψ' Φ' α a' →
    HEq a b → HEq a' b' → v b = v' b' := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A s' _ S hS0 hS1 hcomp
    ι' _ A' l O θ e O' θ' e' hθ hcanon hcompat hθ' hcanon' hcompat' h h' v v' hv hv'
    p hp U hSU hU hU' ψ ψ' Φ Φ' hψ hψ' hΦ hΦ' α a a' b b' ha ha' hab hab'
  haveI : CompactSpace ↥(famZeros S) := isCompact_iff_compactSpace.mp hcomp
  haveI : T2Space (B × Set.Icc (0 : ℝ) 1) := Prod.t2Space
  -- Step 1: finite covering subatlases `S₀`, `S₁`, `S_cyl` and finite cylinder atlas `Ã`
  obtain ⟨S₀, hS₀⟩ := hv.2.1
  obtain ⟨S₁, hS₁⟩ := hv'.2.1
  obtain ⟨S_cyl, hScyl⟩ := exists_finite_cylData S
  let κ := CylIdx (E := E) (n := n) (r := r) S₀ S₁ S_cyl
  let φ := cylPhi A S₀ A' S₁ S_cyl
  have hv_cyl := cylPhi_valid S φ (cylPhi_regularCover A S₀ A' S₁ S S_cyl hScyl)
  have hb_cyl := cylPhi_bdValid S φ hv_cyl
  let Atilde := boundaryAtlas S φ hv_cyl
  let Abd := GA.boundaryAtlas Atilde hb_cyl
  have hAbd_valid := atlas_toPre_valid Abd
  have hcol : IsCylCollar S s s' := ⟨hS0, hS1⟩
  -- Step 2: cylinder orientation `(Otilde, θtilde, etilde)` and opposite-sign end frames `(σ, -σ)`
  obtain ⟨Otilde, θtilde, etilde, hθtilde, hint, hetilde⟩ :=
    CylinderFrame.proved R B n r E s s' S hcol κ φ hv_cyl l
  obtain ⟨σ, hend_bot, hend_top⟩ :=
    CylinderEnds.proved R B n r E s s' S hcol κ φ hv_cyl l Otilde θtilde etilde
      hθtilde hint hetilde
  -- Step 3: trivial-group local orientability, units, and boundary orientation `(Obd, eb, heb)`
  have hΓ_cyl : ∀ I : Finset κ, Subsingleton (GA.Gamma Atilde.lab I) := fun _ =>
    (inferInstance : Subsingleton (∀ _, Unit))
  have hlo_cyl : GA.LocallyOrientable Atilde :=
    GA.locallyOrientableOver_of_subsingleton Atilde ℤ hΓ_cyl
  have hlo_bd : GA.LocallyOrientable Abd :=
    GA.locallyOrientableOver_of_subsingleton Abd ℤ hΓ_cyl
  have hu_cyl : GA.UnitsAt Atilde.lab R := fun a => by
    have h1 : @Fintype.card (Atilde.lab.Γ a) (Atilde.lab.finiteGroup a) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨(() : Unit), fun y => Subsingleton.elim (α := Unit) y ()⟩
    rw [h1, Nat.cast_one]
    exact isUnit_one
  obtain ⟨Obd, eb, heb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
      κ ↥Atilde.boundary (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1)
      Abd R hu_cyl hlo_bd
  -- Step 4: the two clopen ends `A_bot` (`t=0`) and `A_top` (`t=1`) of `∂Ã`
  have hs0 : ∀ x : B, S (x, cylBot) = s x := fun x => hS0 x cylBot (by norm_num [cylBot])
  have hs1 : ∀ x : B, S (x, cylEndOne) = s' x := fun x => hS1 x cylEndOne (by norm_num [cylEndOne])
  let P_bot := endPre S φ hv_cyl hb_cyl cylBot (Or.inl rfl) s hs0
  let P_top := endPre S φ hv_cyl hb_cyl cylEndOne (Or.inr rfl) s' hs1
  have hP_bot := endPre_valid S φ hv_cyl hb_cyl cylBot (Or.inl rfl) s hs0
  have hP_top := endPre_valid S φ hv_cyl hb_cyl cylEndOne (Or.inr rfl) s' hs1
  let A_bot := GA.Atlas.ofPre P_bot hP_bot
  let A_top := GA.Atlas.ofPre P_top hP_top
  let piece_bot := endPiece S φ hv_cyl hb_cyl cylBot (Or.inl rfl) s hs0
  let piece_top := endPiece S φ hv_cyl hb_cyl cylEndOne (Or.inr rfl) s' hs1
  let j_bot := endIncl S φ hv_cyl cylBot (Or.inl rfl) s hs0
  let hj_bot := endIncl_isOpenEmbedding S φ hv_cyl hb_cyl cylBot (Or.inl rfl) s hs0
  let j_top := endIncl S φ hv_cyl cylEndOne (Or.inr rfl) s' hs1
  let hj_top := endIncl_isOpenEmbedding S φ hv_cyl hb_cyl cylEndOne (Or.inr rfl) s' hs1
  let O_bot := pullbackOrientationSystem j_bot hj_bot Obd
  let O_top := pullbackOrientationSystem j_top hj_top Obd
  let e_bot := pullbackFrames piece_bot hP_bot hAbd_valid (fun _ => rfl) Obd eb
  let e_top := pullbackFrames piece_top hP_top hAbd_valid (fun _ => rfl) Obd eb
  have hlo_bot : GA.LocallyOrientable A_bot :=
    GA.locallyOrientableOver_of_subsingleton A_bot ℤ hΓ_cyl
  have hlo_top : GA.LocallyOrientable A_top :=
    GA.locallyOrientableOver_of_subsingleton A_top ℤ hΓ_cyl
  have hc_bot : GA.CompatibleIdentification A_bot R O_bot e_bot :=
    pullback_compatible piece_bot hP_bot hAbd_valid (fun _ => (inferInstance : Subsingleton Unit))
      (fun _ => rfl) (fun _ => rfl) Obd eb heb
  have hc_top : GA.CompatibleIdentification A_top R O_top e_top :=
    pullback_compatible piece_top hP_top hAbd_valid (fun _ => (inferInstance : Subsingleton Unit))
      (fun _ => rfl) (fun _ => rfl) Obd eb heb
  -- Step 5: VFC functionals on `∂Ã`, `A_bot`, `A_top`
  obtain ⟨w_bd, hw_bd, -⟩ := (Functional.proved Abd R hu_cyl Obd).1 hlo_bd eb heb
  obtain ⟨w_bot, hw_bot, -⟩ := (Functional.proved A_bot R hu_cyl O_bot).1 hlo_bot e_bot hc_bot
  obtain ⟨w_top, hw_top, -⟩ := (Functional.proved A_top R hu_cyl O_top).1 hlo_top e_top hc_top
  -- Step 6: Čech classes in degree `p` and degree `d~ - 1`
  have hSU' : ∀ q : ↥(famZeros S), q.val.1 ∈ U := fun q => hSU q.val q.property
  obtain ⟨ψtilde, hψtilde⟩ := exists_cylComparisonHom R S Otilde θtilde hθtilde U hSU'
  obtain ⟨Φ_tilde, ⟨hΦ_tilde, _⟩, -⟩ :=
    ImplicitAtlas.Full.XP.CechAlpha.comparison Otilde.openModule Otilde.sheaf p
  obtain ⟨Φ_bd, ⟨hΦ_bd, _⟩, -⟩ :=
    ImplicitAtlas.Full.XP.CechAlpha.comparison Obd.openModule Obd.sheaf p
  obtain ⟨Φ_bot, ⟨hΦ_bot, _⟩, -⟩ :=
    ImplicitAtlas.Full.XP.CechAlpha.comparison O_bot.openModule O_bot.sheaf p
  obtain ⟨Φ_top, ⟨hΦ_top, _⟩, -⟩ :=
    ImplicitAtlas.Full.XP.CechAlpha.comparison O_top.openModule O_top.sheaf p
  let ψ_bd_U := bdComparisonHom S φ hv_cyl hb_cyl Otilde etilde hetilde Obd eb heb U hSU' ψtilde
  let ψ_bot_U := endComparisonHom S φ hv_cyl hb_cyl cylBot (Or.inl rfl) hs0
    Otilde etilde hetilde Obd eb heb U hSU' hU ψtilde
  let ψ_top_U := endComparisonHom S φ hv_cyl hb_cyl cylEndOne (Or.inr rfl) hs1
    Otilde etilde hetilde Obd eb heb U hSU' hU' ψtilde
  have hbd_Abd : Abd.boundary = ∅ := by
    ext x; simp only [GA.Atlas.boundary, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact Set.not_mem_empty _
  have hbd_bot : A_bot.boundary = ∅ := endPre_boundary_eq_empty S φ hv_cyl hb_cyl cylBot (Or.inl rfl) hs0
  have hbd_top : A_top.boundary = ∅ := endPre_boundary_eq_empty S φ hv_cyl hb_cyl cylEndOne (Or.inr rfl) hs1
  let c_p := (vanishingEmptyEquiv Otilde ∅ rfl (p : ℤ)).symm
    (Φ_tilde (toOpenCechH Otilde.openModule ⊥ p
      (relPull (cylInto S U hSU') (A := ⊥) (A' := ⊥) (fun _ h => h) ψtilde p α)))
  let a_bd_p := (vanishingEmptyEquiv Obd Abd.boundary hbd_Abd (p : ℤ)).symm
    (Φ_bd (toOpenCechH Obd.openModule ⊥ p
      (relPull ((cylInto S U hSU').comp (GA.boundaryInclusion Atilde))
        (A := ⊥) (A' := ⊥) (fun _ h => h) ψ_bd_U p α)))
  let a_bot_p := (vanishingEmptyEquiv O_bot A_bot.boundary hbd_bot (p : ℤ)).symm
    (Φ_bot (toOpenCechH O_bot.openModule ⊥ p
      (relPull (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) ψ_bot_U p α)))
  let a_top_p := (vanishingEmptyEquiv O_top A_top.boundary hbd_top (p : ℤ)).symm
    (Φ_top (toOpenCechH O_top.openModule ⊥ p
      (relPull (zerosInto s' U hU') (A := ⊥) (A' := ⊥) (fun _ h => h) ψ_top_U p α)))
  have hp_cyl : (p : ℤ) = ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1 := by
    rw [cylDim_sub_one n r]; omega
  let c_cyl := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex Otilde ∅) q) hp_cyl c_p
  let a_bd := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex Obd Abd.boundary) q) hp_cyl a_bd_p
  let a_bot := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex O_bot A_bot.boundary) q) hp_cyl a_bot_p
  let a_top := linearEquivOfTypeEq R (fun q => HA.compactCechH (VA.orientationComplex O_top A_top.boundary) q) hp_cyl a_top_p
  -- Step 7: `w_bd a_bd = 0` by `Boundary.pushZero` (Lemma 5.2.5)
  have hw_bd_zero : w_bd a_bd = 0 :=
    Boundary.pushZero Atilde R hu_cyl Otilde hb_cyl Obd etilde hetilde eb heb hlo_cyl
      w_bd hw_bd c_cyl a_bd
      (pushCorresponds_of_vanishing_empty (cylInto S U hSU') (GA.boundaryInclusion Atilde)
        (homOrientation R n r (E := E) (openIncl U)) Otilde Obd ∅ rfl Abd.boundary hbd_Abd
        ψtilde (GA.boundaryRestriction Atilde hb_cyl Otilde Obd etilde hetilde eb heb) ψ_bd_U rfl
        p _ hp_cyl Φ_tilde hΦ_tilde Φ_bd hΦ_bd α)
  -- Step 8: `w_bd a_bd = w_bot a_bot + w_top a_top` by `SplitVFC.vfc_add_of_splits`
  let θ_bot : (VA.vanishingOpen Obd Abd.boundary).Hom
      (HA.directOpen j_bot (VA.vanishingOpen O_bot A_bot.boundary)) :=
    VA.vanishingIncl Obd Abd.boundary ≫
      pullbackOpenHom j_bot hj_bot Obd.openModule ≫
      VA.directOpenMap j_bot (vanishingEmptyInv O_bot A_bot.boundary hbd_bot)
  let θ_top : (VA.vanishingOpen Obd Abd.boundary).Hom
      (HA.directOpen j_top (VA.vanishingOpen O_top A_top.boundary)) :=
    VA.vanishingIncl Obd Abd.boundary ≫
      pullbackOpenHom j_top hj_top Obd.openModule ≫
      VA.directOpenMap j_top (vanishingEmptyInv O_top A_top.boundary hbd_top)
  have hsplit : w_bd a_bd = w_bot a_bot + w_top a_top :=
    vfc_add_of_splits hP_bot hP_top hAbd_valid piece_bot piece_top
      (splitsEnds S φ hv_cyl hb_cyl s s' hs0 hs1) hu_cyl O_bot O_top Obd e_bot e_top eb
      hlo_bot hlo_top hc_bot hc_top θ_bot θ_top
      (fun x => (pullbackStalkEquiv j_bot hj_bot Obd.openModule x).toLinearMap)
      (fun x => (pullbackStalkEquiv j_top hj_top Obd.openModule x).toLinearMap)
      (fun U x hx a => pullbackStalkEquiv_openGerm j_bot hj_bot Obd x U hx a.1)
      (fun U x hx a => pullbackStalkEquiv_openGerm j_top hj_top Obd x U hx a.1)
      (pullbackFrames_piece piece_bot hP_bot hAbd_valid (fun _ => rfl) Obd eb)
      (pullbackFrames_piece piece_top hP_top hAbd_valid (fun _ => rfl) Obd eb)
      w_bot w_top w_bd hw_bot hw_top hw_bd a_bd a_bot a_top
      (pushCorresponds_to_vanishing ((cylInto S U hSU').comp (GA.boundaryInclusion Atilde)) j_bot
        (homOrientation R n r (E := E) (openIncl U)) Obd O_bot Abd.boundary hbd_Abd
        A_bot.boundary hbd_bot ψ_bd_U (pullbackOpenHom j_bot hj_bot Obd.openModule) ψ_bot_U rfl
        p _ hp_cyl Φ_bd hΦ_bd Φ_bot hΦ_bot α)
      (pushCorresponds_to_vanishing ((cylInto S U hSU').comp (GA.boundaryInclusion Atilde)) j_top
        (homOrientation R n r (E := E) (openIncl U)) Obd O_top Abd.boundary hbd_Abd
        A_top.boundary hbd_top ψ_bd_U (pullbackOpenHom j_top hj_top Obd.openModule) ψ_top_U rfl
        p _ hp_cyl Φ_bd hΦ_bd Φ_top hΦ_top α)
  -- Step 9: identify `w_bot a_bot = σ • v b` and `w_top a_top = (-σ) • v' b'` via `CompareEnds`
  let emb_bot : ↥(↑S₀ : Set ι) ↪ κ := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let emb_top : ↥(↑S₁ : Set ι') ↪ κ :=
    ⟨fun b => Sum.inr (Sum.inl b), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  have hw_bot_eq : w_bot a_bot = (σ : ℤ) • v b :=
    end_vfc_eq A S₀ hS₀ S φ hv_cyl hb_cyl cylBot (Or.inl rfl) hs0 emb_bot (fun _ => rfl)
      l σ Otilde θtilde hθtilde etilde hetilde hend_bot Obd eb heb O θ hθ e hcanon
      hu_cyl h w_bot hw_bot v hv p hp U hSU' hU ψtilde hψtilde ψ hψ Φ_bot hΦ_bot Φ hΦ
      α a_bot_p a_bot (linearEquivOfTypeEq_heq R _ hp_cyl a_bot_p)
      ((vanishingEmptyEquiv O_bot A_bot.boundary hbd_bot (p : ℤ)).apply_symm_apply _)
      a b hab ha
  have hw_top_eq : w_top a_top = ((-σ : ℤˣ) : ℤ) • v' b' :=
    end_vfc_eq A' S₁ hS₁ S φ hv_cyl hb_cyl cylEndOne (Or.inr rfl) hs1 emb_top (fun _ => rfl)
      l (-σ) Otilde θtilde hθtilde etilde hetilde hend_top Obd eb heb O' θ' hθ' e' hcanon'
      hu_cyl h' w_top hw_top v' hv' p hp U hSU' hU' ψtilde hψtilde ψ' hψ' Φ_top hΦ_top Φ' hΦ'
      α a_top_p a_top (linearEquivOfTypeEq_heq R _ hp_cyl a_top_p)
      ((vanishingEmptyEquiv O_top A_top.boundary hbd_top (p : ℤ)).apply_symm_apply _)
      a' b' hab' ha'
  -- Step 10: cancel the unit `σ : ℤˣ` from `0 = σ • v b + (-σ) • v' b'`!
  have hsum : (σ : ℤ) • v b + ((-σ : ℤˣ) : ℤ) • v' b' = 0 := by
    rw [← hw_bot_eq, ← hw_top_eq, ← hsplit, hw_bd_zero]
  have hneg : ((-σ : ℤˣ) : ℤ) = -(σ : ℤ) := Units.val_neg σ
  rw [hneg, neg_zsmul, add_neg_eq_zero] at hsum
  have hcancel := congrArg (((σ⁻¹ : ℤˣ) : ℤ) • ·) hsum
  dsimp only at hcancel
  rw [← mul_zsmul, ← mul_zsmul] at hcancel
  have h1 : ((σ⁻¹ : ℤˣ) : ℤ) * (σ : ℤ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [h1, one_zsmul, one_zsmul] at hcancel
  exact hcancel

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
