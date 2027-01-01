import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowRegFundParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Basic

/-!
# Prop. 5.3.4 regular fundamental-class match (Part A): rigid Čech functional bridge

Proves `AgreementParts.RegularZeroRigidFunctionalBridge`: for any `SectionMatchChoice D`
and any relative cycle `a : (DR.relativeFiber D.W.res).cycles (n - r)`, evaluating the
absolute local Steenrod lift `D.z_loc` via `evalLoc` on the rigid Čech projection of `[a]`
agrees with the virtual pushforward functional `D.I'.τ (VA.virtualPushClass _ _ _ (D.W.μ_* [a]))`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundBridge

private theorem projectDerivedDual_dualArrow
    {C_abs C_rel : DR.Cochains ℚ}
    (P_abs : DR.Model C_abs) (P_rel : DR.Model C_rel)
    (f : P_rel.source ⟶ P_abs.source)
    (M : ModuleCat.{0} ℚ) (k : ℤ)
    (x : (DR.derivedDual P_abs.source M).homology (-k))
    (a : P_rel.source.cycles k) :
    DR.projectDerivedDual P_abs M k x
        (DR.modelCohomology P_abs k
          (P_abs.source.homologyπ k (HomologicalComplex.cyclesMap f k a))) =
      DR.projectDerivedDual P_rel M k
        (HomologicalComplex.homologyMap (DR.dualArrow f M) (-k) x)
        (DR.modelCohomology P_rel k (P_rel.source.homologyπ k a)) := by
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((DR.derivedDual P_abs.source M).homologyπ (-k))) x
  have hnat_w :
      HomologicalComplex.homologyMap (DR.dualArrow f M) (-k)
          ((DR.derivedDual P_abs.source M).homologyπ (-k) w) =
        (DR.derivedDual P_rel.source M).homologyπ (-k)
          (HomologicalComplex.cyclesMap (DR.dualArrow f M) (-k) w) :=
    congrArg (fun m => m w) (HomologicalComplex.homologyπ_naturality (DR.dualArrow f M) (-k))
  rw [hnat_w]
  change DR.cohomologyProjection P_abs M k _ _ = DR.cohomologyProjection P_rel M k _ _
  rw [DR.projection_formula, DR.projection_formula]
  have hi_a : P_abs.source.iCycles k (HomologicalComplex.cyclesMap f k a) =
      f.f k (P_rel.source.iCycles k a) :=
    congrArg (fun m => m a) (HomologicalComplex.cyclesMap_i f k)
  have hi_w : (DR.derivedDual P_rel.source M).iCycles (-k)
        (HomologicalComplex.cyclesMap (DR.dualArrow f M) (-k) w) =
      (DR.dualArrow f M).f (-k) ((DR.derivedDual P_abs.source M).iCycles (-k) w) :=
    congrArg (fun m => m w) (HomologicalComplex.cyclesMap_i (DR.dualArrow f M) (-k))
  rw [hi_a, hi_w]
  rfl

private theorem bridge_of_resolution
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {k : ℤ} {A : GA.Atlas X ι k}
    {h : GA.UnitsAt A.lab ℚ} {O : GA.OrientationSystem X ℚ} [CompactSpace ↥A.boundary]
    {I : VirtualInput A ℚ h O} (W : VirtualResolution I)
    (z_rel : ↥(SA.relativeSteenrodH ℚ (W.T.lift.pushforward ℚ) k))
    (z_loc : ↥((localSteenrod ℚ W.S.B).homology (-k)))
    (hV : IsVirtualClass W z_rel)
    (hlift : SA.steenrodToRelative ℚ (W.T.lift.pushforward ℚ) k z_loc = z_rel)
    (a : (DR.relativeFiber W.res).cycles k) :
    AgreementParts.evalLoc W z_loc
        (HomologicalComplex.homologyMap
          (W.φ ≫ DR.fiberProj (DR.closedRestriction I.pair)) k
          ((DR.relativeFiber W.res).homologyπ k a)) =
      I.τ (VA.virtualPushClass A ℚ h
        (HomologicalComplex.homologyMap W.μ k
          ((DR.relativeFiber W.res).homologyπ k a))) := by
  have hproj :
      I.τ (VA.virtualPushClass A ℚ h
          (HomologicalComplex.homologyMap W.μ k
            ((DR.relativeFiber W.res).homologyπ k a))) =
        DR.projectDerivedDual W.model (ModuleCat.of ℚ ℚ) k
          (DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
            (DR.coefficientZero (ModuleCat.of ℚ ℚ)) (-k) (DR.KHom.mk W.y))
          (HomologicalComplex.homologyMap W.φ k ((DR.relativeFiber W.res).homologyπ k a)) :=
    (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.projection W a).symm
  have hclass :
      DR.HomProduct.shiftEquiv (DR.relativeFiber W.res)
          (DR.coefficientZero (ModuleCat.of ℚ ℚ)) (-k) (DR.KHom.mk W.y) =
        HomologicalComplex.homologyMap (DR.dualArrow (DR.fiberProj W.res) (ModuleCat.of ℚ ℚ)) (-k)
          (HomologicalComplex.homologyMap W.Θ.hom (-k) z_loc) := by
    rw [← hV, ← hlift]
    have hnat := congrArg (fun m => m z_loc)
      (SA.steenrodToRelative_naturality ℚ (W.T.lift.pushforward ℚ)
        (DR.dualArrow W.res (ModuleCat.of ℚ ℚ)) W.ΘY.hom W.Θ.hom W.pushes k)
    dsimp only at hnat
    change HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-k)
        ((SA.steenrodToRelative ℚ (W.T.lift.pushforward ℚ) k ≫
          SA.relativeSteenrodMap ℚ (W.T.lift.pushforward ℚ)
            (DR.dualArrow W.res (ModuleCat.of ℚ ℚ)) W.ΘY.hom W.Θ.hom W.pushes k) z_loc) = _
    rw [← hnat]
    change (HomologicalComplex.homologyMap W.Θ.hom (-k) ≫
        HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.inr (DR.dualArrow W.res (ModuleCat.of ℚ ℚ))) (-k) ≫
        HomologicalComplex.homologyMap (W.t.hom ≫ W.e.hom) (-k)) z_loc = _
    rw [← HomologicalComplex.homologyMap_comp, ← Category.assoc,
      W.identifiesCone.1, W.coneComparison.2]
    rfl
  have harg :
      HomologicalComplex.homologyMap
          (W.φ ≫ DR.fiberProj (DR.closedRestriction I.pair)) k
          ((DR.relativeFiber W.res).homologyπ k a) =
        DR.modelCohomology (AgreementParts.absModel W) k
          ((complex917 W.S.B W.S.frames).homologyπ k
            (HomologicalComplex.cyclesMap (DR.fiberProj W.res) k a)) := by
    rw [DR.CompactDual.Resolution.homologyMap_eq_of_homotopic W.φ_proj k]
    change HomologicalComplex.homologyMap (DR.fiberProj W.res ≫ (AgreementParts.absModel W).toComplex) k
        ((DR.relativeFiber W.res).homologyπ k a) = _
    rw [HomologicalComplex.homologyMap_comp]
    have hnat_a :
        HomologicalComplex.homologyMap (DR.fiberProj W.res) k
            ((DR.relativeFiber W.res).homologyπ k a) =
          (complex917 W.S.B W.S.frames).homologyπ k
            (HomologicalComplex.cyclesMap (DR.fiberProj W.res) k a) :=
      congrArg (fun m => m a) (HomologicalComplex.homologyπ_naturality (DR.fiberProj W.res) k)
    change DR.modelCohomology (AgreementParts.absModel W) k
        (HomologicalComplex.homologyMap (DR.fiberProj W.res) k
          ((DR.relativeFiber W.res).homologyπ k a)) = _
    rw [hnat_a]
  rw [hproj, hclass]
  unfold AgreementParts.evalLoc
  rw [harg]
  exact projectDerivedDual_dualArrow (AgreementParts.absModel W) W.model
    (DR.fiberProj W.res) (ModuleCat.of ℚ ℚ) k
    (HomologicalComplex.homologyMap W.Θ.hom (-k) z_loc) a

theorem proved : AgreementParts.RegularZeroRigidFunctionalBridge := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ D a
  convert bridge_of_resolution D.W D.z_rel D.z_loc D.hV D.hlift a

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundBridge
end
