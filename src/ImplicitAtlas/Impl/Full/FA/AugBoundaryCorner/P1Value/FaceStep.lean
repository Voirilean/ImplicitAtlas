import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.FaceValue
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.FaceGen
import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

/-!
# The face step

The face step for the corner atlases of a `GeomContext`, from the abstract statement.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport (RefValue)
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

theorem solve_sigma {R M N P Q Q' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [AddCommGroup Q'] [Module R Q'] (θ : M →ₗ[R] N) (e : N →ₗ[R] (P →ₗ[R] Q))
    (E : Q →ₗ[R] Q') (w : P) (σ : R) (hσ : σ * σ = 1) (a b : M) (hab : a = σ • b) (z : Q')
    (h : E (e (θ a) w) = z) : E (e (θ b) w) = σ • z := by
  subst hab
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul] at h
  rw [← h, smul_smul, hσ, one_smul]

section Face

variable (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t)
  (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t τ0 τ1) (hlt : τ0 < τ1)

include hfi in
theorem face_cover (u : CornerStrata c.F.toFlowCategoryDiagram t τ1)
    (h0 : (⟨τ0, hfi.1⟩ : CornerStrata c.F.toFlowCategoryDiagram t τ1) ≤ u)
    (h1 : u < ⟨τ1, le_refl τ1⟩) : u = ⟨τ0, hfi.1⟩ := by
  refine Subtype.ext ?_
  by_contra hne
  have a1 := FModule.Strata.codim_strictAnti (show u.val < τ1 from h1)
  have a2 := FModule.Strata.codim_strictAnti
    (lt_of_le_of_ne (show τ0 ≤ u.val from h0) (Ne.symm hne))
  have a3 := hfi.2.2
  omega

include hfi in
theorem face_dim :
    (c.subB.atlas t τ1).baseStrata.dim ⟨τ1, le_refl τ1⟩ =
      (c.subB.atlas t τ1).baseStrata.dim ⟨τ0, hfi.1⟩ + 1 := by
  rw [cornerAtlas_dim c t τ1 τ1 (le_refl τ1), cornerAtlas_dim c t τ1 τ0 hfi.1]
  have := hfi.2.2
  unfold cornerDim
  push_cast [this]
  ring

include hlt in
theorem face_step
    (x0 : ↥(closedStratum (c.subB.atlas t τ1).baseStrata ⟨τ0, hfi.1⟩))
    (x1 : ↥(closedStratum (c.subB.atlas t τ1).baseStrata ⟨τ1, le_refl τ1⟩))
    (h01 : x0.val = x1.val)
    (hx : (c.F.toFlowCategoryDiagram.stratification t).level x1.val.val ≤ τ0)
    (u0 : GA.NormalProductLaws (closedA c.data t hfi.1) c.R)
    (u1 : GA.NormalProductLaws (closedA c.data t (le_refl τ1)) c.R)
    (O' : GA.OrientationSystem
      ↥(closedStratum (c.subB.atlas t τ1).baseStrata ⟨τ1, le_refl τ1⟩) c.R)
    (e' : GA.OrientationIdentification (closedA c.data t (le_refl τ1)) c.R O')
    (he' : GA.CompatibleIdentification (closedA c.data t (le_refl τ1)) c.R O' e')
    (hlo : GA.LocallyOrientable (closedA c.data t (le_refl τ1)))
    (φ1 : VirtualCone (closedA c.data t (le_refl τ1)) c.R (c.data.units t τ1))
    (ja1 : HA.KArrow (HA.degreeZero (virtualAbs (closedA c.data t (le_refl τ1)) c.R
      (c.data.units t τ1))) (orientationComplex O' ∅))
    (hja1 : IsAbsoluteOrientationIdentification (closedA c.data t (le_refl τ1)) c.R
      (c.data.units t τ1) O' u1 e' ja1)
    (sx1 : c.R ⊗[ℤ] ↥((c.ω.O t τ1).fiber x1.val))
    (θ : c.R ⊗[ℤ] ↥((c.ω.O t τ1).fiber x1.val) ≃ₗ[c.R] O'.fiber x1)
    (hθB : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1))
      (y : GA.BoundaryRegular (closedA c.data t (le_refl τ1)) I)
      (p : GA.Foot (closedA c.data t (le_refl τ1)).transitions ∅ I y.val.val
        ((closedA c.data t (le_refl τ1)).base x1))
      (sx : c.R ⊗[ℤ] ↥((c.ω.O t τ1).fiber x1.val))
      (w : GA.ObsLine (closedA c.data t (le_refl τ1)).lab I c.R)
      (cc : GA.boundaryLine (closedA c.data t (le_refl τ1)) I y.val y.property c.R),
      BdValue c.data τ1 (c.Atl.atlas t τ1).atlas (c.ω.O t τ1) (c.ω.isOrientation t τ1)
          (Resolution.incIdx c.e t τ1)
          (fun J => ⟨fun z => c.hc t τ1 J z.val,
            (c.hc t τ1 J).continuous.comp continuous_subtype_val⟩)
          x1 sx I y w cc →
        (eqToHom (GA.chartLine_of_bd (closedA c.data t (le_refl τ1)) I y.val y.property c.R)).hom
          (e' I x1 y.val p (θ sx) w) = cc)
    (zl : ((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t τ1)).obj
      (pointK x0)).cycles 0)
    (σ : c.R) (hσ : σ * σ = 1)
    (Wx0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl τ1)) c.R
      (c.data.units t τ1)).app (pointK x1))).cycles 0)
    (hWx0 : (((HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl τ1)) c.R
        (c.data.units t τ1)).app (pointK x1))).iCycles 0).hom Wx0).1 =
      σ • pushTot (c.subB.atlas t τ1) (c.data.valid t τ1) c.R
        (t := ⟨τ0, hfi.1⟩) (s := ⟨τ1, le_refl τ1⟩) hlt (pointK x0) (pointK x1)
        (face_gen_hK (c.subB.atlas t τ1) x0 x1 h01) 1 (face_dim c t τ0 τ1 hfi)
        (c.data.units t τ1) 0 1 (by norm_num)
        ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t τ1)).obj
          (pointK x0)).iCycles 0).hom zl))
    (hval : ptVal (closedA c.data t (le_refl τ1)) c.R (c.data.units t τ1) φ1 O' ja1 x1
      (((HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl τ1)) c.R
        (c.data.units t τ1)).app (pointK x1))).homologyπ 0).hom Wx0) = θ sx1)
    (mu : ∀ I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1),
      C((closedA c.data t hfi.1).charts.space I,
        (c.Atl.atlas t τ0).atlas.charts.space (I.image (fun a =>
          Resolution.incIdx c.e t τ0 (restrIdx c.subB.index hfi.1 a)))))
    (hmu : ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t τ1))
      (y : (closedA c.data t hfi.1).charts.space I)
      (hl : (c.Atl.atlas t τ1).chartLevel (I.image (Resolution.incIdx c.e t τ1))
        (c.hc t τ1 I y.val) ≤ ⟨τ0, hfi.1⟩),
      HEq (mu I y) (c.Atl.identification.restr t τ0 τ1 hfi.1
        (I.image (Resolution.incIdx c.e t τ1)) ⟨c.hc t τ1 I y.val, hl⟩))
    (sx0 : c.R ⊗[ℤ] ↥((c.ω.O t τ0).fiber ⟨x1.val.val, hx⟩))
    (hs01 : ∀ (r : c.R) (g1 : ↥((c.ω.O t τ1).fiber x1.val)),
      r ⊗ₜ[ℤ] c.ω.boundaryIso t τ1 τ0 hfi x1.val.val hx g1 = sx0 →
        r ⊗ₜ[ℤ] g1 = σ • sx1) :
    CornerValue.IsRelValueAt (closedA c.data t hfi.1) c.R (c.data.units t τ1) u0 x0 zl
      (fun I y _ hy w cc => RefValue (closedA c.data t hfi.1) c.R (c.Atl.atlas t τ0).atlas
        (c.ω.O t τ0) (c.ω.isOrientation t τ0)
        (fun a => Resolution.incIdx c.e t τ0 (restrIdx c.subB.index hfi.1 a)) mu
        ⟨x1.val.val, hx⟩ sx0 I y hy w cc) := by
  refine face_gen (c.subB.atlas t τ1) (c.data.valid t τ1) c.R (t := ⟨τ0, hfi.1⟩)
    (s := ⟨τ1, le_refl τ1⟩) hlt (face_cover c t τ0 τ1 hfi) (face_dim c t τ0 τ1 hfi)
    (c.data.units t τ1) x0 x1 h01 u0 u1 O' e' he' hlo φ1 ja1 hja1 zl σ hσ Wx0 hWx0 _ ?_
  intro I y p hy w cc hcc
  obtain ⟨g, r, hsx, y', hy'v, hf', hy', φ, hφc, hφ, hd, χ, hχv, hχ, hn, wz, cz, cR,
    h1, h2, h3, rfl⟩ := hcc
  have ey : χ y = y' := Subtype.ext ((hχv y).trans hy'v.symm)
  subst ey
  have hlev : ∀ z : (closedA c.data t hfi.1).Regular I,
      (c.Atl.atlas t τ1).chartLevel (I.image (Resolution.incIdx c.e t τ1))
        (c.hc t τ1 I z.val.val) ≤ ⟨τ0, hfi.1⟩ := fun z => by
    change ((c.Atl.atlas t τ1).chartLevel _ (c.hc t τ1 I z.val.val)).1 ≤ τ0
    rw [← c.level t τ1 I z.val.val]
    exact z.val.property
  have hK : I.image (fun a => Resolution.incIdx c.e t τ0 (restrIdx c.subB.index hfi.1 a)) =
      (I.image (Resolution.incIdx c.e t τ1)).image (restrIdx c.Atl.index hfi.1) := by
    rw [Finset.image_image]
    rfl
  obtain ⟨g1, hg1, hdeg, H⟩ := face_value c t τ0 τ1 hfi hlt x1.val.val hx I _ hK y hy χ hlev
    (fun z => (heq_of_eq (hχv z)).trans (hmu I z.val (hlev z))) hχ hy' hf' hn φ
    (fun v a _ => hφc v a) hφ hd g cz wz h1 w cR h2 h3
  have hrg : r ⊗ₜ[ℤ] g1 = σ • sx1 := hs01 r g1 (by rw [hg1]; exact hsx.symm)
  have HB := H r
  refine ⟨hdeg, cR, r, rfl, fun p1 => ?_⟩
  have hBd := hθB I (faceKappa c t τ0 τ1 hfi.1 hlt I y) p1 (r ⊗ₜ[ℤ] g1) w _ HB
  have h4 := solve_sigma θ.toLinearMap _ _ w σ hσ (r ⊗ₜ[ℤ] g1) sx1 hrg _ hBd
  rw [hval]
  exact (heq_of_eq h4).trans (smul_castL_heq _ hdeg σ r _)

end Face

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value
