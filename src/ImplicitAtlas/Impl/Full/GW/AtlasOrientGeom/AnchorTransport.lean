import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.SmoothTransport
import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryStages

/-!
# Pure-`def` Target Contract Mirror (Part 1): `actAnchor` & Helper Definitions

Defines the transparent `def` copies of `coeffParEquiv`, `rebaseCoeff`, `actModelAt`,
`actVerticalCover`, `actVerticalModel`, `actVerticalChart`, `actVerticalChart_center`, and
`actAnchor` matching `src/Targets/XT3_GW_ATLAS_ORIENT_GEOM.lean` by `isDefEq` without importing
`Targets.*`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

section GammaTransport

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Action of `γ : ThickenedMap.Gamma α` on `Par (finrank ℝ (Coeff α))` conjugated by `coeffBasis`. -/
def coeffParEquiv (coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α)
    (γ : ThickenedMap.Gamma α) :
    Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Par (Module.finrank ℝ (Coeff α)) :=
  (coeffBasis.trans (ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ)).trans coeffBasis.symm

/-- Rebasing `Q m d = Par m × (Marks × Par d)` on the third (`Par d`) factor only. -/
def rebaseCoeff (m : ℕ) {d : ℕ} (R : Par d ≃ₗ[ℝ] Par d) : Q m d ≃ₗ[ℝ] Q m d :=
  (LinearEquiv.refl ℝ (Par m)).prod ((LinearEquiv.refl ℝ Marks).prod R)

/-- `γ`-transport of a `ModelAt`: rebases the `Par d` slot of `frame` by `(coeffParEquiv γ)⁻¹`. -/
def actModelAt (a : ModelAt m (Module.finrank ℝ (Coeff α)))
    (coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α)
    (γ : ThickenedMap.Gamma α) : ModelAt m (Module.finrank ℝ (Coeff α)) :=
  a.rebase (rebaseCoeff m (coeffParEquiv coeffBasis γ).symm)

/-- Transport a `Vertical.Cover` along `ThickenedMap.act γ` (domain and `u` are unchanged). -/
def actVerticalCover {a : ThickenedMap J β α} (H : Vertical.Cover a)
    (γ : ThickenedMap.Gamma α) : Vertical.Cover (a.act γ) where
  count := H.count
  dim := H.dim
  frame := H.frame
  coord := H.coord
  smooth := H.smooth
  inv := H.inv
  core := H.core
  isOpen := H.isOpen
  compact := H.compact
  covers := H.covers
  center := H.center
  fits := H.fits

/-- Transport a `Vertical.Model` along `ThickenedMap.act γ`: `U, E, Y, ξ, η` are unchanged,
and `coeff` is postcomposed with `ChartEquivariance.actCoeff γ`. -/
def actVerticalModel {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Vertical.Model a k p)
    (γ : ThickenedMap.Gamma α) : Vertical.Model (a.act γ) k p where
  order := M.order
  H := actVerticalCover M.H γ
  U := M.U
  E := M.E
  coeff := M.coeff.trans (ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ)
  Y := M.Y
  ξ := M.ξ
  η := M.η
  source := M.source
  target := M.target
  snorm := M.snorm
  tnorm := M.tnorm

/-- Transport a `Vertical.Chart` along `ThickenedMap.act γ`: `F` and `toCoordinates` are
unchanged, `φ` is acted on by `γ`, and `center` is preserved propositionally. -/
def actVerticalChart {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Vertical.Model a k p}
    (b : Vertical.Chart M) (γ : ThickenedMap.Gamma α) :
    Vertical.Chart (actVerticalModel M γ) where
  exp := b.exp
  based := b.based
  smooth := b.smooth
  linearization := b.linearization
  transport := b.transport
  complexLinear := b.complexLinear
  identity := b.identity
  smoothTransport := b.smoothTransport
  radius := b.radius
  isOpen := b.isOpen
  zero_mem := b.zero_mem
  continuousRep := b.continuousRep
  φ t i z := γ i • b.φ t i z
  extendsMap := by
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · funext i z
      change γ i • b.φ 0 i z = γ i • a.φ i z
      rw [b.extendsMap.1]
    · exact ((α i).family.actC (γ i)).continuous.comp_continuousOn (b.extendsMap.2 i).1
    · intro t ht
      exact ImplicitAtlas.Impl.Full.GW.ChartEquivariance.movingIdentification_smul
        (α i) a.domain (Vertical.vary b.toCoordinates t) (b.φ t i)
        ((b.extendsMap.2 i).2 t ht) (γ i)
  F := b.F
  equation := by
    intro q hq
    refine (b.equation q hq).trans ?_
    funext z v
    unfold Vertical.raw
    dsimp only
    congr 1
    have hres : residual
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (Vertical.vary b.toCoordinates q.1))
        (fun i => (α i).pulled a.domain (Vertical.vary b.toCoordinates q.1) (b.φ q.1 i))
        (M.coeff q.2) =
      residual
        (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (Vertical.vary b.toCoordinates q.1))
        (fun i => (α i).pulled a.domain (Vertical.vary b.toCoordinates q.1) (fun x => γ i • b.φ q.1 i x))
        ((actVerticalModel M γ).coeff q.2) := by
      refine (residual_congr _ _ _ _ _ (fun i => ?_)).symm
      exact ImplicitAtlas.Impl.Full.GW.ChartEquivariance.pulledForm_smul_of_moving
        ((b.extendsMap.2 i).2 q.1 hq) (γ i) (M.coeff q.2 i)
    exact congrFun (congrFun hres z) v
  differentiable := b.differentiable

theorem actVerticalChart_center {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    {M : Vertical.Model a k p} (b : Vertical.Chart M) (γ : ThickenedMap.Gamma α) :
    (actVerticalChart b γ).center = b.center := by
  refine Prod.ext rfl ?_
  change (M.coeff.trans (ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ)).symm
      (ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ a.param) = M.coeff.symm a.param
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]

/-- Purely constructive `γ`-transport of an `AnchorData` from `z` to `γ • z`. -/
def actAnchor {k : ℕ} {coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α}
    {H0 H1 : Type} [AddCommGroup H0] [Module ℂ H0] [AddCommGroup H1] [Module ℂ H1]
    {z : ↥(Vertical.locus J β α)} {a : ModelAt m (Module.finrank ℝ (Coeff α))}
    (D : AnchorData k coeffBasis H0 H1 z a) (γ : ThickenedMap.Gamma α) :
    AnchorData k coeffBasis H0 H1
      ⟨γ • z.val, act_mem_locus γ z.2⟩ (actModelAt a coeffBasis γ) :=
  let b' := actVerticalChart D.b γ
  let hcenter : b'.center = D.b.center := actVerticalChart_center D.b γ
  let hker : LinearMap.ker (fderiv ℝ b'.F b'.center).toLinearMap =
      LinearMap.ker (fderiv ℝ D.b.F D.b.center).toLinearMap := by
    change LinearMap.ker (fderiv ℝ D.b.F b'.center).toLinearMap = _
    rw [hcenter]
  let eker : LinearMap.ker (fderiv ℝ b'.F b'.center).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker (fderiv ℝ D.b.F D.b.center).toLinearMap :=
    LinearEquiv.ofEq _ _ hker
  { r := StableThickened.act γ D.r
    hclass := by
      change γ • D.r.classOf = γ • z.val
      rw [D.hclass]
    hnodes := D.hnodes
    N := actVerticalModel D.N γ
    b := b'
    hreg := by
      change verticalRegular D.b.F b'.center (thickAut (D.r.val.act γ))
      rw [hcenter, ImplicitAtlas.Impl.Full.GW.ChartEquivariance.thickAut_act]
      exact D.hreg
    P := D.P
    R := D.R
    hD := fun u v ev t => by
      change a.M.D (D.P (u, v, ev, t)) = D.R (fderiv ℝ D.b.F b'.center (v, ev))
      rw [hcenter]
      exact D.hD u v ev t
    hC := D.hC
    hJ := D.hJ
    hK := D.hK
    hFrame00 := fun t => by
      change (a.M.frame (0, 0, (coeffParEquiv coeffBasis γ).symm t)).val =
        D.P (0, 0, 0, (D.N.coeff.trans
          (ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ)).symm (coeffBasis t))
      rw [D.hFrame00]
      simp only [coeffParEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    hFrameExtra := fun q => by
      change (D.P.symm (a.M.frame (q.1, q.2.1, (coeffParEquiv coeffBasis γ).symm q.2.2)).val).2.2.2 =
        (D.N.coeff.trans
          (ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ)).symm (coeffBasis q.2.2)
      rw [D.hFrameExtra]
      simp only [coeffParEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    ι := D.ι
    hι := D.hι
    ψ := D.ψ
    h_exM := D.h_exM
    q_map := D.q_map
    hq := D.hq
    h_exB := D.h_exB
    π := D.π.comp eker.toLinearMap
    θ := D.θ.comp eker.toLinearMap
    r_base := D.r_base
    h_rel := fun w => D.h_rel (eker w)
    hFrameBase := fun x p t => D.hFrameBase x p ((coeffParEquiv coeffBasis γ).symm t)
    hFrameKer := fun w => by
      change (a.M.frame (D.π (eker w), D.θ (eker w), (coeffParEquiv coeffBasis γ).symm 0)).val =
        D.P (0, w.1.1, w.1.2, 0)
      rw [map_zero]
      exact D.hFrameKer (eker w) }

end GammaTransport

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
