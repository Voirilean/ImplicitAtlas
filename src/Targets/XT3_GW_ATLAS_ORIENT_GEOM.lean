import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryStages
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Regular
import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.Main

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Targets.XT3_GW_ATLAS_ORIENT_GEOM

section GammaTransport

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- The regular locus is preserved by `ThickenedMap.Gamma α`. -/
theorem act_mem_locus (γ : ThickenedMap.Gamma α) {x : ThickenedMapSpace J β α}
    (hx : x ∈ Vertical.locus J β α) : γ • x ∈ Vertical.locus J β α := by
  obtain ⟨a, rfl, hreg⟩ := hx
  exact ⟨StableThickened.act γ a, rfl,
    ImplicitAtlas.Impl.Full.GW.ChartEquivariance.regular_act γ hreg⟩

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

/-- Purely constructive `γ`-transport of an `AnchorData` from `z` to `γ • z`, with zero changes
to `AnchorData` itself: keeps `H0, H1, P, R, ι, ψ, q_map, r_base, π, θ` identically (up to the
propositional `center` equality on `ker(fderiv b.F b.center)`). -/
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

section EquivariantStage

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(Vertical.locus J β α)]

/-- Purely additive equivariant strengthening of `LocalModelsAnchored` (`SmoothOrientGeometryStages`):
preserves every existing field of `LocalModelsAnchored` verbatim and adds the `γ`-transport
comparison clause against `actAnchor D₁ γ` at `T z` for `e_γ = T.symm.toPartialHomeomorph.trans e`. -/
def EquivariantLocalModelsAnchored (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J)
    [TopologicalSpace ↥(Vertical.locus J β α)] (m : ℕ) : Prop :=
  let d := Module.finrank ℝ (Coeff α)
  ∃ (k : ℕ) (coeffBasis : Par d ≃ₗ[ℝ] Coeff α)
    (r : ∀ z : ↥(Vertical.locus J β α), Seen z m → ChartOf J β α m)
    (a : ∀ z : ↥(Vertical.locus J β α), Seen z m → ModelAt m d),
    (∀ z h, SmoothAt (r z h) z ∧ Anchored z (a z h)) ∧
    ∀ e : ChartOf J β α m, ∀ x, SmoothAt e x →
      ∃ (U : Set ↥(Vertical.locus J β α)), U ∈ 𝓝 x ∧ IsPathConnected U ∧
      ∃ (E H : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
        (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (_ : CompleteSpace H)
        (I : ContinuousComplexStruct E) (K : ContinuousComplexStruct H)
        (f : ↥(Vertical.locus J β α) → Fibre m d E H I K),
        ContinuousOn (fun z => (f z).D) U ∧ ContinuousOn (fun z => (f z).C) U ∧
        (∀ q, ContinuousOn (fun z => ((f z).frame q).val) U) ∧
        ∀ z ∈ U,
          ∃ (H0 H1 : Type) (_ : AddCommGroup H0) (_ : Module ℂ H0)
            (_ : AddCommGroup H1) (_ : Module ℂ H1)
            (D₁ : AnchorData (m := m) k coeffBasis H0 H1 z (ModelAt.mk E H I K (f z))),
            (∀ hz : SmoothAt e z, ∀ L, Between e (r z ⟨e, hz⟩) z L →
              ∃ D₂ : AnchorData (m := m) k coeffBasis H0 H1 z (a z ⟨e, hz⟩),
                CompatibleAt D₂ D₁ L) ∧
            ∀ (γ : ThickenedMap.Gamma α)
              (T : ↥(Vertical.locus J β α) ≃ₜ ↥(Vertical.locus J β α))
              (_ : ∀ y, (T y).val = γ • y.val)
              (_ : SmoothAt e z)
              (hz' : SmoothAt (T.symm.toPartialHomeomorph.trans e) (T z))
              (L' : Par m ≃ₗ[ℝ] Par m),
              Between (T.symm.toPartialHomeomorph.trans e)
                (r (T z) ⟨T.symm.toPartialHomeomorph.trans e, hz'⟩) (T z) L' →
              ∃ D₂' : AnchorData (m := m) k coeffBasis H0 H1
                  ⟨γ • z.val, act_mem_locus γ z.2⟩
                  (a (T z) ⟨T.symm.toPartialHomeomorph.trans e, hz'⟩),
                CompatibleAt D₂' (actAnchor D₁ γ) L'

end EquivariantStage

/-- Purely additive equivariant strengthening of `SmoothOrient.IndexFrame.GeometryStages.LocalStage`. -/
def EquivariantLocalStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      (∀ (e f : ChartOf _ β (FinFam data A) m) z, SmoothAt e z → SmoothAt f z →
        TransitionPoint e f z) → EquivariantLocalModelsAnchored _ β (FinFam data A) m))

/-- Card C-b target statement: from `ChartExistence` and `EquivariantLocalStage`, produce the exact
`Γ_I`-equivariant continuous orientation on `Vertical.smoothPart` required as the premise of Card
C-a (`XT3_GW_ATLAS_ORIENT_TOPO`). -/
def AtlasOrientGeomStatement : Prop :=
  SmoothOrient.ChartExistence →
  EquivariantLocalStage →
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
    (β : H₂ X) (D : GraphMetrics X) (g n : ℕ), D.DMCompatible → atlas.Holomorphic →
    ∀ (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J),
      (∀ I, ChartObligations J β (FinFam data I)) →
      Incidence data β D →
      Gluing data β D →
      ∀ (c : ℤ), FirstChernNumber J β c →
      ∀ τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I),
        (∀ I, Vertical.TopologyFor D (τ I)) →
        (∀ I, @T2Space _ (τ I)) →
        ∀ I : Finset Idx,
          letI := τ I
          letI := paramTopology (FinFam data I)
          let d := Module.finrank ℝ (Coeff (FinFam data I))
          let m := virtualDimension g n (Module.finrank ℝ V) c + (d : ℤ)
          let R := Vertical.locus J β (FinFam data I)
          IsOpen R →
          (∀ x ∈ R, localModel (τ I) ⊤ x ∧ 0 ≤ m) →
          (∀ (Y : Type) [TopologicalSpace Y] (_ : ↥R ≃ₜ Y),
            AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m.toNat) →
          ∃ Y : Type, ∃ _ : TopologicalSpace Y,
            ∃ e : ↥(Vertical.locus J β (FinFam data I)) ≃ₜ Y,
            ∃ f : ∀ x : ↥(e '' Vertical.smoothPart J β (FinFam data I)),
              Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I)) ≃ₗ[ℤ]
                Vertical.localLine (Y := Y) m.toNat x.val,
              Vertical.continuousOrientation m.toNat (e '' Vertical.smoothPart J β (FinFam data I)) f ∧
              ∀ (γ : ThickenedMap.Gamma (FinFam data I))
                (T : C(Y, Y)) (_ : ∀ y : Y, (e.symm (T y)).val = γ • (e.symm y).val)
                (ρ : C(Coeff (FinFam data I), Coeff (FinFam data I)))
                (_ : ∀ u i, ρ u i = (data i.val).obstruction.act (γ i) (u i))
                (x : ↥(e '' Vertical.smoothPart J β (FinFam data I)))
                (hx' : T x.val ∈ e '' Vertical.smoothPart J β (FinFam data I))
                (hmapsY : ∀ y ∈ ({x.val}ᶜ : Set Y), T y ∈ ({T x.val}ᶜ : Set Y))
                (hmapsE : ∀ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))),
                  ρ u ∈ ({(0 : Coeff (FinFam data I))}ᶜ : Set (Coeff (FinFam data I))))
                (v : Vertical.localLine (Y := Coeff (FinFam data I)) d (0 : Coeff (FinFam data I))),
                AN.SingHom.relMap T hmapsY m.toNat (f x v) =
                  f ⟨T x.val, hx'⟩ (AN.SingHom.relMap ρ hmapsE d v)

end ImplicitAtlas.Targets.XT3_GW_ATLAS_ORIENT_GEOM

/-- Pardon §9.2、Prop. 9.2.6(iii) & B.13 · 光滑层 Γ_I-等变连续定向（几何部分） -/
theorem verify_XT3_GW_ATLAS_ORIENT_GEOM :
    ImplicitAtlas.Targets.XT3_GW_ATLAS_ORIENT_GEOM.AtlasOrientGeomStatement :=
  @ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.Main.proved

end
