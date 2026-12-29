import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformFamilySplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjSplit

/-!
# Flat split specification for `XT3_FA2_HOFER_GLUE_NAT_PATH_KERS` ([FH93, Prop. 9 & Thm. 10]; Pardon §C.13.5)

Decomposes `FloerPathDeformKersStep` into four independent flat proof obligations on smooth
end-constant Floer cylinder maps, bypassing arbitrary `srcTransport`/`tgtTransport` compatibility
in `FloerPathDeformGeom` via the determinant-bundle reduction (`KernelFamilyFromSign`) and
connectedness assembly (`SignAssembly`):

1. `FloerPathKersSmoothRightInv` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_RINV`):
   Uniform `L²`-bounded glued right inverse on neck-supported `(0, 1)`-forms for smooth
   end-constant matching pairs with `stdAuxInnerProduct` (2-piece analogue of
   `Associativity.TripleLinear` / smooth end-constant specialization of `FloerGluingRightInv`).
2. `FloerPathKersSmoothStabHom` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_STAB`):
   Stabilization-choice invariance (`FloerGluingSignNatural`) on any fixed smooth end-constant
   matching pair with `stdAuxInnerProduct`, curried on `FloerPathKersSmoothRightInv`.
3. `FloerPathKersWeightReduce` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_WEIGHT`):
   Weight-scaling reduction (`0 < δ' < δ`) of `FloerGluingSignNatural` for smooth end-constant
   pairs at fixed `(path, map)` via `WeightLift` and weighted Sobolev inclusion.
4. `FloerPathKersFixedWeightLocal` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_LOCAL`):
   Local-in-`t` fixed-weight path-deformation naturality (`FloerGluingSignNatural`) around any
   `t₀ : unitInterval` along continuous matching `FloerStage` curves with fixed smooth
   end-constant cylinder maps, curried on `FloerPathKersSmoothRightInv`.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- A Floer cylinder map is smooth and constant along the asymptotic loops outside a compact
cylinder segment `|y 1| ≤ S`. -/
noncomputable def IsSmoothEndConstantMap {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) : Prop :=
  (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (u.outward true)) ∧
  ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
    u.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)

/-- Long-neck orientation naturality between two matching Floer pairs `(m₁, m₂)` and `(m₁', m₂')`
at fixed weight `δ`, tube `A`, and compactly supported stabilizations `(C₁₀, C₂₀)` and
`(C₁₁, C₂₁)` with `stdAuxInnerProduct`. -/
noncomputable def FloerGluingSignNatural (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ)
    (A : FloerTube q)
    (C₁₀ : FloerCompactStabilization m₁) (C₂₀ : FloerCompactStabilization m₂)
    (C₁₁ : FloerCompactStabilization m₁') (C₂₁ : FloerCompactStabilization m₂') : Prop :=
  ∃ L₀ : ℝ, ∀ (L : ℝ), L₀ ≤ L →
    ∀ (d₀ : FloerGluingDiagram m₁ m₂) (S₀ : FloerStabilization d₀)
      (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
        stabilizedKernel d₀.glued.op S₀.L₃)
      (Φ₀ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₀.glued.orientation)
      (d₁ : FloerGluingDiagram m₁' m₂') (S₁ : FloerStabilization d₁)
      (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
        stabilizedKernel d₁.glued.op S₁.L₃)
      (Φ₁ : (m₁'.orientation ⊗[ℤ] m₂'.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
      (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
      (t₃ : FloerTransport d₀.glued d₁.glued),
      d₀.IsPregluing A L → d₀.L2Sub = ⊤ →
      S₀.Matches C₁₀ C₂₀ (stdAuxInnerProduct (C₁₀.n + C₂₀.n)) → S₀.Glued κ₀ →
      FloerGluingFormula d₀ S₀ κ₀ Φ₀ →
      d₁.IsPregluing A L → d₁.L2Sub = ⊤ →
      S₁.Matches C₁₁ C₂₁ (stdAuxInnerProduct (C₁₁.n + C₂₁.n)) → S₁.Glued κ₁ →
      FloerGluingFormula d₁ S₁ κ₁ Φ₁ →
      ∀ (x₁ : m₁.orientation) (x₂ : m₂.orientation),
        Φ₁ (t₁.orientation h x₁ ⊗ₜ[ℤ] t₂.orientation h x₂) =
          t₃.orientation h (Φ₀ (x₁ ⊗ₜ[ℤ] x₂))

/-- Sub-goal 1 (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_RINV`): uniform `L²`-bounded glued right inverse
on neck-supported `(0, 1)`-forms for smooth end-constant matching pairs with `stdAuxInnerProduct`. -/
noncomputable def FloerPathKersSmoothRightInv : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    IsSmoothEndConstantMap m₁.stage.map →
    IsSmoothEndConstantMap m₂.stage.map →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          Function.Surjective (stabilizedValue d.glued.op L₃) ∧
          ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
            d.glued.tgt.rel y η →
            (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
            ∃ w : Aux (C₁.n + C₂.n) × d.glued.W,
              stabilizedValue d.glued.op L₃ w = y ∧
              gluedL2NormSq d hL2 (stdAuxInnerProduct (C₁.n + C₂.n)) w ≤
                C * (gluingNeckFormNorm d A η) ^ 2

/-- Sub-goal 2 (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_STAB`): stabilization-choice invariance of
gluing orientations on a fixed smooth end-constant matching pair with `stdAuxInnerProduct`. -/
noncomputable def FloerPathKersSmoothStabHom : Prop :=
  FloerGluingPreglue →
  FloerGluingLinear →
  FloerPathKersSmoothRightInv →
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    IsSmoothEndConstantMap m₁.stage.map →
    IsSmoothEndConstantMap m₂.stage.map →
    ∀ (A : FloerTube q)
      (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂),
      FloerGluingSignNatural h m₁ m₁ m₂ m₂ A C₁ C₂ C₁' C₂'

/-- Sub-goal 3 (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_WEIGHT`): weight-scaling reduction (`0 < δ' < δ`)
of `FloerGluingSignNatural` for smooth end-constant matching pairs at fixed `(path, map)`. -/
noncomputable def FloerPathKersWeightReduce : Prop :=
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ δ' : ℝ},
    0 < δ' → δ' < δ →
    ∀ (m₁ m₁' : FloerModelledDatum T p q k δ)
      (m₂ m₂' : FloerModelledDatum T q r k δ)
      (m₁_lo m₁'_lo : FloerModelledDatum T p q k δ')
      (m₂_lo m₂'_lo : FloerModelledDatum T q r k δ'),
      m₁.stage.path.matches m₂.stage.path →
      m₁'.stage.path.matches m₂'.stage.path →
      m₁.stage.map = m₁'.stage.map →
      m₂.stage.map = m₂'.stage.map →
      IsSmoothEndConstantMap m₁.stage.map →
      IsSmoothEndConstantMap m₂.stage.map →
      m₁_lo.stage.path = m₁.stage.path → m₁_lo.stage.map = m₁.stage.map →
      m₂_lo.stage.path = m₂.stage.path → m₂_lo.stage.map = m₂.stage.map →
      m₁'_lo.stage.path = m₁'.stage.path → m₁'_lo.stage.map = m₁'.stage.map →
      m₂'_lo.stage.path = m₂'.stage.path → m₂'_lo.stage.map = m₂'.stage.map →
      ∀ (A : FloerTube q)
        (C₁₀ : FloerCompactStabilization m₁) (C₂₀ : FloerCompactStabilization m₂)
        (C₁₁ : FloerCompactStabilization m₁') (C₂₁ : FloerCompactStabilization m₂'),
        (∀ (C₁₀_lo : FloerCompactStabilization m₁_lo) (C₂₀_lo : FloerCompactStabilization m₂_lo)
           (C₁₁_lo : FloerCompactStabilization m₁'_lo) (C₂₁_lo : FloerCompactStabilization m₂'_lo),
          FloerGluingSignNatural h m₁_lo m₁'_lo m₂_lo m₂'_lo A C₁₀_lo C₂₀_lo C₁₁_lo C₂₁_lo) →
        FloerGluingSignNatural h m₁ m₁' m₂ m₂' A C₁₀ C₂₀ C₁₁ C₂₁

/-- Sub-goal 4 (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_LOCAL`): local-in-`t` fixed-weight path
deformation naturality around `t₀ : unitInterval` along continuous matching stage curves with
fixed smooth end-constant cylinder maps. -/
noncomputable def FloerPathKersFixedWeightLocal : Prop :=
  FloerGluingPreglue →
  FloerGluingLinear →
  FloerPathKersSmoothRightInv →
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂),
    @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) γ₁ →
    @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) γ₂ →
    (∀ t, (γ₁ t).map = (γ₁ 0).map) →
    (∀ t, (γ₂ t).map = (γ₂ 0).map) →
    (∀ t, (γ₁ t).path.matches (γ₂ t).path) →
    IsSmoothEndConstantMap (γ₁ 0).map →
    IsSmoothEndConstantMap (γ₂ 0).map →
    ∀ (A : FloerTube q) (t₀ : unitInterval),
      ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
        ∀ t ∈ U,
          ∀ (m₁₀ m₁t : FloerModelledDatum T p q k δ)
            (m₂₀ m₂t : FloerModelledDatum T q r k δ),
            m₁₀.stage.path = (γ₁ t₀).path → m₁₀.stage.map = (γ₁ t₀).map →
            m₁t.stage.path = (γ₁ t).path → m₁t.stage.map = (γ₁ t).map →
            m₂₀.stage.path = (γ₂ t₀).path → m₂₀.stage.map = (γ₂ t₀).map →
            m₂t.stage.path = (γ₂ t).path → m₂t.stage.map = (γ₂ t).map →
            ∃ (C₁₀ : FloerCompactStabilization m₁₀) (C₂₀ : FloerCompactStabilization m₂₀)
              (C₁t : FloerCompactStabilization m₁t) (C₂t : FloerCompactStabilization m₂t),
              FloerGluingSignNatural h m₁₀ m₁t m₂₀ m₂t A C₁₀ C₂₀ C₁t C₂t

end ImplicitAtlas.Full.EL

end
