import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit

/-!
# Flat split specification for `XT3_FA2_HOFER_GLUE_NAT_PATH` ([FH93, Prop. 9 & Thm. 10]; Pardon §C.13.5)

Decomposes `FloerGluingPathDeformConnected` into two independent flat proof obligations:

1. `FloerPathDeformGeomStep` (`XT3_FA2_HOFER_GLUE_NAT_PATH_GEOM`):
   Synchronized 3-segment weight-scaling and path-interpolation geometric transport families
   `(t₁, F₁)`, `(t₂, F₂)`, and for all sufficiently long necks `L ≥ L_geom` the endpoint
   pregluing diagrams `(d₀, d₁)` and synchronized glued transport family `(t₃, F₃)`.
2. `FloerPathDeformFamilyStep` (`XT3_FA2_HOFER_GLUE_NAT_PATH_FAMILY`):
   Uniform compactly supported stabilizations and long-neck parametric Fredholm kernel gluing
   along any `FloerPathDeformGeom`, yielding `FloerGluingPairConnected`.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- Synchronized geometric transport and long-neck pregluing family connecting matching pairs
`(m₁, m₂)` and `(m₁', m₂')` with fixed smooth end-constant cylinder maps. -/
structure FloerPathDeformGeom {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ) : Type 1 where
  A : FloerTube q
  t₁ : FloerTransport m₁ m₁'
  t₂ : FloerTransport m₂ m₂'
  F₁ : FloerDataFamily m₁ m₁' t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
    (fun s => (t₁.path s).1)
  F₂ : FloerDataFamily m₂ m₂' t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
    (fun s => (t₂.path s).1)
  weight_eq : ∀ s : unitInterval, F₁.weight s = F₂.weight s
  path_matches : ∀ s : unitInterval, (F₁.stage s).path.matches (F₂.stage s).path
  map₁_const : ∀ s : unitInterval, (F₁.stage s).map = m₁.stage.map
  map₂_const : ∀ s : unitInterval, (F₂.stage s).map = m₂.stage.map
  L_geom : ℝ
  gluedData : ∀ L : ℝ, L_geom ≤ L →
    Σ' (d₀ : FloerGluingDiagram m₁ m₂) (d₁ : FloerGluingDiagram m₁' m₂')
       (t₃ : FloerTransport d₀.glued d₁.glued)
       (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y
         t₃.entry t₃.exit t₃.entry' t₃.exit' (fun s => (t₃.path s).1)),
      d₀.IsPregluing A L ∧ d₀.L2Sub = ⊤ ∧
      d₁.IsPregluing A L ∧ d₁.L2Sub = ⊤ ∧
      (∀ s : unitInterval, F₃.weight s = F₁.weight s) ∧
      (∀ s : unitInterval, (F₃.stage s).map = d₀.glued.stage.map) ∧
      (∀ (s : unitInterval) (x : ℝ), 0 ≤ x →
        (F₃.stage s).path.H x = (F₁.stage s).path.H (x - L) ∧
        (F₃.stage s).path.J x = (F₁.stage s).path.J (x - L)) ∧
      (∀ (s : unitInterval) (x : ℝ), x ≤ 0 →
        (F₃.stage s).path.H x = (F₂.stage s).path.H (x + L) ∧
        (F₃.stage s).path.J x = (F₂.stage s).path.J (x + L))

/-- Sub-goal 1 (`XT3_FA2_HOFER_GLUE_NAT_PATH_GEOM`): existence of a synchronized 3-segment
geometric transport and pregluing family for fixed smooth end-constant maps. -/
noncomputable def FloerPathDeformGeomStep : Prop :=
  FloerGluingPreglue →
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    m₁'.stage.path.matches m₂'.stage.path →
    m₁.stage.map = m₁'.stage.map →
    m₂.stage.map = m₂'.stage.map →
    (letI := T.σ.manifold;
      ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₁.stage.map.outward true)) →
    (letI := T.σ.manifold;
      ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₂.stage.map.outward true)) →
    (∃ S₁ : ℝ, ∀ y : PlaneCoord, S₁ ≤ |y 1| →
      m₁.stage.map.outward true y =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) →
    (∃ S₂ : ℝ, ∀ y : PlaneCoord, S₂ ≤ |y 1| →
      m₂.stage.map.outward true y =
        if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime)) →
    Nonempty (FloerPathDeformGeom m₁ m₁' m₂ m₂')

/-- Sub-goal 2 (`XT3_FA2_HOFER_GLUE_NAT_PATH_FAMILY`): construction of a uniform long-neck
`FloerGluingKernelFamily` (`FloerGluingPairConnected`) from any synchronized geometric
deformation family `FloerPathDeformGeom`. -/
noncomputable def FloerPathDeformFamilyStep : Prop :=
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    m₁'.stage.path.matches m₂'.stage.path →
    m₁.stage.map = m₁'.stage.map →
    m₂.stage.map = m₂'.stage.map →
    (letI := T.σ.manifold;
      ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₁.stage.map.outward true)) →
    (letI := T.σ.manifold;
      ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₂.stage.map.outward true)) →
    (∃ S₁ : ℝ, ∀ y : PlaneCoord, S₁ ≤ |y 1| →
      m₁.stage.map.outward true y =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) →
    (∃ S₂ : ℝ, ∀ y : PlaneCoord, S₂ ≤ |y 1| →
      m₂.stage.map.outward true y =
        if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime)) →
    FloerPathDeformGeom m₁ m₁' m₂ m₂' →
    FloerGluingPairConnected m₁ m₁' m₂ m₂'

end ImplicitAtlas.Full.EL

end
