import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit

/-!
# Flat split specification for `XT3_FA2_HOFER_GLUE_NAT_PATH_FAMILY`

Decomposes `FloerPathDeformFamilyStep` into two independent flat proof obligations given
constant-in-`s` compactly supported stabilizations `U₁, U₂` along `(g.t₁, g.F₁)` and
`(g.t₂, g.F₂)`:

1. `FloerPathDeformL3Step` (`XT3_FA2_HOFER_GLUE_NAT_PATH_L3`):
   Constructs the uniform long-neck glued stabilization family `L₃(s)` on `(t₃, F₃)`
   (continuous, pointwise surjective, realized by cutoff gluing, matching `S₀.L₃` and `S₁.L₃`).
2. `FloerPathDeformKersStep` (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS`):
   Given any `FloerPathDeformL3Data`, constructs the continuous bijective kernel-gluing family
   `G(s)` matching `κ₀` and `κ₁` at the endpoints, assembling `FloerGluingKernelFamily`.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- Uniform compactly supported stabilization data along a `FloerTransport` and its
`FloerDataFamily`. -/
structure UniformCompactStab {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} (t : FloerTransport m m')
    (F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) where
  n : ℕ
  L : Aux n →L[ℝ] t.Y
  surj : ∀ s : unitInterval, Function.Surjective (stabilizedValue (t.path s).1 L.toLinearMap)
  C₀ : FloerCompactStabilization m
  C₁ : FloerCompactStabilization m'
  hn₀ : C₀.n = n
  hn₁ : C₁.n = n
  hL₀ : ∀ a : Aux C₀.n, L (auxCast hn₀ a) = t.exit (C₀.L a)
  hL₁ : ∀ a : Aux C₁.n, L (auxCast hn₁ a) = t.exit' (C₁.L a)
  R_supp : ℝ
  hR_supp_nonneg : 0 ≤ R_supp
  ηBasis : Fin n → PlaneCoord → (PlaneCoord →L[ℝ] T.E)
  hηBasis_rel : ∀ i : Fin n,
    letI := F.normedYs 0
    letI := F.spaceYs 0
    (F.tgt 0).rel (F.Ψ 0 (L (Pi.single i 1))) (ηBasis i)
  hηBasis_supp : ∀ (i : Fin n) (y : PlaneCoord), R_supp ≤ |y 1| → ηBasis i y = 0

/-- Continuous glued stabilization family `L₃(s)` along a glued transport `(t₃, F₃)` at neck
length `L`. -/
structure FloerPathDeformL3Data {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
    (U₁ : UniformCompactStab g.t₁ g.F₁)
    (U₂ : UniformCompactStab g.t₂ g.F₂)
    (L : ℝ)
    (d₀ : FloerGluingDiagram m₁ m₂)
    (d₁ : FloerGluingDiagram m₁' m₂')
    (t₃ : FloerTransport d₀.glued d₁.glued)
    (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y
      t₃.entry t₃.exit t₃.entry' t₃.exit' (fun s => (t₃.path s).1)) where
  L₃ : unitInterval → (Aux (U₁.n + U₂.n) →L[ℝ] t₃.Y)
  continuous_L₃ : Continuous L₃
  surj₃ : ∀ s : unitInterval, Function.Surjective (stabilizedValue (t₃.path s).1 (L₃ s).toLinearMap)
  glued_rel : ∀ (s : unitInterval) (a₁ : Aux U₁.n) (a₂ : Aux U₂.n)
      (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      (letI := g.F₁.normedYs s; letI := g.F₁.spaceYs s;
        (g.F₁.tgt s).rel (g.F₁.Ψ s (U₁.L a₁)) η₁) →
      (letI := g.F₂.normedYs s; letI := g.F₂.spaceYs s;
        (g.F₂.tgt s).rel (g.F₂.Ψ s (U₂.L a₂)) η₂) →
      (letI := F₃.normedYs s; letI := F₃.spaceYs s;
        (F₃.tgt s).rel (F₃.Ψ s (L₃ s (Fin.append a₁ a₂)))
          (fun y => floerCut (y 1) • η₁ (y - !₂[0, L]) +
            floerCut (-(y 1)) • η₂ (y + !₂[0, L])))
  match_zero : ∀ (S₀ : FloerStabilization d₀)
    (hS₀ : S₀.Matches U₁.C₀ U₂.C₀ (stdAuxInnerProduct (U₁.C₀.n + U₂.C₀.n)))
    (a : Aux (S₀.n₁ + S₀.n₂)),
    L₃ 0 (auxCast (congrArg₂ (· + ·) (hS₀.1.trans U₁.hn₀) (hS₀.2.1.trans U₂.hn₀)) a) =
      t₃.exit (S₀.L₃ a)
  match_one : ∀ (S₁ : FloerStabilization d₁)
    (hS₁ : S₁.Matches U₁.C₁ U₂.C₁ (stdAuxInnerProduct (U₁.C₁.n + U₂.C₁.n)))
    (a : Aux (S₁.n₁ + S₁.n₂)),
    L₃ 1 (auxCast (congrArg₂ (· + ·) (hS₁.1.trans U₁.hn₁) (hS₁.2.1.trans U₂.hn₁)) a) =
      t₃.exit' (S₁.L₃ a)

/-- Sub-goal 1 (`XT3_FA2_HOFER_GLUE_NAT_PATH_L3`): uniform long-neck construction of the glued
stabilization family `L₃(s)`. -/
noncomputable def FloerPathDeformL3Step : Prop :=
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
    ∀ (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
      (U₁ : UniformCompactStab g.t₁ g.F₁)
      (U₂ : UniformCompactStab g.t₂ g.F₂),
      ∃ (L_stab : ℝ) (hL_stab : g.L_geom ≤ L_stab),
        ∀ (L : ℝ) (hL : L_stab ≤ L),
          match g.gluedData L (le_trans hL_stab hL) with
          | ⟨d₀, d₁, t₃, F₃, _⟩ => Nonempty (FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃)

/-- Sub-goal 2 (`XT3_FA2_HOFER_GLUE_NAT_PATH_KERS`): uniform long-neck construction of the
continuous bijective kernel-gluing family `G(s)` given `FloerPathDeformL3Data`. -/
noncomputable def FloerPathDeformKersStep : Prop :=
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
    ∀ (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
      (U₁ : UniformCompactStab g.t₁ g.F₁)
      (U₂ : UniformCompactStab g.t₂ g.F₂),
      ∃ (L_ker : ℝ) (hL_ker : g.L_geom ≤ L_ker),
        ∀ (L : ℝ) (hL : L_ker ≤ L),
          match g.gluedData L (le_trans hL_ker hL) with
          | ⟨d₀, d₁, t₃, F₃, _⟩ =>
            ∀ (S₀ : FloerStabilization d₀)
              (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
                stabilizedKernel d₀.glued.op S₀.L₃)
              (S₁ : FloerStabilization d₁)
              (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
                stabilizedKernel d₁.glued.op S₁.L₃),
              S₀.Matches U₁.C₀ U₂.C₀ (stdAuxInnerProduct (U₁.C₀.n + U₂.C₀.n)) →
              S₀.Glued κ₀ →
              S₁.Matches U₁.C₁ U₂.C₁ (stdAuxInnerProduct (U₁.C₁.n + U₂.C₁.n)) →
              S₁.Glued κ₁ →
              FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃ →
              Nonempty (FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ g.t₁ g.t₂ t₃)

end ImplicitAtlas.Full.EL

end
