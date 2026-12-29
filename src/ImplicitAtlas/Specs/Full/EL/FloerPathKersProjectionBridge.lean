import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformFamilySplit

/-!
# Fixed-neck kernel-gluing bridge for `XT3_FA2_HOFER_GLUE_NAT_PATH_KERS`

`FloerPathKersProjectionBridge` isolates the fixed-neck kernel-gluing content of
`FloerPathDeformKersStep`: for every synchronized path/weight deformation geometry `g`,
uniform compactly supported stabilizations `(U₁, U₂)`, any neck length `L ≥ g.L_geom`
at which the glued data and a continuous glued stabilization family `FloerPathDeformL3Data`
are given, and any matching endpoint stabilizations `(S₀, S₁)` with projected pregluing
isomorphisms `(κ₀, κ₁)`, there exists a continuous bijective kernel-gluing family
`FloerGluingKernelFamily` joining the two endpoints.

The outer card `XT3_FA2_HOFER_GLUE_NAT_PATH_KERS` differs from this bridge only by the
existential neck-length threshold `∃ L_ker ≥ g.L_geom, ∀ L ≥ L_ker, ...`, which is obtained
by taking `L_ker = g.L_geom`.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- Fixed-neck kernel-gluing bridge for synchronized path deformations: at every neck length
`L ≥ g.L_geom`, given a glued stabilization family `FloerPathDeformL3Data` and matching endpoint
stabilizations with projected pregluing isomorphisms `κ₀, κ₁`, the continuous bijective kernel
gluing family `G(s)` connecting `κ₀` and `κ₁` exists. -/
noncomputable def FloerPathKersProjectionBridge : Prop :=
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
      (U₂ : UniformCompactStab g.t₂ g.F₂)
      (L : ℝ) (hL : g.L_geom ≤ L),
      match g.gluedData L hL with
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
