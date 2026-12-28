import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit

/-!
# Split specification for `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY`

Decomposes the unitary parallel transport replacement step of [FH93, Theorem 2] /
Pardon arXiv:1309.2370v6 §C.13.2 (pp. 192–193) on a smooth end-constant
`FloerModelledDatum m` into five independent sub-goals:

1. `FloerSameStageTransportEq`: two constant-weight `FloerTransport`s realizing the same
   path of Floer stages carry the same orientation isomorphism (independence of the choice
   of fibre transports and Banach models).
2. `FloerWeightLowerLoopEq`: lowering a varying-weight (or constant higher-weight) self-transport
   loop `t : FloerTransport m m` with `∀ s, δ' ≤ F.weight s` to a constant-weight-`δ'` loop
   over the same `(path, map)` preserves orientation up to conjugation by an isomorphism
   `m.orientation ≃ₗ[ℤ] m'.orientation`.
3. `FloerStageLoopHomotopyInvariance`: a continuous two-parameter homotopy of constant-weight
   Floer stage loops (fixing both endpoints at `m.stage`) yields constant-weight transports
   realizing the initial and final loops with identical orientation isomorphisms.
4. `FloerStageLoopDeformSmooth`: every continuous constant-weight loop of Floer stages based
   at a smooth end-constant datum `m.stage` deforms continuously (at a uniform lower weight `δ'`)
   to a jointly smooth, end-fixed, constant-`(H, J)` loop of maps `u` which is also weighted
   and continuous at the original weight `δ`.
5. `FloerSmoothLoopToUnitary`: every jointly smooth, end-fixed, constant-`(H, J)` loop of maps
   based at `m` admits a `FloerUnitaryLoop m` realizing those stages via smooth `U(n)`-valued
   parallel transport (polar-decomposed complexified `FloerRealTransport`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Full.EL

open ImplicitAtlas.Full.AN

/-- A `FloerTransport` realizes a constant-weight stage path `γ` when it admits a
`FloerDataFamily` of constant weight `δ` whose stage `(path, map)` matches `γ` at every `s`. -/
noncomputable def FloerTransportRealizesStagePath {T : FloerTarget} {p q : FloerEnd T}
    {k : ℕ} {δ : ℝ} {R : ℕ} {m m' : FloerModelledDatum T p q k δ}
    (t : FloerTransport m m') (γ : unitInterval → FloerStage T p q k δ R) : Prop :=
  ∃ F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1),
    (∀ s : unitInterval, F.weight s = δ) ∧
    (∀ s : unitInterval, (F.stage s).path = (γ s).path ∧ (F.stage s).map = (γ s).map)

/-- Sub-goal 1: two constant-weight `FloerTransport`s between the same endpoints whose
underlying `FloerDataFamily`s have identical `(path, map)` at every `s ∈ [0, 1]` carry
the same orientation isomorphism. -/
noncomputable def FloerSameStageTransportEq (h : FamilyDet.PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m₁ m₂ : FloerModelledDatum T p q k δ)
    (t₁ t₂ : FloerTransport m₁ m₂)
    (F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
      (fun s => (t₁.path s).1))
    (F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
      (fun s => (t₂.path s).1)),
    (∀ s : unitInterval, F₁.weight s = δ) →
    (∀ s : unitInterval, F₂.weight s = δ) →
    (∀ s : unitInterval, (F₁.stage s).path = (F₂.stage s).path ∧
      (F₁.stage s).map = (F₂.stage s).map) →
    t₁.orientation h = t₂.orientation h

/-- Sub-goal 2: a self-transport loop `t : FloerTransport m m` with weight `≥ δ'` along its
family and a constant-weight-`δ'` self-transport loop `t' : FloerTransport m' m'` over the same
`(path, map)` carry conjugate orientation isomorphisms. -/
noncomputable def FloerWeightLowerLoopEq (h : FamilyDet.PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ δ' : ℝ),
    0 < δ' → δ' ≤ δ →
    ∀ (m : FloerModelledDatum T p q k δ) (m' : FloerModelledDatum T p q k δ'),
      m'.stage.path = m.stage.path → m'.stage.map = m.stage.map →
      ∀ (t : FloerTransport m m) (t' : FloerTransport m' m')
        (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit'
          (fun s => (t.path s).1))
        (F' : FloerDataFamily m' m' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit'
          (fun s => (t'.path s).1)),
        (∀ s : unitInterval, δ' ≤ F.weight s) →
        (∀ s : unitInterval, F'.weight s = δ') →
        (∀ s : unitInterval, (F.stage s).path = (F'.stage s).path ∧
          (F.stage s).map = (F'.stage s).map) →
        ∃ e : m.orientation ≃ₗ[ℤ] m'.orientation,
          t.orientation h = e.trans ((t'.orientation h).trans e.symm)

/-- Sub-goal 3: homotopy invariance of constant-weight `FloerTransport` loops under continuous
two-parameter homotopies in `FloerStage.standard` fixing both endpoints at `m.stage`. -/
noncomputable def FloerStageLoopHomotopyInvariance (h : FamilyDet.PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
    (m : FloerModelledDatum T p q k δ)
    (Γ : unitInterval × unitInterval → FloerStage T p q k δ R),
    @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) Γ →
    (∀ r : unitInterval, (Γ (r, 0)).path = m.stage.path ∧ (Γ (r, 0)).map = m.stage.map) →
    (∀ r : unitInterval, (Γ (r, 1)).path = m.stage.path ∧ (Γ (r, 1)).map = m.stage.map) →
    ∃ (t₀ t₁ : FloerTransport m m),
      FloerTransportRealizesStagePath t₀ (fun s => Γ (0, s)) ∧
      FloerTransportRealizesStagePath t₁ (fun s => Γ (1, s)) ∧
      t₀.orientation h = t₁.orientation h

/-- A jointly smooth, end-fixed loop of cylinder maps based at `m.stage.map` that is weighted
and continuous at weight `δ` with the constant coefficient path `m.stage.path`. -/
noncomputable def FloerSmoothEndFixedMapLoop {T : FloerTarget} {p q : FloerEnd T}
    {k : ℕ} {δ : ℝ} (m : FloerModelledDatum T p q k δ)
    (endCut : ℝ) (u : unitInterval → FloerCylinderMap T p q) : Prop :=
  u 0 = m.stage.map ∧ u 1 = m.stage.map ∧
  (∃ hw : ∀ s : unitInterval, (u s).weighted k δ,
    @Continuous unitInterval (FloerStage T p q k δ m.R) inferInstance
      (FloerStage.standard T p q k δ m.R)
      (fun s => FloerStage.mk m.stage.path m.stage.small (u s) (hw s)
        m.stage.left m.stage.right)) ∧
  (∃ U : ℝ × PlaneCoord → T.M,
    (letI := T.σ.manifold; ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞ U) ∧
    ∀ (s : unitInterval) (y : PlaneCoord), U (s.1, y) = floerPoint (u s) y) ∧
  (∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
    floerPoint (u s) y = floerPoint m.stage.map y)

/-- Sub-goal 4: every continuous loop of Floer stages at weight `δ₀ ≤ δ` based at a smooth
end-constant `m.stage` deforms continuously (at some uniform weight `0 < δ' ≤ δ₀` and cutoff
`R'`) to a jointly smooth, end-fixed, constant-`(H, J)` loop of maps satisfying
`FloerSmoothEndFixedMapLoop m endCut u`. -/
noncomputable def FloerStageLoopDeformSmooth : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ δ₀ : ℝ) (R : ℕ)
    (m : FloerModelledDatum T p q k δ),
    FloerMapSmoothEndConstant m.stage.map →
    0 < δ₀ → δ₀ ≤ δ →
    ∀ (γ : unitInterval → FloerStage T p q k δ₀ R),
      @Continuous unitInterval (FloerStage T p q k δ₀ R) inferInstance
        (FloerStage.standard T p q k δ₀ R) γ →
      (γ 0).path = m.stage.path → (γ 0).map = m.stage.map →
      (γ 1).path = m.stage.path → (γ 1).map = m.stage.map →
      ∃ (δ' : ℝ) (_ : 0 < δ') (_ : δ' ≤ δ₀) (R' : ℕ) (endCut : ℝ)
        (u : unitInterval → FloerCylinderMap T p q)
        (Γ : unitInterval × unitInterval → FloerStage T p q k δ' R'),
        @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ' R') inferInstance
          (FloerStage.standard T p q k δ' R') Γ ∧
        (∀ s : unitInterval, (Γ (0, s)).path = (γ s).path ∧ (Γ (0, s)).map = (γ s).map) ∧
        (∀ s : unitInterval, (Γ (1, s)).path = m.stage.path ∧ (Γ (1, s)).map = u s) ∧
        (∀ r : unitInterval, (Γ (r, 0)).path = m.stage.path ∧ (Γ (r, 0)).map = m.stage.map) ∧
        (∀ r : unitInterval, (Γ (r, 1)).path = m.stage.path ∧ (Γ (r, 1)).map = m.stage.map) ∧
        FloerSmoothEndFixedMapLoop m endCut u

/-- Sub-goal 5: any jointly smooth, end-fixed, constant-`(H, J)` loop of maps based at `m`
lifts to a `FloerUnitaryLoop m` realizing those exact stages. -/
noncomputable def FloerSmoothLoopToUnitary : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ),
    FloerMapSmoothEndConstant m.stage.map →
    ∀ (endCut : ℝ) (u : unitInterval → FloerCylinderMap T p q),
      FloerSmoothEndFixedMapLoop m endCut u →
      ∃ L : FloerUnitaryLoop m,
        ∀ s : unitInterval,
          (L.family.stage s).path = m.stage.path ∧ (L.family.stage s).map = u s

end ImplicitAtlas.Full.EL
end
