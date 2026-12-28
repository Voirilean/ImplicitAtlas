import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit

/-!
# Split specification for `XT3_FA2_HOFER_GLUE_NAT` ([FH93, Theorem 10]; Pardon §C.13.2, §C.13.5)

Decomposes `FloerGluingNaturalityStep` into five independent flat proof obligations:

1. `FloerTransportPreservesClass` (`XT3_FA2_HOFER_GLUE_NAT_CLASS`):
   Any `FloerTransport m m'` preserves `floerRelativeClass` of the underlying cylinder maps.
2. `FloerGluingDetFamilyNatural` (`XT3_FA2_HOFER_GLUE_NAT_DET`):
   Pure Fredholm determinant-bundle continuity — along any continuous 1-parameter family of
   stabilized Fredholm operators and kernel-gluing isomorphisms (`FloerGluingKernelFamily`),
   orientation isomorphisms satisfying `FloerGluingFormula` at the endpoints commute with
   `FloerTransport.orientation`.
3. `FloerGluingModelChangeConnected` (`XT3_FA2_HOFER_GLUE_NAT_MODEL`):
   Changing Banach models `(W, Y, R)` at fixed `(path, map)` induces a uniform long-neck
   `FloerGluingKernelFamily` (`FloerGluingPairConnected`) via `FloerDerivative.comparison`.
4. `FloerGluingMapDeformLocal` (`XT3_FA2_HOFER_GLUE_NAT_MAP`):
   Local uniform parametric pregluing and linear Fredholm gluing ([FH93, Prop. 9]) for
   fixed-path, fixed-weight continuous map deformations `(γ₁, γ₂)`.
5. `FloerGluingPathDeformConnected` (`XT3_FA2_HOFER_GLUE_NAT_PATH`):
   Global uniform parametric gluing for fixed smooth end-constant maps `(U₁, U₂)` under
   matching path interpolation (`interpPath`) and weight scaling.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- Reindexing isomorphism on auxiliary spaces `Aux m ≃ₗ[ℝ] Aux n` along an equality `m = n`. -/
noncomputable def auxCast {m n : ℕ} (h : m = n) : Aux m ≃ₗ[ℝ] Aux n :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm)

/-- A continuous 1-parameter family of stabilized Fredholm operators and kernel-gluing
isomorphisms joining `(d₀, S₀, κ₀)` at `t = 0` to `(d₁, S₁, κ₁)` at `t = 1` along transports
`t₁, t₂, t₃` (pure determinant-bundle data, independent of Floer PDE estimates). -/
structure FloerGluingKernelFamily {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (d₀ : FloerGluingDiagram m₁ m₂) (S₀ : FloerStabilization d₀)
    (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃)
    (d₁ : FloerGluingDiagram m₁' m₂') (S₁ : FloerStabilization d₁)
    (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
    (t₃ : FloerTransport d₀.glued d₁.glued) where
  n₁ : ℕ
  n₂ : ℕ
  hn₁₀ : S₀.n₁ = n₁
  hn₂₀ : S₀.n₂ = n₂
  hn₁₁ : S₁.n₁ = n₁
  hn₂₁ : S₁.n₂ = n₂
  L₁ : unitInterval → (Aux n₁ →L[ℝ] t₁.Y)
  L₂ : unitInterval → (Aux n₂ →L[ℝ] t₂.Y)
  L₃ : unitInterval → (Aux (n₁ + n₂) →L[ℝ] t₃.Y)
  continuous_L₁ : Continuous L₁
  continuous_L₂ : Continuous L₂
  continuous_L₃ : Continuous L₃
  surj₁ : ∀ t, Function.Surjective (stabilizedValue (t₁.path t).1 (L₁ t).toLinearMap)
  surj₂ : ∀ t, Function.Surjective (stabilizedValue (t₂.path t).1 (L₂ t).toLinearMap)
  surj₃ : ∀ t, Function.Surjective (stabilizedValue (t₃.path t).1 (L₃ t).toLinearMap)
  L₁_zero : ∀ a : Aux S₀.n₁, L₁ 0 (auxCast hn₁₀ a) = t₁.exit (S₀.L₁ a)
  L₂_zero : ∀ a : Aux S₀.n₂, L₂ 0 (auxCast hn₂₀ a) = t₂.exit (S₀.L₂ a)
  L₃_zero : ∀ a : Aux (S₀.n₁ + S₀.n₂),
    L₃ 0 (auxCast (congrArg₂ (· + ·) hn₁₀ hn₂₀) a) = t₃.exit (S₀.L₃ a)
  L₁_one : ∀ a : Aux S₁.n₁, L₁ 1 (auxCast hn₁₁ a) = t₁.exit' (S₁.L₁ a)
  L₂_one : ∀ a : Aux S₁.n₂, L₂ 1 (auxCast hn₂₁ a) = t₂.exit' (S₁.L₂ a)
  L₃_one : ∀ a : Aux (S₁.n₁ + S₁.n₂),
    L₃ 1 (auxCast (congrArg₂ (· + ·) hn₁₁ hn₂₁) a) = t₃.exit' (S₁.L₃ a)
  G : unitInterval →
    ((Aux n₁ × t₁.W) × (Aux n₂ × t₂.W) →L[ℝ] Aux (n₁ + n₂) × t₃.W)
  continuous_G : Continuous G
  G_maps : ∀ t (z₁ : stabilizedKernel (t₁.path t).1 (L₁ t).toLinearMap)
    (z₂ : stabilizedKernel (t₂.path t).1 (L₂ t).toLinearMap),
    G t (z₁.1, z₂.1) ∈ LinearMap.ker (stabilizedValue (t₃.path t).1 (L₃ t).toLinearMap)
  G_bijective : ∀ t, Function.Bijective (fun z :
    stabilizedKernel (t₁.path t).1 (L₁ t).toLinearMap ×
    stabilizedKernel (t₂.path t).1 (L₂ t).toLinearMap =>
    (⟨G t (z.1.1, z.2.1), G_maps t z.1 z.2⟩ :
      stabilizedKernel (t₃.path t).1 (L₃ t).toLinearMap))
  G_zero : ∀ (z₁ : stabilizedKernel m₁.op S₀.L₁) (z₂ : stabilizedKernel m₂.op S₀.L₂),
    G 0 ((auxCast hn₁₀ z₁.1.1, t₁.entry z₁.1.2),
         (auxCast hn₂₀ z₂.1.1, t₂.entry z₂.1.2)) =
      (auxCast (congrArg₂ (· + ·) hn₁₀ hn₂₀) (κ₀ (z₁, z₂)).1.1,
       t₃.entry (κ₀ (z₁, z₂)).1.2)
  G_one : ∀ (z₁ : stabilizedKernel m₁'.op S₁.L₁) (z₂ : stabilizedKernel m₂'.op S₁.L₂),
    G 1 ((auxCast hn₁₁ z₁.1.1, t₁.entry' z₁.1.2),
         (auxCast hn₂₁ z₂.1.1, t₂.entry' z₂.1.2)) =
      (auxCast (congrArg₂ (· + ·) hn₁₁ hn₂₁) (κ₁ (z₁, z₂)).1.1,
       t₃.entry' (κ₁ (z₁, z₂)).1.2)

/-- Uniform long-neck kernel-gluing deformation family connecting two matching pairs `(m₁, m₂)`
and `(m₁', m₂')` at fixed weight `δ`: there exist a tube `A`, compactly supported stabilizations
`(C₁₀, C₂₀)` at `(m₁, m₂)` and `(C₁₁, C₂₁)` at `(m₁', m₂')` of matching dimensions, auxiliary
inner products `(I₀, I₁)`, and a uniform neck-length threshold `L₀` such that for all `L ≥ L₀`,
pregluing diagrams and matching stabilizations at neck length `L` exist at both ends and are
joined by a `FloerGluingKernelFamily`. -/
noncomputable def FloerGluingPairConnected {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ) : Prop :=
  ∃ (A : FloerTube q)
    (C₁₀ : FloerCompactStabilization m₁) (C₂₀ : FloerCompactStabilization m₂)
    (C₁₁ : FloerCompactStabilization m₁') (C₂₁ : FloerCompactStabilization m₂')
    (I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n)) (I₁ : AuxInnerProduct (C₁₁.n + C₂₁.n))
    (L₀ : ℝ),
    C₁₀.n = C₁₁.n ∧ C₂₀.n = C₂₁.n ∧
    ∀ L : ℝ, L₀ ≤ L →
      ∃ (d₀ : FloerGluingDiagram m₁ m₂) (S₀ : FloerStabilization d₀)
        (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₀.glued.op S₀.L₃)
        (d₁ : FloerGluingDiagram m₁' m₂') (S₁ : FloerStabilization d₁)
        (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₁.glued.op S₁.L₃)
        (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
        (t₃ : FloerTransport d₀.glued d₁.glued),
        d₀.IsPregluing A L ∧ S₀.Matches C₁₀ C₂₀ I₀ ∧ S₀.Glued κ₀ ∧
        d₁.IsPregluing A L ∧ S₁.Matches C₁₁ C₂₁ I₁ ∧ S₁.Glued κ₁ ∧
        Nonempty (FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃)

/-- Sub-goal 1: Any `FloerTransport` preserves the relative homotopy class of cylinder maps. -/
noncomputable def FloerTransportPreservesClass : Prop :=
  ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ},
    FloerTransport m m' →
    floerRelativeClass m.stage.map = floerRelativeClass m'.stage.map

/-- Sub-goal 2: Determinant-bundle continuity of `FloerGluingFormula` along a
`FloerGluingKernelFamily` ([FH93, Thm. 10]; Pardon (C.13.5)). -/
noncomputable def FloerGluingDetFamilyNatural : Prop :=
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (d₀ : FloerGluingDiagram m₁ m₂) (S₀ : FloerStabilization d₀)
    (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃)
    (d₁ : FloerGluingDiagram m₁' m₂') (S₁ : FloerStabilization d₁)
    (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
    (t₃ : FloerTransport d₀.glued d₁.glued)
    (_ : FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃)
    (Φ₀ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₀.glued.orientation)
    (Φ₁ : (m₁'.orientation ⊗[ℤ] m₂'.orientation) ≃ₗ[ℤ] d₁.glued.orientation),
    FloerGluingFormula d₀ S₀ κ₀ Φ₀ →
    FloerGluingFormula d₁ S₁ κ₁ Φ₁ →
    ∀ (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      Φ₁ (t₁.orientation h x₁ ⊗ₜ[ℤ] t₂.orientation h x₂) =
        t₃.orientation h (Φ₀ (x₁ ⊗ₜ[ℤ] x₂))

/-- Sub-goal 3: Model-change invariance — two matching pairs sharing the same underlying
`(path, map)` are joined by a uniform long-neck `FloerGluingKernelFamily`. -/
noncomputable def FloerGluingModelChangeConnected : Prop :=
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    m₁.stage.path = m₁'.stage.path → m₁.stage.map = m₁'.stage.map →
    m₂.stage.path = m₂'.stage.path → m₂.stage.map = m₂'.stage.map →
    FloerGluingPairConnected m₁ m₁' m₂ m₂'

/-- Sub-goal 4: Local uniform parametric pregluing and linear gluing ([FH93, Prop. 9]) for
fixed-path, fixed-weight continuous map deformations. -/
noncomputable def FloerGluingMapDeformLocal : Prop :=
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂),
    @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) γ₁ →
    @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) γ₂ →
    (∀ t, (γ₁ t).path = (γ₁ 0).path) →
    (∀ t, (γ₂ t).path = (γ₂ 0).path) →
    (γ₁ 0).path.matches (γ₂ 0).path →
    ∀ t₀ : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U,
        ∃ (m₁s m₁t : FloerModelledDatum T p q k δ)
          (m₂s m₂t : FloerModelledDatum T q r k δ),
          m₁s.stage.path = (γ₁ s).path ∧ m₁s.stage.map = (γ₁ s).map ∧
          m₁t.stage.path = (γ₁ t).path ∧ m₁t.stage.map = (γ₁ t).map ∧
          m₂s.stage.path = (γ₂ s).path ∧ m₂s.stage.map = (γ₂ s).map ∧
          m₂t.stage.path = (γ₂ t).path ∧ m₂t.stage.map = (γ₂ t).map ∧
          FloerGluingPairConnected m₁s m₁t m₂s m₂t

/-- Sub-goal 5: Global uniform parametric gluing for fixed smooth end-constant cylinder maps
under matching path interpolation and weight scaling. -/
noncomputable def FloerGluingPathDeformConnected : Prop :=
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
    FloerGluingPairConnected m₁ m₁' m₂ m₂'

end ImplicitAtlas.Full.EL

end
