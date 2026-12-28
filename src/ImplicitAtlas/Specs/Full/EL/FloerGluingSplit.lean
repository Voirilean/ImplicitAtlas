import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-!
# Split specification for `XT3_FA2_HOFER_GLUE` ([FH93, Prop. 9 & Thm. 10]; Pardon §C.13.2, §C.13.5)

Decomposes `FloerGluingExistence ∧ (∀ h : FamilyDet.PathLifting, FloerGluingSystem h)`
(Pardon arXiv:1309.2370v6 pp. 193, 197–199, equations (C.13.5) and (C.13.21)–(C.13.24);
Floer–Hofer [FH93, Proposition 9, Theorem 10]) into six independent flat sub-goals:

1. `FloerGluingFormulaUnique` (`XT3_FA2_HOFER_GLUE_FORMULA`):
   Pure determinant/orientation linear algebra — for any gluing diagram `d`, stabilization `S`,
   and kernel isomorphism `κ`, there is a unique orientation isomorphism satisfying
   `FloerGluingFormula d S κ`.
2. `FloerGluingPreglue` (`XT3_FA2_HOFER_GLUE_PREGLUE`):
   Geometric pregluing existence (`d.IsPregluing A L` with `d.L2Sub = ⊤` for all sufficiently
   large `L`) and existence of compactly supported surjective stabilizations for every datum.
3. `FloerGluingLinear` (`XT3_FA2_HOFER_GLUE_LINEAR`):
   Analytic linear Fredholm gluing ([FH93, Prop. 9]) — for any matching pair `(m₁, m₂)`,
   tube `A`, compactly supported stabilizations `(C₁, C₂)`, and auxiliary inner product `I`,
   for all sufficiently large `L` and any pregluing diagram `d` with `d.L2Sub = ⊤`,
   glued stabilization data `S` matching `(C₁, C₂, I)` and an invertible projected pregluing
   `κ` (`S.Glued κ`) exist.
4. `FloerGluingChoiceIndepStep` (`XT3_FA2_HOFER_GLUE_INDEP`):
   Choice independence for a fixed matching pair `(m₁, m₂)` — above a threshold
   `R₀ A n₁ n₂ L₁ L₂ innerF`, the orientation isomorphism induced by `FloerGluingFormula`
   and transported along `FloerTransport` is independent of the tube `A`, neck length `L`,
   diagram `d`, stabilization `S`, and projected pregluing `κ`.
5. `FloerGluingNaturalityStep` (`XT3_FA2_HOFER_GLUE_NAT`):
   Naturality under transports of `(m₁, m₂, m₃)` for any gluing family already natural in
   the third slot and computed by kernel gluing at long necks.
6. `FloerGluingAssocStep` (`XT3_FA2_HOFER_GLUE_ASSOC`):
   Associativity for any natural, kernel-gluing-computed family of gluing isomorphisms.
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet

/-- Compactly supported surjective stabilization data for a single Floer datum `m`. -/
structure FloerCompactStabilization {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) where
  n : ℕ
  L : Aux n →ₗ[ℝ] m.Y
  surj : Function.Surjective (stabilizedValue m.op L)
  away : ∀ a : Aux n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m.tgt.rel (L a) η ∧
    ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0

/-- A positive-definite symmetric bilinear form on `Aux n`. -/
structure AuxInnerProduct (n : ℕ) where
  inner : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ
  symm : ∀ a b, inner a b = inner b a
  nonneg : ∀ a, 0 ≤ inner a a
  pos : ∀ a, inner a a = 0 ↔ a = 0

/-- A `FloerStabilization d` realizes the chosen compactly supported stabilizations `(C₁, C₂)`
and auxiliary inner product `I`. -/
noncomputable def FloerStabilization.Matches {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} (S : FloerStabilization d)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n)) : Prop :=
  S.n₁ = C₁.n ∧ S.n₂ = C₂.n ∧
    HEq S.L₁ C₁.L ∧ HEq S.L₂ C₂.L ∧ HEq S.innerF I.inner

/-- A candidate system of gluing isomorphisms on a fixed target, Sobolev order, and weight. -/
noncomputable abbrev FloerGluingFamily (T : FloerTarget) (k : ℕ) (δ : ℝ) :=
  ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (m₃ : FloerModelledDatum T p r k δ),
    m₁.stage.path.matches m₂.stage.path →
    floerRelativeClass m₃.stage.map =
      composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map) →
    ((m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] m₃.orientation)

/-- Clause 1 of `FloerGluingSystem`: naturality under transports of the three data. -/
noncomputable def FloerGluingFamilyNatural (h : PathLifting) {T : FloerTarget} {k : ℕ} {δ : ℝ}
    (Φ : FloerGluingFamily T k δ) : Prop :=
  ∀ (p q r : FloerEnd T) (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ) (m₃ m₃' : FloerModelledDatum T p r k δ)
    (hm hc hm' hc') (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
    (t₃ : FloerTransport m₃ m₃') (x₁ : m₁.orientation) (x₂ : m₂.orientation),
    Φ p q r m₁' m₂' m₃' hm' hc' (t₁.orientation h x₁ ⊗ₜ[ℤ] t₂.orientation h x₂) =
      t₃.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂))

/-- Clause 2 of `FloerGluingSystem`: associativity. -/
noncomputable def FloerGluingFamilyAssoc {T : FloerTarget} {k : ℕ} {δ : ℝ}
    (Φ : FloerGluingFamily T k δ) : Prop :=
  ∀ (p q r s : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (m₃ : FloerModelledDatum T r s k δ)
    (m₁₂ : FloerModelledDatum T p r k δ) (m₂₃ : FloerModelledDatum T q s k δ)
    (m : FloerModelledDatum T p s k δ) (h₁₂ hc₁₂ h₂₃ hc₂₃ hₗ hcₗ hᵣ hcᵣ)
    (x₁ : m₁.orientation) (x₂ : m₂.orientation) (x₃ : m₃.orientation),
    Φ p r s m₁₂ m₃ m hₗ hcₗ (Φ p q r m₁ m₂ m₁₂ h₁₂ hc₁₂ (x₁ ⊗ₜ[ℤ] x₂) ⊗ₜ[ℤ] x₃) =
      Φ p q s m₁ m₂₃ m hᵣ hcᵣ (x₁ ⊗ₜ[ℤ] Φ q r s m₂ m₃ m₂₃ h₂₃ hc₂₃ (x₂ ⊗ₜ[ℤ] x₃))

/-- Clause 3 of `FloerGluingSystem`: computation by kernel gluing at a long neck. -/
noncomputable def FloerGluingFamilyComputed {T : FloerTarget} {k : ℕ} {δ : ℝ}
    (Φ : FloerGluingFamily T k δ) : Prop :=
  ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q),
    ∃ R₀ : (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
        (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ,
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
        (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S.L₃),
        d.IsPregluing A L → R₀ S.n₁ S.n₂ S.L₁ S.L₂ S.innerF ≤ L → S.Glued κ →
          FloerGluingFormula d S κ (Φ p q r m₁ m₂ d.glued hm d.gluedClass)

/-- Pillar 1 (algebra, Pardon (C.13.5)): for any gluing diagram `d`, stabilization `S`, and
kernel isomorphism `κ`, there is a unique orientation isomorphism satisfying
`FloerGluingFormula d S κ`. -/
noncomputable def FloerGluingFormulaUnique : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃),
    ∃! Φ, FloerGluingFormula d S κ Φ

/-- Pillar 2 (pregluing & stabilization existence): for every matching pair `(m₁, m₂)` and tube
`A`, pregluing diagrams with full `L²` domain (`d.L2Sub = ⊤`) exist for all sufficiently large
neck lengths `L`; and every modelled datum admits a compactly supported surjective
stabilization. -/
noncomputable def FloerGluingPreglue : Prop :=
  (∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
      m₁.stage.path.matches m₂.stage.path →
      ∀ A : FloerTube q,
        ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
          ∃ d : FloerGluingDiagram m₁ m₂, d.IsPregluing A L ∧ d.L2Sub = ⊤) ∧
  (∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ),
      Nonempty (FloerCompactStabilization m))

/-- Pillar 3 (linear Fredholm gluing, [FH93, Prop. 9]): for any matching pair `(m₁, m₂)`,
tube `A`, compactly supported stabilizations `(C₁, C₂)`, and auxiliary inner product `I`,
for all sufficiently large neck lengths `L` and any pregluing diagram `d` with `d.L2Sub = ⊤`,
there exist glued stabilization data `S` matching `(C₁, C₂, I)` and an invertible projected
pregluing `κ` (`S.Glued κ`). -/
noncomputable def FloerGluingLinear : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → d.L2Sub = ⊤ → L₀ ≤ L →
        ∃ (S : FloerStabilization d)
          (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
            stabilizedKernel d.glued.op S.L₃),
          S.Matches C₁ C₂ I ∧ S.Glued κ

/-- Choice independence of kernel gluing for a fixed matching pair `(m₁, m₂)` ([FH93, Thm. 10];
Pardon p.193, (C.13.21)–(C.13.24)). -/
noncomputable def FloerGluingChoiceIndependent (h : PathLifting) : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∃ R₀ : FloerTube q → (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
        (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ,
      ∀ (A₁ A₂ : FloerTube q) (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
        (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
        (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₁.glued.op S₁.L₃)
        (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₂.glued.op S₂.L₃)
        (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
        (Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation)
        (t : FloerTransport d₁.glued d₂.glued),
        d₁.IsPregluing A₁ L₁ → R₀ A₁ S₁.n₁ S₁.n₂ S₁.L₁ S₁.L₂ S₁.innerF ≤ L₁ → S₁.Glued κ₁ →
        FloerGluingFormula d₁ S₁ κ₁ Φ₁ →
        d₂.IsPregluing A₂ L₂ → R₀ A₂ S₂.n₁ S₂.n₂ S₂.L₁ S₂.L₂ S₂.innerF ≤ L₂ → S₂.Glued κ₂ →
        FloerGluingFormula d₂ S₂ κ₂ Φ₂ →
        Φ₁.trans (t.orientation h) = Φ₂

/-- Pillar 4 (choice independence, curried on Pillars 1–3 for parallel flat execution). -/
noncomputable def FloerGluingChoiceIndepStep : Prop :=
  FloerGluingFormulaUnique →
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ h : PathLifting, FloerGluingChoiceIndependent h

/-- Pillar 5 (naturality under transports, [FH93, Thm. 10], curried on Pillars 1–3). -/
noncomputable def FloerGluingNaturalityStep : Prop :=
  FloerGluingFormulaUnique →
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ (h : PathLifting) (T : FloerTarget) (k : ℕ) (δ : ℝ)
    (Φ : FloerGluingFamily T k δ),
    (∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ) (m₃ m₃' : FloerModelledDatum T p r k δ)
      (hm hc hc') (t₃ : FloerTransport m₃ m₃') (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      Φ p q r m₁ m₂ m₃' hm hc' (x₁ ⊗ₜ[ℤ] x₂) =
        t₃.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂))) →
    FloerGluingFamilyComputed Φ →
    FloerGluingFamilyNatural h Φ

/-- Pillar 6 (associativity, [FH93, Thm. 10]; Pardon (C.13.5), curried on Pillars 1–3). -/
noncomputable def FloerGluingAssocStep : Prop :=
  FloerGluingFormulaUnique →
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ (h : PathLifting) (T : FloerTarget) (k : ℕ) (δ : ℝ)
    (Φ : FloerGluingFamily T k δ),
    FloerGluingFamilyNatural h Φ →
    FloerGluingFamilyComputed Φ →
    FloerGluingFamilyAssoc Φ

end ImplicitAtlas.Full.EL

end
