import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit

/-!
# Flat split specification for `XT3_FA2_HOFER_GLUE_LINEAR` ([FH93, Prop. 9]; Pardon §C.7, §C.13.5)

Decomposes `FloerGluingLinear` into four independent flat sub-goals:

1. `FloerGluingLinearStab` (`XT3_FA2_HOFER_GLUE_LINEAR_STAB`):
   Existence of the glued compactly supported stabilization `L₃`, canonical auxiliary identification
   `e`, and `L²`-orthogonal projection `proj` onto `ker (augmented d.glued.op L₃)`.
2. `FloerGluingLinearSurj` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ`):
   Analytic glued right inverse ([FH93, Prop. 9]; Pardon §C.7) — surjectivity of
   `stabilizedValue d.glued.op L₃` and arbitrarily small `L²`-distance from preglued kernel
   elements `d.preglueKernel e C₁.L C₂.L x` to `stabilizedKernel d.glued.op L₃` at long necks.
3. `FloerGluingLinearL2Lower` (`XT3_FA2_HOFER_GLUE_LINEAR_L2LOWER`):
   Uniform `L²` lower bound `c * ‖x‖ ^ 2 ≤ gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x)`
   for `x ∈ K₁ × K₂` at long necks.
4. `FloerGluingLinearIndexAdd` (`XT3_FA2_HOFER_GLUE_LINEAR_INDEX`):
   Additivity of the Fredholm index under composition of relative homotopy classes
   (`operatorIndex m₃.op = operatorIndex m₁.op + operatorIndex m₂.op`).
-/

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet

/-- The `L²` bilinear form on `Aux n × d.glued.W` induced by `(I, d.inner)` when `d.L2Sub = ⊤`. -/
noncomputable def gluedL2Inner {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v : Aux n × d.glued.W) : ℝ :=
  I.inner u.1 v.1 +
    d.inner ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ ⟨v.2, hL2.symm ▸ Submodule.mem_top⟩

/-- The `L²` squared norm on `Aux n × d.glued.W` induced by `(I, d.inner)` when `d.L2Sub = ⊤`. -/
noncomputable def gluedL2NormSq {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (v : Aux n × d.glued.W) : ℝ :=
  gluedL2Inner d hL2 I v v

/-- Glued compactly supported stabilization data `(L₃, e)` matching `(C₁, C₂)` on a gluing diagram
`d`, without yet asserting surjectivity of `stabilizedValue d.glued.op L₃`. -/
noncomputable def IsGluedStab {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
    (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)) : Prop :=
  (∀ a : Aux (C₁.n + C₂.n), ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
    d.glued.tgt.rel (L₃ a) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
  (∀ (a₁ : Aux C₁.n) (a₂ : Aux C₂.n) (i : Fin (C₁.n + C₂.n)),
    e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) ∧
  (∀ (a₁ : Aux C₁.n) (a₂ : Aux C₂.n) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    m₁.tgt.rel (C₁.L a₁) η₁ → m₂.tgt.rel (C₂.L a₂) η₂ →
    ∃ η₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      d.glued.tgt.rel (L₃ (e.toLinearMap (a₁, a₂))) η₃ ∧
      AEEqOnPlane η₃
        (fun y => floerCut (y 1) • η₁ (y + d.shift) + floerCut (-(y 1)) • η₂ (y - d.shift)))

/-- Glued stabilization `(L₃, e)` together with the `L²`-orthogonal projection `proj` onto
`ker (augmented d.glued.op L₃)` with respect to `gluedL2Inner d hL2 I`. -/
noncomputable def IsGluedStabProj {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
    (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n))
    (proj : Aux (C₁.n + C₂.n) × d.glued.W →ₗ[ℝ] Aux (C₁.n + C₂.n) × d.glued.W) : Prop :=
  IsGluedStab d C₁ C₂ L₃ e ∧
  (∀ v : Aux (C₁.n + C₂.n) × d.glued.W,
    proj v ∈ LinearMap.ker (augmented d.glued.op L₃).toLinearMap) ∧
  (∀ (v : Aux (C₁.n + C₂.n) × d.glued.W) (z : stabilizedKernel d.glued.op L₃),
    gluedL2Inner d hL2 I (v - proj v) z.val = 0)

/-- Pillar 1: Existence of glued compactly supported stabilization `L₃`, auxiliary identification `e`,
and `L²`-orthogonal projection `proj` onto `ker (augmented d.glued.op L₃)` at long necks. -/
noncomputable def FloerGluingLinearStab : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
        ∃ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n))
          (proj : Aux (C₁.n + C₂.n) × d.glued.W →ₗ[ℝ] Aux (C₁.n + C₂.n) × d.glued.W),
          IsGluedStabProj d hL2 C₁ C₂ I L₃ e proj

/-- Pillar 2: Analytic glued right inverse ([FH93, Prop. 9]; Pardon §C.7, (C.13.21)):
surjectivity of `stabilizedValue d.glued.op L₃` and arbitrarily small `L²`-distance from
preglued kernel elements `d.preglueKernel e C₁.L C₂.L x` to `stabilizedKernel d.glued.op L₃`
at sufficiently long necks. -/
noncomputable def FloerGluingLinearSurj : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)) (ε : ℝ), 0 < ε →
      ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
        ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
          (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
          IsGluedStab d C₁ C₂ L₃ e →
          Function.Surjective (stabilizedValue d.glued.op L₃) ∧
          ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
            ∃ z : stabilizedKernel d.glued.op L₃,
              gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x - z.val) ≤ ε * ‖x‖ ^ 2

/-- Pillar 3: Uniform `L²` lower bound on preglued kernel elements at sufficiently long necks
([FH93, Prop. 9]). -/
noncomputable def FloerGluingLinearL2Lower : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ (c : ℝ) (L₀ : ℝ), 0 < c ∧
        ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
          d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
          ∀ (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
            (∀ (a₁ : Aux C₁.n) (a₂ : Aux C₂.n) (i : Fin (C₁.n + C₂.n)),
              e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i) →
            ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
              c * ‖x‖ ^ 2 ≤ gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x)

/-- Pillar 4: Additivity of the Fredholm index under composition of relative homotopy classes
([FH93, Prop. 9]; linear excision). -/
noncomputable def FloerGluingLinearIndexAdd : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (m₃ : FloerModelledDatum T p r k δ),
    m₁.stage.path.matches m₂.stage.path →
    floerRelativeClass m₃.stage.map =
      composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map) →
    operatorIndex m₃.op = operatorIndex m₁.op + operatorIndex m₂.op

end ImplicitAtlas.Full.EL

end
