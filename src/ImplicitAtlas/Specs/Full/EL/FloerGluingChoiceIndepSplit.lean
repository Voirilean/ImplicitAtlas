import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit

/-!
# Split specification for `XT3_FA2_HOFER_GLUE_INDEP` ([FH93, Thm. 10]; Pardon §C.13.2, §C.13.5)

Decomposes `FloerGluingChoiceIndepStep` (Pardon arXiv:1309.2370v6 pp. 193, 197–199,
(C.13.5) and (C.13.21)–(C.13.24); Floer–Hofer [FH93, Theorem 10]) into six independent flat
sub-goals for a fixed matching pair `(m₁, m₂)`:

1. `FloerGluingDiagramIndep` (`XT3_FA2_HOFER_GLUE_INDEP_DIAGRAM`):
   Diagram and Banach model invariance at fixed `(A, L, C₁, C₂, I)` via canonical model
   comparison (`FloerDerivativeAnalysis`), `StabilizationAnalysis.chartNaturality`, and
   constant-stage `FloerTransport`.
2. `FloerGluingNeckIndep` (`XT3_FA2_HOFER_GLUE_INDEP_NECK`):
   Neck-length invariance (`L₁` vs `L₂` above a threshold `L₀`) at fixed `(A, C₁, C₂, I)` with
   `d.L2Sub = ⊤`, via continuous deformation of preglued stages in `FloerOperatorTopology`,
   local `FloerTrivialization`, `ChartAnalysis`, and `HoferAlgebra.det_pos_of_path`.
3. `FloerGluingInnerIndep` (`XT3_FA2_HOFER_GLUE_INDEP_INNER`):
   Auxiliary positive-definite inner product comparison (`I₁` vs `I₂`) at a single sufficiently
   large neck length `L ≥ M`, via linear interpolation `I(τ) = (1 - τ) I₁ + τ I₂` and
   `HoferAlgebra.det_pos_of_path`.
4. `FloerGluingStabAlgIndep` (`XT3_FA2_HOFER_GLUE_INDEP_STAB_ALG`):
   Purely algebraic stabilization invariance (zero-column extension `addZero` and direct-sum
   block swap `append`) at any fixed diagram `d` with the standard Euclidean inner product
   `stdAuxInnerProduct`.
5. `FloerGluingStabHomIndep` (`XT3_FA2_HOFER_GLUE_INDEP_STAB_HOM`):
   Affine stabilization homotopy `(C₁ ⊕ 0, C₂ ⊕ 0) ⇝ (C₁ ⊕ C₁', C₂ ⊕ C₂')` at a single
   sufficiently large neck length `L ≥ M` with `stdAuxInnerProduct`.
6. `FloerGluingTubeIndep` (`XT3_FA2_HOFER_GLUE_INDEP_TUBE`):
   Intermediate-orbit tube comparison (`A₁` vs `A₂`) at a single sufficiently large neck length
   `L ≥ M` for fixed `(C₁, C₂, I)`.
-/

open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EL

open FamilyDet

/-- The canonical Euclidean positive-definite symmetric bilinear form on `Aux n = Fin n → ℝ`. -/
noncomputable def stdAuxInnerProduct (n : ℕ) : AuxInnerProduct n where
  inner := LinearMap.mk₂ ℝ (fun a b : Aux n => ∑ i : Fin n, a i * b i)
    (fun a₁ a₂ b => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun a b₁ b₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c a b => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
  symm := fun a b => by
    change (∑ i : Fin n, a i * b i) = ∑ i : Fin n, b i * a i
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  nonneg := fun a => by
    change 0 ≤ ∑ i : Fin n, a i * a i
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  pos := fun a => by
    change (∑ i : Fin n, a i * a i) = 0 ↔ a = 0
    constructor
    · intro h
      have hi : ∀ i : Fin n, a i * a i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (a j))).mp h i
          (Finset.mem_univ i)
      funext i
      exact mul_self_eq_zero.mp (hi i)
    · rintro rfl
      simp

/-- Extending a compactly supported surjective stabilization by `n'` zero columns on the right. -/
noncomputable def FloerCompactStabilization.addZero
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ}
    (C : FloerCompactStabilization m) (n' : ℕ) : FloerCompactStabilization m where
  n := C.n + n'
  L := C.L.comp
    ({ toFun := fun a i => a (Fin.castAdd n' i)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Aux (C.n + n') →ₗ[ℝ] Aux C.n)
  surj := fun y => by
    obtain ⟨⟨a, w⟩, h⟩ := C.surj y
    refine ⟨⟨Fin.addCases a (0 : Aux n'), w⟩, ?_⟩
    have hproj : (fun i : Fin C.n => Fin.addCases a (0 : Aux n') (Fin.castAdd n' i)) = a := by
      funext i
      exact Fin.addCases_left i
    change C.L (fun i => Fin.addCases a (0 : Aux n') (Fin.castAdd n' i)) + m.op w = y
    rw [hproj]
    exact h
  away := fun a => C.away (fun i => a (Fin.castAdd n' i))

/-- Direct sum of two compactly supported surjective stabilizations `C` (first `C.n` coordinates)
and `C'` (last `C'.n` coordinates). -/
noncomputable def FloerCompactStabilization.append
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ}
    (C C' : FloerCompactStabilization m) : FloerCompactStabilization m where
  n := C.n + C'.n
  L :=
    C.L.comp
      ({ toFun := fun a i => a (Fin.castAdd C'.n i)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Aux (C.n + C'.n) →ₗ[ℝ] Aux C.n) +
    C'.L.comp
      ({ toFun := fun a j => a (Fin.natAdd C.n j)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Aux (C.n + C'.n) →ₗ[ℝ] Aux C'.n)
  surj := fun y => by
    obtain ⟨⟨a, w⟩, h⟩ := C.surj y
    refine ⟨⟨Fin.addCases a (0 : Aux C'.n), w⟩, ?_⟩
    have hL : (fun i : Fin C.n => Fin.addCases a (0 : Aux C'.n) (Fin.castAdd C'.n i)) = a := by
      funext i
      exact Fin.addCases_left i
    have hR :
        (fun j : Fin C'.n => Fin.addCases a (0 : Aux C'.n) (Fin.natAdd C.n j)) = (0 : Aux C'.n) := by
      funext j
      exact Fin.addCases_right j
    change C.L (fun i => Fin.addCases a (0 : Aux C'.n) (Fin.castAdd C'.n i)) +
      C'.L (fun j => Fin.addCases a (0 : Aux C'.n) (Fin.natAdd C.n j)) + m.op w = y
    rw [hL, hR, map_zero, add_zero]
    exact h
  away := fun a => by
    obtain ⟨η₁, hrel₁, R₁, hR₁⟩ := C.away (fun i => a (Fin.castAdd C'.n i))
    obtain ⟨η₂, hrel₂, R₂, hR₂⟩ := C'.away (fun j => a (Fin.natAdd C.n j))
    refine ⟨η₁ + η₂, m.tgt.isRealization.rel_add _ _ η₁ η₂ hrel₁ hrel₂, max R₁ R₂, ?_⟩
    intro y hy
    have h1 := hR₁ y ((le_max_left R₁ R₂).trans hy)
    have h2 := hR₂ y ((le_max_right R₁ R₂).trans hy)
    change η₁ y + η₂ y = 0
    rw [h1, h2, add_zero]

/-- Two gluing realizations `(d₁, Φ₁)` and `(d₂, Φ₂)` for the same matching pair `(m₁, m₂)`
agree under every `FloerTransport d₁.glued d₂.glued`. -/
noncomputable def FloerGluingCompat (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
    (Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation) : Prop :=
  ∀ t : FloerTransport d₁.glued d₂.glued, Φ₁.trans (t.orientation h) = Φ₂

/-- Sub-goal 1: diagram and Banach model invariance at fixed `(A, L, C₁, C₂, I)`. -/
noncomputable def FloerGluingDiagramIndep : Prop :=
  FloerGluingFormulaUnique →
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) (L : ℝ)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (d₁ d₂ : FloerGluingDiagram m₁ m₂)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₂.glued.op S₂.L₃)
    (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
    (Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation),
    d₁.IsPregluing A L → S₁.Matches C₁ C₂ I → S₁.Glued κ₁ → FloerGluingFormula d₁ S₁ κ₁ Φ₁ →
    d₂.IsPregluing A L → S₂.Matches C₁ C₂ I → S₂.Glued κ₂ → FloerGluingFormula d₂ S₂ κ₂ Φ₂ →
    FloerGluingCompat h d₁ d₂ Φ₁ Φ₂

/-- Sub-goal 2: neck-length invariance at fixed `(A, C₁, C₂, I)` for `d.L2Sub = ⊤`. -/
noncomputable def FloerGluingNeckIndep : Prop :=
  FloerGluingFormulaUnique →
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)),
      ∃ L₀ : ℝ, ∀ (L₁ L₂ : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
        (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
        (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₁.glued.op S₁.L₃)
        (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₂.glued.op S₂.L₃)
        (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
        (Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation),
        d₁.IsPregluing A L₁ → d₁.L2Sub = ⊤ → L₀ ≤ L₁ → S₁.Matches C₁ C₂ I → S₁.Glued κ₁ →
        FloerGluingFormula d₁ S₁ κ₁ Φ₁ →
        d₂.IsPregluing A L₂ → d₂.L2Sub = ⊤ → L₀ ≤ L₂ → S₂.Matches C₁ C₂ I → S₂.Glued κ₂ →
        FloerGluingFormula d₂ S₂ κ₂ Φ₂ →
        FloerGluingCompat h d₁ d₂ Φ₁ Φ₂

/-- Sub-goal 3: auxiliary inner product comparison at a single sufficiently large neck length. -/
noncomputable def FloerGluingInnerIndep : Prop :=
  FloerGluingFormulaUnique →
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I₁ I₂ : AuxInnerProduct (C₁.n + C₂.n)) (M : ℝ),
      ∃ (L : ℝ) (d : FloerGluingDiagram m₁ m₂)
        (S₁ S₂ : FloerStabilization d)
        (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S₁.L₃)
        (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S₂.L₃)
        (Φ₁ Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation),
        M ≤ L ∧ d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧
        S₁.Matches C₁ C₂ I₁ ∧ S₁.Glued κ₁ ∧ FloerGluingFormula d S₁ κ₁ Φ₁ ∧
        S₂.Matches C₁ C₂ I₂ ∧ S₂.Glued κ₂ ∧ FloerGluingFormula d S₂ κ₂ Φ₂ ∧
        Φ₁ = Φ₂

/-- Sub-goal 4: algebraic stabilization invariance (zero-extension and block-swap) at a fixed
diagram with the standard Euclidean auxiliary inner product. -/
noncomputable def FloerGluingStabAlgIndep : Prop :=
  FloerGluingFormulaUnique →
  (∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
      (d : FloerGluingDiagram m₁ m₂)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (n₁' n₂' : ℕ)
      (S S' : FloerStabilization d)
      (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S.L₃)
      (κ' : (stabilizedKernel m₁.op S'.L₁ × stabilizedKernel m₂.op S'.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S'.L₃)
      (Φ Φ' : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation),
      S.Matches C₁ C₂ (stdAuxInnerProduct (C₁.n + C₂.n)) →
      S.Glued κ → FloerGluingFormula d S κ Φ →
      S'.Matches (C₁.addZero n₁') (C₂.addZero n₂')
        (stdAuxInnerProduct ((C₁.addZero n₁').n + (C₂.addZero n₂').n)) →
      S'.Glued κ' → FloerGluingFormula d S' κ' Φ' →
      Φ = Φ') ∧
  (∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
      (d : FloerGluingDiagram m₁ m₂)
      (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂)
      (S S' : FloerStabilization d)
      (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S.L₃)
      (κ' : (stabilizedKernel m₁.op S'.L₁ × stabilizedKernel m₂.op S'.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S'.L₃)
      (Φ Φ' : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation),
      S.Matches (C₁.append C₁') (C₂.append C₂')
        (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)) →
      S.Glued κ → FloerGluingFormula d S κ Φ →
      S'.Matches (C₁'.append C₁) (C₂'.append C₂)
        (stdAuxInnerProduct ((C₁'.append C₁).n + (C₂'.append C₂).n)) →
      S'.Glued κ' → FloerGluingFormula d S' κ' Φ' →
      Φ = Φ')

/-- Sub-goal 5: affine stabilization homotopy `(C₁ ⊕ 0, C₂ ⊕ 0) ⇝ (C₁ ⊕ C₁', C₂ ⊕ C₂')` at a
single sufficiently large neck length with the standard Euclidean auxiliary inner product. -/
noncomputable def FloerGluingStabHomIndep : Prop :=
  FloerGluingFormulaUnique →
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A : FloerTube q)
      (C₁ C₁' : FloerCompactStabilization m₁) (C₂ C₂' : FloerCompactStabilization m₂) (M : ℝ),
      ∃ (L : ℝ) (d : FloerGluingDiagram m₁ m₂)
        (S₀ S₁ : FloerStabilization d)
        (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S₀.L₃)
        (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S₁.L₃)
        (Φ₀ Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation),
        M ≤ L ∧ d.IsPregluing A L ∧ d.L2Sub = ⊤ ∧
        S₀.Matches (C₁.addZero C₁'.n) (C₂.addZero C₂'.n)
          (stdAuxInnerProduct ((C₁.addZero C₁'.n).n + (C₂.addZero C₂'.n).n)) ∧
        S₀.Glued κ₀ ∧ FloerGluingFormula d S₀ κ₀ Φ₀ ∧
        S₁.Matches (C₁.append C₁') (C₂.append C₂')
          (stdAuxInnerProduct ((C₁.append C₁').n + (C₂.append C₂').n)) ∧
        S₁.Glued κ₁ ∧ FloerGluingFormula d S₁ κ₁ Φ₁ ∧
        Φ₀ = Φ₁

/-- Sub-goal 6: intermediate-orbit tube comparison `A₁` vs `A₂` at a single sufficiently large
neck length for fixed `(C₁, C₂, I)`. -/
noncomputable def FloerGluingTubeIndep : Prop :=
  FloerGluingFormulaUnique →
  FloerGluingPreglue →
  FloerGluingLinear →
  ∀ (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path →
    ∀ (A₁ A₂ : FloerTube q)
      (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
      (I : AuxInnerProduct (C₁.n + C₂.n)) (M : ℝ),
      ∃ (L : ℝ) (d₁ d₂ : FloerGluingDiagram m₁ m₂)
        (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
        (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₁.glued.op S₁.L₃)
        (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
          stabilizedKernel d₂.glued.op S₂.L₃)
        (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
        (Φ₂ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₂.glued.orientation),
        M ≤ L ∧
        d₁.IsPregluing A₁ L ∧ d₁.L2Sub = ⊤ ∧ S₁.Matches C₁ C₂ I ∧ S₁.Glued κ₁ ∧
        FloerGluingFormula d₁ S₁ κ₁ Φ₁ ∧
        d₂.IsPregluing A₂ L ∧ d₂.L2Sub = ⊤ ∧ S₂.Matches C₁ C₂ I ∧ S₂.Glued κ₂ ∧
        FloerGluingFormula d₂ S₂ κ₂ Φ₂ ∧
        FloerGluingCompat h d₁ d₂ Φ₁ Φ₂

end ImplicitAtlas.Full.EL

end
