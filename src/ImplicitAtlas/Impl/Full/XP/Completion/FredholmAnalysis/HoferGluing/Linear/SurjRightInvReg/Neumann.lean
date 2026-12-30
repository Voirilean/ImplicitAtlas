import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjRegSplit

/-!
# Neumann-series reduction and Banach right-inverse infrastructure for `SurjRightInvReg`

Provides:
1. `neumann_right_inv`: exact right inverse for any bounded endomorphism `T` of a Banach space
   satisfying `‖T - id‖ ≤ 1/2`, with norm bound `‖u‖ ≤ 2 * ‖z‖`.
2. `exists_bounded_rightInverse`: any surjective bounded linear map between Banach spaces with
   finite-dimensional kernel admits a bounded linear right inverse.
3. Internal `MixedWeightPiece`, `IsNeckCutRep`, and `GluingApproxRightInv` structures and the
   complete reduction `floerGluingRightInvReg_of_pieces` to the three analytic components.
-/

open scoped Manifold
open MeasureTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-- Mixed end weight: weight `0` on the gluing end `b₀`, weight `δ` on the outer end `!b₀`. -/
def mixedEndWeight (δ : ℝ) (b₀ b : Bool) : ℝ :=
  if b = b₀ then 0 else δ

/-- Mixed-weight norm along `u` of order `k`, with weight `0` on end `b₀` and weight `δ` on `!b₀`. -/
def mixedAlongNorm {X : FloerCylinderInput} (c : FloerNormChoice X)
    (k : ℕ) (δ : ℝ) (b₀ : Bool) (f : FloerAlong X) : ℝ :=
  (∑ j, chartSobolevNormVec (c.patch j).region k 2 ((c.patch j).expr f)) +
    ∑ b : Bool, floerTailNorm k (mixedEndWeight δ b₀ b) c.cut (X.tubeExpr b (c.tube b) f)

/-- Mixed-weight source carrier `W^{k,2}` with weight `0` on end `b₀` and weight `δ` on `!b₀`. -/
def mixedSourceCarrier {X : FloerCylinderInput} (c : FloerNormChoice X)
    (b₀ : Bool) : Set (FloerAlong X) :=
  {ξ | IsPeriodicAE ξ ∧ X.IsLocalSobolev X.k ξ ∧
    ∀ b, IsFloerTail X.k (mixedEndWeight X.δ b₀ b) c.cut (X.tubeExpr b (c.tube b) ξ)}

/-- Mixed-weight source norm. -/
def mixedSourceNorm {X : FloerCylinderInput} (c : FloerNormChoice X)
    (b₀ : Bool) (ξ : FloerAlong X) : ℝ :=
  mixedAlongNorm c X.k X.δ b₀ ξ

/-- Mixed-weight target carrier `W^{k-1,2}` with weight `0` on end `b₀` and weight `δ` on `!b₀`. -/
def mixedTargetCarrier {X : FloerCylinderInput} (c : FloerNormChoice X)
    (b₀ : Bool) : Set (FloerForms X) :=
  {η | IsPeriodicAE η ∧ AntiLinearForm X η ∧ ∀ d : Fin 2,
    X.IsLocalSobolev (X.k - 1) (fun y => η y (planeDir d)) ∧
    ∀ b, IsFloerTail (X.k - 1) (mixedEndWeight X.δ b₀ b) c.cut
      (X.tubeExpr b (c.tube b) (fun y => η y (planeDir d)))}

/-- Mixed-weight target norm. -/
def mixedTargetNorm {X : FloerCylinderInput} (c : FloerNormChoice X)
    (b₀ : Bool) (η : FloerForms X) : ℝ :=
  ∑ d : Fin 2, mixedAlongNorm c (X.k - 1) X.δ b₀ (fun y => η y (planeDir d))

/-- A single-cylinder mixed-weight Banach realization (weight `0` on gluing end `b₀` with
prescribed tube `A`, weight `δ` on outer end `!b₀`) together with the linearized Floer operator,
stabilization, and a bounded linear right inverse. -/
structure MixedWeightPiece {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt p q b₀))
    (C : FloerCompactStabilization m) where
  W₀ : Type
  Y₀ : Type
  instW₀ : NormedAddCommGroup W₀
  instSW₀ : NormedSpace ℝ W₀
  instY₀ : NormedAddCommGroup Y₀
  instSY₀ : NormedSpace ℝ Y₀
  completeW₀ : CompleteSpace W₀
  completeY₀ : CompleteSpace Y₀
  choice : FloerNormChoice m.stage.includeData.1.raw
  tube_eq : choice.tube b₀ = A
  srcRel : W₀ → FloerAlong m.stage.includeData.1.raw → Prop
  srcReal : IsClassRealization W₀ srcRel (mixedSourceCarrier choice b₀) (mixedSourceNorm choice b₀)
  srcAE : ∀ w ξ ξ', srcRel w ξ → AEEqOnPlane ξ ξ' → ξ' ∈ mixedSourceCarrier choice b₀ → srcRel w ξ'
  tgtRel : Y₀ → FloerForms m.stage.includeData.1.raw → Prop
  tgtReal : IsClassRealization Y₀ tgtRel (mixedTargetCarrier choice b₀) (mixedTargetNorm choice b₀)
  tgtAE : ∀ y η η', tgtRel y η → AEEqOnPlane η η' → η' ∈ mixedTargetCarrier choice b₀ → tgtRel y η'
  D : W₀ →L[ℝ] Y₀
  D_compat : ∀ (w : m.W) (w₀ : W₀) (ξ : FloerAlong m.stage.includeData.1.raw)
    (η : FloerForms m.stage.includeData.1.raw),
    m.src.rel w ξ → srcRel w₀ ξ → m.tgt.rel (m.op w) η → tgtRel (D w₀) η
  L : Aux C.n →ₗ[ℝ] Y₀
  L_compat : ∀ (a : Aux C.n) (η : FloerForms m.stage.includeData.1.raw),
    m.tgt.rel (C.L a) η → tgtRel (L a) η
  R : Y₀ →L[ℝ] Aux C.n × W₀
  right_inv : ∀ y : Y₀, D (R y).2 + L (R y).1 = y

attribute [instance] MixedWeightPiece.instW₀ MixedWeightPiece.instSW₀
  MixedWeightPiece.instY₀ MixedWeightPiece.instSY₀
  MixedWeightPiece.completeW₀ MixedWeightPiece.completeY₀

/-- Representative relation characterizing the canonical neck cut-off decomposition of a glued
`(0, 1)`-form `η` into mixed-weight pieces `(y₁, y₂) : P₁.Y₀ × P₂.Y₀` using `floerStep` in tube
`A` across `|s| ≤ 1`. -/
def IsNeckCutRep {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂)
    (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (y₁ : P₁.Y₀) (y₂ : P₂.Y₀) : Prop :=
  ∃ (η₁ : FloerForms m₁.stage.includeData.1.raw) (η₂ : FloerForms m₂.stage.includeData.1.raw),
    P₁.tgtRel y₁ η₁ ∧ P₂.tgtRel y₂ η₂ ∧
    (∀ᵐ z : PlaneCoord, z 1 + L ≤ -1 → η₁ z = 0) ∧
    (∀ᵐ z : PlaneCoord, 1 ≤ z 1 + L → η₁ z = η (z + !₂[0, L])) ∧
    (∀ᵐ z : PlaneCoord, |z 1 + L| ≤ 1 →
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (floerPoint m₁.stage.map z)
        (η₁ z (planeDir 1)) =
      floerStep (z 1 + L) • gluingNeckTubeExpr d A η (z + !₂[0, L])) ∧
    (∀ᵐ z : PlaneCoord, 1 ≤ z 1 - L → η₂ z = 0) ∧
    (∀ᵐ z : PlaneCoord, z 1 - L ≤ -1 → η₂ z = η (z - !₂[0, L])) ∧
    (∀ᵐ z : PlaneCoord, |z 1 - L| ≤ 1 →
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (floerPoint m₂.stage.map z)
        (η₂ z (planeDir 1)) =
      (1 - floerStep (z 1 - L)) • gluingNeckTubeExpr d A η (z - !₂[0, L]))

/-- Glued approximate right inverse data on an adapted Banach norm `Y_ad ≃L[ℝ] d.glued.Y`
controlled by the neck cut-off map `CutY : d.glued.Y →L[ℝ] P₁.Y₀ × P₂.Y₀`. -/
structure GluingApproxRightInv {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) (A : FloerTube q) (L : ℝ)
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
    (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂)
    (C_Q : ℝ) where
  Y_ad : Type
  instY : NormedAddCommGroup Y_ad
  instSY : NormedSpace ℝ Y_ad
  completeY : CompleteSpace Y_ad
  eY : d.glued.Y ≃L[ℝ] Y_ad
  CutY : d.glued.Y →L[ℝ] P₁.Y₀ × P₂.Y₀
  norm_le_cut : ∀ y : d.glued.Y, ‖eY y‖ ≤ ‖CutY y‖
  cut_rep : ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    d.glued.tgt.rel y η → IsNeckCutRep d A L P₁ P₂ η (CutY y).1 (CutY y).2
  Q : Y_ad →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W
  error_le_half :
    ‖eY.toContinuousLinearMap.comp ((augmented d.glued.op L₃).comp Q) -
      ContinuousLinearMap.id ℝ Y_ad‖ ≤ 1 / 2
  l2_bound : ∀ z : Y_ad, gluedL2NormSq d hL2 I (Q z) ≤ C_Q * ‖z‖ ^ 2

attribute [instance] GluingApproxRightInv.instY GluingApproxRightInv.instSY
  GluingApproxRightInv.completeY

/-- Neumann series right inverse on a Banach space for `‖T - id‖ ≤ 1/2`. -/
theorem neumann_right_inv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (T : Y →L[ℝ] Y)
    (hT : ‖T - ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2) (z : Y) :
    ∃ u : Y, T u = z ∧ ‖u‖ ≤ 2 * ‖z‖ := by
  let E : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - T
  have hE : ‖E‖ ≤ 1 / 2 := by
    have : E = -(T - ContinuousLinearMap.id ℝ Y) := by ext; simp [E]
    rw [this, norm_neg]
    exact hT
  have hpow : ∀ n : ℕ, ‖(E ^ n) z‖ ≤ (1 / 2 : ℝ) ^ n * ‖z‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      calc ‖E ((E ^ n) z)‖ ≤ ‖E‖ * ‖(E ^ n) z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖z‖) :=
            mul_le_mul hE ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖z‖ := by rw [pow_succ']; ring
  have hsumm_norm : Summable (fun n : ℕ => ‖(E ^ n) z‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpow ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖z‖
  have hsumm : Summable (fun n : ℕ => (E ^ n) z) := hsumm_norm.of_norm
  refine ⟨∑' n : ℕ, (E ^ n) z, ?_, ?_⟩
  · have hE_apply : E (∑' n : ℕ, (E ^ n) z) = ∑' n : ℕ, (E ^ (n + 1)) z := by
      rw [E.map_tsum hsumm]
      congr 1
      ext n
      rw [pow_succ']
      rfl
    have hsplit : ∑' n : ℕ, (E ^ n) z = z + ∑' n : ℕ, (E ^ (n + 1)) z := by
      rw [tsum_eq_zero_add hsumm]
      simp
    have hT_eq : T (∑' n : ℕ, (E ^ n) z) =
        (∑' n : ℕ, (E ^ n) z) - E (∑' n : ℕ, (E ^ n) z) := by
      simp [E]
    rw [hT_eq, hE_apply, hsplit]
    abel
  · calc ‖∑' n : ℕ, (E ^ n) z‖
        ≤ ∑' n : ℕ, ‖(E ^ n) z‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ‖z‖ :=
          tsum_le_tsum hpow hsumm_norm
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖z‖)
      _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * ‖z‖ := tsum_mul_right
      _ = 2 * ‖z‖ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num

/-- Reduction of `FloerGluingRightInvReg` to the three analytic components. -/
theorem floerGluingRightInvReg_of_pieces
    (hMixed : ∀ {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m : FloerModelledDatum T p q k δ) (b₀ : Bool)
      (A : FloerTube (floerOrbitAt p q b₀))
      (C : FloerCompactStabilization m),
      Nonempty (MixedWeightPiece m b₀ A C))
    (hNeck : ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
      m₁.stage.path.matches m₂.stage.path →
      ∀ (A : FloerTube q)
        (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
        (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂),
        ∃ C_neck : ℝ, 0 < C_neck ∧ ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
          d.IsPregluing A L → L₀ ≤ L →
          ∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
            (y₁ : P₁.Y₀) (y₂ : P₂.Y₀),
            d.glued.tgt.rel y η →
            (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
            IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η) →
            IsNeckCutRep d A L P₁ P₂ η y₁ y₂ →
            ‖(y₁, y₂)‖ ≤ C_neck * gluingNeckFormNorm d A η)
    (hOps : ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
      (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ),
      m₁.stage.path.matches m₂.stage.path →
      ∀ (A : FloerTube q)
        (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
        (I : AuxInnerProduct (C₁.n + C₂.n))
        (P₁ : MixedWeightPiece m₁ false A C₁) (P₂ : MixedWeightPiece m₂ true A C₂),
        ∃ C_Q : ℝ, 0 < C_Q ∧ ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
          d.IsPregluing A L → (hL2 : d.L2Sub = ⊤) → L₀ ≤ L →
          ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
            (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
            IsGluedStab d C₁ C₂ L₃ e →
            Nonempty (GluingApproxRightInv d hL2 A L I L₃ P₁ P₂ C_Q)) :
    FloerGluingRightInvReg := by
  intro T p q r k δ m₁ m₂ hm A C₁ C₂ I
  obtain ⟨P₁⟩ := hMixed m₁ false A C₁
  obtain ⟨P₂⟩ := hMixed m₂ true A C₂
  obtain ⟨C_neck, hC_neck, L₁, hL₁⟩ := hNeck m₁ m₂ hm A C₁ C₂ P₁ P₂
  obtain ⟨C_Q, hC_Q, L₂, hL₂⟩ := hOps m₁ m₂ hm A C₁ C₂ I P₁ P₂
  refine ⟨4 * C_Q * C_neck ^ 2, by positivity, max L₁ L₂, ?_⟩
  intro L d hd hL2_top hL L₃ e hStab
  obtain ⟨G⟩ := hL₂ L d hd hL2_top (le_trans (le_max_right _ _) hL) L₃ e hStab
  let T_op : G.Y_ad →L[ℝ] G.Y_ad :=
    G.eY.toContinuousLinearMap.comp ((augmented d.glued.op L₃).comp G.Q)
  constructor
  · intro y
    obtain ⟨u, hu, _⟩ := neumann_right_inv T_op G.error_le_half (G.eY y)
    refine ⟨G.Q u, G.eY.injective hu⟩
  · intro y η hrel hsupp hreg
    obtain ⟨u, hu, hu_norm⟩ := neumann_right_inv T_op G.error_le_half (G.eY y)
    refine ⟨G.Q u, G.eY.injective hu, ?_⟩
    have hcut := hL₁ L d hd (le_trans (le_max_left _ _) hL) y η (G.CutY y).1 (G.CutY y).2
      hrel hsupp hreg (G.cut_rep y η hrel)
    have hnorm_y : ‖G.eY y‖ ≤ C_neck * gluingNeckFormNorm d A η :=
      le_trans (G.norm_le_cut y) hcut
    have h_u_bound : ‖u‖ ≤ 2 * C_neck * gluingNeckFormNorm d A η := by
      calc ‖u‖ ≤ 2 * ‖G.eY y‖ := hu_norm
        _ ≤ 2 * (C_neck * gluingNeckFormNorm d A η) := by gcongr
        _ = 2 * C_neck * gluingNeckFormNorm d A η := by ring
    have h_sq : ‖u‖ ^ 2 ≤ (2 * C_neck * gluingNeckFormNorm d A η) ^ 2 := by
      nlinarith [norm_nonneg u]
    calc gluedL2NormSq d hL2_top I (G.Q u)
        ≤ C_Q * ‖u‖ ^ 2 := G.l2_bound u
      _ ≤ C_Q * (2 * C_neck * gluingNeckFormNorm d A η) ^ 2 := by
          exact mul_le_mul_of_nonneg_left h_sq (le_of_lt hC_Q)
      _ = 4 * C_Q * C_neck ^ 2 * (gluingNeckFormNorm d A η) ^ 2 := by ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

end
