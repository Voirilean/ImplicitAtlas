import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.SquareHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.TrigMul

/-!
# Conjugation invariance of Floer self-transport loops under weight lowering

Proves `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_WEIGHT` (`FloerWeightLowerLoopEq`) assuming
`FloerSameStageTransportEq`.

1. Fixed bounded trigonometric multipliers `M0W, M1W : t.W →L[ℝ] t.W` and `M0Y, M1Y : t.Y →L[ℝ] t.Y`
   built at `s = 0` (`TrigMul.lean`) express the zeroth-order weight-conjugation commutator
   `K s : t.W →L[ℝ] t.Y` as a norm-continuous function of `s`.
2. The two-parameter operator square `Q (s, r) = (t.path s).val + (r * (F.weight s - δ')) • K s`
   is jointly norm-continuous on `[0, 1] × [0, 1]` and Fredholm at every `(s, r)` via `expWeight`
   conjugation (`weightShift_conj_eq`).
3. Its bottom edge (`r = 0`) is `t.path`; its top edge (`r = 1`) underlies a constant-weight-`δ'`
   `FloerTransport m' m'` realizing the same `(path, map)` loop as `t'`, so its orientation equals
   `t'.orientation h` by `FloerSameStageTransportEq`.
4. Its left (`s = 0`) and right (`s = 1`) edges are conjugates of the exact same weight-lowering
   ray `p_R` on `(m.W, m.Y)` by `(t.entry, t.exit)` and `(t.entry', t.exit')` respectively, so by
   `pathTransport_conjPath` both induce the exact same isomorphism `e : m.orientation ≃ₗ[ℤ] m'.orientation`.
5. Square homotopy invariance (`square_homotopic_boundary` + `pathTransport_homotopic`) gives
   `t.orientation h = e.trans ((t'.orientation h).trans e.symm)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

/-! ### Stage, datum, and weight utilities -/

private lemma withWeightDatum_self (x : FloerOperatorDatum) :
    withWeightDatum x x.raw.small.2.1 le_rfl = x := by
  rcases x with ⟨⟨T, p, q, k, δ, path, small, u, weighted⟩, h1, h2⟩
  rfl

private theorem withWeightDatum_congr {x₁ x₂ : FloerOperatorDatum} (hx : x₁ = x₂)
    {δ' : ℝ} (hδ' : 0 < δ') (h1 : δ' ≤ x₁.raw.δ) (h2 : δ' ≤ x₂.raw.δ) :
    withWeightDatum x₁ hδ' h1 = withWeightDatum x₂ hδ' h2 := by
  subst hx; rfl

private theorem includeData_eq_of_eq' {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ = δ₂) {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ₁ R₁} {s₂ : FloerStage T p q k δ₂ R₂}
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  subst hδ
  cases s₁; cases s₂
  dsimp only at hp hm
  subst hp; subst hm
  rfl

private theorem withWeightDatum_eq_includeData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ)
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T p q k δ' R₂}
    (hp : s₂.path = s₁.path) (hm : s₂.map = s₁.map) :
    withWeightDatum s₁.includeData.1 hδ' hle = s₂.includeData.1 := by
  cases s₁; cases s₂
  dsimp only at hp hm
  subst hp; subst hm
  rfl

private def shrinkStage {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hle : δ₀ ≤ δ) {R₀ : ℕ} (s : FloerStage T p q k δ R₀) :
    FloerStage T p q k δ₀ R₀ where
  path := s.path
  small := s.path.shrink s.small hδ₀ hle
  map := s.map
  weighted := weighted_shrink s.weighted hle
  left := s.left
  right := s.right

private lemma isFloerLinearizationOn_cast {x y : FloerOperatorDatum} (h : x = y)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {src : FloerSourceModel x W} {tgt : FloerTargetModel x Y} {op : W →L[ℝ] Y}
    (hmod : IsFloerLinearizationOn src tgt op) :
    IsFloerLinearizationOn (h ▸ src) (h ▸ tgt) op := by
  subst h; exact hmod

private lemma src_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel x W} {w : W} {ξ : FloerAlong y.raw} {ξ' : FloerAlong x.raw}
    (hξ : HEq ξ ξ') :
    (h ▸ src : FloerSourceModel y W).rel w ξ ↔ src.rel w ξ' := by
  subst h; cases hξ; rfl

private lemma tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h; cases hη; rfl

private lemma dataFamily_weight_cast {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y} {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁) (s : unitInterval) :
    (hP ▸ F : FloerDataFamily m m' W Y entry exit entry' exit' P₂).weight s = F.weight s := by
  subst hP; rfl

private lemma dataFamily_stage_cast {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m.W ≃L[ℝ] W} {exit : m.Y ≃L[ℝ] Y} {entry' : m'.W ≃L[ℝ] W} {exit' : m'.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m m' W Y entry exit entry' exit' P₁) (s : unitInterval) :
    ((hP ▸ F : FloerDataFamily m m' W Y entry exit entry' exit' P₂).stage s).path =
        (F.stage s).path ∧
      ((hP ▸ F : FloerDataFamily m m' W Y entry exit entry' exit' P₂).stage s).map =
        (F.stage s).map := by
  subst hP; exact ⟨rfl, rfl⟩

private lemma expWeight_add (α β : ℝ) (y : PlaneCoord) :
    expWeight (α + β) y = expWeight α y * expWeight β y := by
  unfold expWeight
  rw [add_mul, Real.exp_add]

private lemma expWeight_zero (y : PlaneCoord) : expWeight 0 y = 1 := by
  unfold expWeight; simp

private def scaleEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  { toLinearEquiv :=
      { toFun := fun v => c • e v
        map_add' := fun x y => by simp [map_add, smul_add]
        map_smul' := fun r x => by dsimp only; rw [map_smul, smul_comm]; rfl
        invFun := fun v => e.symm (c⁻¹ • v)
        left_inv := fun v => by simp [map_smul, smul_smul, inv_mul_cancel₀ hc]
        right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hc] }
    continuous_toFun := continuous_const.smul e.continuous
    continuous_invFun := e.symm.continuous.comp (continuous_const.smul continuous_id) }

private lemma scaleEquiv_coe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) :
    ((scaleEquiv c hc e : E ≃L[ℝ] E) : E →L[ℝ] E) = c • (e : E →L[ℝ] E) := by
  ext v; rfl

private lemma scaleEquiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) (v : E) :
    scaleEquiv c hc e v = c • e v := rfl

private lemma floerFibreCoord_smul {T : FloerTarget} (x₁ x₂ a b : T.M) (c : ℝ)
    (σ : T.E →L[ℝ] T.E) :
    floerFibreCoord x₁ x₂ a b (c • σ) = c • floerFibreCoord x₁ x₂ a b σ := by
  unfold floerFibreCoord
  ext v
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]

private structure WeightSlice (x : FloerOperatorDatum) where
  W : Type
  normedW : NormedAddCommGroup W
  spaceW : NormedSpace ℝ W
  completeW : CompleteSpace W
  Y : Type
  normedY : NormedAddCommGroup Y
  spaceY : NormedSpace ℝ Y
  completeY : CompleteSpace Y
  src : letI := normedW; letI := spaceW; FloerSourceModel x W
  tgt : letI := normedY; letI := spaceY; FloerTargetModel x Y
  op : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY; W →L[ℝ] Y
  models : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY;
    IsFloerLinearizationOn src tgt op
  fred : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY;
    fredholmCondition op

attribute [instance] WeightSlice.normedW WeightSlice.spaceW WeightSlice.completeW
  WeightSlice.normedY WeightSlice.spaceY WeightSlice.completeY

private noncomputable def mkWeightSlice (x : FloerOperatorDatum) : WeightSlice x := by
  have h : Nonempty (WeightSlice x) := by
    obtain ⟨W, Y, instWg, instWs, instYg, instYs, op, hWc, hYc, src, tgt, hmod⟩ :=
      FloerDerivative.existence x
    letI := instWg; letI := instWs; letI := instYg; letI := instYs
    exact ⟨⟨W, instWg, instWs, hWc, Y, instYg, instYs, hYc, src, tgt, op, hmod,
      FloerOperatorFredholm.proved x W Y src tgt op hmod⟩⟩
  exact Classical.choice h

/-! ### Trigonometric commutator operator along a `FloerDataFamily` -/

private def commutatorOp {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) (P : W →L[ℝ] Y) : W →L[ℝ] Y :=
  M1Y.comp (P.comp M0W - M0Y.comp P) - M0Y.comp (P.comp M1W - M1Y.comp P)

private theorem continuous_commutatorOp {X : Type*} {W Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) {P : X → (W →L[ℝ] Y)} (hP : Continuous P) :
    Continuous (fun x => commutatorOp M0W M1W M0Y M1Y (P x)) := by
  unfold commutatorOp
  have hL : ∀ (A : Y →L[ℝ] Y) (f : X → (W →L[ℝ] Y)), Continuous f →
      Continuous (fun x => A.comp (f x)) := by
    intro A f hf
    have hcont : Continuous (fun B : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun B₀ ε hε => ?_
      have hA : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
      refine ⟨ε / (‖A‖ + 1), div_pos hε hA, fun B hB => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      rw [dist_eq_norm] at hB
      calc ‖A.comp (B - B₀)‖
          ≤ ‖A‖ * ‖B - B₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A‖ + 1) * ‖B - B₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := mul_lt_mul_of_pos_left hB hA
        _ = ε := mul_div_cancel₀ ε hA.ne'
    exact hcont.comp hf
  have hR : ∀ (B : W →L[ℝ] W), Continuous (fun x => (P x).comp B) := by
    intro B
    have hcont : Continuous (fun A : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun A₀ ε hε => ?_
      have hB : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
      refine ⟨ε / (‖B‖ + 1), div_pos hε hB, fun A hA => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      rw [dist_eq_norm] at hA
      calc ‖(A - A₀).comp B‖
          ≤ ‖A - A₀‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A - A₀‖ * (‖B‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (‖B‖ + 1)) * (‖B‖ + 1) := mul_lt_mul_of_pos_right hA hB
        _ = ε := div_mul_cancel₀ ε hB.ne'
    exact hcont.comp hP
  exact (hL M1Y _ ((hR M0W).sub (hL M0Y P hP))).sub (hL M0Y _ ((hR M1W).sub (hL M1Y P hP)))

private structure TrigMults {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) where
  M0W : t.W →L[ℝ] t.W
  M1W : t.W →L[ℝ] t.W
  M0Y : t.Y →L[ℝ] t.Y
  M1Y : t.Y →L[ℝ] t.Y
  hM0W : ∀ w ξ, (F.src 0).rel (F.Φ 0 w) ξ → (F.src 0).rel (F.Φ 0 (M0W w)) (mulTrigAlong 0 ξ)
  hM1W : ∀ w ξ, (F.src 0).rel (F.Φ 0 w) ξ → (F.src 0).rel (F.Φ 0 (M1W w)) (mulTrigAlong 1 ξ)
  hM0Y : ∀ u η, (F.tgt 0).rel (F.Ψ 0 u) η → (F.tgt 0).rel (F.Ψ 0 (M0Y u)) (mulTrigForms 0 η)
  hM1Y : ∀ u η, (F.tgt 0).rel (F.Ψ 0 u) η → (F.tgt 0).rel (F.Ψ 0 (M1Y u)) (mulTrigForms 1 η)

private noncomputable def mkTrigMults {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) :
    TrigMults F := by
  haveI : CompleteSpace (F.Ws 0) := completeSpace_of_cle (F.Φ 0)
  haveI : CompleteSpace (F.Ys 0) := completeSpace_of_cle (F.Ψ 0)
  have h0W := source_trig_clm 0 (F.src 0)
  have h1W := source_trig_clm 1 (F.src 0)
  have h0Y := target_trig_clm 0 (F.tgt 0)
  have h1Y := target_trig_clm 1 (F.tgt 0)
  let M0W : t.W →L[ℝ] t.W := (F.Φ 0).symm.toContinuousLinearMap.comp
    (h0W.choose.comp (F.Φ 0).toContinuousLinearMap)
  let M1W : t.W →L[ℝ] t.W := (F.Φ 0).symm.toContinuousLinearMap.comp
    (h1W.choose.comp (F.Φ 0).toContinuousLinearMap)
  let M0Y : t.Y →L[ℝ] t.Y := (F.Ψ 0).symm.toContinuousLinearMap.comp
    (h0Y.choose.comp (F.Ψ 0).toContinuousLinearMap)
  let M1Y : t.Y →L[ℝ] t.Y := (F.Ψ 0).symm.toContinuousLinearMap.comp
    (h1Y.choose.comp (F.Ψ 0).toContinuousLinearMap)
  exact
    { M0W := M0W
      M1W := M1W
      M0Y := M0Y
      M1Y := M1Y
      hM0W := fun w ξ hξ => by
        have h : F.Φ 0 (M0W w) = h0W.choose (F.Φ 0 w) := (F.Φ 0).apply_symm_apply _
        rw [h]; exact h0W.choose_spec _ _ hξ
      hM1W := fun w ξ hξ => by
        have h : F.Φ 0 (M1W w) = h1W.choose (F.Φ 0 w) := (F.Φ 0).apply_symm_apply _
        rw [h]; exact h1W.choose_spec _ _ hξ
      hM0Y := fun u η hη => by
        have h : F.Ψ 0 (M0Y u) = h0Y.choose (F.Ψ 0 u) := (F.Ψ 0).apply_symm_apply _
        rw [h]; exact h0Y.choose_spec _ _ hη
      hM1Y := fun u η hη => by
        have h : F.Ψ 0 (M1Y u) = h1Y.choose (F.Ψ 0 u) := (F.Ψ 0).apply_symm_apply _
        rw [h]; exact h1Y.choose_spec _ _ hη }

set_option maxHeartbeats 600000 in
/-- At any parameter `s` and target weight `w_tgt ∈ (0, F.weight s]`, conjugating a Floer
linearization at `(F.stage s)` with weight `w_tgt` back to `(t.W, t.Y)` via `expWeight`
equals `(t.path s).val + (F.weight s - w_tgt) • commutatorOp M0W M1W M0Y M1Y (t.path s).val`. -/
private theorem weightShift_conj_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (tm : TrigMults F)
    (s : unitInterval) {w_tgt : ℝ} (hw_pos : 0 < w_tgt) (hw_le : w_tgt ≤ F.weight s)
    {W_lo Y_lo : Type} [NormedAddCommGroup W_lo] [NormedSpace ℝ W_lo]
    [NormedAddCommGroup Y_lo] [NormedSpace ℝ Y_lo]
    (src_lo : FloerSourceModel (withWeightDatum (F.stage s).includeData.1 hw_pos hw_le) W_lo)
    (tgt_lo : FloerTargetModel (withWeightDatum (F.stage s).includeData.1 hw_pos hw_le) Y_lo)
    (op_lo : W_lo →L[ℝ] Y_lo) (hmod_lo : IsFloerLinearizationOn src_lo tgt_lo op_lo)
    (Ms : F.Ws s ≃L[ℝ] W_lo)
    (hMs : ∀ v ξ, (F.src s).rel v ξ → src_lo.rel (Ms v) (mulAlong (F.weight s - w_tgt) ξ))
    (Ns : F.Ys s ≃L[ℝ] Y_lo)
    (hNs_symm : ∀ v η, tgt_lo.rel v η →
      (F.tgt s).rel (Ns.symm v) (mulForms (w_tgt - F.weight s) η)) :
    conjugated op_lo ((F.Φ s).trans Ms).symm ((F.Ψ s).trans Ns).symm =
      (t.path s).val + (F.weight s - w_tgt) •
        commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val := by
  set α : ℝ := F.weight s - w_tgt
  have hnegα : w_tgt - F.weight s = -α := by ring
  ext w
  apply (F.Ψ s).injective
  have hlhs_eq : (F.Ψ s) (conjugated op_lo ((F.Φ s).trans Ms).symm ((F.Ψ s).trans Ns).symm w) =
      Ns.symm (op_lo (Ms (F.Φ s w))) := by
    change (F.Ψ s) ((F.Ψ s).symm (Ns.symm (op_lo (Ms (F.Φ s w))))) = _
    rw [(F.Ψ s).apply_symm_apply]
  rw [hlhs_eq]
  have hop_eq : ∀ v : t.W, F.Ψ s ((t.path s).val v) = F.op s (F.Φ s v) := by
    intro v
    have hp := congrArg (fun L : t.W →L[ℝ] t.Y => L v) (F.path_eq s)
    change (t.path s).val v = (F.Ψ s).symm (F.op s (F.Φ s v)) at hp
    rw [hp, (F.Ψ s).apply_symm_apply]
  obtain ⟨ξ₀, hξ₀⟩ := (F.src 0).isRealization.exists_rep (F.Φ 0 w)
  let ζ : FloerAlong (F.stage s).includeData.1.raw := fun y => F.srcTransport s y (ξ₀ y)
  have hζ : (F.src s).rel (F.Φ s w) ζ := F.src_rep s w ξ₀ hξ₀
  have hζ0 : (F.src s).rel (F.Φ s (tm.M0W w)) (mulTrigAlong 0 ζ) := by
    have h1 := F.src_rep s (tm.M0W w) (mulTrigAlong 0 ξ₀) (tm.hM0W w ξ₀ hξ₀)
    have hfun : (fun y => F.srcTransport s y (mulTrigAlong 0 ξ₀ y)) = mulTrigAlong 0 ζ := by
      funext y; simp only [mulTrigAlong, ζ, map_smul]
    rwa [hfun] at h1
  have hζ1 : (F.src s).rel (F.Φ s (tm.M1W w)) (mulTrigAlong 1 ζ) := by
    have h1 := F.src_rep s (tm.M1W w) (mulTrigAlong 1 ξ₀) (tm.hM1W w ξ₀ hξ₀)
    have hfun : (fun y => F.srcTransport s y (mulTrigAlong 1 ξ₀ y)) = mulTrigAlong 1 ζ := by
      funext y; simp only [mulTrigAlong, ζ, map_smul]
    rwa [hfun] at h1
  have hζα : src_lo.rel (Ms (F.Φ s w)) (mulAlong α ζ) := hMs _ _ hζ
  obtain ⟨ηa, hηa⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 ((t.path s).val w))
  obtain ⟨η0a, hη0a⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 ((t.path s).val (tm.M0W w)))
  obtain ⟨η1a, hη1a⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 ((t.path s).val (tm.M1W w)))
  let η : FloerForms (F.stage s).includeData.1.raw :=
    fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (ηa y)
  let η₀ : FloerForms (F.stage s).includeData.1.raw :=
    fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (η0a y)
  let η₁ : FloerForms (F.stage s).includeData.1.raw :=
    fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (η1a y)
  have hη : (F.tgt s).rel (F.Ψ s ((t.path s).val w)) η := F.tgt_rep s _ ηa hηa
  have hη₀ : (F.tgt s).rel (F.Ψ s ((t.path s).val (tm.M0W w))) η₀ := F.tgt_rep s _ η0a hη0a
  have hη₁ : (F.tgt s).rel (F.Ψ s ((t.path s).val (tm.M1W w))) η₁ := F.tgt_rep s _ η1a hη1a
  have hcomm_rep : ∀ (u₁ u₂ : t.Y) (θ₁ θ₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (n₁ n₂ : ℕ)
      (Mn₁ Mn₂ : t.Y →L[ℝ] t.Y),
      (∀ u θ, (F.tgt 0).rel (F.Ψ 0 u) θ → (F.tgt 0).rel (F.Ψ 0 (Mn₁ u)) (mulTrigForms n₁ θ)) →
      (∀ u θ, (F.tgt 0).rel (F.Ψ 0 u) θ → (F.tgt 0).rel (F.Ψ 0 (Mn₂ u)) (mulTrigForms n₂ θ)) →
      (F.tgt 0).rel (F.Ψ 0 u₁) θ₁ → (F.tgt 0).rel (F.Ψ 0 u₂) θ₂ →
      (F.tgt s).rel (F.Ψ s (Mn₁ (u₁ - Mn₂ u₂)))
        (fun y => trigWeight n₁ y •
          ((F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₁ y) -
            trigWeight n₂ y • (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₂ y))) := by
    intro u₁ u₂ θ₁ θ₂ n₁ n₂ Mn₁ Mn₂ hMn₁ hMn₂ hθ₁ hθ₂
    have hs1 : (F.tgt 0).rel (F.Ψ 0 (u₁ - Mn₂ u₂)) (θ₁ - mulTrigForms n₂ θ₂) := by
      rw [map_sub]
      exact FloerOperatorBound.target_sub (F.tgt 0) hθ₁ (hMn₂ u₂ θ₂ hθ₂)
    have hs2 := hMn₁ (u₁ - Mn₂ u₂) _ hs1
    have hs3 := F.tgt_rep s (Mn₁ (u₁ - Mn₂ u₂)) _ hs2
    have hfun :
        (fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp
          (mulTrigForms n₁ (θ₁ - mulTrigForms n₂ θ₂) y)) =
        (fun y => trigWeight n₁ y •
          ((F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₁ y) -
            trigWeight n₂ y • (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₂ y))) := by
      funext y
      ext v
      simp only [mulTrigForms, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, map_smul, map_sub]
    rwa [hfun] at hs3
  have hterm1 := hcomm_rep ((t.path s).val (tm.M0W w)) ((t.path s).val w) η0a ηa 1 0 tm.M1Y tm.M0Y
    tm.hM1Y tm.hM0Y hη0a hηa
  have hterm2 := hcomm_rep ((t.path s).val (tm.M1W w)) ((t.path s).val w) η1a ηa 0 1 tm.M0Y tm.M1Y
    tm.hM0Y tm.hM1Y hη1a hηa
  have hK_rep : (F.tgt s).rel (F.Ψ s (commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val w))
      (fun y => trigWeight 1 y • (η₀ y - trigWeight 0 y • η y) -
        trigWeight 0 y • (η₁ y - trigWeight 1 y • η y)) := by
    have hKeq : commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val w =
        tm.M1Y ((t.path s).val (tm.M0W w) - tm.M0Y ((t.path s).val w)) -
        tm.M0Y ((t.path s).val (tm.M1W w) - tm.M1Y ((t.path s).val w)) := rfl
    rw [hKeq, map_sub]
    exact FloerOperatorBound.target_sub (F.tgt s) hterm1 hterm2
  let η_rhs : FloerForms (F.stage s).includeData.1.raw :=
    fun y => η y + α • (trigWeight 1 y • (η₀ y - trigWeight 0 y • η y) -
      trigWeight 0 y • (η₁ y - trigWeight 1 y • η y))
  have hrhs_rep : (F.tgt s).rel
      (F.Ψ s (((t.path s).val + α • commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val) w))
      η_rhs := by
    change (F.tgt s).rel
      (F.Ψ s ((t.path s).val w + α • commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val w))
      η_rhs
    rw [map_add, map_smul]
    exact (F.tgt s).isRealization.rel_add _ _ _ _ hη ((F.tgt s).isRealization.rel_smul α _ _ hK_rep)
  obtain ⟨η_lo, hη_lo⟩ := tgt_lo.isRealization.exists_rep (op_lo (Ms (F.Φ s w)))
  have hlhs_rep : (F.tgt s).rel (Ns.symm (op_lo (Ms (F.Φ s w)))) (mulForms (-α) η_lo) := by
    rw [← hnegα]
    exact hNs_symm _ _ hη_lo
  obtain ⟨C⟩ := (F.models s).1
  have heq : FloerWeakEquation C .trajectory ζ η := by
    rw [hop_eq w] at hη
    exact (F.models s).weak C hζ hη
  have heq0 : FloerWeakEquation C .trajectory (mulTrigAlong 0 ζ) η₀ := by
    rw [hop_eq (tm.M0W w)] at hη₀
    exact (F.models s).weak C hζ0 hη₀
  have heq1 : FloerWeakEquation C .trajectory (mulTrigAlong 1 ζ) η₁ := by
    rw [hop_eq (tm.M1W w)] at hη₁
    exact (F.models s).weak C hζ1 hη₁
  have heqα : FloerWeakEquation C .trajectory (mulAlong α ζ) η_lo :=
    weakEquation_of_transportConn
      (hmod_lo.weak (transportConn (F.stage s).includeData.1.raw.small.2.1 le_rfl hw_pos hw_le C)
        hζα hη_lo)
  have hae : AEEqOnPlane (mulForms (-α) η_lo) η_rhs :=
    weakEquation_trig_commutator C α heq heq0 heq1 heqα
  exact (F.tgt s).isRealization.unique _ _ _
    ((F.tgt s).ae_rep _ _ _ hlhs_rep hae ((F.tgt s).isRealization.rep_mem _ _ hrhs_rep)) hrhs_rep

/-! ### Fredholmness and boundary identifications of the weight-lowering square -/

private theorem weightSquare_fredholm {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hw : ∀ s, δ' ≤ F.weight s) (tm : TrigMults F) (z : unitInterval × unitInterval) :
    fredholmCondition ((t.path z.1).val + ((z.2 : ℝ) * (F.weight z.1 - δ')) •
      commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path z.1).val) := by
  haveI : CompleteSpace (F.Ws z.1) := completeSpace_of_cle (F.Φ z.1)
  haveI : CompleteSpace (F.Ys z.1) := completeSpace_of_cle (F.Ψ z.1)
  let w_z : ℝ := F.weight z.1 - (z.2 : ℝ) * (F.weight z.1 - δ')
  have hw_pos : 0 < w_z := by
    have hws := hw z.1; dsimp only [w_z]; nlinarith [z.2.2.1, z.2.2.2]
  have hw_le : w_z ≤ F.weight z.1 := by
    have hws := hw z.1; dsimp only [w_z]; nlinarith [z.2.2.1, z.2.2.2]
  let x := (F.stage z.1).includeData.1
  have hx_self : withWeightDatum x x.raw.small.2.1 le_rfl = x := withWeightDatum_self x
  let sl := mkWeightSlice (withWeightDatum x hw_pos hw_le)
  let ms_hi : FloerSourceModel (withWeightDatum x x.raw.small.2.1 le_rfl) (F.Ws z.1) :=
    hx_self.symm ▸ F.src z.1
  let mt_hi : FloerTargetModel (withWeightDatum x x.raw.small.2.1 le_rfl) (F.Ys z.1) :=
    hx_self.symm ▸ F.tgt z.1
  obtain ⟨Ms, hMs_fwd, _⟩ := source_mul_iso_any sl.src ms_hi
  obtain ⟨Ns, _, hNs_bwd⟩ := target_mul_iso_any sl.tgt mt_hi
  have hMs : ∀ v ξ, (F.src z.1).rel v ξ →
      sl.src.rel (Ms v) (mulAlong (F.weight z.1 - w_z) ξ) := fun v ξ hξ =>
    hMs_fwd v ξ ((src_rel_cast hx_self.symm HEq.rfl).mpr hξ)
  have hNs : ∀ v η, sl.tgt.rel v η →
      (F.tgt z.1).rel (Ns.symm v) (mulForms (w_z - F.weight z.1) η) := fun v η hη =>
    (tgt_rel_cast hx_self.symm HEq.rfl).mp (hNs_bwd v η hη)
  have hconj := weightShift_conj_eq F tm z.1 hw_pos hw_le sl.src sl.tgt sl.op sl.models Ms hMs Ns hNs
  have hα : F.weight z.1 - w_z = (z.2 : ℝ) * (F.weight z.1 - δ') := by
    dsimp only [w_z]; ring
  rw [hα] at hconj
  rw [← hconj]
  exact (mkConjugation sl.op sl.fred ((F.Φ z.1).trans Ms).symm ((F.Ψ z.1).trans Ns).symm).fredholm

private theorem side_operator_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (tm : TrigMults F) (s₀ : unitInterval) (hsw : F.weight s₀ = δ)
    (hsp : (F.stage s₀).path = m.stage.path) (hsm : (F.stage s₀).map = m.stage.map)
    (ent : m.W ≃L[ℝ] t.W) (ex : m.Y ≃L[ℝ] t.Y)
    (hent : ∀ w ξ, m.src.rel w ξ → (F.src s₀).rel (F.Φ s₀ (ent w)) ξ)
    (hex : ∀ w η, m.tgt.rel w η → (F.tgt s₀).rel (F.Ψ s₀ (ex w)) η)
    (r : unitInterval) {w_r : ℝ} (hwr_pos : 0 < w_r) (hwr_le : w_r ≤ δ)
    (hwr_eq : w_r = δ - (r : ℝ) * (δ - δ'))
    {W_r Y_r : Type} [NormedAddCommGroup W_r] [NormedSpace ℝ W_r]
    [NormedAddCommGroup Y_r] [NormedSpace ℝ Y_r]
    (src_r : FloerSourceModel (withWeightDatum m.stage.includeData.1 hwr_pos hwr_le) W_r)
    (tgt_r : FloerTargetModel (withWeightDatum m.stage.includeData.1 hwr_pos hwr_le) Y_r)
    (op_r : W_r →L[ℝ] Y_r) (hmod_r : IsFloerLinearizationOn src_r tgt_r op_r)
    (Mr : m.W ≃L[ℝ] W_r) (hMr : ∀ w ξ, m.src.rel w ξ → src_r.rel (Mr w) (mulAlong (δ - w_r) ξ))
    (Nr : m.Y ≃L[ℝ] Y_r) (hNr : ∀ v η, tgt_r.rel v η → m.tgt.rel (Nr.symm v) (mulForms (w_r - δ) η)) :
    (t.path s₀).val + ((r : ℝ) * (F.weight s₀ - δ')) •
        commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s₀).val =
      conjugated (conjugated op_r Mr.symm Nr.symm) ent ex := by
  haveI : CompleteSpace (F.Ws s₀) := completeSpace_of_cle (F.Φ s₀)
  have hx0 : (F.stage s₀).includeData.1 = m.stage.includeData.1 :=
    includeData_eq_of_eq' hsw hsp hsm
  have hwr_le_s : w_r ≤ F.weight s₀ := hsw.symm ▸ hwr_le
  have hx_eq : withWeightDatum (F.stage s₀).includeData.1 hwr_pos hwr_le_s =
      withWeightDatum m.stage.includeData.1 hwr_pos hwr_le :=
    withWeightDatum_congr hx0 hwr_pos hwr_le_s hwr_le
  let src_r' : FloerSourceModel (withWeightDatum (F.stage s₀).includeData.1 hwr_pos hwr_le_s) W_r :=
    hx_eq.symm ▸ src_r
  let tgt_r' : FloerTargetModel (withWeightDatum (F.stage s₀).includeData.1 hwr_pos hwr_le_s) Y_r :=
    hx_eq.symm ▸ tgt_r
  have hmod_r' : IsFloerLinearizationOn src_r' tgt_r' op_r :=
    isFloerLinearizationOn_cast hx_eq.symm hmod_r
  let Ms : F.Ws s₀ ≃L[ℝ] W_r := (ent.trans (F.Φ s₀)).symm.trans Mr
  let Ns : F.Ys s₀ ≃L[ℝ] Y_r := (ex.trans (F.Ψ s₀)).symm.trans Nr
  obtain ⟨e_inv, he_inv, _⟩ :=
    FloerModels.proved.2.2.1 m.stage.includeData.1 (F.Ws s₀) m.W (hx0 ▸ F.src s₀) m.src
  have hMs : ∀ v ξ, (F.src s₀).rel v ξ →
      src_r'.rel (Ms v) (mulAlong (F.weight s₀ - w_r) ξ) := by
    intro v ξ hξ
    have hξ' : (hx0 ▸ F.src s₀ : FloerSourceModel m.stage.includeData.1 (F.Ws s₀)).rel v ξ :=
      (src_rel_cast hx0 HEq.rfl).mpr hξ
    have hm_rel : m.src.rel (e_inv v) ξ := he_inv v ξ hξ'
    have hf_rel : (F.src s₀).rel (F.Φ s₀ (ent (e_inv v))) ξ := hent (e_inv v) ξ hm_rel
    have hv_eq : F.Φ s₀ (ent (e_inv v)) = v := (F.src s₀).isRealization.unique _ _ _ hf_rel hξ
    have he_eq : e_inv v = (ent.trans (F.Φ s₀)).symm v := by
      apply (ent.trans (F.Φ s₀)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hv_eq
    rw [he_eq] at hm_rel
    have h1 : src_r.rel (Ms v) (mulAlong (δ - w_r) ξ) := hMr _ ξ hm_rel
    have hsub : F.weight s₀ - w_r = δ - w_r := congrArg (· - w_r) hsw
    have hmul : mulAlong (F.weight s₀ - w_r) ξ = mulAlong (δ - w_r) ξ :=
      congrArg (fun a => mulAlong a ξ) hsub
    rw [hmul]
    exact (src_rel_cast hx_eq.symm HEq.rfl).mpr h1
  have hNs : ∀ v η, tgt_r'.rel v η →
      (F.tgt s₀).rel (Ns.symm v) (mulForms (w_r - F.weight s₀) η) := by
    intro v η hη
    have h1 : tgt_r.rel v η := (tgt_rel_cast hx_eq.symm HEq.rfl).mp hη
    have h2 : m.tgt.rel (Nr.symm v) (mulForms (w_r - δ) η) := hNr v η h1
    have h3 : (F.tgt s₀).rel (F.Ψ s₀ (ex (Nr.symm v))) (mulForms (w_r - δ) η) := hex _ _ h2
    have hNsv : Ns.symm v = F.Ψ s₀ (ex (Nr.symm v)) := rfl
    have hsub : w_r - F.weight s₀ = w_r - δ := congrArg (w_r - ·) hsw
    have hmul : mulForms (w_r - F.weight s₀) η = mulForms (w_r - δ) η :=
      congrArg (fun a => mulForms a η) hsub
    rw [hNsv, hmul]
    exact h3
  have hconj := weightShift_conj_eq F tm s₀ hwr_pos hwr_le_s src_r' tgt_r' op_r hmod_r' Ms hMs Ns hNs
  have hα : F.weight s₀ - w_r = (r : ℝ) * (F.weight s₀ - δ') := by
    rw [hsw, hwr_eq]; ring
  rw [hα] at hconj
  rw [← hconj]
  have heW : ((F.Φ s₀).trans Ms).symm = Mr.symm.trans ent := by
    ext w; simp [Ms]
  have heY : ((F.Ψ s₀).trans Ns).symm = Nr.symm.trans ex := by
    ext y; simp [Ns]
  rw [heW, heY, conjugated_trans]

/-! ### Edge orientation comparison under conjugation -/

set_option maxHeartbeats 600000 in
private theorem edge_orientation_eq (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m : FloerModelledDatum T p q k δ} {m' : FloerModelledDatum T p q k δ'}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (M₀ : m.W ≃L[ℝ] m'.W) (N₀ : m.Y ≃L[ℝ] m'.Y)
    (cM : Conjugation m'.op M₀.symm N₀.symm)
    (p_R : Path (⟨m.op, m.fredholm⟩ : Locus m.W m.Y)
      (⟨conjugated m'.op M₀.symm N₀.symm, cM.fredholm⟩ : Locus m.W m.Y))
    (entry : m.W ≃L[ℝ] W) (exit : m.Y ≃L[ℝ] Y)
    (conj : Conjugation m.op entry exit)
    (conj_lo : Conjugation m'.op (M₀.symm.trans entry) (N₀.symm.trans exit))
    (edge : Path (⟨conjugated m.op entry exit, conj.fredholm⟩ : Locus W Y)
      (⟨conjugated m'.op (M₀.symm.trans entry) (N₀.symm.trans exit), conj_lo.fredholm⟩ : Locus W Y))
    (hedge : ∀ r : unitInterval, (edge r).val = conjugated (p_R r).val entry exit) :
    (conj.orientation m.op entry exit m.fredholm).trans
      ((pathTransport h edge).trans
        (conj_lo.orientation m'.op (M₀.symm.trans entry) (N₀.symm.trans exit) m'.fredholm).symm) =
      (pathTransport h p_R).trans (cM.orientation m'.op M₀.symm N₀.symm m'.fredholm).symm := by
  have ha : conjLocus entry exit ⟨m.op, m.fredholm⟩ =
      ⟨conjugated m.op entry exit, conj.fredholm⟩ := Subtype.ext rfl
  have hb : conjLocus entry exit ⟨conjugated m'.op M₀.symm N₀.symm, cM.fredholm⟩ =
      ⟨conjugated m'.op (M₀.symm.trans entry) (N₀.symm.trans exit), conj_lo.fredholm⟩ :=
    Subtype.ext (conjugated_trans m'.op M₀.symm N₀.symm entry exit)
  have hp_eq : edge = (conjPath entry exit p_R).cast ha.symm hb.symm :=
    Path.ext (funext fun r => Subtype.ext (hedge r))
  rw [hp_eq, pathTransport_cast h (conjPath entry exit p_R) ha hb,
    pathTransport_conjPath h entry exit p_R]
  have hha : congrArg Subtype.val ha = rfl := rfl
  have hc0 : conj.orientation m.op entry exit m.fredholm =
      (conjOfEquiv m.op entry exit m.fredholm).orientation m.op entry exit m.fredholm :=
    conjugation_orientation_eq conj (conjOfEquiv m.op entry exit m.fredholm) m.fredholm
  have hc1 := conjugation_orientation_trans m'.fredholm M₀.symm N₀.symm entry exit cM
    (conjOfEquiv (conjugated m'.op M₀.symm N₀.symm) entry exit cM.fredholm) conj_lo
  apply LinearEquiv.ext
  intro v
  rw [hha, orientCast_refl]
  change (conj_lo.orientation m'.op (M₀.symm.trans entry) (N₀.symm.trans exit) m'.fredholm).symm
      (orientCast (congrArg Subtype.val hb)
        ((conjOfEquiv (conjugated m'.op M₀.symm N₀.symm) entry exit cM.fredholm).orientation
          (conjugated m'.op M₀.symm N₀.symm) entry exit cM.fredholm
          (pathTransport h p_R
            ((conjOfEquiv m.op entry exit m.fredholm).orientation m.op entry exit m.fredholm |>.symm
              (conj.orientation m.op entry exit m.fredholm v))))) =
    (cM.orientation m'.op M₀.symm N₀.symm m'.fredholm).symm (pathTransport h p_R v)
  rw [hc0, LinearEquiv.symm_apply_apply]
  apply (conj_lo.orientation m'.op (M₀.symm.trans entry) (N₀.symm.trans exit) m'.fredholm).injective
  rw [LinearEquiv.apply_symm_apply]
  have hstep := congrArg (fun e => e ((cM.orientation m'.op M₀.symm N₀.symm m'.fredholm).symm
    (pathTransport h p_R v))) hc1.symm
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hstep
  exact hstep.symm

/-! ### Top-edge constant-weight `FloerDataFamily` construction -/

private structure TopSlice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hw : ∀ s, δ' ≤ F.weight s) (s : unitInterval) where
  sl : WeightSlice (shrinkStage hδ' (hw s) (F.stage s)).includeData.1
  M : F.Ws s ≃L[ℝ] sl.W
  N : F.Ys s ≃L[ℝ] sl.Y
  M_fwd : ∀ v ξ, (F.src s).rel v ξ → sl.src.rel (M v) (mulAlong (F.weight s - δ') ξ)
  M_bwd : ∀ v ξ, sl.src.rel v ξ → (F.src s).rel (M.symm v) (mulAlong (δ' - F.weight s) ξ)
  N_fwd : ∀ v η, (F.tgt s).rel v η → sl.tgt.rel (N v) (mulForms (F.weight s - δ') η)
  N_bwd : ∀ v η, sl.tgt.rel v η → (F.tgt s).rel (N.symm v) (mulForms (δ' - F.weight s) η)

private noncomputable def mkTopSlice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hw : ∀ s, δ' ≤ F.weight s) (s : unitInterval) :
    TopSlice F hδ' hw s := by
  haveI : CompleteSpace (F.Ws s) := completeSpace_of_cle (F.Φ s)
  haveI : CompleteSpace (F.Ys s) := completeSpace_of_cle (F.Ψ s)
  let x := (F.stage s).includeData.1
  let st := shrinkStage hδ' (hw s) (F.stage s)
  have hx_lo : withWeightDatum x hδ' (hw s) = st.includeData.1 :=
    withWeightDatum_eq_includeData hδ' (hw s) rfl rfl
  have hx_hi : withWeightDatum x x.raw.small.2.1 le_rfl = x := withWeightDatum_self x
  let sl := mkWeightSlice st.includeData.1
  let ms_lo : FloerSourceModel (withWeightDatum x hδ' (hw s)) sl.W := hx_lo.symm ▸ sl.src
  let mt_lo : FloerTargetModel (withWeightDatum x hδ' (hw s)) sl.Y := hx_lo.symm ▸ sl.tgt
  let ms_hi : FloerSourceModel (withWeightDatum x x.raw.small.2.1 le_rfl) (F.Ws s) :=
    hx_hi.symm ▸ F.src s
  let mt_hi : FloerTargetModel (withWeightDatum x x.raw.small.2.1 le_rfl) (F.Ys s) :=
    hx_hi.symm ▸ F.tgt s
  have hM := source_mul_iso_any ms_lo ms_hi
  have hN := target_mul_iso_any mt_lo mt_hi
  exact
    { sl := sl
      M := hM.choose
      N := hN.choose
      M_fwd := fun v ξ hξ => (src_rel_cast hx_lo.symm HEq.rfl).mp
        (hM.choose_spec.1 v ξ ((src_rel_cast hx_hi.symm HEq.rfl).mpr hξ))
      M_bwd := fun v ξ hξ => (src_rel_cast hx_hi.symm HEq.rfl).mp
        (hM.choose_spec.2 v ξ ((src_rel_cast hx_lo.symm HEq.rfl).mpr hξ))
      N_fwd := fun v η hη => (tgt_rel_cast hx_lo.symm HEq.rfl).mp
        (hN.choose_spec.1 v η ((tgt_rel_cast hx_hi.symm HEq.rfl).mpr hη))
      N_bwd := fun v η hη => (tgt_rel_cast hx_hi.symm HEq.rfl).mp
        (hN.choose_spec.2 v η ((tgt_rel_cast hx_lo.symm HEq.rfl).mpr hη)) }

private noncomputable def buildTopFamily {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') {m : FloerModelledDatum T p q k δ} {m' : FloerModelledDatum T p q k δ'}
    (hmp : m'.stage.path = m.stage.path) (hmm : m'.stage.map = m.stage.map)
    {t : FloerTransport m m} {t' : FloerTransport m' m'}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (F' : FloerDataFamily m' m' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1))
    (hw : ∀ s, δ' ≤ F.weight s) (hw' : ∀ s, F'.weight s = δ')
    (hstage : ∀ s, (F.stage s).path = (F'.stage s).path ∧ (F.stage s).map = (F'.stage s).map)
    (tm : TrigMults F) (M₀ : m.W ≃L[ℝ] m'.W) (N₀ : m.Y ≃L[ℝ] m'.Y)
    (hM₀_bwd : ∀ v ξ, m'.src.rel v ξ → m.src.rel (M₀.symm v) (mulAlong (δ' - δ) ξ))
    (hN₀_bwd : ∀ v η, m'.tgt.rel v η → m.tgt.rel (N₀.symm v) (mulForms (δ' - δ) η)) :
    FloerDataFamily m' m' t.W t.Y
      (M₀.symm.trans t.entry) (N₀.symm.trans t.exit)
      (M₀.symm.trans t.entry') (N₀.symm.trans t.exit')
      (fun s => (t.path s).val + (F.weight s - δ') •
        commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val) := by
  let topSl : ∀ s : unitInterval, TopSlice F hδ' hw s := fun s => mkTopSlice F hδ' hw s
  let st_lo : unitInterval → FloerStage T p q k δ' F.R := fun s => shrinkStage hδ' (hw s) (F.stage s)
  have hcont_exp : Continuous (fun z : unitInterval × PlaneCoord => expWeight (F.weight z.1 - δ) z.2) := by
    unfold expWeight
    exact Real.continuous_exp.comp
      (((F.continuous_weight.comp continuous_fst).sub continuous_const).mul
        (contDiff_absSmooth.continuous.comp
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)))
  refine
    { weight := fun _ => δ'
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := F.R
      stage := st_lo
      path_zero := F.path_zero.trans hmp.symm
      map_zero := F.map_zero.trans hmm.symm
      path_one := F.path_one.trans hmp.symm
      map_one := F.map_one.trans hmm.symm
      minWeight := F'.minWeight
      minWeight_pos := F'.minWeight_pos
      minWeight_le := fun _ => by
        have h0 := F'.minWeight_le 0
        rwa [hw' 0] at h0
      continuous_data := by
        have hv : (fun s => (st_lo s).view) = fun s => (F'.stage s).view := by
          funext s
          exact Prod.ext (hstage s).1 (hstage s).2
        rw [hv]
        exact F'.continuous_data
      Ws := fun s => (topSl s).sl.W
      normedWs := fun s => (topSl s).sl.normedW
      spaceWs := fun s => (topSl s).sl.spaceW
      Ys := fun s => (topSl s).sl.Y
      normedYs := fun s => (topSl s).sl.normedY
      spaceYs := fun s => (topSl s).sl.spaceY
      src := fun s => (topSl s).sl.src
      tgt := fun s => (topSl s).sl.tgt
      op := fun s => (topSl s).sl.op
      models := fun s => (topSl s).sl.models
      Φ := fun s => (F.Φ s).trans (topSl s).M
      Ψ := fun s => (F.Ψ s).trans (topSl s).N
      srcTransport := fun s y =>
        scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _) (F.srcTransport s y)
      tgtTransport := fun s y =>
        scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _) (F.tgtTransport s y)
      srcTransport_zero := fun y => by
        ext v
        rw [scaleEquiv_apply, F.weight_zero, sub_self, expWeight_zero, one_smul, F.srcTransport_zero]
      tgtTransport_zero := fun y => by
        ext v
        rw [scaleEquiv_apply, F.weight_zero, sub_self, expWeight_zero, one_smul, F.tgtTransport_zero]
      continuous_srcTransport := fun x₁ x₂ => by
        have h := hcont_exp.continuousOn.smul (F.continuous_srcTransport x₁ x₂)
        refine h.congr fun z _ => ?_
        change floerFibreCoord x₁ x₂ (floerPoint (F.stage 0).map z.2)
            (floerPoint (F.stage z.1).map z.2)
            ((scaleEquiv (expWeight (F.weight z.1 - δ) z.2) (Real.exp_ne_zero _)
              (F.srcTransport z.1 z.2) : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) = _
        rw [scaleEquiv_coe, floerFibreCoord_smul]
      continuous_tgtTransport := fun x₁ x₂ => by
        have h := hcont_exp.continuousOn.smul (F.continuous_tgtTransport x₁ x₂)
        refine h.congr fun z _ => ?_
        change floerFibreCoord x₁ x₂ (floerPoint (F.stage 0).map z.2)
            (floerPoint (F.stage z.1).map z.2)
            ((scaleEquiv (expWeight (F.weight z.1 - δ) z.2) (Real.exp_ne_zero _)
              (F.tgtTransport z.1 z.2) : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) = _
        rw [scaleEquiv_coe, floerFibreCoord_smul]
      src_rep := fun s w ξ hξ => by
        have h1 : (F.src 0).rel (F.Φ 0 w) (mulAlong (δ' - F.weight 0) ξ) := by
          have hb := (topSl 0).M_bwd ((topSl 0).M (F.Φ 0 w)) ξ hξ
          rwa [(topSl 0).M.symm_apply_apply] at hb
        have h2 := F.src_rep s w _ h1
        have h3 := (topSl s).M_fwd (F.Φ s w) _ h2
        have hfun : mulAlong (F.weight s - δ')
            (fun y => F.srcTransport s y (mulAlong (δ' - F.weight 0) ξ y)) =
            fun y => scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _)
              (F.srcTransport s y) (ξ y) := by
          funext y
          rw [scaleEquiv_apply]
          simp only [mulAlong, map_smul, smul_smul, ← expWeight_add, F.weight_zero]
          have : F.weight s - δ' + (δ' - δ) = F.weight s - δ := by ring
          rw [this]
        rwa [hfun] at h3
      tgt_rep := fun s w η hη => by
        have h1 : (F.tgt 0).rel (F.Ψ 0 w) (mulForms (δ' - F.weight 0) η) := by
          have hb := (topSl 0).N_bwd ((topSl 0).N (F.Ψ 0 w)) η hη
          rwa [(topSl 0).N.symm_apply_apply] at hb
        have h2 := F.tgt_rep s w _ h1
        have h3 := (topSl s).N_fwd (F.Ψ s w) _ h2
        have hfun : mulForms (F.weight s - δ')
            (fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (mulForms (δ' - F.weight 0) η y)) =
            fun y => ((scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _)
              (F.tgtTransport s y) : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E).comp (η y) := by
          funext y
          ext v
          rw [scaleEquiv_coe]
          simp only [mulForms, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
            map_smul, smul_smul, ← expWeight_add, F.weight_zero]
          have : F.weight s - δ' + (δ' - δ) = F.weight s - δ := by ring
          rw [this]
        rwa [hfun] at h3
      entry_rep := fun w ξ hξ => by
        have h1 := hM₀_bwd w ξ hξ
        have h2 := F.entry_rep (M₀.symm w) _ h1
        have h3 := (topSl 0).M_fwd (F.Φ 0 (t.entry (M₀.symm w))) _ h2
        have hfun : mulAlong (F.weight 0 - δ') (mulAlong (δ' - δ) ξ) = ξ := by
          funext y
          simp only [mulAlong, smul_smul, ← expWeight_add, F.weight_zero]
          have : δ - δ' + (δ' - δ) = 0 := by ring
          rw [this, expWeight_zero, one_smul]
        rwa [hfun] at h3
      exit_rep := fun w η hη => by
        have h1 := hN₀_bwd w η hη
        have h2 := F.exit_rep (N₀.symm w) _ h1
        have h3 := (topSl 0).N_fwd (F.Ψ 0 (t.exit (N₀.symm w))) _ h2
        have hfun : mulForms (F.weight 0 - δ') (mulForms (δ' - δ) η) = η := by
          funext y
          simp only [mulForms, smul_smul, ← expWeight_add, F.weight_zero]
          have : δ - δ' + (δ' - δ) = 0 := by ring
          rw [this, expWeight_zero, one_smul]
        rwa [hfun] at h3
      entry_rep' := fun w ξ hξ => by
        have h1 := hM₀_bwd w ξ hξ
        have h2 := F.entry_rep' (M₀.symm w) _ h1
        have h3 := (topSl 1).M_fwd (F.Φ 1 (t.entry' (M₀.symm w))) _ h2
        have hfun : mulAlong (F.weight 1 - δ') (mulAlong (δ' - δ) ξ) = ξ := by
          funext y
          simp only [mulAlong, smul_smul, ← expWeight_add, F.weight_one]
          have : δ - δ' + (δ' - δ) = 0 := by ring
          rw [this, expWeight_zero, one_smul]
        rwa [hfun] at h3
      exit_rep' := fun w η hη => by
        have h1 := hN₀_bwd w η hη
        have h2 := F.exit_rep' (N₀.symm w) _ h1
        have h3 := (topSl 1).N_fwd (F.Ψ 1 (t.exit' (N₀.symm w))) _ h2
        have hfun : mulForms (F.weight 1 - δ') (mulForms (δ' - δ) η) = η := by
          funext y
          simp only [mulForms, smul_smul, ← expWeight_add, F.weight_one]
          have : δ - δ' + (δ' - δ) = 0 := by ring
          rw [this, expWeight_zero, one_smul]
        rwa [hfun] at h3
      path_eq := fun s => by
        have hx_lo : withWeightDatum (F.stage s).includeData.1 hδ' (hw s) = (st_lo s).includeData.1 :=
          withWeightDatum_eq_includeData hδ' (hw s) rfl rfl
        let src_c : FloerSourceModel (withWeightDatum (F.stage s).includeData.1 hδ' (hw s))
            (topSl s).sl.W := hx_lo.symm ▸ (topSl s).sl.src
        let tgt_c : FloerTargetModel (withWeightDatum (F.stage s).includeData.1 hδ' (hw s))
            (topSl s).sl.Y := hx_lo.symm ▸ (topSl s).sl.tgt
        have hmod_c : IsFloerLinearizationOn src_c tgt_c (topSl s).sl.op :=
          isFloerLinearizationOn_cast hx_lo.symm (topSl s).sl.models
        have hMs : ∀ v ξ, (F.src s).rel v ξ → src_c.rel ((topSl s).M v) (mulAlong (F.weight s - δ') ξ) :=
          fun v ξ hξ => (src_rel_cast hx_lo.symm HEq.rfl).mpr ((topSl s).M_fwd v ξ hξ)
        have hNs : ∀ v η, tgt_c.rel v η →
            (F.tgt s).rel ((topSl s).N.symm v) (mulForms (δ' - F.weight s) η) :=
          fun v η hη => (topSl s).N_bwd v η ((tgt_rel_cast hx_lo.symm HEq.rfl).mp hη)
        exact (weightShift_conj_eq F tm s hδ' (hw s) src_c tgt_c (topSl s).sl.op hmod_c
          (topSl s).M hMs (topSl s).N hNs).symm }

/-! ### Side-edge conjugation lemma and square orientation assembly -/

private theorem side_edges_conjugate {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ) {m : FloerModelledDatum T p q k δ} {t : FloerTransport m m}
    (F : FloerDataFamily m m t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (tm : TrigMults F) (r : unitInterval) :
    ((t.path 1).val + ((r : ℝ) * (F.weight 1 - δ')) •
        commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path 1).val) =
      conjugated
        (conjugated
          ((t.path 0).val + ((r : ℝ) * (F.weight 0 - δ')) •
            commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path 0).val)
          t.entry.symm t.exit.symm)
        t.entry' t.exit' := by
  let xm := m.stage.includeData.1
  have hxm_hi : withWeightDatum xm xm.raw.small.2.1 le_rfl = xm := withWeightDatum_self xm
  let ms_m : FloerSourceModel (withWeightDatum xm xm.raw.small.2.1 le_rfl) m.W := hxm_hi.symm ▸ m.src
  let mt_m : FloerTargetModel (withWeightDatum xm xm.raw.small.2.1 le_rfl) m.Y := hxm_hi.symm ▸ m.tgt
  let w_r : ℝ := δ - (r : ℝ) * (δ - δ')
  have hwr_pos : 0 < w_r := by dsimp only [w_r]; nlinarith [r.2.1, r.2.2]
  have hwr_le : w_r ≤ δ := by dsimp only [w_r]; nlinarith [r.2.1, r.2.2]
  let sl_r := mkWeightSlice (withWeightDatum xm hwr_pos hwr_le)
  obtain ⟨Mr, hMr_fwd, _⟩ := source_mul_iso_any sl_r.src ms_m
  obtain ⟨Nr, _, hNr_bwd⟩ := target_mul_iso_any sl_r.tgt mt_m
  have hMr : ∀ w ξ, m.src.rel w ξ → sl_r.src.rel (Mr w) (mulAlong (δ - w_r) ξ) := fun w ξ hξ =>
    hMr_fwd w ξ ((src_rel_cast hxm_hi.symm HEq.rfl).mpr hξ)
  have hNr : ∀ v η, sl_r.tgt.rel v η → m.tgt.rel (Nr.symm v) (mulForms (w_r - δ) η) := fun v η hη =>
    (tgt_rel_cast hxm_hi.symm HEq.rfl).mp (hNr_bwd v η hη)
  have h0 := side_operator_eq F tm 0 F.weight_zero F.path_zero F.map_zero t.entry t.exit
    F.entry_rep F.exit_rep r hwr_pos hwr_le rfl sl_r.src sl_r.tgt sl_r.op sl_r.models Mr hMr Nr hNr
  have h1 := side_operator_eq F tm 1 F.weight_one F.path_one F.map_one t.entry' t.exit'
    F.entry_rep' F.exit_rep' r hwr_pos hwr_le rfl sl_r.src sl_r.tgt sl_r.op sl_r.models Mr hMr Nr hNr
  rw [h0, h1]
  refine congrArg (fun D => conjugated D t.entry' t.exit') ?_
  ext w
  change conjugated sl_r.op Mr.symm Nr.symm w =
    t.exit.symm (t.exit (conjugated sl_r.op Mr.symm Nr.symm (t.entry.symm (t.entry w))))
  rw [t.entry.symm_apply_apply, t.exit.symm_apply_apply]

private theorem square_pathTransport_eq (h : PathLifting) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (H : unitInterval × unitInterval → Locus W Y) (hH : Continuous H)
    {a00 a10 a01 a11 : Locus W Y}
    (h00 : H (0, 0) = a00) (h10 : H (1, 0) = a10)
    (h01 : H (0, 1) = a01) (h11 : H (1, 1) = a11)
    (p_bot : Path a00 a10) (p_left : Path a00 a01)
    (p_top : Path a01 a11) (p_right : Path a10 a11)
    (hbot : ∀ s, (p_bot s).val = (H (s, 0)).val)
    (hleft : ∀ r, (p_left r).val = (H (0, r)).val)
    (htop : ∀ s, (p_top s).val = (H (s, 1)).val)
    (hright : ∀ r, (p_right r).val = (H (1, r)).val) :
    pathTransport h p_bot =
      (pathTransport h p_left).trans ((pathTransport h p_top).trans (pathTransport h p_right).symm) := by
  subst h00; subst h10; subst h01; subst h11
  have hb : p_bot =
      { toFun := fun s => H (s, 0)
        continuous_toFun := hH.comp (continuous_id.prod_mk continuous_const)
        source' := rfl
        target' := rfl } := Path.ext (funext fun s => Subtype.ext (hbot s))
  have hl : p_left =
      { toFun := fun r => H (0, r)
        continuous_toFun := hH.comp (continuous_const.prod_mk continuous_id)
        source' := rfl
        target' := rfl } := Path.ext (funext fun r => Subtype.ext (hleft r))
  have ht : p_top =
      { toFun := fun s => H (s, 1)
        continuous_toFun := hH.comp (continuous_id.prod_mk continuous_const)
        source' := rfl
        target' := rfl } := Path.ext (funext fun s => Subtype.ext (htop s))
  have hr : p_right =
      { toFun := fun r => H (1, r)
        continuous_toFun := hH.comp (continuous_const.prod_mk continuous_id)
        source' := rfl
        target' := rfl } := Path.ext (funext fun r => Subtype.ext (hright r))
  rw [hb, hl, ht, hr]
  have hsq := pathTransport_homotopic h (square_homotopic_boundary H hH)
  rw [pathTransport_trans, pathTransport_trans, pathTransport_symm] at hsq
  rw [hsq]
  exact LinearEquiv.ext fun _ => rfl

set_option maxHeartbeats 600000 in
private theorem square_orientation_assembly (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m : FloerModelledDatum T p q k δ} {m' : FloerModelledDatum T p q k δ'}
    (t : FloerTransport m m) (M₀ : m.W ≃L[ℝ] m'.W) (N₀ : m.Y ≃L[ℝ] m'.Y)
    (Q_locus : unitInterval × unitInterval → Locus t.W t.Y) (hQl_cont : Continuous Q_locus)
    (conj_lo : Conjugation m'.op (M₀.symm.trans t.entry) (N₀.symm.trans t.exit))
    (conj'_lo : Conjugation m'.op (M₀.symm.trans t.entry') (N₀.symm.trans t.exit'))
    (p_top : Path (⟨conjugated m'.op (M₀.symm.trans t.entry) (N₀.symm.trans t.exit),
        conj_lo.fredholm⟩ : Locus t.W t.Y)
      (⟨conjugated m'.op (M₀.symm.trans t.entry') (N₀.symm.trans t.exit'),
        conj'_lo.fredholm⟩ : Locus t.W t.Y))
    (hbot : ∀ s : unitInterval, (t.path s).val = (Q_locus (s, 0)).val)
    (htop : ∀ s : unitInterval, (p_top s).val = (Q_locus (s, 1)).val)
    (hQ00 : (Q_locus (0, 0)).val = conjugated m.op t.entry t.exit)
    (hQ10 : (Q_locus (1, 0)).val = conjugated m.op t.entry' t.exit')
    (hQ01 : (Q_locus (0, 1)).val = conjugated m'.op (M₀.symm.trans t.entry) (N₀.symm.trans t.exit))
    (hQ11 : (Q_locus (1, 1)).val = conjugated m'.op (M₀.symm.trans t.entry') (N₀.symm.trans t.exit'))
    (hside_eq : ∀ r : unitInterval,
      (Q_locus (1, r)).val =
        conjugated (conjugated (Q_locus (0, r)).val t.entry.symm t.exit.symm) t.entry' t.exit') :
    ∃ e : m.orientation ≃ₗ[ℤ] m'.orientation,
      t.orientation h =
        e.trans (((conj_lo.orientation m'.op (M₀.symm.trans t.entry) (N₀.symm.trans t.exit) m'.fredholm).trans
          ((pathTransport h p_top).trans
            (conj'_lo.orientation m'.op (M₀.symm.trans t.entry') (N₀.symm.trans t.exit') m'.fredholm).symm)).trans
          e.symm) := by
  let entry_lo := M₀.symm.trans t.entry
  let exit_lo := N₀.symm.trans t.exit
  let entry'_lo := M₀.symm.trans t.entry'
  let exit'_lo := N₀.symm.trans t.exit'
  let cM : Conjugation m'.op M₀.symm N₀.symm := conjOfEquiv m'.op M₀.symm N₀.symm m'.fredholm
  let edge0 : Path (⟨conjugated m.op t.entry t.exit, t.conj.fredholm⟩ : Locus t.W t.Y)
      (⟨conjugated m'.op entry_lo exit_lo, conj_lo.fredholm⟩ : Locus t.W t.Y) :=
    { toFun := fun r => Q_locus (0, r)
      continuous_toFun := hQl_cont.comp (continuous_const.prod_mk continuous_id)
      source' := Subtype.ext hQ00
      target' := Subtype.ext hQ01 }
  let edge1 : Path (⟨conjugated m.op t.entry' t.exit', t.conj'.fredholm⟩ : Locus t.W t.Y)
      (⟨conjugated m'.op entry'_lo exit'_lo, conj'_lo.fredholm⟩ : Locus t.W t.Y) :=
    { toFun := fun r => Q_locus (1, r)
      continuous_toFun := hQl_cont.comp (continuous_const.prod_mk continuous_id)
      source' := Subtype.ext hQ10
      target' := Subtype.ext hQ11 }
  have hpR_src : (conjLocus t.entry.symm t.exit.symm
      ⟨conjugated m.op t.entry t.exit, t.conj.fredholm⟩).val = m.op := by
    change conjugated (conjugated m.op t.entry t.exit) t.entry.symm t.exit.symm = m.op
    ext w
    change t.exit.symm (t.exit (m.op (t.entry.symm (t.entry w)))) = m.op w
    rw [t.entry.symm_apply_apply, t.exit.symm_apply_apply]
  have hpR_tgt : (conjLocus t.entry.symm t.exit.symm
      ⟨conjugated m'.op entry_lo exit_lo, conj_lo.fredholm⟩).val =
      conjugated m'.op M₀.symm N₀.symm := by
    change conjugated (conjugated m'.op entry_lo exit_lo) t.entry.symm t.exit.symm =
      conjugated m'.op M₀.symm N₀.symm
    ext w
    change t.exit.symm (t.exit (N₀.symm (m'.op (M₀ (t.entry.symm (t.entry w)))))) =
      N₀.symm (m'.op (M₀ w))
    rw [t.entry.symm_apply_apply, t.exit.symm_apply_apply]
  let p_R : Path (⟨m.op, m.fredholm⟩ : Locus m.W m.Y)
      (⟨conjugated m'.op M₀.symm N₀.symm, cM.fredholm⟩ : Locus m.W m.Y) :=
    (conjPath t.entry.symm t.exit.symm edge0).cast (Subtype.ext hpR_src.symm) (Subtype.ext hpR_tgt.symm)
  have hedge0 : ∀ r : unitInterval, (edge0 r).val = conjugated (p_R r).val t.entry t.exit := by
    intro r
    change (Q_locus (0, r)).val =
      conjugated (conjugated (Q_locus (0, r)).val t.entry.symm t.exit.symm) t.entry t.exit
    ext w
    change (Q_locus (0, r)).val w = t.exit (t.exit.symm ((Q_locus (0, r)).val (t.entry (t.entry.symm w))))
    rw [t.entry.apply_symm_apply, t.exit.apply_symm_apply]
  have hedge1 : ∀ r : unitInterval, (edge1 r).val = conjugated (p_R r).val t.entry' t.exit' :=
    fun r => hside_eq r
  let e : m.orientation ≃ₗ[ℤ] m'.orientation :=
    (pathTransport h p_R).trans (cM.orientation m'.op M₀.symm N₀.symm m'.fredholm).symm
  have he0 : (t.conj.orientation m.op t.entry t.exit m.fredholm).trans
      ((pathTransport h edge0).trans
        (conj_lo.orientation m'.op entry_lo exit_lo m'.fredholm).symm) = e :=
    edge_orientation_eq h M₀ N₀ cM p_R t.entry t.exit t.conj conj_lo edge0 hedge0
  have he1 : (t.conj'.orientation m.op t.entry' t.exit' m.fredholm).trans
      ((pathTransport h edge1).trans
        (conj'_lo.orientation m'.op entry'_lo exit'_lo m'.fredholm).symm) = e :=
    edge_orientation_eq h M₀ N₀ cM p_R t.entry' t.exit' t.conj' conj'_lo edge1 hedge1
  have hpt_main : pathTransport h t.path =
      (pathTransport h edge0).trans
        ((pathTransport h p_top).trans (pathTransport h edge1).symm) :=
    square_pathTransport_eq h Q_locus hQl_cont
      (Subtype.ext hQ00) (Subtype.ext hQ10) (Subtype.ext hQ01) (Subtype.ext hQ11)
      t.path edge0 p_top edge1 hbot (fun _ => rfl) htop (fun _ => rfl)
  refine ⟨e, ?_⟩
  unfold FloerTransport.orientation
  rw [hpt_main]
  apply LinearEquiv.ext
  intro v
  have hv_e : e v = (conj_lo.orientation m'.op entry_lo exit_lo m'.fredholm).symm
      (pathTransport h edge0 (t.conj.orientation m.op t.entry t.exit m.fredholm v)) :=
    (congrArg (fun f => f v) he0).symm
  have hv_e1 : ∀ w, e.symm w =
      (t.conj'.orientation m.op t.entry' t.exit' m.fredholm).symm
        ((pathTransport h edge1).symm
          (conj'_lo.orientation m'.op entry'_lo exit'_lo m'.fredholm w)) := by
    intro w
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, ← he1]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.trans_apply]
  rw [hv_e1, LinearEquiv.apply_symm_apply, hv_e, LinearEquiv.apply_symm_apply]

/-! ### Main theorem -/

set_option maxHeartbeats 600000 in
/-- Target theorem for `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_WEIGHT`:
under `FloerSameStageTransportEq`, lowering a varying-weight self-transport loop to a
constant-weight-`δ'` loop over the same `(path, map)` preserves orientation up to conjugation. -/
theorem proved :
    (∀ h : FamilyDet.PathLifting, FloerSameStageTransportEq h) →
    ∀ h : FamilyDet.PathLifting, FloerWeightLowerLoopEq h := by
  intro hsame h T p q k δ δ' hδ' hle m m' hmp hmm t t' F F' hw hw' hstage
  let tm := mkTrigMults F
  let K : unitInterval → (t.W →L[ℝ] t.Y) :=
    fun s => commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val
  have hK_cont : Continuous K :=
    continuous_commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (continuous_subtype_val.comp t.path.continuous)
  let Q : unitInterval × unitInterval → (t.W →L[ℝ] t.Y) :=
    fun z => (t.path z.1).val + ((z.2 : ℝ) * (F.weight z.1 - δ')) • K z.1
  have hQ_cont : Continuous Q :=
    ((continuous_subtype_val.comp t.path.continuous).comp continuous_fst).add
      (((continuous_subtype_val.comp continuous_snd).mul
        ((F.continuous_weight.comp continuous_fst).sub continuous_const)).smul
        (hK_cont.comp continuous_fst))
  let Q_locus : unitInterval × unitInterval → Locus t.W t.Y :=
    fun z => ⟨Q z, weightSquare_fredholm hδ' F hw tm z⟩
  have hQl_cont : Continuous Q_locus := hQ_cont.subtype_mk _
  let xm := m.stage.includeData.1
  have hxm_lo : withWeightDatum xm hδ' hle = m'.stage.includeData.1 :=
    withWeightDatum_eq_includeData hδ' hle hmp hmm
  have hxm_hi : withWeightDatum xm xm.raw.small.2.1 le_rfl = xm := withWeightDatum_self xm
  let ms_m' : FloerSourceModel (withWeightDatum xm hδ' hle) m'.W := hxm_lo.symm ▸ m'.src
  let mt_m' : FloerTargetModel (withWeightDatum xm hδ' hle) m'.Y := hxm_lo.symm ▸ m'.tgt
  let ms_m : FloerSourceModel (withWeightDatum xm xm.raw.small.2.1 le_rfl) m.W := hxm_hi.symm ▸ m.src
  let mt_m : FloerTargetModel (withWeightDatum xm xm.raw.small.2.1 le_rfl) m.Y := hxm_hi.symm ▸ m.tgt
  obtain ⟨M₀, hM₀_fwd_raw, hM₀_bwd_raw⟩ := source_mul_iso_any ms_m' ms_m
  obtain ⟨N₀, _, hN₀_bwd_raw⟩ := target_mul_iso_any mt_m' mt_m
  have hM₀_fwd : ∀ w ξ, m.src.rel w ξ → ms_m'.rel (M₀ w) (mulAlong (δ - δ') ξ) := fun w ξ hξ =>
    hM₀_fwd_raw w ξ ((src_rel_cast hxm_hi.symm HEq.rfl).mpr hξ)
  have hM₀_bwd : ∀ v ξ, m'.src.rel v ξ → m.src.rel (M₀.symm v) (mulAlong (δ' - δ) ξ) := fun v ξ hξ =>
    (src_rel_cast hxm_hi.symm HEq.rfl).mp
      (hM₀_bwd_raw v ξ ((src_rel_cast hxm_lo.symm HEq.rfl).mpr hξ))
  have hN₀_bwd_cast : ∀ v η, mt_m'.rel v η → m.tgt.rel (N₀.symm v) (mulForms (δ' - δ) η) :=
    fun v η hη => (tgt_rel_cast hxm_hi.symm HEq.rfl).mp (hN₀_bwd_raw v η hη)
  have hN₀_bwd : ∀ v η, m'.tgt.rel v η → m.tgt.rel (N₀.symm v) (mulForms (δ' - δ) η) := fun v η hη =>
    hN₀_bwd_cast v η ((tgt_rel_cast hxm_lo.symm HEq.rfl).mpr hη)
  let entry_lo : m'.W ≃L[ℝ] t.W := M₀.symm.trans t.entry
  let exit_lo : m'.Y ≃L[ℝ] t.Y := N₀.symm.trans t.exit
  let entry'_lo : m'.W ≃L[ℝ] t.W := M₀.symm.trans t.entry'
  let exit'_lo : m'.Y ≃L[ℝ] t.Y := N₀.symm.trans t.exit'
  let conj_lo := conjOfEquiv m'.op entry_lo exit_lo m'.fredholm
  let conj'_lo := conjOfEquiv m'.op entry'_lo exit'_lo m'.fredholm
  have hQ00 : Q (0, 0) = conjugated m.op t.entry t.exit := by
    change (t.path 0).val + (((0 : unitInterval) : ℝ) * (F.weight 0 - δ')) • K 0 = _
    simp only [Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
    exact congrArg Subtype.val t.path.source
  have hQ10 : Q (1, 0) = conjugated m.op t.entry' t.exit' := by
    change (t.path 1).val + (((0 : unitInterval) : ℝ) * (F.weight 1 - δ')) • K 1 = _
    simp only [Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
    exact congrArg Subtype.val t.path.target
  have hmod_m' : IsFloerLinearizationOn ms_m' mt_m' m'.op :=
    isFloerLinearizationOn_cast hxm_lo.symm m'.models
  have h1_eq : δ' = δ - ((1 : unitInterval) : ℝ) * (δ - δ') := by
    simp only [Set.Icc.coe_one, one_mul]; ring
  have hQ01 : Q (0, 1) = conjugated m'.op entry_lo exit_lo := by
    have h1 := side_operator_eq F tm 0 F.weight_zero F.path_zero F.map_zero t.entry t.exit
      F.entry_rep F.exit_rep 1 hδ' hle h1_eq ms_m' mt_m' m'.op hmod_m' M₀ hM₀_fwd N₀ hN₀_bwd_cast
    rw [conjugated_trans] at h1
    exact h1
  have hQ11 : Q (1, 1) = conjugated m'.op entry'_lo exit'_lo := by
    have h1 := side_operator_eq F tm 1 F.weight_one F.path_one F.map_one t.entry' t.exit'
      F.entry_rep' F.exit_rep' 1 hδ' hle h1_eq ms_m' mt_m' m'.op hmod_m' M₀ hM₀_fwd N₀ hN₀_bwd_cast
    rw [conjugated_trans] at h1
    exact h1
  let p_top_raw : Path (⟨conjugated m'.op entry_lo exit_lo, conj_lo.fredholm⟩ : Locus t.W t.Y)
      (⟨conjugated m'.op entry'_lo exit'_lo, conj'_lo.fredholm⟩ : Locus t.W t.Y) :=
    { toFun := fun s => Q_locus (s, 1)
      continuous_toFun := hQl_cont.comp (continuous_id.prod_mk continuous_const)
      source' := Subtype.ext hQ01
      target' := Subtype.ext hQ11 }
  have htop_val : (fun s => (p_top_raw s).val) =
      fun s => (t.path s).val + (F.weight s - δ') • K s := by
    funext s
    change (t.path s).val + (((1 : unitInterval) : ℝ) * (F.weight s - δ')) • K s = _
    simp only [Set.Icc.coe_one, one_mul]
  let F_lo_raw := buildTopFamily hδ' hmp hmm F F' hw hw' hstage tm M₀ N₀ hM₀_bwd hN₀_bwd
  let F_lo : FloerDataFamily m' m' t.W t.Y entry_lo exit_lo entry'_lo exit'_lo
      (fun s => (p_top_raw s).val) := htop_val.symm ▸ F_lo_raw
  let t_lo : FloerTransport m' m' :=
    { W := t.W
      Y := t.Y
      entry := entry_lo
      exit := exit_lo
      entry' := entry'_lo
      exit' := exit'_lo
      conj := conj_lo
      conj' := conj'_lo
      path := p_top_raw
      geometric := ⟨F_lo⟩ }
  have hF_lo_w : ∀ s, F_lo.weight s = δ' := fun s =>
    dataFamily_weight_cast htop_val.symm F_lo_raw s
  have hF_lo_st : ∀ s, (F_lo.stage s).path = (F'.stage s).path ∧ (F_lo.stage s).map = (F'.stage s).map := by
    intro s
    have hst := dataFamily_stage_cast htop_val.symm F_lo_raw s
    rw [hst.1, hst.2]
    exact hstage s
  have htlo_eq : t_lo.orientation h = t'.orientation h :=
    hsame h T p q k δ' m' m' t_lo t' F_lo F' hF_lo_w hw' hF_lo_st
  have hbot : ∀ s : unitInterval, (t.path s).val = (Q_locus (s, 0)).val := fun s => by
    change (t.path s).val = (t.path s).val + (((0 : unitInterval) : ℝ) * (F.weight s - δ')) • K s
    simp only [Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
  obtain ⟨e, he⟩ := square_orientation_assembly h t M₀ N₀ Q_locus hQl_cont conj_lo conj'_lo
    p_top_raw hbot (fun _ => rfl) hQ00 hQ10 hQ01 hQ11
    (fun r => side_edges_conjugate hδ' hle F tm r)
  exact ⟨e, he.trans (by rw [← htlo_eq]; rfl)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
end
