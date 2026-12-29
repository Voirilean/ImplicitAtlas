import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Point
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.TrigMul

/-! The weight commutator argument of UnitaryReplacement.WeightLower.Basic,
adapted to paths with distinct endpoints. No orientation transport is needed. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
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

attribute [local instance] WeightSlice.normedW WeightSlice.spaceW WeightSlice.completeW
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
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) where
  M0W : t.W →L[ℝ] t.W
  M1W : t.W →L[ℝ] t.W
  M0Y : t.Y →L[ℝ] t.Y
  M1Y : t.Y →L[ℝ] t.Y
  hM0W : ∀ w ξ, (F.src 0).rel (F.Φ 0 w) ξ → (F.src 0).rel (F.Φ 0 (M0W w)) (mulTrigAlong 0 ξ)
  hM1W : ∀ w ξ, (F.src 0).rel (F.Φ 0 w) ξ → (F.src 0).rel (F.Φ 0 (M1W w)) (mulTrigAlong 1 ξ)
  hM0Y : ∀ u η, (F.tgt 0).rel (F.Ψ 0 u) η → (F.tgt 0).rel (F.Ψ 0 (M0Y u)) (mulTrigForms 0 η)
  hM1Y : ∀ u η, (F.tgt 0).rel (F.Ψ 0 u) η → (F.tgt 0).rel (F.Ψ 0 (M1Y u)) (mulTrigForms 1 η)

private noncomputable def mkTrigMults {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) :
    TrigMults F := by
  haveI : CompleteSpace (F.Ws 0) := (datum t F 0).completeW
  haveI : CompleteSpace (F.Ys 0) := (datum t F 0).completeY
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
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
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

/-! ### Top-edge constant-weight `FloerDataFamily` construction -/

private structure TopSlice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hw : ∀ s, δ' ≤ F.weight s) (s : unitInterval) where
  sl : WeightSlice (shrinkStage hδ' (hw s) (F.stage s)).includeData.1
  M : F.Ws s ≃L[ℝ] sl.W
  N : F.Ys s ≃L[ℝ] sl.Y
  M_fwd : ∀ v ξ, (F.src s).rel v ξ → sl.src.rel (M v) (mulAlong (F.weight s - δ') ξ)
  M_bwd : ∀ v ξ, sl.src.rel v ξ → (F.src s).rel (M.symm v) (mulAlong (δ' - F.weight s) ξ)
  N_fwd : ∀ v η, (F.tgt s).rel v η → sl.tgt.rel (N v) (mulForms (F.weight s - δ') η)
  N_bwd : ∀ v η, sl.tgt.rel v η → (F.tgt s).rel (N.symm v) (mulForms (δ' - F.weight s) η)

private noncomputable def mkTopSlice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hw : ∀ s, δ' ≤ F.weight s) (s : unitInterval) :
    TopSlice F hδ' hw s := by
  haveI : CompleteSpace (F.Ws s) := (datum t F s).completeW
  haveI : CompleteSpace (F.Ys s) := (datum t F s).completeY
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


theorem lower_transport {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hmin : δ' ≤ F.minWeight) :
    ∃ (a b : FloerModelledDatum T p q k δ') (t' : FloerTransport a b)
      (G : FloerDataFamily a b t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1))
      (e : t.Y ≃L[ℝ] t'.Y),
      (∀ s, G.weight s = δ') ∧ G.minWeight = δ' ∧
      (∀ s, (G.stage s).path = (F.stage s).path) ∧
      (∀ s, (G.stage s).map = (F.stage s).map) ∧
      (∀ s v η, (F.tgt s).rel (F.Ψ s v) η →
        (G.tgt s).rel (G.Ψ s (e v)) (mulForms (F.weight s - δ') η)) := by
  have hw : ∀ s, δ' ≤ F.weight s := fun s => hmin.trans (F.minWeight_le s)
  let tm := mkTrigMults F
  let P : unitInterval → (t.W →L[ℝ] t.Y) := fun s =>
    (t.path s).val + (F.weight s - δ') •
      commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val
  have hP : Continuous P :=
    (continuous_subtype_val.comp t.path.continuous).add
      ((F.continuous_weight.sub continuous_const).smul
        (continuous_commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (continuous_subtype_val.comp t.path.continuous)))
  let topSl : ∀ s : unitInterval, TopSlice F hδ' hw s := fun s => mkTopSlice F hδ' hw s
  let st_lo : unitInterval → FloerStage T p q k δ' F.R := fun s => shrinkStage hδ' (hw s) (F.stage s)
  have hcont_exp : Continuous (fun z : unitInterval × PlaneCoord => expWeight (F.weight z.1 - δ) z.2) := by
    unfold expWeight
    exact Real.continuous_exp.comp
      (((F.continuous_weight.comp continuous_fst).sub continuous_const).mul
        (contDiff_absSmooth.continuous.comp
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)))

  let D : unitInterval → FloerModelledDatum T p q k δ' := fun s =>
    { R := F.R
      stage := st_lo s
      W := (topSl s).sl.W
      Y := (topSl s).sl.Y
      completeW := (topSl s).sl.completeW
      completeY := (topSl s).sl.completeY
      src := (topSl s).sl.src
      tgt := (topSl s).sl.tgt
      op := (topSl s).sl.op
      models := (topSl s).sl.models
      fredholm := (topSl s).sl.fred }
  let A : ∀ s, t.W ≃L[ℝ] (D s).W := fun s => (F.Φ s).trans (topSl s).M
  let B : ∀ s, t.Y ≃L[ℝ] (D s).Y := fun s => (F.Ψ s).trans (topSl s).N
  have hop : ∀ s, P s = conjugated (D s).op (A s).symm (B s).symm := by
    intro s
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
      (topSl s).M hMs (topSl s).N hNs).symm

  let C := fun s => conjOfEquiv (D s).op (A s).symm (B s).symm (D s).fredholm
  have hfr (s : unitInterval) : fredholmCondition (P s) := by
    rw [hop]; exact (C s).fredholm
  let path : Path (⟨_, (C 0).fredholm⟩ : Locus t.W t.Y) (⟨_, (C 1).fredholm⟩ : Locus t.W t.Y) :=
    { toFun := fun s => ⟨P s,hfr s⟩
      continuous_toFun := hP.subtype_mk _
      source' := Subtype.ext (hop 0)
      target' := Subtype.ext (hop 1) }
  let G : FloerDataFamily (D 0) (D 1) t.W t.Y (A 0).symm (B 0).symm (A 1).symm (B 1).symm P :=
    { weight := fun _ => δ'
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := F.R
      stage := st_lo
      path_zero := rfl
      map_zero := rfl
      path_one := rfl
      map_one := rfl
      minWeight := δ'
      minWeight_pos := hδ'
      minWeight_le := fun _ => le_rfl
      continuous_data := continuous_data_of_le_weight hmin _ F.continuous_data
        (fun s => (F.stage s).path.shrink (F.stage s).small F.minWeight_pos (F.minWeight_le s))
        (fun s => weighted_shrink (F.stage s).weighted (F.minWeight_le s))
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
      entry_rep := fun w ξ hξ => by change (D 0).src.rel (A 0 ((A 0).symm w)) ξ; simpa using hξ
      exit_rep := fun w η hη => by change (D 0).tgt.rel (B 0 ((B 0).symm w)) η; simpa using hη
      entry_rep' := fun w ξ hξ => by change (D 1).src.rel (A 1 ((A 1).symm w)) ξ; simpa using hξ
      exit_rep' := fun w η hη => by change (D 1).tgt.rel (B 1 ((B 1).symm w)) η; simpa using hη
      path_eq := hop }
  let t' : FloerTransport (D 0) (D 1) :=
    { W := t.W
      Y := t.Y
      entry := (A 0).symm
      exit := (B 0).symm
      entry' := (A 1).symm
      exit' := (B 1).symm
      conj := C 0
      conj' := C 1
      path := path
      geometric := ⟨G⟩ }
  exact ⟨_, _, t', G, ContinuousLinearEquiv.refl ℝ t.Y, fun _ => rfl, rfl,
    fun _ => rfl, fun _ => rfl, fun s v η h => (topSl s).N_fwd _ _ h⟩
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
