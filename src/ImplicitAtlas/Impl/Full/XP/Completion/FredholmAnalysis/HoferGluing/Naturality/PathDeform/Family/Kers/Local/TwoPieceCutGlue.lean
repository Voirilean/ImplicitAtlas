import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TwoPieceOps

/-!
# Two-piece cut, glue, projection `PZ`, and glued stabilization `L₃`

Modular first half of the two-piece Neumann construction for fixed-map paths `(γ₁, γ₂)` with
basepoint adapted pieces `(P₁, P₂)` and any neck length `L ≥ 2 * R₀ + 12`:
1. `L`-uniform constants `C_PZ k δ` and `C_comm_base k δ` (depending only on `(k, δ)`).
2. `twoPiece_agrees_piece1` / `twoPiece_agrees_piece2`: agreement of `gluedStage` with `(γ₁, γ₂)`
   shifted by `±L`.
3. `TwoPieceGluedData`: bundled fixed-map two-piece operator data at neck length `L`.
4. `exists_twoPiece_cutY`, `exists_twoPiece_glueY_W`, `exists_twoPiece_PZ`, `exists_twoPiece_L3`,
   and `exists_twoPiece_cutGlueOps`: constructs `CutY`, `GlueY`, `GlueW₁`, `GlueW₂`, `PZ`
   (`‖PZ‖ ≤ C_PZ k δ`, `PZ = CutY ∘ GlueY`, `GlueY ∘ CutY = id`), and `L₃`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (alongSet_change four_le_order four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip measurableSet_fundStrip)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq targetModel_rel_ae_eq targetModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
  (absSmooth)
open scoped Manifold ContDiff ENNReal

section Constants

/-- Uniform derivative bound for both `stepUp a` and `stepDown a` up to order `k - 1`. -/
def twoPieceStepBound (k : ℕ) : ℝ :=
  max (Classical.choose (exists_stepUp_deriv_bound (k - 1)))
      (Classical.choose (exists_stepDown_deriv_bound (k - 1)))

theorem twoPieceStepBound_nonneg (k : ℕ) : 0 ≤ twoPieceStepBound k :=
  le_trans (Classical.choose_spec (exists_stepUp_deriv_bound (k - 1))).1 (le_max_left _ _)

theorem stepUp_iteratedDeriv_le_twoPieceStepBound (k : ℕ) (a : ℝ) {r : ℕ} (hr : r ≤ k - 1) (s : ℝ) :
    |iteratedDeriv r (stepUp a) s| ≤ twoPieceStepBound k :=
  ((Classical.choose_spec (exists_stepUp_deriv_bound (k - 1))).2 a r hr s).trans (le_max_left _ _)

theorem stepDown_iteratedDeriv_le_twoPieceStepBound (k : ℕ) (a : ℝ) {r : ℕ} (hr : r ≤ k - 1) (s : ℝ) :
    |iteratedDeriv r (stepDown a) s| ≤ twoPieceStepBound k :=
  ((Classical.choose_spec (exists_stepDown_deriv_bound (k - 1))).2 a r hr s).trans (le_max_right _ _)

/-- `L`-uniform upper bound for `‖PZ‖` depending only on `(k, δ)`. -/
def C_PZ (k : ℕ) (δ : ℝ) : ℝ :=
  1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) * (1 + Real.exp δ)

theorem C_PZ_pos (k : ℕ) (δ : ℝ) : 0 < C_PZ k δ := by
  unfold C_PZ
  have hB := twoPieceStepBound_nonneg k
  have hE := Real.exp_pos δ
  have h1 : 0 ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) * (1 + Real.exp δ) :=
    by positivity
  linarith

/-- Uniform derivative bound for `deriv (stepUp a)` up to order `k - 1`. -/
def twoPieceDerivBound (k : ℕ) : ℝ :=
  Classical.choose (exists_stepUp_deriv_bound (k + 1))

theorem twoPieceDerivBound_nonneg (k : ℕ) : 0 ≤ twoPieceDerivBound k :=
  (Classical.choose_spec (exists_stepUp_deriv_bound (k + 1))).1

theorem deriv_stepUp_iteratedDeriv_le (k : ℕ) (a : ℝ) {r : ℕ} (hr : r ≤ k - 1) (s : ℝ) :
    |iteratedDeriv r (deriv (stepUp a)) s| ≤ twoPieceDerivBound k := by
  have h : iteratedDeriv r (deriv (stepUp a)) s = iteratedDeriv (r + 1) (stepUp a) s :=
    (congrFun iteratedDeriv_succ' s).symm
  rw [h]
  exact (Classical.choose_spec (exists_stepUp_deriv_bound (k + 1))).2 a (r + 1) (by omega) s

/-- `L`-uniform base constant for the commutator cross-terms `‖E_comm‖ ≤ C_comm_base * ... * exp (-δ * L)`. -/
def C_comm_base (k : ℕ) (δ : ℝ) : ℝ :=
  (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceDerivBound k) * Real.exp (2 * δ)

theorem C_comm_base_nonneg (k : ℕ) (δ : ℝ) : 0 ≤ C_comm_base k δ := by
  unfold C_comm_base
  have hB := twoPieceDerivBound_nonneg k
  positivity

end Constants

section Helpers

def mkLinearFromRep'
    {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F₁ F₂ : Type} [AddCommGroup F₁] [Module ℝ F₁] [AddCommGroup F₂] [Module ℝ F₂]
    {carr₁ : Set F₁} {norm₁ : F₁ → ℝ} {rel₁ : E₁ → F₁ → Prop}
    {carr₂ : Set F₂} {norm₂ : F₂ → ℝ} {rel₂ : E₂ → F₂ → Prop}
    (hR₁ : IsClassRealization E₁ rel₁ carr₁ norm₁)
    (hR₂ : IsClassRealization E₂ rel₂ carr₂ norm₂)
    (opRep : F₁ → F₂)
    (hadd : ∀ f g, opRep (f + g) = opRep f + opRep g)
    (hsmul : ∀ (r : ℝ) f, opRep (r • f) = r • opRep f)
    (hmem : ∀ f ∈ carr₁, opRep f ∈ carr₂)
    (hae : ∀ (v : E₁) (f g : F₁) (u : E₂),
      rel₁ v f → rel₁ v g → rel₂ u (opRep f) → opRep g ∈ carr₂ → rel₂ u (opRep g)) :
    {T : E₁ →ₗ[ℝ] E₂ // ∀ v f, rel₁ v f → rel₂ (T v) (opRep f)} := by
  have hex : ∀ v : E₁, ∃ u : E₂, ∀ f, rel₁ v f → rel₂ u (opRep f) := fun v => by
    obtain ⟨f₀, hf₀⟩ := hR₁.exists_rep v
    obtain ⟨u, hu⟩ := hR₂.surj (opRep f₀) (hmem f₀ (hR₁.rep_mem v f₀ hf₀))
    exact ⟨u, fun f hf => hae v f₀ f u hf₀ hf hu (hmem f (hR₁.rep_mem v f hf))⟩
  let toFun : E₁ → E₂ := fun v => Classical.choose (hex v)
  have hrel : ∀ v f, rel₁ v f → rel₂ (toFun v) (opRep f) :=
    fun v f hf => Classical.choose_spec (hex v) f hf
  refine ⟨{ toFun := toFun
            map_add' := fun v₁ v₂ => by
              obtain ⟨f₁, hf₁⟩ := hR₁.exists_rep v₁
              obtain ⟨f₂, hf₂⟩ := hR₁.exists_rep v₂
              have hsum := hrel (v₁ + v₂) (f₁ + f₂) (hR₁.rel_add v₁ v₂ f₁ f₂ hf₁ hf₂)
              rw [hadd] at hsum
              exact hR₂.unique _ _ (opRep f₁ + opRep f₂) hsum
                (hR₂.rel_add _ _ _ _ (hrel v₁ f₁ hf₁) (hrel v₂ f₂ hf₂))
            map_smul' := fun r v => by
              obtain ⟨f, hf⟩ := hR₁.exists_rep v
              have hsm := hrel (r • v) (r • f) (hR₁.rel_smul r v f hf)
              rw [hsmul] at hsm
              exact hR₂.unique _ _ (r • opRep f) hsm (hR₂.rel_smul r _ _ (hrel v f hf)) }, hrel⟩

theorem iteratedDeriv_comp_const_sub (f : ℝ → ℝ) (c : ℝ) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun t => f (c - t)) s = (-1 : ℝ) ^ r * iteratedDeriv r f (c - s) := by
  have heq : (fun t => f (c - t)) = fun t => (fun u => f (-u)) (t - c) := by
    funext t; simp [neg_sub]
  rw [heq, iteratedDeriv_comp_sub_const (fun u => f (-u)) c r s,
    Associativity.TripleLinear.iteratedDeriv_comp_neg f r (s - c)]
  simp [neg_sub]

end Helpers

section TwoPieceAgreement

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

/-- Agreement of the glued stage `(γ₃ τ)` with `(γ₁ τ)` shifted by `+L` on `s ≥ -L + R₀ + 1`,
assuming `IsSmoothEndConstantAt` for `m₁₀, m₂₀` and `d₀.IsPregluing A_q L`. -/
theorem twoPiece_agrees_piece1
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path)
    (hmap₁ : ∀ τ, (γ₁ τ).map = (γ₁ 0).map)
    (hmap₂ : ∀ τ, (γ₂ τ).map = (γ₂ 0).map)
    {R₀ : ℕ} (hR₁ : R₁ ≤ R₀) (hR₂ : R₂ ≤ R₀)
    {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (hp₁ : m₁₀.stage.path = (γ₁ 0).path) (hm₁ : m₁₀.stage.map = (γ₁ 0).map)
    (hp₂ : m₂₀.stage.path = (γ₂ 0).path) (hm₂ : m₂₀.stage.map = (γ₂ 0).map)
    (hSm₁ : IsSmoothEndConstantAt m₁₀ R₀) (hSm₂ : IsSmoothEndConstantAt m₂₀ R₀)
    {A_q : FloerTube q} {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    (τ : unitInterval) (s : ℝ) (hs : -L + (R₀ : ℝ) + 1 ≤ s) :
    let hL₁ : (R₁ : ℝ) + 1 ≤ L := by
      have : (R₁ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₁
      linarith [Nat.cast_nonneg (α := ℝ) R₀]
    let hL₂ : (R₂ : ℝ) + 1 ≤ L := by
      have : (R₂ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₂
      linarith [Nat.cast_nonneg (α := ℝ) R₀]
    let s₃ := gluedStage (γ₁ τ) (γ₂ τ) (hm τ) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted
    s₃.path.H s = (γ₁ τ).path.H (s - L) ∧
    s₃.path.J s = (γ₁ τ).path.J (s - L) ∧
    ∀ t : FloerTime, s₃.map.u (t, s) = (γ₁ τ).map.u (t, s - L) := by
  intro hL₁ hL₂ s₃
  have hR₁' : (R₁ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₁
  have hR₂' : (R₂ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₂
  have hHJ : s₃.path.H s = (γ₁ τ).path.H (s - L) ∧ s₃.path.J s = (γ₁ τ).path.J (s - L) := by
    by_cases hs0 : 0 ≤ s
    · exact ⟨by change gluedStageH (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageH; rw [if_pos hs0],
             by change gluedStageJ (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageJ; rw [if_pos hs0]⟩
    · push_neg at hs0
      have hsL_le : s - L ≤ -(R₁ : ℝ) := by linarith
      have hsL_ge : (R₂ : ℝ) ≤ s + L := by linarith
      have h1 := (γ₁ τ).left (s - L) hsL_le
      have h2 := (γ₂ τ).right (s + L) hsL_ge
      have hn : ¬ (0 ≤ s) := not_le.mpr hs0
      have hmp : (γ₂ τ).path.plus = (γ₁ τ).path.minus := (hm τ).symm
      exact ⟨by change gluedStageH (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageH; rw [if_neg hn, h2.1, h1.1],
             by change gluedStageJ (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageJ; rw [if_neg hn, h2.2, h1.2, hmp]⟩
  refine ⟨hHJ.1, hHJ.2, fun t => ?_⟩
  rw [hmap₁ τ, ← hm₁]
  change d₀.glued.stage.map.u (t, s) = m₁₀.stage.map.u (t, s - L)
  by_cases hs1 : 1 ≤ s
  · exact hd₀.2.2.2.2.2.1 t s hs1
  · push_neg at hs1
    let t₀ : ℝ := Quotient.out t
    have ht₀ : (t₀ : FloerTime) = t := Quotient.out_eq t
    have hm1_q : m₁₀.stage.map.u (t, s - L) = q.loop t := by
      have hy : (R₀ : ℝ) ≤ |(!₂[t₀, s - L] : PlaneCoord) 1| := by
        have h1 : (!₂[t₀, s - L] : PlaneCoord) 1 = s - L := rfl
        rw [h1, abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith
      have h := hSm₁.2 !₂[t₀, s - L] hy
      have h1 : (!₂[t₀, s - L] : PlaneCoord) 1 = s - L := rfl
      have h0 : ((!₂[t₀, s - L] : PlaneCoord) 0 : FloerTime) = t := ht₀
      have hneg : ¬ (0 ≤ s - L) := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
      simp only [FloerCylinderMap.outward, reflectAt, ↓reduceIte, h1, h0, hneg] at h
      exact h
    have hm2_q : m₂₀.stage.map.u (t, s + L) = q.loop t := by
      have hy : (R₀ : ℝ) ≤ |(!₂[t₀, s + L] : PlaneCoord) 1| := by
        have h1 : (!₂[t₀, s + L] : PlaneCoord) 1 = s + L := rfl
        rw [h1, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith
      have h := hSm₂.2 !₂[t₀, s + L] hy
      have h1 : (!₂[t₀, s + L] : PlaneCoord) 1 = s + L := rfl
      have h0 : ((!₂[t₀, s + L] : PlaneCoord) 0 : FloerTime) = t := ht₀
      have hpos : 0 ≤ s + L := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
      simp only [FloerCylinderMap.outward, reflectAt, ↓reduceIte, h1, h0, hpos] at h
      exact h
    by_cases hs_neg1 : s ≤ -1
    · rw [hd₀.2.2.2.2.2.2.1 t s hs_neg1, hm2_q, hm1_q]
    · push_neg at hs_neg1
      have habs : |s| ≤ 1 := abs_le.mpr ⟨hs_neg1.le, hs1.le⟩
      have hmid := (hd₀.2.2.2.2.2.2.2 t s habs).2.2
      rw [hmid, hm1_q, hm2_q]
      have hlog0 : A_q.log t (q.loop t) = 0 := by
        have := (A_q.log_exp t 0 (A_q.zero t)).2
        rwa [A_q.center] at this
      rw [hlog0, smul_zero, smul_zero, add_zero, A_q.center]

/-- Agreement of the glued stage `(γ₃ τ)` with `(γ₂ τ)` shifted by `-L` on `s ≤ L - R₀ - 1`. -/
theorem twoPiece_agrees_piece2
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path)
    (hmap₁ : ∀ τ, (γ₁ τ).map = (γ₁ 0).map)
    (hmap₂ : ∀ τ, (γ₂ τ).map = (γ₂ 0).map)
    {R₀ : ℕ} (hR₁ : R₁ ≤ R₀) (hR₂ : R₂ ≤ R₀)
    {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (hp₁ : m₁₀.stage.path = (γ₁ 0).path) (hm₁ : m₁₀.stage.map = (γ₁ 0).map)
    (hp₂ : m₂₀.stage.path = (γ₂ 0).path) (hm₂ : m₂₀.stage.map = (γ₂ 0).map)
    (hSm₁ : IsSmoothEndConstantAt m₁₀ R₀) (hSm₂ : IsSmoothEndConstantAt m₂₀ R₀)
    {A_q : FloerTube q} {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    (τ : unitInterval) (s : ℝ) (hs : s ≤ L - (R₀ : ℝ) - 1) :
    let hL₁ : (R₁ : ℝ) + 1 ≤ L := by
      have : (R₁ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₁
      linarith [Nat.cast_nonneg (α := ℝ) R₀]
    let hL₂ : (R₂ : ℝ) + 1 ≤ L := by
      have : (R₂ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₂
      linarith [Nat.cast_nonneg (α := ℝ) R₀]
    let s₃ := gluedStage (γ₁ τ) (γ₂ τ) (hm τ) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted
    s₃.path.H s = (γ₂ τ).path.H (s + L) ∧
    s₃.path.J s = (γ₂ τ).path.J (s + L) ∧
    ∀ t : FloerTime, s₃.map.u (t, s) = (γ₂ τ).map.u (t, s + L) := by
  intro hL₁ hL₂ s₃
  have hR₁' : (R₁ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₁
  have hR₂' : (R₂ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₂
  have hHJ : s₃.path.H s = (γ₂ τ).path.H (s + L) ∧ s₃.path.J s = (γ₂ τ).path.J (s + L) := by
    by_cases hs0 : s < 0
    · have hn : ¬ (0 ≤ s) := not_le.mpr hs0
      exact ⟨by change gluedStageH (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageH; rw [if_neg hn],
             by change gluedStageJ (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageJ; rw [if_neg hn]⟩
    · push_neg at hs0
      have hsL_le : s - L ≤ -(R₁ : ℝ) := by linarith
      have hsL_ge : (R₂ : ℝ) ≤ s + L := by linarith
      have h1 := (γ₁ τ).left (s - L) hsL_le
      have h2 := (γ₂ τ).right (s + L) hsL_ge
      have hmp : (γ₁ τ).path.minus = (γ₂ τ).path.plus := hm τ
      exact ⟨by change gluedStageH (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageH; rw [if_pos hs0, h1.1, h2.1],
             by change gluedStageJ (γ₁ τ) (γ₂ τ) L s = _; unfold gluedStageJ; rw [if_pos hs0, h1.2, h2.2, hmp]⟩
  refine ⟨hHJ.1, hHJ.2, fun t => ?_⟩
  rw [hmap₂ τ, ← hm₂]
  change d₀.glued.stage.map.u (t, s) = m₂₀.stage.map.u (t, s + L)
  by_cases hs_neg1 : s ≤ -1
  · exact hd₀.2.2.2.2.2.2.1 t s hs_neg1
  · push_neg at hs_neg1
    let t₀ : ℝ := Quotient.out t
    have ht₀ : (t₀ : FloerTime) = t := Quotient.out_eq t
    have hm1_q : m₁₀.stage.map.u (t, s - L) = q.loop t := by
      have hy : (R₀ : ℝ) ≤ |(!₂[t₀, s - L] : PlaneCoord) 1| := by
        have h1 : (!₂[t₀, s - L] : PlaneCoord) 1 = s - L := rfl
        rw [h1, abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith
      have h := hSm₁.2 !₂[t₀, s - L] hy
      have h1 : (!₂[t₀, s - L] : PlaneCoord) 1 = s - L := rfl
      have h0 : ((!₂[t₀, s - L] : PlaneCoord) 0 : FloerTime) = t := ht₀
      have hneg : ¬ (0 ≤ s - L) := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
      simp only [FloerCylinderMap.outward, reflectAt, ↓reduceIte, h1, h0, hneg] at h
      exact h
    have hm2_q : m₂₀.stage.map.u (t, s + L) = q.loop t := by
      have hy : (R₀ : ℝ) ≤ |(!₂[t₀, s + L] : PlaneCoord) 1| := by
        have h1 : (!₂[t₀, s + L] : PlaneCoord) 1 = s + L := rfl
        rw [h1, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) R₀])]; linarith
      have h := hSm₂.2 !₂[t₀, s + L] hy
      have h1 : (!₂[t₀, s + L] : PlaneCoord) 1 = s + L := rfl
      have h0 : ((!₂[t₀, s + L] : PlaneCoord) 0 : FloerTime) = t := ht₀
      have hpos : 0 ≤ s + L := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
      simp only [FloerCylinderMap.outward, reflectAt, ↓reduceIte, h1, h0, hpos] at h
      exact h
    by_cases hs1 : 1 ≤ s
    · rw [hd₀.2.2.2.2.2.1 t s hs1, hm1_q, hm2_q]
    · push_neg at hs1
      have habs : |s| ≤ 1 := abs_le.mpr ⟨hs_neg1.le, hs1.le⟩
      have hmid := (hd₀.2.2.2.2.2.2.2 t s habs).2.2
      rw [hmid, hm1_q, hm2_q]
      have hlog0 : A_q.log t (q.loop t) = 0 := by
        have := (A_q.log_exp t 0 (A_q.zero t)).2
        rwa [A_q.center] at this
      rw [hlog0, smul_zero, smul_zero, add_zero, A_q.center]

end TwoPieceAgreement

section TwoPieceCutGlue

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

/-- Bundled fixed-map two-piece operator data at neck length `L`, connecting adapted basepoint
pieces `(P₁, P₂)` to a glued fixed-map family `(ms₃, mt₃, D₃)`. -/
structure TwoPieceGluedData
    {γ₁ : unitInterval → FloerStage T p q k δ R₁}
    {γ₂ : unitInterval → FloerStage T q r k δ R₂}
    {hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path}
    {R₀ : ℕ} {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q)
    (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    (L : ℝ) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    (d₀ : FloerGluingDiagram m₁₀ m₂₀) : Type 1 where
  W₃ : Type
  Y₃ : Type
  instW₃ : NormedAddCommGroup W₃
  instSW₃ : NormedSpace ℝ W₃
  instY₃ : NormedAddCommGroup Y₃
  instSY₃ : NormedSpace ℝ Y₃
  completeW₃ : CompleteSpace W₃
  completeY₃ : CompleteSpace Y₃
  ms₃ : FloerSourceModel (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
    d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1 W₃
  mt₃ : FloerTargetModel (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
    d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1 Y₃
  D₁ : unitInterval → (P₁.W →L[ℝ] P₁.Y)
  D₂ : unitInterval → (P₂.W →L[ℝ] P₂.Y)
  D₃ : unitInterval → (W₃ →L[ℝ] Y₃)
  K₁ : unitInterval → (P₁.W →L[ℝ] P₁.Y)
  K₂ : unitInterval → (P₂.W →L[ℝ] P₂.Y)
  σt₁ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)
  σt₂ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)
  σt₃ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)
  D₁_weak : ∀ (τ : unitInterval) (w : P₁.W) (ξ : FloerAlong (γ₁ τ).includeData.1.raw)
    (η : FloerForms m₁₀.stage.includeData.1.raw),
    P₁.ms.rel w ξ → P₁.mt.rel (D₁ τ w) η →
    ∀ C : FloerConnectionData (γ₁ τ).includeData.1.raw,
      FloerWeakEquation C .trajectory ξ (floerTransportForm (σt₁ τ) η)
  D₂_weak : ∀ (τ : unitInterval) (w : P₂.W) (ξ : FloerAlong (γ₂ τ).includeData.1.raw)
    (η : FloerForms m₂₀.stage.includeData.1.raw),
    P₂.ms.rel w ξ → P₂.mt.rel (D₂ τ w) η →
    ∀ C : FloerConnectionData (γ₂ τ).includeData.1.raw,
      FloerWeakEquation C .trajectory ξ (floerTransportForm (σt₂ τ) η)
  D₃_weak : ∀ (τ : unitInterval) (w : W₃)
    (ξ : FloerAlong (gluedStage (γ₁ τ) (γ₂ τ) (hm τ) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw)
    (η : FloerForms (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw),
    ms₃.rel w ξ → mt₃.rel (D₃ τ w) η →
    ∀ C : FloerConnectionData (gluedStage (γ₁ τ) (γ₂ τ) (hm τ) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw,
      FloerWeakEquation C .trajectory ξ (floerTransportForm (σt₃ τ) η)
  K₁_rep : ∀ (τ : unitInterval) (w : P₁.W) (ξ : FloerAlong (γ₁ τ).includeData.1.raw),
    P₁.ms.rel w ξ →
    P₁.mt.rel (K₁ τ w) (fun y =>
      deriv absSmooth (y 1) •
        ((σt₁ τ y).symm.toContinuousLinearMap.comp (commForm (γ₁ τ).includeData.1.raw id ξ y)))
  K₂_rep : ∀ (τ : unitInterval) (w : P₂.W) (ξ : FloerAlong (γ₂ τ).includeData.1.raw),
    P₂.ms.rel w ξ →
    P₂.mt.rel (K₂ τ w) (fun y =>
      deriv absSmooth (y 1) •
        ((σt₂ τ y).symm.toContinuousLinearMap.comp (commForm (γ₂ τ).includeData.1.raw id ξ y)))
  σt₃_eq₁ : ∀ (τ : unitInterval) (y : PlaneCoord), -L + (R₀ : ℝ) + 1 ≤ y 1 →
    σt₃ τ y = σt₁ τ (y - !₂[0, L])
  σt₃_eq₂ : ∀ (τ : unitInterval) (y : PlaneCoord), y 1 ≤ L - (R₀ : ℝ) - 1 →
    σt₃ τ y = σt₂ τ (y + !₂[0, L])

attribute [instance] TwoPieceGluedData.instW₃ TwoPieceGluedData.instSW₃
  TwoPieceGluedData.instY₃ TwoPieceGluedData.instSY₃
  TwoPieceGluedData.completeW₃ TwoPieceGluedData.completeY₃

/-- Canonical direct-sum auxiliary equivalence `Aux n₁ × Aux n₂ ≃ₗ[ℝ] Aux (n₁ + n₂)`. -/
def auxJoinEquiv (n₁ n₂ : ℕ) : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂) where
  toFun p i := Fin.addCases p.1 p.2 i
  map_add' p q := by
    ext i; refine Fin.addCases (fun a => by simp) (fun b => by simp) i
  map_smul' c p := by
    ext i; refine Fin.addCases (fun a => by simp) (fun b => by simp) i
  invFun a := (fun i => a (Fin.castAdd n₂ i), fun j => a (Fin.natAdd n₁ j))
  left_inv p := by ext i <;> simp
  right_inv a := by
    ext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i

/-- Auxiliary inner product bound `I.inner (auxJoinEquiv (a₁, a₂)) (auxJoinEquiv (a₁, a₂)) ≤ C_I * (‖a₁‖² + ‖a₂‖²)`. -/
theorem exists_auxInner_bound {n₁ n₂ : ℕ} (I : AuxInnerProduct (n₁ + n₂)) :
    ∃ C_I : ℝ, 0 ≤ C_I ∧ ∀ (a₁ : Aux n₁) (a₂ : Aux n₂),
      I.inner (auxJoinEquiv n₁ n₂ (a₁, a₂)) (auxJoinEquiv n₁ n₂ (a₁, a₂)) ≤
        C_I * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) := by
  let M : ℝ := ∑ i : Fin (n₁ + n₂), ∑ j : Fin (n₁ + n₂),
    |I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨M, hM, fun a₁ a₂ => ?_⟩
  let a : Aux (n₁ + n₂) := auxJoinEquiv n₁ n₂ (a₁, a₂)
  have ha_eq : a = ∑ i : Fin (n₁ + n₂), a i • (Pi.single i (1 : ℝ) : Aux (n₁ + n₂)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have ha_norm : ∀ i : Fin (n₁ + n₂), |a i| ≤ max ‖a₁‖ ‖a₂‖ := fun i => by
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · have h : a (Fin.castAdd n₂ i₁) = a₁ i₁ := by simp [a, auxJoinEquiv]
      rw [h]
      exact (norm_le_pi_norm a₁ i₁).trans (le_max_left _ _)
    · have h : a (Fin.natAdd n₁ i₂) = a₂ i₂ := by simp [a, auxJoinEquiv]
      rw [h]
      exact (norm_le_pi_norm a₂ i₂).trans (le_max_right _ _)
  have hmax_sq : (max ‖a₁‖ ‖a₂‖) ^ 2 ≤ ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := by
    rcases le_total ‖a₁‖ ‖a₂‖ with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖a₁‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖a₂‖]
  have hbil : I.inner a a = ∑ i : Fin (n₁ + n₂), ∑ j : Fin (n₁ + n₂),
      (a i * a j) * I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
    have h1 : I.inner a a = I.inner (∑ i : Fin (n₁ + n₂), a i • (Pi.single i (1 : ℝ) : Aux (n₁ + n₂))) a := by
      rw [← ha_eq]
    rw [h1, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : I.inner (Pi.single i (1 : ℝ)) a =
        ∑ j : Fin (n₁ + n₂), a j * I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [ha_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_smul, smul_eq_mul]
    rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hle_M : I.inner a a ≤ M * (max ‖a₁‖ ‖a₂‖) ^ 2 := by
    rw [hbil, show M * (max ‖a₁‖ ‖a₂‖) ^ 2 = ∑ i : Fin (n₁ + n₂), ∑ j : Fin (n₁ + n₂),
      |I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))| * (max ‖a₁‖ ‖a₂‖) ^ 2 by
        simp only [M, Finset.sum_mul]]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hprod : |a i * a j| ≤ (max ‖a₁‖ ‖a₂‖) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (ha_norm i) (ha_norm j) (abs_nonneg _) (le_trans (norm_nonneg a₁) (le_max_left _ _))
    calc (a i * a j) * I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
        ≤ |(a i * a j) * I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))| := le_abs_self _
      _ = |a i * a j| * |I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))| := abs_mul _ _
      _ ≤ (max ‖a₁‖ ‖a₂‖) ^ 2 * |I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))| :=
          mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = |I.inner (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))| * (max ‖a₁‖ ‖a₂‖) ^ 2 := mul_comm _ _
  exact hle_M.trans (mul_le_mul_of_nonneg_left hmax_sq hM)

/-- Bundled cut/glue/projection/stabilization operators for a two-piece glued space. -/
structure TwoPieceCutGlueOps
    {γ₁ : unitInterval → FloerStage T p q k δ R₁}
    {γ₂ : unitInterval → FloerStage T q r k δ R₂}
    {hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path}
    {R₀ : ℕ} {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    {P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q}
    {P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r}
    {L : ℝ} {hL₁ : (R₁ : ℝ) + 1 ≤ L} {hL₂ : (R₂ : ℝ) + 1 ≤ L}
    {d₀ : FloerGluingDiagram m₁₀ m₂₀}
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀) where
  CutY₁ : G.Y₃ →ₗ[ℝ] P₁.Y
  CutY₂ : G.Y₃ →ₗ[ℝ] P₂.Y
  GlueY₁ : P₁.Y →ₗ[ℝ] G.Y₃
  GlueY₂ : P₂.Y →ₗ[ℝ] G.Y₃
  GlueW₁ : P₁.W →ₗ[ℝ] G.W₃
  GlueW₂ : P₂.W →ₗ[ℝ] G.W₃
  PZ : (P₁.Y × P₂.Y) →L[ℝ] (P₁.Y × P₂.Y)
  L₃ : Aux (C₁₀.n + C₂₀.n) →ₗ[ℝ] G.Y₃
  CutY₁_rep : ∀ y η, G.mt₃.rel y η → P₁.mt.rel (CutY₁ y) (fun z => chi1_2 (z 1 + L) • η (z + !₂[0, L]))
  CutY₂_rep : ∀ y η, G.mt₃.rel y η → P₂.mt.rel (CutY₂ y) (fun z => chi2_2 (z 1 - L) • η (z - !₂[0, L]))
  GlueY₁_rep : ∀ u η, P₁.mt.rel u η → G.mt₃.rel (GlueY₁ u) (fun z => gam1_2 L (z 1) • η (z - !₂[0, L]))
  GlueY₂_rep : ∀ u η, P₂.mt.rel u η → G.mt₃.rel (GlueY₂ u) (fun z => gam2_2 L (z 1) • η (z + !₂[0, L]))
  GlueW₁_rep : ∀ w ξ, P₁.ms.rel w ξ → G.ms₃.rel (GlueW₁ w) (fun z => gam1_2 L (z 1) • ξ (z - !₂[0, L]))
  GlueW₂_rep : ∀ w ξ, P₂.ms.rel w ξ → G.ms₃.rel (GlueW₂ w) (fun z => gam2_2 L (z 1) • ξ (z + !₂[0, L]))
  Glue_Cut : ∀ y : G.Y₃, GlueY₁ (CutY₁ y) + GlueY₂ (CutY₂ y) = y
  PZ_eq : ∀ u : P₁.Y × P₂.Y, PZ u = (CutY₁ (GlueY₁ u.1 + GlueY₂ u.2), CutY₂ (GlueY₁ u.1 + GlueY₂ u.2))
  PZ_norm : ‖PZ‖ ≤ C_PZ k δ
  L₃_eq : ∀ a₁ a₂, L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) = GlueY₁ (P₁.L a₁) + GlueY₂ (P₂.L a₂)
  L₃_rep : ∀ (a₁ : Aux C₁₀.n) (a₂ : Aux C₂₀.n) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    P₁.mt.rel (P₁.L a₁) η₁ → P₂.mt.rel (P₂.L a₂) η₂ →
    G.mt₃.rel (L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)))
      (fun z => floerCut (z 1) • η₁ (z - !₂[0, L]) + floerCut (-z 1) • η₂ (z + !₂[0, L]))
  L₃_away : ∀ a : Aux (C₁₀.n + C₂₀.n), ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
    G.mt₃.rel (L₃ a) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0

/-- Step 1: construct `CutY₁ : G.Y₃ →ₗ[ℝ] P₁.Y` and `CutY₂ : G.Y₃ →ₗ[ℝ] P₂.Y`. -/
private theorem exists_twoPiece_cutY
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path)
    {R₀ : ℕ} {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (hSm₁ : IsSmoothEndConstantAt m₁₀ R₀) (hSm₂ : IsSmoothEndConstantAt m₂₀ R₀)
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀}
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (hAg1_0 : ∀ s : ℝ, -L + (R₀ : ℝ) + 1 ≤ s →
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.H s =
        m₁₀.stage.includeData.1.raw.path.H (s - L) ∧
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.J s =
        m₁₀.stage.includeData.1.raw.path.J (s - L) ∧
      ∀ t : FloerTime,
        (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.map.u (t, s) =
          m₁₀.stage.includeData.1.raw.map.u (t, s - L))
    (hAg2_0 : ∀ s : ℝ, s ≤ L - (R₀ : ℝ) - 1 →
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.H s =
        m₂₀.stage.includeData.1.raw.path.H (s + L) ∧
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.J s =
        m₂₀.stage.includeData.1.raw.path.J (s + L) ∧
      ∀ t : FloerTime,
        (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.map.u (t, s) =
          m₂₀.stage.includeData.1.raw.map.u (t, s + L)) :
    (∃ CutY₁ : G.Y₃ →ₗ[ℝ] P₁.Y,
      ∀ y η, G.mt₃.rel y η → P₁.mt.rel (CutY₁ y) (fun z => chi1_2 (z 1 + L) • η (z + !₂[0, L]))) ∧
    (∃ CutY₂ : G.Y₃ →ₗ[ℝ] P₂.Y,
      ∀ y η, G.mt₃.rel y η → P₂.mt.rel (CutY₂ y) (fun z => chi2_2 (z 1 - L) • η (z - !₂[0, L]))) := by
  let x₃₀ := (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1
  let x₁₀ := m₁₀.stage.includeData.1
  let x₂₀ := m₂₀.stage.includeData.1
  have hk6 : 6 ≤ k := x₁₀.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  constructor
  · let ψ₁ : ℝ → ℝ := fun t => chi1_2 (t + L)
    have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := contDiff_chi1_2.comp (contDiff_id.add contDiff_const)
    let I₁ : Set ℝ := Set.Ioi (-2 * L + (R₀ : ℝ) + 1)
    have hI₁_supp : tsupport ψ₁ ⊆ I₁ := by
      have hsub : Function.support ψ₁ ⊆ Set.Ici (-L - 1 / 2) := by
        intro t ht; by_contra hnot
        exact ht (chi1_2_zero_of_le (by linarith [not_le.mp (by simpa only [Set.mem_Ici] using hnot)]))
      exact (closure_minimal hsub isClosed_Ici).trans fun t ht => by
        change -2 * L + (R₀ : ℝ) + 1 < t; linarith [show -L - 1 / 2 ≤ t from ht, Nat.cast_nonneg (α := ℝ) R₀]
    obtain ⟨c₁_tgt, _, hc₁_tgt_true, _, _⟩ := mkEndConstNormChoice m₁₀ R₀ hSm₁ (G.mt₃.choice.tube true) A_q
    obtain ⟨op, hop⟩ := mkLinearFromRep' G.mt₃.isRealization P₁.mt.isRealization
      (fun η z => ψ₁ (z 1) • η (z + !₂[0, L]))
      (fun f g => by funext z; exact smul_add _ _ _)
      (fun a f => by funext z; exact smul_comm (ψ₁ (z 1)) a (f (z + !₂[0, L])))
      (fun η hη => by
        have hper : IsPeriodicAE (fun z => ψ₁ (z 1) • η (z + !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hη.1
          filter_upwards [hsh] with z hz
          have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
          have hcomm : z + planeDir 0 + !₂[0, L] = (z + !₂[0, L]) + planeDir 0 := by abel
          simp only [h1, hcomm, hz]
        have hanti : AntiLinearForm x₁₀.raw (fun z => ψ₁ (z 1) • η (z + !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hη.2.1
          filter_upwards [hsh] with z hz v
          by_cases hzm : z 1 ∈ I₁
          · have h := hAg1_0 (z 1 + L) (by change -2 * L + (R₀ : ℝ) + 1 < z 1 at hzm; linarith)
            rw [add_sub_cancel_right] at h
            have hlift : x₁₀.raw.liftMap z = x₃₀.raw.liftMap (z + !₂[0, L]) := by
              change x₁₀.raw.map.u ((z 0 : FloerTime), z 1) =
                x₃₀.raw.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
              have h0 : (z + !₂[0, L]) 0 = z 0 := by change z 0 + 0 = z 0; ring
              have h1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
              rw [h0, h1]; exact (h.2.2 _).symm
            have h1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
            change ψ₁ (z 1) • η (z + !₂[0, L]) (planeRot v) =
              -((x₁₀.raw.path.J (z 1)).endo (x₁₀.raw.liftMap z)) (ψ₁ (z 1) • η (z + !₂[0, L]) v)
            rw [hz v, h1, h.2.1, ← hlift, smul_neg, _root_.map_smul]; rfl
          · have h0 : ψ₁ (z 1) = 0 := by by_contra hne; exact hzm (hI₁_supp (subset_closure hne))
            change ψ₁ (z 1) • η (z + !₂[0, L]) (planeRot v) =
              -((x₁₀.raw.path.J (z 1)).endo (x₁₀.raw.liftMap z)) (ψ₁ (z 1) • η (z + !₂[0, L]) v)
            rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
        refine ⟨hper, hanti, fun d => ?_⟩
        have hloc_d : x₁₀.raw.IsLocalSobolev (x₁₀.raw.k - 1)
            (fun z => (ψ₁ (z 1) • η (z + !₂[0, L])) (planeDir d)) := by
          have heq : (fun z => (ψ₁ (z 1) • η (z + !₂[0, L])) (planeDir d)) =
              fun z => ψ₁ (z 1) • η (z - !₂[0, -L]) (planeDir d) := by
            funext z; have : z + !₂[0, L] = z - !₂[0, -L] := by ext j; fin_cases j <;> simp
            rw [this]; rfl
          rw [heq]
          exact isLocalSobolev_shiftCutoff (X_a := x₃₀.raw) (X_b := x₁₀.raw) rfl rfl (k - 1) (-L)
            hψ₁_cd isOpen_Ioi hI₁_supp
            (fun t ht s₀ => by
              have h := hAg1_0 (t + L) (by change -2 * L + (R₀ : ℝ) + 1 < t at ht; linarith)
              rw [add_sub_cancel_right] at h; simpa only [sub_neg_eq_add] using (h.2.2 s₀).symm)
            (hη.2.2 d).1
        have hper_d : IsPeriodicAE (fun z => (ψ₁ (z 1) • η (z + !₂[0, L])) (planeDir d)) := by
          filter_upwards [hper] with z hz; exact congrArg (fun M => M (planeDir d)) hz
        refine ⟨hloc_d, fun b => ?_⟩
        cases b with
        | false =>
          exact isFloerTail_of_zero_far (x := x₁₀) (m := k - 1) hk4 (Nat.sub_le k 1)
            P₁.mt.choice false _ hper_d hloc_d (L + 1) fun y hy => by
              have h0 : ψ₁ ((reflectAt false y) 1) = 0 :=
                chi1_2_zero_of_le (by have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                                      rw [this]; linarith)
              dsimp only; rw [h0, zero_smul]; exact ContinuousLinearMap.zero_apply _
        | true =>
          have htail_c1 := isFloerTail_of_shift_far_any (x_a := x₃₀) (x_b := x₁₀) rfl rfl rfl
            hk4 (Nat.sub_le k 1) true HEq.rfl G.mt₃.choice c₁_tgt (heq_of_eq hc₁_tgt_true.symm)
            (-L) ((hη.2.2 d).2 true) hper_d hloc_d 1 fun y hy => by
              have h1 : ψ₁ (y 1) = 1 := chi1_2_one_of_le (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
              have hu := (hAg1_0 (y 1 + L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])).2.2 (y 0 : FloerTime)
              rw [add_sub_cancel_right] at hu
              refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
              · simp only [↓reduceIte, neg_neg]
                change x₁₀.raw.map.u ((y 0 : FloerTime), y 1) =
                  x₃₀.raw.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
                have h0 : (y + !₂[0, L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
                have hy1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
                rw [h0, hy1]; exact hu.symm
              · simp only [reflectAt, ↓reduceIte, neg_neg, ContinuousLinearMap.smul_apply, h1, one_smul]
          have htail_all : (fun z => (ψ₁ (z 1) • η (z + !₂[0, L])) (planeDir d)) ∈
              FloerModels.alongSet x₁₀ c₁_tgt (k - 1) :=
            ⟨hper_d, hloc_d, fun b' => by
              cases b'
              · exact isFloerTail_of_zero_far (x := x₁₀) (m := k - 1) hk4 (Nat.sub_le k 1)
                  c₁_tgt false _ hper_d hloc_d (L + 1) fun y hy => by
                    have h0 : ψ₁ ((reflectAt false y) 1) = 0 :=
                      chi1_2_zero_of_le (by have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                                            rw [this]; linarith)
                    dsimp only; rw [h0, zero_smul]; exact ContinuousLinearMap.zero_apply _
              · exact htail_c1⟩
          exact (alongSet_change c₁_tgt P₁.mt.choice (k - 1) hk4 (Nat.sub_le k 1) htail_all).2.2 true)
      (fun v f g u hf hg hu hmem_g => by
        have hae := targetModel_rel_ae_eq G.mt₃ hf hg
        have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae
        exact P₁.mt.ae_rep u _ _ hu (by filter_upwards [hsh] with z hz; simp only [hz]) hmem_g)
    exact ⟨op, hop⟩
  · let ψ₂ : ℝ → ℝ := fun t => chi2_2 (t - L)
    have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := contDiff_chi2_2.comp (contDiff_id.sub contDiff_const)
    let I₂ : Set ℝ := Set.Iio (2 * L - (R₀ : ℝ) - 1)
    have hI₂_supp : tsupport ψ₂ ⊆ I₂ := by
      have hsub : Function.support ψ₂ ⊆ Set.Iic (L + 1 / 2) := by
        intro t ht; by_contra hnot
        exact ht (chi2_2_zero_of_le (by linarith [not_le.mp (by simpa only [Set.mem_Iic] using hnot)]))
      exact (closure_minimal hsub isClosed_Iic).trans fun t ht => by
        change t < 2 * L - (R₀ : ℝ) - 1; linarith [show t ≤ L + 1 / 2 from ht, Nat.cast_nonneg (α := ℝ) R₀]
    obtain ⟨c₂_tgt, _, _, hc₂_tgt_false, _⟩ := mkEndConstNormChoice m₂₀ R₀ hSm₂ A_q (G.mt₃.choice.tube false)
    obtain ⟨op, hop⟩ := mkLinearFromRep' G.mt₃.isRealization P₂.mt.isRealization
      (fun η z => ψ₂ (z 1) • η (z - !₂[0, L]))
      (fun f g => by funext z; exact smul_add _ _ _)
      (fun a f => by funext z; exact smul_comm (ψ₂ (z 1)) a (f (z - !₂[0, L])))
      (fun η hη => by
        have hper : IsPeriodicAE (fun z => ψ₂ (z 1) • η (z - !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hη.1
          filter_upwards [hsh] with z hz
          have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
          have hcomm : z + planeDir 0 - !₂[0, L] = (z - !₂[0, L]) + planeDir 0 := by abel
          simp only [h1, hcomm, sub_eq_add_neg, hz]
        have hanti : AntiLinearForm x₂₀.raw (fun z => ψ₂ (z 1) • η (z - !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hη.2.1
          filter_upwards [hsh] with z hz v
          by_cases hzm : z 1 ∈ I₂
          · have h := hAg2_0 (z 1 - L) (by change z 1 < 2 * L - (R₀ : ℝ) - 1 at hzm; linarith)
            rw [sub_add_cancel] at h
            have hlift : x₂₀.raw.liftMap z = x₃₀.raw.liftMap (z - !₂[0, L]) := by
              change x₂₀.raw.map.u ((z 0 : FloerTime), z 1) =
                x₃₀.raw.map.u (((z - !₂[0, L]) 0 : FloerTime), (z - !₂[0, L]) 1)
              have h0 : (z - !₂[0, L]) 0 = z 0 := by change z 0 - 0 = z 0; ring
              have h1 : (z - !₂[0, L]) 1 = z 1 - L := rfl
              rw [h0, h1]; exact (h.2.2 _).symm
            have h1 : (z + -!₂[0, L]) 1 = z 1 - L := by change z 1 + -L = z 1 - L; ring
            change ψ₂ (z 1) • η (z - !₂[0, L]) (planeRot v) =
              -((x₂₀.raw.path.J (z 1)).endo (x₂₀.raw.liftMap z)) (ψ₂ (z 1) • η (z - !₂[0, L]) v)
            rw [sub_eq_add_neg, hz v, h1, h.2.1, ← sub_eq_add_neg, ← hlift, smul_neg, _root_.map_smul]; rfl
          · have h0 : ψ₂ (z 1) = 0 := by by_contra hne; exact hzm (hI₂_supp (subset_closure hne))
            change ψ₂ (z 1) • η (z - !₂[0, L]) (planeRot v) =
              -((x₂₀.raw.path.J (z 1)).endo (x₂₀.raw.liftMap z)) (ψ₂ (z 1) • η (z - !₂[0, L]) v)
            rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
        refine ⟨hper, hanti, fun d => ?_⟩
        have hloc_d : x₂₀.raw.IsLocalSobolev (x₂₀.raw.k - 1)
            (fun z => (ψ₂ (z 1) • η (z - !₂[0, L])) (planeDir d)) :=
          isLocalSobolev_shiftCutoff (X_a := x₃₀.raw) (X_b := x₂₀.raw) rfl rfl (k - 1) L
            hψ₂_cd isOpen_Iio hI₂_supp
            (fun t ht s₀ => by
              have h := hAg2_0 (t - L) (by change t < 2 * L - (R₀ : ℝ) - 1 at ht; linarith)
              rw [sub_add_cancel] at h; exact (h.2.2 s₀).symm)
            (hη.2.2 d).1
        have hper_d : IsPeriodicAE (fun z => (ψ₂ (z 1) • η (z - !₂[0, L])) (planeDir d)) := by
          filter_upwards [hper] with z hz; exact congrArg (fun M => M (planeDir d)) hz
        refine ⟨hloc_d, fun b => ?_⟩
        cases b with
        | true =>
          exact isFloerTail_of_zero_far (x := x₂₀) (m := k - 1) hk4 (Nat.sub_le k 1)
            P₂.mt.choice true _ hper_d hloc_d (L + 1) fun y hy => by
              have h0 : ψ₂ ((reflectAt true y) 1) = 0 :=
                chi2_2_zero_of_le (by simp only [reflectAt, ↓reduceIte]; linarith)
              dsimp only; rw [h0, zero_smul]; exact ContinuousLinearMap.zero_apply _
        | false =>
          have htail_c2 := isFloerTail_of_shift_far_any (x_a := x₃₀) (x_b := x₂₀) rfl rfl rfl
            hk4 (Nat.sub_le k 1) false HEq.rfl G.mt₃.choice c₂_tgt (heq_of_eq hc₂_tgt_false.symm)
            L ((hη.2.2 d).2 false) hper_d hloc_d 1 fun y hy => by
              have h1 : ψ₂ ((reflectAt false y) 1) = 1 :=
                chi2_2_one_of_le (by have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                                     rw [this]; linarith [Nat.cast_nonneg (α := ℝ) R₀])
              have hu := (hAg2_0 (-y 1 - L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])).2.2 (y 0 : FloerTime)
              rw [sub_add_cancel] at hu
              refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
                change x₂₀.raw.map.u ((y 0 : FloerTime), -y 1) =
                  x₃₀.raw.map.u (((y + !₂[0, L]) 0 : FloerTime), -(y + !₂[0, L]) 1)
                have h0b : (y + !₂[0, L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
                have h1b : -(y + !₂[0, L]) 1 = -y 1 - L := by change -(y 1 + L) = -y 1 - L; ring
                rw [h0b, h1b]; exact hu.symm
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, ContinuousLinearMap.smul_apply, h1, one_smul]
                have hsh : reflectAt false y - !₂[0, L] = reflectAt false (y + !₂[0, L]) := by
                  ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
                rw [hsh]
          have htail_all : (fun z => (ψ₂ (z 1) • η (z - !₂[0, L])) (planeDir d)) ∈
              FloerModels.alongSet x₂₀ c₂_tgt (k - 1) :=
            ⟨hper_d, hloc_d, fun b' => by
              cases b'
              · exact htail_c2
              · exact isFloerTail_of_zero_far (x := x₂₀) (m := k - 1) hk4 (Nat.sub_le k 1)
                  c₂_tgt true _ hper_d hloc_d (L + 1) fun y hy => by
                    have h0 : ψ₂ ((reflectAt true y) 1) = 0 :=
                      chi2_2_zero_of_le (by simp only [reflectAt, ↓reduceIte]; linarith)
                    dsimp only; rw [h0, zero_smul]; exact ContinuousLinearMap.zero_apply _⟩
          exact (alongSet_change c₂_tgt P₂.mt.choice (k - 1) hk4 (Nat.sub_le k 1) htail_all).2.2 false)
      (fun v f g u hf hg hu hmem_g => by
        have hae := targetModel_rel_ae_eq G.mt₃ hf hg
        have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hae
        exact P₂.mt.ae_rep u _ _ hu (by filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz]) hmem_g)
    exact ⟨op, hop⟩

/-- Step 2: construct `GlueY₁`, `GlueY₂`, `GlueW₁`, `GlueW₂`. -/
private theorem exists_twoPiece_glueY_W
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path)
    {R₀ : ℕ} {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (hSm₁ : IsSmoothEndConstantAt m₁₀ R₀) (hSm₂ : IsSmoothEndConstantAt m₂₀ R₀)
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀}
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (hAg1_0 : ∀ s : ℝ, -L + (R₀ : ℝ) + 1 ≤ s →
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.H s =
        m₁₀.stage.includeData.1.raw.path.H (s - L) ∧
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.J s =
        m₁₀.stage.includeData.1.raw.path.J (s - L) ∧
      ∀ t : FloerTime,
        (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.map.u (t, s) =
          m₁₀.stage.includeData.1.raw.map.u (t, s - L))
    (hAg2_0 : ∀ s : ℝ, s ≤ L - (R₀ : ℝ) - 1 →
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.H s =
        m₂₀.stage.includeData.1.raw.path.H (s + L) ∧
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.J s =
        m₂₀.stage.includeData.1.raw.path.J (s + L) ∧
      ∀ t : FloerTime,
        (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.map.u (t, s) =
          m₂₀.stage.includeData.1.raw.map.u (t, s + L)) :
    (∃ GlueY₁ : P₁.Y →ₗ[ℝ] G.Y₃,
      ∀ u η, P₁.mt.rel u η → G.mt₃.rel (GlueY₁ u) (fun z => gam1_2 L (z 1) • η (z - !₂[0, L]))) ∧
    (∃ GlueY₂ : P₂.Y →ₗ[ℝ] G.Y₃,
      ∀ u η, P₂.mt.rel u η → G.mt₃.rel (GlueY₂ u) (fun z => gam2_2 L (z 1) • η (z + !₂[0, L]))) ∧
    (∃ GlueW₁ : P₁.W →ₗ[ℝ] G.W₃,
      ∀ w ξ, P₁.ms.rel w ξ → G.ms₃.rel (GlueW₁ w) (fun z => gam1_2 L (z 1) • ξ (z - !₂[0, L]))) ∧
    (∃ GlueW₂ : P₂.W →ₗ[ℝ] G.W₃,
      ∀ w ξ, P₂.ms.rel w ξ → G.ms₃.rel (GlueW₂ w) (fun z => gam2_2 L (z 1) • ξ (z + !₂[0, L]))) := by
  let x₃₀ := (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1
  let x₁₀ := m₁₀.stage.includeData.1
  let x₂₀ := m₂₀.stage.includeData.1
  have hk6 : 6 ≤ k := x₁₀.raw.small.1
  have hk4 : 4 ≤ k - 1 := by omega
  have hk4' : 4 ≤ k := by omega
  have hgam1_supp : tsupport (gam1_2 L) ⊆ Set.Ioi (-L + (R₀ : ℝ) + 1) := by
    have hsub : Function.support (gam1_2 L) ⊆ Set.Ici (-L / 2) := by
      intro t ht; by_contra hnot
      exact ht (gam1_2_zero_of_le (not_le.mp (by simpa only [Set.mem_Ici] using hnot)).le)
    exact (closure_minimal hsub isClosed_Ici).trans fun t ht => by
      change -L + (R₀ : ℝ) + 1 < t; linarith [show -L / 2 ≤ t from ht, Nat.cast_nonneg (α := ℝ) R₀]
  have hgam2_supp : tsupport (gam2_2 L) ⊆ Set.Iio (L - (R₀ : ℝ) - 1) := by
    have hsub : Function.support (gam2_2 L) ⊆ Set.Iic (L / 2) := by
      intro t ht; by_contra hnot
      exact ht (gam2_2_zero_of_le (not_le.mp (by simpa only [Set.mem_Iic] using hnot)).le)
    exact (closure_minimal hsub isClosed_Iic).trans fun t ht => by
      change t < L - (R₀ : ℝ) - 1; linarith [show t ≤ L / 2 from ht, Nat.cast_nonneg (α := ℝ) R₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c₁_tgt, _, hc₁_tgt_true, _, _⟩ := mkEndConstNormChoice m₁₀ R₀ hSm₁ (G.mt₃.choice.tube true) A_q
    obtain ⟨op, hop⟩ := mkLinearFromRep' P₁.mt.isRealization G.mt₃.isRealization
      (fun η z => gam1_2 L (z 1) • η (z - !₂[0, L]))
      (fun f g => by funext z; exact smul_add _ _ _)
      (fun a f => by funext z; exact smul_comm (gam1_2 L (z 1)) a (f (z - !₂[0, L])))
      (fun η hη => by
        have hper : IsPeriodicAE (fun z => gam1_2 L (z 1) • η (z - !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hη.1
          filter_upwards [hsh] with z hz
          have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
          have hcomm : z + planeDir 0 - !₂[0, L] = (z - !₂[0, L]) + planeDir 0 := by abel
          simp only [h1, hcomm, sub_eq_add_neg, hz]
        have hanti : AntiLinearForm x₃₀.raw (fun z => gam1_2 L (z 1) • η (z - !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hη.2.1
          filter_upwards [hsh] with z hz v
          by_cases hzm : -L + (R₀ : ℝ) + 1 < z 1
          · have h := hAg1_0 (z 1) hzm.le
            have hlift : x₃₀.raw.liftMap z = x₁₀.raw.liftMap (z - !₂[0, L]) := by
              change x₃₀.raw.map.u ((z 0 : FloerTime), z 1) =
                x₁₀.raw.map.u (((z - !₂[0, L]) 0 : FloerTime), (z - !₂[0, L]) 1)
              have h0 : (z - !₂[0, L]) 0 = z 0 := by change z 0 - 0 = z 0; ring
              have h1 : (z - !₂[0, L]) 1 = z 1 - L := rfl
              rw [h0, h1]; exact h.2.2 _
            have h1 : (z + -!₂[0, L]) 1 = z 1 - L := by change z 1 + -L = z 1 - L; ring
            change gam1_2 L (z 1) • η (z - !₂[0, L]) (planeRot v) =
              -((x₃₀.raw.path.J (z 1)).endo (x₃₀.raw.liftMap z)) (gam1_2 L (z 1) • η (z - !₂[0, L]) v)
            rw [sub_eq_add_neg, hz v, h1, ← h.2.1, ← sub_eq_add_neg, ← hlift, smul_neg, _root_.map_smul]; rfl
          · have h0 : gam1_2 L (z 1) = 0 := by by_contra hne; exact hzm (hgam1_supp (subset_closure hne))
            change gam1_2 L (z 1) • η (z - !₂[0, L]) (planeRot v) =
              -((x₃₀.raw.path.J (z 1)).endo (x₃₀.raw.liftMap z)) (gam1_2 L (z 1) • η (z - !₂[0, L]) v)
            rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
        refine ⟨hper, hanti, fun d => ?_⟩
        have hloc_d : x₃₀.raw.IsLocalSobolev (x₃₀.raw.k - 1)
            (fun z => (gam1_2 L (z 1) • η (z - !₂[0, L])) (planeDir d)) :=
          isLocalSobolev_shiftCutoff (X_a := x₁₀.raw) (X_b := x₃₀.raw) rfl rfl (k - 1) L
            (contDiff_gam1_2 L) isOpen_Ioi hgam1_supp
            (fun t ht s₀ => (hAg1_0 t ht.le).2.2 s₀) (hη.2.2 d).1
        have hper_d : IsPeriodicAE (fun z => (gam1_2 L (z 1) • η (z - !₂[0, L])) (planeDir d)) := by
          filter_upwards [hper] with z hz; exact congrArg (fun M => M (planeDir d)) hz
        refine ⟨hloc_d, fun b => ?_⟩
        cases b with
        | false =>
          exact isFloerTail_of_zero_far (x := x₃₀) (m := k - 1) hk4 (Nat.sub_le k 1)
            G.mt₃.choice false _ hper_d hloc_d (L / 2 + 1) fun y hy => by
              have h0 : gam1_2 L ((reflectAt false y) 1) = 0 :=
                gam1_2_zero_of_le (by have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                                      rw [this]; linarith)
              dsimp only; rw [h0, zero_smul]; exact ContinuousLinearMap.zero_apply _
        | true =>
          have hper_η : IsPeriodicAE (fun z => η z (planeDir d)) := by
            filter_upwards [hη.1] with z hz; exact congrArg (fun M => M (planeDir d)) hz
          have hal := alongSet_change P₁.mt.choice c₁_tgt (k - 1) hk4 (Nat.sub_le k 1)
            ⟨hper_η, (hη.2.2 d).1, (hη.2.2 d).2⟩
          exact isFloerTail_of_shift_far_any (x_a := x₁₀) (x_b := x₃₀) rfl rfl rfl
            hk4 (Nat.sub_le k 1) true HEq.rfl c₁_tgt G.mt₃.choice (heq_of_eq hc₁_tgt_true)
            L (hal.2.2 true) hper_d hloc_d 1 fun y hy => by
              have h1 : gam1_2 L (y 1) = 1 := gam1_2_one_of_le (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
              have hu := (hAg1_0 (y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])).2.2 (y 0 : FloerTime)
              refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
              · simp only [↓reduceIte]
                change x₃₀.raw.map.u ((y 0 : FloerTime), y 1) =
                  x₁₀.raw.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
                have h0 : (y + !₂[0, -L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
                have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by change y 1 + -L = y 1 - L; ring
                rw [h0, hy1]; exact hu
              · simp only [reflectAt, ↓reduceIte, ContinuousLinearMap.smul_apply, h1, one_smul]
                have : y - !₂[0, L] = y + !₂[0, -L] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
                rw [this]; rfl)
      (fun v f g u hf hg hu hmem_g => by
        have hae := targetModel_rel_ae_eq P₁.mt hf hg
        have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hae
        exact G.mt₃.ae_rep u _ _ hu (by filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz]) hmem_g)
    exact ⟨op, hop⟩
  · obtain ⟨c₂_tgt, _, _, hc₂_tgt_false, _⟩ := mkEndConstNormChoice m₂₀ R₀ hSm₂ A_q (G.mt₃.choice.tube false)
    obtain ⟨op, hop⟩ := mkLinearFromRep' P₂.mt.isRealization G.mt₃.isRealization
      (fun η z => gam2_2 L (z 1) • η (z + !₂[0, L]))
      (fun f g => by funext z; exact smul_add _ _ _)
      (fun a f => by funext z; exact smul_comm (gam2_2 L (z 1)) a (f (z + !₂[0, L])))
      (fun η hη => by
        have hper : IsPeriodicAE (fun z => gam2_2 L (z 1) • η (z + !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hη.1
          filter_upwards [hsh] with z hz
          have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
          have hcomm : z + planeDir 0 + !₂[0, L] = (z + !₂[0, L]) + planeDir 0 := by abel
          simp only [h1, hcomm, hz]
        have hanti : AntiLinearForm x₃₀.raw (fun z => gam2_2 L (z 1) • η (z + !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hη.2.1
          filter_upwards [hsh] with z hz v
          by_cases hzm : z 1 < L - (R₀ : ℝ) - 1
          · have h := hAg2_0 (z 1) hzm.le
            have hlift : x₃₀.raw.liftMap z = x₂₀.raw.liftMap (z + !₂[0, L]) := by
              change x₃₀.raw.map.u ((z 0 : FloerTime), z 1) =
                x₂₀.raw.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
              have h0 : (z + !₂[0, L]) 0 = z 0 := by change z 0 + 0 = z 0; ring
              have h1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
              rw [h0, h1]; exact h.2.2 _
            have h1 : (z + !₂[0, L]) 1 = z 1 + L := rfl
            change gam2_2 L (z 1) • η (z + !₂[0, L]) (planeRot v) =
              -((x₃₀.raw.path.J (z 1)).endo (x₃₀.raw.liftMap z)) (gam2_2 L (z 1) • η (z + !₂[0, L]) v)
            rw [hz v, h1, ← h.2.1, ← hlift, smul_neg, _root_.map_smul]; rfl
          · have h0 : gam2_2 L (z 1) = 0 := by by_contra hne; exact hzm (hgam2_supp (subset_closure hne))
            change gam2_2 L (z 1) • η (z + !₂[0, L]) (planeRot v) =
              -((x₃₀.raw.path.J (z 1)).endo (x₃₀.raw.liftMap z)) (gam2_2 L (z 1) • η (z + !₂[0, L]) v)
            rw [h0, zero_smul, zero_smul, map_zero, neg_zero]
        refine ⟨hper, hanti, fun d => ?_⟩
        have hloc_d : x₃₀.raw.IsLocalSobolev (x₃₀.raw.k - 1)
            (fun z => (gam2_2 L (z 1) • η (z + !₂[0, L])) (planeDir d)) := by
          have heq : (fun z => (gam2_2 L (z 1) • η (z + !₂[0, L])) (planeDir d)) =
              fun z => gam2_2 L (z 1) • η (z - !₂[0, -L]) (planeDir d) := by
            funext z; have : z + !₂[0, L] = z - !₂[0, -L] := by ext j; fin_cases j <;> simp
            rw [this]; rfl
          rw [heq]
          exact isLocalSobolev_shiftCutoff (X_a := x₂₀.raw) (X_b := x₃₀.raw) rfl rfl (k - 1) (-L)
            (contDiff_gam2_2 L) isOpen_Iio hgam2_supp
            (fun t ht s₀ => by simpa only [sub_neg_eq_add] using (hAg2_0 t ht.le).2.2 s₀) (hη.2.2 d).1
        have hper_d : IsPeriodicAE (fun z => (gam2_2 L (z 1) • η (z + !₂[0, L])) (planeDir d)) := by
          filter_upwards [hper] with z hz; exact congrArg (fun M => M (planeDir d)) hz
        refine ⟨hloc_d, fun b => ?_⟩
        cases b with
        | true =>
          exact isFloerTail_of_zero_far (x := x₃₀) (m := k - 1) hk4 (Nat.sub_le k 1)
            G.mt₃.choice true _ hper_d hloc_d (L / 2 + 1) fun y hy => by
              have h0 : gam2_2 L ((reflectAt true y) 1) = 0 :=
                gam2_2_zero_of_le (by simp only [reflectAt, ↓reduceIte]; linarith)
              dsimp only; rw [h0, zero_smul]; exact ContinuousLinearMap.zero_apply _
        | false =>
          have hper_η : IsPeriodicAE (fun z => η z (planeDir d)) := by
            filter_upwards [hη.1] with z hz; exact congrArg (fun M => M (planeDir d)) hz
          have hal := alongSet_change P₂.mt.choice c₂_tgt (k - 1) hk4 (Nat.sub_le k 1)
            ⟨hper_η, (hη.2.2 d).1, (hη.2.2 d).2⟩
          exact isFloerTail_of_shift_far_any (x_a := x₂₀) (x_b := x₃₀) rfl rfl rfl
            hk4 (Nat.sub_le k 1) false HEq.rfl c₂_tgt G.mt₃.choice (heq_of_eq hc₂_tgt_false)
            (-L) (hal.2.2 false) hper_d hloc_d 1 fun y hy => by
              have h1 : gam2_2 L ((reflectAt false y) 1) = 1 :=
                gam2_2_one_of_le (by have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                                     rw [this]; linarith [Nat.cast_nonneg (α := ℝ) R₀])
              have hu := (hAg2_0 (-y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])).2.2 (y 0 : FloerTime)
              refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
                change x₃₀.raw.map.u ((y 0 : FloerTime), -y 1) =
                  x₂₀.raw.map.u (((y + !₂[0, -L]) 0 : FloerTime), -(y + !₂[0, -L]) 1)
                have h0b : (y + !₂[0, -L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
                have h1b : -(y + !₂[0, -L]) 1 = -y 1 + L := by change -(y 1 + -L) = -y 1 + L; ring
                rw [h0b, h1b]; exact hu
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, ContinuousLinearMap.smul_apply, h1, one_smul]
                have hsh : reflectAt false y + !₂[0, L] = reflectAt false (y + !₂[0, -L]) := by
                  ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
                rw [hsh]; rfl)
      (fun v f g u hf hg hu hmem_g => by
        have hae := targetModel_rel_ae_eq P₂.mt hf hg
        have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae
        exact G.mt₃.ae_rep u _ _ hu (by filter_upwards [hsh] with z hz; simp only [hz]) hmem_g)
    exact ⟨op, hop⟩
  · obtain ⟨c₁_src, _, hc₁_src_true, _, _⟩ := mkEndConstNormChoice m₁₀ R₀ hSm₁ (G.ms₃.choice.tube true) A_q
    obtain ⟨op, hop⟩ := mkLinearFromRep' P₁.ms.isRealization G.ms₃.isRealization
      (fun ξ z => gam1_2 L (z 1) • ξ (z - !₂[0, L]))
      (fun f g => by funext z; exact smul_add _ _ _)
      (fun a f => by funext z; exact smul_comm (gam1_2 L (z 1)) a (f (z - !₂[0, L])))
      (fun ξ hξ => by
        have hper : IsPeriodicAE (fun z => gam1_2 L (z 1) • ξ (z - !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hξ.1
          filter_upwards [hsh] with z hz
          have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
          have hcomm : z + planeDir 0 - !₂[0, L] = (z - !₂[0, L]) + planeDir 0 := by abel
          simp only [h1, hcomm, sub_eq_add_neg, hz]
        have hloc : x₃₀.raw.IsLocalSobolev x₃₀.raw.k (fun z => gam1_2 L (z 1) • ξ (z - !₂[0, L])) :=
          isLocalSobolev_shiftCutoff (X_a := x₁₀.raw) (X_b := x₃₀.raw) rfl rfl k L
            (contDiff_gam1_2 L) isOpen_Ioi hgam1_supp
            (fun t ht s₀ => (hAg1_0 t ht.le).2.2 s₀) hξ.2.1
        refine ⟨hper, hloc, fun b => ?_⟩
        cases b with
        | false =>
          exact isFloerTail_of_zero_far (x := x₃₀) (m := k) hk4' le_rfl
            G.ms₃.choice false _ hper hloc (L / 2 + 1) fun y hy => by
              have h0 : gam1_2 L ((reflectAt false y) 1) = 0 :=
                gam1_2_zero_of_le (by have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                                      rw [this]; linarith)
              simp only [h0, zero_smul]
        | true =>
          have hal := alongSet_change P₁.ms.choice c₁_src k hk4' le_rfl hξ
          exact isFloerTail_of_shift_far_any (x_a := x₁₀) (x_b := x₃₀) rfl rfl rfl
            hk4' le_rfl true HEq.rfl c₁_src G.ms₃.choice (heq_of_eq hc₁_src_true)
            L (hal.2.2 true) hper hloc 1 fun y hy => by
              have h1 : gam1_2 L (y 1) = 1 := gam1_2_one_of_le (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
              have hu := (hAg1_0 (y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])).2.2 (y 0 : FloerTime)
              refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
              · simp only [↓reduceIte]
                change x₃₀.raw.map.u ((y 0 : FloerTime), y 1) =
                  x₁₀.raw.map.u (((y + !₂[0, -L]) 0 : FloerTime), (y + !₂[0, -L]) 1)
                have h0 : (y + !₂[0, -L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
                have hy1 : (y + !₂[0, -L]) 1 = y 1 - L := by change y 1 + -L = y 1 - L; ring
                rw [h0, hy1]; exact hu
              · simp only [reflectAt, ↓reduceIte, h1, one_smul]
                have : y - !₂[0, L] = y + !₂[0, -L] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
                rw [this])
      (fun v f g u hf hg hu hmem_g => by
        have hae := sourceModel_rel_ae_eq P₁.ms hf hg
        have hsh := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hae
        exact G.ms₃.ae_rep u _ _ hu (by filter_upwards [hsh] with z hz; simp only [sub_eq_add_neg, hz]) hmem_g)
    exact ⟨op, hop⟩
  · obtain ⟨c₂_src, _, _, hc₂_src_false, _⟩ := mkEndConstNormChoice m₂₀ R₀ hSm₂ A_q (G.ms₃.choice.tube false)
    obtain ⟨op, hop⟩ := mkLinearFromRep' P₂.ms.isRealization G.ms₃.isRealization
      (fun ξ z => gam2_2 L (z 1) • ξ (z + !₂[0, L]))
      (fun f g => by funext z; exact smul_add _ _ _)
      (fun a f => by funext z; exact smul_comm (gam2_2 L (z 1)) a (f (z + !₂[0, L])))
      (fun ξ hξ => by
        have hper : IsPeriodicAE (fun z => gam2_2 L (z 1) • ξ (z + !₂[0, L])) := by
          have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hξ.1
          filter_upwards [hsh] with z hz
          have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
          have hcomm : z + planeDir 0 + !₂[0, L] = (z + !₂[0, L]) + planeDir 0 := by abel
          simp only [h1, hcomm, hz]
        have hloc : x₃₀.raw.IsLocalSobolev x₃₀.raw.k (fun z => gam2_2 L (z 1) • ξ (z + !₂[0, L])) := by
          have heq : (fun z => gam2_2 L (z 1) • ξ (z + !₂[0, L])) =
              fun z => gam2_2 L (z 1) • ξ (z - !₂[0, -L]) := by
            funext z; have : z + !₂[0, L] = z - !₂[0, -L] := by ext j; fin_cases j <;> simp
            rw [this]
          rw [heq]
          exact isLocalSobolev_shiftCutoff (X_a := x₂₀.raw) (X_b := x₃₀.raw) rfl rfl k (-L)
            (contDiff_gam2_2 L) isOpen_Iio hgam2_supp
            (fun t ht s₀ => by simpa only [sub_neg_eq_add] using (hAg2_0 t ht.le).2.2 s₀) hξ.2.1
        refine ⟨hper, hloc, fun b => ?_⟩
        cases b with
        | true =>
          exact isFloerTail_of_zero_far (x := x₃₀) (m := k) hk4' le_rfl
            G.ms₃.choice true _ hper hloc (L / 2 + 1) fun y hy => by
              have h0 : gam2_2 L ((reflectAt true y) 1) = 0 :=
                gam2_2_zero_of_le (by simp only [reflectAt, ↓reduceIte]; linarith)
              simp only [h0, zero_smul]
        | false =>
          have hal := alongSet_change P₂.ms.choice c₂_src k hk4' le_rfl hξ
          exact isFloerTail_of_shift_far_any (x_a := x₂₀) (x_b := x₃₀) rfl rfl rfl
            hk4' le_rfl false HEq.rfl c₂_src G.ms₃.choice (heq_of_eq hc₂_src_false)
            (-L) (hal.2.2 false) hper hloc 1 fun y hy => by
              have h1 : gam2_2 L ((reflectAt false y) 1) = 1 :=
                gam2_2_one_of_le (by have : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
                                     rw [this]; linarith [Nat.cast_nonneg (α := ℝ) R₀])
              have hu := (hAg2_0 (-y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])).2.2 (y 0 : FloerTime)
              refine ⟨heq_of_eq ?_, heq_of_eq ?_⟩
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
                change x₃₀.raw.map.u ((y 0 : FloerTime), -y 1) =
                  x₂₀.raw.map.u (((y + !₂[0, -L]) 0 : FloerTime), -(y + !₂[0, -L]) 1)
                have h0b : (y + !₂[0, -L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
                have h1b : -(y + !₂[0, -L]) 1 = -y 1 + L := by change -(y 1 + -L) = -y 1 + L; ring
                rw [h0b, h1b]; exact hu
              · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, h1, one_smul]
                have hsh : reflectAt false y + !₂[0, L] = reflectAt false (y + !₂[0, -L]) := by
                  ext j; fin_cases j <;> simp [reflectAt, planeDir]; ring
                rw [hsh])
      (fun v f g u hf hg hu hmem_g => by
        have hae := sourceModel_rel_ae_eq P₂.ms hf hg
        have hsh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae
        exact G.ms₃.ae_rep u _ _ hu (by filter_upwards [hsh] with z hz; simp only [hz]) hmem_g)
    exact ⟨op, hop⟩

/-- Step 3: construct `PZ : (P₁.Y × P₂.Y) →L[ℝ] (P₁.Y × P₂.Y)` with `‖PZ‖ ≤ C_PZ k δ` and
`PZ = CutY ∘ GlueY`. -/
private theorem exists_twoPiece_PZ
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path)
    {R₀ : ℕ} (hR₁ : R₁ ≤ R₀) (hR₂ : R₂ ≤ R₀)
    {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (hp₁ : m₁₀.stage.path = (γ₁ 0).path) (hp₂ : m₂₀.stage.path = (γ₂ 0).path)
    (hSm₁ : IsSmoothEndConstantAt m₁₀ R₀) (hSm₂ : IsSmoothEndConstantAt m₂₀ R₀)
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀}
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (CutY₁ : G.Y₃ →ₗ[ℝ] P₁.Y) (CutY₂ : G.Y₃ →ₗ[ℝ] P₂.Y)
    (GlueY₁ : P₁.Y →ₗ[ℝ] G.Y₃) (GlueY₂ : P₂.Y →ₗ[ℝ] G.Y₃)
    (hCutY₁ : ∀ y η, G.mt₃.rel y η → P₁.mt.rel (CutY₁ y) (fun z => chi1_2 (z 1 + L) • η (z + !₂[0, L])))
    (hCutY₂ : ∀ y η, G.mt₃.rel y η → P₂.mt.rel (CutY₂ y) (fun z => chi2_2 (z 1 - L) • η (z - !₂[0, L])))
    (hGlueY₁ : ∀ u η, P₁.mt.rel u η → G.mt₃.rel (GlueY₁ u) (fun z => gam1_2 L (z 1) • η (z - !₂[0, L])))
    (hGlueY₂ : ∀ u η, P₂.mt.rel u η → G.mt₃.rel (GlueY₂ u) (fun z => gam2_2 L (z 1) • η (z + !₂[0, L]))) :
    ∃ PZ : (P₁.Y × P₂.Y) →L[ℝ] (P₁.Y × P₂.Y),
      ‖PZ‖ ≤ C_PZ k δ ∧
      ∀ u : P₁.Y × P₂.Y, PZ u = (CutY₁ (GlueY₁ u.1 + GlueY₂ u.2), CutY₂ (GlueY₁ u.1 + GlueY₂ u.2)) := by
  have hBstep_nn : 0 ≤ twoPieceStepBound k := twoPieceStepBound_nonneg k
  have hJ_end_12 : ∀ s₁ s₂ : ℝ, (R₀ : ℝ) < -s₁ → (R₀ : ℝ) < s₂ →
      m₂₀.stage.path.J s₂ = m₁₀.stage.path.J s₁ := fun s₁ s₂ hs₁ hs₂ => by
    rw [hp₁, hp₂]
    have hR₁' : (R₁ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₁
    have hR₂' : (R₂ : ℝ) ≤ (R₀ : ℝ) := Nat.cast_le.mpr hR₂
    rw [((γ₁ 0).left s₁ (by linarith)).2, ((γ₂ 0).right s₂ (by linarith)).2]
    exact (hm 0).symm
  have hJ_end_21 : ∀ s₁ s₂ : ℝ, (R₀ : ℝ) < s₁ → (R₀ : ℝ) < -s₂ →
      m₁₀.stage.path.J s₂ = m₂₀.stage.path.J s₁ := fun s₁ s₂ hs₁ hs₂ =>
    (hJ_end_12 s₂ s₁ hs₂ hs₁).symm
  have htube_12 : HEq (P₁.c.tube false) (P₂.c.tube true) := by rw [P₁.tube_false, P₂.tube_true]
  have htube_21 : HEq (P₂.c.tube true) (P₁.c.tube false) := htube_12.symm
  let diag1_fn : ℝ → ℝ := fun s => chi1_2 (s + L)
  have hdiag1_cd : ContDiff ℝ ∞ diag1_fn := contDiff_chi1_2.comp (contDiff_id.add contDiff_const)
  have hdiag1_1 : ∀ s : ℝ, |s| ≤ (R₀ : ℝ) + 2 → diag1_fn s = 1 := fun s hs =>
    chi1_2_one_of_le (by linarith [(abs_le.mp hs).1, Nat.cast_nonneg (α := ℝ) R₀])
  have hdiag1_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r diag1_fn s| ≤ twoPieceStepBound k := fun r hr s => by
    have heq : diag1_fn = fun t => stepUp (-1 / 2) (t - (-L)) := by funext t; simp [diag1_fn, chi1_2]
    rw [heq, iteratedDeriv_comp_sub_const]
    exact stepUp_iteratedDeriv_le_twoPieceStepBound k (-1 / 2) hr _
  let diag1 := diagAxisMulY P₁ diag1_fn hdiag1_cd hdiag1_1 hBstep_nn hdiag1_B
  have hdiag1_norm : ‖diag1.1‖ ≤ 1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) :=
    diagAxisMulY_norm_le P₁ diag1_fn hdiag1_cd hdiag1_1 hBstep_nn hdiag1_B
  let diag2_fn : ℝ → ℝ := fun s => chi2_2 (s - L)
  have hdiag2_cd : ContDiff ℝ ∞ diag2_fn := contDiff_chi2_2.comp (contDiff_id.sub contDiff_const)
  have hdiag2_1 : ∀ s : ℝ, |s| ≤ (R₀ : ℝ) + 2 → diag2_fn s = 1 := fun s hs =>
    chi2_2_one_of_le (by linarith [(abs_le.mp hs).2, Nat.cast_nonneg (α := ℝ) R₀])
  have hdiag2_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r diag2_fn s| ≤ twoPieceStepBound k := fun r hr s => by
    have heq : diag2_fn = fun t => stepDown (-1 / 2) (t - L) := by funext t; rfl
    rw [heq, iteratedDeriv_comp_sub_const]
    exact stepDown_iteratedDeriv_le_twoPieceStepBound k (-1 / 2) hr _
  let diag2 := diagAxisMulY P₂ diag2_fn hdiag2_cd hdiag2_1 hBstep_nn hdiag2_B
  have hdiag2_norm : ‖diag2.1‖ ≤ 1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) :=
    diagAxisMulY_norm_le P₂ diag2_fn hdiag2_cd hdiag2_1 hBstep_nn hdiag2_B
  let ψ12_out : ℝ → ℝ := fun s => chi1_2 (L - s) * gam2_2 L (L - s)
  have hψ12_cd : ContDiff ℝ ∞ ψ12_out :=
    (contDiff_chi1_2.comp (contDiff_const.sub contDiff_id)).mul
      ((contDiff_gam2_2 L).comp (contDiff_const.sub contDiff_id))
  have hψ12_supp : ∀ s : ℝ, s < L / 2 ∨ L + 1 / 2 < s → ψ12_out s = 0 := fun s hs => by
    rcases hs with h | h
    · have h0 : gam2_2 L (L - s) = 0 := gam2_2_zero_of_le (L := L) (by linarith)
      simp only [ψ12_out, h0, mul_zero]
    · have h0 : chi1_2 (L - s) = 0 := chi1_2_zero_of_le (by linarith)
      simp only [ψ12_out, h0, zero_mul]
  have hψ12_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ12_out s| ≤ twoPieceStepBound k := fun r hr s => by
    by_cases hs : s < L - 1 / 2
    · have hev : ψ12_out =ᶠ[𝓝 s] fun t => gam2_2 L (L - t) := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
        have h1 : chi1_2 (L - t) = 1 := chi1_2_one_of_le (by linarith [show t < L - 1 / 2 from ht])
        simp only [ψ12_out, h1, one_mul]
      rw [hev.iteratedDeriv_eq r, iteratedDeriv_comp_const_sub (gam2_2 L) L r s,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact stepDown_iteratedDeriv_le_twoPieceStepBound k (L / 2 - 1) hr _
    · have hs' : L / 2 + 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
      have hev : ψ12_out =ᶠ[𝓝 s] fun t => chi1_2 (L - t) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs'] with t ht
        have h1 : gam2_2 L (L - t) = 1 := gam2_2_one_of_le (L := L) (by linarith [show L / 2 + 1 < t from ht])
        simp only [ψ12_out, h1, mul_one]
      rw [hev.iteratedDeriv_eq r, iteratedDeriv_comp_const_sub chi1_2 L r s,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact stepUp_iteratedDeriv_le_twoPieceStepBound k (-1 / 2) hr _
  let cross12 := crossTailShiftY P₂ P₁ hSm₂ hSm₁ false rfl htube_21
    (fun s₁ s₂ h1 h2 => hJ_end_21 s₁ s₂ (by simpa using h1) (by simpa using h2))
    L (L / 2) (L + 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    ψ12_out hψ12_cd hψ12_supp
  have hcross12_norm : ‖cross12.1‖ ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) * Real.exp δ := by
    have h := crossTailShiftY_norm_le P₂ P₁ hSm₂ hSm₁ false rfl htube_21
      (fun s₁ s₂ h1 h2 => hJ_end_21 s₁ s₂ (by simpa using h1) (by simpa using h2))
      L (L / 2) (L + 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      ψ12_out hψ12_cd hψ12_supp hBstep_nn hψ12_B
    have hexp : 2 * δ * (L + 1 / 2 - L) = δ := by ring
    rwa [hexp] at h
  let ψ21_out : ℝ → ℝ := fun s => chi2_2 (s - L) * gam1_2 L (s - L)
  have hψ21_cd : ContDiff ℝ ∞ ψ21_out :=
    (contDiff_chi2_2.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_gam1_2 L).comp (contDiff_id.sub contDiff_const))
  have hψ21_supp : ∀ s : ℝ, s < L / 2 ∨ L + 1 / 2 < s → ψ21_out s = 0 := fun s hs => by
    rcases hs with h | h
    · have h0 : gam1_2 L (s - L) = 0 := gam1_2_zero_of_le (L := L) (by linarith)
      simp only [ψ21_out, h0, mul_zero]
    · have h0 : chi2_2 (s - L) = 0 := chi2_2_zero_of_le (by linarith)
      simp only [ψ21_out, h0, zero_mul]
  have hψ21_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ21_out s| ≤ twoPieceStepBound k := fun r hr s => by
    by_cases hs : s < L - 1 / 2
    · have hev : ψ21_out =ᶠ[𝓝 s] fun t => gam1_2 L (t - L) := by
        filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
        have h1 : chi2_2 (t - L) = 1 := chi2_2_one_of_le (by linarith [show t < L - 1 / 2 from ht])
        simp only [ψ21_out, h1, one_mul]
      rw [hev.iteratedDeriv_eq r, iteratedDeriv_comp_sub_const (gam1_2 L) L r s]
      exact stepUp_iteratedDeriv_le_twoPieceStepBound k (-L / 2) hr _
    · have hs' : L / 2 + 1 < s := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
      have hev : ψ21_out =ᶠ[𝓝 s] fun t => chi2_2 (t - L) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs'] with t ht
        have h1 : gam1_2 L (t - L) = 1 := gam1_2_one_of_le (L := L) (by linarith [show L / 2 + 1 < t from ht])
        simp only [ψ21_out, h1, mul_one]
      rw [hev.iteratedDeriv_eq r, iteratedDeriv_comp_sub_const chi2_2 L r s]
      exact stepDown_iteratedDeriv_le_twoPieceStepBound k (-1 / 2) hr _
  let cross21 := crossTailShiftY P₁ P₂ hSm₁ hSm₂ true rfl htube_12
    (fun s₁ s₂ h1 h2 => hJ_end_12 s₁ s₂ (by simpa using h1) (by simpa using h2))
    L (L / 2) (L + 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    ψ21_out hψ21_cd hψ21_supp
  have hcross21_norm : ‖cross21.1‖ ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) * Real.exp δ := by
    have h := crossTailShiftY_norm_le P₁ P₂ hSm₁ hSm₂ true rfl htube_12
      (fun s₁ s₂ h1 h2 => hJ_end_12 s₁ s₂ (by simpa using h1) (by simpa using h2))
      L (L / 2) (L + 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      ψ21_out hψ21_cd hψ21_supp hBstep_nn hψ21_B
    have hexp : 2 * δ * (L + 1 / 2 - L) = δ := by ring
    rwa [hexp] at h
  let PZ : (P₁.Y × P₂.Y) →L[ℝ] (P₁.Y × P₂.Y) :=
    ContinuousLinearMap.prod
      (diag1.1.comp (ContinuousLinearMap.fst ℝ P₁.Y P₂.Y) + cross12.1.comp (ContinuousLinearMap.snd ℝ P₁.Y P₂.Y))
      (cross21.1.comp (ContinuousLinearMap.fst ℝ P₁.Y P₂.Y) + diag2.1.comp (ContinuousLinearMap.snd ℝ P₁.Y P₂.Y))
  refine ⟨PZ, ?_, fun u => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (C_PZ_pos k δ).le fun u => ?_
    rw [Prod.norm_def]
    have h1 : ‖(PZ u).1‖ ≤ C_PZ k δ * ‖u‖ := by
      change ‖diag1.1 u.1 + cross12.1 u.2‖ ≤ C_PZ k δ * ‖u‖
      have ha := (diag1.1.le_opNorm u.1).trans
        (mul_le_mul hdiag1_norm (le_max_left ‖u.1‖ ‖u.2‖) (norm_nonneg _) (by positivity))
      have hb := (cross12.1.le_opNorm u.2).trans
        (mul_le_mul hcross12_norm (le_max_right ‖u.1‖ ‖u.2‖) (norm_nonneg _) (by positivity))
      calc ‖diag1.1 u.1 + cross12.1 u.2‖ ≤ ‖diag1.1 u.1‖ + ‖cross12.1 u.2‖ := norm_add_le _ _
        _ ≤ (1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k)) * ‖u‖ +
            ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) * Real.exp δ) * ‖u‖ := add_le_add ha hb
        _ = C_PZ k δ * ‖u‖ := by unfold C_PZ; ring
    have h2 : ‖(PZ u).2‖ ≤ C_PZ k δ * ‖u‖ := by
      change ‖cross21.1 u.1 + diag2.1 u.2‖ ≤ C_PZ k δ * ‖u‖
      have ha := (cross21.1.le_opNorm u.1).trans
        (mul_le_mul hcross21_norm (le_max_left ‖u.1‖ ‖u.2‖) (norm_nonneg _) (by positivity))
      have hb := (diag2.1.le_opNorm u.2).trans
        (mul_le_mul hdiag2_norm (le_max_right ‖u.1‖ ‖u.2‖) (norm_nonneg _) (by positivity))
      calc ‖cross21.1 u.1 + diag2.1 u.2‖ ≤ ‖cross21.1 u.1‖ + ‖diag2.1 u.2‖ := norm_add_le _ _
        _ ≤ ((k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k) * Real.exp δ) * ‖u‖ +
            (1 + (k : ℝ) * ((2 : ℝ) ^ (k - 1) * twoPieceStepBound k)) * ‖u‖ := add_le_add ha hb
        _ = C_PZ k δ * ‖u‖ := by unfold C_PZ; ring
    exact max_le h1 h2
  · obtain ⟨η₁, hη₁⟩ := P₁.mt.isRealization.exists_rep u.1
    obtain ⟨η₂, hη₂⟩ := P₂.mt.isRealization.exists_rep u.2
    let f₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₁
    let f₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₂
    have hG := G.mt₃.isRealization.rel_add _ _ _ _ (hGlueY₁ u.1 f₁ hη₁) (hGlueY₂ u.2 f₂ hη₂)
    have hC1 := hCutY₁ (GlueY₁ u.1 + GlueY₂ u.2) _ hG
    have hC2 := hCutY₂ (GlueY₁ u.1 + GlueY₂ u.2) _ hG
    have hPZ1 := P₁.mt.isRealization.rel_add _ _ _ _ (diag1.2 u.1 f₁ hη₁) (cross12.2 u.2 f₂ hη₂)
    have hPZ2 := P₂.mt.isRealization.rel_add _ _ _ _ (cross21.2 u.1 f₁ hη₁) (diag2.2 u.2 f₂ hη₂)
    refine Prod.ext (P₁.mt.rel_injective hPZ1 (targetModel_rel_of_ae P₁.mt hC1 ?_))
      (P₂.mt.rel_injective hPZ2 (targetModel_rel_of_ae P₂.mt hC2 ?_))
    · filter_upwards with z
      have hsh1 : (z + !₂[0, L]) - !₂[0, L] = z := add_sub_cancel_right z _
      have hsh2 : (z + !₂[0, L]) + !₂[0, L] = z - !₂[0, -(2 * L)] := by
        ext j; fin_cases j <;> simp; ring
      have h1z : (z + !₂[0, L]) 1 = z 1 + L := rfl
      have hprod : chi1_2 (z 1 + L) * gam1_2 L (z 1 + L) = chi1_2 (z 1 + L) := by
        by_cases h : z 1 + L ≤ -1 / 2
        · rw [chi1_2_zero_of_le h, zero_mul]
        · rw [gam1_2_one_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀]), mul_one]
      have hψ12_z : ψ12_out (-z 1) = chi1_2 (z 1 + L) * gam2_2 L (z 1 + L) := by
        simp only [ψ12_out, sub_neg_eq_add, add_comm]
      change chi1_2 (z 1 + L) • (gam1_2 L ((z + !₂[0, L]) 1) • f₁ ((z + !₂[0, L]) - !₂[0, L]) +
          gam2_2 L ((z + !₂[0, L]) 1) • f₂ ((z + !₂[0, L]) + !₂[0, L])) =
        diag1_fn (z 1) • f₁ z + ψ12_out (-z 1) • f₂ (z - !₂[0, -(2 * L)])
      rw [smul_add, smul_smul, smul_smul, h1z, hsh1, hsh2, hprod, hψ12_z]
    · filter_upwards with z
      have hsh1 : (z - !₂[0, L]) - !₂[0, L] = z - !₂[0, 2 * L] := by
        ext j; fin_cases j <;> simp; ring
      have hsh2 : (z - !₂[0, L]) + !₂[0, L] = z := sub_add_cancel z _
      have h1z : (z - !₂[0, L]) 1 = z 1 - L := rfl
      have hprod : chi2_2 (z 1 - L) * gam2_2 L (z 1 - L) = chi2_2 (z 1 - L) := by
        by_cases h : 1 / 2 ≤ z 1 - L
        · rw [chi2_2_zero_of_le h, zero_mul]
        · rw [gam2_2_one_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀]), mul_one]
      change chi2_2 (z 1 - L) • (gam1_2 L ((z - !₂[0, L]) 1) • f₁ ((z - !₂[0, L]) - !₂[0, L]) +
          gam2_2 L ((z - !₂[0, L]) 1) • f₂ ((z - !₂[0, L]) + !₂[0, L])) =
        ψ21_out (z 1) • f₁ (z - !₂[0, 2 * L]) + diag2_fn (z 1) • f₂ z
      rw [smul_add, smul_smul, smul_smul, h1z, hsh1, hsh2, hprod]

/-- Step 4: assemble `TwoPieceCutGlueOps` (including `Glue_Cut` and `L₃`). -/
theorem exists_twoPiece_cutGlueOps
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path)
    (hmap₁ : ∀ τ, (γ₁ τ).map = (γ₁ 0).map)
    (hmap₂ : ∀ τ, (γ₂ τ).map = (γ₂ 0).map)
    {R₀ : ℕ} (hR₁ : R₁ ≤ R₀) (hR₂ : R₂ ≤ R₀)
    {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (hp₁ : m₁₀.stage.path = (γ₁ 0).path) (hm₁ : m₁₀.stage.map = (γ₁ 0).map)
    (hp₂ : m₂₀.stage.path = (γ₂ 0).path) (hm₂ : m₂₀.stage.map = (γ₂ 0).map)
    (hSm₁ : IsSmoothEndConstantAt m₁₀ R₀) (hSm₂ : IsSmoothEndConstantAt m₂₀ R₀)
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    (hC₁_supp : ∀ a : Aux C₁₀.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₁₀.tgt.rel (C₁₀.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0)
    (hC₂_supp : ∀ a : Aux C₂₀.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₂₀.tgt.rel (C₂₀.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0)
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀) :
    Nonempty (TwoPieceCutGlueOps G) := by
  have hAg1_0 : ∀ s : ℝ, -L + (R₀ : ℝ) + 1 ≤ s →
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.H s =
        m₁₀.stage.includeData.1.raw.path.H (s - L) ∧
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.J s =
        m₁₀.stage.includeData.1.raw.path.J (s - L) ∧
      ∀ t : FloerTime,
        (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.map.u (t, s) =
          m₁₀.stage.includeData.1.raw.map.u (t, s - L) := fun s hs => by
    have h := twoPiece_agrees_piece1 γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂
      hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂ hL hd₀ 0 s hs
    exact ⟨by change _ = m₁₀.stage.path.H (s - L); rw [hp₁]; exact h.1,
           by change _ = m₁₀.stage.path.J (s - L); rw [hp₁]; exact h.2.1,
           fun t => by change _ = m₁₀.stage.map.u (t, s - L); rw [hm₁]; exact h.2.2 t⟩
  have hAg2_0 : ∀ s : ℝ, s ≤ L - (R₀ : ℝ) - 1 →
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.H s =
        m₂₀.stage.includeData.1.raw.path.H (s + L) ∧
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.path.J s =
        m₂₀.stage.includeData.1.raw.path.J (s + L) ∧
      ∀ t : FloerTime,
        (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.map.u (t, s) =
          m₂₀.stage.includeData.1.raw.map.u (t, s + L) := fun s hs => by
    have h := twoPiece_agrees_piece2 γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂
      hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂ hL hd₀ 0 s hs
    exact ⟨by change _ = m₂₀.stage.path.H (s + L); rw [hp₂]; exact h.1,
           by change _ = m₂₀.stage.path.J (s + L); rw [hp₂]; exact h.2.1,
           fun t => by change _ = m₂₀.stage.map.u (t, s + L); rw [hm₂]; exact h.2.2 t⟩
  obtain ⟨⟨CutY₁, hCutY₁⟩, ⟨CutY₂, hCutY₂⟩⟩ :=
    exists_twoPiece_cutY γ₁ γ₂ hm hSm₁ hSm₂ P₁ P₂ hL hL₁ hL₂ G hAg1_0 hAg2_0
  obtain ⟨⟨GlueY₁, hGlueY₁⟩, ⟨GlueY₂, hGlueY₂⟩, ⟨GlueW₁, hGlueW₁⟩, ⟨GlueW₂, hGlueW₂⟩⟩ :=
    exists_twoPiece_glueY_W γ₁ γ₂ hm hSm₁ hSm₂ P₁ P₂ hL hL₁ hL₂ G hAg1_0 hAg2_0
  obtain ⟨PZ, hPZ_norm, hPZ_eq⟩ :=
    exists_twoPiece_PZ γ₁ γ₂ hm hR₁ hR₂ hp₁ hp₂ hSm₁ hSm₂ P₁ P₂ hL hL₁ hL₂ G
      CutY₁ CutY₂ GlueY₁ GlueY₂ hCutY₁ hCutY₂ hGlueY₁ hGlueY₂
  have hGlue_Cut : ∀ y : G.Y₃, GlueY₁ (CutY₁ y) + GlueY₂ (CutY₂ y) = y := fun y => by
    obtain ⟨η, hη⟩ := G.mt₃.isRealization.exists_rep y
    have h1 := hGlueY₁ (CutY₁ y) _ (hCutY₁ y η hη)
    have h2 := hGlueY₂ (CutY₂ y) _ (hCutY₂ y η hη)
    have hsum := G.mt₃.isRealization.rel_add _ _ _ _ h1 h2
    refine G.mt₃.rel_injective (targetModel_rel_of_ae G.mt₃ hsum ?_) hη
    filter_upwards with z
    have hsh1 : (z - !₂[0, L]) + !₂[0, L] = z := sub_add_cancel z _
    have hsh2 : (z + !₂[0, L]) - !₂[0, L] = z := add_sub_cancel_right z _
    have h1a : (z - !₂[0, L]) 1 + L = z 1 := by change (z 1 - L) + L = z 1; ring
    have h1b : (z + !₂[0, L]) 1 - L = z 1 := by change (z 1 + L) - L = z 1; ring
    have hg1 : gam1_2 L (z 1) * chi1_2 (z 1) = chi1_2 (z 1) := by
      by_cases h : z 1 ≤ -1 / 2
      · rw [chi1_2_zero_of_le h, mul_zero]
      · rw [gam1_2_one_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀]), one_mul]
    have hg2 : gam2_2 L (z 1) * chi2_2 (z 1) = chi2_2 (z 1) := by
      by_cases h : 1 / 2 ≤ z 1
      · rw [chi2_2_zero_of_le h, mul_zero]
      · rw [gam2_2_one_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀]), one_mul]
    change gam1_2 L (z 1) • (chi1_2 ((z - !₂[0, L]) 1 + L) • η ((z - !₂[0, L]) + !₂[0, L])) +
      gam2_2 L (z 1) • (chi2_2 ((z + !₂[0, L]) 1 - L) • η ((z + !₂[0, L]) - !₂[0, L])) = η z
    rw [hsh1, hsh2, h1a, h1b, smul_smul, smul_smul, hg1, hg2, ← add_smul, chi_2_sum_one, one_smul]
  let GlueY : P₁.Y × P₂.Y →ₗ[ℝ] G.Y₃ :=
    GlueY₁.comp (LinearMap.fst ℝ P₁.Y P₂.Y) + GlueY₂.comp (LinearMap.snd ℝ P₁.Y P₂.Y)
  let L₃ : Aux (C₁₀.n + C₂₀.n) →ₗ[ℝ] G.Y₃ :=
    GlueY.comp ((P₁.L.prodMap P₂.L).comp (auxJoinEquiv C₁₀.n C₂₀.n).symm.toLinearMap)
  have hL₃_eq : ∀ a₁ a₂, L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) = GlueY₁ (P₁.L a₁) + GlueY₂ (P₂.L a₂) :=
    fun a₁ a₂ => by simp [L₃, GlueY]
  have hL₃_rep : ∀ (a₁ : Aux C₁₀.n) (a₂ : Aux C₂₀.n) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      P₁.mt.rel (P₁.L a₁) η₁ → P₂.mt.rel (P₂.L a₂) η₂ →
      G.mt₃.rel (L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)))
        (fun z => floerCut (z 1) • η₁ (z - !₂[0, L]) + floerCut (-z 1) • η₂ (z + !₂[0, L])) := by
    intro a₁ a₂ η₁ η₂ hη₁ hη₂
    rw [hL₃_eq]
    obtain ⟨η₁₀, hη₁₀, hsupp₁⟩ := hC₁_supp a₁
    obtain ⟨η₂₀, hη₂₀, hsupp₂⟩ := hC₂_supp a₂
    have hη₁₀' : P₁.mt.rel (P₁.L a₁) η₁₀ := by rw [P₁.L_eq a₁]; exact P₁.eY_comp _ _ hη₁₀
    have hη₂₀' : P₂.mt.rel (P₂.L a₂) η₂₀ := by rw [P₂.L_eq a₂]; exact P₂.eY_comp _ _ hη₂₀
    have hae₁ := targetModel_rel_ae_eq P₁.mt hη₁₀' hη₁
    have hae₂ := targetModel_rel_ae_eq P₂.mt hη₂₀' hη₂
    have hG := G.mt₃.isRealization.rel_add _ _ _ _ (hGlueY₁ (P₁.L a₁) η₁₀ hη₁₀') (hGlueY₂ (P₂.L a₂) η₂₀ hη₂₀')
    refine targetModel_rel_of_ae G.mt₃ hG ?_
    have hsh₁ := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hae₁
    have hsh₂ := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hae₂
    filter_upwards [hsh₁, hsh₂] with z hz₁ hz₂
    change gam1_2 L (z 1) • η₁₀ (z - !₂[0, L]) + gam2_2 L (z 1) • η₂₀ (z + !₂[0, L]) =
      floerCut (z 1) • η₁ (z - !₂[0, L]) + floerCut (-z 1) • η₂ (z + !₂[0, L])
    have hz₁' : η₁₀ (z - !₂[0, L]) = η₁ (z - !₂[0, L]) := by rwa [sub_eq_add_neg]
    have ht1 : gam1_2 L (z 1) • η₁₀ (z - !₂[0, L]) = floerCut (z 1) • η₁ (z - !₂[0, L]) := by
      rw [← hz₁']
      by_cases h : |(z - !₂[0, L]) 1| < (R₀ : ℝ)
      · have hz1_ge : (2 : ℝ) ≤ z 1 := by
          have : (z - !₂[0, L]) 1 = z 1 - L := rfl
          rw [this] at h; linarith [(abs_lt.mp h).1, Nat.cast_nonneg (α := ℝ) R₀]
        have hg1 : gam1_2 L (z 1) = 1 := gam1_2_one_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
        have hf1 : floerCut (z 1) = 1 := by
          unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [hg1, hf1]
      · rw [hsupp₁ _ (not_lt.mp h), smul_zero, smul_zero]
    have ht2 : gam2_2 L (z 1) • η₂₀ (z + !₂[0, L]) = floerCut (-z 1) • η₂ (z + !₂[0, L]) := by
      rw [← hz₂]
      by_cases h : |(z + !₂[0, L]) 1| < (R₀ : ℝ)
      · have hz2_le : z 1 ≤ -2 := by
          have : (z + !₂[0, L]) 1 = z 1 + L := rfl
          rw [this] at h; linarith [(abs_lt.mp h).2, Nat.cast_nonneg (α := ℝ) R₀]
        have hg2 : gam2_2 L (z 1) = 1 := gam2_2_one_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
        have hf2 : floerCut (-z 1) = 1 := by
          unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [hg2, hf2]
      · rw [hsupp₂ _ (not_lt.mp h), smul_zero, smul_zero]
    rw [ht1, ht2]
  have hL₃_away : ∀ a : Aux (C₁₀.n + C₂₀.n), ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      G.mt₃.rel (L₃ a) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := fun a => by
    let p_a := (auxJoinEquiv C₁₀.n C₂₀.n).symm a
    obtain ⟨η₁₀, hη₁₀, hsupp₁⟩ := hC₁_supp p_a.1
    obtain ⟨η₂₀, hη₂₀, hsupp₂⟩ := hC₂_supp p_a.2
    have hη₁₀' : P₁.mt.rel (P₁.L p_a.1) η₁₀ := by rw [P₁.L_eq]; exact P₁.eY_comp _ _ hη₁₀
    have hη₂₀' : P₂.mt.rel (P₂.L p_a.2) η₂₀ := by rw [P₂.L_eq]; exact P₂.eY_comp _ _ hη₂₀
    have hrel := hL₃_rep p_a.1 p_a.2 η₁₀ η₂₀ hη₁₀' hη₂₀'
    rw [LinearEquiv.apply_symm_apply] at hrel
    refine ⟨_, hrel, L + (R₀ : ℝ) + 1, fun y hy => ?_⟩
    have h1 : η₁₀ (y - !₂[0, L]) = 0 := hsupp₁ _ (by
      have hc : (y - !₂[0, L]) 1 = y 1 - L := rfl
      rw [hc]
      rcases le_abs.mp hy with h | h
      · exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (le_abs_self (y 1 - L))
      · exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (neg_le_abs (y 1 - L)))
    have h2 : η₂₀ (y + !₂[0, L]) = 0 := hsupp₂ _ (by
      have hc : (y + !₂[0, L]) 1 = y 1 + L := rfl
      rw [hc]
      rcases le_abs.mp hy with h | h
      · exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (le_abs_self (y 1 + L))
      · exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) R₀]) (neg_le_abs (y 1 + L)))
    simp only [h1, h2, smul_zero, add_zero]
  exact ⟨{
    CutY₁ := CutY₁, CutY₂ := CutY₂
    GlueY₁ := GlueY₁, GlueY₂ := GlueY₂
    GlueW₁ := GlueW₁, GlueW₂ := GlueW₂
    PZ := PZ, L₃ := L₃
    CutY₁_rep := hCutY₁, CutY₂_rep := hCutY₂
    GlueY₁_rep := hGlueY₁, GlueY₂_rep := hGlueY₂
    GlueW₁_rep := hGlueW₁, GlueW₂_rep := hGlueW₂
    Glue_Cut := hGlue_Cut
    PZ_eq := hPZ_eq, PZ_norm := hPZ_norm
    L₃_eq := hL₃_eq, L₃_rep := hL₃_rep, L₃_away := hL₃_away }⟩

end TwoPieceCutGlue

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
