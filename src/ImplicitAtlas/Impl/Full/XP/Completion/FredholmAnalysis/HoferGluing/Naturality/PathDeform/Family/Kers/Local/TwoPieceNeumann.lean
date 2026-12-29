import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TwoPieceCutGlue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

/-!
# Two-piece `L`-uniform Neumann right inverse and pregluing defect cut

Modular second half of the two-piece Neumann construction, built on `TwoPieceCutGlue`:
1. `twoPiece_T0_l2_bound`: approximate right inverse `T0` and its `L`-uniform `L²` bound.
2. `twoPiece_D3_comm`: shared weak-equation commutator formula for `D₃ τ` on any glued section
   `ψ₁(z 1) • ξ₁(z - !₂[0, L]) + ψ₂(z 1) • ξ₂(z + !₂[0, L])`.
3. `exists_twoPiece_EZ_neumann`: commutator cross-operators `(comm12_op, comm21_op)`, error
   `EZ τ = PZ ∘ Δ_diag τ + E_comm τ` with `L`-uniform bound, exact `CutY (A₃ τ (T0 u)) = PZ u + EZ τ u`,
   and Neumann surjectivity + `L`-uniform `L²`-bounded right inverse.
4. `twoPiece_preglue_defect_cut`: exact `CutY` pregluing defect formula on kernel elements.
5. `twoPiece_neumann_package`: combines all parts into the unified interface used by `OrthoFamily`
   and `KernelFamilyBuild`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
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

section TwoPieceNeumannParts

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

/-- Two `FloerStage`s with equal `path` and `map` induce equal `FloerOperatorDatum`s. -/
private theorem includeData_eq_of_path_map_eq {R_a R_b : ℕ}
    {s_a : FloerStage T p r k δ R_a} {s_b : FloerStage T p r k δ R_b}
    (hp : s_a.path = s_b.path) (hm : s_a.map = s_b.map) :
    s_a.includeData.1 = s_b.includeData.1 := by
  cases s_a; cases s_b; simp only at hp hm; subst hp; subst hm; rfl

/-- Integrability of `floerMetric` along a source model whose datum matches `m.stage.includeData.1`. -/
private theorem integrableOn_floerMetric_of_path_map_eq {R_b : ℕ}
    (s : FloerStage T p r k δ R_b)
    {W₃ : Type} [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]
    (ms₃ : FloerSourceModel s.includeData.1 W₃)
    (m : FloerModelledDatum T p r k δ)
    (hp : m.stage.path = s.path) (hm : m.stage.map = s.map)
    (w : W₃) (ξ : PlaneCoord → T.E) (hξ : ms₃.rel w ξ) :
    IntegrableOn (fun z => s.includeData.1.raw.floerMetric (z 1) (floerPoint m.stage.map z) (ξ z) (ξ z))
      fundStrip volume := by
  have hx : m.stage.includeData.1 = s.includeData.1 := includeData_eq_of_path_map_eq hp hm
  obtain ⟨e3, he3, _⟩ := FloerModels.proved.2.2.1 s.includeData.1 W₃ m.W ms₃ (hx ▸ m.src)
  obtain ⟨ξ', hξ'⟩ := m.src.isRealization.exists_rep (e3 w)
  have hrel' : (hx ▸ m.src : FloerSourceModel s.includeData.1 m.W).rel (e3 w) ξ' := by
    have hcast : ∀ {a b : FloerOperatorDatum} (hab : a = b) (sm : FloerSourceModel a m.W)
        (u : m.W) (f : FloerAlong a.raw) (g : FloerAlong b.raw),
        HEq f g → sm.rel u f → (hab ▸ sm : FloerSourceModel b m.W).rel u g := by
      rintro a _ rfl sm u f g hfg h; cases eq_of_heq hfg; exact h
    exact hcast hx m.src (e3 w) ξ' ξ' HEq.rfl hξ'
  have hae := sourceModel_rel_ae_eq (hx ▸ m.src) (he3 w ξ hξ) hrel'
  have hint' := HoferGluing.Preglue.floerMetric_integrableOn m (e3 w) (e3 w) ξ' ξ' hξ' hξ'
  exact hint'.congr_fun_ae (by
    filter_upwards [ae_restrict_of_ae hae] with z hz
    simp only [FloerCylinderInput.floerMetric, hz]
    change T.σ.omega (floerPoint m.stage.map z) (ξ' z) ((m.stage.path.J (z 1)).endo _ (ξ' z)) =
      T.σ.omega (floerPoint m.stage.map z) (ξ' z) ((s.path.J (z 1)).endo _ (ξ' z))
    rw [hp])

/-- Step A: approximate right inverse `T0` and its `L`-uniform `L²` bound. -/
private theorem twoPiece_T0_l2_bound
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
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (CG : TwoPieceCutGlueOps G)
    (I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n)) (C_I : ℝ) (hCI : 0 ≤ C_I)
    (hI_bd : ∀ (a₁ : Aux C₁₀.n) (a₂ : Aux C₂₀.n),
      I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) ≤
        C_I * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2))
    (u : P₁.Y × P₂.Y) (ξ : PlaneCoord → T.E)
    (hξ : G.ms₃.rel (CG.GlueW₁ (P₁.Q u.1).2 + CG.GlueW₂ (P₂.Q u.2).2) ξ) :
    let x₃₀ := (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1
    I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((P₁.Q u.1).1, (P₂.Q u.2).1))
      (auxJoinEquiv C₁₀.n C₂₀.n ((P₁.Q u.1).1, (P₂.Q u.2).1)) +
      (∫ z in fundStrip, x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z)) ≤
      ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * ‖u‖ ^ 2 := by
  intro x₃₀
  let x₁₀ := m₁₀.stage.includeData.1
  let x₂₀ := m₂₀.stage.includeData.1
  have hAg1_0 : ∀ s : ℝ, -L + (R₀ : ℝ) + 1 ≤ s →
      x₃₀.raw.path.H s = x₁₀.raw.path.H (s - L) ∧
      x₃₀.raw.path.J s = x₁₀.raw.path.J (s - L) ∧
      ∀ t : FloerTime, x₃₀.raw.map.u (t, s) = x₁₀.raw.map.u (t, s - L) := fun s hs => by
    have h := twoPiece_agrees_piece1 γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂
      hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂ hL hd₀ 0 s hs
    exact ⟨by change _ = m₁₀.stage.path.H (s - L); rw [hp₁]; exact h.1,
           by change _ = m₁₀.stage.path.J (s - L); rw [hp₁]; exact h.2.1,
           fun t => by change _ = m₁₀.stage.map.u (t, s - L); rw [hm₁]; exact h.2.2 t⟩
  have hAg2_0 : ∀ s : ℝ, s ≤ L - (R₀ : ℝ) - 1 →
      x₃₀.raw.path.H s = x₂₀.raw.path.H (s + L) ∧
      x₃₀.raw.path.J s = x₂₀.raw.path.J (s + L) ∧
      ∀ t : FloerTime, x₃₀.raw.map.u (t, s) = x₂₀.raw.map.u (t, s + L) := fun s hs => by
    have h := twoPiece_agrees_piece2 γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂
      hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂ hL hd₀ 0 s hs
    exact ⟨by change _ = m₂₀.stage.path.H (s + L); rw [hp₂]; exact h.1,
           by change _ = m₂₀.stage.path.J (s + L); rw [hp₂]; exact h.2.1,
           fun t => by change _ = m₂₀.stage.map.u (t, s + L); rw [hm₂]; exact h.2.2 t⟩
  let q₁ := P₁.Q u.1
  let q₂ := P₂.Q u.2
  obtain ⟨ξ₁, hξ₁⟩ := P₁.ms.isRealization.exists_rep q₁.2
  obtain ⟨ξ₂, hξ₂⟩ := P₂.ms.isRealization.exists_rep q₂.2
  have hsum := G.ms₃.isRealization.rel_add _ _ _ _ (CG.GlueW₁_rep q₁.2 ξ₁ hξ₁) (CG.GlueW₂_rep q₂.2 ξ₂ hξ₂)
  have hae := sourceModel_rel_ae_eq G.ms₃ hξ hsum
  have haux_le : I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n (q₁.1, q₂.1))
      (auxJoinEquiv C₁₀.n C₂₀.n (q₁.1, q₂.1)) ≤ C_I * (‖q₁.1‖ ^ 2 + ‖q₂.1‖ ^ 2) :=
    hI_bd q₁.1 q₂.1
  have hq₁_1 : ‖q₁.1‖ ≤ ‖P₁.Q‖ * ‖u‖ :=
    (le_max_left ‖q₁.1‖ ‖q₁.2‖).trans ((P₁.Q.le_opNorm u.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left ‖u.1‖ ‖u.2‖) (norm_nonneg _)))
  have hq₁_2 : ‖q₁.2‖ ≤ ‖P₁.Q‖ * ‖u‖ :=
    (le_max_right ‖q₁.1‖ ‖q₁.2‖).trans ((P₁.Q.le_opNorm u.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left ‖u.1‖ ‖u.2‖) (norm_nonneg _)))
  have hq₂_1 : ‖q₂.1‖ ≤ ‖P₂.Q‖ * ‖u‖ :=
    (le_max_left ‖q₂.1‖ ‖q₂.2‖).trans ((P₂.Q.le_opNorm u.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right ‖u.1‖ ‖u.2‖) (norm_nonneg _)))
  have hq₂_2 : ‖q₂.2‖ ≤ ‖P₂.Q‖ * ‖u‖ :=
    (le_max_right ‖q₂.1‖ ‖q₂.2‖).trans ((P₂.Q.le_opNorm u.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right ‖u.1‖ ‖u.2‖) (norm_nonneg _)))
  let f₁ : PlaneCoord → ℝ := fun z =>
    x₁₀.raw.floerMetric (z 1) (floerPoint m₁₀.stage.map z) (ξ₁ z) (ξ₁ z)
  let f₂ : PlaneCoord → ℝ := fun z =>
    x₂₀.raw.floerMetric (z 1) (floerPoint m₂₀.stage.map z) (ξ₂ z) (ξ₂ z)
  have hf₁_int : IntegrableOn f₁ fundStrip volume := by
    obtain ⟨ξ₁', hξ₁'⟩ := m₁₀.src.isRealization.exists_rep (P₁.eW.symm q₁.2)
    have hrel' : P₁.ms.rel q₁.2 ξ₁' := by
      have hc := P₁.eW_comp (P₁.eW.symm q₁.2) ξ₁' hξ₁'
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hae1 := sourceModel_rel_ae_eq P₁.ms hξ₁ hrel'
    have hint' := HoferGluing.Preglue.floerMetric_integrableOn m₁₀
      (P₁.eW.symm q₁.2) (P₁.eW.symm q₁.2) ξ₁' ξ₁' hξ₁' hξ₁'
    exact hint'.congr_fun_ae (by filter_upwards [ae_restrict_of_ae hae1] with z hz; simp only [f₁, hz]; rfl)
  have hf₂_int : IntegrableOn f₂ fundStrip volume := by
    obtain ⟨ξ₂', hξ₂'⟩ := m₂₀.src.isRealization.exists_rep (P₂.eW.symm q₂.2)
    have hrel' : P₂.ms.rel q₂.2 ξ₂' := by
      have hc := P₂.eW_comp (P₂.eW.symm q₂.2) ξ₂' hξ₂'
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hae2 := sourceModel_rel_ae_eq P₂.ms hξ₂ hrel'
    have hint' := HoferGluing.Preglue.floerMetric_integrableOn m₂₀
      (P₂.eW.symm q₂.2) (P₂.eW.symm q₂.2) ξ₂' ξ₂' hξ₂' hξ₂'
    exact hint'.congr_fun_ae (by filter_upwards [ae_restrict_of_ae hae2] with z hz; simp only [f₂, hz]; rfl)
  have hd₀_path : d₀.glued.stage.path = (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).path := by
    have hH : d₀.glued.stage.path.H = (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.H := by
      funext s; change d₀.glued.stage.path.H s = gluedStageH (γ₁ 0) (γ₂ 0) L s
      unfold gluedStageH
      split_ifs with hs
      · rw [(hd₀.2.2.2.1 s hs).1, hp₁]
      · rw [(hd₀.2.2.2.2.1 s (le_of_not_ge hs)).1, hp₂]
    have hJ : d₀.glued.stage.path.J = (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.J := by
      funext s; change d₀.glued.stage.path.J s = gluedStageJ (γ₁ 0) (γ₂ 0) L s
      unfold gluedStageJ
      split_ifs with hs
      · rw [(hd₀.2.2.2.1 s hs).2, hp₁]
      · rw [(hd₀.2.2.2.2.1 s (le_of_not_ge hs)).2, hp₂]
    have hplus : d₀.glued.stage.path.plus = (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.plus := by
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp d₀.glued.stage.path.atPlus
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.atPlus
      have h1 := (hM₁ (max M₁ M₂) (le_max_left _ _)).2
      have h2 := (hM₂ (max M₁ M₂) (le_max_right _ _)).2
      rw [← h1, ← h2, hJ]
    have hminus : d₀.glued.stage.path.minus = (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.minus := by
      obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp d₀.glued.stage.path.atMinus
      obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.atMinus
      have h1 := (hM₁ (min M₁ M₂) (min_le_left _ _)).2
      have h2 := (hM₂ (min M₁ M₂) (min_le_right _ _)).2
      rw [← h1, ← h2, hJ]
    cases hpd : d₀.glued.stage.path
    cases hpg : (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path
    rw [hpd, hpg] at hH hJ hplus hminus
    simp only [FloerCylinderPath.mk.injEq]
    exact ⟨hH, hJ, hminus, hplus⟩
  have hg_int : IntegrableOn (fun z =>
      x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z))
      fundStrip volume :=
    integrableOn_floerMetric_of_path_map_eq
      (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted)
      G.ms₃ d₀.glued hd₀_path rfl (CG.GlueW₁ q₁.2 + CG.GlueW₂ q₂.2) ξ hξ
  have hshift_int : ∀ (f : PlaneCoord → ℝ) (c : ℝ),
      IntegrableOn f fundStrip volume →
      IntegrableOn (fun z => f (z - !₂[0, c])) fundStrip volume ∧
      (∫ z in fundStrip, f (z - !₂[0, c])) = ∫ z in fundStrip, f z := fun f c hf => by
    have hmp : MeasurePreserving (fun z : PlaneCoord => z - !₂[0, c]) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-!₂[0, c])
    have hpre : (fun z : PlaneCoord => z - !₂[0, c]) ⁻¹' fundStrip = fundStrip := by
      ext z; change (0 ≤ z 0 - 0 ∧ z 0 - 0 < 1) ↔ (0 ≤ z 0 ∧ z 0 < 1); simp
    have hmp_res : MeasurePreserving (fun z : PlaneCoord => z - !₂[0, c])
        (volume.restrict fundStrip) (volume.restrict fundStrip) := by
      have h := hmp.restrict_preimage measurableSet_fundStrip
      rwa [hpre] at h
    have hemb : MeasurableEmbedding (fun z : PlaneCoord => z - !₂[0, c]) :=
      (Homeomorph.subRight (!₂[0, c] : PlaneCoord)).measurableEmbedding
    exact ⟨(hmp_res.integrable_comp_emb hemb).mpr hf, hmp_res.integral_comp hemb f⟩
  have hf₁_sh := hshift_int f₁ L hf₁_int
  have hf₂_sh := hshift_int f₂ (-L) hf₂_int
  have hf₂_sh_eq : (fun z : PlaneCoord => f₂ (z - !₂[0, -L])) = fun z => f₂ (z + !₂[0, L]) := by
    funext z; have : z - !₂[0, -L] = z + !₂[0, L] := by ext j; fin_cases j <;> simp
    rw [this]
  rw [hf₂_sh_eq] at hf₂_sh
  have hpt_le : ∀ᵐ z ∂volume.restrict fundStrip,
      x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z) ≤
        2 * f₁ (z - !₂[0, L]) + 2 * f₂ (z + !₂[0, L]) := by
    filter_upwards [ae_restrict_of_ae hae] with z hz
    rw [hz]
    let v₁ : T.E := gam1_2 L (z 1) • ξ₁ (z - !₂[0, L])
    let v₂ : T.E := gam2_2 L (z 1) • ξ₂ (z + !₂[0, L])
    have hadd := floerMetric_add_sq_le x₃₀.raw (z 1) (floerPoint d₀.glued.stage.map z) v₁ v₂
    have hv₁_le : x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) v₁ v₁ ≤
        f₁ (z - !₂[0, L]) := by
      by_cases h1 : -L + (R₀ : ℝ) + 1 ≤ z 1
      · have hA := hAg1_0 (z 1) h1
        have hpt : floerPoint d₀.glued.stage.map z = floerPoint m₁₀.stage.map (z - !₂[0, L]) := by
          change d₀.glued.stage.map.u ((z 0 : FloerTime), z 1) =
            m₁₀.stage.map.u (((z - !₂[0, L]) 0 : FloerTime), (z - !₂[0, L]) 1)
          have h0 : (z - !₂[0, L]) 0 = z 0 := by change z 0 - 0 = z 0; ring
          have h1z : (z - !₂[0, L]) 1 = z 1 - L := rfl
          rw [h0, h1z]; exact hA.2.2 _
        have hmet : x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) v₁ v₁ =
            (gam1_2 L (z 1)) ^ 2 * f₁ (z - !₂[0, L]) := by
          unfold FloerCylinderInput.floerMetric
          change T.σ.omega (floerPoint d₀.glued.stage.map z) (gam1_2 L (z 1) • ξ₁ (z - !₂[0, L]))
            ((x₃₀.raw.path.J (z 1)).endo (floerPoint d₀.glued.stage.map z)
              (gam1_2 L (z 1) • ξ₁ (z - !₂[0, L]))) = _
          rw [hpt, _root_.map_smul, LinearMap.smul_apply, _root_.map_smul,
            _root_.map_smul, smul_eq_mul, smul_eq_mul, hA.2.1]
          change gam1_2 L (z 1) * (gam1_2 L (z 1) * f₁ (z - !₂[0, L])) = _
          ring
        rw [hmet]
        have hgsq : (gam1_2 L (z 1)) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ gam1_2 L (z 1) := stepUp_nonneg _ _
          have h1' : gam1_2 L (z 1) ≤ 1 := stepUp_le_one _ _
          nlinarith
        have hf1_nn : 0 ≤ f₁ (z - !₂[0, L]) := floerMetric_nonneg' _ _ _ _
        nlinarith
      · have h0 : gam1_2 L (z 1) = 0 := gam1_2_zero_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
        have hv0 : v₁ = 0 := by simp [v₁, h0]
        rw [hv0]; simp only [FloerCylinderInput.floerMetric, map_zero, ContinuousLinearMap.zero_apply]
        exact floerMetric_nonneg' _ _ _ _
    have hv₂_le : x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) v₂ v₂ ≤
        f₂ (z + !₂[0, L]) := by
      by_cases h2 : z 1 ≤ L - (R₀ : ℝ) - 1
      · have hA := hAg2_0 (z 1) h2
        have hpt : floerPoint d₀.glued.stage.map z = floerPoint m₂₀.stage.map (z + !₂[0, L]) := by
          change d₀.glued.stage.map.u ((z 0 : FloerTime), z 1) =
            m₂₀.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
          have h0 : (z + !₂[0, L]) 0 = z 0 := by change z 0 + 0 = z 0; ring
          have h1z : (z + !₂[0, L]) 1 = z 1 + L := rfl
          rw [h0, h1z]; exact hA.2.2 _
        have hmet : x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) v₂ v₂ =
            (gam2_2 L (z 1)) ^ 2 * f₂ (z + !₂[0, L]) := by
          unfold FloerCylinderInput.floerMetric
          change T.σ.omega (floerPoint d₀.glued.stage.map z) (gam2_2 L (z 1) • ξ₂ (z + !₂[0, L]))
            ((x₃₀.raw.path.J (z 1)).endo (floerPoint d₀.glued.stage.map z)
              (gam2_2 L (z 1) • ξ₂ (z + !₂[0, L]))) = _
          rw [hpt, _root_.map_smul, LinearMap.smul_apply, _root_.map_smul,
            _root_.map_smul, smul_eq_mul, smul_eq_mul, hA.2.1]
          change gam2_2 L (z 1) * (gam2_2 L (z 1) * f₂ (z + !₂[0, L])) = _
          ring
        rw [hmet]
        have hgsq : (gam2_2 L (z 1)) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ gam2_2 L (z 1) := stepDown_nonneg _ _
          have h1' : gam2_2 L (z 1) ≤ 1 := stepDown_le_one _ _
          nlinarith
        have hf2_nn : 0 ≤ f₂ (z + !₂[0, L]) := floerMetric_nonneg' _ _ _ _
        nlinarith
      · have h0 : gam2_2 L (z 1) = 0 := gam2_2_zero_of_le (L := L) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
        have hv0 : v₂ = 0 := by simp [v₂, h0]
        rw [hv0]; simp only [FloerCylinderInput.floerMetric, map_zero, ContinuousLinearMap.zero_apply]
        exact floerMetric_nonneg' _ _ _ _
    change x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (v₁ + v₂) (v₁ + v₂) ≤
      2 * f₁ (z - !₂[0, L]) + 2 * f₂ (z + !₂[0, L])
    linarith
  have hint_le : (∫ z in fundStrip,
      x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z)) ≤
      2 * (P₁.C_L2 * ‖q₁.2‖ ^ 2) + 2 * (P₂.C_L2 * ‖q₂.2‖ ^ 2) := by
    calc (∫ z in fundStrip, x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z))
        ≤ ∫ z in fundStrip, (2 * f₁ (z - !₂[0, L]) + 2 * f₂ (z + !₂[0, L])) :=
          integral_mono_ae hg_int ((hf₁_sh.1.const_mul 2).add (hf₂_sh.1.const_mul 2)) hpt_le
      _ = 2 * (∫ z in fundStrip, f₁ (z - !₂[0, L])) + 2 * (∫ z in fundStrip, f₂ (z + !₂[0, L])) := by
          rw [integral_add (hf₁_sh.1.const_mul 2) (hf₂_sh.1.const_mul 2),
            MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_left]
      _ = 2 * (∫ z in fundStrip, f₁ z) + 2 * (∫ z in fundStrip, f₂ z) := by
          rw [hf₁_sh.2, hf₂_sh.2]
      _ ≤ 2 * (P₁.C_L2 * ‖q₁.2‖ ^ 2) + 2 * (P₂.C_L2 * ‖q₂.2‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (P₁.l2_le q₁.2 ξ₁ hξ₁) (by norm_num))
            (mul_le_mul_of_nonneg_left (P₂.l2_le q₂.2 ξ₂ hξ₂) (by norm_num))
  have hq11_sq : ‖q₁.1‖ ^ 2 ≤ ‖P₁.Q‖ ^ 2 * ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hq₁_1 2; rwa [mul_pow] at this
  have hq12_sq : ‖q₁.2‖ ^ 2 ≤ ‖P₁.Q‖ ^ 2 * ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hq₁_2 2; rwa [mul_pow] at this
  have hq21_sq : ‖q₂.1‖ ^ 2 ≤ ‖P₂.Q‖ ^ 2 * ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hq₂_1 2; rwa [mul_pow] at this
  have hq22_sq : ‖q₂.2‖ ^ 2 ≤ ‖P₂.Q‖ ^ 2 * ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hq₂_2 2; rwa [mul_pow] at this
  have hC1 : 0 ≤ P₁.C_L2 := P₁.C_L2_nonneg
  have hC2 : 0 ≤ P₂.C_L2 := P₂.C_L2_nonneg
  have hsum_bd : C_I * (‖q₁.1‖ ^ 2 + ‖q₂.1‖ ^ 2) +
      (2 * (P₁.C_L2 * ‖q₁.2‖ ^ 2) + 2 * (P₂.C_L2 * ‖q₂.2‖ ^ 2)) ≤
      ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * ‖u‖ ^ 2 := by
    have h1 : C_I * (‖q₁.1‖ ^ 2 + ‖q₂.1‖ ^ 2) ≤ C_I * (‖P₁.Q‖ ^ 2 * ‖u‖ ^ 2 + ‖P₂.Q‖ ^ 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hq11_sq hq21_sq) hCI
    have h2 : 2 * (P₁.C_L2 * ‖q₁.2‖ ^ 2) ≤ 2 * (P₁.C_L2 * (‖P₁.Q‖ ^ 2 * ‖u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq12_sq hC1) (by norm_num)
    have h3 : 2 * (P₂.C_L2 * ‖q₂.2‖ ^ 2) ≤ 2 * (P₂.C_L2 * (‖P₂.Q‖ ^ 2 * ‖u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq22_sq hC2) (by norm_num)
    have h4 : 0 ≤ 2 * P₁.C_L2 * ‖P₂.Q‖ ^ 2 * ‖u‖ ^ 2 := by positivity
    have h5 : 0 ≤ 2 * P₂.C_L2 * ‖P₁.Q‖ ^ 2 * ‖u‖ ^ 2 := by positivity
    linarith
  linarith

/-- `IsLocalSobolev k` transfers across `FloerStage`s sharing the same cylinder map. -/
private theorem isLocalSobolev_of_map_eq {p' q' : FloerEnd T} {R_a R_b : ℕ}
    {s_a : FloerStage T p' q' k δ R_a} {s_b : FloerStage T p' q' k δ R_b}
    (hmap : s_a.map = s_b.map) {ξ : PlaneCoord → T.E}
    (h : s_b.includeData.1.raw.IsLocalSobolev k ξ) :
    s_a.includeData.1.raw.IsLocalSobolev k ξ := by
  cases s_a; cases s_b; simp only at hmap; subst hmap
  intro P j
  exact h
    { base := P.base, dim := P.dim, frame := P.frame, region := P.region,
      isOpen_region := P.isOpen_region, isCompact_closure := P.isCompact_closure,
      inPatch := P.inPatch } j

/-- Step B: shared weak-equation commutator formula for `D₃ τ` applied to any glued section
`ψ₁(z 1) • ξ₁(z - !₂[0, L]) + ψ₂(z 1) • ξ₂(z + !₂[0, L])`. -/
private theorem twoPiece_D3_comm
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
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (τ : unitInterval) (ψ₁ ψ₂ : ℝ → ℝ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂)
    (hs₁ : tsupport ψ₁ ⊆ Set.Ioi (-L + (R₀ : ℝ) + 1))
    (hs₂ : tsupport ψ₂ ⊆ Set.Iio (L - (R₀ : ℝ) - 1))
    (hds₁ : ∀ s : ℝ, deriv ψ₁ s ≠ 0 → s - L < -2)
    (hds₂ : ∀ s : ℝ, deriv ψ₂ s ≠ 0 → 2 < s + L)
    (w₁ : P₁.W) (w₂ : P₂.W) (w₃ : G.W₃)
    (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E)
    (η₁ η₂ η₃ ηK₁ ηK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hξ₁ : P₁.ms.rel w₁ ξ₁) (hξ₂ : P₂.ms.rel w₂ ξ₂) (hξ₃ : G.ms₃.rel w₃ ξ₃)
    (hae_ξ : AEEqOnPlane ξ₃ (fun z => ψ₁ (z 1) • ξ₁ (z - !₂[0, L]) + ψ₂ (z 1) • ξ₂ (z + !₂[0, L])))
    (hη₁ : P₁.mt.rel (G.D₁ τ w₁) η₁) (hη₂ : P₂.mt.rel (G.D₂ τ w₂) η₂) (hη₃ : G.mt₃.rel (G.D₃ τ w₃) η₃)
    (hηK₁ : P₁.mt.rel (G.K₁ τ w₁) ηK₁) (hηK₂ : P₂.mt.rel (G.K₂ τ w₂) ηK₂) :
    AEEqOnPlane η₃ (fun z =>
      ψ₁ (z 1) • η₁ (z - !₂[0, L]) + ψ₂ (z 1) • η₂ (z + !₂[0, L]) +
      (-deriv ψ₁ (z 1)) • ηK₁ (z - !₂[0, L]) + deriv ψ₂ (z 1) • ηK₂ (z + !₂[0, L])) := by
  let x₁₀ := m₁₀.stage.includeData.1
  let x₂₀ := m₂₀.stage.includeData.1
  let x₁τ := (γ₁ τ).includeData.1
  let x₂τ := (γ₂ τ).includeData.1
  let x₃τ := (gluedStage (γ₁ τ) (γ₂ τ) (hm τ) L hL₁ hL₂
    d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1
  have hAg1 := fun s hs => twoPiece_agrees_piece1 γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂
    hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂ hL hd₀ τ s hs
  have hAg2 := fun s hs => twoPiece_agrees_piece2 γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂
    hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂ hL hd₀ τ s hs
  obtain ⟨C₁⟩ := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.leviCivita_exists_unique x₁τ.raw).1
  obtain ⟨C₂⟩ := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.leviCivita_exists_unique x₂τ.raw).1
  obtain ⟨C₃⟩ := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.leviCivita_exists_unique x₃τ.raw).1
  have hweq₁ := G.D₁_weak τ w₁ ξ₁ η₁ hξ₁ hη₁ C₁
  have hweq₂ := G.D₂_weak τ w₂ ξ₂ η₂ hξ₂ hη₂ C₂
  have hweq₃ := G.D₃_weak τ w₃ ξ₃ η₃ hξ₃ hη₃ C₃
  have hξ₁_loc : x₁τ.raw.IsLocalSobolev x₁τ.raw.k ξ₁ :=
    isLocalSobolev_of_map_eq (s_a := γ₁ τ) (s_b := m₁₀.stage)
      (by rw [hm₁]; exact hmap₁ τ) (P₁.ms.isRealization.rep_mem w₁ ξ₁ hξ₁).2.1
  have hξ₂_loc : x₂τ.raw.IsLocalSobolev x₂τ.raw.k ξ₂ :=
    isLocalSobolev_of_map_eq (s_a := γ₂ τ) (s_b := m₂₀.stage)
      (by rw [hm₂]; exact hmap₂ τ) (P₂.ms.isRealization.rep_mem w₂ ξ₂ hξ₂).2.1
  have hsh1 := floerWeakEquation_shiftCutoff (x_a := x₁τ) (x_b := x₃τ) rfl C₁ C₃ L
    hψ₁ isOpen_Ioi hs₁
    (fun s hs => by
      have h := hAg1 s (le_of_lt hs)
      exact ⟨heq_of_eq h.1, heq_of_eq h.2.1, fun t => heq_of_eq (h.2.2 t)⟩)
    hξ₁_loc le_rfl hweq₁
  have hsh2 := floerWeakEquation_shiftCutoff (x_a := x₂τ) (x_b := x₃τ) rfl C₂ C₃ (-L)
    hψ₂ isOpen_Iio hs₂
    (fun s hs => by
      have h := hAg2 s (le_of_lt hs)
      exact ⟨heq_of_eq (by simpa only [sub_neg_eq_add] using h.1),
             heq_of_eq (by simpa only [sub_neg_eq_add] using h.2.1),
             fun t => heq_of_eq (by simpa only [sub_neg_eq_add] using h.2.2 t)⟩)
    hξ₂_loc le_rfl hweq₂
  have hadd_weq := floerWeakEquation_add' C₃ hsh1 hsh2
  have hae_ξ' : AEEqOnPlane ξ₃
      (fun z => ψ₁ (z 1) • ξ₁ (z - !₂[0, L]) + ψ₂ (z 1) • ξ₂ (z - !₂[0, -L])) := by
    filter_upwards [hae_ξ] with z hz
    have hsub : z - !₂[0, -L] = z + !₂[0, L] := by ext j; fin_cases j <;> simp
    rw [hsub]; exact hz
  have hae_tr := floerWeakEquation_unique_ae' C₃ hae_ξ' hweq₃ hadd_weq
  have haeK₁ := targetModel_rel_ae_eq P₁.mt hηK₁ (G.K₁_rep τ w₁ ξ₁ hξ₁)
  have haeK₂ := targetModel_rel_ae_eq P₂.mt hηK₂ (G.K₂_rep τ w₂ ξ₂ hξ₂)
  have hshK₁ := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae haeK₁
  have hshK₂ := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae haeK₂
  filter_upwards [hae_tr, hshK₁, hshK₂] with z hz hzK₁ hzK₂
  have hsub : z - !₂[0, -L] = z + !₂[0, L] := by ext j; fin_cases j <;> simp
  have hzK₁' : ηK₁ (z - !₂[0, L]) = deriv absSmooth (z 1 - L) •
      ((G.σt₁ τ (z - !₂[0, L])).symm.toContinuousLinearMap.comp
        (commForm x₁τ.raw id ξ₁ (z - !₂[0, L]))) := by
    rw [sub_eq_add_neg]; exact hzK₁
  have hzK₂' : ηK₂ (z + !₂[0, L]) = deriv absSmooth (z 1 + L) •
      ((G.σt₂ τ (z + !₂[0, L])).symm.toContinuousLinearMap.comp
        (commForm x₂τ.raw id ξ₂ (z + !₂[0, L]))) := hzK₂
  ext v
  have hv : η₃ z v =
      ψ₁ (z 1) • (G.σt₃ τ z).symm (G.σt₁ τ (z - !₂[0, L]) (η₁ (z - !₂[0, L]) v)) +
      (G.σt₃ τ z).symm (commForm x₃τ.raw ψ₁ (fun y => ξ₁ (y - !₂[0, L])) z v) +
      (ψ₂ (z 1) • (G.σt₃ τ z).symm (G.σt₂ τ (z + !₂[0, L]) (η₂ (z + !₂[0, L]) v)) +
      (G.σt₃ τ z).symm (commForm x₃τ.raw ψ₂ (fun y => ξ₂ (y - !₂[0, -L])) z v)) := by
    have h1 := congrArg (fun M : PlaneCoord →L[ℝ] T.E => (G.σt₃ τ z).symm (M v)) hz
    dsimp only at h1
    change (G.σt₃ τ z).symm ((G.σt₃ τ z) (η₃ z v)) = _ at h1
    rw [(G.σt₃ τ z).symm_apply_apply] at h1
    have hadd1 : ∀ (A B : PlaneCoord →L[ℝ] T.E), (A + B) v = A v + B v := fun _ _ => rfl
    have hsm1 : ∀ (c : ℝ) (A : PlaneCoord →L[ℝ] T.E), (c • A) v = c • A v := fun _ _ => rfl
    rw [hadd1, hadd1, hadd1, hsm1, hsm1, map_add, map_add, map_add,
      _root_.map_smul, _root_.map_smul, hsub] at h1
    exact h1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  rw [hv]
  have ht1 : ψ₁ (z 1) • (G.σt₃ τ z).symm (G.σt₁ τ (z - !₂[0, L]) (η₁ (z - !₂[0, L]) v)) =
      ψ₁ (z 1) • η₁ (z - !₂[0, L]) v := by
    by_cases h0 : ψ₁ (z 1) = 0
    · simp [h0]
    · have hm' := hs₁ (subset_closure h0)
      rw [G.σt₃_eq₁ τ z (le_of_lt hm'), ContinuousLinearEquiv.symm_apply_apply]
  have ht2 : ψ₂ (z 1) • (G.σt₃ τ z).symm (G.σt₂ τ (z + !₂[0, L]) (η₂ (z + !₂[0, L]) v)) =
      ψ₂ (z 1) • η₂ (z + !₂[0, L]) v := by
    by_cases h0 : ψ₂ (z 1) = 0
    · simp [h0]
    · have hm' := hs₂ (subset_closure h0)
      rw [G.σt₃_eq₂ τ z (le_of_lt hm'), ContinuousLinearEquiv.symm_apply_apply]
  have hc1 : (G.σt₃ τ z).symm (commForm x₃τ.raw ψ₁ (fun y => ξ₁ (y - !₂[0, L])) z v) =
      (-deriv ψ₁ (z 1)) • ηK₁ (z - !₂[0, L]) v := by
    by_cases h0 : deriv ψ₁ (z 1) = 0
    · rw [commForm_eq_deriv_smul_id, h0, zero_smul, ContinuousLinearMap.zero_apply,
        map_zero, neg_zero, zero_smul]
    · have hts : z 1 ∈ tsupport ψ₁ := by
        by_contra hnt
        have hev : ψ₁ =ᶠ[𝓝 (z 1)] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnt] with s hs
          exact image_eq_zero_of_nmem_tsupport hs
        exact h0 (by rw [hev.deriv_eq]; exact deriv_const (z 1) (0 : ℝ))
      have hm' := hs₁ hts
      have hA := hAg1 (z 1) (le_of_lt hm')
      have hcm : commForm x₃τ.raw ψ₁ (fun y => ξ₁ (y - !₂[0, L])) z =
          deriv ψ₁ (z 1) • commForm x₁τ.raw id ξ₁ (z - !₂[0, L]) := by
        rw [commForm_eq_deriv_smul_id]
        congr 1
        ext w
        simp only [commForm, deriv_id, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply]
        have hlift : x₃τ.raw.liftMap z = x₁τ.raw.liftMap (z - !₂[0, L]) := by
          change x₃τ.raw.map.u ((z 0 : FloerTime), z 1) =
            x₁τ.raw.map.u (((z - !₂[0, L]) 0 : FloerTime), (z - !₂[0, L]) 1)
          have h0z : (z - !₂[0, L]) 0 = z 0 := by change z 0 - 0 = z 0; ring
          have h1z : (z - !₂[0, L]) 1 = z 1 - L := rfl
          rw [h0z, h1z]; exact hA.2.2 _
        have h1z : (z - !₂[0, L]) 1 = z 1 - L := rfl
        have hJ1 : x₃τ.raw.path.J (z 1) = x₁τ.raw.path.J (z 1 - L) := hA.2.1
        rw [h1z, hJ1, hlift]; rfl
      have hda : deriv absSmooth (z 1 - L) = -1 := deriv_absSmooth_neg_tail (hds₁ (z 1) h0)
      rw [hcm, hzK₁', hda, G.σt₃_eq₁ τ z (le_of_lt hm')]
      change (G.σt₁ τ (z - !₂[0, L])).symm (deriv ψ₁ (z 1) • (commForm x₁τ.raw id ξ₁ (z - !₂[0, L]) v)) =
        (-deriv ψ₁ (z 1)) • ((-1 : ℝ) • (G.σt₁ τ (z - !₂[0, L])).symm (commForm x₁τ.raw id ξ₁ (z - !₂[0, L]) v))
      rw [_root_.map_smul, neg_one_smul, smul_neg, neg_smul, neg_neg]
  have hc2 : (G.σt₃ τ z).symm (commForm x₃τ.raw ψ₂ (fun y => ξ₂ (y - !₂[0, -L])) z v) =
      deriv ψ₂ (z 1) • ηK₂ (z + !₂[0, L]) v := by
    have hfun : (fun y => ξ₂ (y - !₂[0, -L])) = fun y => ξ₂ (y + !₂[0, L]) := by
      funext y; have : y - !₂[0, -L] = y + !₂[0, L] := by ext j; fin_cases j <;> simp
      rw [this]
    rw [hfun]
    by_cases h0 : deriv ψ₂ (z 1) = 0
    · rw [commForm_eq_deriv_smul_id, h0, zero_smul, ContinuousLinearMap.zero_apply,
        map_zero, zero_smul]
    · have hts : z 1 ∈ tsupport ψ₂ := by
        by_contra hnt
        have hev : ψ₂ =ᶠ[𝓝 (z 1)] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnt] with s hs
          exact image_eq_zero_of_nmem_tsupport hs
        exact h0 (by rw [hev.deriv_eq]; exact deriv_const (z 1) (0 : ℝ))
      have hm' := hs₂ hts
      have hA := hAg2 (z 1) (le_of_lt hm')
      have hcm : commForm x₃τ.raw ψ₂ (fun y => ξ₂ (y + !₂[0, L])) z =
          deriv ψ₂ (z 1) • commForm x₂τ.raw id ξ₂ (z + !₂[0, L]) := by
        rw [commForm_eq_deriv_smul_id]
        congr 1
        ext w
        simp only [commForm, deriv_id, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply]
        have hlift : x₃τ.raw.liftMap z = x₂τ.raw.liftMap (z + !₂[0, L]) := by
          change x₃τ.raw.map.u ((z 0 : FloerTime), z 1) =
            x₂τ.raw.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
          have h0z : (z + !₂[0, L]) 0 = z 0 := by change z 0 + 0 = z 0; ring
          have h1z : (z + !₂[0, L]) 1 = z 1 + L := rfl
          rw [h0z, h1z]; exact hA.2.2 _
        have h1z : (z + !₂[0, L]) 1 = z 1 + L := rfl
        have hJ2 : x₃τ.raw.path.J (z 1) = x₂τ.raw.path.J (z 1 + L) := hA.2.1
        rw [h1z, hJ2, hlift]; rfl
      have hda : deriv absSmooth (z 1 + L) = 1 := deriv_absSmooth_pos_tail (hds₂ (z 1) h0)
      rw [hcm, hzK₂', hda, G.σt₃_eq₂ τ z (le_of_lt hm')]
      change (G.σt₂ τ (z + !₂[0, L])).symm (deriv ψ₂ (z 1) • (commForm x₂τ.raw id ξ₂ (z + !₂[0, L]) v)) =
        deriv ψ₂ (z 1) • ((1 : ℝ) • (G.σt₂ τ (z + !₂[0, L])).symm (commForm x₂τ.raw id ξ₂ (z + !₂[0, L]) v))
      rw [_root_.map_smul, one_smul]
  rw [ht1, ht2, hc1, hc2]; abel

/-- Step C: `L`-uniform Neumann surjectivity and `L²`-bounded right inverse. -/
private theorem twoPiece_neumann_surj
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
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (CG : TwoPieceCutGlueOps G)
    (C_K₁ C_K₂ : ℝ) (hCK₁ : 0 ≤ C_K₁) (hCK₂ : 0 ≤ C_K₂)
    (hK₁_bd : ∀ τ, ‖G.K₁ τ‖ ≤ C_K₁) (hK₂_bd : ∀ τ, ‖G.K₂ τ‖ ≤ C_K₂)
    (I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n)) (C_I : ℝ) (hCI : 0 ≤ C_I)
    (hI_bd : ∀ (a₁ : Aux C₁₀.n) (a₂ : Aux C₂₀.n),
      I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) ≤
        C_I * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2)) :
    let CutY : G.Y₃ →ₗ[ℝ] P₁.Y × P₂.Y := LinearMap.prod CG.CutY₁ CG.CutY₂
    let x₃₀ := (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1
    ∀ (τ : unitInterval),
      C_PZ k δ * max (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) +
        C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) ≤ 1 / 2 →
      ∀ y : G.Y₃, ∃ x : Aux (C₁₀.n + C₂₀.n) × G.W₃,
        stabilizedValue (G.D₃ τ) CG.L₃ x = y ∧
        ∀ ξ : PlaneCoord → T.E, G.ms₃.rel x.2 ξ →
          I₀.inner x.1 x.1 +
            (∫ z in fundStrip, x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z)) ≤
          4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * ‖CutY y‖ ^ 2 := by
  intro CutY x₃₀
  have hBderiv_nn : 0 ≤ twoPieceDerivBound k := twoPieceDerivBound_nonneg k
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
  have hgam1_supp : tsupport (gam1_2 L) ⊆ Set.Ioi (-L + (R₀ : ℝ) + 1) := by
    have hsub : Function.support (gam1_2 L) ⊆ Set.Ici (-L / 2) := by
      intro t ht; by_contra hnot
      exact ht (gam1_2_zero_of_le (L := L) (not_le.mp (by simpa only [Set.mem_Ici] using hnot)).le)
    exact (closure_minimal hsub isClosed_Ici).trans fun t ht => by
      change -L + (R₀ : ℝ) + 1 < t; linarith [show -L / 2 ≤ t from ht, Nat.cast_nonneg (α := ℝ) R₀]
  have hgam2_supp : tsupport (gam2_2 L) ⊆ Set.Iio (L - (R₀ : ℝ) - 1) := by
    have hsub : Function.support (gam2_2 L) ⊆ Set.Iic (L / 2) := by
      intro t ht; by_contra hnot
      exact ht (gam2_2_zero_of_le (L := L) (not_le.mp (by simpa only [Set.mem_Iic] using hnot)).le)
    exact (closure_minimal hsub isClosed_Iic).trans fun t ht => by
      change t < L - (R₀ : ℝ) - 1; linarith [show t ≤ L / 2 from ht, Nat.cast_nonneg (α := ℝ) R₀]
  let ψc21 : ℝ → ℝ := fun s => -deriv (gam1_2 L) (s - L)
  have hψc21_cd : ContDiff ℝ ∞ ψc21 :=
    ((contDiff_infty_iff_deriv.mp (contDiff_gam1_2 L)).2.comp (contDiff_id.sub contDiff_const)).neg
  have hψc21_supp : ∀ s : ℝ, s < L / 2 ∨ L / 2 + 1 < s → ψc21 s = 0 := fun s hs => by
    have h0 : deriv (gam1_2 L) (s - L) = 0 :=
      deriv_gam1_2_zero_outside (L := L) (by rcases hs with h | h <;> [left; right] <;> linarith)
    simp only [ψc21, h0, neg_zero]
  have hψc21_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψc21 s| ≤ twoPieceDerivBound k := fun r hr s => by
    have heq : ψc21 = fun t => -(deriv (stepUp (-L / 2)) (t - L)) := rfl
    rw [heq, iteratedDeriv_neg, abs_neg, iteratedDeriv_comp_sub_const]
    exact deriv_stepUp_iteratedDeriv_le k (-L / 2) hr _
  let comm21_op := crossTailShiftY P₁ P₂ hSm₁ hSm₂ true rfl htube_12
    (fun s₁ s₂ h1 h2 => hJ_end_12 s₁ s₂ (by simpa using h1) (by simpa using h2))
    L (L / 2) (L / 2 + 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    ψc21 hψc21_cd hψc21_supp
  have hcomm21_norm : ‖comm21_op.1‖ ≤ C_comm_base k δ * Real.exp (-δ * L) := by
    have h := crossTailShiftY_norm_le P₁ P₂ hSm₁ hSm₂ true rfl htube_12
      (fun s₁ s₂ h1 h2 => hJ_end_12 s₁ s₂ (by simpa using h1) (by simpa using h2))
      L (L / 2) (L / 2 + 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      ψc21 hψc21_cd hψc21_supp hBderiv_nn hψc21_B
    have hexp : Real.exp (2 * δ * (L / 2 + 1 - L)) = Real.exp (2 * δ) * Real.exp (-δ * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at h
    simpa only [C_comm_base, mul_assoc] using h
  let ψc12 : ℝ → ℝ := fun s => deriv (gam2_2 L) (L - s)
  have hψc12_cd : ContDiff ℝ ∞ ψc12 :=
    (contDiff_infty_iff_deriv.mp (contDiff_gam2_2 L)).2.comp (contDiff_const.sub contDiff_id)
  have hψc12_supp : ∀ s : ℝ, s < L / 2 ∨ L / 2 + 1 < s → ψc12 s = 0 := fun s hs => by
    have h0 : deriv (gam2_2 L) (L - s) = 0 :=
      deriv_gam2_2_zero_outside (L := L) (by rcases hs with h | h <;> [right; left] <;> linarith)
    simp only [ψc12, h0]
  have hψc12_B : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψc12 s| ≤ twoPieceDerivBound k := fun r hr s => by
    have hderiv_eq : deriv (gam2_2 L) = fun t => -deriv (stepUp (L / 2 - 1)) t :=
      funext (deriv_stepDown_eq (L / 2 - 1))
    have heq : ψc12 = fun t => -(deriv (stepUp (L / 2 - 1)) (L - t)) := by
      funext t; simp only [ψc12, hderiv_eq]
    rw [heq, iteratedDeriv_neg, abs_neg, iteratedDeriv_comp_const_sub,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact deriv_stepUp_iteratedDeriv_le k (L / 2 - 1) hr _
  let comm12_op := crossTailShiftY P₂ P₁ hSm₂ hSm₁ false rfl htube_21
    (fun s₁ s₂ h1 h2 => hJ_end_21 s₁ s₂ (by simpa using h1) (by simpa using h2))
    L (L / 2) (L / 2 + 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    ψc12 hψc12_cd hψc12_supp
  have hcomm12_norm : ‖comm12_op.1‖ ≤ C_comm_base k δ * Real.exp (-δ * L) := by
    have h := crossTailShiftY_norm_le P₂ P₁ hSm₂ hSm₁ false rfl htube_21
      (fun s₁ s₂ h1 h2 => hJ_end_21 s₁ s₂ (by simpa using h1) (by simpa using h2))
      L (L / 2) (L / 2 + 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
      ψc12 hψc12_cd hψc12_supp hBderiv_nn hψc12_B
    have hexp : Real.exp (2 * δ * (L / 2 + 1 - L)) = Real.exp (2 * δ) * Real.exp (-δ * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at h
    simpa only [C_comm_base, mul_assoc] using h
  let GlueY : P₁.Y × P₂.Y →ₗ[ℝ] G.Y₃ :=
    CG.GlueY₁.comp (LinearMap.fst ℝ P₁.Y P₂.Y) + CG.GlueY₂.comp (LinearMap.snd ℝ P₁.Y P₂.Y)
  have hGlue_Cut : ∀ y : G.Y₃, GlueY (CutY y) = y := fun y => CG.Glue_Cut y
  have hPZ_eq : ∀ u : P₁.Y × P₂.Y, CG.PZ u = CutY (GlueY u) := fun u => CG.PZ_eq u
  let T0 : (P₁.Y × P₂.Y) →ₗ[ℝ] Aux (C₁₀.n + C₂₀.n) × G.W₃ :=
    { toFun := fun u =>
        (auxJoinEquiv C₁₀.n C₂₀.n ((P₁.Q u.1).1, (P₂.Q u.2).1),
         CG.GlueW₁ (P₁.Q u.1).2 + CG.GlueW₂ (P₂.Q u.2).2)
      map_add' := fun u v => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk])
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      map_smul' := fun r u => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, _root_.map_smul, ← Prod.smul_mk, RingHom.id_apply])
        (by simp only [Prod.smul_fst, Prod.smul_snd, _root_.map_smul, smul_add, RingHom.id_apply]) }
  let Δ_diag : unitInterval → (P₁.Y × P₂.Y) →L[ℝ] (P₁.Y × P₂.Y) := fun τ =>
    ContinuousLinearMap.prod
      (((G.D₁ τ - P₁.op).comp (ContinuousLinearMap.snd ℝ (Aux C₁₀.n) P₁.W)).comp
        (P₁.Q.comp (ContinuousLinearMap.fst ℝ P₁.Y P₂.Y)))
      (((G.D₂ τ - P₂.op).comp (ContinuousLinearMap.snd ℝ (Aux C₂₀.n) P₂.W)).comp
        (P₂.Q.comp (ContinuousLinearMap.snd ℝ P₁.Y P₂.Y)))
  let E_comm : unitInterval → (P₁.Y × P₂.Y) →L[ℝ] (P₁.Y × P₂.Y) := fun τ =>
    ContinuousLinearMap.prod
      (((comm12_op.1.comp (G.K₂ τ)).comp (ContinuousLinearMap.snd ℝ (Aux C₂₀.n) P₂.W)).comp
        (P₂.Q.comp (ContinuousLinearMap.snd ℝ P₁.Y P₂.Y)))
      (((comm21_op.1.comp (G.K₁ τ)).comp (ContinuousLinearMap.snd ℝ (Aux C₁₀.n) P₁.W)).comp
        (P₁.Q.comp (ContinuousLinearMap.fst ℝ P₁.Y P₂.Y)))
  let EZ : unitInterval → (P₁.Y × P₂.Y) →L[ℝ] (P₁.Y × P₂.Y) := fun τ =>
    CG.PZ.comp (Δ_diag τ) + E_comm τ
  have hEZ_norm : ∀ τ : unitInterval,
      ‖EZ τ‖ ≤ C_PZ k δ * max (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) +
        C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) := fun τ => by
    have hΔ_le : ‖Δ_diag τ‖ ≤ max (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖(G.D₁ τ - P₁.op) (P₁.Q u.1).2‖ ≤ _
        calc ‖(G.D₁ τ - P₁.op) (P₁.Q u.1).2‖ ≤ ‖G.D₁ τ - P₁.op‖ * ‖(P₁.Q u.1).2‖ :=
              (G.D₁ τ - P₁.op).le_opNorm _
          _ ≤ ‖G.D₁ τ - P₁.op‖ * (‖P₁.Q‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((P₁.Q.le_opNorm u.1).trans
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))) (norm_nonneg _)
          _ = (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) * ‖u‖ := by ring
          _ ≤ max (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · change ‖(G.D₂ τ - P₂.op) (P₂.Q u.2).2‖ ≤ _
        calc ‖(G.D₂ τ - P₂.op) (P₂.Q u.2).2‖ ≤ ‖G.D₂ τ - P₂.op‖ * ‖(P₂.Q u.2).2‖ :=
              (G.D₂ τ - P₂.op).le_opNorm _
          _ ≤ ‖G.D₂ τ - P₂.op‖ * (‖P₂.Q‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ((P₂.Q.le_opNorm u.2).trans
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))) (norm_nonneg _)
          _ = (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) * ‖u‖ := by ring
          _ ≤ max (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hEc_le : ‖E_comm τ‖ ≤
        C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (C_comm_base_nonneg k δ) (by positivity)) (Real.exp_pos _).le) fun u => ?_
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖comm12_op.1 (G.K₂ τ (P₂.Q u.2).2)‖ ≤ _
        have h1 : ‖comm12_op.1 (G.K₂ τ (P₂.Q u.2).2)‖ ≤
            (C_comm_base k δ * Real.exp (-δ * L)) * (C_K₂ * (‖P₂.Q‖ * ‖u‖)) := by
          calc ‖comm12_op.1 (G.K₂ τ (P₂.Q u.2).2)‖
              ≤ ‖comm12_op.1‖ * ‖G.K₂ τ (P₂.Q u.2).2‖ := comm12_op.1.le_opNorm _
            _ ≤ (C_comm_base k δ * Real.exp (-δ * L)) * (‖G.K₂ τ‖ * ‖(P₂.Q u.2).2‖) :=
                mul_le_mul hcomm12_norm ((G.K₂ τ).le_opNorm _) (norm_nonneg _)
                  (mul_nonneg (C_comm_base_nonneg k δ) (Real.exp_pos _).le)
            _ ≤ (C_comm_base k δ * Real.exp (-δ * L)) * (C_K₂ * (‖P₂.Q‖ * ‖u‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hK₂_bd τ) ((le_max_right _ _).trans ((P₂.Q.le_opNorm u.2).trans
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))))
                    (norm_nonneg _) hCK₂)
                  (mul_nonneg (C_comm_base_nonneg k δ) (Real.exp_pos _).le)
        calc ‖comm12_op.1 (G.K₂ τ (P₂.Q u.2).2)‖
            ≤ (C_comm_base k δ * Real.exp (-δ * L)) * (C_K₂ * (‖P₂.Q‖ * ‖u‖)) := h1
          _ = C_comm_base k δ * (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) * ‖u‖ := by ring
          _ ≤ C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) * ‖u‖ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (C_comm_base_nonneg k δ))
                (Real.exp_pos _).le) (norm_nonneg _)
      · change ‖comm21_op.1 (G.K₁ τ (P₁.Q u.1).2)‖ ≤ _
        have h1 : ‖comm21_op.1 (G.K₁ τ (P₁.Q u.1).2)‖ ≤
            (C_comm_base k δ * Real.exp (-δ * L)) * (C_K₁ * (‖P₁.Q‖ * ‖u‖)) := by
          calc ‖comm21_op.1 (G.K₁ τ (P₁.Q u.1).2)‖
              ≤ ‖comm21_op.1‖ * ‖G.K₁ τ (P₁.Q u.1).2‖ := comm21_op.1.le_opNorm _
            _ ≤ (C_comm_base k δ * Real.exp (-δ * L)) * (‖G.K₁ τ‖ * ‖(P₁.Q u.1).2‖) :=
                mul_le_mul hcomm21_norm ((G.K₁ τ).le_opNorm _) (norm_nonneg _)
                  (mul_nonneg (C_comm_base_nonneg k δ) (Real.exp_pos _).le)
            _ ≤ (C_comm_base k δ * Real.exp (-δ * L)) * (C_K₁ * (‖P₁.Q‖ * ‖u‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hK₁_bd τ) ((le_max_right _ _).trans ((P₁.Q.le_opNorm u.1).trans
                    (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))))
                    (norm_nonneg _) hCK₁)
                  (mul_nonneg (C_comm_base_nonneg k δ) (Real.exp_pos _).le)
        calc ‖comm21_op.1 (G.K₁ τ (P₁.Q u.1).2)‖
            ≤ (C_comm_base k δ * Real.exp (-δ * L)) * (C_K₁ * (‖P₁.Q‖ * ‖u‖)) := h1
          _ = C_comm_base k δ * (C_K₁ * ‖P₁.Q‖) * Real.exp (-δ * L) * ‖u‖ := by ring
          _ ≤ C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) * ‖u‖ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (C_comm_base_nonneg k δ))
                (Real.exp_pos _).le) (norm_nonneg _)
    calc ‖EZ τ‖ ≤ ‖CG.PZ.comp (Δ_diag τ)‖ + ‖E_comm τ‖ := norm_add_le _ _
      _ ≤ ‖CG.PZ‖ * ‖Δ_diag τ‖ + ‖E_comm τ‖ := add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
      _ ≤ C_PZ k δ * max (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) +
          C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) :=
          add_le_add (mul_le_mul CG.PZ_norm hΔ_le (norm_nonneg _) (C_PZ_pos k δ).le) hEc_le
  have hCut_T0 : ∀ (τ : unitInterval) (u : P₁.Y × P₂.Y),
      CutY (stabilizedValue (G.D₃ τ) CG.L₃ (T0 u)) = CG.PZ u + EZ τ u := by
    intro τ u
    let q₁ := P₁.Q u.1
    let q₂ := P₂.Q u.2
    obtain ⟨ξ₁, hξ₁⟩ := P₁.ms.isRealization.exists_rep q₁.2
    obtain ⟨ξ₂, hξ₂⟩ := P₂.ms.isRealization.exists_rep q₂.2
    obtain ⟨η₁, hη₁⟩ := P₁.mt.isRealization.exists_rep (G.D₁ τ q₁.2)
    obtain ⟨η₂, hη₂⟩ := P₂.mt.isRealization.exists_rep (G.D₂ τ q₂.2)
    obtain ⟨ηL₁, hηL₁⟩ := P₁.mt.isRealization.exists_rep (P₁.L q₁.1)
    obtain ⟨ηL₂, hηL₂⟩ := P₂.mt.isRealization.exists_rep (P₂.L q₂.1)
    obtain ⟨ηK₁, hηK₁⟩ := P₁.mt.isRealization.exists_rep (G.K₁ τ q₁.2)
    obtain ⟨ηK₂, hηK₂⟩ := P₂.mt.isRealization.exists_rep (G.K₂ τ q₂.2)
    obtain ⟨η₃, hη₃⟩ := G.mt₃.isRealization.exists_rep (G.D₃ τ (T0 u).2)
    let g₁ : PlaneCoord → T.E := ξ₁
    let g₂ : PlaneCoord → T.E := ξ₂
    let f₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₁
    let f₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₂
    let fL₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηL₁
    let fL₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηL₂
    let fK₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηK₁
    let fK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηK₂
    let f₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₃
    have hξ₃_rel : G.ms₃.rel (T0 u).2
        (fun z => gam1_2 L (z 1) • g₁ (z - !₂[0, L]) + gam2_2 L (z 1) • g₂ (z + !₂[0, L])) :=
      G.ms₃.isRealization.rel_add _ _ _ _ (CG.GlueW₁_rep q₁.2 g₁ hξ₁) (CG.GlueW₂_rep q₂.2 g₂ hξ₂)
    have hae_D₃ := twoPiece_D3_comm γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂ hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂
      P₁ P₂ hL hL₁ hL₂ hd₀ G τ (gam1_2 L) (gam2_2 L) (contDiff_gam1_2 L) (contDiff_gam2_2 L)
      hgam1_supp hgam2_supp
      (fun s hs => by
        have hnot : ¬ (s < -L / 2 ∨ -L / 2 + 1 < s) := fun h => hs (deriv_gam1_2_zero_outside (L := L) h)
        push_neg at hnot; linarith [Nat.cast_nonneg (α := ℝ) R₀])
      (fun s hs => by
        have hnot : ¬ (s < L / 2 - 1 ∨ L / 2 < s) := fun h => hs (deriv_gam2_2_zero_outside (L := L) h)
        push_neg at hnot; linarith [Nat.cast_nonneg (α := ℝ) R₀])
      q₁.2 q₂.2 (T0 u).2 g₁ g₂ _ f₁ f₂ f₃ fK₁ fK₂ hξ₁ hξ₂ hξ₃_rel EventuallyEq.rfl
      hη₁ hη₂ hη₃ hηK₁ hηK₂
    have hL₃_u_rel : G.mt₃.rel (CG.L₃ (T0 u).1)
        (fun z => gam1_2 L (z 1) • fL₁ (z - !₂[0, L]) + gam2_2 L (z 1) • fL₂ (z + !₂[0, L])) := by
      change G.mt₃.rel (CG.L₃ (auxJoinEquiv C₁₀.n C₂₀.n (q₁.1, q₂.1))) _
      rw [CG.L₃_eq]
      exact G.mt₃.isRealization.rel_add _ _ _ _ (CG.GlueY₁_rep _ fL₁ hηL₁) (CG.GlueY₂_rep _ fL₂ hηL₂)
    have hval_eq : stabilizedValue (G.D₃ τ) CG.L₃ (T0 u) = G.D₃ τ (T0 u).2 + CG.L₃ (T0 u).1 :=
      add_comm _ _
    have hval_rel : G.mt₃.rel (stabilizedValue (G.D₃ τ) CG.L₃ (T0 u))
        (fun z => gam1_2 L (z 1) • (f₁ (z - !₂[0, L]) + fL₁ (z - !₂[0, L])) +
                  gam2_2 L (z 1) • (f₂ (z + !₂[0, L]) + fL₂ (z + !₂[0, L])) +
                  (-deriv (gam1_2 L) (z 1)) • fK₁ (z - !₂[0, L]) +
                  deriv (gam2_2 L) (z 1) • fK₂ (z + !₂[0, L])) := by
      rw [hval_eq]
      refine targetModel_rel_of_ae G.mt₃ (G.mt₃.isRealization.rel_add _ _ _ _ hη₃ hL₃_u_rel) ?_
      filter_upwards [hae_D₃] with z hz
      change f₃ z + (gam1_2 L (z 1) • fL₁ (z - !₂[0, L]) + gam2_2 L (z 1) • fL₂ (z + !₂[0, L])) = _
      rw [hz, smul_add, smul_add]; abel
    have hu₁_split : G.D₁ τ q₁.2 + P₁.L q₁.1 = u.1 + (G.D₁ τ - P₁.op) q₁.2 := by
      have hQ1 : P₁.L q₁.1 + P₁.op q₁.2 = u.1 := P₁.Q_split u.1
      change G.D₁ τ q₁.2 + P₁.L q₁.1 = u.1 + (G.D₁ τ q₁.2 - P₁.op q₁.2)
      rw [← hQ1]; abel
    have hu₂_split : G.D₂ τ q₂.2 + P₂.L q₂.1 = u.2 + (G.D₂ τ - P₂.op) q₂.2 := by
      have hQ2 : P₂.L q₂.1 + P₂.op q₂.2 = u.2 := P₂.Q_split u.2
      change G.D₂ τ q₂.2 + P₂.L q₂.1 = u.2 + (G.D₂ τ q₂.2 - P₂.op q₂.2)
      rw [← hQ2]; abel
    have hGlue_sum : G.mt₃.rel (GlueY (u + Δ_diag τ u))
        (fun z => gam1_2 L (z 1) • (f₁ (z - !₂[0, L]) + fL₁ (z - !₂[0, L])) +
                  gam2_2 L (z 1) • (f₂ (z + !₂[0, L]) + fL₂ (z + !₂[0, L]))) := by
      have hr1 : P₁.mt.rel (u + Δ_diag τ u).1 (fun y => f₁ y + fL₁ y) := by
        change P₁.mt.rel (u.1 + (G.D₁ τ - P₁.op) q₁.2) _
        rw [← hu₁_split]; exact P₁.mt.isRealization.rel_add _ _ _ _ hη₁ hηL₁
      have hr2 : P₂.mt.rel (u + Δ_diag τ u).2 (fun y => f₂ y + fL₂ y) := by
        change P₂.mt.rel (u.2 + (G.D₂ τ - P₂.op) q₂.2) _
        rw [← hu₂_split]; exact P₂.mt.isRealization.rel_add _ _ _ _ hη₂ hηL₂
      exact G.mt₃.isRealization.rel_add _ _ _ _ (CG.GlueY₁_rep _ _ hr1) (CG.GlueY₂_rep _ _ hr2)
    have hdiff_rel : G.mt₃.rel (stabilizedValue (G.D₃ τ) CG.L₃ (T0 u) - GlueY (u + Δ_diag τ u))
        (fun z => (-deriv (gam1_2 L) (z 1)) • fK₁ (z - !₂[0, L]) +
                  deriv (gam2_2 L) (z 1) • fK₂ (z + !₂[0, L])) := by
      have hneg := G.mt₃.isRealization.rel_smul (-1 : ℝ) _ _ hGlue_sum
      have hsum := G.mt₃.isRealization.rel_add _ _ _ _ hval_rel hneg
      rw [neg_one_smul, ← sub_eq_add_neg] at hsum
      refine targetModel_rel_of_ae G.mt₃ hsum ?_
      filter_upwards with z
      simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul, Pi.neg_apply, f₁, f₂, fL₁, fL₂]; abel
    have hCut_diff : CutY (stabilizedValue (G.D₃ τ) CG.L₃ (T0 u) - GlueY (u + Δ_diag τ u)) = E_comm τ u := by
      have hc1 := CG.CutY₁_rep _ _ hdiff_rel
      have hc2 := CG.CutY₂_rep _ _ hdiff_rel
      have he1 := comm12_op.2 (G.K₂ τ q₂.2) fK₂ hηK₂
      have he2 := comm21_op.2 (G.K₁ τ q₁.2) fK₁ hηK₁
      refine Prod.ext (P₁.mt.rel_injective (targetModel_rel_of_ae P₁.mt hc1 ?_) he1)
        (P₂.mt.rel_injective (targetModel_rel_of_ae P₂.mt hc2 ?_) he2)
      · filter_upwards with z
        have hsh2 : (z + !₂[0, L]) + !₂[0, L] = z - !₂[0, -(2 * L)] := by
          ext j; fin_cases j <;> simp; ring
        have h1z : (z + !₂[0, L]) 1 = z 1 + L := rfl
        have hd1_0 : chi1_2 (z 1 + L) * (-deriv (gam1_2 L) (z 1 + L)) = 0 := by
          by_cases h : z 1 + L ≤ -1 / 2
          · rw [chi1_2_zero_of_le h, zero_mul]
          · rw [deriv_gam1_2_zero_outside (L := L) (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) R₀])),
              neg_zero, mul_zero]
        have hd2_1 : chi1_2 (z 1 + L) * deriv (gam2_2 L) (z 1 + L) = ψc12 (-z 1) := by
          have hsub : L - (-z 1) = z 1 + L := by ring
          simp only [ψc12, hsub]
          by_cases h : 1 / 2 ≤ z 1 + L
          · rw [chi1_2_one_of_le h, one_mul]
          · rw [deriv_gam2_2_zero_outside (L := L) (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) R₀])), mul_zero]
        change chi1_2 (z 1 + L) • ((-deriv (gam1_2 L) ((z + !₂[0, L]) 1)) • fK₁ ((z + !₂[0, L]) - !₂[0, L]) +
            deriv (gam2_2 L) ((z + !₂[0, L]) 1) • fK₂ ((z + !₂[0, L]) + !₂[0, L])) =
          ψc12 (-z 1) • fK₂ (z - !₂[0, -(2 * L)])
        rw [h1z, hsh2, smul_add, smul_smul, smul_smul, hd1_0, hd2_1, zero_smul, zero_add]
      · filter_upwards with z
        have hsh1 : (z - !₂[0, L]) - !₂[0, L] = z - !₂[0, 2 * L] := by
          ext j; fin_cases j <;> simp; ring
        have h1z : (z - !₂[0, L]) 1 = z 1 - L := rfl
        have hd2_0 : chi2_2 (z 1 - L) * deriv (gam2_2 L) (z 1 - L) = 0 := by
          by_cases h : 1 / 2 ≤ z 1 - L
          · rw [chi2_2_zero_of_le h, zero_mul]
          · rw [deriv_gam2_2_zero_outside (L := L) (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) R₀])), mul_zero]
        have hd1_1 : chi2_2 (z 1 - L) * (-deriv (gam1_2 L) (z 1 - L)) = ψc21 (z 1) := by
          simp only [ψc21]
          by_cases h : z 1 - L ≤ -1 / 2
          · rw [chi2_2_one_of_le h, one_mul]
          · rw [deriv_gam1_2_zero_outside (L := L) (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) R₀])),
              neg_zero, mul_zero]
        change chi2_2 (z 1 - L) • ((-deriv (gam1_2 L) ((z - !₂[0, L]) 1)) • fK₁ ((z - !₂[0, L]) - !₂[0, L]) +
            deriv (gam2_2 L) ((z - !₂[0, L]) 1) • fK₂ ((z - !₂[0, L]) + !₂[0, L])) =
          ψc21 (z 1) • fK₁ (z - !₂[0, 2 * L])
        rw [h1z, hsh1, smul_add, smul_smul, smul_smul, hd1_1, hd2_0, zero_smul, add_zero]
    rw [map_sub, ← hPZ_eq] at hCut_diff
    have h1 := eq_add_of_sub_eq hCut_diff
    rw [h1, map_add]
    dsimp only [EZ]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    abel
  intro τ hsmall y
  have hEZ_le : ‖EZ τ‖ ≤ 1 / 2 := (hEZ_norm τ).trans hsmall
  have hPZ_cut : ∀ y' : G.Y₃, CG.PZ (CutY y') = CutY y' := fun y' => by
    rw [hPZ_eq, hGlue_Cut]
  have hEZ_range : ∀ u : P₁.Y × P₂.Y, CG.PZ (EZ τ u) = EZ τ u := fun u => by
    have h1 : EZ τ u = CutY (stabilizedValue (G.D₃ τ) CG.L₃ (T0 u) - GlueY u) := by
      rw [map_sub, ← hPZ_eq, hCut_T0]; abel
    rw [h1, hPZ_cut]
  obtain ⟨u, hPZu, hsol, hu_norm⟩ := neumann_inv_on_subspace CG.PZ (EZ τ) hEZ_le hEZ_range
    (CutY y) (hPZ_cut y)
  refine ⟨T0 u, ?_, fun ξ hξ => ?_⟩
  · have hcut_eq : CutY (stabilizedValue (G.D₃ τ) CG.L₃ (T0 u)) = CutY y := by
      rw [hCut_T0 τ u, hPZu, hsol]
    have hgl := congrArg GlueY hcut_eq
    rwa [hGlue_Cut, hGlue_Cut] at hgl
  · have hl2 := twoPiece_T0_l2_bound γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂ hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂
      P₁ P₂ hL hL₁ hL₂ hd₀ G CG I₀ C_I hCI hI_bd u ξ hξ
    have hu_sq : ‖u‖ ^ 2 ≤ 4 * ‖CutY y‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg u) hu_norm 2
      linarith [show (2 * ‖CutY y‖) ^ 2 = 4 * ‖CutY y‖ ^ 2 by ring]
    have hC_nn : 0 ≤ (C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2) :=
      mul_nonneg (by linarith [P₁.C_L2_nonneg, P₂.C_L2_nonneg]) (by positivity)
    calc I₀.inner (T0 u).1 (T0 u).1 +
          (∫ z in fundStrip, x₃₀.raw.floerMetric (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z))
        ≤ ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * ‖u‖ ^ 2 := hl2
      _ ≤ ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * (4 * ‖CutY y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hu_sq hC_nn
      _ = 4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * ‖CutY y‖ ^ 2 := by ring

/-- Step D: exact `CutY` pregluing defect formula on kernel elements. -/
private theorem twoPiece_preglue_defect_cut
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
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q) (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL : 2 * (R₀ : ℝ) + 12 ≤ L) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (CG : TwoPieceCutGlueOps G) :
    let CutY : G.Y₃ →ₗ[ℝ] P₁.Y × P₂.Y := LinearMap.prod CG.CutY₁ CG.CutY₂
    ∀ (τ : unitInterval) (a₁ : Aux C₁₀.n) (w₁ : P₁.W) (a₂ : Aux C₂₀.n) (w₂ : P₂.W)
      (w_pg : G.W₃) (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E),
      G.D₁ τ w₁ + P₁.L a₁ = 0 → G.D₂ τ w₂ + P₂.L a₂ = 0 →
      P₁.ms.rel w₁ ξ₁ → P₂.ms.rel w₂ ξ₂ → G.ms₃.rel w_pg ξ₃ →
      AEEqOnPlane ξ₃ (fun z => floerCut (z 1) • ξ₁ (z - !₂[0, L]) + floerCut (-z 1) • ξ₂ (z + !₂[0, L])) →
      ∀ (ηK₁ ηK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        P₁.mt.rel (G.K₁ τ w₁) ηK₁ → P₂.mt.rel (G.K₂ τ w₂) ηK₂ →
        P₁.mt.rel (CutY (stabilizedValue (G.D₃ τ) CG.L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))).1
          (fun z => (-deriv floerCut (L - (-z 1))) • ηK₁ z) ∧
        P₂.mt.rel (CutY (stabilizedValue (G.D₃ τ) CG.L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))).2
          (fun z => (-deriv floerCut (L - z 1)) • ηK₂ z) := by
  intro CutY τ a₁ w₁ a₂ w₂ w_pg ξ₁ ξ₂ ξ₃ hker₁ hker₂ hξ₁ hξ₂ hξ₃ hae_pg ηK₁ ηK₂ hηK₁ hηK₂
  obtain ⟨η₁, hη₁⟩ := P₁.mt.isRealization.exists_rep (G.D₁ τ w₁)
  obtain ⟨η₂, hη₂⟩ := P₂.mt.isRealization.exists_rep (G.D₂ τ w₂)
  obtain ⟨ηL₁, hηL₁⟩ := P₁.mt.isRealization.exists_rep (P₁.L a₁)
  obtain ⟨ηL₂, hηL₂⟩ := P₂.mt.isRealization.exists_rep (P₂.L a₂)
  obtain ⟨η₃, hη₃⟩ := G.mt₃.isRealization.exists_rep (G.D₃ τ w_pg)
  let f₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₁
  let f₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₂
  let fL₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηL₁
  let fL₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηL₂
  let f₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₃
  have hfc_cd : ContDiff ℝ ∞ floerCut :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hfc_neg_cd : ContDiff ℝ ∞ (fun s : ℝ => floerCut (-s)) := hfc_cd.comp contDiff_neg
  have hfc_zero : ∀ s : ℝ, s ≤ 1 → floerCut s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hfc_one : ∀ s : ℝ, 2 ≤ s → floerCut s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hfc_deriv_zero : ∀ s : ℝ, s < 1 ∨ 2 < s → deriv floerCut s = 0 := fun s hs => by
    rcases hs with h | h
    · have hev : floerCut =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds h] with t ht
        exact hfc_zero t (le_of_lt ht)
      rw [hev.deriv_eq]; exact deriv_const s (0 : ℝ)
    · have hev : floerCut =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds h] with t ht
        exact hfc_one t (le_of_lt ht)
      rw [hev.deriv_eq]; exact deriv_const s (1 : ℝ)
  have hfc_supp : tsupport floerCut ⊆ Set.Ioi (-L + (R₀ : ℝ) + 1) := by
    have hsub : Function.support floerCut ⊆ Set.Ici (1 : ℝ) := by
      intro s hs; by_contra hnot
      exact hs (hfc_zero s (not_le.mp (by simpa only [Set.mem_Ici] using hnot)).le)
    exact (closure_minimal hsub isClosed_Ici).trans fun s hs => by
      change -L + (R₀ : ℝ) + 1 < s; linarith [show (1 : ℝ) ≤ s from hs, Nat.cast_nonneg (α := ℝ) R₀]
  have hfc_neg_supp : tsupport (fun s : ℝ => floerCut (-s)) ⊆ Set.Iio (L - (R₀ : ℝ) - 1) := by
    have hsub : Function.support (fun s : ℝ => floerCut (-s)) ⊆ Set.Iic (-1 : ℝ) := by
      intro s hs; by_contra hnot
      exact hs (hfc_zero (-s) (by linarith [not_le.mp (by simpa only [Set.mem_Iic] using hnot)]))
    exact (closure_minimal hsub isClosed_Iic).trans fun s hs => by
      change s < L - (R₀ : ℝ) - 1; linarith [show s ≤ (-1 : ℝ) from hs, Nat.cast_nonneg (α := ℝ) R₀]
  have hderiv_fc_neg : ∀ s : ℝ, deriv (fun t => floerCut (-t)) s = -deriv floerCut (-s) := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) s := hasDerivAt_neg s
    have h2 : HasDerivAt floerCut (deriv floerCut (-s)) (-s) :=
      (hfc_cd.differentiable (by simp) (-s)).hasDerivAt
    have hcomp := (h2.comp s h1).deriv
    simpa only [mul_neg_one] using hcomp
  have hae_D₃ := twoPiece_D3_comm γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂ hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂
    P₁ P₂ hL hL₁ hL₂ hd₀ G τ floerCut (fun s => floerCut (-s)) hfc_cd hfc_neg_cd
    hfc_supp hfc_neg_supp
    (fun s hs => by
      have hnot : ¬ (s < 1 ∨ 2 < s) := fun h => hs (hfc_deriv_zero s h)
      push_neg at hnot; linarith [Nat.cast_nonneg (α := ℝ) R₀])
    (fun s hs => by
      rw [hderiv_fc_neg] at hs
      have hne : deriv floerCut (-s) ≠ 0 := fun h => hs (by rw [h, neg_zero])
      have hnot : ¬ (-s < 1 ∨ 2 < -s) := fun h => hne (hfc_deriv_zero (-s) h)
      push_neg at hnot; linarith [Nat.cast_nonneg (α := ℝ) R₀])
    w₁ w₂ w_pg ξ₁ ξ₂ ξ₃ f₁ f₂ f₃ ηK₁ ηK₂ hξ₁ hξ₂ hξ₃ hae_pg hη₁ hη₂ hη₃ hηK₁ hηK₂
  have hL₃_pg := CG.L₃_rep a₁ a₂ fL₁ fL₂ hηL₁ hηL₂
  have hker₁_ae : AEEqOnPlane (fun y => f₁ y + fL₁ y) (fun _ => 0) := by
    have hzero₁ : P₁.mt.rel 0 (0 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) := by
      simpa only [zero_smul] using P₁.mt.isRealization.rel_smul (0 : ℝ) (G.D₁ τ w₁) f₁ hη₁
    have hr := P₁.mt.isRealization.rel_add _ _ _ _ hη₁ hηL₁
    rw [hker₁] at hr
    exact targetModel_rel_ae_eq P₁.mt hr hzero₁
  have hker₂_ae : AEEqOnPlane (fun y => f₂ y + fL₂ y) (fun _ => 0) := by
    have hzero₂ : P₂.mt.rel 0 (0 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) := by
      simpa only [zero_smul] using P₂.mt.isRealization.rel_smul (0 : ℝ) (G.D₂ τ w₂) f₂ hη₂
    have hr := P₂.mt.isRealization.rel_add _ _ _ _ hη₂ hηL₂
    rw [hker₂] at hr
    exact targetModel_rel_ae_eq P₂.mt hr hzero₂
  have hdef_rel : G.mt₃.rel (stabilizedValue (G.D₃ τ) CG.L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))
      (fun z => (-deriv floerCut (z 1)) • ηK₁ (z - !₂[0, L]) +
                (-deriv floerCut (-z 1)) • ηK₂ (z + !₂[0, L])) := by
    have hsum : G.mt₃.rel (stabilizedValue (G.D₃ τ) CG.L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))
        ((fun z => floerCut (z 1) • fL₁ (z - !₂[0, L]) + floerCut (-z 1) • fL₂ (z + !₂[0, L])) + f₃) :=
      G.mt₃.isRealization.rel_add _ _ _ _ hL₃_pg hη₃
    refine targetModel_rel_of_ae G.mt₃ hsum ?_
    have hsh1 := (measurePreserving_add_right volume (-!₂[0, L])).quasiMeasurePreserving.ae hker₁_ae
    have hsh2 := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hker₂_ae
    filter_upwards [hae_D₃, hsh1, hsh2] with z hz hz1 hz2
    change (floerCut (z 1) • fL₁ (z - !₂[0, L]) + floerCut (-z 1) • fL₂ (z + !₂[0, L])) + f₃ z = _
    rw [hz, hderiv_fc_neg (z 1)]
    have hz1' : f₁ (z - !₂[0, L]) + fL₁ (z - !₂[0, L]) = 0 := by rwa [sub_eq_add_neg]
    have h1 : floerCut (z 1) • f₁ (z - !₂[0, L]) + floerCut (z 1) • fL₁ (z - !₂[0, L]) = 0 := by
      rw [← smul_add, hz1', smul_zero]
    have h2 : floerCut (-z 1) • f₂ (z + !₂[0, L]) + floerCut (-z 1) • fL₂ (z + !₂[0, L]) = 0 := by
      rw [← smul_add, hz2, smul_zero]
    calc (floerCut (z 1) • fL₁ (z - !₂[0, L]) + floerCut (-z 1) • fL₂ (z + !₂[0, L])) +
          (floerCut (z 1) • f₁ (z - !₂[0, L]) + floerCut (-z 1) • f₂ (z + !₂[0, L]) +
            (-deriv floerCut (z 1)) • ηK₁ (z - !₂[0, L]) +
            (-deriv floerCut (-z 1)) • ηK₂ (z + !₂[0, L]))
        = (floerCut (z 1) • f₁ (z - !₂[0, L]) + floerCut (z 1) • fL₁ (z - !₂[0, L])) +
          (floerCut (-z 1) • f₂ (z + !₂[0, L]) + floerCut (-z 1) • fL₂ (z + !₂[0, L])) +
          ((-deriv floerCut (z 1)) • ηK₁ (z - !₂[0, L]) +
           (-deriv floerCut (-z 1)) • ηK₂ (z + !₂[0, L])) := by abel
      _ = (-deriv floerCut (z 1)) • ηK₁ (z - !₂[0, L]) +
          (-deriv floerCut (-z 1)) • ηK₂ (z + !₂[0, L]) := by rw [h1, h2, zero_add, zero_add]
  refine ⟨targetModel_rel_of_ae P₁.mt (CG.CutY₁_rep _ _ hdef_rel) ?_,
          targetModel_rel_of_ae P₂.mt (CG.CutY₂_rep _ _ hdef_rel) ?_⟩
  · filter_upwards with z
    have hsh1 : (z + !₂[0, L]) - !₂[0, L] = z := add_sub_cancel_right z _
    have h1z : (z + !₂[0, L]) 1 = z 1 + L := rfl
    have ht1 : chi1_2 (z 1 + L) * (-deriv floerCut (z 1 + L)) = -deriv floerCut (L - (-z 1)) := by
      have heq : L - (-z 1) = z 1 + L := by ring
      rw [heq]
      by_cases h : 1 / 2 ≤ z 1 + L
      · rw [chi1_2_one_of_le h, one_mul]
      · rw [hfc_deriv_zero (z 1 + L) (Or.inl (by linarith)), neg_zero, mul_zero]
    have ht2 : chi1_2 (z 1 + L) * (-deriv floerCut (-(z 1 + L))) = 0 := by
      by_cases h : z 1 + L ≤ -1 / 2
      · rw [chi1_2_zero_of_le h, zero_mul]
      · rw [hfc_deriv_zero (-(z 1 + L)) (Or.inl (by linarith)), neg_zero, mul_zero]
    change chi1_2 (z 1 + L) • ((-deriv floerCut ((z + !₂[0, L]) 1)) • ηK₁ ((z + !₂[0, L]) - !₂[0, L]) +
        (-deriv floerCut (-((z + !₂[0, L]) 1))) • ηK₂ ((z + !₂[0, L]) + !₂[0, L])) =
      (-deriv floerCut (L - (-z 1))) • ηK₁ z
    rw [h1z, hsh1, smul_add, smul_smul, smul_smul, ht1, ht2, zero_smul, add_zero]
  · filter_upwards with z
    have hsh2 : (z - !₂[0, L]) + !₂[0, L] = z := sub_add_cancel z _
    have h1z : (z - !₂[0, L]) 1 = z 1 - L := rfl
    have ht1 : chi2_2 (z 1 - L) * (-deriv floerCut (z 1 - L)) = 0 := by
      by_cases h : 1 / 2 ≤ z 1 - L
      · rw [chi2_2_zero_of_le h, zero_mul]
      · rw [hfc_deriv_zero (z 1 - L) (Or.inl (by linarith)), neg_zero, mul_zero]
    have ht2 : chi2_2 (z 1 - L) * (-deriv floerCut (-(z 1 - L))) = -deriv floerCut (L - z 1) := by
      have heq : -(z 1 - L) = L - z 1 := by ring
      rw [heq]
      by_cases h : z 1 - L ≤ -1 / 2
      · rw [chi2_2_one_of_le h, one_mul]
      · rw [hfc_deriv_zero (L - z 1) (Or.inl (by linarith)), neg_zero, mul_zero]
    change chi2_2 (z 1 - L) • ((-deriv floerCut ((z - !₂[0, L]) 1)) • ηK₁ ((z - !₂[0, L]) - !₂[0, L]) +
        (-deriv floerCut (-((z - !₂[0, L]) 1))) • ηK₂ ((z - !₂[0, L]) + !₂[0, L])) =
      (-deriv floerCut (L - z 1)) • ηK₂ z
    rw [h1z, hsh2, smul_add, smul_smul, smul_smul, ht1, ht2, zero_smul, zero_add]

/-- Unified two-piece cut/glue/Neumann/pregluing-defect package. -/
theorem twoPiece_neumann_package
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
    (G : TwoPieceGluedData (γ₁ := γ₁) (γ₂ := γ₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀)
    (C_K₁ C_K₂ : ℝ) (hCK₁ : 0 ≤ C_K₁) (hCK₂ : 0 ≤ C_K₂)
    (hK₁_bd : ∀ τ, ‖G.K₁ τ‖ ≤ C_K₁) (hK₂_bd : ∀ τ, ‖G.K₂ τ‖ ≤ C_K₂)
    (I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n)) (C_I : ℝ) (hCI : 0 ≤ C_I)
    (hI_bd : ∀ (a₁ : Aux C₁₀.n) (a₂ : Aux C₂₀.n),
      I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) ≤
        C_I * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2)) :
    ∃ (CutY : G.Y₃ →ₗ[ℝ] P₁.Y × P₂.Y) (GlueY : P₁.Y × P₂.Y →ₗ[ℝ] G.Y₃)
      (L₃ : Aux (C₁₀.n + C₂₀.n) →ₗ[ℝ] G.Y₃),
      (∀ y : G.Y₃, GlueY (CutY y) = y) ∧
      (∀ y η, G.mt₃.rel y η →
        P₁.mt.rel (CutY y).1 (fun z => chi1_2 (z 1 + L) • η (z + !₂[0, L])) ∧
        P₂.mt.rel (CutY y).2 (fun z => chi2_2 (z 1 - L) • η (z - !₂[0, L]))) ∧
      (∀ (a₁ : Aux C₁₀.n) (a₂ : Aux C₂₀.n) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        P₁.mt.rel (P₁.L a₁) η₁ → P₂.mt.rel (P₂.L a₂) η₂ →
        G.mt₃.rel (L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)))
          (fun z => floerCut (z 1) • η₁ (z - !₂[0, L]) + floerCut (-z 1) • η₂ (z + !₂[0, L]))) ∧
      (∀ a : Aux (C₁₀.n + C₂₀.n), ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
        G.mt₃.rel (L₃ a) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) ∧
      (∀ (τ : unitInterval),
        C_PZ k δ * max (‖G.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G.D₂ τ - P₂.op‖ * ‖P₂.Q‖) +
          C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) ≤ 1 / 2 →
        ∀ y : G.Y₃, ∃ x : Aux (C₁₀.n + C₂₀.n) × G.W₃,
          stabilizedValue (G.D₃ τ) L₃ x = y ∧
          ∀ ξ : PlaneCoord → T.E, G.ms₃.rel x.2 ξ →
            I₀.inner x.1 x.1 +
              (∫ z in fundStrip,
                (gluedStage (γ₁ 0) (γ₂ 0) (hm 0) L hL₁ hL₂
                  d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.floerMetric
                    (z 1) (floerPoint d₀.glued.stage.map z) (ξ z) (ξ z)) ≤
            4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * ‖CutY y‖ ^ 2) ∧
      (∀ (τ : unitInterval) (a₁ : Aux C₁₀.n) (w₁ : P₁.W) (a₂ : Aux C₂₀.n) (w₂ : P₂.W)
        (w_pg : G.W₃) (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E),
        G.D₁ τ w₁ + P₁.L a₁ = 0 → G.D₂ τ w₂ + P₂.L a₂ = 0 →
        P₁.ms.rel w₁ ξ₁ → P₂.ms.rel w₂ ξ₂ → G.ms₃.rel w_pg ξ₃ →
        AEEqOnPlane ξ₃ (fun z => floerCut (z 1) • ξ₁ (z - !₂[0, L]) + floerCut (-z 1) • ξ₂ (z + !₂[0, L])) →
        ∀ (ηK₁ ηK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
          P₁.mt.rel (G.K₁ τ w₁) ηK₁ → P₂.mt.rel (G.K₂ τ w₂) ηK₂ →
          P₁.mt.rel (CutY (stabilizedValue (G.D₃ τ) L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))).1
            (fun z => (-deriv floerCut (L - (-z 1))) • ηK₁ z) ∧
          P₂.mt.rel (CutY (stabilizedValue (G.D₃ τ) L₃ (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))).2
            (fun z => (-deriv floerCut (L - z 1)) • ηK₂ z)) := by
  obtain ⟨CG⟩ := exists_twoPiece_cutGlueOps γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂
    hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂ hC₁_supp hC₂_supp P₁ P₂ hL hL₁ hL₂ hd₀ G
  let CutY : G.Y₃ →ₗ[ℝ] P₁.Y × P₂.Y := LinearMap.prod CG.CutY₁ CG.CutY₂
  let GlueY : P₁.Y × P₂.Y →ₗ[ℝ] G.Y₃ :=
    CG.GlueY₁.comp (LinearMap.fst ℝ P₁.Y P₂.Y) + CG.GlueY₂.comp (LinearMap.snd ℝ P₁.Y P₂.Y)
  refine ⟨CutY, GlueY, CG.L₃, CG.Glue_Cut, fun y η hη => ⟨CG.CutY₁_rep y η hη, CG.CutY₂_rep y η hη⟩,
    CG.L₃_rep, CG.L₃_away, ?_, ?_⟩
  · exact twoPiece_neumann_surj γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂ hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂
      P₁ P₂ hL hL₁ hL₂ hd₀ G CG C_K₁ C_K₂ hCK₁ hCK₂ hK₁_bd hK₂_bd I₀ C_I hCI hI_bd
  · exact twoPiece_preglue_defect_cut γ₁ γ₂ hm hmap₁ hmap₂ hR₁ hR₂ hp₁ hm₁ hp₂ hm₂ hSm₁ hSm₂
      P₁ P₂ hL hL₁ hL₂ hd₀ G CG

end TwoPieceNeumannParts

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
