import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TwoPieceNeumann
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.OrthoFamily
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.LocalInner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily.Basic

/-!
# Pregluing continuity and assembly of `FloerGluingKernelFamily`

1. `glued_map_eq_of_isPregluing` and `glued_path_eq_of_isPregluing`: identify the glued map and
   glued path of `d₀, d₁` with `gluedStage`.
2. `preglue_clm_of_l2`: promotes `d₀.preglue : m₁₀.W × m₂₀.W →ₗ[ℝ] d₀.glued.W` to a
   `ContinuousLinearMap` `P₁.W × P₂.W →L[ℝ] W₃` via the Banach Closed Graph Theorem
   (`ContinuousLinearEquiv.ofBijective`) and `L²` positivity.
3. `build_twoPiece_kernelFamily`: given the uniform-in-`L` path data and any `L ≥ L₀` with
   pregluing diagrams `(d₀, S₀, κ₀)` and `(d₁, S₁, κ₁)`, constructs the glued transport
   `t₃ : FloerTransport d₀.glued d₁.glued` and `FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.FloerGluingAssoc (IsSmoothEndConstantAt stabilizedKernelConj stabilizedKernelEq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom
  (exists_l2InnerVal_bound)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip measurableSet_fundStrip l2InnerVal l2InnerVal_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae targetModel_rel_ae_eq targetModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
  (absSmooth)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open scoped Manifold ContDiff ENNReal

section GluedIdentity

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

/-- Two pregluings at the same tube `A_q` and neck length `L` from data with identical cylinder
maps have identical glued cylinder maps. -/
theorem glued_map_eq_of_isPregluing
    {m₁₀ m₁₁ : FloerModelledDatum T p q k δ}
    {m₂₀ m₂₁ : FloerModelledDatum T q r k δ}
    (hm₁ : m₁₁.stage.map = m₁₀.stage.map) (hm₂ : m₂₁.stage.map = m₂₀.stage.map)
    {A_q : FloerTube q} {L : ℝ}
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} {d₁ : FloerGluingDiagram m₁₁ m₂₁}
    (hd₀ : d₀.IsPregluing A_q L) (hd₁ : d₁.IsPregluing A_q L) :
    d₁.glued.stage.map = d₀.glued.stage.map := by
  have hu : d₁.glued.stage.map.u = d₀.glued.stage.map.u := by
    ext ⟨t, s⟩
    by_cases h1 : 1 ≤ s
    · rw [hd₁.2.2.2.2.2.1 t s h1, hd₀.2.2.2.2.2.1 t s h1, hm₁]
    · by_cases h2 : s ≤ -1
      · rw [hd₁.2.2.2.2.2.2.1 t s h2, hd₀.2.2.2.2.2.2.1 t s h2, hm₂]
      · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [(hd₁.2.2.2.2.2.2.2 t s habs).2.2, (hd₀.2.2.2.2.2.2.2 t s habs).2.2, hm₁, hm₂]
  cases hm_d1 : d₁.glued.stage.map
  cases hm_d0 : d₀.glued.stage.map
  rw [hm_d1, hm_d0] at hu
  simp only [FloerCylinderMap.mk.injEq]
  exact hu

/-- The coefficient path of a pregluing diagram `d` at neck length `L` equals `gluedStagePath`. -/
theorem glued_path_eq_of_isPregluing
    {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T q r k δ R₂}
    (hm : s₁.path.matches s₂.path)
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (hp₁ : m₁.stage.path = s₁.path) (hp₂ : m₂.stage.path = s₂.path)
    {A_q : FloerTube q} {L : ℝ}
    (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d : FloerGluingDiagram m₁ m₂} (hd : d.IsPregluing A_q L)
    (u_L : FloerCylinderMap T p r) (hw_L : u_L.weighted k δ) :
    d.glued.stage.path = (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path := by
  have hH : d.glued.stage.path.H = (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path.H := by
    funext s
    change d.glued.stage.path.H s = gluedStageH s₁ s₂ L s
    unfold gluedStageH
    split_ifs with h0
    · rw [(hd.2.2.2.1 s h0).1, hp₁]
    · rw [(hd.2.2.2.2.1 s (le_of_not_ge h0)).1, hp₂]
  have hJ : d.glued.stage.path.J = (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path.J := by
    funext s
    change d.glued.stage.path.J s = gluedStageJ s₁ s₂ L s
    unfold gluedStageJ
    split_ifs with h0
    · rw [(hd.2.2.2.1 s h0).2, hp₁]
    · rw [(hd.2.2.2.2.1 s (le_of_not_ge h0)).2, hp₂]
  have hplus : d.glued.stage.path.plus = (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path.plus := by
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp d.glued.stage.path.atPlus
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path.atPlus
    let M : ℝ := max M₁ M₂
    have h1 := (hM₁ M (le_max_left _ _)).2
    have h2 := (hM₂ M (le_max_right _ _)).2
    rw [← h1, ← h2, hJ]
  have hminus : d.glued.stage.path.minus = (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path.minus := by
    obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp d.glued.stage.path.atMinus
    obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path.atMinus
    let M : ℝ := min M₁ M₂
    have h1 := (hM₁ M (min_le_left _ _)).2
    have h2 := (hM₂ M (min_le_right _ _)).2
    rw [← h1, ← h2, hJ]
  cases hpd : d.glued.stage.path
  cases hpg : (gluedStage s₁ s₂ hm L hL₁ hL₂ u_L hw_L).path
  rw [hpd, hpg] at hH hJ hplus hminus
  simp only [FloerCylinderPath.mk.injEq]
  exact ⟨hH, hJ, hminus, hplus⟩

end GluedIdentity

section PreglueCLM

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

private theorem floerCut_mem_Icc (x : ℝ) : 0 ≤ floerCut x ∧ floerCut x ≤ 1 := by
  unfold floerCut
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem floerCut_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : floerCut x = 0 := by
  unfold floerCut
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem floerCut_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : floerCut x = 1 := by
  unfold floerCut
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- Promote `d₀.preglue : m₁₀.W × m₂₀.W →ₗ[ℝ] d₀.glued.W` to a continuous linear map
`P₁.W × P₂.W →L[ℝ] W₃` via the Banach Closed Graph Theorem (`ContinuousLinearEquiv.ofBijective`)
and `L²` positivity of `B₃₀`. -/
theorem preglue_clm_of_l2
    {R₀ : ℕ}
    {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q)
    (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    {W₃ : Type} [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [CompleteSpace W₃]
    (entry₃ : d₀.glued.W ≃L[ℝ] W₃)
    (B₃₀ : W₃ →L[ℝ] W₃ →L[ℝ] ℝ)
    (hB₃_symm : ∀ u v, B₃₀ u v = B₃₀ v u)
    (hB₃_nn : ∀ u, 0 ≤ B₃₀ u u)
    (hB₃_pos : ∀ u, B₃₀ u u = 0 ↔ u = 0)
    (hB₃_rep : ∀ (u : d₀.glued.W) (ξ : PlaneCoord → T.E), d₀.glued.src.rel u ξ →
      IntegrableOn (fun y : PlaneCoord =>
        d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
          (ξ y) (ξ y)) fundStrip volume ∧
      B₃₀ (entry₃ u) (entry₃ u) = ∫ y in fundStrip,
        d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
          (ξ y) (ξ y)) :
    ∃ f : (P₁.W × P₂.W) →L[ℝ] W₃,
      ∀ w₁ w₂, f (w₁, w₂) = entry₃ (d₀.preglue (P₁.eW.symm w₁, P₂.eW.symm w₂)) := by
  let E := P₁.W × P₂.W
  let Tlin : E →ₗ[ℝ] W₃ :=
    { toFun := fun z => entry₃ (d₀.preglue (P₁.eW.symm z.1, P₂.eW.symm z.2))
      map_add' := fun a b => by
        change entry₃ (d₀.preglue (P₁.eW.symm (a.1 + b.1), P₂.eW.symm (a.2 + b.2))) = _
        rw [map_add, map_add, ← Prod.mk_add_mk, map_add, map_add]
      map_smul' := fun c a => by
        change entry₃ (d₀.preglue (P₁.eW.symm (c • a.1), P₂.eW.symm (c • a.2))) = _
        rw [_root_.map_smul, _root_.map_smul, ← Prod.smul_mk, _root_.map_smul, _root_.map_smul]; rfl }
  -- `L²` bound on `Tlin z` in terms of `P₁.C_L2 * ‖z.1‖^2 + P₂.C_L2 * ‖z.2‖^2`
  have hL2_bound : ∀ z : E, B₃₀ (Tlin z) (Tlin z) ≤ 2 * (P₁.C_L2 * ‖z.1‖ ^ 2 + P₂.C_L2 * ‖z.2‖ ^ 2) := by
    intro ⟨w₁, w₂⟩
    obtain ⟨ξ₁, hξ₁⟩ := m₁₀.src.isRealization.exists_rep (P₁.eW.symm w₁)
    obtain ⟨ξ₂, hξ₂⟩ := m₂₀.src.isRealization.exists_rep (P₂.eW.symm w₂)
    have hξ₁P : P₁.ms.rel w₁ ξ₁ := by
      have := P₁.eW_comp _ _ hξ₁; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
    have hξ₂P : P₂.ms.rel w₂ ξ₂ := by
      have := P₂.eW_comp _ _ hξ₂; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
    obtain ⟨ξ₃, hξ₃, hae₃⟩ := d₀.preglue_rep (P₁.eW.symm w₁) (P₂.eW.symm w₂) ξ₁ ξ₂ hξ₁ hξ₂
    have hB := hB₃_rep (d₀.preglue (P₁.eW.symm w₁, P₂.eW.symm w₂)) ξ₃ hξ₃
    change B₃₀ (entry₃ (d₀.preglue (P₁.eW.symm w₁, P₂.eW.symm w₂)))
      (entry₃ (d₀.preglue (P₁.eW.symm w₁, P₂.eW.symm w₂))) ≤ _
    rw [hB.2]
    have hsh : d₀.shift = !₂[0, -L] := hd₀.1
    have hpt_ae : ∀ᵐ y ∂(volume.restrict fundStrip),
        d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y) (ξ₃ y) (ξ₃ y) ≤
          2 * (m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
                 (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) +
               m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
                 (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L]))) := by
      filter_upwards [ae_restrict_of_ae hae₃] with y hy
      have hplus : y + d₀.shift = y - !₂[0, L] := by rw [hsh]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
      have hminus : y - d₀.shift = y + !₂[0, L] := by rw [hsh]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hy, hplus, hminus]
      have hadd := floerMetric_add_sq_le d₀.glued.stage.includeData.1.raw (y 1)
        (floerPoint d₀.glued.stage.map y)
        (floerCut (y 1) • ξ₁ (y - !₂[0, L])) (floerCut (-y 1) • ξ₂ (y + !₂[0, L]))
      have h1 : d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
            (floerCut (y 1) • ξ₁ (y - !₂[0, L])) (floerCut (y 1) • ξ₁ (y - !₂[0, L])) ≤
          m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
            (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) := by
        by_cases hy1 : 1 ≤ y 1
        · have hJ := (hd₀.2.2.2.1 (y 1) (by linarith)).2
          have hu : floerPoint d₀.glued.stage.map y = floerPoint m₁₀.stage.map (y - !₂[0, L]) := by
            change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
              m₁₀.stage.map.u ((((y - !₂[0, L]) 0 : ℝ) : FloerTime), (y - !₂[0, L]) 1)
            have h0 : (y - !₂[0, L]) 0 = y 0 := by change y 0 - 0 = y 0; ring
            have h1' : (y - !₂[0, L]) 1 = y 1 - L := rfl
            rw [h0, h1']; exact hd₀.2.2.2.2.2.1 _ _ hy1
          have hsc : d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
              (floerCut (y 1) • ξ₁ (y - !₂[0, L])) (floerCut (y 1) • ξ₁ (y - !₂[0, L])) =
              (floerCut (y 1)) ^ 2 * m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
                (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) := by
            have h1' : (y - !₂[0, L]) 1 = y 1 - L := rfl
            simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply,
              smul_eq_mul]
            change floerCut (y 1) * (floerCut (y 1) * T.σ.omega (floerPoint d₀.glued.stage.map y)
              (ξ₁ (y - !₂[0, L])) ((d₀.glued.stage.path.J (y 1)).endo _ (ξ₁ (y - !₂[0, L])))) = _
            rw [hJ, hu, ← h1']; ring_nf; rfl
          rw [hsc]
          have hfc := floerCut_mem_Icc (y 1)
          have hsq : (floerCut (y 1)) ^ 2 ≤ 1 := by nlinarith
          have hnn := floerMetric_nonneg' m₁₀.stage.includeData.1.raw ((y - !₂[0, L]) 1)
            (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L]))
          nlinarith
        · rw [floerCut_zero_of_le_one (le_of_not_ge hy1), zero_smul]
          simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
          exact floerMetric_nonneg' _ _ _ _
      have h2 : d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
            (floerCut (-y 1) • ξ₂ (y + !₂[0, L])) (floerCut (-y 1) • ξ₂ (y + !₂[0, L])) ≤
          m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
            (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
        by_cases hy2 : y 1 ≤ -1
        · have hJ := (hd₀.2.2.2.2.1 (y 1) (by linarith)).2
          have hu : floerPoint d₀.glued.stage.map y = floerPoint m₂₀.stage.map (y + !₂[0, L]) := by
            change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
              m₂₀.stage.map.u ((((y + !₂[0, L]) 0 : ℝ) : FloerTime), (y + !₂[0, L]) 1)
            have h0 : (y + !₂[0, L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
            have h1' : (y + !₂[0, L]) 1 = y 1 + L := rfl
            rw [h0, h1']; exact hd₀.2.2.2.2.2.2.1 _ _ hy2
          have hsc : d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
              (floerCut (-y 1) • ξ₂ (y + !₂[0, L])) (floerCut (-y 1) • ξ₂ (y + !₂[0, L])) =
              (floerCut (-y 1)) ^ 2 * m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
                (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
            have h1' : (y + !₂[0, L]) 1 = y 1 + L := rfl
            simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply,
              smul_eq_mul]
            change floerCut (-y 1) * (floerCut (-y 1) * T.σ.omega (floerPoint d₀.glued.stage.map y)
              (ξ₂ (y + !₂[0, L])) ((d₀.glued.stage.path.J (y 1)).endo _ (ξ₂ (y + !₂[0, L])))) = _
            rw [hJ, hu, ← h1']; ring_nf; rfl
          rw [hsc]
          have hfc := floerCut_mem_Icc (-y 1)
          have hsq : (floerCut (-y 1)) ^ 2 ≤ 1 := by nlinarith
          have hnn := floerMetric_nonneg' m₂₀.stage.includeData.1.raw ((y + !₂[0, L]) 1)
            (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L]))
          nlinarith
        · rw [floerCut_zero_of_le_one (by linarith), zero_smul]
          simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
          exact floerMetric_nonneg' _ _ _ _
      linarith
    have hint1 : IntegrableOn (fun y : PlaneCoord =>
        m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y))
        fundStrip volume := HoferGluing.Preglue.floerMetric_integrableOn m₁₀ _ _ ξ₁ ξ₁ hξ₁ hξ₁
    have hint2 : IntegrableOn (fun y : PlaneCoord =>
        m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))
        fundStrip volume := HoferGluing.Preglue.floerMetric_integrableOn m₂₀ _ _ ξ₂ ξ₂ hξ₂ hξ₂
    have hshift_strip : ∀ c : ℝ, (fun y : PlaneCoord => y + !₂[0, c]) ⁻¹' fundStrip = fundStrip := fun c => by
      ext y; simp [fundStrip]
    have hsh1_int : IntegrableOn (fun y : PlaneCoord =>
        m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
          (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])))
        fundStrip volume := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (!₂[0, -L])
      have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight !₂[0, -L]).measurableEmbedding
        (s := fundStrip)).mpr hint1
      rw [hshift_strip (-L)] at hcomp
      refine hcomp.congr_fun (fun y _ => ?_) measurableSet_fundStrip
      have hy : y + !₂[0, -L] = y - !₂[0, L] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
      dsimp only [Function.comp_apply]; rw [hy]
    have hsh2_int : IntegrableOn (fun y : PlaneCoord =>
        m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
          (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])))
        fundStrip volume := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (!₂[0, L])
      have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight !₂[0, L]).measurableEmbedding
        (s := fundStrip)).mpr hint2
      rwa [hshift_strip L] at hcomp
    have hsh1_eq : (∫ y in fundStrip,
        m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
          (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L]))) =
        ∫ y in fundStrip,
          m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y) := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (!₂[0, -L])
      have heq := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight !₂[0, -L]).measurableEmbedding
        (fun y => m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y))
        fundStrip
      rw [hshift_strip (-L)] at heq
      rw [← heq]
      refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
      have hy : y + !₂[0, -L] = y - !₂[0, L] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hy]
    have hsh2_eq : (∫ y in fundStrip,
        m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
          (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L]))) =
        ∫ y in fundStrip,
          m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y) := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (!₂[0, L])
      have heq := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight !₂[0, L]).measurableEmbedding
        (fun y => m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))
        fundStrip
      rwa [hshift_strip L] at heq
    have hmono := setIntegral_mono_ae_restrict hB.1 ((hsh1_int.add hsh2_int).const_mul 2) hpt_ae
    rw [integral_mul_left] at hmono
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hsh1_int hsh2_int, hsh1_eq, hsh2_eq] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (add_le_add (P₁.l2_le w₁ ξ₁ hξ₁P) (P₂.l2_le w₂ ξ₂ hξ₂P))
      (by norm_num))
  -- Closed graph subspace `Γ ⊆ E × W₃`
  let Γ : Submodule ℝ (E × W₃) :=
    { carrier := {p | p.2 = Tlin p.1}
      add_mem' := fun {a b} ha hb => by
        change a.2 + b.2 = Tlin (a.1 + b.1)
        rw [map_add, show a.2 = Tlin a.1 from ha, show b.2 = Tlin b.1 from hb]
      zero_mem' := by change (0 : W₃) = Tlin 0; rw [map_zero]
      smul_mem' := fun c {a} ha => by
        change c • a.2 = Tlin (c • a.1)
        rw [_root_.map_smul, show a.2 = Tlin a.1 from ha] }
  have hΓ_closed : IsClosed (Γ : Set (E × W₃)) := by
    haveI : FirstCountableTopology (E × W₃) := UniformSpace.firstCountableTopology _
    refine IsSeqClosed.isClosed fun u p hu htend => ?_
    change p.2 = Tlin p.1
    have ht1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp htend
    have ht2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp htend
    have hB_add : ∀ a b : W₃, B₃₀ (a + b) (a + b) ≤ 2 * (B₃₀ a a + B₃₀ b b) := fun a b => by
      have hnn := hB₃_nn (a - b)
      simp only [map_sub, ContinuousLinearMap.sub_apply, hB₃_symm b a] at hnn
      simp only [map_add, ContinuousLinearMap.add_apply, hB₃_symm b a]
      linarith
    have hle_n : ∀ n : ℕ, B₃₀ (p.2 - Tlin p.1) (p.2 - Tlin p.1) ≤
        2 * (B₃₀ (p.2 - (u n).2) (p.2 - (u n).2) +
          2 * (P₁.C_L2 * ‖(u n).1.1 - p.1.1‖ ^ 2 + P₂.C_L2 * ‖(u n).1.2 - p.1.2‖ ^ 2)) := fun n => by
      have hsp : p.2 - Tlin p.1 = (p.2 - (u n).2) + Tlin ((u n).1 - p.1) := by
        rw [map_sub, show (u n).2 = Tlin (u n).1 from hu n]; abel
      rw [hsp]
      exact (hB_add _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (hL2_bound ((u n).1 - p.1)) _) (by norm_num))
    have ht_rhs : Tendsto (fun n =>
        2 * (B₃₀ (p.2 - (u n).2) (p.2 - (u n).2) +
          2 * (P₁.C_L2 * ‖(u n).1.1 - p.1.1‖ ^ 2 + P₂.C_L2 * ‖(u n).1.2 - p.1.2‖ ^ 2)))
        atTop (𝓝 0) := by
      have hsub2 : Tendsto (fun n => p.2 - (u n).2) atTop (𝓝 0) := by
        have h0 : p.2 - p.2 = 0 := sub_self _
        rw [← h0]; exact tendsto_const_nhds.sub ht2
      have hB_t : Tendsto (fun n => B₃₀ (p.2 - (u n).2) (p.2 - (u n).2)) atTop (𝓝 0) := by
        have hcont : Continuous (fun w : W₃ => B₃₀ w w) :=
          B₃₀.continuous.clm_apply continuous_id
        have h0 : B₃₀ 0 0 = 0 := by simp
        rw [← h0]; exact hcont.continuousAt.tendsto.comp hsub2
      have hsub11 : Tendsto (fun n => ‖(u n).1.1 - p.1.1‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (u n).1.1 - p.1.1) atTop (𝓝 0) := by
          have h0 : p.1.1 - p.1.1 = 0 := sub_self _
          rw [← h0]; exact (continuous_fst.continuousAt.tendsto.comp ht1).sub tendsto_const_nhds
        have h0 : ‖(0 : P₁.W)‖ ^ 2 = 0 := by simp
        rw [← h0]; exact (continuous_norm.pow 2).continuousAt.tendsto.comp h1
      have hsub12 : Tendsto (fun n => ‖(u n).1.2 - p.1.2‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (u n).1.2 - p.1.2) atTop (𝓝 0) := by
          have h0 : p.1.2 - p.1.2 = 0 := sub_self _
          rw [← h0]; exact (continuous_snd.continuousAt.tendsto.comp ht1).sub tendsto_const_nhds
        have h0 : ‖(0 : P₂.W)‖ ^ 2 = 0 := by simp
        rw [← h0]; exact (continuous_norm.pow 2).continuousAt.tendsto.comp h1
      have htot := tendsto_const_nhds (x := (2 : ℝ)).mul
        (hB_t.add (tendsto_const_nhds (x := (2 : ℝ)).mul
          ((tendsto_const_nhds (x := P₁.C_L2).mul hsub11).add
           (tendsto_const_nhds (x := P₂.C_L2).mul hsub12))))
      have hzero_val : (2 : ℝ) * (0 + 2 * (P₁.C_L2 * 0 + P₂.C_L2 * 0)) = 0 := by ring
      rwa [hzero_val] at htot
    have hle0 : B₃₀ (p.2 - Tlin p.1) (p.2 - Tlin p.1) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht_rhs (Eventually.of_forall hle_n)
    exact sub_eq_zero.mp ((hB₃_pos _).mp (le_antisymm hle0 (hB₃_nn _)))
  haveI : CompleteSpace Γ := hΓ_closed.completeSpace_coe
  let π₁ : Γ →L[ℝ] E := (ContinuousLinearMap.fst ℝ E W₃).comp Γ.subtypeL
  have hker : LinearMap.ker (π₁ : Γ →ₗ[ℝ] E) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    apply Subtype.ext
    have h1 : a.1.1 = b.1.1 := hab
    have h2 : a.1.2 = b.1.2 := by rw [a.2, b.2, h1]
    exact Prod.ext h1 h2
  have hrange : LinearMap.range (π₁ : Γ →ₗ[ℝ] E) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    exact ⟨⟨(z, Tlin z), rfl⟩, rfl⟩
  let e₁ : Γ ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective π₁ hker hrange
  let f : E →L[ℝ] W₃ := ((ContinuousLinearMap.snd ℝ E W₃).comp Γ.subtypeL).comp e₁.symm.toContinuousLinearMap
  refine ⟨f, fun w₁ w₂ => ?_⟩
  have hπ : π₁ (e₁.symm (w₁, w₂)) = (w₁, w₂) :=
    ContinuousLinearEquiv.ofBijective_apply_symm_apply π₁ hker hrange (w₁, w₂)
  change (e₁.symm (w₁, w₂)).1.2 = Tlin (w₁, w₂)
  rw [(e₁.symm (w₁, w₂)).2]
  exact congrArg Tlin hπ

end PreglueCLM

section KernelFamilyAssembly

private def kfb_t2 (α : Type*) [MetricSpace α] : T2Space α := inferInstance

private theorem kfb_includeData_eq_of_path_map_eq {T : FloerTarget} {p r : FloerEnd T}
    {k : ℕ} {δ : ℝ} {R_a R_b : ℕ}
    {s_a : FloerStage T p r k δ R_a} {s_b : FloerStage T p r k δ R_b}
    (hp : s_a.path = s_b.path) (hm : s_a.map = s_b.map) :
    s_a.includeData.1 = s_b.includeData.1 := by
  cases s_a; cases s_b; simp only at hp hm; subst hp; subst hm; rfl

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

private theorem apply_auxCast_heq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n m : ℕ}
    (h : n = m) {f : Aux n →ₗ[ℝ] Y} {f' : Aux m →ₗ[ℝ] Y} (hf : HEq f f') (a : Aux n) :
    f a = f' (auxCast h a) := by
  subst m; cases eq_of_heq hf; rfl

private theorem apply_auxInner_heq {n m : ℕ} (h : n = m)
    {I₁ : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ} {I₂ : Aux m →ₗ[ℝ] Aux m →ₗ[ℝ] ℝ}
    (hI : HEq I₁ I₂) (a b : Aux n) :
    I₁ a b = I₂ (auxCast h a) (auxCast h b) := by
  subst m; cases eq_of_heq hI; rfl

private theorem auxCast_join {n₁ n₂ m₁ m₂ : ℕ} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂)
    (e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he : ∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    auxCast (congrArg₂ (· + ·) h₁ h₂) (e (a₁, a₂)) =
      auxJoinEquiv m₁ m₂ (auxCast h₁ a₁, auxCast h₂ a₂) := by
  subst h₁; subst h₂
  ext i
  exact he a₁ a₂ i

private def kfb_clm_contAdd (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContinuousAdd (E →L[ℝ] F) := inferInstance

private theorem auxCast_trans {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (a : Aux n₁) :
    auxCast h₂ (auxCast h₁ a) = auxCast (h₁.trans h₂) a := by
  subst h₁; subst h₂; rfl

private theorem stdAuxInnerProduct_heq {n m : ℕ} (h : n = m) :
    HEq (stdAuxInnerProduct n).inner (stdAuxInnerProduct m).inner := by
  subst h; exact HEq.rfl

private theorem kfb_glued_mem_domain
    {α₁ : unitInterval → FloerStage T p q k δ R₁}
    {α₂ : unitInterval → FloerStage T q r k δ R₂}
    {hm : ∀ τ, (α₁ τ).path.matches (α₂ τ).path}
    (hmap₁ : ∀ τ, (α₁ τ).map = (α₁ 0).map)
    (hmap₂ : ∀ τ, (α₂ τ).map = (α₂ 0).map)
    {U₁ : Set (FloerParameterFiber T p q k δ)} {U₂ : Set (FloerParameterFiber T q r k δ)}
    (hmem₁ : ∀ τ, (α₁ τ).includeData ∈ U₁) (hmem₂ : ∀ τ, (α₂ τ).includeData ∈ U₂)
    (g₁ : FloerGeometricTrivialization (α₁ 0).includeData U₁)
    (g₂ : FloerGeometricTrivialization (α₂ 0).includeData U₂)
    {R₀ : ℕ} {L : ℝ} (hL_2R : 2 * (R₀ : ℝ) + 12 ≤ L)
    (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (d₀ : FloerGluingDiagram m₁₀ m₂₀)
    (P₃_tr : FloerRealTransport T)
    (c₃ : FloerNormChoice (gluedStage (α₁ 0) (α₂ 0) (hm 0) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw)
    (hAg1 : ∀ (τ : unitInterval) (s : ℝ), -L + (R₀ : ℝ) + 1 ≤ s →
      (gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.J s = (α₁ τ).path.J (s - L) ∧
      ∀ t : FloerTime, d₀.glued.stage.map.u (t, s) = (α₁ 0).map.u (t, s - L))
    (hAg2 : ∀ (τ : unitInterval) (s : ℝ), s ≤ L - (R₀ : ℝ) - 1 →
      (gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).path.J s = (α₂ τ).path.J (s + L) ∧
      ∀ t : FloerTime, d₀.glued.stage.map.u (t, s) = (α₂ 0).map.u (t, s + L)) :
    ∀ τ : unitInterval,
      (gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂
        d₀.glued.stage.map d₀.glued.stage.weighted).includeData ∈
        floerTrivializationDomain (gluedStage (α₁ 0) (α₂ 0) (hm 0) L hL₁ hL₂
          d₀.glued.stage.map d₀.glued.stage.weighted).includeData P₃_tr c₃ := by
  let α₃ : unitInterval → FloerStage T p r k δ (gluedStageRadius R₁ R₂ L) :=
    fun τ => gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted
  intro τ
  rw [mem_domain_of_same_map (x := (α₃ τ).includeData) P₃_tr c₃ rfl]
  intro y
  rcases le_total 0 (y 1) with hy0 | hy0
  · have ha0 := hAg1 0 (y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    have haτ := hAg1 τ (y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    have heq_hc : halfComplexDiff ((α₃ 0).includeData.castPath.J (y 1))
          ((α₃ τ).includeData.castPath.J (y 1)) ((α₃ 0).includeData.castMap.outward true y) =
        halfComplexDiff ((α₁ 0).includeData.castPath.J ((y - !₂[0, L]) 1))
          ((α₁ τ).includeData.castPath.J ((y - !₂[0, L]) 1))
          ((α₁ 0).includeData.castMap.outward true (y - !₂[0, L])) := by
      have h1 : (y - !₂[0, L]) 1 = y 1 - L := rfl
      have h0 : (y - !₂[0, L]) 0 = y 0 := by change y 0 - 0 = y 0; ring
      have hu : (α₃ 0).includeData.castMap.outward true y =
          (α₁ 0).includeData.castMap.outward true (y - !₂[0, L]) := by
        change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          (α₁ 0).map.u ((((y - !₂[0, L]) 0 : ℝ) : FloerTime), (y - !₂[0, L]) 1)
        rw [h0, h1]; exact ha0.2 _
      change halfComplexDiff ((α₃ 0).path.J (y 1)) ((α₃ τ).path.J (y 1)) _ =
        halfComplexDiff ((α₁ 0).path.J ((y - !₂[0, L]) 1)) ((α₁ τ).path.J ((y - !₂[0, L]) 1)) _
      rw [h1, ha0.1, haτ.1, hu]
    rw [heq_hc]
    let f : T.E ≃L[ℝ] T.E := g₁.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem₁ τ⟩ (y - !₂[0, L])
    have hcle : f.toContinuousLinearMap =
        halfComplexDiff ((α₁ 0).includeData.castPath.J ((y - !₂[0, L]) 1))
          ((α₁ τ).includeData.castPath.J ((y - !₂[0, L]) 1))
          ((α₁ 0).includeData.castMap.outward true (y - !₂[0, L])) := by
      ext v; exact tgtTransport_apply_of_same_map g₁ (hmem₁ τ) (hmap₁ τ) (y - !₂[0, L]) v
    rw [← hcle]
    exact ⟨⟨f.toContinuousLinearMap, f.symm.toContinuousLinearMap,
      by ext v; simp, by ext v; simp⟩, rfl⟩
  · have ha0 := hAg2 0 (y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    have haτ := hAg2 τ (y 1) (by linarith [Nat.cast_nonneg (α := ℝ) R₀])
    have heq_hc : halfComplexDiff ((α₃ 0).includeData.castPath.J (y 1))
          ((α₃ τ).includeData.castPath.J (y 1)) ((α₃ 0).includeData.castMap.outward true y) =
        halfComplexDiff ((α₂ 0).includeData.castPath.J ((y + !₂[0, L]) 1))
          ((α₂ τ).includeData.castPath.J ((y + !₂[0, L]) 1))
          ((α₂ 0).includeData.castMap.outward true (y + !₂[0, L])) := by
      have h1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
      have h0 : (y + !₂[0, L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
      have hu : (α₃ 0).includeData.castMap.outward true y =
          (α₂ 0).includeData.castMap.outward true (y + !₂[0, L]) := by
        change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          (α₂ 0).map.u ((((y + !₂[0, L]) 0 : ℝ) : FloerTime), (y + !₂[0, L]) 1)
        rw [h0, h1]; exact ha0.2 _
      change halfComplexDiff ((α₃ 0).path.J (y 1)) ((α₃ τ).path.J (y 1)) _ =
        halfComplexDiff ((α₂ 0).path.J ((y + !₂[0, L]) 1)) ((α₂ τ).path.J ((y + !₂[0, L]) 1)) _
      rw [h1, ha0.1, haτ.1, hu]
    rw [heq_hc]
    let f : T.E ≃L[ℝ] T.E := g₂.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem₂ τ⟩ (y + !₂[0, L])
    have hcle : f.toContinuousLinearMap =
        halfComplexDiff ((α₂ 0).includeData.castPath.J ((y + !₂[0, L]) 1))
          ((α₂ τ).includeData.castPath.J ((y + !₂[0, L]) 1))
          ((α₂ 0).includeData.castMap.outward true (y + !₂[0, L])) := by
      ext v; exact tgtTransport_apply_of_same_map g₂ (hmem₂ τ) (hmap₂ τ) (y + !₂[0, L]) v
    rw [← hcle]
    exact ⟨⟨f.toContinuousLinearMap, f.symm.toContinuousLinearMap,
      by ext v; simp, by ext v; simp⟩, rfl⟩

/-- Injectivity of `P_ker τ ∘ preglue_aug` on `K₁(τ) × K₂(τ)` from uniform `L²` lower bound,
Neumann right inverse `L²` upper bound, and pregluing defect smallness. -/
private theorem kfb_inj_of_neumann
    {α₁ : unitInterval → FloerStage T p q k δ R₁}
    {α₂ : unitInterval → FloerStage T q r k δ R₂}
    {hm : ∀ τ, (α₁ τ).path.matches (α₂ τ).path}
    {R₀ : ℕ}
    {m₁₀ : FloerModelledDatum T p q k δ} {m₂₀ : FloerModelledDatum T q r k δ}
    (hp₁₀ : m₁₀.stage.path = (α₁ 0).path) (hp₂₀ : m₂₀.stage.path = (α₂ 0).path)
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q)
    (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    {L : ℝ} (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} (hd₀ : d₀.IsPregluing A_q L)
    {W₁ W₂ W₃ Y₃ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]
    [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    (eW₁ : P₁.W ≃L[ℝ] W₁) (eW₂ : P₂.W ≃L[ℝ] W₂)
    (ms₃ : FloerSourceModel (gluedStage (α₁ 0) (α₂ 0) (hm 0) L hL₁ hL₂
      d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1 W₃)
    (entry₃ : d₀.glued.W ≃L[ℝ] W₃)
    (hentry₃_rep : ∀ w ξ, d₀.glued.src.rel w ξ → ms₃.rel (entry₃ w) ξ)
    (D₁_p : unitInterval → (P₁.W →L[ℝ] P₁.Y)) (D₂_p : unitInterval → (P₂.W →L[ℝ] P₂.Y))
    (D₃_op : unitInterval → (W₃ →L[ℝ] Y₃))
    (K₁ : unitInterval → (P₁.W →L[ℝ] P₁.Y)) (K₂ : unitInterval → (P₂.W →L[ℝ] P₂.Y))
    (L₃_lin : Aux (C₁₀.n + C₂₀.n) →ₗ[ℝ] Y₃)
    (CutY : Y₃ →ₗ[ℝ] P₁.Y × P₂.Y)
    (A₃ : unitInterval → (Aux (C₁₀.n + C₂₀.n) × W₃ →L[ℝ] Y₃))
    (hA₃_eq : ∀ τ u, A₃ τ u = stabilizedValue (D₃_op τ) L₃_lin u)
    (B₃ : unitInterval → W₃ →L[ℝ] W₃ →L[ℝ] ℝ)
    (hB₃_rep : ∀ (τ : unitInterval) (u v : W₃) (ξ η : PlaneCoord → T.E),
      ms₃.rel u ξ → ms₃.rel v η →
      IntegrableOn (fun y : PlaneCoord =>
        (gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂
          d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.floerMetric
            (y 1) (floerPoint d₀.glued.stage.map y) (ξ y) (η y)) fundStrip volume ∧
      B₃ τ u v = ∫ y in fundStrip,
        (gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂
          d₀.glued.stage.map d₀.glued.stage.weighted).includeData.1.raw.floerMetric
            (y 1) (floerPoint d₀.glued.stage.map y) (ξ y) (η y))
    (I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n))
    (inn₃ : unitInterval → (Aux (C₁₀.n + C₂₀.n) × W₃) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × W₃) →L[ℝ] ℝ)
    (hinn₃_val : ∀ τ u v, inn₃ τ u v = I₀.inner u.1 v.1 + B₃ τ u.2 v.2)
    (P_ker : unitInterval → (Aux (C₁₀.n + C₂₀.n) × W₃) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × W₃))
    (hP_min : ∀ τ v z, A₃ τ z = 0 → inn₃ τ (v - P_ker τ v) (v - P_ker τ v) ≤ inn₃ τ (v - z) (v - z))
    (hP_pyth : ∀ τ v, inn₃ τ (P_ker τ v) (P_ker τ v) + inn₃ τ (v - P_ker τ v) (v - P_ker τ v) = inn₃ τ v v)
    (preglue_aug : ((Aux C₁₀.n × W₁) × (Aux C₂₀.n × W₂)) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × W₃))
    (hpreglue_aug_eq : ∀ a₁ w₁ a₂ w₂,
      preglue_aug ((a₁, eW₁ w₁), (a₂, eW₂ w₂)) =
        (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), entry₃ (d₀.preglue (P₁.eW.symm w₁, P₂.eW.symm w₂))))
    {C_I M_met : ℝ} (hM_met1 : 1 ≤ M_met)
    (hM_met₁ : ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (α₁ τ).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₁ 0).includeData.1.raw.floerMetric s x v v ∧
      (α₁ 0).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₁ τ).includeData.1.raw.floerMetric s x v v)
    (hM_met₂ : ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (α₂ τ).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₂ 0).includeData.1.raw.floerMetric s x v v ∧
      (α₂ 0).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₂ τ).includeData.1.raw.floerMetric s x v v)
    (hCI : 0 ≤ C_I)
    (hNeumann : ∀ (τ : unitInterval) (y : Y₃), ∃ x : Aux (C₁₀.n + C₂₀.n) × W₃,
      stabilizedValue (D₃_op τ) L₃_lin x = y ∧
      I₀.inner x.1 x.1 + B₃ 0 x.2 x.2 ≤
        4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2)) * ‖CutY y‖ ^ 2)
    (hDef_cut : ∀ (τ : unitInterval) (a₁ : Aux C₁₀.n) (w₁ : P₁.W) (a₂ : Aux C₂₀.n) (w₂ : P₂.W)
      (w_pg : W₃) (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E),
      D₁_p τ w₁ + P₁.L a₁ = 0 → D₂_p τ w₂ + P₂.L a₂ = 0 →
      P₁.ms.rel w₁ ξ₁ → P₂.ms.rel w₂ ξ₂ → ms₃.rel w_pg ξ₃ →
      AEEqOnPlane ξ₃ (fun z => floerCut (z 1) • ξ₁ (z - !₂[0, L]) + floerCut (-z 1) • ξ₂ (z + !₂[0, L])) →
      ∀ (ηK₁ ηK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        P₁.mt.rel (K₁ τ w₁) ηK₁ → P₂.mt.rel (K₂ τ w₂) ηK₂ →
        P₁.mt.rel (CutY (stabilizedValue (D₃_op τ) L₃_lin (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))).1
          (fun z => (-deriv floerCut (L - (-z 1))) • ηK₁ z) ∧
        P₂.mt.rel (CutY (stabilizedValue (D₃_op τ) L₃_lin (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂), w_pg))).2
          (fun z => (-deriv floerCut (L - z 1)) • ηK₂ z))
    {K₁₀ K₂₀ : Type} [NormedAddCommGroup K₁₀] [NormedSpace ℝ K₁₀]
    [NormedAddCommGroup K₂₀] [NormedSpace ℝ K₂₀]
    (vK₁ : unitInterval → K₁₀ →L[ℝ] Aux C₁₀.n × P₁.W)
    (vK₂ : unitInterval → K₂₀ →L[ℝ] Aux C₂₀.n × P₂.W)
    (hvK₁_ker : ∀ τ z₁, augmented (D₁_p τ) P₁.L (vK₁ τ z₁) = 0)
    (hvK₂_ker : ∀ τ z₂, augmented (D₂_p τ) P₂.L (vK₂ τ z₂) = 0)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ} (hL_M : (M : ℝ) + 2 ≤ L)
    (hL2_low : ∀ (τ : unitInterval) (z : K₁₀ × K₂₀) (ξ₁ ξ₂ : PlaneCoord → T.E),
      P₁.ms.rel (vK₁ τ z.1).2 ξ₁ → P₂.ms.rel (vK₂ τ z.2).2 ξ₂ →
      c₀ * ‖z‖ ^ 2 ≤
        I₀.inner (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1))
          (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1)) +
        (1 / M_met) *
          ((∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)},
              m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) +
           (∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)},
              m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))))
    {ε : ℝ} (hε_sq : M_met * (4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))) *
      ε ^ 2 ≤ c₀ / 2)
    (hL_def : ∀ (τ : unitInterval) (z : K₁₀ × K₂₀) (y₁ : P₁.Y) (y₂ : P₂.Y)
      (ηK₁ ηK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      P₁.mt.rel (K₁ τ (vK₁ τ z.1).2) ηK₁ →
      P₂.mt.rel (K₂ τ (vK₂ τ z.2).2) ηK₂ →
      P₁.mt.rel y₁ (fun y => (-deriv floerCut (L - (-y 1))) • ηK₁ y) →
      P₂.mt.rel y₂ (fun y => (-deriv floerCut (L - y 1)) • ηK₂ y) →
      ‖(y₁, y₂)‖ ≤ ε * ‖z‖) :
    ∀ (τ : unitInterval) (z : K₁₀ × K₂₀),
      P_ker τ (preglue_aug (((vK₁ τ z.1).1, eW₁ (vK₁ τ z.1).2),
                            ((vK₂ τ z.2).1, eW₂ (vK₂ τ z.2).2))) = 0 → z = 0 := by
  let α₃ : unitInterval → FloerStage T p r k δ (gluedStageRadius R₁ R₂ L) :=
    fun τ => gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted
  have hM_met₃ : ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (α₃ τ).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₃ 0).includeData.1.raw.floerMetric s x v v := by
    intro τ s x v
    simp only [FloerCylinderInput.floerMetric]
    change T.σ.omega x v ((gluedStageJ (α₁ τ) (α₂ τ) L s).endo x v) ≤
      M_met * T.σ.omega x v ((gluedStageJ (α₁ 0) (α₂ 0) L s).endo x v)
    unfold gluedStageJ
    split_ifs with h0
    · exact (hM_met₁ τ (s - L) x v).1
    · exact (hM_met₂ τ (s + L) x v).1
  intro τ z hzero
  set u_pg : Aux (C₁₀.n + C₂₀.n) × W₃ :=
    preglue_aug (((vK₁ τ z.1).1, eW₁ (vK₁ τ z.1).2), ((vK₂ τ z.2).1, eW₂ (vK₂ τ z.2).2))
  have hu_pg_eq : u_pg = (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1),
      entry₃ (d₀.preglue (P₁.eW.symm (vK₁ τ z.1).2, P₂.eW.symm (vK₂ τ z.2).2))) :=
    hpreglue_aug_eq _ _ _ _
  obtain ⟨(ξ₁ : PlaneCoord → T.E), hξ₁⟩ := m₁₀.src.isRealization.exists_rep (P₁.eW.symm (vK₁ τ z.1).2)
  obtain ⟨(ξ₂ : PlaneCoord → T.E), hξ₂⟩ := m₂₀.src.isRealization.exists_rep (P₂.eW.symm (vK₂ τ z.2).2)
  have hξ₁P : P₁.ms.rel (vK₁ τ z.1).2 ξ₁ := by
    have := P₁.eW_comp _ _ hξ₁; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  have hξ₂P : P₂.ms.rel (vK₂ τ z.2).2 ξ₂ := by
    have := P₂.eW_comp _ _ hξ₂; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  obtain ⟨(ξ₃ : PlaneCoord → T.E), hξ₃, hae₃⟩ := d₀.preglue_rep (P₁.eW.symm (vK₁ τ z.1).2)
    (P₂.eW.symm (vK₂ τ z.2).2) ξ₁ ξ₂ hξ₁ hξ₂
  have hξ₃_ref : ms₃.rel u_pg.2 ξ₃ := by
    rw [hu_pg_eq]; exact hentry₃_rep _ ξ₃ hξ₃
  have hsh : d₀.shift = !₂[0, -L] := hd₀.1
  have hae₃' : AEEqOnPlane ξ₃
      (fun y => floerCut (y 1) • ξ₁ (y - !₂[0, L]) + floerCut (-y 1) • ξ₂ (y + !₂[0, L])) := by
    filter_upwards [hae₃] with y hy
    have hplus : y + d₀.shift = y - !₂[0, L] := by rw [hsh]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
    have hminus : y - d₀.shift = y + !₂[0, L] := by rw [hsh]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
    change ξ₃ y = _
    rw [hy, hplus, hminus]
  have hlow : c₀ * ‖z‖ ^ 2 ≤ inn₃ τ u_pg u_pg := by
    have hbox := hL2_low τ z ξ₁ ξ₂ hξ₁P hξ₂P
    have hBτ := hB₃_rep τ u_pg.2 u_pg.2 ξ₃ ξ₃ hξ₃_ref hξ₃_ref
    rw [hinn₃_val, hBτ.2, hu_pg_eq]
    let boxM : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)}
    let S₁ : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 - L ∧ y 1 - L ≤ (M : ℝ)}
    let S₂ : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 + L ∧ y 1 + L ≤ (M : ℝ)}
    have hmS₁ : MeasurableSet S₁ :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
          ((isClosed_le continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const)).measurableSet.inter
            (isClosed_le ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const) continuous_const).measurableSet))
    have hmS₂ : MeasurableSet S₂ :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
          ((isClosed_le continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const)).measurableSet.inter
            (isClosed_le ((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const) continuous_const).measurableSet))
    have hS₁_sub : S₁ ⊆ fundStrip := fun y hy => ⟨hy.1, hy.2.1⟩
    have hS₂_sub : S₂ ⊆ fundStrip := fun y hy => ⟨hy.1, hy.2.1⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun y hy1 hy2 => by
      linarith [hy1.2.2.1, hy2.2.2.2]
    have hsplit : (∫ y in S₁, (α₃ τ).includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y) (ξ₃ y) (ξ₃ y)) +
        (∫ y in S₂, (α₃ τ).includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y) (ξ₃ y) (ξ₃ y)) ≤
        ∫ y in fundStrip, (α₃ τ).includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y) (ξ₃ y) (ξ₃ y) := by
      rw [← setIntegral_union hdisj hmS₂ (hBτ.1.mono_set hS₁_sub) (hBτ.1.mono_set hS₂_sub)]
      exact setIntegral_mono_set hBτ.1
        (Eventually.of_forall fun y => floerMetric_nonneg' _ _ _ _)
        (Eventually.of_forall (Set.union_subset hS₁_sub hS₂_sub))
    have hS₁_ge : (1 / M_met) * (∫ y in boxM, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) ≤
        ∫ y in S₁, (α₃ τ).includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y) (ξ₃ y) (ξ₃ y) := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (!₂[0, -L])
      have hpre : (fun y : PlaneCoord => y + !₂[0, -L]) ⁻¹' boxM = S₁ := by
        ext y; simp [boxM, S₁, sub_eq_add_neg]
      have heq_box : (∫ y in boxM, m₁₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) =
          ∫ y in S₁, m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
            (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) := by
        have := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight !₂[0, -L]).measurableEmbedding
          (fun y => m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y))
          boxM
        rw [hpre] at this
        rw [← this]
        refine setIntegral_congr_fun hmS₁ fun y _ => ?_
        have hy : y + !₂[0, -L] = y - !₂[0, L] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
        rw [hy]
      rw [heq_box, ← integral_mul_left]
      have hint_b1 : IntegrableOn (fun y => (1 / M_met) *
          m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
            (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])))
          S₁ volume := by
        have h1 := (HoferGluing.Preglue.floerMetric_integrableOn m₁₀ _ _ ξ₁ ξ₁ hξ₁ hξ₁).mono_set
          (fun y hy => ⟨hy.1, hy.2.1⟩ : boxM ⊆ fundStrip)
        have h2 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight !₂[0, -L]).measurableEmbedding
          (s := boxM)).mpr h1
        rw [hpre] at h2
        exact (h2.congr_fun (fun y _ => by
          have hy : y + !₂[0, -L] = y - !₂[0, L] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
          dsimp only [Function.comp_apply]
          rw [hy]) hmS₁).const_mul (1 / M_met)
      refine setIntegral_mono_ae_restrict hint_b1 (hBτ.1.mono_set hS₁_sub) ?_
      filter_upwards [ae_restrict_of_ae hae₃', ae_restrict_mem hmS₁] with y hy hyS
      have hy2 : 2 ≤ y 1 := by linarith [hyS.2.2.1]
      rw [hy, floerCut_one_of_two_le hy2, floerCut_zero_of_le_one (by linarith),
        one_smul, zero_smul, add_zero]
      have hJ : (α₃ τ).path.J (y 1) = (α₁ τ).path.J (y 1 - L) :=
        gluedStageJ_eq_left (hm τ) hL₁ hL₂ (by linarith)
      have hu : floerPoint d₀.glued.stage.map y = floerPoint m₁₀.stage.map (y - !₂[0, L]) := by
        change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₁₀.stage.map.u ((((y - !₂[0, L]) 0 : ℝ) : FloerTime), (y - !₂[0, L]) 1)
        have h0 : (y - !₂[0, L]) 0 = y 0 := by change y 0 - 0 = y 0; ring
        have h1' : (y - !₂[0, L]) 1 = y 1 - L := rfl
        rw [h0, h1']; exact hd₀.2.2.2.2.2.1 _ _ (by linarith)
      have hge := (hM_met₁ τ (y 1 - L) (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L]))).2
      have hmet_eq1 : (α₁ 0).includeData.1.raw.floerMetric (y 1 - L)
            (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) =
          m₁₀.stage.includeData.1.raw.floerMetric ((y - !₂[0, L]) 1)
            (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) := by
        simp only [FloerCylinderInput.floerMetric]
        change T.σ.omega _ _ (((α₁ 0).path.J (y 1 - L)).endo _ _) =
          T.σ.omega _ _ ((m₁₀.stage.path.J ((y - !₂[0, L]) 1)).endo _ _)
        rw [hp₁₀]; rfl
      have hmet_eq3 : (α₃ τ).includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
            (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) =
          (α₁ τ).includeData.1.raw.floerMetric (y 1 - L)
            (floerPoint m₁₀.stage.map (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) := by
        simp only [FloerCylinderInput.floerMetric]
        change T.σ.omega (floerPoint d₀.glued.stage.map y) _ (((α₃ τ).path.J (y 1)).endo _ _) = _
        rw [hJ, hu]; rfl
      rw [hmet_eq3, ← hmet_eq1, one_div, inv_mul_le_iff₀ (by linarith)]
      exact hge
    have hS₂_ge : (1 / M_met) * (∫ y in boxM, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y)) ≤
        ∫ y in S₂, (α₃ τ).includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y) (ξ₃ y) (ξ₃ y) := by
      have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) (!₂[0, L])
      have hpre : (fun y : PlaneCoord => y + !₂[0, L]) ⁻¹' boxM = S₂ := by
        ext y; simp [boxM, S₂]
      have heq_box : (∫ y in boxM, m₂₀.stage.includeData.1.raw.floerMetric (y 1)
            (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y)) =
          ∫ y in S₂, m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
            (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
        have := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight !₂[0, L]).measurableEmbedding
          (fun y => m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))
          boxM
        rw [hpre] at this
        exact this.symm
      rw [heq_box, ← integral_mul_left]
      have hint_b2 : IntegrableOn (fun y => (1 / M_met) *
          m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
            (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])))
          S₂ volume := by
        have h1 := (HoferGluing.Preglue.floerMetric_integrableOn m₂₀ _ _ ξ₂ ξ₂ hξ₂ hξ₂).mono_set
          (fun y hy => ⟨hy.1, hy.2.1⟩ : boxM ⊆ fundStrip)
        have h2 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight !₂[0, L]).measurableEmbedding
          (s := boxM)).mpr h1
        rw [hpre] at h2
        exact h2.const_mul (1 / M_met)
      refine setIntegral_mono_ae_restrict hint_b2 (hBτ.1.mono_set hS₂_sub) ?_
      filter_upwards [ae_restrict_of_ae hae₃', ae_restrict_mem hmS₂] with y hy hyS
      have hy2 : y 1 ≤ -2 := by linarith [hyS.2.2.2]
      rw [hy, floerCut_zero_of_le_one (by linarith), floerCut_one_of_two_le (by linarith),
        zero_smul, one_smul, zero_add]
      have hJ : (α₃ τ).path.J (y 1) = (α₂ τ).path.J (y 1 + L) :=
        gluedStageJ_eq_right (hm τ) hL₁ hL₂ (by linarith)
      have hu : floerPoint d₀.glued.stage.map y = floerPoint m₂₀.stage.map (y + !₂[0, L]) := by
        change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₂₀.stage.map.u ((((y + !₂[0, L]) 0 : ℝ) : FloerTime), (y + !₂[0, L]) 1)
        have h0 : (y + !₂[0, L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
        have h1' : (y + !₂[0, L]) 1 = y 1 + L := rfl
        rw [h0, h1']; exact hd₀.2.2.2.2.2.2.1 _ _ (by linarith)
      have hge := (hM_met₂ τ (y 1 + L) (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L]))).2
      have hmet_eq2 : (α₂ 0).includeData.1.raw.floerMetric (y 1 + L)
            (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) =
          m₂₀.stage.includeData.1.raw.floerMetric ((y + !₂[0, L]) 1)
            (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
        simp only [FloerCylinderInput.floerMetric]
        change T.σ.omega _ _ (((α₂ 0).path.J (y 1 + L)).endo _ _) =
          T.σ.omega _ _ ((m₂₀.stage.path.J ((y + !₂[0, L]) 1)).endo _ _)
        rw [hp₂₀]; rfl
      have hmet_eq3 : (α₃ τ).includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
            (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) =
          (α₂ τ).includeData.1.raw.floerMetric (y 1 + L)
            (floerPoint m₂₀.stage.map (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
        simp only [FloerCylinderInput.floerMetric]
        change T.σ.omega (floerPoint d₀.glued.stage.map y) _ (((α₃ τ).path.J (y 1)).endo _ _) = _
        rw [hJ, hu]; rfl
      rw [hmet_eq3, ← hmet_eq2, one_div, inv_mul_le_iff₀ (by linarith)]
      exact hge
    linarith
  have hup : inn₃ τ (u_pg - P_ker τ u_pg) (u_pg - P_ker τ u_pg) ≤ (c₀ / 2) * ‖z‖ ^ 2 := by
    obtain ⟨u_corr, hu_corr_eq, hu_corr_bd⟩ := hNeumann τ (A₃ τ u_pg)
    have hker_sub : A₃ τ (u_pg - u_corr) = 0 := by
      rw [map_sub, hA₃_eq τ u_corr, hu_corr_eq, sub_self]
    have hbest : inn₃ τ (u_pg - P_ker τ u_pg) (u_pg - P_ker τ u_pg) ≤ inn₃ τ u_corr u_corr := by
      have h := hP_min τ u_pg (u_pg - u_corr) hker_sub
      simpa [sub_sub_cancel] using h
    obtain ⟨ξ_c, hξ_c⟩ := ms₃.isRealization.exists_rep u_corr.2
    have hBcτ := hB₃_rep τ u_corr.2 u_corr.2 ξ_c ξ_c hξ_c hξ_c
    have hBc0 := hB₃_rep 0 u_corr.2 u_corr.2 ξ_c ξ_c hξ_c hξ_c
    have hB_le : B₃ τ u_corr.2 u_corr.2 ≤ M_met * B₃ 0 u_corr.2 u_corr.2 := by
      rw [hBcτ.2, hBc0.2, ← integral_mul_left]
      exact setIntegral_mono_on hBcτ.1 (hBc0.1.const_mul M_met) measurableSet_fundStrip
        fun y _ => hM_met₃ τ (y 1) (floerPoint d₀.glued.stage.map y) (ξ_c y)
    have hinn_le : inn₃ τ u_corr u_corr ≤
        M_met * (4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))) *
          ‖CutY (A₃ τ u_pg)‖ ^ 2 := by
      rw [hinn₃_val]
      have hIa : I₀.inner u_corr.1 u_corr.1 ≤ M_met * I₀.inner u_corr.1 u_corr.1 := by
        nlinarith [I₀.nonneg u_corr.1]
      have h1 : I₀.inner u_corr.1 u_corr.1 + B₃ τ u_corr.2 u_corr.2 ≤
          M_met * (I₀.inner u_corr.1 u_corr.1 + B₃ 0 u_corr.2 u_corr.2) := by linarith
      exact h1.trans (by
        have := mul_le_mul_of_nonneg_left hu_corr_bd (by linarith : 0 ≤ M_met)
        linarith)
    obtain ⟨ηK₁, hηK₁⟩ := P₁.mt.isRealization.exists_rep (K₁ τ (vK₁ τ z.1).2)
    obtain ⟨ηK₂, hηK₂⟩ := P₂.mt.isRealization.exists_rep (K₂ τ (vK₂ τ z.2).2)
    have hker1 : D₁_p τ (vK₁ τ z.1).2 + P₁.L (vK₁ τ z.1).1 = 0 := by
      rw [add_comm]; exact hvK₁_ker τ z.1
    have hker2 : D₂_p τ (vK₂ τ z.2).2 + P₂.L (vK₂ τ z.2).1 = 0 := by
      rw [add_comm]; exact hvK₂_ker τ z.2
    have hcut_rel := hDef_cut τ (vK₁ τ z.1).1 (vK₁ τ z.1).2 (vK₂ τ z.2).1 (vK₂ τ z.2).2
      u_pg.2 ξ₁ ξ₂ ξ₃ hker1 hker2 hξ₁P hξ₂P hξ₃_ref hae₃' ηK₁ ηK₂ hηK₁ hηK₂
    have hcut_eq : CutY (A₃ τ u_pg) =
        CutY (stabilizedValue (D₃_op τ) L₃_lin
          (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1), u_pg.2)) := by
      rw [hA₃_eq τ u_pg]; congr 2
      have hfst : u_pg.1 = auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1) :=
        congrArg Prod.fst hu_pg_eq
      exact Prod.ext hfst rfl
    have hcut_norm : ‖CutY (A₃ τ u_pg)‖ ≤ ε * ‖z‖ := by
      rw [hcut_eq]
      exact hL_def τ z _ _ ηK₁ ηK₂ hηK₁ hηK₂ hcut_rel.1 hcut_rel.2
    have hsq_cut : ‖CutY (A₃ τ u_pg)‖ ^ 2 ≤ (ε * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcut_norm 2
    have hC_nn : 0 ≤ M_met * (4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))) := by
      have h1 : 0 ≤ P₁.C_L2 := P₁.C_L2_nonneg
      have h2 : 0 ≤ P₂.C_L2 := P₂.C_L2_nonneg
      positivity
    calc inn₃ τ (u_pg - P_ker τ u_pg) (u_pg - P_ker τ u_pg)
        ≤ inn₃ τ u_corr u_corr := hbest
      _ ≤ M_met * (4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))) *
            ‖CutY (A₃ τ u_pg)‖ ^ 2 := hinn_le
      _ ≤ M_met * (4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))) *
            (ε * ‖z‖) ^ 2 := mul_le_mul_of_nonneg_left hsq_cut hC_nn
      _ = (M_met * (4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))) * ε ^ 2) *
            ‖z‖ ^ 2 := by ring
      _ ≤ (c₀ / 2) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg _)
  have hpy := hP_pyth τ u_pg
  have h00 : inn₃ τ (P_ker τ u_pg) (P_ker τ u_pg) = 0 := by rw [hzero, map_zero]
  have hzn : ‖z‖ ^ 2 ≤ 0 := by nlinarith [hlow, hup, hpy, h00, hc₀]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzn (sq_nonneg _)))

/-- Bijectivity of `G_fam τ` on stabilized kernels at every `τ ∈ unitInterval`, combining
injectivity with constancy of `finrank` and the endpoint gluing isomorphism `κ₀`. -/
private theorem kfb_G_bijective
    {m₁₀ m₁₁ : FloerModelledDatum T p q k δ} {m₂₀ m₂₁ : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁₀ m₂₀} {d₁ : FloerGluingDiagram m₁₁ m₂₁}
    {S₀ : FloerStabilization d₀}
    {κ₀ : (stabilizedKernel m₁₀.op S₀.L₁ × stabilizedKernel m₂₀.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃}
    {n₁ n₂ : ℕ} (hn₁₀ : S₀.n₁ = n₁) (hn₂₀ : S₀.n₂ = n₂)
    {t₁ : FloerTransport m₁₀ m₁₁} {t₂ : FloerTransport m₂₀ m₂₁} {t₃ : FloerTransport d₀.glued d₁.glued}
    {W₁P Y₁P W₂P Y₂P W₁ Y₁ W₂ Y₂ W₃ Y₃ K₁₀ K₂₀ : Type}
    [NormedAddCommGroup W₁P] [NormedSpace ℝ W₁P] [NormedAddCommGroup Y₁P] [NormedSpace ℝ Y₁P]
    [NormedAddCommGroup W₂P] [NormedSpace ℝ W₂P] [NormedAddCommGroup Y₂P] [NormedSpace ℝ Y₂P]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    [NormedAddCommGroup K₁₀] [NormedSpace ℝ K₁₀] [NormedAddCommGroup K₂₀] [NormedSpace ℝ K₂₀]
    (eW₁ : W₁P ≃L[ℝ] W₁) (eY₁ : Y₁P ≃L[ℝ] Y₁)
    (eW₂ : W₂P ≃L[ℝ] W₂) (eY₂ : Y₂P ≃L[ℝ] Y₂)
    (eW₁_t : W₁ ≃L[ℝ] t₁.W) (eY₁_t : Y₁ ≃L[ℝ] t₁.Y)
    (eW₂_t : W₂ ≃L[ℝ] t₂.W) (eY₂_t : Y₂ ≃L[ℝ] t₂.Y)
    (eW₃_t : W₃ ≃L[ℝ] t₃.W) (eY₃_t : Y₃ ≃L[ℝ] t₃.Y)
    (D₁_p : unitInterval → (W₁P →L[ℝ] Y₁P)) (D₂_p : unitInterval → (W₂P →L[ℝ] Y₂P))
    (D₃_op : unitInterval → (W₃ →L[ℝ] Y₃))
    (L₁P : Aux n₁ →ₗ[ℝ] Y₁P) (L₂P : Aux n₂ →ₗ[ℝ] Y₂P) (L₃_lin : Aux (n₁ + n₂) →ₗ[ℝ] Y₃)
    (L₁_clm : Aux n₁ →L[ℝ] t₁.Y) (L₂_clm : Aux n₂ →L[ℝ] t₂.Y) (L₃_clm : Aux (n₁ + n₂) →L[ℝ] t₃.Y)
    (hD₁_t : ∀ τ w, (t₁.path τ).1 (eW₁_t (eW₁ w)) = eY₁_t (eY₁ (D₁_p τ w)))
    (hD₂_t : ∀ τ w, (t₂.path τ).1 (eW₂_t (eW₂ w)) = eY₂_t (eY₂ (D₂_p τ w)))
    (hD₃_t : ∀ τ w, (t₃.path τ).1 (eW₃_t w) = eY₃_t (D₃_op τ w))
    (hL₁_t : ∀ a, L₁_clm a = eY₁_t (eY₁ (L₁P a)))
    (hL₂_t : ∀ a, L₂_clm a = eY₂_t (eY₂ (L₂P a)))
    (hL₃_t : ∀ a, L₃_clm a = eY₃_t (L₃_lin a))
    (hL₁_0 : ∀ a : Aux S₀.n₁, L₁_clm (auxCast hn₁₀ a) = t₁.exit (S₀.L₁ a))
    (hL₂_0 : ∀ a : Aux S₀.n₂, L₂_clm (auxCast hn₂₀ a) = t₂.exit (S₀.L₂ a))
    (hL₃_0 : ∀ a : Aux (S₀.n₁ + S₀.n₂),
      L₃_clm (auxCast (congrArg₂ (· + ·) hn₁₀ hn₂₀) a) = t₃.exit (S₀.L₃ a))
    (A₃ : unitInterval → (Aux (n₁ + n₂) × W₃ →L[ℝ] Y₃))
    (hA₃_eq : ∀ τ u, A₃ τ u = L₃_lin u.1 + D₃_op τ u.2)
    (P_ker : unitInterval → (Aux (n₁ + n₂) × W₃ →L[ℝ] Aux (n₁ + n₂) × W₃))
    (preglue_aug : ((Aux n₁ × W₁) × (Aux n₂ × W₂)) →L[ℝ] (Aux (n₁ + n₂) × W₃))
    (G_fam : unitInterval → ((Aux n₁ × t₁.W) × (Aux n₂ × t₂.W) →L[ℝ] Aux (n₁ + n₂) × t₃.W))
    (hG_fam_val : ∀ τ a₁ w₁ a₂ w₂,
      G_fam τ ((a₁, w₁), (a₂, w₂)) =
        ((P_ker τ (preglue_aug ((a₁, eW₁_t.symm w₁), (a₂, eW₂_t.symm w₂)))).1,
         eW₃_t (P_ker τ (preglue_aug ((a₁, eW₁_t.symm w₁), (a₂, eW₂_t.symm w₂)))).2))
    (hG_maps : ∀ τ (z₁ : stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap)
      (z₂ : stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap),
      G_fam τ (z₁.1, z₂.1) ∈ LinearMap.ker (stabilizedValue (t₃.path τ).1 L₃_clm.toLinearMap))
    (vK₁ : unitInterval → K₁₀ →L[ℝ] Aux n₁ × W₁P)
    (vK₂ : unitInterval → K₂₀ →L[ℝ] Aux n₂ × W₂P)
    (hvK₁_ker : ∀ τ z₁, augmented (D₁_p τ) L₁P (vK₁ τ z₁) = 0)
    (hvK₂_ker : ∀ τ z₂, augmented (D₂_p τ) L₂P (vK₂ τ z₂) = 0)
    (hvK₁_surj : ∀ τ (u : Aux n₁ × W₁P), augmented (D₁_p τ) L₁P u = 0 → ∃ z₁, vK₁ τ z₁ = u)
    (hvK₂_surj : ∀ τ (u : Aux n₂ × W₂P), augmented (D₂_p τ) L₂P u = 0 → ∃ z₂, vK₂ τ z₂ = u)
    (hvK₁_inj : ∀ τ, Function.Injective (vK₁ τ))
    (hvK₂_inj : ∀ τ, Function.Injective (vK₂ τ))
    (hG_inj_P : ∀ (τ : unitInterval) (z : K₁₀ × K₂₀),
      P_ker τ (preglue_aug (((vK₁ τ z.1).1, eW₁ (vK₁ τ z.1).2),
                            ((vK₂ τ z.2).1, eW₂ (vK₂ τ z.2).2))) = 0 → z = 0)
    (hfin_const : ∀ τ : unitInterval, Module.finrank ℝ (operatorKernel (A₃ τ)) =
      Module.finrank ℝ (operatorKernel (A₃ 0))) :
    ∀ τ, Function.Bijective (fun z :
      stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap ×
      stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap =>
      (⟨G_fam τ (z.1.1, z.2.1), hG_maps τ z.1 z.2⟩ :
        stabilizedKernel (t₃.path τ).1 L₃_clm.toLinearMap)) := by
  intro τ
  let φ : (stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap ×
      stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap) →ₗ[ℝ]
      stabilizedKernel (t₃.path τ).1 L₃_clm.toLinearMap :=
    { toFun := fun z => ⟨G_fam τ (z.1.1, z.2.1), hG_maps τ z.1 z.2⟩
      map_add' := fun a b => Subtype.ext (by simpa using map_add (G_fam τ) (a.1.1, a.2.1) (b.1.1, b.2.1))
      map_smul' := fun c a => Subtype.ext (by simpa using _root_.map_smul (G_fam τ) c (a.1.1, a.2.1)) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨⟨a₁, w₁⟩, hz₁⟩, ⟨⟨a₂, w₂⟩, hz₂⟩⟩ h0
    have hker1 : augmented (D₁_p τ) L₁P (a₁, eW₁.symm (eW₁_t.symm w₁)) = 0 := by
      apply eY₁.injective; apply eY₁_t.injective
      rw [map_zero, map_zero]
      change eY₁_t (eY₁ (L₁P a₁ + D₁_p τ (eW₁.symm (eW₁_t.symm w₁)))) = 0
      rw [map_add, map_add, ← hL₁_t, ← hD₁_t, eW₁.apply_symm_apply, eW₁_t.apply_symm_apply]
      exact hz₁
    have hker2 : augmented (D₂_p τ) L₂P (a₂, eW₂.symm (eW₂_t.symm w₂)) = 0 := by
      apply eY₂.injective; apply eY₂_t.injective
      rw [map_zero, map_zero]
      change eY₂_t (eY₂ (L₂P a₂ + D₂_p τ (eW₂.symm (eW₂_t.symm w₂)))) = 0
      rw [map_add, map_add, ← hL₂_t, ← hD₂_t, eW₂.apply_symm_apply, eW₂_t.apply_symm_apply]
      exact hz₂
    obtain ⟨k₁, hk₁⟩ := hvK₁_surj τ _ hker1
    obtain ⟨k₂, hk₂⟩ := hvK₂_surj τ _ hker2
    have h1a : (vK₁ τ k₁).1 = a₁ := congrArg Prod.fst hk₁
    have h1w : eW₁ (vK₁ τ k₁).2 = eW₁_t.symm w₁ := by
      have := congrArg (fun p => eW₁ p.2) hk₁; simpa using this
    have h2a : (vK₂ τ k₂).1 = a₂ := congrArg Prod.fst hk₂
    have h2w : eW₂ (vK₂ τ k₂).2 = eW₂_t.symm w₂ := by
      have := congrArg (fun p => eW₂ p.2) hk₂; simpa using this
    have hP0 : P_ker τ (preglue_aug (((vK₁ τ k₁).1, eW₁ (vK₁ τ k₁).2),
        ((vK₂ τ k₂).1, eW₂ (vK₂ τ k₂).2))) = 0 := by
      have hval := congrArg Subtype.val h0
      change G_fam τ ((a₁, w₁), (a₂, w₂)) = (0, 0) at hval
      rw [hG_fam_val] at hval
      have hfst : (P_ker τ (preglue_aug ((a₁, eW₁_t.symm w₁), (a₂, eW₂_t.symm w₂)))).1 = 0 :=
        congrArg Prod.fst hval
      have hsnd : eW₃_t (P_ker τ (preglue_aug ((a₁, eW₁_t.symm w₁), (a₂, eW₂_t.symm w₂)))).2 = 0 :=
        congrArg Prod.snd hval
      rw [h1a, h1w, h2a, h2w]
      exact Prod.ext hfst (eW₃_t.injective (by rw [hsnd]; change 0 = eW₃_t 0; rw [map_zero]))
    have hk0 : (k₁, k₂) = 0 := hG_inj_P τ (k₁, k₂) hP0
    have hk10 : k₁ = 0 := congrArg Prod.fst hk0
    have hk20 : k₂ = 0 := congrArg Prod.snd hk0
    rw [hk10, map_zero] at hk₁
    rw [hk20, map_zero] at hk₂
    refine Prod.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hk₁).symm ?_))
      (Subtype.ext (Prod.ext (congrArg Prod.fst hk₂).symm ?_))
    · have := congrArg (fun p => eW₁_t (eW₁ p.2)) hk₁; simpa using this.symm
    · have := congrArg (fun p => eW₂_t (eW₂ p.2)) hk₂; simpa using this.symm
  haveI : FiniteDimensional ℝ (stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap) :=
    finiteDimensional_ker_augmented (t₁.path τ).1 (t₁.path τ).2 L₁_clm.toLinearMap
  haveI : FiniteDimensional ℝ (stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap) :=
    finiteDimensional_ker_augmented (t₂.path τ).1 (t₂.path τ).2 L₂_clm.toLinearMap
  haveI : FiniteDimensional ℝ (stabilizedKernel (t₃.path τ).1 L₃_clm.toLinearMap) :=
    finiteDimensional_ker_augmented (t₃.path τ).1 (t₃.path τ).2 L₃_clm.toLinearMap
  have hK1_eq : ∀ s : unitInterval, K₁₀ ≃ₗ[ℝ] stabilizedKernel (t₁.path s).1 L₁_clm.toLinearMap := fun s => by
    let f : K₁₀ →ₗ[ℝ] stabilizedKernel (t₁.path s).1 L₁_clm.toLinearMap :=
      { toFun := fun k => ⟨((vK₁ s k).1, eW₁_t (eW₁ (vK₁ s k).2)), by
          change L₁_clm (vK₁ s k).1 + (t₁.path s).1 (eW₁_t (eW₁ (vK₁ s k).2)) = 0
          rw [hL₁_t, hD₁_t, ← map_add, ← map_add]
          change eY₁_t (eY₁ (augmented (D₁_p s) L₁P (vK₁ s k))) = 0
          rw [hvK₁_ker s k, map_zero, map_zero]⟩
        map_add' := fun a b => Subtype.ext (by simp [map_add])
        map_smul' := fun c a => Subtype.ext (by simp [_root_.map_smul]) }
    exact LinearEquiv.ofBijective f
      ⟨fun a b hab => hvK₁_inj s (Prod.ext (congrArg (fun p => p.1.1) hab)
          (eW₁.injective (eW₁_t.injective (congrArg (fun p => p.1.2) hab)))),
       fun ⟨⟨a₁, w₁⟩, hz₁⟩ => by
        have hker : augmented (D₁_p s) L₁P (a₁, eW₁.symm (eW₁_t.symm w₁)) = 0 := by
          apply eY₁.injective; apply eY₁_t.injective
          rw [map_zero, map_zero]
          change eY₁_t (eY₁ (L₁P a₁ + D₁_p s (eW₁.symm (eW₁_t.symm w₁)))) = 0
          rw [map_add, map_add, ← hL₁_t, ← hD₁_t, eW₁.apply_symm_apply, eW₁_t.apply_symm_apply]
          exact hz₁
        obtain ⟨k, hk⟩ := hvK₁_surj s _ hker
        have hk1 : (vK₁ s k).1 = a₁ := congrArg Prod.fst hk
        refine ⟨k, Subtype.ext (Prod.ext hk1 ?_)⟩
        have := congrArg (fun p => eW₁_t (eW₁ p.2)) hk; simpa using this⟩
  have hK2_eq : ∀ s : unitInterval, K₂₀ ≃ₗ[ℝ] stabilizedKernel (t₂.path s).1 L₂_clm.toLinearMap := fun s => by
    let f : K₂₀ →ₗ[ℝ] stabilizedKernel (t₂.path s).1 L₂_clm.toLinearMap :=
      { toFun := fun k => ⟨((vK₂ s k).1, eW₂_t (eW₂ (vK₂ s k).2)), by
          change L₂_clm (vK₂ s k).1 + (t₂.path s).1 (eW₂_t (eW₂ (vK₂ s k).2)) = 0
          rw [hL₂_t, hD₂_t, ← map_add, ← map_add]
          change eY₂_t (eY₂ (augmented (D₂_p s) L₂P (vK₂ s k))) = 0
          rw [hvK₂_ker s k, map_zero, map_zero]⟩
        map_add' := fun a b => Subtype.ext (by simp [map_add])
        map_smul' := fun c a => Subtype.ext (by simp [_root_.map_smul]) }
    exact LinearEquiv.ofBijective f
      ⟨fun a b hab => hvK₂_inj s (Prod.ext (congrArg (fun p => p.1.1) hab)
          (eW₂.injective (eW₂_t.injective (congrArg (fun p => p.1.2) hab)))),
       fun ⟨⟨a₂, w₂⟩, hz₂⟩ => by
        have hker : augmented (D₂_p s) L₂P (a₂, eW₂.symm (eW₂_t.symm w₂)) = 0 := by
          apply eY₂.injective; apply eY₂_t.injective
          rw [map_zero, map_zero]
          change eY₂_t (eY₂ (L₂P a₂ + D₂_p s (eW₂.symm (eW₂_t.symm w₂)))) = 0
          rw [map_add, map_add, ← hL₂_t, ← hD₂_t, eW₂.apply_symm_apply, eW₂_t.apply_symm_apply]
          exact hz₂
        obtain ⟨k, hk⟩ := hvK₂_surj s _ hker
        have hk2 : (vK₂ s k).1 = a₂ := congrArg Prod.fst hk
        refine ⟨k, Subtype.ext (Prod.ext hk2 ?_)⟩
        have := congrArg (fun p => eW₂_t (eW₂ p.2)) hk; simpa using this⟩
  have hK3_eq : ∀ s : unitInterval,
      operatorKernel (A₃ s) ≃ₗ[ℝ] stabilizedKernel (t₃.path s).1 L₃_clm.toLinearMap := fun s => by
    let f : operatorKernel (A₃ s) →ₗ[ℝ] stabilizedKernel (t₃.path s).1 L₃_clm.toLinearMap :=
      { toFun := fun u => ⟨(u.1.1, eW₃_t u.1.2), by
          change L₃_clm u.1.1 + (t₃.path s).1 (eW₃_t u.1.2) = 0
          rw [hL₃_t, hD₃_t, ← map_add, ← hA₃_eq]
          rw [show A₃ s u.1 = 0 from u.2, map_zero]⟩
        map_add' := fun a b => Subtype.ext (by simp [map_add])
        map_smul' := fun c a => Subtype.ext (by simp [_root_.map_smul]) }
    exact LinearEquiv.ofBijective f
      ⟨fun a b hab => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) hab)
          (eW₃_t.injective (congrArg (fun p => p.1.2) hab))),
       fun ⟨⟨a₃, w₃⟩, hz₃⟩ => by
        refine ⟨⟨(a₃, eW₃_t.symm w₃), ?_⟩, Subtype.ext (Prod.ext rfl (eW₃_t.apply_symm_apply w₃))⟩
        apply eY₃_t.injective; rw [map_zero]
        change eY₃_t (A₃ s (a₃, eW₃_t.symm w₃)) = 0
        rw [hA₃_eq, map_add, ← hL₃_t, ← hD₃_t, eW₃_t.apply_symm_apply]; exact hz₃⟩
  have hsrc₁ : (t₁.path 0).1 = conjugated m₁₀.op t₁.entry t₁.exit := congrArg Subtype.val t₁.path.source
  have hsrc₂ : (t₂.path 0).1 = conjugated m₂₀.op t₂.entry t₂.exit := congrArg Subtype.val t₂.path.source
  have hsrc₃ : (t₃.path 0).1 = conjugated d₀.glued.op t₃.entry t₃.exit := congrArg Subtype.val t₃.path.source
  let c₁₀ := (stabilizedKernelConj m₁₀.op t₁.entry t₁.exit S₀.L₁ L₁_clm.toLinearMap
    (auxCast hn₁₀) (fun a => (hL₁_0 a).symm)).trans (stabilizedKernelEq hsrc₁.symm)
  let c₂₀ := (stabilizedKernelConj m₂₀.op t₂.entry t₂.exit S₀.L₂ L₂_clm.toLinearMap
    (auxCast hn₂₀) (fun a => (hL₂_0 a).symm)).trans (stabilizedKernelEq hsrc₂.symm)
  let c₃₀ := (stabilizedKernelConj d₀.glued.op t₃.entry t₃.exit S₀.L₃ L₃_clm.toLinearMap
    (auxCast (congrArg₂ (· + ·) hn₁₀ hn₂₀)) (fun a => (hL₃_0 a).symm)).trans
    (stabilizedKernelEq hsrc₃.symm)
  have hfin_eq : Module.finrank ℝ (stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap ×
      stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap) =
      Module.finrank ℝ (stabilizedKernel (t₃.path τ).1 L₃_clm.toLinearMap) := by
    calc Module.finrank ℝ (stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap ×
            stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap)
        = Module.finrank ℝ (K₁₀ × K₂₀) := ((hK1_eq τ).prod (hK2_eq τ)).symm.finrank_eq
      _ = Module.finrank ℝ (stabilizedKernel (t₁.path 0).1 L₁_clm.toLinearMap ×
            stabilizedKernel (t₂.path 0).1 L₂_clm.toLinearMap) := ((hK1_eq 0).prod (hK2_eq 0)).finrank_eq
      _ = Module.finrank ℝ (stabilizedKernel m₁₀.op S₀.L₁ × stabilizedKernel m₂₀.op S₀.L₂) :=
          (c₁₀.prod c₂₀).symm.finrank_eq
      _ = Module.finrank ℝ (stabilizedKernel d₀.glued.op S₀.L₃) := κ₀.finrank_eq
      _ = Module.finrank ℝ (stabilizedKernel (t₃.path 0).1 L₃_clm.toLinearMap) := c₃₀.finrank_eq
      _ = Module.finrank ℝ (operatorKernel (A₃ 0)) := (hK3_eq 0).symm.finrank_eq
      _ = Module.finrank ℝ (operatorKernel (A₃ τ)) := (hfin_const τ).symm
      _ = Module.finrank ℝ (stabilizedKernel (t₃.path τ).1 L₃_clm.toLinearMap) := (hK3_eq τ).finrank_eq
  exact ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hφ_inj⟩

/-- Endpoint identification of `G_fam` at `τ = 0` or `τ = 1` by uniqueness of `L²`-orthogonal
projection onto the stabilized kernel. -/
private theorem kfb_G_endpoint_unique
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} {S : FloerStabilization d}
    {κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃}
    (hκ : S.Glued κ)
    {n₁ n₂ : ℕ} (hn₁ : S.n₁ = n₁) (hn₂ : S.n₂ = n₂)
    {I₀ : AuxInnerProduct (n₁ + n₂)} (hI_heq : HEq S.innerF I₀.inner)
    {W₁t W₂t W₃t Y₃t W₃ Y₃ : Type}
    [NormedAddCommGroup W₁t] [NormedSpace ℝ W₁t]
    [NormedAddCommGroup W₂t] [NormedSpace ℝ W₂t]
    [NormedAddCommGroup W₃t] [NormedSpace ℝ W₃t]
    [NormedAddCommGroup Y₃t] [NormedSpace ℝ Y₃t]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]
    [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    (eW₃_t : W₃ ≃L[ℝ] W₃t) (eY₃_t : Y₃ ≃L[ℝ] Y₃t)
    (ent₁ : m₁.W ≃L[ℝ] W₁t) (ent₂ : m₂.W ≃L[ℝ] W₂t)
    (ent₃ : d.glued.W ≃L[ℝ] W₃t) (ext₃ : d.glued.Y ≃L[ℝ] Y₃t)
    (D₃t : W₃t →L[ℝ] Y₃t) (hD₃t_conj : D₃t = conjugated d.glued.op ent₃ ext₃)
    (D₃_op : W₃ →L[ℝ] Y₃) (hD₃_t : ∀ w, D₃t (eW₃_t w) = eY₃_t (D₃_op w))
    (L₃_lin : Aux (n₁ + n₂) →ₗ[ℝ] Y₃) (L₃_clm : Aux (n₁ + n₂) →L[ℝ] Y₃t)
    (hL₃_t : ∀ a, L₃_clm a = eY₃_t (L₃_lin a))
    (hL₃_end : ∀ a : Aux (S.n₁ + S.n₂),
      L₃_clm (auxCast (congrArg₂ (· + ·) hn₁ hn₂) a) = ext₃ (S.L₃ a))
    (A₃ : Aux (n₁ + n₂) × W₃ →L[ℝ] Y₃)
    (hA₃_eq : ∀ u, A₃ u = L₃_lin u.1 + D₃_op u.2)
    (B₃ : W₃ →L[ℝ] W₃ →L[ℝ] ℝ)
    (hB₃_eq : ∀ (u v : d.glued.W) (hu : u ∈ d.L2Sub) (hv : v ∈ d.L2Sub),
      B₃ (eW₃_t.symm (ent₃ u)) (eW₃_t.symm (ent₃ v)) = d.inner ⟨u, hu⟩ ⟨v, hv⟩)
    (inn₃ : (Aux (n₁ + n₂) × W₃) →L[ℝ] (Aux (n₁ + n₂) × W₃) →L[ℝ] ℝ)
    (hinn₃_val : ∀ u v, inn₃ u v = I₀.inner u.1 v.1 + B₃ u.2 v.2)
    (hinn₃_pos : ∀ u, inn₃ u u = 0 ↔ u = 0)
    (P_ker : (Aux (n₁ + n₂) × W₃) →L[ℝ] (Aux (n₁ + n₂) × W₃))
    (hP_mem : ∀ v, A₃ (P_ker v) = 0)
    (hP_ortho : ∀ v k, A₃ k = 0 → inn₃ (v - P_ker v) k = 0)
    (G_end : ((Aux n₁ × W₁t) × (Aux n₂ × W₂t)) →L[ℝ] Aux (n₁ + n₂) × W₃t)
    (z₁ : stabilizedKernel m₁.op S.L₁) (z₂ : stabilizedKernel m₂.op S.L₂)
    (hG_eq : G_end ((auxCast hn₁ z₁.1.1, ent₁ z₁.1.2), (auxCast hn₂ z₂.1.1, ent₂ z₂.1.2)) =
      ((P_ker (auxCast (congrArg₂ (· + ·) hn₁ hn₂) (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).1,
               eW₃_t.symm (ent₃ (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).2))).1,
       eW₃_t (P_ker (auxCast (congrArg₂ (· + ·) hn₁ hn₂) (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).1,
               eW₃_t.symm (ent₃ (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).2))).2)) :
    G_end ((auxCast hn₁ z₁.1.1, ent₁ z₁.1.2), (auxCast hn₂ z₂.1.1, ent₂ z₂.1.2)) =
      (auxCast (congrArg₂ (· + ·) hn₁ hn₂) (κ (z₁, z₂)).1.1, ent₃ (κ (z₁, z₂)).1.2) := by
  let entry : d.glued.W ≃L[ℝ] W₃ := ent₃.trans eW₃_t.symm
  let v_pg : Aux (n₁ + n₂) × W₃ :=
    (auxCast (congrArg₂ (· + ·) hn₁ hn₂) (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).1,
     entry (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).2)
  let q_κ : Aux (n₁ + n₂) × W₃ :=
    (auxCast (congrArg₂ (· + ·) hn₁ hn₂) (κ (z₁, z₂)).1.1, entry (κ (z₁, z₂)).1.2)
  have hq_ker : A₃ q_κ = 0 := by
    apply eY₃_t.injective; rw [map_zero, hA₃_eq, map_add, ← hL₃_t, ← hD₃_t]
    have heW : eW₃_t (entry (κ (z₁, z₂)).1.2) = ent₃ (κ (z₁, z₂)).1.2 := eW₃_t.apply_symm_apply _
    rw [heW, hD₃t_conj, hL₃_end]
    change ext₃ (S.L₃ (κ (z₁, z₂)).1.1) +
      ext₃ (d.glued.op (ent₃.symm (ent₃ (κ (z₁, z₂)).1.2))) = 0
    rw [ent₃.symm_apply_apply, ← map_add, show S.L₃ (κ (z₁, z₂)).1.1 + d.glued.op (κ (z₁, z₂)).1.2 = 0 from (κ (z₁, z₂)).2, map_zero]
  have hq_ortho : ∀ k : Aux (n₁ + n₂) × W₃, A₃ k = 0 → inn₃ (v_pg - q_κ) k = 0 := by
    intro k hk
    let k₀ : stabilizedKernel d.glued.op S.L₃ :=
      ⟨((auxCast (congrArg₂ (· + ·) hn₁ hn₂)).symm k.1, entry.symm k.2), by
        apply ext₃.injective; rw [map_zero]
        change ext₃ (S.L₃ ((auxCast (congrArg₂ (· + ·) hn₁ hn₂)).symm k.1) +
          d.glued.op (entry.symm k.2)) = 0
        rw [map_add]
        have h1 : ext₃ (d.glued.op (entry.symm k.2)) = D₃t (eW₃_t k.2) := by
          rw [hD₃t_conj]; rfl
        have h2 : ext₃ (S.L₃ ((auxCast (congrArg₂ (· + ·) hn₁ hn₂)).symm k.1)) = L₃_clm k.1 := by
          rw [← hL₃_end, LinearEquiv.apply_symm_apply]
        rw [h1, h2, hD₃_t, hL₃_t, ← map_add, ← hA₃_eq, hk, map_zero]⟩
    have hortho := S.proj_ortho (z₁, z₂) k₀
    have hpr_eq : S.proj (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)) = (κ (z₁, z₂)).1 := (hκ (z₁, z₂)).symm
    rw [hinn₃_val]
    have hI_eq : I₀.inner (v_pg.1 - q_κ.1) k.1 =
        S.innerF ((d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).1 -
          (S.proj (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂))).1) k₀.1.1 := by
      change I₀.inner (auxCast _ _ - auxCast _ _) k.1 = _
      have hk1 : k.1 = auxCast (congrArg₂ (· + ·) hn₁ hn₂) k₀.1.1 :=
        ((auxCast (congrArg₂ (· + ·) hn₁ hn₂)).apply_symm_apply k.1).symm
      rw [← map_sub, hk1, apply_auxInner_heq (congrArg₂ (· + ·) hn₁ hn₂) hI_heq, hpr_eq]
    have hB_eq : B₃ (v_pg.2 - q_κ.2) k.2 =
        d.inner ⟨(d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).2 -
            (S.proj (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂))).2,
          d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S.kernel_le _ (S.proj_mem (z₁, z₂)))⟩
          ⟨k₀.1.2, S.kernel_le _ k₀.2⟩ := by
      have hsub : v_pg.2 - q_κ.2 = entry ((d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).2 - (κ (z₁, z₂)).1.2) :=
        (map_sub entry _ _).symm
      have hk2 : k.2 = entry k₀.1.2 := (entry.apply_symm_apply k.2).symm
      rw [hsub, hk2]
      have hmem_κ : (d.preglueKernel S.e S.L₁ S.L₂ (z₁, z₂)).2 - (κ (z₁, z₂)).1.2 ∈ d.L2Sub :=
        d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
          (S.kernel_le _ (κ (z₁, z₂)).2)
      change B₃ (eW₃_t.symm (ent₃ _)) (eW₃_t.symm (ent₃ _)) = _
      rw [hB₃_eq _ _ hmem_κ (S.kernel_le _ k₀.2)]
      congr 2
      exact Subtype.ext (by dsimp only; rw [hpr_eq])
    change I₀.inner (v_pg.1 - q_κ.1) k.1 + B₃ (v_pg.2 - q_κ.2) k.2 = 0
    rw [hI_eq, hB_eq]; exact hortho
  have hdiff_ker : A₃ (P_ker v_pg - q_κ) = 0 := by rw [map_sub, hP_mem, hq_ker, sub_self]
  have hdiff0 : inn₃ (P_ker v_pg - q_κ) (P_ker v_pg - q_κ) = 0 := by
    calc inn₃ (P_ker v_pg - q_κ) (P_ker v_pg - q_κ)
        = inn₃ ((v_pg - q_κ) - (v_pg - P_ker v_pg)) (P_ker v_pg - q_κ) := by congr 1; abel_nf
      _ = inn₃ (v_pg - q_κ) (P_ker v_pg - q_κ) - inn₃ (v_pg - P_ker v_pg) (P_ker v_pg - q_κ) := by
          rw [map_sub inn₃, ContinuousLinearMap.sub_apply]
      _ = 0 := by rw [hq_ortho _ hdiff_ker, hP_ortho v_pg _ hdiff_ker, sub_self]
  have heq : P_ker v_pg = q_κ := sub_eq_zero.mp ((hinn₃_pos _).mp hdiff0)
  rw [hG_eq]
  change ((P_ker v_pg).1, eW₃_t (P_ker v_pg).2) = _
  rw [heq]
  exact Prod.ext rfl (eW₃_t.apply_symm_apply _)

/-- Assemble `t₃* : FloerTransport d₀.glued d₁.glued` and
`FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁* t₂* t₃*` at a fixed neck length `L ≥ L₀`. -/
theorem build_twoPiece_kernelFamily
    (α₁ : unitInterval → FloerStage T p q k δ R₁)
    (α₂ : unitInterval → FloerStage T q r k δ R₂)
    (hα₁ : @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) α₁)
    (hα₂ : @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) α₂)
    (hm : ∀ τ, (α₁ τ).path.matches (α₂ τ).path)
    (hmap₁ : ∀ τ, (α₁ τ).map = (α₁ 0).map)
    (hmap₂ : ∀ τ, (α₂ τ).map = (α₂ 0).map)
    {R₀ : ℕ} (hR₁ : R₁ ≤ R₀) (hR₂ : R₂ ≤ R₀)
    {m₁₀ m₁₁ : FloerModelledDatum T p q k δ}
    {m₂₀ m₂₁ : FloerModelledDatum T q r k δ}
    (hp₁₀ : m₁₀.stage.path = (α₁ 0).path) (hm₁₀ : m₁₀.stage.map = (α₁ 0).map)
    (hp₁₁ : m₁₁.stage.path = (α₁ 1).path) (hm₁₁ : m₁₁.stage.map = (α₁ 1).map)
    (hp₂₀ : m₂₀.stage.path = (α₂ 0).path) (hm₂₀ : m₂₀.stage.map = (α₂ 0).map)
    (hp₂₁ : m₂₁.stage.path = (α₂ 1).path) (hm₂₁ : m₂₁.stage.map = (α₂ 1).map)
    (hSm₁ : IsSmoothEndConstantAt m₁₀ R₀) (hSm₂ : IsSmoothEndConstantAt m₂₀ R₀)
    {C₁₀ : FloerCompactStabilization m₁₀} {C₂₀ : FloerCompactStabilization m₂₀}
    {C₁₁ : FloerCompactStabilization m₁₁} {C₂₁ : FloerCompactStabilization m₂₁}
    (hn₁_eq : C₁₁.n = C₁₀.n) (hn₂_eq : C₂₁.n = C₂₀.n)
    (hC₁_supp : ∀ a : Aux C₁₀.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₁₀.tgt.rel (C₁₀.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0)
    (hC₂_supp : ∀ a : Aux C₂₀.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m₂₀.tgt.rel (C₂₀.L a) η ∧ ∀ y : PlaneCoord, (R₀ : ℝ) ≤ |y 1| → η y = 0)
    {A_p : FloerTube p} {A_q : FloerTube q} {A_r : FloerTube r}
    (P₁ : AdaptedPiece m₁₀ C₁₀ R₀ A_p A_q)
    (P₂ : AdaptedPiece m₂₀ C₂₀ R₀ A_q A_r)
    -- Trivializations & transports on pieces 1 and 2
    {U₁ : Set (FloerParameterFiber T p q k δ)} {U₂ : Set (FloerParameterFiber T q r k δ)}
    (hmem₁ : ∀ τ, (α₁ τ).includeData ∈ U₁) (hmem₂ : ∀ τ, (α₂ τ).includeData ∈ U₂)
    (g₁ : FloerGeometricTrivialization (α₁ 0).includeData U₁)
    (g₂ : FloerGeometricTrivialization (α₂ 0).includeData U₂)
    (t₁ : FloerTransport m₁₀ m₁₁) (t₂ : FloerTransport m₂₀ m₂₁)
    (eW₁_t : g₁.W ≃L[ℝ] t₁.W) (eY₁_t : g₁.Y ≃L[ℝ] t₁.Y)
    (eW₂_t : g₂.W ≃L[ℝ] t₂.W) (eY₂_t : g₂.Y ≃L[ℝ] t₂.Y)
    (eW₁ : P₁.W ≃L[ℝ] g₁.W) (eY₁ : P₁.Y ≃L[ℝ] g₁.Y)
    (eW₂ : P₂.W ≃L[ℝ] g₂.W) (eY₂ : P₂.Y ≃L[ℝ] g₂.Y)
    (heW₁ : ∀ w ξ, P₁.ms.rel w ξ → g₁.toTrivialization.srcRef.rel (eW₁ w) ξ)
    (heY₁ : ∀ y η, P₁.mt.rel y η → g₁.toTrivialization.tgtRef.rel (eY₁ y) η)
    (heW₂ : ∀ w ξ, P₂.ms.rel w ξ → g₂.toTrivialization.srcRef.rel (eW₂ w) ξ)
    (heY₂ : ∀ y η, P₂.mt.rel y η → g₂.toTrivialization.tgtRef.rel (eY₂ y) η)
    (ht₁_entry0 : ∀ w : m₁₀.W, eW₁_t.symm (t₁.entry w) = eW₁ (P₁.eW w))
    (ht₁_exit0 : ∀ y : m₁₀.Y, eY₁_t.symm (t₁.exit y) = eY₁ (P₁.eY y))
    (ht₂_entry0 : ∀ w : m₂₀.W, eW₂_t.symm (t₂.entry w) = eW₂ (P₂.eW w))
    (ht₂_exit0 : ∀ y : m₂₀.Y, eY₂_t.symm (t₂.exit y) = eY₂ (P₂.eY y))
    (ht₁_entry1 : ∀ w ξ, m₁₁.src.rel w ξ → g₁.toTrivialization.srcRef.rel (eW₁_t.symm (t₁.entry' w)) ξ)
    (ht₂_entry1 : ∀ w ξ, m₂₁.src.rel w ξ → g₂.toTrivialization.srcRef.rel (eW₂_t.symm (t₂.entry' w)) ξ)
    (ht₁_exit1 : ∀ w η, m₁₁.tgt.rel w η →
      (g₁.toTrivialization.tgtModel ⟨(α₁ 1).includeData, hmem₁ 1⟩).rel
        (g₁.toTrivialization.tgtIso ⟨(α₁ 1).includeData, hmem₁ 1⟩ (eY₁_t.symm (t₁.exit' w))) η)
    (ht₂_exit1 : ∀ w η, m₂₁.tgt.rel w η →
      (g₂.toTrivialization.tgtModel ⟨(α₂ 1).includeData, hmem₂ 1⟩).rel
        (g₂.toTrivialization.tgtIso ⟨(α₂ 1).includeData, hmem₂ 1⟩ (eY₂_t.symm (t₂.exit' w))) η)
    (hC₁₁_L : ∀ a : Aux C₁₁.n, eY₁_t.symm (t₁.exit' (C₁₁.L a)) = eY₁ (P₁.L (auxCast hn₁_eq a)))
    (hC₂₁_L : ∀ a : Aux C₂₁.n, eY₂_t.symm (t₂.exit' (C₂₁.L a)) = eY₂ (P₂.L (auxCast hn₂_eq a)))
    -- Pulled-back piece operators, commutators, and uniform bounds on `[0, 1]`
    (D₁_p : unitInterval → (P₁.W →L[ℝ] P₁.Y)) (D₂_p : unitInterval → (P₂.W →L[ℝ] P₂.Y))
    (hD₁_eq : ∀ τ, (t₁.path τ).1 =
      eY₁_t.toContinuousLinearMap.comp
        ((eY₁.toContinuousLinearMap.comp ((D₁_p τ).comp eW₁.symm.toContinuousLinearMap)).comp
          eW₁_t.symm.toContinuousLinearMap))
    (hD₂_eq : ∀ τ, (t₂.path τ).1 =
      eY₂_t.toContinuousLinearMap.comp
        ((eY₂.toContinuousLinearMap.comp ((D₂_p τ).comp eW₂.symm.toContinuousLinearMap)).comp
          eW₂_t.symm.toContinuousLinearMap))
    (hD₁_weak : ∀ (τ : unitInterval) (w : P₁.W) (ξ : FloerAlong (α₁ τ).includeData.1.raw)
      (η : FloerForms m₁₀.stage.includeData.1.raw),
      P₁.ms.rel w ξ → P₁.mt.rel (D₁_p τ w) η →
      ∀ C : FloerConnectionData (α₁ τ).includeData.1.raw,
        FloerWeakEquation C .trajectory ξ
          (floerTransportForm (g₁.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem₁ τ⟩) η))
    (hD₂_weak : ∀ (τ : unitInterval) (w : P₂.W) (ξ : FloerAlong (α₂ τ).includeData.1.raw)
      (η : FloerForms m₂₀.stage.includeData.1.raw),
      P₂.ms.rel w ξ → P₂.mt.rel (D₂_p τ w) η →
      ∀ C : FloerConnectionData (α₂ τ).includeData.1.raw,
        FloerWeakEquation C .trajectory ξ
          (floerTransportForm (g₂.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem₂ τ⟩) η))
    (K₁ : unitInterval → (P₁.W →L[ℝ] P₁.Y)) (K₂ : unitInterval → (P₂.W →L[ℝ] P₂.Y))
    (hK₁_rep : ∀ (τ : unitInterval) (w : P₁.W) (ξ : FloerAlong (α₁ τ).includeData.1.raw),
      P₁.ms.rel w ξ →
      P₁.mt.rel (K₁ τ w) (fun y => deriv absSmooth (y 1) •
        ((g₁.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem₁ τ⟩ y).symm.toContinuousLinearMap.comp
          (commForm (α₁ τ).includeData.1.raw id ξ y))))
    (hK₂_rep : ∀ (τ : unitInterval) (w : P₂.W) (ξ : FloerAlong (α₂ τ).includeData.1.raw),
      P₂.ms.rel w ξ →
      P₂.mt.rel (K₂ τ w) (fun y => deriv absSmooth (y 1) •
        ((g₂.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem₂ τ⟩ y).symm.toContinuousLinearMap.comp
          (commForm (α₂ τ).includeData.1.raw id ξ y))))
    {C_K₁ C_K₂ : ℝ} (hCK₁ : 0 ≤ C_K₁) (hCK₂ : 0 ≤ C_K₂)
    (hK₁_bd : ∀ τ, ‖K₁ τ‖ ≤ C_K₁) (hK₂_bd : ∀ τ, ‖K₂ τ‖ ≤ C_K₂)
    (hCan₁ : ∀ τ, CanCorrect (augmented (D₁_p τ) P₁.L) P₁.Q)
    (hCan₂ : ∀ τ, CanCorrect (augmented (D₂_p τ) P₂.L) P₂.Q)
    (hD_close : ∀ τ, C_PZ k δ * max (‖D₁_p τ - P₁.op‖ * ‖P₁.Q‖) (‖D₂_p τ - P₂.op‖ * ‖P₂.Q‖) ≤ 1 / 4)
    -- Uniform metric ratio, auxiliary inner product, `L²` lower bound, defect bound
    {M_met : ℝ} (hM_met1 : 1 ≤ M_met)
    (hM_met₁ : ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (α₁ τ).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₁ 0).includeData.1.raw.floerMetric s x v v ∧
      (α₁ 0).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₁ τ).includeData.1.raw.floerMetric s x v v)
    (hM_met₂ : ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (α₂ τ).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₂ 0).includeData.1.raw.floerMetric s x v v ∧
      (α₂ 0).includeData.1.raw.floerMetric s x v v ≤ M_met * (α₂ τ).includeData.1.raw.floerMetric s x v v)
    {C_I : ℝ} (hCI : 0 ≤ C_I)
    (hI_bd : ∀ (a₁ : Aux C₁₀.n) (a₂ : Aux C₂₀.n),
      (stdAuxInnerProduct (C₁₀.n + C₂₀.n)).inner (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂))
        (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) ≤ C_I * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2))
    {K₁₀ K₂₀ : Type} [NormedAddCommGroup K₁₀] [NormedSpace ℝ K₁₀] [FiniteDimensional ℝ K₁₀]
    [NormedAddCommGroup K₂₀] [NormedSpace ℝ K₂₀] [FiniteDimensional ℝ K₂₀]
    (vK₁ : unitInterval → K₁₀ →L[ℝ] Aux C₁₀.n × P₁.W)
    (vK₂ : unitInterval → K₂₀ →L[ℝ] Aux C₂₀.n × P₂.W)
    (hvK₁_ker : ∀ τ z₁, augmented (D₁_p τ) P₁.L (vK₁ τ z₁) = 0)
    (hvK₂_ker : ∀ τ z₂, augmented (D₂_p τ) P₂.L (vK₂ τ z₂) = 0)
    (hvK₁_surj : ∀ τ (u : Aux C₁₀.n × P₁.W), augmented (D₁_p τ) P₁.L u = 0 → ∃ z₁, vK₁ τ z₁ = u)
    (hvK₂_surj : ∀ τ (u : Aux C₂₀.n × P₂.W), augmented (D₂_p τ) P₂.L u = 0 → ∃ z₂, vK₂ τ z₂ = u)
    (hvK₁_inj : ∀ τ, Function.Injective (vK₁ τ))
    (hvK₂_inj : ∀ τ, Function.Injective (vK₂ τ))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ}
    (hL2_low : ∀ (τ : unitInterval) (z : K₁₀ × K₂₀) (ξ₁ ξ₂ : PlaneCoord → T.E),
      P₁.ms.rel (vK₁ τ z.1).2 ξ₁ → P₂.ms.rel (vK₂ τ z.2).2 ξ₂ →
      c₀ * ‖z‖ ^ 2 ≤
        (stdAuxInnerProduct (C₁₀.n + C₂₀.n)).inner
          (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1))
          (auxJoinEquiv C₁₀.n C₂₀.n ((vK₁ τ z.1).1, (vK₂ τ z.2).1)) +
        (1 / M_met) *
          ((∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)},
              m₁₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁₀.stage.map y) (ξ₁ y) (ξ₁ y)) +
           (∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ -(M : ℝ) ≤ y 1 ∧ y 1 ≤ (M : ℝ)},
              m₂₀.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂₀.stage.map y) (ξ₂ y) (ξ₂ y))))
    {ε : ℝ} (hε_sq : M_met * (4 * ((C_I + 2 * P₁.C_L2 + 2 * P₂.C_L2) * (‖P₁.Q‖ ^ 2 + ‖P₂.Q‖ ^ 2))) *
      ε ^ 2 ≤ c₀ / 2)
    {L : ℝ} (hL_2R : 2 * (R₀ : ℝ) + 12 ≤ L)
    (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    (hL_M : (M : ℝ) + 2 ≤ L)
    (hL_comm : C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) ≤ 1 / 4)
    (hL_def : ∀ (τ : unitInterval) (z : K₁₀ × K₂₀) (y₁ : P₁.Y) (y₂ : P₂.Y)
      (ηK₁ ηK₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      P₁.mt.rel (K₁ τ (vK₁ τ z.1).2) ηK₁ →
      P₂.mt.rel (K₂ τ (vK₂ τ z.2).2) ηK₂ →
      P₁.mt.rel y₁ (fun y => (-deriv floerCut (L - (-y 1))) • ηK₁ y) →
      P₂.mt.rel y₂ (fun y => (-deriv floerCut (L - y 1)) • ηK₂ y) →
      ‖(y₁, y₂)‖ ≤ ε * ‖z‖)
    -- Given pregluing diagrams and stabilizations at `τ = 0` and `τ = 1`
    (d₀ : FloerGluingDiagram m₁₀ m₂₀) (S₀ : FloerStabilization d₀)
    (κ₀ : (stabilizedKernel m₁₀.op S₀.L₁ × stabilizedKernel m₂₀.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃)
    (hd₀ : d₀.IsPregluing A_q L) (hL2₀ : d₀.L2Sub = ⊤)
    (hS₀ : S₀.Matches C₁₀ C₂₀ (stdAuxInnerProduct (C₁₀.n + C₂₀.n))) (hκ₀ : S₀.Glued κ₀)
    (d₁ : FloerGluingDiagram m₁₁ m₂₁) (S₁ : FloerStabilization d₁)
    (κ₁ : (stabilizedKernel m₁₁.op S₁.L₁ × stabilizedKernel m₂₁.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (hd₁ : d₁.IsPregluing A_q L) (hL2₁ : d₁.L2Sub = ⊤)
    (hS₁ : S₁.Matches C₁₁ C₂₁ (stdAuxInnerProduct (C₁₁.n + C₂₁.n))) (hκ₁ : S₁.Glued κ₁) :
    ∃ t₃ : FloerTransport d₀.glued d₁.glued,
      Nonempty (FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃) := by
  let I₀ := stdAuxInnerProduct (C₁₀.n + C₂₀.n)
  let α₃ : unitInterval → FloerStage T p r k δ (gluedStageRadius R₁ R₂ L) :=
    fun τ => gluedStage (α₁ τ) (α₂ τ) (hm τ) L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted
  have hα₃_cont : @Continuous unitInterval (FloerStage T p r k δ (gluedStageRadius R₁ R₂ L))
      inferInstance (FloerStage.standard T p r k δ (gluedStageRadius R₁ R₂ L)) α₃ :=
    continuous_gluedStage α₁ α₂ hα₁ hα₂ hm L hL₁ hL₂ d₀.glued.stage.map d₀.glued.stage.weighted
  have hmap₃ : ∀ τ, (α₃ τ).map = (α₃ 0).map := fun _ => rfl
  have hd1_map : d₁.glued.stage.map = d₀.glued.stage.map :=
    glued_map_eq_of_isPregluing (hm₁₁.trans ((hmap₁ 1).trans hm₁₀.symm))
      (hm₂₁.trans ((hmap₂ 1).trans hm₂₀.symm)) hd₀ hd₁
  have hd0_path : d₀.glued.stage.path = (α₃ 0).path :=
    glued_path_eq_of_isPregluing (hm 0) hp₁₀ hp₂₀ hL₁ hL₂ hd₀ _ _
  have hd1_path : d₁.glued.stage.path = (α₃ 1).path :=
    glued_path_eq_of_isPregluing (hm 1) hp₁₁ hp₂₁ hL₁ hL₂ hd₁ _ _
  -- Build geometric trivialization `g₃` on `floerTrivializationDomain` for `α₃`
  have hd30 : d₀.glued.stage.includeData.1 = (α₃ 0).includeData.1 :=
    kfb_includeData_eq_of_path_map_eq hd0_path rfl
  let c₃ : FloerNormChoice (α₃ 0).includeData.1.raw :=
    (congrArg FloerOperatorDatum.raw hd30) ▸ d₀.glued.src.choice
  obtain ⟨P₃_tr, hU₃_open, _, g₃, _, _, _⟩ := exists_geomTriv_on_domain (α₃ 0).includeData c₃
  let U₃ := floerTrivializationDomain (α₃ 0).includeData P₃_tr c₃
  have hAg1 := fun τ s hs => twoPiece_agrees_piece1 α₁ α₂ hm hmap₁ hmap₂ hR₁ hR₂
    hp₁₀ hm₁₀ hp₂₀ hm₂₀ hSm₁ hSm₂ hL_2R hd₀ τ s hs
  have hAg2 := fun τ s hs => twoPiece_agrees_piece2 α₁ α₂ hm hmap₁ hmap₂ hR₁ hR₂
    hp₁₀ hm₁₀ hp₂₀ hm₂₀ hSm₁ hSm₂ hL_2R hd₀ τ s hs
  have hmem₃ : ∀ τ : unitInterval, (α₃ τ).includeData ∈ U₃ :=
    kfb_glued_mem_domain hmap₁ hmap₂ hmem₁ hmem₂ g₁ g₂ hL_2R hL₁ hL₂ d₀ P₃_tr c₃
      (fun τ s hs => ⟨(hAg1 τ s hs).2.1, fun t => ((hAg1 τ s hs).2.2 t).trans (by rw [hmap₁ τ])⟩)
      (fun τ s hs => ⟨(hAg2 τ s hs).2.1, fun t => ((hAg2 τ s hs).2.2 t).trans (by rw [hmap₂ τ])⟩)
  -- Build glued `FloerTransport` `t₃` on `g₃`
  obtain ⟨t₃, eW₃_t, eY₃_t, D₃_fib, hD₃_mod, ht₃_entry0_rep, ht₃_exit0_rep, ht₃_entry1_rep, ht₃_exit1_rep, ht₃_path_eq⟩ :=
    exists_fixedMapTransport α₃ hα₃_cont hmap₃ hU₃_open hmem₃ g₃ d₀.glued d₁.glued hd0_path rfl hd1_path hd1_map
  -- `L²` domination on `g₃.W` from `exists_l2InnerVal_bound d₀.glued`
  obtain ⟨C_glued, hC_glued_nn, hC_glued_bd⟩ := exists_l2InnerVal_bound d₀.glued
  let entry₃ : d₀.glued.W ≃L[ℝ] g₃.W := t₃.entry.trans eW₃_t.symm
  let exit₃ : d₀.glued.Y ≃L[ℝ] g₃.Y := t₃.exit.trans eY₃_t.symm
  let entry₃' : d₁.glued.W ≃L[ℝ] g₃.W := t₃.entry'.trans eW₃_t.symm
  let exit₃' : d₁.glued.Y ≃L[ℝ] g₃.Y := t₃.exit'.trans eY₃_t.symm
  have hentry₃_rep : ∀ w ξ, d₀.glued.src.rel w ξ → g₃.toTrivialization.srcRef.rel (entry₃ w) ξ :=
    fun w ξ hξ => ht₃_entry0_rep w ξ hξ
  have hexit₃_rep : ∀ w η, d₀.glued.tgt.rel w η → g₃.toTrivialization.tgtRef.rel (exit₃ w) η :=
    fun w η hη => ht₃_exit0_rep w η hη
  have hentry₃'_rep : ∀ w ξ, d₁.glued.src.rel w ξ → g₃.toTrivialization.srcRef.rel (entry₃' w) ξ := by
    intro w ξ hξ
    have h1 := ht₃_entry1_rep w ξ hξ
    obtain ⟨ξ_ref, hξ_ref⟩ := g₃.toTrivialization.srcRef.isRealization.exists_rep (entry₃' w)
    have h2 := g₃.toTrivialization.src_rep ⟨(α₃ 1).includeData, hmem₃ 1⟩ (entry₃' w) ξ_ref hξ_ref
    have hσs1 : ∀ y, g₃.toTrivialization.srcTransport ⟨(α₃ 1).includeData, hmem₃ 1⟩ y =
        ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g₃ (hmem₃ 1) rfl y
    have h2' : (g₃.toTrivialization.srcModel ⟨(α₃ 1).includeData, hmem₃ 1⟩).rel
        (g₃.toTrivialization.srcIso ⟨(α₃ 1).includeData, hmem₃ 1⟩ (entry₃' w)) ξ_ref := by
      have heq : floerTransportSection (g₃.toTrivialization.srcTransport ⟨(α₃ 1).includeData, hmem₃ 1⟩) ξ_ref = ξ_ref := by
        funext y; simp only [floerTransportSection, hσs1 y]; rfl
      rwa [heq] at h2
    exact sourceModel_rel_of_ae g₃.toTrivialization.srcRef hξ_ref
      (sourceModel_rel_ae_eq (g₃.toTrivialization.srcModel ⟨(α₃ 1).includeData, hmem₃ 1⟩) h2' h1)
  have hdom₃ : ∀ (w : g₃.W) (ξ : PlaneCoord → T.E), g₃.toTrivialization.srcRef.rel w ξ →
      IntegrableOn (fun y : PlaneCoord =>
        (α₃ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (α₃ 0).map y) (ξ y) (ξ y))
        fundStrip volume ∧
      (∫ y in fundStrip,
        (α₃ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (α₃ 0).map y) (ξ y) (ξ y)) ≤
        (C_glued * ‖(entry₃.symm : g₃.W →L[ℝ] d₀.glued.W)‖ ^ 2) * ‖w‖ ^ 2 := by
    intro w ξ hξ
    obtain ⟨ξ₀, hξ₀⟩ := d₀.glued.src.isRealization.exists_rep (entry₃.symm w)
    have hξ₀_ref : g₃.toTrivialization.srcRef.rel w ξ₀ := by
      have := hentry₃_rep (entry₃.symm w) ξ₀ hξ₀; rwa [ContinuousLinearEquiv.apply_symm_apply] at this
    have hae := sourceModel_rel_ae_eq g₃.toTrivialization.srcRef hξ₀_ref hξ
    have hint0 := HoferGluing.Preglue.floerMetric_integrableOn d₀.glued _ _ ξ₀ ξ₀ hξ₀ hξ₀
    have heq0 := l2InnerVal_eq d₀.glued (entry₃.symm w) (entry₃.symm w) ξ₀ ξ₀ hξ₀ hξ₀
    have hmet_eq : ∀ y v, d₀.glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint d₀.glued.stage.map y) v v =
        (α₃ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (α₃ 0).map y) v v := fun y v => by
      simp only [FloerCylinderInput.floerMetric]
      change T.σ.omega (floerPoint d₀.glued.stage.map y) v ((d₀.glued.stage.path.J (y 1)).endo _ v) =
        T.σ.omega (floerPoint (α₃ 0).map y) v (((α₃ 0).path.J (y 1)).endo _ v)
      rw [hd0_path]; rfl
    have hint' : IntegrableOn (fun y : PlaneCoord =>
        (α₃ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (α₃ 0).map y) (ξ y) (ξ y)) fundStrip volume := by
      refine hint0.congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae hae] with y hy
      rw [hmet_eq y (ξ₀ y), hy]
    refine ⟨hint', ?_⟩
    have hint_eq : (∫ y in fundStrip,
        (α₃ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (α₃ 0).map y) (ξ y) (ξ y)) =
        l2InnerVal d₀.glued (entry₃.symm w) (entry₃.symm w) := by
      rw [heq0]
      refine setIntegral_congr_ae measurableSet_fundStrip ?_
      filter_upwards [hae] with y hy _
      rw [hmet_eq y (ξ₀ y), hy]
    rw [hint_eq]
    have h1 := (le_abs_self _).trans (hC_glued_bd (entry₃.symm w) (entry₃.symm w))
    have h2 : ‖entry₃.symm w‖ ≤ ‖(entry₃.symm : g₃.W →L[ℝ] d₀.glued.W)‖ * ‖w‖ :=
      (entry₃.symm : g₃.W →L[ℝ] d₀.glued.W).le_opNorm w
    have hsq : ‖entry₃.symm w‖ * ‖entry₃.symm w‖ ≤ (‖(entry₃.symm : g₃.W →L[ℝ] d₀.glued.W)‖ * ‖w‖) ^ 2 := by
      nlinarith [norm_nonneg (entry₃.symm w), norm_nonneg (entry₃.symm : g₃.W →L[ℝ] d₀.glued.W), norm_nonneg w]
    calc l2InnerVal d₀.glued (entry₃.symm w) (entry₃.symm w)
        ≤ C_glued * ‖entry₃.symm w‖ * ‖entry₃.symm w‖ := h1
      _ = C_glued * (‖entry₃.symm w‖ * ‖entry₃.symm w‖) := by ring
      _ ≤ C_glued * (‖(entry₃.symm : g₃.W →L[ℝ] d₀.glued.W)‖ * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hC_glued_nn
      _ = (C_glued * ‖(entry₃.symm : g₃.W →L[ℝ] d₀.glued.W)‖ ^ 2) * ‖w‖ ^ 2 := by ring
  -- Continuous `L²` inner product family `B₃` on `g₃.W`
  obtain ⟨B₃, hB₃_cont, hB₃_symm, hB₃_nn, hB₃_pos, hB₃_rep⟩ :=
    exists_continuous_l2Inner_fixedMap α₃ hα₃_cont hmap₃ hmem₃ g₃
      (C₀ := C_glued * ‖(entry₃.symm : g₃.W →L[ℝ] d₀.glued.W)‖ ^ 2) (by positivity) hdom₃
  -- Build `TwoPieceGluedData` on `g₃` and invoke `twoPiece_neumann_package`
  let D₃_op : unitInterval → (g₃.W →L[ℝ] g₃.Y) := fun τ =>
    g₃.toTrivialization.pull D₃_fib ⟨(α₃ τ).includeData, hmem₃ τ⟩
  have hD₃_cont : Continuous D₃_op := by
    letI : TopologicalSpace (FloerParameterFiber T p r k δ) := FloerOperatorTopology T p r k δ
    letI : TopologicalSpace (FloerStage T p r k δ (gluedStageRadius R₁ R₂ L)) :=
      FloerStage.standard T p r k δ (gluedStageRadius R₁ R₂ L)
    have hβ : Continuous (fun τ : unitInterval => (⟨(α₃ τ).includeData, hmem₃ τ⟩ : U₃)) :=
      ((FloerStage.continuous_includeData (T := T) (p := p) (q := r)
        (k := k) (δ := δ) (R := gluedStageRadius R₁ R₂ L)).comp hα₃_cont).subtype_mk hmem₃
    exact (FloerLinearization.Continuity.Operator.proved T p r k δ (α₃ 0).includeData U₃
      hU₃_open (hmem₃ 0) g₃ D₃_fib hD₃_mod).comp hβ
  let G_data : TwoPieceGluedData (γ₁ := α₁) (γ₂ := α₂) (hm := hm) P₁ P₂ L hL₁ hL₂ d₀ :=
    { W₃ := g₃.W
      Y₃ := g₃.Y
      instW₃ := inferInstance
      instSW₃ := inferInstance
      instY₃ := inferInstance
      instSY₃ := inferInstance
      completeW₃ := inferInstance
      completeY₃ := inferInstance
      ms₃ := g₃.toTrivialization.srcRef
      mt₃ := g₃.toTrivialization.tgtRef
      D₁ := D₁_p
      D₂ := D₂_p
      D₃ := D₃_op
      K₁ := K₁
      K₂ := K₂
      σt₁ := fun τ => g₁.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem₁ τ⟩
      σt₂ := fun τ => g₂.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem₂ τ⟩
      σt₃ := fun τ => g₃.toTrivialization.tgtTransport ⟨(α₃ τ).includeData, hmem₃ τ⟩
      D₁_weak := hD₁_weak
      D₂_weak := hD₂_weak
      D₃_weak := fun τ w ξ η hξ hη Cconn => by
        let xτ : U₃ := ⟨(α₃ τ).includeData, hmem₃ τ⟩
        have hξτ := g₃.toTrivialization.src_rep xτ w ξ hξ
        have hσs : ∀ y, g₃.toTrivialization.srcTransport xτ y = ContinuousLinearEquiv.refl ℝ T.E :=
          fun y => srcTransport_eq_refl_of_same_map g₃ (hmem₃ τ) rfl y
        have hξτ' : (g₃.toTrivialization.srcModel xτ).rel (g₃.toTrivialization.srcIso xτ w) ξ := by
          have heq : floerTransportSection (g₃.toTrivialization.srcTransport xτ) ξ = ξ := by
            funext y; simp only [floerTransportSection, hσs y]; rfl
          rwa [heq] at hξτ
        have hητ := g₃.toTrivialization.tgt_rep xτ (D₃_op τ w) η hη
        have happly : g₃.toTrivialization.tgtIso xτ (D₃_op τ w) =
            D₃_fib xτ (g₃.toTrivialization.srcIso xτ w) := by
          change g₃.toTrivialization.tgtIso xτ
            ((g₃.toTrivialization.tgtIso xτ).symm (D₃_fib xτ (g₃.toTrivialization.srcIso xτ w))) = _
          exact (g₃.toTrivialization.tgtIso xτ).apply_symm_apply _
        rw [happly] at hητ
        exact ((hD₃_mod xτ).2 Cconn _ ξ hξτ' _
          ((g₃.toTrivialization.tgtModel xτ).isRealization.rep_mem _ _ hητ)).mp hητ
      K₁_rep := hK₁_rep
      K₂_rep := hK₂_rep
      σt₃_eq₁ := fun τ y hy => by
        ext v
        have h1 := tgtTransport_apply_of_same_map g₃ (hmem₃ τ) rfl y v
        have h2 := tgtTransport_apply_of_same_map g₁ (hmem₁ τ) (hmap₁ τ) (y - !₂[0, L]) v
        change g₃.toTrivialization.tgtTransport ⟨(α₃ τ).includeData, hmem₃ τ⟩ y v =
          g₁.toTrivialization.tgtTransport ⟨(α₁ τ).includeData, hmem₁ τ⟩ (y - !₂[0, L]) v
        rw [h1, h2]
        have ha0 := hAg1 0 (y 1) hy
        have haτ := hAg1 τ (y 1) hy
        have h1' : (y - !₂[0, L]) 1 = y 1 - L := rfl
        have h0 : (y - !₂[0, L]) 0 = y 0 := by change y 0 - 0 = y 0; ring
        have hu : (α₃ 0).map.outward true y =
            (α₁ 0).map.outward true (y - !₂[0, L]) := by
          change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            (α₁ 0).map.u ((((y - !₂[0, L]) 0 : ℝ) : FloerTime), (y - !₂[0, L]) 1)
          rw [h0, h1']; exact ha0.2.2 _
        change halfComplexDiff ((α₃ 0).path.J (y 1)) ((α₃ τ).path.J (y 1)) ((α₃ 0).map.outward true y) v =
          halfComplexDiff ((α₁ 0).path.J ((y - !₂[0, L]) 1)) ((α₁ τ).path.J ((y - !₂[0, L]) 1))
            ((α₁ 0).map.outward true (y - !₂[0, L])) v
        rw [h1', ha0.2.1, haτ.2.1, hu]
      σt₃_eq₂ := fun τ y hy => by
        ext v
        have h1 := tgtTransport_apply_of_same_map g₃ (hmem₃ τ) rfl y v
        have h2 := tgtTransport_apply_of_same_map g₂ (hmem₂ τ) (hmap₂ τ) (y + !₂[0, L]) v
        change g₃.toTrivialization.tgtTransport ⟨(α₃ τ).includeData, hmem₃ τ⟩ y v =
          g₂.toTrivialization.tgtTransport ⟨(α₂ τ).includeData, hmem₂ τ⟩ (y + !₂[0, L]) v
        rw [h1, h2]
        have ha0 := hAg2 0 (y 1) hy
        have haτ := hAg2 τ (y 1) hy
        have h1' : (y + !₂[0, L]) 1 = y 1 + L := rfl
        have h0 : (y + !₂[0, L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
        have hu : (α₃ 0).map.outward true y =
            (α₂ 0).map.outward true (y + !₂[0, L]) := by
          change d₀.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            (α₂ 0).map.u ((((y + !₂[0, L]) 0 : ℝ) : FloerTime), (y + !₂[0, L]) 1)
          rw [h0, h1']; exact ha0.2.2 _
        change halfComplexDiff ((α₃ 0).path.J (y 1)) ((α₃ τ).path.J (y 1)) ((α₃ 0).map.outward true y) v =
          halfComplexDiff ((α₂ 0).path.J ((y + !₂[0, L]) 1)) ((α₂ τ).path.J ((y + !₂[0, L]) 1))
            ((α₂ 0).map.outward true (y + !₂[0, L])) v
        rw [h1', ha0.2.1, haτ.2.1, hu] }
  obtain ⟨CutY, _GlueY, L₃_lin, _, _hCutY_rep, hL₃_rep, _hL₃_away, hNeumann, hDef_cut⟩ :=
    twoPiece_neumann_package α₁ α₂ hm hmap₁ hmap₂ hR₁ hR₂ hp₁₀ hm₁₀ hp₂₀ hm₂₀ hSm₁ hSm₂
      hC₁_supp hC₂_supp P₁ P₂ hL_2R hL₁ hL₂ hd₀ G_data C_K₁ C_K₂ hCK₁ hCK₂ hK₁_bd hK₂_bd I₀ C_I hCI hI_bd
  have hNeumann_cond : ∀ τ : unitInterval,
      C_PZ k δ * max (‖G_data.D₁ τ - P₁.op‖ * ‖P₁.Q‖) (‖G_data.D₂ τ - P₂.op‖ * ‖P₂.Q‖) +
        C_comm_base k δ * max (C_K₁ * ‖P₁.Q‖) (C_K₂ * ‖P₂.Q‖) * Real.exp (-δ * L) ≤ 1 / 2 := fun τ => by
    have h1 := hD_close τ; linarith
  -- Construct `preglue_clm : P₁.W × P₂.W →L[ℝ] g₃.W` via Banach Closed Graph Theorem
  have hB₃₀_d0 : ∀ (u : d₀.glued.W) (ξ : PlaneCoord → T.E), d₀.glued.src.rel u ξ →
      IntegrableOn (fun y : PlaneCoord =>
        d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
          (ξ y) (ξ y)) fundStrip volume ∧
      B₃ 0 (entry₃ u) (entry₃ u) = ∫ y in fundStrip,
        d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y)
          (ξ y) (ξ y) := by
    intro u ξ hξ
    have h0 := hB₃_rep 0 (entry₃ u) (entry₃ u) ξ ξ (hentry₃_rep u ξ hξ) (hentry₃_rep u ξ hξ)
    have hmet : (fun y : PlaneCoord =>
        d₀.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint d₀.glued.stage.map y) (ξ y) (ξ y)) =
        fun y => (α₃ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (α₃ 0).map y) (ξ y) (ξ y) := by
      funext y; simp only [FloerCylinderInput.floerMetric]
      change T.σ.omega (floerPoint d₀.glued.stage.map y) (ξ y) ((d₀.glued.stage.path.J (y 1)).endo _ (ξ y)) =
        T.σ.omega (floerPoint (α₃ 0).map y) (ξ y) (((α₃ 0).path.J (y 1)).endo _ (ξ y))
      rw [hd0_path]; rfl
    rwa [hmet]
  obtain ⟨preglue_clm, hpreglue_clm⟩ :=
    preglue_clm_of_l2 P₁ P₂ hd₀ entry₃ (B₃ 0) (hB₃_symm 0) (hB₃_nn 0) (hB₃_pos 0) hB₃₀_d0
  -- Continuous orthogonal projection family `P_ker` onto `ker (augmented (D₃_op τ) L₃_lin)`
  let A₃ : unitInterval → (Aux (C₁₀.n + C₂₀.n) × g₃.W →L[ℝ] g₃.Y) :=
    fun τ => augmented (D₃_op τ) L₃_lin
  have hA₃_cont : Continuous A₃ :=
    continuous_augmented D₃_op hD₃_cont L₃_lin
  have hA₃_surj : ∀ τ, Function.Surjective (A₃ τ) := fun τ y => by
    obtain ⟨w, hw, _⟩ := hNeumann τ (hNeumann_cond τ) y
    exact ⟨w, hw⟩
  have hA₃_fin : ∀ τ, FiniteDimensional ℝ (operatorKernel (A₃ τ)) := fun τ => by
    haveI : T2Space (Aux (C₁₀.n + C₂₀.n)) := kfb_t2 _
    let L₃_t : Aux (C₁₀.n + C₂₀.n) →ₗ[ℝ] t₃.Y := eY₃_t.toLinearEquiv.toLinearMap.comp L₃_lin
    have hfin_t : FiniteDimensional ℝ (operatorKernel (augmented (t₃.path τ).1 L₃_t)) :=
      finiteDimensional_ker_augmented (t₃.path τ).1 (t₃.path τ).2 L₃_t
    let eK : operatorKernel (A₃ τ) ≃ₗ[ℝ] operatorKernel (augmented (t₃.path τ).1 L₃_t) :=
      { toFun := fun u => ⟨(u.1.1, eW₃_t u.1.2), by
          change eY₃_t (L₃_lin u.1.1) + (t₃.path τ).1 (eW₃_t u.1.2) = 0
          rw [ht₃_path_eq τ]
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.symm_apply_apply]
          rw [← map_add]
          change eY₃_t (A₃ τ u.1) = 0
          rw [show A₃ τ u.1 = 0 from u.2, map_zero]⟩
        invFun := fun v => ⟨(v.1.1, eW₃_t.symm v.1.2), by
          apply eY₃_t.injective; rw [map_zero]
          change eY₃_t (L₃_lin v.1.1 + D₃_op τ (eW₃_t.symm v.1.2)) = 0
          rw [map_add]
          have h1 : eY₃_t (D₃_op τ (eW₃_t.symm v.1.2)) = (t₃.path τ).1 v.1.2 :=
            (congrArg (fun f : t₃.W →L[ℝ] t₃.Y => f v.1.2) (ht₃_path_eq τ)).symm
          rw [h1]; exact v.2⟩
        map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (map_add eW₃_t _ _))
        map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (_root_.map_smul eW₃_t _ _))
        left_inv := fun _ => Subtype.ext (Prod.ext rfl (eW₃_t.symm_apply_apply _))
        right_inv := fun _ => Subtype.ext (Prod.ext rfl (eW₃_t.apply_symm_apply _)) }
    exact eK.symm.finiteDimensional
  -- Inner product `inn₃ τ` on `Aux (C₁₀.n + C₂₀.n) × g₃.W`
  haveI : T2Space (Aux (C₁₀.n + C₂₀.n)) := kfb_t2 _
  haveI : T2Space (Aux C₁₀.n × Aux C₂₀.n) := kfb_t2 _
  haveI : T2Space (Aux C₁₀.n) := kfb_t2 _
  haveI : T2Space (Aux C₂₀.n) := kfb_t2 _
  let BI₀ : Aux (C₁₀.n + C₂₀.n) →L[ℝ] Aux (C₁₀.n + C₂₀.n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a => LinearMap.toContinuousLinearMap (I₀.inner a)
        map_add' := fun a b => by ext c; simp [map_add]
        map_smul' := fun r a => by ext c; simp [_root_.map_smul] }
  let fstA := ContinuousLinearMap.fst ℝ (Aux (C₁₀.n + C₂₀.n)) g₃.W
  let sndW := ContinuousLinearMap.snd ℝ (Aux (C₁₀.n + C₂₀.n)) g₃.W
  let compA : (Aux (C₁₀.n + C₂₀.n) →L[ℝ] ℝ) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × g₃.W →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Aux (C₁₀.n + C₂₀.n) × g₃.W) (Aux (C₁₀.n + C₂₀.n)) ℝ).flip fstA
  let compW : (g₃.W →L[ℝ] ℝ) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × g₃.W →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Aux (C₁₀.n + C₂₀.n) × g₃.W) g₃.W ℝ).flip sndW
  let inn₃ : unitInterval → (Aux (C₁₀.n + C₂₀.n) × g₃.W) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × g₃.W) →L[ℝ] ℝ :=
    fun τ => compA.comp (BI₀.comp fstA) + compW.comp ((B₃ τ).comp sndW)
  have hinn₃_val : ∀ τ u v, inn₃ τ u v = I₀.inner u.1 v.1 + B₃ τ u.2 v.2 := fun τ u v => rfl
  have hinn₃_cont : Continuous inn₃ := by
    haveI : ContinuousAdd ((Aux (C₁₀.n + C₂₀.n) × g₃.W) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × g₃.W) →L[ℝ] ℝ) :=
      kfb_clm_contAdd (Aux (C₁₀.n + C₂₀.n) × g₃.W) ((Aux (C₁₀.n + C₂₀.n) × g₃.W) →L[ℝ] ℝ)
    exact continuous_const.add (continuous_const.clm_comp (hB₃_cont.clm_comp continuous_const))
  have hinn₃_symm : ∀ τ u v, inn₃ τ u v = inn₃ τ v u := fun τ u v => by
    rw [hinn₃_val, hinn₃_val, I₀.symm, hB₃_symm]
  have hinn₃_nn : ∀ τ u, 0 ≤ inn₃ τ u u := fun τ u => by
    rw [hinn₃_val]; exact add_nonneg (I₀.nonneg u.1) (hB₃_nn τ u.2)
  have hinn₃_pos : ∀ τ u, inn₃ τ u u = 0 ↔ u = 0 := fun τ u => by
    rw [hinn₃_val]
    constructor
    · intro h
      have h1 : I₀.inner u.1 u.1 = 0 := by linarith [I₀.nonneg u.1, hB₃_nn τ u.2]
      have h2 : B₃ τ u.2 u.2 = 0 := by linarith [I₀.nonneg u.1, hB₃_nn τ u.2]
      exact Prod.ext ((I₀.pos u.1).mp h1) ((hB₃_pos τ u.2).mp h2)
    · rintro rfl; simp [map_zero]
  -- Pregluing CLM on augmented space `(Aux C₁₀.n × g₁.W) × (Aux C₂₀.n × g₂.W) →L[ℝ] Aux (C₁₀.n + C₂₀.n) × g₃.W`
  let eJ_clm : (Aux C₁₀.n × Aux C₂₀.n) →L[ℝ] Aux (C₁₀.n + C₂₀.n) :=
    LinearMap.toContinuousLinearMap (auxJoinEquiv C₁₀.n C₂₀.n).toLinearMap
  let preglue_aug : ((Aux C₁₀.n × g₁.W) × (Aux C₂₀.n × g₂.W)) →L[ℝ] (Aux (C₁₀.n + C₂₀.n) × g₃.W) :=
    (eJ_clm.comp (((ContinuousLinearMap.fst ℝ (Aux C₁₀.n) g₁.W).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ (Aux C₂₀.n) g₂.W).comp
        (ContinuousLinearMap.snd ℝ _ _)))).prod
    (preglue_clm.comp (((eW₁.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (Aux C₁₀.n) g₁.W)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
      ((eW₂.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (Aux C₂₀.n) g₂.W)).comp
        (ContinuousLinearMap.snd ℝ _ _))))
  obtain ⟨P_ker, hP_mem, hP_ortho, hPG_cont, hfin_const, hP_min, hP_pyth⟩ :=
    exists_orthoProj_and_continuous A₃ hA₃_cont hA₃_surj hA₃_fin inn₃ hinn₃_cont hinn₃_symm
      hinn₃_nn hinn₃_pos (fun _ => preglue_aug) continuous_const
  -- Injectivity of `P_ker τ ∘ preglue_aug` on `K₁(τ) × K₂(τ)`
  have hG_inj_P : ∀ (τ : unitInterval) (z : K₁₀ × K₂₀),
      P_ker τ (preglue_aug (((vK₁ τ z.1).1, eW₁ (vK₁ τ z.1).2),
                            ((vK₂ τ z.2).1, eW₂ (vK₂ τ z.2).2))) = 0 → z = 0 :=
    kfb_inj_of_neumann hp₁₀ hp₂₀ P₁ P₂ hL₁ hL₂ hd₀ eW₁ eW₂
      g₃.toTrivialization.srcRef entry₃ hentry₃_rep D₁_p D₂_p D₃_op K₁ K₂ L₃_lin CutY
      A₃ (fun _ _ => rfl) B₃ hB₃_rep I₀ inn₃ hinn₃_val P_ker hP_min hP_pyth preglue_aug
      (fun a₁ w₁ a₂ w₂ => Prod.ext rfl (by
        change preglue_clm (eW₁.symm (eW₁ w₁), eW₂.symm (eW₂ w₂)) = _
        rw [eW₁.symm_apply_apply, eW₂.symm_apply_apply, hpreglue_clm]))
      hM_met1 hM_met₁ hM_met₂ hCI (fun τ y => by
        obtain ⟨x, hx_eq, hx_bd⟩ := hNeumann τ (hNeumann_cond τ) y
        obtain ⟨ξ_x, hξ_x⟩ := g₃.toTrivialization.srcRef.isRealization.exists_rep x.2
        have hBx0 := (hB₃_rep 0 x.2 x.2 ξ_x ξ_x hξ_x hξ_x).2
        refine ⟨x, hx_eq, ?_⟩
        have hbd := hx_bd ξ_x hξ_x
        rw [hBx0]
        exact hbd) hDef_cut
      vK₁ vK₂ hvK₁_ker hvK₂_ker hc₀ hL_M hL2_low hε_sq hL_def
  -- Transport `L₁, L₂, L₃, G` cleanly onto `(t₁.W, t₁.Y, t₂.W, t₂.Y, t₃.W, t₃.Y)`
  let L₁_clm : Aux C₁₀.n →L[ℝ] t₁.Y := eY₁_t.toContinuousLinearMap.comp (eY₁.toContinuousLinearMap.comp P₁.L.toContinuousLinearMap)
  let L₂_clm : Aux C₂₀.n →L[ℝ] t₂.Y := eY₂_t.toContinuousLinearMap.comp (eY₂.toContinuousLinearMap.comp P₂.L.toContinuousLinearMap)
  let L₃_clm : Aux (C₁₀.n + C₂₀.n) →L[ℝ] t₃.Y := eY₃_t.toContinuousLinearMap.comp L₃_lin.toContinuousLinearMap
  let G_fam : unitInterval → ((Aux C₁₀.n × t₁.W) × (Aux C₂₀.n × t₂.W) →L[ℝ] Aux (C₁₀.n + C₂₀.n) × t₃.W) :=
    fun τ =>
      ((ContinuousLinearMap.id ℝ (Aux (C₁₀.n + C₂₀.n))).prodMap eW₃_t.toContinuousLinearMap).comp
        (((P_ker τ).comp preglue_aug).comp
          (((ContinuousLinearMap.id ℝ (Aux C₁₀.n)).prodMap eW₁_t.symm.toContinuousLinearMap).prodMap
           ((ContinuousLinearMap.id ℝ (Aux C₂₀.n)).prodMap eW₂_t.symm.toContinuousLinearMap)))
  -- Helper equivalences identifying `(tᵢ.path τ).1` with `Dᵢ_p τ` / `D₃_op τ`
  have hD₁_t : ∀ τ w, (t₁.path τ).1 (eW₁_t (eW₁ w)) = eY₁_t (eY₁ (D₁_p τ w)) := fun τ w => by
    rw [hD₁_eq τ]; simp
  have hD₂_t : ∀ τ w, (t₂.path τ).1 (eW₂_t (eW₂ w)) = eY₂_t (eY₂ (D₂_p τ w)) := fun τ w => by
    rw [hD₂_eq τ]; simp
  have hD₃_t : ∀ τ w, (t₃.path τ).1 (eW₃_t w) = eY₃_t (D₃_op τ w) := fun τ w => by
    rw [ht₃_path_eq τ]; simp [D₃_op]
  have hL₁_t : ∀ a, L₁_clm a = eY₁_t (eY₁ (P₁.L a)) := fun _ => rfl
  have hL₂_t : ∀ a, L₂_clm a = eY₂_t (eY₂ (P₂.L a)) := fun _ => rfl
  have hL₃_t : ∀ a, L₃_clm a = eY₃_t (L₃_lin a) := fun _ => rfl
  have hsurj₁ : ∀ τ, Function.Surjective (stabilizedValue (t₁.path τ).1 L₁_clm.toLinearMap) := by
    intro τ y
    have hcan := hCan₁ τ
    obtain ⟨u, hu⟩ : ∃ u : Aux C₁₀.n × P₁.W, augmented (D₁_p τ) P₁.L u = eY₁.symm (eY₁_t.symm y) :=
      ⟨correct (augmented (D₁_p τ) P₁.L) P₁.Q (eY₁.symm (eY₁_t.symm y)), hcan.split _⟩
    refine ⟨(u.1, eW₁_t (eW₁ u.2)), ?_⟩
    change L₁_clm u.1 + (t₁.path τ).1 (eW₁_t (eW₁ u.2)) = y
    rw [hD₁_t, hL₁_t, ← map_add, ← map_add]
    change eY₁_t (eY₁ (augmented (D₁_p τ) P₁.L u)) = y
    rw [hu, eY₁.apply_symm_apply, eY₁_t.apply_symm_apply]
  have hsurj₂ : ∀ τ, Function.Surjective (stabilizedValue (t₂.path τ).1 L₂_clm.toLinearMap) := by
    intro τ y
    have hcan := hCan₂ τ
    obtain ⟨u, hu⟩ : ∃ u : Aux C₂₀.n × P₂.W, augmented (D₂_p τ) P₂.L u = eY₂.symm (eY₂_t.symm y) :=
      ⟨correct (augmented (D₂_p τ) P₂.L) P₂.Q (eY₂.symm (eY₂_t.symm y)), hcan.split _⟩
    refine ⟨(u.1, eW₂_t (eW₂ u.2)), ?_⟩
    change L₂_clm u.1 + (t₂.path τ).1 (eW₂_t (eW₂ u.2)) = y
    rw [hD₂_t, hL₂_t, ← map_add, ← map_add]
    change eY₂_t (eY₂ (augmented (D₂_p τ) P₂.L u)) = y
    rw [hu, eY₂.apply_symm_apply, eY₂_t.apply_symm_apply]
  have hsurj₃ : ∀ τ, Function.Surjective (stabilizedValue (t₃.path τ).1 L₃_clm.toLinearMap) := by
    intro τ y
    obtain ⟨u, hu⟩ := hA₃_surj τ (eY₃_t.symm y)
    refine ⟨(u.1, eW₃_t u.2), ?_⟩
    change L₃_clm u.1 + (t₃.path τ).1 (eW₃_t u.2) = y
    rw [hD₃_t, hL₃_t, ← map_add]
    change eY₃_t (A₃ τ u) = y
    rw [hu, eY₃_t.apply_symm_apply]
  -- `L₁_zero/one`, `L₂_zero/one`, `L₃_zero/one`
  have hL₁_0 : ∀ a : Aux S₀.n₁, L₁_clm (auxCast hS₀.1 a) = t₁.exit (S₀.L₁ a) := fun a => by
    rw [apply_auxCast_heq hS₀.1 hS₀.2.2.1 a]
    have h0 := ht₁_exit0 (C₁₀.L (auxCast hS₀.1 a))
    rw [hL₁_t, P₁.L_eq, ← h0, eY₁_t.apply_symm_apply]
  have hL₂_0 : ∀ a : Aux S₀.n₂, L₂_clm (auxCast hS₀.2.1 a) = t₂.exit (S₀.L₂ a) := fun a => by
    rw [apply_auxCast_heq hS₀.2.1 hS₀.2.2.2.1 a]
    have h0 := ht₂_exit0 (C₂₀.L (auxCast hS₀.2.1 a))
    rw [hL₂_t, P₂.L_eq, ← h0, eY₂_t.apply_symm_apply]
  have hL₁_1 : ∀ a : Aux S₁.n₁, L₁_clm (auxCast (hS₁.1.trans hn₁_eq) a) = t₁.exit' (S₁.L₁ a) := fun a => by
    rw [apply_auxCast_heq hS₁.1 hS₁.2.2.1 a]
    have h1 := hC₁₁_L (auxCast hS₁.1 a)
    rw [auxCast_trans hS₁.1 hn₁_eq a] at h1
    rw [hL₁_t, ← h1, eY₁_t.apply_symm_apply]
  have hL₂_1 : ∀ a : Aux S₁.n₂, L₂_clm (auxCast (hS₁.2.1.trans hn₂_eq) a) = t₂.exit' (S₁.L₂ a) := fun a => by
    rw [apply_auxCast_heq hS₁.2.1 hS₁.2.2.2.1 a]
    have h1 := hC₂₁_L (auxCast hS₁.2.1 a)
    rw [auxCast_trans hS₁.2.1 hn₂_eq a] at h1
    rw [hL₂_t, ← h1, eY₂_t.apply_symm_apply]
  have hL₃_0 : ∀ a : Aux (S₀.n₁ + S₀.n₂),
      L₃_clm (auxCast (congrArg₂ (· + ·) hS₀.1 hS₀.2.1) a) = t₃.exit (S₀.L₃ a) := by
    intro a
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := S₀.e.surjective a
    rw [auxCast_join hS₀.1 hS₀.2.1 S₀.e S₀.e_apply u₁ u₂]
    obtain ⟨(η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη₁⟩ := m₁₀.tgt.isRealization.exists_rep (S₀.L₁ u₁)
    obtain ⟨(η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη₂⟩ := m₂₀.tgt.isRealization.exists_rep (S₀.L₂ u₂)
    obtain ⟨(η₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη₃, hae⟩ := S₀.Λ_glued u₁ u₂ η₁ η₂ hη₁ hη₂
    rw [apply_auxCast_heq hS₀.1 hS₀.2.2.1 u₁] at hη₁
    rw [apply_auxCast_heq hS₀.2.1 hS₀.2.2.2.1 u₂] at hη₂
    have hη₁P : P₁.mt.rel (P₁.L (auxCast hS₀.1 u₁)) η₁ := by
      rw [P₁.L_eq]; exact P₁.eY_comp _ _ hη₁
    have hη₂P : P₂.mt.rel (P₂.L (auxCast hS₀.2.1 u₂)) η₂ := by
      rw [P₂.L_eq]; exact P₂.eY_comp _ _ hη₂
    have hrel_L3 := hL₃_rep (auxCast hS₀.1 u₁) (auxCast hS₀.2.1 u₂) η₁ η₂ hη₁P hη₂P
    have hrel_S0 : g₃.toTrivialization.tgtRef.rel (exit₃ (S₀.L₃ (S₀.e (u₁, u₂))))
        (fun z => floerCut (z 1) • η₁ (z - !₂[0, L]) + floerCut (-z 1) • η₂ (z + !₂[0, L])) := by
      refine targetModel_rel_of_ae g₃.toTrivialization.tgtRef (hexit₃_rep _ η₃ hη₃) ?_
      filter_upwards [hae] with z hz
      have hplus : z + d₀.shift = z - !₂[0, L] := by rw [hd₀.1]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
      have hminus : z - d₀.shift = z + !₂[0, L] := by rw [hd₀.1]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
      change η₃ z = _
      rw [hz, hplus, hminus]
    have heq_g3 : L₃_lin (auxJoinEquiv C₁₀.n C₂₀.n (auxCast hS₀.1 u₁, auxCast hS₀.2.1 u₂)) =
        exit₃ (S₀.L₃ (S₀.e (u₁, u₂))) :=
      g₃.toTrivialization.tgtRef.rel_injective hrel_L3 hrel_S0
    rw [hL₃_t, heq_g3]; exact eY₃_t.apply_symm_apply _
  have hL₃_1 : ∀ a : Aux (S₁.n₁ + S₁.n₂),
      L₃_clm (auxCast (congrArg₂ (· + ·) (hS₁.1.trans hn₁_eq) (hS₁.2.1.trans hn₂_eq)) a) =
        t₃.exit' (S₁.L₃ a) := by
    intro a
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := S₁.e.surjective a
    rw [auxCast_join (hS₁.1.trans hn₁_eq) (hS₁.2.1.trans hn₂_eq) S₁.e S₁.e_apply u₁ u₂]
    set a₁ : Aux C₁₀.n := auxCast (hS₁.1.trans hn₁_eq) u₁
    set a₂ : Aux C₂₀.n := auxCast (hS₁.2.1.trans hn₂_eq) u₂
    obtain ⟨η₁, hη₁_m0, hη₁_supp⟩ := hC₁_supp a₁
    obtain ⟨η₂, hη₂_m0, hη₂_supp⟩ := hC₂_supp a₂
    have hη₁P : P₁.mt.rel (P₁.L a₁) η₁ := by rw [P₁.L_eq]; exact P₁.eY_comp _ _ hη₁_m0
    have hη₂P : P₂.mt.rel (P₂.L a₂) η₂ := by rw [P₂.L_eq]; exact P₂.eY_comp _ _ hη₂_m0
    -- Push `η₁, η₂` to `τ = 1` via `σt₁ 1, σt₂ 1`
    let x1₁ : U₁ := ⟨(α₁ 1).includeData, hmem₁ 1⟩
    let x2₁ : U₂ := ⟨(α₂ 1).includeData, hmem₂ 1⟩
    let x3₁ : U₃ := ⟨(α₃ 1).includeData, hmem₃ 1⟩
    have hη₁_1 : m₁₁.tgt.rel (S₁.L₁ u₁)
        (floerTransportForm (g₁.toTrivialization.tgtTransport x1₁) η₁) := by
      have hrep := g₁.toTrivialization.tgt_rep x1₁ (eY₁ (P₁.L a₁)) η₁ (heY₁ _ η₁ hη₁P)
      have hL1 : eY₁_t.symm (t₁.exit' (S₁.L₁ u₁)) = eY₁ (P₁.L a₁) := by
        have h := hL₁_1 u₁; rw [hL₁_t] at h; exact eY₁_t.symm_apply_eq.mpr h.symm
      obtain ⟨η₁', hη₁'⟩ := m₁₁.tgt.isRealization.exists_rep (S₁.L₁ u₁)
      have h1' := ht₁_exit1 (S₁.L₁ u₁) η₁' hη₁'
      rw [hL1] at h1'
      exact targetModel_rel_of_ae m₁₁.tgt hη₁'
        (targetModel_rel_ae_eq (g₁.toTrivialization.tgtModel x1₁) h1' hrep)
    have hη₂_1 : m₂₁.tgt.rel (S₁.L₂ u₂)
        (floerTransportForm (g₂.toTrivialization.tgtTransport x2₁) η₂) := by
      have hrep := g₂.toTrivialization.tgt_rep x2₁ (eY₂ (P₂.L a₂)) η₂ (heY₂ _ η₂ hη₂P)
      have hL2 : eY₂_t.symm (t₂.exit' (S₁.L₂ u₂)) = eY₂ (P₂.L a₂) := by
        have h := hL₂_1 u₂; rw [hL₂_t] at h; exact eY₂_t.symm_apply_eq.mpr h.symm
      obtain ⟨η₂', hη₂'⟩ := m₂₁.tgt.isRealization.exists_rep (S₁.L₂ u₂)
      have h2' := ht₂_exit1 (S₁.L₂ u₂) η₂' hη₂'
      rw [hL2] at h2'
      exact targetModel_rel_of_ae m₂₁.tgt hη₂'
        (targetModel_rel_ae_eq (g₂.toTrivialization.tgtModel x2₁) h2' hrep)
    obtain ⟨η₃_1, hη₃_1, hae₃_1⟩ := S₁.Λ_glued u₁ u₂ _ _ hη₁_1 hη₂_1
    have hrel_S1 : (g₃.toTrivialization.tgtModel x3₁).rel
        (g₃.toTrivialization.tgtIso x3₁ (exit₃' (S₁.L₃ (S₁.e (u₁, u₂))))) η₃_1 :=
      ht₃_exit1_rep (S₁.L₃ (S₁.e (u₁, u₂))) η₃_1 hη₃_1
    have hrel_L3_ref := hL₃_rep a₁ a₂ η₁ η₂ hη₁P hη₂P
    have hrel_L3_1 := g₃.toTrivialization.tgt_rep x3₁
      (L₃_lin (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂))) _ hrel_L3_ref
    -- On `supp η₁(· - L)` (`|z 1 - L| ≤ R₀`), `σt₃ 1 z = σt₁ 1 (z - L)`;
    -- on `supp η₂(· + L)` (`|z 1 + L| ≤ R₀`), `σt₃ 1 z = σt₂ 1 (z + L)`!
    have hae_match : AEEqOnPlane
        (floerTransportForm (g₃.toTrivialization.tgtTransport x3₁)
          (fun z => floerCut (z 1) • η₁ (z - !₂[0, L]) + floerCut (-z 1) • η₂ (z + !₂[0, L])))
        η₃_1 := by
      filter_upwards [hae₃_1] with z hz
      have hplus : z + d₁.shift = z - !₂[0, L] := by rw [hd₁.1]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
      have hminus : z - d₁.shift = z + !₂[0, L] := by rw [hd₁.1]; ext j; fin_cases j <;> simp [sub_eq_add_neg]
      rw [hz, hplus, hminus]
      let f₁ : T.E →L[ℝ] T.E := (g₁.toTrivialization.tgtTransport x1₁ (z - !₂[0, L])).toContinuousLinearMap
      let f₂ : T.E →L[ℝ] T.E := (g₂.toTrivialization.tgtTransport x2₁ (z + !₂[0, L])).toContinuousLinearMap
      let f₃ : T.E →L[ℝ] T.E := (g₃.toTrivialization.tgtTransport x3₁ z).toContinuousLinearMap
      change f₃.comp (floerCut (z 1) • η₁ (z - !₂[0, L]) + floerCut (-z 1) • η₂ (z + !₂[0, L])) =
        floerCut (z 1) • (f₁.comp (η₁ (z - !₂[0, L]))) +
        floerCut (-z 1) • (f₂.comp (η₂ (z + !₂[0, L])))
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, map_add, _root_.map_smul]
      refine congrArg₂ (· + ·) (congrArg (floerCut (z 1) • ·) ?_) (congrArg (floerCut (-z 1) • ·) ?_)
      · by_cases h1 : (R₀ : ℝ) ≤ |(z - !₂[0, L]) 1|
        · rw [hη₁_supp _ h1, ContinuousLinearMap.zero_apply, map_zero, map_zero]
        · have hge : -L + (R₀ : ℝ) + 1 ≤ z 1 := by
            have : |z 1 - L| < (R₀ : ℝ) := not_le.mp h1
            linarith [(abs_lt.mp this).1, Nat.cast_nonneg (α := ℝ) R₀]
          exact congrArg (fun f : T.E ≃L[ℝ] T.E => f (η₁ (z - !₂[0, L]) v)) (G_data.σt₃_eq₁ 1 z hge)
      · by_cases h2 : (R₀ : ℝ) ≤ |(z + !₂[0, L]) 1|
        · rw [hη₂_supp _ h2, ContinuousLinearMap.zero_apply, map_zero, map_zero]
        · have hle : z 1 ≤ L - (R₀ : ℝ) - 1 := by
            have : |z 1 + L| < (R₀ : ℝ) := not_le.mp h2
            linarith [(abs_lt.mp this).2, Nat.cast_nonneg (α := ℝ) R₀]
          exact congrArg (fun f : T.E ≃L[ℝ] T.E => f (η₂ (z + !₂[0, L]) v)) (G_data.σt₃_eq₂ 1 z hle)
    have hrel_L3_1' := targetModel_rel_of_ae (g₃.toTrivialization.tgtModel x3₁) hrel_L3_1 hae_match
    have heq_g3 : L₃_lin (auxJoinEquiv C₁₀.n C₂₀.n (a₁, a₂)) = exit₃' (S₁.L₃ (S₁.e (u₁, u₂))) :=
      (g₃.toTrivialization.tgtIso x3₁).injective
        ((g₃.toTrivialization.tgtModel x3₁).rel_injective hrel_L3_1' hrel_S1)
    rw [hL₃_t, heq_g3]; exact eY₃_t.apply_symm_apply _
  -- `G_maps` and `G_bijective`
  have hG_maps : ∀ τ (z₁ : stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap)
      (z₂ : stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap),
      G_fam τ (z₁.1, z₂.1) ∈ LinearMap.ker (stabilizedValue (t₃.path τ).1 L₃_clm.toLinearMap) := by
    intro τ z₁ z₂
    change L₃_clm (P_ker τ _).1 + (t₃.path τ).1 (eW₃_t (P_ker τ _).2) = 0
    rw [hD₃_t, hL₃_t, ← map_add]
    change eY₃_t (A₃ τ (P_ker τ _)) = 0
    rw [hP_mem τ, map_zero]
  have hG_bij : ∀ τ, Function.Bijective (fun z :
      stabilizedKernel (t₁.path τ).1 L₁_clm.toLinearMap ×
      stabilizedKernel (t₂.path τ).1 L₂_clm.toLinearMap =>
      (⟨G_fam τ (z.1.1, z.2.1), hG_maps τ z.1 z.2⟩ :
        stabilizedKernel (t₃.path τ).1 L₃_clm.toLinearMap)) :=
    kfb_G_bijective (κ₀ := κ₀) hS₀.1 hS₀.2.1 eW₁ eY₁ eW₂ eY₂ eW₁_t eY₁_t eW₂_t eY₂_t eW₃_t eY₃_t
      D₁_p D₂_p D₃_op P₁.L P₂.L L₃_lin L₁_clm L₂_clm L₃_clm
      hD₁_t hD₂_t hD₃_t hL₁_t hL₂_t hL₃_t hL₁_0 hL₂_0 hL₃_0
      A₃ (fun _ _ => rfl) P_ker preglue_aug G_fam (fun _ _ _ _ _ => rfl) hG_maps
      vK₁ vK₂ hvK₁_ker hvK₂_ker hvK₁_surj hvK₂_surj hvK₁_inj hvK₂_inj hG_inj_P hfin_const
  -- `G_zero` and `G_one` by uniqueness of `L²`-orthogonal projection
  have hG_0 : ∀ (z₁ : stabilizedKernel m₁₀.op S₀.L₁) (z₂ : stabilizedKernel m₂₀.op S₀.L₂),
      G_fam 0 ((auxCast hS₀.1 z₁.1.1, t₁.entry z₁.1.2),
               (auxCast hS₀.2.1 z₂.1.1, t₂.entry z₂.1.2)) =
        (auxCast (congrArg₂ (· + ·) hS₀.1 hS₀.2.1) (κ₀ (z₁, z₂)).1.1,
         t₃.entry (κ₀ (z₁, z₂)).1.2) := fun z₁ z₂ => by
    refine kfb_G_endpoint_unique hκ₀ hS₀.1 hS₀.2.1 hS₀.2.2.2.2 eW₃_t eY₃_t
      t₁.entry t₂.entry t₃.entry t₃.exit (t₃.path 0).1 (congrArg Subtype.val t₃.path.source)
      (D₃_op 0) (hD₃_t 0) L₃_lin L₃_clm hL₃_t hL₃_0 (A₃ 0) (fun _ => rfl) (B₃ 0)
      (fun u v hu hv => by
        obtain ⟨ξa, hξa⟩ := d₀.glued.src.isRealization.exists_rep u
        obtain ⟨ξb, hξb⟩ := d₀.glued.src.isRealization.exists_rep v
        change B₃ 0 (entry₃ u) (entry₃ v) = _
        rw [(hB₃_rep 0 (entry₃ u) (entry₃ v) ξa ξb (hentry₃_rep u ξa hξa) (hentry₃_rep v ξb hξb)).2,
          (d₀.inner_l2 u v ξa ξb hu hv hξa hξb).2]
        refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
        simp only [FloerCylinderInput.floerMetric]
        change T.σ.omega (floerPoint (α₃ 0).map y) (ξa y) (((α₃ 0).path.J (y 1)).endo _ (ξb y)) =
          T.σ.omega (floerPoint d₀.glued.stage.map y) (ξa y) ((d₀.glued.stage.path.J (y 1)).endo _ (ξb y))
        rw [hd0_path]; rfl)
      (inn₃ 0) (hinn₃_val 0) (hinn₃_pos 0) (P_ker 0) (hP_mem 0) (hP_ortho 0) (G_fam 0) z₁ z₂ ?_
    have hv_eq : preglue_aug ((auxCast hS₀.1 z₁.1.1, eW₁_t.symm (t₁.entry z₁.1.2)),
        (auxCast hS₀.2.1 z₂.1.1, eW₂_t.symm (t₂.entry z₂.1.2))) =
        (auxCast (congrArg₂ (· + ·) hS₀.1 hS₀.2.1) (d₀.preglueKernel S₀.e S₀.L₁ S₀.L₂ (z₁, z₂)).1,
         entry₃ (d₀.preglueKernel S₀.e S₀.L₁ S₀.L₂ (z₁, z₂)).2) := by
      refine Prod.ext (auxCast_join hS₀.1 hS₀.2.1 S₀.e S₀.e_apply z₁.1.1 z₂.1.1).symm ?_
      have h1 : eW₁.symm (eW₁_t.symm (t₁.entry z₁.1.2)) = P₁.eW z₁.1.2 := by
        rw [ht₁_entry0 z₁.1.2, eW₁.symm_apply_apply]
      have h2 : eW₂.symm (eW₂_t.symm (t₂.entry z₂.1.2)) = P₂.eW z₂.1.2 := by
        rw [ht₂_entry0 z₂.1.2, eW₂.symm_apply_apply]
      change preglue_clm (eW₁.symm (eW₁_t.symm (t₁.entry z₁.1.2)),
        eW₂.symm (eW₂_t.symm (t₂.entry z₂.1.2))) = _
      rw [h1, h2, hpreglue_clm, P₁.eW.symm_apply_apply, P₂.eW.symm_apply_apply]; rfl
    have hG0_app : G_fam 0 ((auxCast hS₀.1 z₁.1.1, t₁.entry z₁.1.2),
        (auxCast hS₀.2.1 z₂.1.1, t₂.entry z₂.1.2)) =
        ((P_ker 0 (preglue_aug ((auxCast hS₀.1 z₁.1.1, eW₁_t.symm (t₁.entry z₁.1.2)),
          (auxCast hS₀.2.1 z₂.1.1, eW₂_t.symm (t₂.entry z₂.1.2))))).1,
         eW₃_t (P_ker 0 (preglue_aug ((auxCast hS₀.1 z₁.1.1, eW₁_t.symm (t₁.entry z₁.1.2)),
          (auxCast hS₀.2.1 z₂.1.1, eW₂_t.symm (t₂.entry z₂.1.2))))).2) := rfl
    rw [hG0_app, hv_eq]; rfl
  have hG_1 : ∀ (z₁ : stabilizedKernel m₁₁.op S₁.L₁) (z₂ : stabilizedKernel m₂₁.op S₁.L₂),
      G_fam 1 ((auxCast (hS₁.1.trans hn₁_eq) z₁.1.1, t₁.entry' z₁.1.2),
               (auxCast (hS₁.2.1.trans hn₂_eq) z₂.1.1, t₂.entry' z₂.1.2)) =
        (auxCast (congrArg₂ (· + ·) (hS₁.1.trans hn₁_eq) (hS₁.2.1.trans hn₂_eq)) (κ₁ (z₁, z₂)).1.1,
         t₃.entry' (κ₁ (z₁, z₂)).1.2) := fun z₁ z₂ => by
    have hI_heq : HEq S₁.innerF I₀.inner :=
      hS₁.2.2.2.2.trans (stdAuxInnerProduct_heq (congrArg₂ (· + ·) hn₁_eq hn₂_eq))
    refine kfb_G_endpoint_unique hκ₁ (hS₁.1.trans hn₁_eq) (hS₁.2.1.trans hn₂_eq) hI_heq eW₃_t eY₃_t
      t₁.entry' t₂.entry' t₃.entry' t₃.exit' (t₃.path 1).1 (congrArg Subtype.val t₃.path.target)
      (D₃_op 1) (hD₃_t 1) L₃_lin L₃_clm hL₃_t hL₃_1 (A₃ 1) (fun _ => rfl) (B₃ 1)
      (fun u v hu hv => by
        obtain ⟨ξa, hξa⟩ := d₁.glued.src.isRealization.exists_rep u
        obtain ⟨ξb, hξb⟩ := d₁.glued.src.isRealization.exists_rep v
        change B₃ 1 (entry₃' u) (entry₃' v) = _
        rw [(hB₃_rep 1 (entry₃' u) (entry₃' v) ξa ξb (hentry₃'_rep u ξa hξa) (hentry₃'_rep v ξb hξb)).2,
          (d₁.inner_l2 u v ξa ξb hu hv hξa hξb).2]
        refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
        simp only [FloerCylinderInput.floerMetric]
        change T.σ.omega (floerPoint (α₃ 0).map y) (ξa y) (((α₃ 1).path.J (y 1)).endo _ (ξb y)) =
          T.σ.omega (floerPoint d₁.glued.stage.map y) (ξa y) ((d₁.glued.stage.path.J (y 1)).endo _ (ξb y))
        rw [hd1_path, hd1_map]; rfl)
      (inn₃ 1) (hinn₃_val 1) (hinn₃_pos 1) (P_ker 1) (hP_mem 1) (hP_ortho 1) (G_fam 1) z₁ z₂ ?_
    have hv_eq : preglue_aug ((auxCast (hS₁.1.trans hn₁_eq) z₁.1.1, eW₁_t.symm (t₁.entry' z₁.1.2)),
        (auxCast (hS₁.2.1.trans hn₂_eq) z₂.1.1, eW₂_t.symm (t₂.entry' z₂.1.2))) =
        (auxCast (congrArg₂ (· + ·) (hS₁.1.trans hn₁_eq) (hS₁.2.1.trans hn₂_eq))
            (d₁.preglueKernel S₁.e S₁.L₁ S₁.L₂ (z₁, z₂)).1,
         entry₃' (d₁.preglueKernel S₁.e S₁.L₁ S₁.L₂ (z₁, z₂)).2) := by
      refine Prod.ext (auxCast_join (hS₁.1.trans hn₁_eq) (hS₁.2.1.trans hn₂_eq) S₁.e S₁.e_apply z₁.1.1 z₂.1.1).symm ?_
      obtain ⟨ξ₁, hξ₁⟩ := m₁₁.src.isRealization.exists_rep z₁.1.2
      obtain ⟨ξ₂, hξ₂⟩ := m₂₁.src.isRealization.exists_rep z₂.1.2
      have hξ₁_g1 : g₁.toTrivialization.srcRef.rel (eW₁_t.symm (t₁.entry' z₁.1.2)) ξ₁ :=
        ht₁_entry1 z₁.1.2 ξ₁ hξ₁
      have hξ₂_g2 : g₂.toTrivialization.srcRef.rel (eW₂_t.symm (t₂.entry' z₂.1.2)) ξ₂ :=
        ht₂_entry1 z₂.1.2 ξ₂ hξ₂
      have hξ₁_m0 : m₁₀.src.rel (P₁.eW.symm (eW₁.symm (eW₁_t.symm (t₁.entry' z₁.1.2)))) ξ₁ := by
        obtain ⟨ξ₁', hξ₁'⟩ := m₁₀.src.isRealization.exists_rep (P₁.eW.symm (eW₁.symm (eW₁_t.symm (t₁.entry' z₁.1.2))))
        have h1' : g₁.toTrivialization.srcRef.rel (eW₁_t.symm (t₁.entry' z₁.1.2)) ξ₁' := by
          have := heW₁ _ ξ₁' (P₁.eW_comp _ ξ₁' hξ₁'); simpa using this
        exact sourceModel_rel_of_ae m₁₀.src hξ₁' (sourceModel_rel_ae_eq g₁.toTrivialization.srcRef h1' hξ₁_g1)
      have hξ₂_m0 : m₂₀.src.rel (P₂.eW.symm (eW₂.symm (eW₂_t.symm (t₂.entry' z₂.1.2)))) ξ₂ := by
        obtain ⟨ξ₂', hξ₂'⟩ := m₂₀.src.isRealization.exists_rep (P₂.eW.symm (eW₂.symm (eW₂_t.symm (t₂.entry' z₂.1.2))))
        have h2' : g₂.toTrivialization.srcRef.rel (eW₂_t.symm (t₂.entry' z₂.1.2)) ξ₂' := by
          have := heW₂ _ ξ₂' (P₂.eW_comp _ ξ₂' hξ₂'); simpa using this
        exact sourceModel_rel_of_ae m₂₀.src hξ₂' (sourceModel_rel_ae_eq g₂.toTrivialization.srcRef h2' hξ₂_g2)
      obtain ⟨ξ₃₀, hξ₃₀, hae₃₀⟩ := d₀.preglue_rep _ _ ξ₁ ξ₂ hξ₁_m0 hξ₂_m0
      obtain ⟨ξ₃₁, hξ₃₁, hae₃₁⟩ := d₁.preglue_rep z₁.1.2 z₂.1.2 ξ₁ ξ₂ hξ₁ hξ₂
      have hrel0 : g₃.toTrivialization.srcRef.rel
          (preglue_clm (eW₁.symm (eW₁_t.symm (t₁.entry' z₁.1.2)), eW₂.symm (eW₂_t.symm (t₂.entry' z₂.1.2))))
          ξ₃₀ := by
        rw [hpreglue_clm]; exact hentry₃_rep _ ξ₃₀ hξ₃₀
      have hrel1 : g₃.toTrivialization.srcRef.rel (entry₃' (d₁.preglue (z₁.1.2, z₂.1.2))) ξ₃₁ :=
        hentry₃'_rep _ ξ₃₁ hξ₃₁
      have hae_eq : AEEqOnPlane ξ₃₀ ξ₃₁ := by
        filter_upwards [hae₃₀, hae₃₁] with y hy0 hy1
        rw [hy0, hy1, hd₀.1, hd₁.1]
      exact g₃.toTrivialization.srcRef.rel_injective
        (sourceModel_rel_of_ae g₃.toTrivialization.srcRef hrel0 hae_eq) hrel1
    have hG1_app : G_fam 1 ((auxCast (hS₁.1.trans hn₁_eq) z₁.1.1, t₁.entry' z₁.1.2),
        (auxCast (hS₁.2.1.trans hn₂_eq) z₂.1.1, t₂.entry' z₂.1.2)) =
        ((P_ker 1 (preglue_aug ((auxCast (hS₁.1.trans hn₁_eq) z₁.1.1, eW₁_t.symm (t₁.entry' z₁.1.2)),
          (auxCast (hS₁.2.1.trans hn₂_eq) z₂.1.1, eW₂_t.symm (t₂.entry' z₂.1.2))))).1,
         eW₃_t (P_ker 1 (preglue_aug ((auxCast (hS₁.1.trans hn₁_eq) z₁.1.1, eW₁_t.symm (t₁.entry' z₁.1.2)),
          (auxCast (hS₁.2.1.trans hn₂_eq) z₂.1.1, eW₂_t.symm (t₂.entry' z₂.1.2))))).2) := rfl
    rw [hG1_app, hv_eq]; rfl
  -- Assemble `FloerGluingKernelFamily`
  refine ⟨t₃, ⟨{
    n₁ := C₁₀.n
    n₂ := C₂₀.n
    hn₁₀ := hS₀.1
    hn₂₀ := hS₀.2.1
    hn₁₁ := hS₁.1.trans hn₁_eq
    hn₂₁ := hS₁.2.1.trans hn₂_eq
    L₁ := fun _ => L₁_clm
    L₂ := fun _ => L₂_clm
    L₃ := fun _ => L₃_clm
    continuous_L₁ := continuous_const
    continuous_L₂ := continuous_const
    continuous_L₃ := continuous_const
    surj₁ := hsurj₁
    surj₂ := hsurj₂
    surj₃ := hsurj₃
    L₁_zero := hL₁_0
    L₂_zero := hL₂_0
    L₃_zero := hL₃_0
    L₁_one := hL₁_1
    L₂_one := hL₂_1
    L₃_one := hL₃_1
    G := G_fam
    continuous_G := (continuous_const.clm_comp (hPG_cont.clm_comp continuous_const))
    G_maps := hG_maps
    G_bijective := hG_bij
    G_zero := hG_0
    G_one := hG_1 }⟩⟩

end KernelFamilyAssembly

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end
