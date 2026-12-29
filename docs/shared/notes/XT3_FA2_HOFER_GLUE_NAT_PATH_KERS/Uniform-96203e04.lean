import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Correction
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff
variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)
theorem off_small {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : ℝ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, ∀ (s : unitInterval) (E : V.D.Y →L[ℝ] Y),
      ‖E‖ ≤ M * Real.exp (-2*d*c) → ‖-(E.comp (V.off s))‖ * C ≤ ε := by
  obtain ⟨B,hB⟩ := (isCompact_range V.cont_off.norm).bddAbove
  have hd : 0 < d := V.D.stage.small.2.1
  have hlim : Tendsto (fun c : ℝ => M * Real.exp (-2*d*c) * B * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => (-2*d)*c) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -2*d < 0) tendsto_id
    simpa only [mul_zero,zero_mul] using
      (((Real.tendsto_exp_atBot.comp h1).const_mul M).mul_const B).mul_const C
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with c hc
  intro s E hE
  rw [norm_neg]
  refine le_trans (mul_le_mul_of_nonneg_right ((E.opNorm_comp_le _).trans ?_) (hC)) hc.le
  have hb : ‖V.off s‖ ≤ B := hB (mem_range_self s)
  exact mul_le_mul hE hb (norm_nonneg _) ((norm_nonneg E).trans hE)


/-- A collar width can be chosen first, then a uniform lower bound on the
neck length. The error budget can be arbitrarily small. -/
theorem uniform_correction (hpre : FloerGluingPreglue)
    (s₀ : unitInterval) (hs : γ s₀ = γ 0)
    (hle : d ≤ F.minWeight) (hle' : d ≤ F'.minWeight)
    (hm : V.D.stage.path.matches Z.D.stage.path)
    (R : ℕ) (hR : V.D.R ≤ R) (hR' : Z.D.R ≤ R)
    (hsm : IsSmoothEndConstantAt V.D R) (hsm' : IsSmoothEndConstantAt Z.D R)
    (A : FloerTube q) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 2 ≤ c ∧ ∀ᶠ s in 𝓝 s₀, ∀ L : ℝ, (R:ℝ) + c + 4 ≤ L →
      ∃ (E : V.D.Y →L[ℝ] Z.D.Y) (G : Z.D.Y →L[ℝ] V.D.Y),
        IsCross V.D Z.D true c L E ∧ IsCross Z.D V.D false c L G ∧
        ∀ (x : Aux U.n × V.D.W) (z : Aux U'.n × Z.D.W), V.diag s x = 0 → Z.diag s z = 0 →
        ∃ x' z', V.diag s x' - G (Z.off s z') = 0 ∧ Z.diag s z' - E (V.off s x') = 0 ∧
          ‖(x' - x,z' - z)‖ ≤ ε * ‖(x,z)‖ := by
  intro ε hε
  obtain ⟨C⟩ := hpre.2 V.D
  obtain ⟨C'⟩ := hpre.2 Z.D
  let P := mkAdaptedPiece V.D C R hR hsm (V.D.src.choice.tube true) A
  let P' := mkAdaptedPiece Z.D C' R hR' hsm' A (Z.D.src.choice.tube false)
  have hJ (u v : ℝ) (hu : (R:ℝ) < -u) (hv : (R:ℝ) < v) :
      Z.D.stage.path.J v = V.D.stage.path.J u := by
    have h₁ : (V.D.R:ℝ) ≤ R := by exact_mod_cast hR
    have h₂ : (Z.D.R:ℝ) ≤ R := by exact_mod_cast hR'
    exact ((Z.D.stage.right v (by linarith)).2.trans
      (show Z.D.stage.path.plus = V.D.stage.path.minus from Eq.symm hm)).trans
      (V.D.stage.left u (by linarith)).2.symm
  have ht : HEq (P.c.tube false) (P'.c.tube true) :=
    HEq.trans (heq_of_eq P.tube_false) (heq_of_eq P'.tube_true.symm)
  obtain ⟨M,_,hM⟩ := crossD P P' hsm hsm' true rfl ht hJ
  obtain ⟨M',_,hM'⟩ := crossD P' P hsm' hsm false rfl ht.symm
    (fun u v hu hv => (hJ v u hv hu).symm)
  obtain ⟨Q,hQ⟩ := V.center s₀ hs hle
  obtain ⟨Q',hQ'⟩ := Z.center s₀ hs hle'
  let B := 2 * max ‖Q‖ ‖Q'‖
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨c,hc,⟨hc₁,hc₂⟩,h₁,h₂⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (((off_estimate V (Y := Z.D.Y) M Q).and (off_estimate Z (Y := V.D.Y) M' Q')).and
    ((off_small V (Y := Z.D.Y) M B ε hB hε).and (off_small Z (Y := V.D.Y) M' B ε hB hε)))).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [diag_estimate V s₀ Q,diag_estimate Z s₀ Q'] with s hd hd'
  intro L hL
  obtain ⟨E,hE,hE'⟩ := hM c L hc hL
  obtain ⟨G,hG,hG'⟩ := hM' c L hc hL
  haveI := V.D.completeY
  haveI := Z.D.completeY
  refine ⟨E,G,hE',hG',fun x z hx hz => ?_⟩
  have hb : B * max ‖-(G.comp (Z.off s))‖ ‖-(E.comp (V.off s))‖ ≤ ε := by
    rw [mul_comm B]
    rcases le_total ‖-(G.comp (Z.off s))‖ ‖-(E.comp (V.off s))‖ with h|h
    · rw [max_eq_right h]; exact h₁ s E hE
    · rw [max_eq_left h]; exact h₂ s G hG
  simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, sub_eq_add_neg] using
    correct_pair (V.diag s₀) (V.diag s) (Z.diag s₀) (Z.diag s) Q Q' hQ hQ'
      (-(G.comp (Z.off s))) (-(E.comp (V.off s))) hd hd' (hc₂ s G hG) (hc₁ s E hE) hb x z hx hz

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
