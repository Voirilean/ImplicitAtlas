import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Zero
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.NeckStageCore
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Cutoff
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Map

/-!
# Uniform weighted tails on a compact family

The tail tests with an arbitrary prescribed tube are open, including
tests on the norm of the logarithm itself. A finite subcover gives one
cut for the entire path. The embedding on the end strip also gives the
uniform pointwise bound needed to define pregluing.
-/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

theorem finite_tail_of_bound {n : ℕ} {N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {ε : ℝ} (hε : 0 < ε) (h : FloerTailBound k δ N f (ENNReal.ofReal (ε ^ 2))) :
    IsFloerTail k δ N f ∧ floerTailNorm k δ N f ≤ ε := by
  obtain ⟨G,hG,hb⟩ := h
  exact ⟨⟨G,hG,hb.trans ENNReal.ofReal_lt_top⟩,
    floerTailNorm_le_of_jetPow_le hε.le (G := G) hG hb.le⟩

theorem bound_of_tail_lt {n : ℕ} {N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ N f) {ε : ℝ} (h : floerTailNorm k δ N f < ε) :
    FloerTailBound k δ N f (ENNReal.ofReal (ε ^ 2)) := by
  have hn : 0 ≤ floerTailNorm k δ N f := floerTailNorm_nonneg
  obtain ⟨G,hG,hb⟩ := exists_jet_close_floerTailNorm hf (half_pos (sub_pos.mpr h))
  refine ⟨G,hG,hb.trans_lt ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (hn.trans_lt h))).mpr
    (sq_lt_sq' (by linarith) (by linarith))

theorem tail_diff {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R) γ)
    (t₀ : unitInterval) (b : Bool) (A : FloerTube (floerOrbitAt p q b))
    (N : ℝ) (hN : 0 ≤ N) (he : (γ t₀).map.onEnd b A k δ N)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, (γ t).map.inTube b A N ∧
      FloerTailBound k δ N (fun y => (γ t).map.logAt b A y - (γ t₀).map.logAt b A y)
        (ENNReal.ofReal (ε ^ 2)) := by
  letI := FloerStage.standard T p q k δ R
  letI := Open.tau T p q k δ
  have hc : Continuous (fun t => (γ t).view) := continuous_induced_dom.comp hγ
  have hmem := Open.basic_mem_nb (P := (γ t₀).view)
    (FloerBasic.tail (γ t₀).map (γ t₀).weighted b A (Set.mem_univ _) N hN he ε hε)
  refine (hc.tendsto t₀).eventually (hmem ⟨he.1,?_⟩)
  have h0 : (fun y => (γ t₀).view.2.logAt b A y - (γ t₀).map.logAt b A y) =
      fun _ (_ : Fin A.n) => (0 : ℝ) := by
    funext y i
    simp [FloerStage.view]
  rw [h0]
  exact tail_zero k δ N A.n (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))

theorem on_end_of_in_tube (s : FloerStage T p q k δ R)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b)) {N : ℝ}
    (hN : 0 ≤ N) (hi : s.map.inTube b A N) : s.map.onEnd b A k δ N := by
  obtain ⟨B,M,hM,hB⟩ := s.weighted.2 b
  exact (FloerLinearization.proved.2.1.1.2 s.includeData.1.raw s.weighted.1 b B A M N hM hN
    hB.1 hi).1 hB

theorem uniform_bound {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R) γ)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ t, (γ t).map.inTube b A N ∧
      FloerTailBound k δ N ((γ t).map.logAt b A) (ENNReal.ofReal (ε ^ 2)) := by
  let V := fun N : ℝ => {t | (γ t).map.inTube b A N ∧
    FloerTailBound k δ N ((γ t).map.logAt b A) (ENNReal.ofReal (ε ^ 2))}
  have ho : ∀ N : ℝ, 0 ≤ N → IsOpen (V N) := by
    intro N hN
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨η,hη,hadd⟩ := floerTailBound_add_small hε ht.2
    filter_upwards [tail_diff hγ t b A N hN (on_end_of_in_tube (γ t) b A hN ht.1)
      η hη] with s hs
    refine ⟨hs.1,?_⟩
    simpa only [add_sub_cancel] using hadd _ hs.2
  have hc : ∀ t, ∃ N : ℝ, 0 ≤ N ∧ t ∈ V N := by
    intro t
    obtain ⟨M,hi,hM⟩ := ((eventually_inTube (γ t).map b A).and
      (eventually_ge_atTop (0 : ℝ))).exists
    have hfin := (isFloerTail_iff_bound _ _ _ _).mpr (on_end_of_in_tube (γ t) b A hM hi).2
    obtain ⟨N,hN,hlt⟩ := ((eventually_ge_atTop M).and
      ((floerTailNorm_tendsto_zero hfin).eventually (gt_mem_nhds hε))).exists
    refine ⟨N,hM.trans hN,fun y hy => hi y (hN.trans hy),bound_of_tail_lt ?_ hlt⟩
    exact (isFloerTail_iff_bound _ _ _ _).mpr (floerTailBound_mono_N hN ((isFloerTail_iff_bound _ _ _ _).mp hfin))
  choose N hN ht using hc
  obtain ⟨s,-,hs⟩ := isCompact_univ.elim_nhds_subcover (fun t => V (N t))
    (fun t _ => (ho _ (hN t)).mem_nhds (ht t))
  filter_upwards [(eventually_all_finset s).mpr (fun t _ => eventually_ge_atTop (N t))] with M hM t
  obtain ⟨u,hu,htu⟩ := mem_iUnion₂.mp (hs (mem_univ t))
  exact ⟨fun y hy => htu.1 y ((hM u hu).trans hy),floerTailBound_mono_N (hM u hu) htu.2⟩

theorem uniform_tails {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R) γ)
    (b : Bool) (A : FloerTube (floerOrbitAt p q b)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ t, (γ t).map.onEnd b A k δ N ∧
      floerTailNorm k δ N ((γ t).map.logAt b A) ≤ ε ∧
      ∀ y : PlaneCoord, N ≤ y 1 → ‖(γ t).map.logAt b A y‖ ≤ ε := by
  have hk : 4 ≤ k := le_trans (by norm_num) (γ 0).small.1
  have hδ : 0 ≤ δ := (γ 0).small.2.1.le
  obtain ⟨C,hC,hsup⟩ := Open.tail_sup hk hδ
  obtain ⟨M,hM,hb⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (uniform_bound hγ b A (ε / C) (by positivity))).exists
  filter_upwards [uniform_bound hγ b A ε hε, eventually_ge_atTop (M + 1)] with N hN hMN t
  have hfin := finite_tail_of_bound hε (hN t).2
  refine ⟨⟨(hN t).1,(isFloerTail_iff_bound _ _ _ _).mp hfin.1⟩,hfin.2,fun y hy => ?_⟩
  have hcont : ContinuousOn ((γ t).map.logAt b A) (endStrip M) := by
    have h1 : ContinuousOn (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2)
        {z | z.2 ∈ A.image (z.1 : FloerTime)} := A.smoothLog.continuousOn
    exact h1.comp (cont0.prod_mk (outward_cont (γ t).map b)).continuousOn
      fun z hz => (hb t).1 z (le_of_lt hz)
  have hp := hsup _ M hM _ hcont (logAt_periodic (γ t).includeData.1.raw b A)
    (ε / C) (by positivity) (hb t).2 y (hMN.trans hy)
  refine (pi_norm_le_iff_of_nonneg hε.le).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact (hp i).trans_eq (mul_div_cancel₀ ε hC.ne')

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
