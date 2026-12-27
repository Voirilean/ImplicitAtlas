import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Diff

/-!
The estimate of the difference of the multipliers on all windows far out, uniformly in the window.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff Topology ENNReal

theorem box_bdd {a b c d : ℝ} : Bornology.IsBounded (Tube.box a b c d) := by
  have h := Tube.box_relCompact (a := a - 1) (b := b + 1) (c := c - 1) (d := d + 1)
    (a' := a) (b' := b) (c' := c) (d' := d) (by linarith) (by linarith) (by linarith)
    (by linarith)
  exact h.1.isBounded.subset subset_closure

theorem diff_far (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) (a : FloerStage T p q k δ R) (sgn : Bool)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (Pm : FloerRealTransport T) (c S : ℝ)
    (hc0 : 0 ≤ c) (hS : c + 2 ≤ S) (h0in : x0.map.inTube sgn (A sgn) c)
    (hain : a.map.inTube sgn (A sgn) c) (ρ : ℝ) (hρ : 0 < ρ)
    (hρd : ∀ t ∈ Icc (-1:ℝ) 2, ∀ v va : Fin (A sgn).n → ℝ, ‖v‖ ≤ ρ → ‖va‖ ≤ ρ →
      (t, v, va) ∈ domPair (A sgn) Pm)
    (hs0 : ∀ y : PlaneCoord, S ≤ y 1 → ‖x0.map.logAt sgn (A sgn) y‖ ≤ ρ/2)
    (hsa : ∀ y : PlaneCoord, S ≤ y 1 → ‖a.map.logAt sgn (A sgn) y‖ ≤ ρ/2)
    (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ O, Topo.PairOpen k δ (fun b => {A b}) c O ∧ a.view ∈ O ∧
      ∀ b : FloerStage T p q k δ R, b.view ∈ O → b.map.inTube sgn (A sgn) c ∧
        ∀ (n : ℕ) (g : PlaneCoord → Fin (A sgn).n → ℝ),
          (∀ i, IsChartSobolev (Tube.box (-1/2) (3/2) (1/2) (7/2)) (k-1) 2 (fun y => g y i)) →
          (∀ j, IsChartSobolev (Tube.box (-1/4) (5/4) 1 3) (k-1) 2 (fun y =>
            qd (A sgn) Pm b.path.J a.path.J x0.path.J (fun _ => sig sgn (Tube.pt 0 S))
              (fun y => x0.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
              (fun y => a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
              (fun y => b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n))) g y j)) ∧
          (∑ j, chartSobolevENorm (Tube.box (-1/4) (5/4) 1 3) (k-1) 2 (fun y =>
            qd (A sgn) Pm b.path.J a.path.J x0.path.J (fun _ => sig sgn (Tube.pt 0 S))
              (fun y => x0.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
              (fun y => a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
              (fun y => b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n))) g y j)) ≤
            ENNReal.ofReal ε₁ * ∑ i, chartSobolevENorm (Tube.box (-1/2) (3/2) (1/2) (7/2))
              (k-1) 2 (fun y => g y i) := by
  have hk6 : 6 ≤ k := a.small.1
  have hk : 4 ≤ k := by omega
  have hm : 4 ≤ k - 1 := by omega
  have hδ : 0 ≤ δ := a.small.2.1.le
  obtain ⟨G0, hG0, hG0f⟩ := (Topo.onEnd_of_weighted x0.path x0.small x0.map x0.weighted sgn
    (A sgn) c hc0 h0in).2
  obtain ⟨Ga, hGa, hGaf⟩ := (Topo.onEnd_of_weighted a.path a.small a.map a.weighted sgn
    (A sgn) c hc0 hain).2
  change FloerTailJet k c (x0.map.logAt sgn (A sgn)) G0 at hG0
  change floerTailJetPow k δ c G0 < ⊤ at hG0f
  change FloerTailJet k c (a.map.logAt sgn (A sgn)) Ga at hGa
  change floerTailJetPow k δ c Ga < ⊤ at hGaf
  obtain ⟨s0, hs0def⟩ : ∃ s : PlaneCoord → ℝ, ∀ y, s y = sig sgn (Tube.pt 0 S) :=
    ⟨_, fun _ => rfl⟩
  have es : s0 = fun _ => sig sgn (Tube.pt 0 S) := funext hs0def
  have hU2o : IsOpen (Tube.box (-3/4) (7/4) (1/4) (15/4)) := Tube.isOpen_box _ _ _ _
  have Ss : IsChartSobolev (Tube.box (-3/4) (7/4) (1/4) (15/4)) (k-1) 2 s0 :=
    sob_smooth hU2o box_bdd (es ▸ contDiff_const)
  have hSn : ∀ n : ℕ, c + 2 ≤ S + n := fun n => by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ℝ≥0∞, Rb = chartSobolevENorm (Tube.box (-3/4) (7/4) (1/4) (15/4))
        (k-1) 2 s0 + (∑ _i : Fin (A sgn).n, (3 * floerTailJetPow k δ c G0 + 1)) +
      ∑ _i : Fin (A sgn).n, (3 * floerTailJetPow k δ c Ga + 1) := ⟨_, rfl⟩
  have hRbt : Rb ≠ ⊤ := by
    have h3 : ∀ x : ℝ≥0∞, x < ⊤ → 3 * x + 1 ≠ ⊤ := fun x hx =>
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hx.ne, ENNReal.one_ne_top⟩
    rw [hRb]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨enorm_ne_top Ss, ?_⟩, ?_⟩
    · exact (ENNReal.sum_lt_top.2 fun _ _ => (h3 _ hG0f).lt_top).ne
    · exact (ENNReal.sum_lt_top.2 fun _ _ => (h3 _ hGaf).lt_top).ne
  obtain ⟨I0, hI0⟩ : ∃ I : Set (ℝ × ℝ × (Fin (A sgn).n → ℝ) × (Fin (A sgn).n → ℝ)),
      I = Icc (-1:ℝ) 2 ×ˢ ({sig sgn (Tube.pt 0 S)} ×ˢ (closedBall 0 ρ ×ˢ closedBall 0 ρ)) :=
    ⟨_, rfl⟩
  have hI0c : IsCompact I0 := hI0 ▸ isCompact_Icc.prod (isCompact_singleton.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hI0O : I0 ⊆ Om (A sgn) Pm := by
    rw [hI0]
    rintro ⟨t, s, v, va⟩ ⟨ht, -, hv, hva⟩
    exact hρd t ht v va (mem_closedBall_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hva)
  have hrel1 : IsChartRelCompact (Tube.box (-1/2) (3/2) (1/2) (7/2))
      (Tube.box (-3/4) (7/4) (1/4) (15/4)) :=
    Tube.box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrel2 : IsChartRelCompact (Tube.box (-1/4) (5/4) 1 3)
      (Tube.box (-1/2) (3/2) (1/2) (7/2)) :=
    Tube.box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrel3 : IsChartRelCompact (Tube.box (-3/4) (7/4) (1/4) (15/4))
      (Tube.box (-1) 2 0 4) :=
    Tube.box_relCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨η, hη, O1, hO1, haO1, hP⟩ := piece (A sgn) Pm hl hc k δ (fun b => {A b}) c a.view
    x0.path hm (U2 := Tube.box (-3/4) (7/4) (1/4) (15/4)) (U := Tube.box (-1/2) (3/2) (1/2) (7/2))
    (V := Tube.box (-1/4) (5/4) 1 3) hU2o (Tube.isOpen_box _ _ _ _) (Tube.isOpen_box _ _ _ _)
    hrel1 hrel2 box_bdd I0 hI0c hI0O Rb hRbt ε₁ hε₁
  obtain ⟨C, hC, hemb⟩ := Topo.embed (k := k) (U := Tube.box (-1) 2 0 4)
    (V := Tube.box (-3/4) (7/4) (1/4) (15/4)) (Tube.isOpen_box _ _ _ _) hU2o hrel3 hk
  obtain ⟨εt, hεt⟩ : ∃ e : ℝ, e = min (η / (4 * ((A sgn).n : ℝ) + 4)) (ρ / (4 * C + 4)) :=
    ⟨_, rfl⟩
  have hεt0 : 0 < εt := hεt ▸ lt_min (by positivity) (by positivity)
  have htail0 : FloerTailBound k δ c (fun y => a.map.logAt sgn (A sgn) y -
      a.map.logAt sgn (A sgn) y) (ENNReal.ofReal (εt ^ 2)) := by
    have e : (fun y => a.map.logAt sgn (A sgn) y - a.map.logAt sgn (A sgn) y) =
        fun _ (_ : Fin (A sgn).n) => (0 : ℝ) := by
      funext y i
      simp
    rw [e]
    exact Topo.tail_zero k δ c _ (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨O2, hO2, haO2, hb2⟩ := Topo.tail_nbhd A c a.map sgn (A sgn) c hc0 εt a hain htail0
  refine ⟨O1 ∩ O2, @IsOpen.inter _ (TopologicalSpace.generateFrom
    {s | FloerBasic k δ (fun b => {A b}) c s}) _ _ hO1 hO2, ⟨haO1, haO2⟩, fun b hb => ?_⟩
  obtain ⟨hbin, hbt⟩ := hb2 b hb.2
  refine ⟨hbin, fun n g hg => ?_⟩
  obtain ⟨Gd, hGd, hGdlt⟩ := hbt
  change FloerTailJet k c (fun y => b.map.logAt sgn (A sgn) y - a.map.logAt sgn (A sgn) y) Gd
    at hGd
  change floerTailJetPow k δ c Gd < ENNReal.ofReal (εt ^ 2) at hGdlt
  have hGdf : floerTailJetPow k δ c Gd < ⊤ := hGdlt.trans ENNReal.ofReal_lt_top
  have h2e : ∀ x : ℝ≥0∞, x ^ 2 ≤ 3 * floerTailJetPow k δ c Gd → x ≤ ENNReal.ofReal (2 * εt) := by
    intro x hx
    refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
    rw [ENNReal.rpow_two, ENNReal.rpow_two]
    refine hx.trans ?_
    refine (mul_le_mul_left' hGdlt.le 3).trans ?_
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg εt])
  have hτ1 : ∀ y : PlaneCoord, (y + Tube.pt 0 (S + n)) 1 = y 1 + (S + n) := fun y =>
    Tube.add_pt_one _ _ _
  have hmaps : ∀ W : Set PlaneCoord, (∀ y ∈ W, 0 < y 1) →
      MapsTo (fun y => y + Tube.pt 0 (S + n)) W {y : PlaneCoord | c ≤ y 1} := by
    intro W hW y hy
    show c ≤ (y + Tube.pt 0 (S + n)) 1
    rw [hτ1]
    have := hW y hy
    have := hSn n
    linarith
  have htr : Continuous (fun y : PlaneCoord => y + Tube.pt 0 (S + n)) :=
    continuous_id.add continuous_const
  have hpos3 : ∀ y ∈ Tube.box (-1) 2 0 4, 0 < y 1 := fun y hy => hy.2.1
  have hpos2 : ∀ y ∈ Tube.box (-3/4) (7/4) (1/4) (15/4), 0 < y 1 := fun y hy =>
    lt_trans (by norm_num) hy.2.1
  have cont : ∀ (u : FloerCylinderMap T p q), u.inTube sgn (A sgn) c →
      ∀ W : Set PlaneCoord, (∀ y ∈ W, 0 < y 1) →
      ContinuousOn (fun y => u.logAt sgn (A sgn) (y + Tube.pt 0 (S + n))) W := by
    intro u hu W hW
    exact (logAt_contOn u sgn (A sgn) (S := {y | c ≤ y 1}) hu).comp htr.continuousOn (hmaps W hW)
  have cdiff : ∀ l, ContinuousOn (fun y => b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l -
      a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l) (Tube.box (-1) 2 0 4) := fun l =>
    ((continuous_apply l).comp_continuousOn (cont b.map hbin _ hpos3)).sub
      ((continuous_apply l).comp_continuousOn (cont a.map hain _ hpos3))
  have hc3 : c ≤ S + n + 0 := by
    have := hSn n
    linarith
  have hc2 : c ≤ S + n + 1/4 := by linarith
  have hd3 : ∀ l, chartSobolevENorm (Tube.box (-1) 2 0 4) k 2
      (fun y => b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l -
        a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l) ≤ ENNReal.ofReal (2 * εt) := fun l =>
    h2e _ (window_bound hδ hc0 hGd hGdf l (a := -1) (b := 2) (d := 0) (e := 4) (h := S + n)
      le_rfl le_rfl hc3).2
  have wd := fun l => window_bound hδ hc0 hGd hGdf l (a := -3/4) (b := 7/4) (d := 1/4)
    (e := 15/4) (h := S + n) (by norm_num) (by norm_num) hc2
  have hC0 : ∀ y ∈ Tube.box (-3/4) (7/4) (1/4) (15/4), ∀ l,
      |b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l -
        a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l| ≤ C * (2 * εt) := fun y hy l =>
    hemb _ (cdiff l) (2 * εt) (by positivity) (hd3 l) y hy
  have hCe : C * (2 * εt) ≤ ρ / 2 := by
    have h1 : εt ≤ ρ / (4 * C + 4) := hεt ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hεt0.le]
  have hsum : (∑ l, chartSobolevENorm (Tube.box (-3/4) (7/4) (1/4) (15/4)) (k-1) 2
      (fun y => b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l -
        a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) l)) ≤ ENNReal.ofReal η := by
    refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (2 * εt)) fun l _ =>
      (enorm_mono_order (Nat.sub_le k 1) _).trans (h2e _ (wd l).2)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : εt ≤ η / (4 * ((A sgn).n : ℝ) + 4) := hεt ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hεt0.le]
  have hSy : ∀ y ∈ Tube.box (-3/4) (7/4) (1/4) (15/4), S ≤ (y + Tube.pt 0 (S + n)) 1 := by
    intro y hy
    rw [hτ1]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have := hpos2 y hy
    linarith
  have hva : ∀ y ∈ Tube.box (-3/4) (7/4) (1/4) (15/4),
      ‖a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n))‖ ≤ ρ := fun y hy =>
    (hsa _ (hSy y hy)).trans (by linarith)
  have hvc : ∀ y ∈ Tube.box (-3/4) (7/4) (1/4) (15/4),
      ‖b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n))‖ ≤ ρ := by
    intro y hy
    have hd : ‖b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) -
        a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n))‖ ≤ ρ / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
      rw [Real.norm_eq_abs, Pi.sub_apply]
      exact (hC0 y hy l).trans hCe
    have h1 := hsa _ (hSy y hy)
    have h2 := norm_le_insert' (b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
      (a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
    linarith
  have wv : ∀ (u : FloerCylinderMap T p q) (G : Fin (A sgn).n → ℕ × ℕ → PlaneCoord → ℝ),
      FloerTailJet k c (u.logAt sgn (A sgn)) G → floerTailJetPow k δ c G < ⊤ → ∀ i,
      IsChartSobolev (Tube.box (-3/4) (7/4) (1/4) (15/4)) (k-1) 2
          (fun y => u.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) i) ∧
        chartSobolevENorm (Tube.box (-3/4) (7/4) (1/4) (15/4)) (k-1) 2
          (fun y => u.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)) i) ≤
          3 * floerTailJetPow k δ c G + 1 := by
    intro u G hG hf i
    obtain ⟨h1, h2⟩ := window_bound hδ hc0 hG hf i (a := -3/4) (b := 7/4) (d := 1/4)
      (e := 15/4) (h := S + n) (by norm_num) (by norm_num) hc2
    refine ⟨sob_order (Nat.sub_le k 1) h1, (enorm_mono_order (Nat.sub_le k 1) _).trans ?_⟩
    exact (le_sq_add_one _).trans (add_le_add_right h2 1)
  have key := hP b.view hb.1 s0
    (fun y => x0.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
    (fun y => a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
    (fun y => b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
    (es ▸ continuousOn_const) (cont x0.map h0in _ hpos2) (cont a.map hain _ hpos2)
    (cont b.map hbin _ hpos2)
  have hI : ∀ (u : PlaneCoord → Fin (A sgn).n → ℝ),
      (∀ y ∈ Tube.box (-3/4) (7/4) (1/4) (15/4), ‖u y‖ ≤ ρ) →
      ∀ y ∈ Tube.box (-3/4) (7/4) (1/4) (15/4),
        (y 0, s0 y, x0.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)), u y) ∈ I0 := by
    intro u hu y hy
    rw [hI0]
    have h0y := hy.1
    refine ⟨⟨by linarith [h0y.1], by linarith [h0y.2]⟩, hs0def y, ?_, ?_⟩
    · exact mem_closedBall_zero_iff.2 ((hs0 _ (hSy y hy)).trans (by linarith))
    · exact mem_closedBall_zero_iff.2 (hu y hy)
  rw [← es]
  exact key (hI _ hva) (hI _ hvc) Ss (fun i => (wv x0.map G0 hG0 hG0f i).1)
    (fun i => (wv a.map Ga hGa hGaf i).1) (fun i => sob_order (Nat.sub_le k 1) (wd i).1)
    (hRb ▸ le_self_add.trans le_self_add)
    (hRb ▸ (Finset.sum_le_sum (s := Finset.univ) fun i _ => (wv x0.map G0 hG0 hG0f i).2).trans
      (le_add_self.trans le_self_add))
    (hRb ▸ (Finset.sum_le_sum (s := Finset.univ) fun i _ => (wv a.map Ga hGa hGaf i).2).trans
      le_add_self) hsum g hg

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
