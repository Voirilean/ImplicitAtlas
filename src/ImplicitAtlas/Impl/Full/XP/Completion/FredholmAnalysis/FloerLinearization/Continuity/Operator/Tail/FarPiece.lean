import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Shift
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.NearTube

/-! The estimate on all the translated windows along an end, over one short interval of time. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Dlog Dexp Ex eS ex De Dexp_Dlog Dexp_eq refl_iso refl_zero refl_one tail_ball logAt_contOn
    sob_of_enorm enorm_ne_top sob_restrict enorm_mono_set coord_dist outward_refl)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
  (tau nb basic_mem_nb transport_cond isUnit_diag)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open scoped Manifold ContDiff Topology ENNReal

theorem le_of_sq_le_add {x y : ℝ≥0∞} (h : x ^ 2 ≤ y) : x ≤ y + 1 := by
  rcases le_total x 1 with h1 | h1
  · exact h1.trans le_add_self
  · exact ((le_self_pow h1 two_ne_zero).trans h).trans le_self_add

theorem le_of_sq_le_three {x : ℝ≥0∞} {e : ℝ} (he : 0 ≤ e)
    (h : x ^ 2 ≤ 3 * ENNReal.ofReal (e ^ 2)) : x ≤ ENNReal.ofReal (2 * e) := by
  refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  refine h.trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg e]

/-- **The estimate on the windows along an end.** -/
theorem far_window {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    (ha : a.includeData ∈ U)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ) (hcut : 0 ≤ cut)
    (b : Bool) (dd : Fin 2) (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) (r : ℝ) (hr : 0 < r) (hr4 : r ≤ 1/4)
    (step : ℝ) (hstep : 0 ≤ step)
    (S : ℝ) (hSR : (R:ℝ) ≤ S) (hSR0 : (R₀:ℝ) ≤ S) (N : ℝ) (hN : 0 ≤ N) (hNS : N ≤ S)
    (hcS : g.toTrivialization.srcRef.choice.cut ≤ S)
    (h0in : x0.map.inTube b (A b) N) (hain : a.map.inTube b (A b) N)
    (bx aa : T.M) (ρ : ℝ) (hρ : 0 < ρ)
    (hchart : ∀ t ∈ Icc (τ-r) (τ+r), ∀ v : Fin (A b).n → ℝ, ‖v‖ ≤ ρ →
      v ∈ (A b).dom (t : FloerTime) ∧ Ex (A b) t v ∈ (extChartAt T.I bx).source ∧
      Ex (A b) t v ∈ (extChartAt T.I aa).source ∧
      Ex (A b) t v ∈ (g.toTrivialization.srcRef.choice.tube b).image (t : FloerTime))
    (hlog : ∀ y : PlaneCoord, S ≤ y 1 →
      ‖x0.map.logAt b (A b) y‖ ≤ ρ/2 ∧ ‖a.map.logAt b (A b) y‖ ≤ ρ/2)
    (e : T.E ≃L[ℝ] (Fin (A b).n → ℝ))
    (σ0 : ℝ) (hσ0R : (R:ℝ) ≤ if b then σ0 else -σ0) (hσ0R0 : (R₀:ℝ) ≤ if b then σ0 else -σ0)
    (hK3W : ∀ t ∈ Icc (τ-r) (τ+r), ∀ v w : Fin (A b).n → ℝ, ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
      packB ![t, σ0] ![v, w, w, 0, 0, 0, 0, 0, 0] ∈
        WT g.transport x0.path a.path a.map a.small aa bx e (A b)
          {z : ℝ × (Fin (A b).n → ℝ) | z.2 ∈ (A b).dom (z.1 : FloerTime) ∧
            Ex (A b) z.1 z.2 ∈ (extChartAt T.I bx).source ∧
            Ex (A b) z.1 z.2 ∈ (g.toTrivialization.srcRef.choice.tube b).image
              (z.1 : FloerTime)})
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a, ∀ hc : c.includeData ∈ U,
      ∀ (w : g.W) (ξ : FloerAlong x0.includeData.1.raw), g.toTrivialization.srcRef.rel w ξ →
      ∀ (η0 η1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
        (C : FloerConnectionData (inpt c.path c.map c.small))
        (C1 : FloerConnectionData (inpt a.path a.map a.small)),
        (∀ ξ', g.toTrivialization.srcRef.rel w ξ' →
          FloerWeakEquation C .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨c.includeData, hc⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨c.includeData, hc⟩) η0) ∧
          FloerWeakEquation C1 .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨a.includeData, ha⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η1)) →
      ∀ n : ℕ,
        (∀ i, IsChartSobolev
            (ball (τ • planeDir 0 + (S+1) • planeDir 1 + ((n:ℝ) * step) • planeDir 1) (r/8))
            (k-1) 2 (fun y => x0.includeData.1.raw.tubeExpr b (A b)
              (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ∧
        (∑ i, chartSobolevENorm
            (ball (τ • planeDir 0 + (S+1) • planeDir 1 + ((n:ℝ) * step) • planeDir 1) (r/8))
            (k-1) 2 (fun y => x0.includeData.1.raw.tubeExpr b (A b)
              (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ≤
          ENNReal.ofReal ε * ∑ i, chartSobolevENorm
            (ball (τ • planeDir 0 + (S+1) • planeDir 1 + ((n:ℝ) * step) • planeDir 1) (r/4))
            k 2 (fun y => x0.includeData.1.raw.tubeExpr b
              (g.toTrivialization.srcRef.choice.tube b) ξ y i) := by
  haveI := T.σ.finite
  have hk6 : 6 ≤ k := a.small.1
  have hk4 : 4 ≤ k := by omega
  have hδ : 0 ≤ δ := a.small.2.1.le
  have hcS0 : 0 ≤ g.toTrivialization.srcRef.choice.cut := g.toTrivialization.srcRef.choice.zero_le_cut
  obtain ⟨B, hB⟩ : ∃ B : FloerTube (floerOrbitAt p q b),
      B = g.toTrivialization.srcRef.choice.tube b := ⟨_, rfl⟩
  rw [← hB] at hchart hK3W
  rw [← hB]
  obtain ⟨c0, hc0⟩ : ∃ c0 : PlaneCoord, c0 = τ • planeDir 0 + (S+1) • planeDir 1 := ⟨_, rfl⟩
  rw [← hc0]
  obtain ⟨en, hen⟩ : ∃ en : ℕ → PlaneCoord, ∀ n, en n = ((n:ℝ) * step) • planeDir 1 :=
    ⟨_, fun _ => rfl⟩
  simp only [← hen]
  have en0 : ∀ n, en n 0 = 0 := fun n => by
    rw [hen]
    simp [planeDir]
  have en1 : ∀ n, en n 1 = (n:ℝ) * step := fun n => by
    rw [hen]
    simp [planeDir]
  have c00 : c0 0 = τ := by
    rw [hc0]
    simp [planeDir]
  have c01 : c0 1 = S + 1 := by
    rw [hc0]
    simp [planeDir]
  have hcn0 : ∀ n, (c0 + en n) 0 = τ := fun n => by
    rw [PiLp.add_apply, c00, en0, add_zero]
  have hcn1 : ∀ n, (c0 + en n) 1 = S + 1 + (n:ℝ) * step := fun n => by
    rw [PiLp.add_apply, c01, en1]
  have hns : ∀ n : ℕ, 0 ≤ (n:ℝ) * step := fun n => mul_nonneg (Nat.cast_nonneg n) hstep
  -- the points of the windows
  have hwin : ∀ (n : ℕ) (s : ℝ), s ≤ 1 → ∀ w ∈ ball (c0 + en n) s,
      w 0 ∈ Icc (τ-s) (τ+s) ∧ S ≤ w 1 ∧ N ≤ w 1 := by
    intro n s hs w hw
    have h0 := (coord_dist w (c0 + en n) 0).trans_lt (mem_ball.1 hw)
    have h1 := (coord_dist w (c0 + en n) 1).trans_lt (mem_ball.1 hw)
    rw [hcn0, abs_lt] at h0
    rw [hcn1, abs_lt] at h1
    have h2 := hns n
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h1.1], by linarith [h1.1]⟩
  obtain ⟨zt, hzt⟩ : ∃ zt, zt = reflectAt b c0 := ⟨_, rfl⟩
  have hφ : ∀ (n : ℕ) (s : ℝ), ∀ y ∈ ball zt s, reflectAt b y + en n ∈ ball (c0 + en n) s := by
    intro n s y hy
    rw [hzt] at hy
    have h := refl_mem_ball b hy
    rw [mem_ball] at h ⊢
    rwa [dist_add_right]
  have hφc : ∀ n, Continuous fun y : PlaneCoord => reflectAt b y + en n := by
    intro n
    obtain ⟨E, hE⟩ := refl_iso b
    have hf : reflectAt b = E := funext hE
    rw [hf]
    exact E.continuous.add continuous_const
  have hhn : ∀ (n : ℕ) (y : PlaneCoord),
      reflectAt b (reflectAt b y + en n) = y + reflectAt b (en n) := fun n y => by
    rw [refl_add, refl_refl]
  have hzt0 : zt 0 = τ := by rw [hzt, refl_zero, c00]
  have hzr : ∀ s ≤ (1:ℝ), ∀ y ∈ ball zt s, y 0 ∈ Icc (τ-s) (τ+s) := by
    intro s hs y hy
    have h0 := (coord_dist y zt 0).trans_lt (mem_ball.1 hy)
    rw [hzt0, abs_lt] at h0
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  -- the reference logarithms
  obtain ⟨Gx, hGx, hGxf⟩ := (Topo.onEnd_of_weighted x0.path x0.small x0.map x0.weighted b
    (A b) N hN h0in).2
  obtain ⟨Ga, hGa, hGaf⟩ := (Topo.onEnd_of_weighted a.path a.small a.map a.weighted b
    (A b) N hN hain).2
  change FloerTailJet k N (x0.map.logAt b (A b)) Gx at hGx
  change floerTailJetPow k δ N Gx < ⊤ at hGxf
  change FloerTailJet k N (a.map.logAt b (A b)) Ga at hGa
  change floerTailJetPow k δ N Ga < ⊤ at hGaf
  have htb : ∀ (f : PlaneCoord → Fin (A b).n → ℝ) (G : Fin (A b).n → ℕ × ℕ → PlaneCoord → ℝ),
      FloerTailJet k N f G → floerTailJetPow k δ N G < ⊤ → ∀ (n : ℕ) (s : ℝ), s ≤ 1/2 → ∀ i,
      IsChartSobolev (ball (c0 + en n) s) k 2 (fun y => f y i) ∧
        chartSobolevENorm (ball (c0 + en n) s) k 2 (fun y => f y i) ^ 2 ≤
          3 * floerTailJetPow k δ N G := by
    intro f G hG hf n s hs i
    exact tail_ball (δ := δ) hδ hN hG hf (z := c0 + en n) (r := s) hs
      (by rw [hcn0]; exact hτ) (by rw [hcn1]; linarith [hns n]) i
  obtain ⟨R1, hR1def⟩ : ∃ R1 : ℝ≥0∞,
      R1 = (∑ _i : Fin (A b).n, (3 * floerTailJetPow k δ N Gx + 1)) +
        ∑ _i : Fin (A b).n, (3 * floerTailJetPow k δ N Ga + 1) := ⟨_, rfl⟩
  have hR1 : R1 ≠ ⊤ := by
    have h3 : ∀ x : ℝ≥0∞, x < ⊤ → 3 * x + 1 ≠ ⊤ := fun x hx =>
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) hx.ne, ENNReal.one_ne_top⟩
    rw [hR1def]
    exact ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun _ _ => (h3 _ hGxf).lt_top).ne,
      (ENNReal.sum_lt_top.2 fun _ _ => (h3 _ hGaf).lt_top).ne⟩
  -- the compact set of values
  obtain ⟨K3, hK3def⟩ : ∃ K3 : Set (ℝ × ℝ × (Fin (A b).n → ℝ) × (Fin (A b).n → ℝ)),
      K3 = Icc (τ-r) (τ+r) ×ˢ ({σ0} ×ˢ (closedBall 0 ρ ×ˢ closedBall 0 ρ)) := ⟨_, rfl⟩
  have hK3 : IsCompact K3 := hK3def ▸ isCompact_Icc.prod (isCompact_singleton.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hdaa : ∀ y, (a.map.outward true y, a.map.outward true y) ∈ g.transport.diagNbhd ∧
      IsUnit (g.transport.map (a.map.outward true y) (a.map.outward true y)) ∧
      IsUnit (g.transport.complexMap (a.path.J (y 1)) (a.path.J (y 1))
        (a.map.outward true y) (a.map.outward true y)) := fun y => by
    refine ⟨g.transport.diag_mem _, ?_,
      isUnit_diag g.transport (a.path.compatible (y 1)) (a.path.compatible (y 1)) _⟩
    rw [g.transport.map_diag]
    exact isUnit_one
  obtain ⟨hΩ, hM⟩ := tube_change (A b) B bx
  obtain ⟨η, hη, S', hS', hest⟩ := piece_est x0 g a ha (fun y => ⟨(hdaa y).2.1, (hdaa y).2.2⟩)
    (A b) aa bx e (fun w => De B bx (w.1, B.log (w.1 : FloerTime) (Ex (A b) w.1 w.2))) _ hΩ hM dd
    (fun _ => σ0) contDiff_const zt r hr K3 hK3
    (fun w hw => by
      rw [hK3def] at hw
      obtain ⟨h1, h2, h3, h4⟩ := hw
      rw [mem_singleton_iff] at h2
      rw [h2]
      exact hK3W _ h1 _ _ (mem_closedBall_zero_iff.1 h3) (mem_closedBall_zero_iff.1 h4))
    R1 hR1 ε hε
  -- the size of the perturbation
  obtain ⟨c1, hc1⟩ : ∃ c1 : PlaneCoord, c1 = c0 := ⟨_, rfl⟩
  obtain ⟨Ce, hCe, hemb⟩ := Topo.embed (k := k) (U := ball c0 (2*r)) (V := ball c0 r)
    isOpen_ball isOpen_ball (relC_ball c0 (by linarith)) hk4
  obtain ⟨εt, hεt⟩ : ∃ εt : ℝ, εt = min (η / (2 * ((A b).n : ℝ) + 2)) (ρ / (4 * Ce + 4)) :=
    ⟨_, rfl⟩
  have hεt0 : 0 < εt := by
    rw [hεt]
    exact lt_min (by positivity) (by positivity)
  have htail0 : FloerTailBound k δ N (fun y => a.map.logAt b (A b) y -
      a.map.logAt b (A b) y) (ENNReal.ofReal (εt ^ 2)) := by
    have e0 : (fun y => a.map.logAt b (A b) y - a.map.logAt b (A b) y) =
        fun _ (_ : Fin (A b).n) => (0 : ℝ) := by
      funext y i
      simp
    rw [e0]
    exact Topo.tail_zero k δ N _ (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨O, hO, haO, hOt⟩ := Topo.tail_nbhd A cut a.map b (A b) N hN εt a hain htail0
  -- the neighbourhood
  have hopen : @IsOpen _ (FloerStage.standard T p q k δ R) (FloerStage.view ⁻¹' O) := by
    rw [← Topo.stage_topology_eq (fun b' => A b') cut hcut]
    exact ⟨O, hO, rfl⟩
  have hF1 : ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a, c.view ∈ O := by
    letI := FloerStage.standard T p q k δ R
    exact hopen.mem_nhds haO
  have hF2 : ∀ᶠ z' in nb k δ a.view, ∀ c : FloerStage T p q k δ R, c.view = z' →
      (∀ t ∈ S', (c.path, c.map) ∈ t) := by
    have h : ∀ᶠ z' in nb k δ a.view, ∀ t ∈ S', z' ∈ t := by
      rw [eventually_all_finset]
      intro t ht
      exact basic_mem_nb (hS' t ht).1 (hS' t ht).2
    refine h.mono fun z' hz' c hc t ht => ?_
    have h1 := hz' t ht
    rw [← hc] at h1
    exact h1
  have hF3 := transport_cond a a g.transport hdaa
  have hF : ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a,
      (∀ t ∈ S', (c.path, c.map) ∈ t) ∧
      (∀ y, (a.map.outward true y, c.map.outward true y) ∈ g.transport.diagNbhd ∧
        IsUnit (g.transport.map (a.map.outward true y) (c.map.outward true y)) ∧
        IsUnit (g.transport.complexMap (a.path.J (y 1)) (c.path.J (y 1))
          (a.map.outward true y) (c.map.outward true y))) := by
    have h : ∀ᶠ z' in nb k δ a.view, ∀ c : FloerStage T p q k δ R, c.view = z' →
        (∀ t ∈ S', (c.path, c.map) ∈ t) ∧
        (∀ y, (a.map.outward true y, c.map.outward true y) ∈ g.transport.diagNbhd ∧
          IsUnit (g.transport.map (a.map.outward true y) (c.map.outward true y)) ∧
          IsUnit (g.transport.complexMap (a.path.J (y 1)) (c.path.J (y 1))
            (a.map.outward true y) (c.map.outward true y))) := by
      filter_upwards [hF2, hF3] with z' h2 h3 c hc
      exact ⟨h2 c hc, h3 c hc⟩
    have e0 : @nhds _ (FloerStage.standard T p q k δ R) a =
        comap FloerStage.view (nb k δ a.view) :=
      @nhds_induced _ _ (tau T p q k δ) FloerStage.view a
    rw [e0, eventually_comap]
    exact h
  filter_upwards [hF1, hF] with c hcO hc4 hc w ξ hξ η0 η1 C C1 hsol n
  obtain ⟨hcS', hcd⟩ := hc4
  obtain ⟨hcin, hct⟩ := hOt c hcO
  obtain ⟨Gd, hGd, hqd⟩ := hct
  change FloerTailJet k N (fun y => c.map.logAt b (A b) y - a.map.logAt b (A b) y) Gd at hGd
  change floerTailJetPow k δ N Gd < ENNReal.ofReal (εt ^ 2) at hqd
  have hdiff : ∀ (s : ℝ), s ≤ 1/2 → ∀ i,
      IsChartSobolev (ball (c0 + en n) s) k 2
          (fun y => c.map.logAt b (A b) y i - a.map.logAt b (A b) y i) ∧
        chartSobolevENorm (ball (c0 + en n) s) k 2
          (fun y => c.map.logAt b (A b) y i - a.map.logAt b (A b) y i) ≤
            ENNReal.ofReal (2 * εt) := by
    intro s hs i
    have h := htb _ Gd hGd (lt_of_lt_of_le hqd le_top) n s hs i
    refine ⟨h.1, le_of_sq_le_three hεt0.le (h.2.trans (mul_le_mul_left' hqd.le _))⟩
  have hcimg : ∀ s ≤ (1:ℝ), ∀ w ∈ ball (c0 + en n) s,
      c.map.outward b w ∈ (A b).image (w 0 : FloerTime) := fun s hs w hw =>
    hcin w (hwin n s hs w hw).2.2
  -- uniform smallness of the logarithm of the nearby map on the window
  have hsup : ∀ w ∈ ball (c0 + en n) r, ‖c.map.logAt b (A b) w‖ ≤ ρ := by
    intro w hw
    have hbound : ∀ i, |c.map.logAt b (A b) w i - a.map.logAt b (A b) w i| ≤ Ce * (2 * εt) := by
      intro i
      have h1 := hdiff (2*r) (by linarith) i
      have hsh := enorm_shift (isOpen_ball (x := c0 + en n) (ε := 2*r)) (en n) k
        (fun y => c.map.logAt b (A b) y i - a.map.logAt b (A b) y i)
      rw [preimage_add_ball] at hsh
      have hcont : ContinuousOn (fun y => c.map.logAt b (A b) (y + en n) i -
          a.map.logAt b (A b) (y + en n) i) (ball c0 (2*r)) := by
        have hm : MapsTo (fun y : PlaneCoord => y + en n) (ball c0 (2*r))
            (ball (c0 + en n) (2*r)) := fun y hy => by
          rw [mem_ball] at hy ⊢
          rwa [dist_add_right]
        have hc1 := logAt_contOn c.map b (A b) (S := ball (c0 + en n) (2*r))
          (fun y hy => hcimg (2*r) (by linarith) y hy)
        have hc2 := logAt_contOn a.map b (A b) (S := ball (c0 + en n) (2*r))
          (fun y hy => hain y (hwin n (2*r) (by linarith) y hy).2.2)
        have hsh : Continuous fun y : PlaneCoord => y + en n := continuous_id.add continuous_const
        exact (((continuous_apply i).comp_continuousOn hc1).sub
          ((continuous_apply i).comp_continuousOn hc2)).comp hsh.continuousOn hm
      have hwm : w - en n ∈ ball c0 r := by
        rw [mem_ball] at hw ⊢
        rwa [← dist_add_right _ _ (en n), sub_add_cancel]
      have h := hemb _ hcont (2 * εt) (by positivity) (hsh.trans h1.2) (w - en n) hwm
      simp only [sub_add_cancel] at h
      exact h
    have hd : ‖c.map.logAt b (A b) w - a.map.logAt b (A b) w‖ ≤ ρ/2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs, Pi.sub_apply]
      refine (hbound i).trans ?_
      have h1 : εt ≤ ρ / (4 * Ce + 4) := hεt ▸ min_le_right _ _
      have h2 : εt * (4 * Ce + 4) ≤ ρ := (le_div_iff₀ (by positivity)).1 h1
      nlinarith [mul_nonneg hCe.le hεt0.le]
    have ha2 := (hlog w (hwin n r (by linarith) w hw).2.1).2
    calc ‖c.map.logAt b (A b) w‖
        = ‖(c.map.logAt b (A b) w - a.map.logAt b (A b) w) + a.map.logAt b (A b) w‖ := by
          rw [sub_add_cancel]
      _ ≤ ρ/2 + ρ/2 := (norm_add_le _ _).trans (add_le_add hd ha2)
      _ = ρ := by ring
  -- the functions of the window
  obtain ⟨v0, hv0⟩ : ∃ v0 : PlaneCoord → Fin (A b).n → ℝ,
      v0 = fun y => x0.map.logAt b (A b) (reflectAt b y + en n) := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v1 : PlaneCoord → Fin (A b).n → ℝ,
      v1 = fun y => a.map.logAt b (A b) (reflectAt b y + en n) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : PlaneCoord → Fin (A b).n → ℝ,
      v = fun y => c.map.logAt b (A b) (reflectAt b y + en n) := ⟨_, rfl⟩
  have hcont : ∀ (u : FloerCylinderMap T p q),
      (∀ w ∈ ball (c0 + en n) r, u.outward b w ∈ (A b).image (w 0 : FloerTime)) →
      ContinuousOn (fun y => u.logAt b (A b) (reflectAt b y + en n)) (ball zt r) := by
    intro u hu
    exact (logAt_contOn u b (A b) (S := ball (c0 + en n) r) hu).comp (hφc n).continuousOn
      (fun y hy => hφ n r y hy)
  have cv0 : ContinuousOn v0 (ball zt r) := hv0 ▸ hcont x0.map
    (fun w hw => h0in w (hwin n r (by linarith) w hw).2.2)
  have cv1 : ContinuousOn v1 (ball zt r) := hv1 ▸ hcont a.map
    (fun w hw => hain w (hwin n r (by linarith) w hw).2.2)
  have cv : ContinuousOn v (ball zt r) := hv ▸ hcont c.map (hcimg r (by linarith))
  have htr : ∀ (f : PlaneCoord → ℝ), IsChartSobolev (ball (c0 + en n) r) k 2 f →
      IsChartSobolev (ball zt r) k 2 (fun y => f (reflectAt b y + en n)) ∧
      chartSobolevENorm (ball zt r) k 2 (fun y => f (reflectAt b y + en n)) ≤
        chartSobolevENorm (ball (c0 + en n) r) k 2 f := by
    intro f hf
    have h := win_fwd b c0 (en n) r hf
    rwa [← hzt] at h
  have s0 : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v0 y i) := fun i => by
    rw [hv0]
    exact (htr _ (htb _ Gx hGx hGxf n r (by linarith) i).1).1
  have s1 : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v1 y i) := fun i => by
    rw [hv1]
    exact (htr _ (htb _ Ga hGa hGaf n r (by linarith) i).1).1
  have n0 : (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v0 y i)) ≤ R1 := by
    rw [hR1def]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) le_self_add
    have h := htb _ Gx hGx hGxf n r (by linarith) i
    rw [hv0]
    exact (htr _ h.1).2.trans (le_of_sq_le_add h.2)
  have n1 : (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v1 y i)) ≤ R1 := by
    rw [hR1def]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) le_add_self
    have h := htb _ Ga hGa hGaf n r (by linarith) i
    rw [hv1]
    exact (htr _ h.1).2.trans (le_of_sq_le_add h.2)
  have sd : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i - v1 y i) := fun i => by
    rw [hv, hv1]
    exact (htr _ (hdiff r (by linarith) i).1).1
  have nd : (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v y i - v1 y i)) ≤
      ENNReal.ofReal η := by
    have h1 : ∀ i, chartSobolevENorm (ball zt r) k 2 (fun y => v y i - v1 y i) ≤
        ENNReal.ofReal (2 * εt) := fun i => by
      have h := hdiff r (by linarith) i
      rw [hv, hv1]
      exact (htr _ h.1).2.trans h.2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : εt ≤ η / (2 * ((A b).n : ℝ) + 2) := hεt ▸ min_le_left _ _
    have h3 : εt * (2 * ((A b).n : ℝ) + 2) ≤ η := (le_div_iff₀ (by positivity)).1 h2
    nlinarith
  -- the source coordinates on the window
  obtain ⟨g0r, hg0r⟩ : ∃ g0r : PlaneCoord → Fin B.n → ℝ,
      g0r = fun y => x0.includeData.1.raw.tubeExpr b B ξ (reflectAt b y + en n) := ⟨_, rfl⟩
  have hξc : ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier :=
    g.toTrivialization.srcRef.isRealization.rep_mem _ _ hξ
  have htail : IsFloerTail k δ g.toTrivialization.srcRef.choice.cut
      (x0.includeData.1.raw.tubeExpr b B ξ) := by
    rw [hB]
    exact hξc.2.2 b
  obtain ⟨Γ, hΓ, hΓf⟩ := htail
  have hξb : ∀ (s : ℝ), s ≤ 1/2 → ∀ i, IsChartSobolev (ball (c0 + en n) s) k 2
      (fun y => x0.includeData.1.raw.tubeExpr b B ξ y i) := fun s hs i =>
    (tail_ball (δ := δ) hδ hcS0 hΓ hΓf (z := c0 + en n) (r := s) hs (by rw [hcn0]; exact hτ)
      (by rw [hcn1]; linarith [hns n]) i).1
  have h42 : ball zt (r/4) ⊆ ball zt (r/2) := ball_subset_ball (by linarith)
  have h4r : ball zt (r/4) ⊆ ball zt r := ball_subset_ball (by linarith)
  have hg0S : ∀ s : ℝ, s ≤ 1/2 → ∀ i,
      IsChartSobolev (ball zt s) k 2 (fun y => g0r y i) ∧
      chartSobolevENorm (ball zt s) k 2 (fun y => g0r y i) ≤
        chartSobolevENorm (ball (c0 + en n) s) k 2
          (fun y => x0.includeData.1.raw.tubeExpr b B ξ y i) := fun s hs i => by
    have h := win_fwd b c0 (en n) s (hξb s hs i)
    rw [← hzt] at h
    rw [hg0r]
    exact h
  obtain ⟨g0c, g0cont, g0ae, g0S, g0N⟩ := sob_rep hk4 (isOpen_ball (x := zt) (ε := r/2))
    (f := g0r) (fun i => (hg0S (r/2) (by linarith) i).1)
  -- the representative on the window
  obtain ⟨hn, hhdef⟩ : ∃ hn : PlaneCoord, hn = reflectAt b (en n) := ⟨_, rfl⟩
  have hn0 : hn 0 = 0 := by rw [hhdef, refl_zero, en0]
  have hre : ∀ y : PlaneCoord, reflectAt b (y + hn) = reflectAt b y + en n := fun y => by
    rw [hhdef, refl_add, refl_refl]
  have hout : ∀ (u : FloerCylinderMap T p q) (y : PlaneCoord),
      u.outward b (reflectAt b y + en n) = u.outward true (y + hn) := fun u y => by
    rw [out_refl u b (y + hn), hre]
  have hsub0 : ∀ u : PlaneCoord, (u + -hn) 0 = u 0 := fun u => by
    rw [PiLp.add_apply, PiLp.neg_apply, hn0, neg_zero, add_zero]
  obtain ⟨Fx, hFx⟩ : ∃ Fx : FloerAlong x0.includeData.1.raw, ∀ u,
      (Fx u : T.E) = T.fromCoords bx (x0.map.outward true u)
        (De B bx (u 0, B.log (u 0 : FloerTime) (Ex (A b) (u 0) (v0 (u + -hn))))
          (g0c (u + -hn))) :=
    ⟨fun u => T.fromCoords bx (x0.map.outward true u)
        (De B bx (u 0, B.log (u 0 : FloerTime) (Ex (A b) (u 0) (v0 (u + -hn))))
          (g0c (u + -hn))), fun u => rfl⟩
  -- the pointwise identity behind the representative
  have hid : ∀ y ∈ ball zt (r/4), (ξ (y + hn) : T.E) =
      T.fromCoords bx (x0.map.outward true (y + hn))
        (De B bx (y 0, B.log (y 0 : FloerTime) (Ex (A b) (y 0) (v0 y))) (g0r y)) := by
    intro y hy
    have hw : reflectAt b y + en n ∈ ball (c0 + en n) (r/4) := hφ n _ y hy
    have hw' := hwin n (r/4) (by linarith) _ hw
    have hw0 : (reflectAt b y + en n) 0 = y 0 := by
      rw [PiLp.add_apply, refl_zero, en0, add_zero]
    have hwr : reflectAt b (reflectAt b y + en n) = y + hn := by rw [hhdef, hhn]
    have hwo := hout x0.map y
    obtain ⟨x, hx⟩ : ∃ x : T.M, x = x0.map.outward true (y + hn) := ⟨_, rfl⟩
    have hxA : x ∈ (A b).image (y 0 : FloerTime) := by
      have h := h0in _ hw'.2.2
      rwa [hwo, hw0, ← hx] at h
    have hv0y : v0 y = (A b).log (y 0 : FloerTime) x := by
      rw [hv0]
      show (A b).log ((reflectAt b y + en n) 0 : FloerTime)
        (x0.map.outward b (reflectAt b y + en n)) = _
      rw [hw0, hwo, ← hx]
    have hyr : y 0 ∈ Icc (τ-r) (τ+r) := by
      have h := hzr (r/4) (by linarith) y hy
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hsmall0 : ‖(A b).log (y 0 : FloerTime) x‖ ≤ ρ := by
      rw [← hv0y, hv0]
      exact (hlog _ hw'.2.1).1.trans (by linarith)
    have eA : Ex (A b) (y 0) ((A b).log (y 0 : FloerTime) x) = x :=
      ((A b).exp_log (y 0 : FloerTime) x hxA).2
    have hc4 := hchart _ hyr _ hsmall0
    rw [eA] at hc4
    have hxB : x ∈ B.image (y 0 : FloerTime) := hc4.2.2.2
    have hxc : x ∈ (extChartAt T.I bx).source := hc4.2.1
    have hB1 := B.exp_log (y 0 : FloerTime) x hxB
    have hg : g0r y = Dlog B (y 0) x (ξ (y + hn)) := by
      rw [hg0r]
      show mfderiv T.I 𝓘(ℝ, Fin B.n → ℝ) (B.log ((reflectAt b y + en n) 0 : FloerTime))
        (x0.map.outward b (reflectAt b y + en n))
        (ξ (reflectAt b (reflectAt b y + en n))) = _
      rw [hw0, hwo, hwr, ← hx]
      rfl
    have hz : (y 0, B.log (y 0 : FloerTime) x) ∈ eS B bx := by
      refine ⟨hB1.1, ?_⟩
      show B.exp (y 0 : FloerTime) (B.log (y 0 : FloerTime) x) ∈ (extChartAt T.I bx).source
      rw [hB1.2]
      exact hxc
    have hex : ex B bx (y 0, B.log (y 0 : FloerTime) x) = extChartAt T.I bx x := by
      show extChartAt T.I bx (B.exp (y 0 : FloerTime) (B.log (y 0 : FloerTime) x)) = _
      rw [hB1.2]
    have h1 := Dexp_Dlog B (y 0) hxB (ξ (y + hn))
    have h2 := Dexp_eq B bx hz (Dlog B (y 0) x (ξ (y + hn)))
    rw [hex] at h2
    rw [← hx, hv0y, eA, hg]
    exact h1.symm.trans h2
  have hae : ∀ᵐ u ∂(volume.restrict (ball (zt + hn) (r/4))), ξ u = Fx u := by
    have h1 : ∀ᵐ y ∂(volume.restrict (ball zt (r/4))), ∀ i, g0r y i = g0c y i :=
      ae_restrict_of_ae_restrict_of_subset h42 (ae_all_iff.2 g0ae)
    have hmp : MeasurePreserving (fun u : PlaneCoord => u + -hn)
        (volume.restrict ((fun u => u + -hn) ⁻¹' ball zt (r/4)))
        (volume.restrict (ball zt (r/4))) :=
      (measurePreserving_add_right volume (-hn)).restrict_preimage
        (measurableSet_ball (x := zt) (ε := r/4))
    have hpre : (fun u : PlaneCoord => u + -hn) ⁻¹' ball zt (r/4) = ball (zt + hn) (r/4) := by
      have h := preimage_add_ball (zt + hn) (-hn) (r/4)
      rwa [add_neg_cancel_right] at h
    rw [hpre] at hmp
    have h2 := hmp.quasiMeasurePreserving.ae h1
    filter_upwards [h2, ae_restrict_mem (measurableSet_ball (x := zt + hn) (ε := r/4))]
      with u hu hm
    have hy : u + -hn ∈ ball zt (r/4) := by
      rw [← hpre] at hm
      exact hm
    have h3 := hid _ hy
    rw [neg_add_cancel_right, hsub0] at h3
    rw [h3, hFx, funext hu]
  obtain ⟨ξ', hξ', hξ'F⟩ := exists_rep_on g.toTrivialization.srcRef hξ
    (measurableSet_ball (x := zt + hn) (ε := r/4)) Fx hae
  obtain ⟨hwc, hwa⟩ := hsol ξ' hξ'
  -- the estimate on the window
  have hpt : ∀ y ∈ ball zt r,
      x0.map.outward true (y + hn) ∈ (A b).image (y 0 : FloerTime) ∧
      x0.map.outward true (y + hn) ∈ (extChartAt T.I bx).source ∧
      a.map.outward true (y + hn) ∈ (A b).image (y 0 : FloerTime) ∧
      a.map.outward true (y + hn) ∈ (extChartAt T.I aa).source ∧
      c.map.outward true (y + hn) ∈ (A b).image (y 0 : FloerTime) ∧
      c.map.outward true (y + hn) ∈ (extChartAt T.I aa).source := by
    intro y hy
    have hw : reflectAt b y + en n ∈ ball (c0 + en n) r := hφ n _ y hy
    have hw' := hwin n r (by linarith) _ hw
    have hw0 : (reflectAt b y + en n) 0 = y 0 := by
      rw [PiLp.add_apply, refl_zero, en0, add_zero]
    have hy0 : y 0 ∈ Icc (τ-r) (τ+r) := by rw [← hw0]; exact hw'.1
    have key : ∀ (u : FloerCylinderMap T p q), ‖u.logAt b (A b) (reflectAt b y + en n)‖ ≤ ρ →
        u.outward b (reflectAt b y + en n) ∈ (A b).image ((reflectAt b y + en n) 0 : FloerTime) →
        u.outward true (y + hn) ∈ (A b).image (y 0 : FloerTime) ∧
        u.outward true (y + hn) ∈ (extChartAt T.I bx).source ∧
        u.outward true (y + hn) ∈ (extChartAt T.I aa).source := by
      intro u hsm him
      have hwo := hout u y
      rw [hwo, hw0] at him
      have hl : u.logAt b (A b) (reflectAt b y + en n) =
          (A b).log (y 0 : FloerTime) (u.outward true (y + hn)) := by
        show (A b).log ((reflectAt b y + en n) 0 : FloerTime)
          (u.outward b (reflectAt b y + en n)) = _
        rw [hw0, hwo]
      rw [hl] at hsm
      have hc4 := hchart _ hy0 _ hsm
      have eA : Ex (A b) (y 0) ((A b).log (y 0 : FloerTime) (u.outward true (y + hn))) =
          u.outward true (y + hn) := ((A b).exp_log (y 0 : FloerTime) _ him).2
      rw [eA] at hc4
      exact ⟨him, hc4.2.1, hc4.2.2.1⟩
    have k0 := key x0.map ((hlog _ hw'.2.1).1.trans (by linarith)) (h0in _ hw'.2.2)
    have k1 := key a.map ((hlog _ hw'.2.1).2.trans (by linarith)) (hain _ hw'.2.2)
    have k2 := key c.map (hsup _ hw) (hcimg r (by linarith) _ hw)
    exact ⟨k0.1, k0.2.1, k1.1, k1.2.2, k2.1, k2.2.2⟩
  have hJ : ∀ y ∈ ball zt r, x0.path.J σ0 = x0.path.J (y 1 + hn 1) ∧
      a.path.J σ0 = a.path.J (y 1 + hn 1) ∧ a.path.H σ0 = a.path.H (y 1 + hn 1) ∧
      c.path.J σ0 = c.path.J (y 1 + hn 1) ∧ c.path.H σ0 = c.path.H (y 1 + hn 1) := by
    intro y hy
    have hw : reflectAt b y + en n ∈ ball (c0 + en n) r := hφ n _ y hy
    have hw' := hwin n r (by linarith) _ hw
    have hwr : reflectAt b (reflectAt b y + en n) = y + hn := by rw [hhdef, hhn]
    have h1 : y 1 + hn 1 =
        if b then (reflectAt b y + en n) 1 else -((reflectAt b y + en n) 1) := by
      rw [← PiLp.add_apply, ← hwr, refl_one]
    have h2 := hw'.2.1
    cases b
    · simp only [Bool.false_eq_true, if_false] at h1 hσ0R hσ0R0
      have hs : y 1 + hn 1 ≤ -S := by rw [h1]; linarith
      have hx := x0.left (y 1 + hn 1) (by linarith)
      have hx' := x0.left σ0 (by linarith)
      have hy1 := a.left (y 1 + hn 1) (by linarith)
      have hy1' := a.left σ0 (by linarith)
      have hz1 := c.left (y 1 + hn 1) (by linarith)
      have hz1' := c.left σ0 (by linarith)
      exact ⟨hx'.2.trans hx.2.symm, hy1'.2.trans hy1.2.symm, hy1'.1.trans hy1.1.symm,
        hz1'.2.trans hz1.2.symm, hz1'.1.trans hz1.1.symm⟩
    · simp only [if_true] at h1 hσ0R hσ0R0
      have hs : S ≤ y 1 + hn 1 := by rw [h1]; exact h2
      have hx := x0.right (y 1 + hn 1) (by linarith)
      have hx' := x0.right σ0 (by linarith)
      have hy1 := a.right (y 1 + hn 1) (by linarith)
      have hy1' := a.right σ0 (by linarith)
      have hz1 := c.right (y 1 + hn 1) (by linarith)
      have hz1' := c.right σ0 (by linarith)
      exact ⟨hx'.2.trans hx.2.symm, hy1'.2.trans hy1.2.symm, hy1'.1.trans hy1.1.symm,
        hz1'.2.trans hz1.2.symm, hz1'.1.trans hz1.1.symm⟩
  have hsmall := hest c hc hcS' hcd hn hn0 hpt hJ v0 v1 v
    (fun y hy => by
      have hw0 : (reflectAt b y + en n) 0 = y 0 := by
        rw [PiLp.add_apply, refl_zero, en0, add_zero]
      have key : ∀ (u : FloerCylinderMap T p q), u.logAt b (A b) (reflectAt b y + en n) =
          (A b).log (y 0 : FloerTime) (u.outward true (y + hn)) := by
        intro u
        show (A b).log ((reflectAt b y + en n) 0 : FloerTime)
          (u.outward b (reflectAt b y + en n)) = _
        rw [hw0, hout u y]
      rw [hv0, hv1, hv]
      exact ⟨key x0.map, key a.map, key c.map⟩)
    cv0 cv1 cv s0 s1 n0 n1 sd nd
    (fun y hy => by
      have hy' : y ∈ ball zt r :=
        closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hy)
      have hw := hφ n _ y hy'
      have hw' := hwin n r (by linarith) _ hw
      have hw0 : (reflectAt b y + en n) 0 = y 0 := by
        rw [PiLp.add_apply, refl_zero, en0, add_zero]
      rw [hK3def]
      refine ⟨hzr r (by linarith) y hy', rfl, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, hv0]
        exact (hlog _ hw'.2.1).1.trans (by linarith)
      · rw [mem_closedBall_zero_iff, hv1]
        exact (hlog _ hw'.2.1).2.trans (by linarith))
    (fun y hy => by
      have hw := hφ n _ y hy
      have hw' := hwin n r (by linarith) _ hw
      have hw0 : (reflectAt b y + en n) 0 = y 0 := by
        rw [PiLp.add_apply, refl_zero, en0, add_zero]
      have hsm : ‖v0 y‖ ≤ ρ := by
        rw [hv0]
        exact (hlog _ hw'.2.1).1.trans (by linarith)
      have hy0 : y 0 ∈ Icc (τ-r) (τ+r) := by rw [← hw0]; exact hw'.1
      have hc4 := hchart _ hy0 _ hsm
      exact ⟨hc4.1, hc4.2.1, hc4.2.2.2⟩)
    g0c (g0cont.mono h42)
    (fun i => sob_restrict isOpen_ball isOpen_ball h42 (g0S i))
    ξ' η0 η1
    (fun y hy => by
      have hm : y + hn ∈ ball (zt + hn) (r/4) := by
        rw [mem_ball] at hy ⊢
        rwa [dist_add_right]
      have h := (hξ'F _ hm).trans (hFx _)
      have h0 : (y + hn) 0 = y 0 := by rw [PiLp.add_apply, hn0, add_zero]
      rw [add_neg_cancel_right, h0] at h
      exact h)
    C C1 hwc hwa
  -- back to the window on the end
  have eG : ∀ i, (fun y => Dlog (A b) (y 0) (x0.map.outward true (y + hn))
        ((η0 (y + hn) - η1 (y + hn)) (planeDir dd)) i) =
      fun y => x0.includeData.1.raw.tubeExpr b (A b)
        (fun u => (η0 u - η1 u) (planeDir dd)) (reflectAt b y + en n) i := by
    intro i
    funext y
    have hwr : reflectAt b (reflectAt b y + en n) = y + hn := by rw [hhdef, hhn]
    have hw0 : (reflectAt b y + en n) 0 = y 0 := by
      rw [PiLp.add_apply, refl_zero, en0, add_zero]
    have hwo := hout x0.map y
    show _ = mfderiv T.I 𝓘(ℝ, Fin (A b).n → ℝ)
      ((A b).log ((reflectAt b y + en n) 0 : FloerTime))
      (x0.map.outward b (reflectAt b y + en n))
      ((fun u => (η0 u - η1 u) (planeDir dd)) (reflectAt b (reflectAt b y + en n))) i
    rw [hw0, hwo, hwr]
    rfl
  have hfin : ∀ i, IsChartSobolev (ball (c0 + en n) (r/8)) (k-1) 2 (fun y =>
        x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i) ∧
      chartSobolevENorm (ball (c0 + en n) (r/8)) (k-1) 2 (fun y =>
        x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i) ≤
      chartSobolevENorm (ball zt (r/8)) (k-1) 2 (fun y =>
        Dlog (A b) (y 0) (x0.map.outward true (y + hn))
          ((η0 (y + hn) - η1 (y + hn)) (planeDir dd)) i) := by
    intro i
    have h1 := hsmall.1 i
    rw [eG i, hzt] at h1
    have h2 := win_bwd b c0 (en n) (r/8) (f := fun z => x0.includeData.1.raw.tubeExpr b (A b)
      (fun u => (η0 u - η1 u) (planeDir dd)) z i) h1
    beta_reduce at h2
    rw [← hzt] at h2
    rw [eG i]
    exact h2
  refine ⟨fun i => (hfin i).1, ?_⟩
  refine (Finset.sum_le_sum fun i _ => (hfin i).2).trans
    (hsmall.2.trans (mul_le_mul_left' ?_ _))
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := (hg0S (r/4) (by linarith) i).2
  refine le_trans (le_of_eq ?_) h1
  refine (enorm_congr_ae isOpen_ball (f := fun y => g0r y i) (g := fun y => g0c y i)
    (ae_restrict_of_ae_restrict_of_subset h42 (g0ae i))
    (sob_restrict isOpen_ball isOpen_ball h42 (hg0S (r/2) (by linarith) i).1))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
