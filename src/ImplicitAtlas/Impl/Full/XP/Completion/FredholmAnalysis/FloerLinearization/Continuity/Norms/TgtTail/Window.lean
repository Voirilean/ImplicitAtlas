import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Piece
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic

/-!
Plane-geometry and Sobolev helpers for the covering of the weighted end.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff Topology ENNReal

theorem pt_norm (y : PlaneCoord) : ‖y‖ ≤ |y 0| + |y 1| := by
  have e : y = Tube.pt (y 0) (y 1) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [e, Tube.pt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  simp [planeDir]

theorem isCompact_rect (a b c d : ℝ) :
    IsCompact {y : PlaneCoord | a ≤ y 0 ∧ y 0 ≤ b ∧ c ≤ y 1 ∧ y 1 ≤ d} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const Tube.cont0).inter
      ((isClosed_le Tube.cont0 continuous_const).inter
        ((isClosed_le continuous_const Tube.cont1).inter (isClosed_le Tube.cont1 continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : PlaneCoord))
      (r := (|a| + |b|) + (|c| + |d|))).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |y 0| ≤ |a| + |b| := abs_le.2
      ⟨by linarith [hy.1, neg_abs_le a, abs_nonneg b],
        by linarith [hy.2.1, le_abs_self b, abs_nonneg a]⟩
    have h1 : |y 1| ≤ |c| + |d| := abs_le.2
      ⟨by linarith [hy.2.2.1, neg_abs_le c, abs_nonneg d],
        by linarith [hy.2.2.2, le_abs_self d, abs_nonneg c]⟩
    exact (pt_norm y).trans (add_le_add h0 h1)

theorem refl_iso (sgn : Bool) : ∃ E : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord, ∀ y, reflectAt sgn y = E y := by
  cases sgn
  · refine ⟨Tube.refl1, fun y => ?_⟩
    ext i
    fin_cases i
    · show reflectAt false y 0 = Tube.refl1 y 0
      rw [Tube.refl1_zero]; simp [reflectAt, planeDir]
    · show reflectAt false y 1 = Tube.refl1 y 1
      rw [Tube.refl1_one]; simp [reflectAt, planeDir]; ring
  · exact ⟨LinearIsometryEquiv.refl ℝ PlaneCoord, fun y => by simp [reflectAt]⟩

theorem refl_zero (sgn : Bool) (y : PlaneCoord) : reflectAt sgn y 0 = y 0 := by
  cases sgn <;> simp [reflectAt, planeDir]

theorem refl_one (sgn : Bool) (y : PlaneCoord) :
    reflectAt sgn y 1 = if sgn then y 1 else -(y 1) := by
  cases sgn
  · simp [reflectAt, planeDir]; ring
  · simp [reflectAt]

theorem refl_sob (sgn : Bool) {V W : Set PlaneCoord} (hV : IsOpen V) (hW : IsOpen W)
    (h : ∀ y ∈ W, reflectAt sgn y ∈ V) {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev V k 2 f) :
    IsChartSobolev W k 2 (fun y => f (reflectAt sgn y)) ∧
      chartSobolevENorm W k 2 (fun y => f (reflectAt sgn y)) ≤ chartSobolevENorm V k 2 f := by
  cases sgn
  · have e : ∀ y, reflectAt false y = Tube.refl1 y := by
      intro y
      ext i
      fin_cases i
      · show reflectAt false y 0 = Tube.refl1 y 0
        rw [Tube.refl1_zero]; simp [reflectAt, planeDir]
      · show reflectAt false y 1 = Tube.refl1 y 1
        rw [Tube.refl1_one]; simp [reflectAt, planeDir]; ring
    have hsub : W ⊆ Tube.refl1 ⁻¹' V := fun y hy => by
      have := h y hy
      rwa [e] at this
    have hopen : IsOpen (Tube.refl1 ⁻¹' V) := hV.preimage Tube.refl1.continuous
    simp only [e]
    exact ⟨sob_restrict hW hopen hsub (Tube.sobolev_refl hV hf),
      (enorm_mono_set hW hopen hsub _).trans (Topo.enorm_refl_le hV f)⟩
  · have e : ∀ y, reflectAt true y = y := fun y => by simp [reflectAt]
    have hsub : W ⊆ V := fun y hy => by
      have := h y hy
      rwa [e] at this
    simp only [e]
    exact ⟨sob_restrict hW hV hsub hf, enorm_mono_set hW hV hsub _⟩

/-- Sobolev data of a translated weighted end function on a box. -/
theorem window_jet {m : ℕ} {c δ : ℝ} (hδ : 0 ≤ δ) {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti (endStrip c) ab f (G ab) ∧
      Function.Periodic (G ab) (planeDir 0) ∧
      AEStronglyMeasurable (G ab) (volume.restrict (endStrip c)))
    (hfin : ∀ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod c, Tube.wsq δ (G ab) y < ⊤)
    {a b d e h : ℝ} (ha : -1 ≤ a) (hb : b ≤ 2) (hch : c ≤ h + d) :
    IsChartSobolev (Tube.box a b d e) m 2 (fun y => f (y + Tube.pt 0 h)) ∧
      chartSobolevENorm (Tube.box a b d e) m 2 (fun y => f (y + Tube.pt 0 h)) ^ 2 ≤
        ∑ ab ∈ chartMultiIndices m, ENNReal.ofReal (Real.exp (-(2 * δ * (h + d)))) *
          ∫⁻ y in Tube.box (-1) 2 (h + d) (h + e), Tube.wsq δ (G ab) y := by
  have hbox : IsOpen (Tube.box a b d e) := Tube.isOpen_box _ _ _ _
  have hsub : Tube.box a b d e ⊆ (fun y => y + Tube.pt 0 h) ⁻¹' endStrip c := by
    intro y hy
    show c < (y + Tube.pt 0 h) 1
    rw [Tube.add_pt_one]
    have := hy.2.1
    linarith
  have hw := jet_shift (Seminorm.isOpen_endStrip' c) hbox hsub (p := f) (J := G)
    (fun ab hab => (hG ab hab).1)
  have hint : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in Tube.box a b d e, ENNReal.ofReal ((G ab (y + Tube.pt 0 h)) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (h + d)))) *
          ∫⁻ y in Tube.box (-1) 2 (h + d) (h + e), Tube.wsq δ (G ab) y := by
    intro ab _
    rw [lintegral_shift (Tube.pt 0 h) (shift_box a b d e h)
      (fun y => ENNReal.ofReal ((G ab y) ^ 2)), add_comm d h, add_comm e h]
    refine le_trans (Tube.sq_le_wsq hδ (s := h + d) (S := Tube.box a b (h + d) (h + e))
      (Tube.isOpen_box _ _ _ _).measurableSet (fun y hy => hy.2.1.le) (G ab)) ?_
    refine mul_le_mul_left' (lintegral_mono_set fun y hy => ?_) _
    exact ⟨⟨lt_of_le_of_lt ha hy.1.1, lt_of_lt_of_le hy.1.2 hb⟩, hy.2⟩
  have hfinb : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in Tube.box (-1) 2 (h + d) (h + e), Tube.wsq δ (G ab) y < ⊤ := by
    intro ab hab
    refine lt_of_le_of_lt (Tube.box_le_band (hG ab hab).2.1 _ _)
      (ENNReal.mul_lt_top (by norm_num) (lt_of_le_of_lt (lintegral_mono_set ?_) (hfin ab hab)))
    exact fun y hy => ⟨hy.1, hy.2.1, hch.trans hy.2.2.1⟩
  have hjet : HasChartWeakJet (Tube.box a b d e) m 2 (fun y => f (y + Tube.pt 0 h))
      (fun ab y => G ab (y + Tube.pt 0 h)) := by
    intro ab hab
    refine ⟨hw ab hab, ?_⟩
    have hm : AEStronglyMeasurable (fun y => G ab (y + Tube.pt 0 h))
        (volume.restrict (Tube.box a b d e)) := by
      have hmp := (measurePreserving_add_right volume (Tube.pt 0 h)).restrict_preimage
        (Seminorm.isOpen_endStrip' c).measurableSet
      exact ((hG ab hab).2.2.comp_measurePreserving hmp).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    exact Tube.memL2_of_sq hm (lt_of_le_of_lt (hint ab hab)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfinb ab hab)))
  refine ⟨⟨_, hjet⟩, ?_⟩
  have h1 := ENNReal.rpow_le_rpow (Tube.enorm_le_jet hjet) (show (0:ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul] at h1
  norm_num [ENNReal.rpow_two] at h1
  refine h1.trans ?_
  rw [Tube.jetPow_eq]
  exact Finset.sum_le_sum hint

/-- Covering one period of the end by finitely many pieces and countably many windows. -/
theorem cover_bound {ι : Type*} (t : Finset ι) (V : ι → Set PlaneCoord) (W : ℕ → Set PlaneCoord)
    (c : ℝ) (hcov : ∀ y ∈ endPeriod c, c < y 1 → (∃ i ∈ t, y ∈ V i) ∨ ∃ n, y ∈ W n)
    (f : PlaneCoord → ℝ≥0∞) :
    ∫⁻ y in endPeriod c, f y ≤
      (∑ i ∈ t, ∫⁻ y in V i ∩ endStrip c, f y) + ∑' n, ∫⁻ y in W n, f y := by
  have h1 : (endPeriod c : Set PlaneCoord) ≤ᵐ[volume]
      ((⋃ i : t, V i ∩ endStrip c) ∪ ⋃ n, W n : Set PlaneCoord) := by
    filter_upwards [Seminorm.ae_ne_line c] with y hy
    intro h
    have hlt : c < y 1 := lt_of_le_of_ne h.2.2 (Ne.symm hy)
    rcases hcov y h hlt with ⟨i, hi, hv⟩ | ⟨n, hn⟩
    · exact Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, hv, hlt⟩)
    · exact Or.inr (mem_iUnion.2 ⟨n, hn⟩)
  refine (lintegral_mono' (Measure.restrict_mono_ae h1) le_rfl).trans ?_
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ (lintegral_iUnion_le _ _))
  refine (lintegral_iUnion_le _ _).trans_eq ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort t (fun i => ∫⁻ y in V i ∩ endStrip c, f y)

theorem logAt_contOn {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) {S : Set PlaneCoord}
    (h : ∀ y ∈ S, u.outward b y ∈ A.image (y 0 : FloerTime)) :
    ContinuousOn (u.logAt b A) S := by
  have h1 : ContinuousOn (fun y : PlaneCoord => (y 0, u.outward b y)) S :=
    (Tube.cont0.prod_mk (Tube.outward_cont u b)).continuousOn
  exact A.smoothLog.continuousOn.comp h1 (fun y hy => h y hy)

/-- Finite Sobolev norm of a tube logarithm on a ball. -/
theorem log_sob (hc : FloerUniformCompositionBound) {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) {k : ℕ} (hk : 4 ≤ k) (hl : u.localW k) {δ : ℝ}
    (P0 : FloerCylinderPath T p q) (hs : P0.admissible k δ) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (z : PlaneCoord) {r : ℝ} (hr : 0 < r) (x : T.M)
    (h : ∀ y ∈ closedBall z r, u.outward b y ∈ A.image (y 0 : FloerTime) ∧
      u.outward b y ∈ (extChartAt T.I x).source) :
    ∀ i, IsChartSobolev (ball z (r/2)) k 2 (fun y => u.logAt b A y i) := by
  intro i
  obtain ⟨e, -⟩ : ∃ e : T.E ≃L[ℝ] (Fin A.n → ℝ), True :=
    ⟨(show (Fin A.n → ℝ) ≃L[ℝ] T.E from A.frame 0).symm, trivial⟩
  set f : PlaneCoord → Fin A.n → ℝ := fun y => e (extChartAt T.I x (u.outward b y)) with hf
  have hfS : ∀ j, IsChartSobolev (ball z r) k 2 (fun y => f y j) :=
    Tube.coord_sobolev ⟨T, p, q, P0, u, k, δ, hs⟩ hl b x e z fun y hy => (h y hy).2
  have hfc : ContinuousOn f (closedBall z r) :=
    e.continuous.comp_continuousOn ((continuousOn_extChartAt (I := T.I) x).comp
      (Tube.outward_cont u b).continuousOn fun y hy => (h y hy).2)
  obtain ⟨W, hW⟩ : ∃ W : Set (ℝ × (Fin A.n → ℝ)),
      W = (fun w => (w.1, e.symm w.2)) ⁻¹' lS A x := ⟨_, rfl⟩
  have hlin : ContDiff ℝ ∞ fun w : ℝ × (Fin A.n → ℝ) => (w.1, e.symm w.2) :=
    contDiff_fst.prod (e.symm.contDiff.comp contDiff_snd)
  have hWo : IsOpen W := hW ▸ (isOpen_lS A x).preimage hlin.continuous
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × (Fin A.n → ℝ)),
      K = (fun y => (y 0, f y)) '' closedBall z r := ⟨_, rfl⟩
  have hKc : IsCompact K :=
    hK ▸ (isCompact_closedBall z r).image_of_continuousOn (Tube.cont0.continuousOn.prod hfc)
  have hback : ∀ y ∈ closedBall z r, (extChartAt T.I x).symm (e.symm (f y)) = u.outward b y := by
    intro y hy
    rw [hf]
    simp only [e.symm_apply_apply]
    exact (extChartAt T.I x).left_inv (h y hy).2
  have hKW : K ⊆ W := by
    rw [hK, hW]
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · show e.symm (f y) ∈ (extChartAt T.I x).target
      rw [hf]
      simp only [e.symm_apply_apply]
      exact (extChartAt T.I x).map_source (h y hy).2
    · show (extChartAt T.I x).symm (e.symm (f y)) ∈ A.image (y 0 : FloerTime)
      rw [hback y hy]
      exact (h y hy).1
  have hR : (∑ j, chartSobolevENorm (ball z r) k 2 (fun y => f y j)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun j _ => (enorm_ne_top (hfS j)).lt_top).ne
  have hrel : IsChartRelCompact (ball z (r/2)) (ball z r) := by
    have h1 : closure (ball z (r/2)) ⊆ closedBall z (r/2) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨C, -, hC⟩ := hc A.n k hk (ball z r) (ball z (r/2)) isOpen_ball isOpen_ball hrel K hKc
    _ hR
  have hΦ : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) => lx A x (w.1, e.symm w.2) i) W := by
    have h1 : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) => lx A x (w.1, e.symm w.2)) W :=
      (lx_smooth A x).comp hlin.contDiffOn (fun w hw => by rw [hW] at hw; exact hw)
    exact (contDiffOn_pi.1 h1) i
  obtain ⟨M, hM0, hM⟩ := deriv_bdd hWo hΦ hKc hKW k
  have hres := (hC W hWo hKW _ hΦ M hM0 hM f (hfc.mono ball_subset_closedBall)
    (fun y hy => hK ▸ ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl).1
  obtain ⟨G, hG⟩ := hres
  have hhalf : ball z (r/2) ⊆ ball z r := ball_subset_ball (by linarith)
  have heq : (fun y : PlaneCoord => lx A x (y 0, e.symm (f y)) i)
      =ᵐ[volume.restrict (ball z (r/2))] fun y => u.logAt b A y i := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hy' : y ∈ closedBall z r := ball_subset_closedBall (hhalf hy)
    unfold lx
    rw [hback y hy']
    rfl
  exact ⟨G, fun ab hab => ⟨Tube.word_congr_left heq _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
