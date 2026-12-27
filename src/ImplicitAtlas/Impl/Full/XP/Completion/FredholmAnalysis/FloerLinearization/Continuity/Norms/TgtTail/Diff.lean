import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Ball

/-!
The difference of the transported tails: the identity through the reference tail, the estimate on
balls near the cut and the uniform estimate on the windows far out.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff Topology ENNReal

/-- The signed axial coordinate of the end `sgn`. -/
def sig (sgn : Bool) (y : PlaneCoord) : ℝ := if sgn then y 1 else -(y 1)

theorem sig_refl (sgn : Bool) (y : PlaneCoord) : reflectAt sgn y 1 = sig sgn y := refl_one sgn y

theorem sig_smooth (sgn : Bool) : ContDiff ℝ ∞ (sig sgn) := by
  have h : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  cases sgn
  · exact h.neg
  · exact h

section Q

variable {T : FloerTarget} {o : FloerEnd T} (A : FloerTube o) (Pm : FloerRealTransport T)

/-- The difference of the multipliers applied to the reference tail. -/
def qd (J1 Ja J0 : ℝ → AlmostComplexStructure T.I T.M) (s : PlaneCoord → ℝ)
    (v0 va vc g : PlaneCoord → Fin A.n → ℝ) (y : PlaneCoord) : Fin A.n → ℝ :=
  (PhiM A Pm (y 0, Fd A J1 Ja J0 s v0 vc y) - PhiM A Pm (y 0, Fd A Ja Ja J0 s v0 va y)) (g y)

end Q

theorem tail_identity {T : FloerTarget} {p q : FloerEnd T} {o : FloerEnd T} (A : FloerTube o)
    (Pm : FloerRealTransport T) (P0 Pa Pb : FloerCylinderPath T p q)
    (u0 ua ub : PlaneCoord → T.M) (s : PlaneCoord → ℝ) (v0 va vb : PlaneCoord → Fin A.n → ℝ)
    (y y' : PlaneCoord) (hy : y' 0 = y 0) (t : ℝ)
    (hJ0 : P0.J (s y') = P0.J t) (hJa : Pa.J (s y') = Pa.J t) (hJb : Pb.J (s y') = Pb.J t)
    (h0 : u0 y ∈ A.image (y 0 : FloerTime)) (ha : ua y ∈ A.image (y 0 : FloerTime))
    (hb : ub y ∈ A.image (y 0 : FloerTime))
    (e0 : v0 y' = A.log (y 0 : FloerTime) (u0 y)) (ea : va y' = A.log (y 0 : FloerTime) (ua y))
    (eb : vb y' = A.log (y 0 : FloerTime) (ub y)) (e : T.E) (g : PlaneCoord → Fin A.n → ℝ)
    (hg : g y' = Dlog A (y 0) (u0 y) e) :
    Dlog A (y 0) (ub y) (Pm.complexMap (P0.J t) (Pb.J t) (u0 y) (ub y) e) -
        Dlog A (y 0) (ua y) (Pm.complexMap (P0.J t) (Pa.J t) (u0 y) (ua y) e) =
      qd A Pm Pb.J Pa.J P0.J s v0 va vb g y' := by
  have hd0 := A.exp_log _ _ h0
  have hda := A.exp_log _ _ ha
  have hdb := A.exp_log _ _ hb
  have x0e : Ex A (y 0) (v0 y') = u0 y := by rw [e0]; exact hd0.2
  have xae : Ex A (y 0) (va y') = ua y := by rw [ea]; exact hda.2
  have xbe : Ex A (y 0) (vb y') = ub y := by rw [eb]; exact hdb.2
  have m0 : v0 y' ∈ A.dom (y 0 : FloerTime) := by rw [e0]; exact hd0.1
  have ma : va y' ∈ A.dom (y 0 : FloerTime) := by rw [ea]; exact hda.1
  have mb : vb y' ∈ A.dom (y 0 : FloerTime) := by rw [eb]; exact hdb.1
  have he : Dexp A (y 0) (v0 y') (g y') = e := by
    have h := Dexp_Dlog A (y 0) h0 e
    rw [← e0, ← hg] at h
    exact h
  have key : ∀ (Pc : FloerCylinderPath T p q) (uc : PlaneCoord → T.M)
      (vc : PlaneCoord → Fin A.n → ℝ), vc y' ∈ A.dom (y 0 : FloerTime) →
      Ex A (y 0) (vc y') = uc y → Pc.J (s y') = Pc.J t →
      Dlog A (y 0) (uc y) (Pm.complexMap (P0.J t) (Pc.J t) (u0 y) (uc y) e) =
        PhiM A Pm (y 0, Fd A Pc.J Pa.J P0.J s v0 vc y') (g y') := by
    intro Pc uc vc hm hx hJc
    have h := PhiM_apply A Pm (P0.J (s y')) (Pc.J (s y')) (y 0) (s y') m0 hm
      (entries (Kj A (Pc.J (s y')) (y 0) (vc y')) - entries (Kj A (Pa.J (s y')) (y 0) (vc y')))
      (entries (Kj A (Pa.J (s y')) (y 0) (vc y'))) (sub_add_cancel _ _) (g y')
    rw [hx, x0e, he, hJ0, hJc] at h
    refine h.trans ?_
    unfold Fd
    rw [hy, hJ0, hJc]
  have hb' := key Pb ub vb mb xbe hJb
  have ha' := key Pa ua va ma xae hJa
  rw [hb', ha']
  unfold qd
  rw [hy]
  rfl

theorem tube_transport {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (b : FloerStage T p q k δ R)
    (hb : b.includeData ∈ U) (sgn : Bool) (B : FloerTube (floerOrbitAt p q sgn))
    (η : FloerForms x0.includeData.1.raw) (d : Fin 2) (y : PlaneCoord) :
    b.includeData.1.raw.tubeExpr sgn B
        (fun z => floerTransportForm (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η z
          (planeDir d)) y =
      Dlog B (y 0) (b.map.outward sgn y)
        (g.transport.complexMap (x0.path.J (sig sgn y)) (b.path.J (sig sgn y))
          (x0.map.outward sgn y) (b.map.outward sgn y)
          (η (reflectAt sgn y) (planeDir d))) := by
  have h : (show T.E from g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩ (reflectAt sgn y)
        (η (reflectAt sgn y) (planeDir d))) =
      g.transport.complexMap (x0.path.J (reflectAt sgn y 1)) (b.path.J (reflectAt sgn y 1))
        (x0.map.outward true (reflectAt sgn y)) (b.map.outward true (reflectAt sgn y))
        (η (reflectAt sgn y) (planeDir d)) :=
    g.tgtTransport_eq ⟨b.includeData, hb⟩ (reflectAt sgn y) (η (reflectAt sgn y) (planeDir d))
  rw [sig_refl, outward_refl, outward_refl] at h
  show Dlog B (y 0) (b.map.outward sgn y)
      (show T.E from g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩ (reflectAt sgn y)
        (η (reflectAt sgn y) (planeDir d))) = _
  rw [h]

/-- Far out the almost complex structures of a stage do not depend on the axial coordinate. -/
theorem J_far {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (X : FloerStage T p q k δ R) (sgn : Bool) {y z : PlaneCoord} (hy : (R : ℝ) ≤ y 1)
    (hz : (R : ℝ) ≤ z 1) : X.path.J (sig sgn y) = X.path.J (sig sgn z) := by
  cases sgn
  · have h : ∀ w : PlaneCoord, (R : ℝ) ≤ w 1 → X.path.J (sig false w) = X.path.minus :=
      fun w hw => (X.left _ (show -(w 1) ≤ -(R : ℝ) by linarith)).2
    rw [h y hy, h z hz]
  · have h : ∀ w : PlaneCoord, (R : ℝ) ≤ w 1 → X.path.J (sig true w) = X.path.plus :=
      fun w hw => (X.right _ (show (R : ℝ) ≤ w 1 from hw)).2
    rw [h y hy, h z hz]

theorem le_sq_add_one (x : ℝ≥0∞) : x ≤ x ^ 2 + 1 := by
  rcases le_total x 1 with h | h
  · exact h.trans le_add_self
  · exact (le_self_pow h two_ne_zero).trans le_self_add

theorem window_bound {m n : ℕ} {c δ : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet m c f G)
    (hfin : floerTailJetPow m δ c G < ⊤) (i : Fin n) {a b d e h : ℝ} (ha : -1 ≤ a) (hb : b ≤ 2)
    (hch : c ≤ h + d) :
    IsChartSobolev (Tube.box a b d e) m 2 (fun y => f (y + Tube.pt 0 h) i) ∧
      chartSobolevENorm (Tube.box a b d e) m 2 (fun y => f (y + Tube.pt 0 h) i) ^ 2 ≤
        3 * floerTailJetPow m δ c G := by
  have hrow : ∑ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod c, Tube.wsq δ (G i ab) y ≤
      floerTailJetPow m δ c G :=
    Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod c, Tube.wsq δ (G j ab) y) (fun _ _ => zero_le _) (Finset.mem_univ i)
  have hf : ∀ ab ∈ chartMultiIndices m, ∫⁻ y in endPeriod c, Tube.wsq δ (G i ab) y < ⊤ :=
    fun ab hab => lt_of_le_of_lt (Finset.single_le_sum
      (f := fun ab => ∫⁻ y in endPeriod c, Tube.wsq δ (G i ab) y) (fun _ _ => zero_le _) hab)
      (lt_of_le_of_lt hrow hfin)
  obtain ⟨h1, h2⟩ := window_jet (m := m) (c := c) hδ (f := fun y => f y i) (G := G i) (hG i) hf
    (e := e) ha hb hch
  refine ⟨h1, h2.trans ?_⟩
  refine le_trans (Finset.sum_le_sum (g := fun ab =>
    3 * ∫⁻ y in endPeriod c, Tube.wsq δ (G i ab) y) fun ab hab => ?_) ?_
  · have h3 : ENNReal.ofReal (Real.exp (-(2 * δ * (h + d)))) ≤ 1 := by
      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
      have : 0 ≤ h + d := hc.trans hch
      positivity
    refine (mul_le_mul_right' h3 _).trans ?_
    rw [one_mul]
    refine (Tube.box_le_band (hG i ab hab).2.1 _ _).trans ?_
    exact mul_le_mul_left' (lintegral_mono_set
      (show Tube.band (h + d) (h + e) ⊆ endPeriod c from
        fun y hy => ⟨hy.1, hy.2.1, hch.trans hy.2.2.1⟩)) _
  · rw [← Finset.mul_sum]
    exact mul_le_mul_left' hrow _

section Ball

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}

theorem diff_ball (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound)
    (x0 : FloerStage T p q k δ R₀) (a : FloerStage T p q k δ R) (sgn : Bool)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ) (Pm : FloerRealTransport T)
    (hd : ∀ y, (x0.map.outward sgn y, a.map.outward sgn y) ∈ Pm.diagNbhd)
    (z : PlaneCoord) {r rc : ℝ} (hr : 0 < r) (hrc : r ≤ rc) (xz xa : T.M)
    (h0 : ∀ y ∈ closedBall z r, x0.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) ∧
      x0.map.outward sgn y ∈ (extChartAt T.I xz).source)
    (ha : ∀ y ∈ closedBall z r, a.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) ∧
      a.map.outward sgn y ∈ (extChartAt T.I xa).source)
    (hcore : ∀ ε' > 0, ∃ S : Set (FloerPair T p q), FloerBasic k δ (fun b => {A b}) cut S ∧
      (∀ P, (P, a.map) ∈ S) ∧ ∀ w ∈ S,
        (∀ y ∈ ball z rc, w.2.outward sgn y ∈ (A sgn).image (y 0 : FloerTime)) ∧
          ∀ l, chartSobolevENorm (ball z rc) k 2 (fun y => w.2.logAt sgn (A sgn) y l -
            a.map.logAt sgn (A sgn) y l) ≤ ENNReal.ofReal ε')
    (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ O, Topo.PairOpen k δ (fun b => {A b}) cut O ∧ a.view ∈ O ∧
      ∀ b : FloerStage T p q k δ R, b.view ∈ O →
        (∀ y ∈ ball z (r/8), b.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime)) ∧
        ∀ g : PlaneCoord → Fin (A sgn).n → ℝ,
          (∀ i, IsChartSobolev (ball z (r/4)) (k-1) 2 (fun y => g y i)) →
          (∀ j, IsChartSobolev (ball z (r/8)) (k-1) 2 (fun y =>
            qd (A sgn) Pm b.path.J a.path.J x0.path.J (sig sgn) (x0.map.logAt sgn (A sgn))
              (a.map.logAt sgn (A sgn)) (b.map.logAt sgn (A sgn)) g y j)) ∧
          (∑ j, chartSobolevENorm (ball z (r/8)) (k-1) 2 (fun y =>
            qd (A sgn) Pm b.path.J a.path.J x0.path.J (sig sgn) (x0.map.logAt sgn (A sgn))
              (a.map.logAt sgn (A sgn)) (b.map.logAt sgn (A sgn)) g y j)) ≤
            ENNReal.ofReal ε₁ * ∑ i, chartSobolevENorm (ball z (r/4)) (k-1) 2 (fun y => g y i) := by
  have hk6 : 6 ≤ k := a.small.1
  have hk : 4 ≤ k := by omega
  have hm : 4 ≤ k - 1 := by omega
  have hrel : ∀ s t : ℝ, 0 < s → s < t → IsChartRelCompact (ball z s) (ball z t) := by
    intro s t _ hst
    have h1 : closure (ball z s) ⊆ closedBall z s := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball hst)⟩
  have hsub2 : closedBall z (r/2) ⊆ closedBall z r := closedBall_subset_closedBall (by linarith)
  have c0 : ContinuousOn (x0.map.logAt sgn (A sgn)) (closedBall z r) :=
    logAt_contOn x0.map sgn (A sgn) fun y hy => (h0 y hy).1
  have ca : ContinuousOn (a.map.logAt sgn (A sgn)) (closedBall z r) :=
    logAt_contOn a.map sgn (A sgn) fun y hy => (ha y hy).1
  have S0 := log_sob hc x0.map hk x0.weighted.1 x0.path x0.small sgn (A sgn) z hr xz h0
  have Sa := log_sob hc a.map hk a.weighted.1 a.path a.small sgn (A sgn) z hr xa ha
  have Ss : IsChartSobolev (ball z (r/2)) (k-1) 2 (sig sgn) :=
    sob_smooth isOpen_ball isBounded_ball (sig_smooth sgn)
  obtain ⟨φ, hφ⟩ : ∃ φ : PlaneCoord → ℝ × ℝ × (Fin (A sgn).n → ℝ) × (Fin (A sgn).n → ℝ),
      ∀ y, φ y = (y 0, sig sgn y, x0.map.logAt sgn (A sgn) y, a.map.logAt sgn (A sgn) y) :=
    ⟨_, fun _ => rfl⟩
  have hφc : ContinuousOn φ (closedBall z (r/2)) := by
    have e : φ = fun y => (y 0, sig sgn y, x0.map.logAt sgn (A sgn) y,
        a.map.logAt sgn (A sgn) y) := funext hφ
    rw [e]
    exact Tube.cont0.continuousOn.prod ((sig_smooth sgn).continuous.continuousOn.prod
      ((c0.mono hsub2).prod (ca.mono hsub2)))
  obtain ⟨I1, hI1⟩ : ∃ I : Set (ℝ × ℝ × (Fin (A sgn).n → ℝ) × (Fin (A sgn).n → ℝ)),
      I = φ '' closedBall z (r/2) := ⟨_, rfl⟩
  have hI1c : IsCompact I1 := hI1 ▸ (isCompact_closedBall _ _).image_of_continuousOn hφc
  have hOm : IsOpen (Om (A sgn) Pm) :=
    (isOpen_domPair (A sgn) Pm).preimage (continuous_fst.prod_mk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prod_mk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hI1O : I1 ⊆ Om (A sgn) Pm := by
    rw [hI1]
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (A sgn).exp_log _ _ (h0 y (hsub2 hy)).1
    have h2 := (A sgn).exp_log _ _ (ha y (hsub2 hy)).1
    rw [hφ]
    refine ⟨h1.1, h2.1, ?_⟩
    show ((A sgn).exp _ ((A sgn).log _ (x0.map.outward sgn y)),
      (A sgn).exp _ ((A sgn).log _ (a.map.outward sgn y))) ∈ Pm.diagNbhd
    rw [h1.2, h2.2]
    exact hd y
  obtain ⟨δI, hδI, hsubI⟩ := hI1c.exists_cthickening_subset_open hOm hI1O
  obtain ⟨Rb, hRb⟩ : ∃ Rb : ℝ≥0∞, Rb = chartSobolevENorm (ball z (r/2)) (k-1) 2 (sig sgn) +
      (∑ i, chartSobolevENorm (ball z (r/2)) (k-1) 2 (fun y => x0.map.logAt sgn (A sgn) y i)) +
      ∑ i, chartSobolevENorm (ball z (r/2)) (k-1) 2 (fun y => a.map.logAt sgn (A sgn) y i) :=
    ⟨_, rfl⟩
  have hRbt : Rb ≠ ⊤ := by
    rw [hRb]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨enorm_ne_top Ss, ?_⟩, ?_⟩
    · exact (ENNReal.sum_lt_top.2 fun i _ =>
        (enorm_ne_top (sob_order (Nat.sub_le k 1) (S0 i))).lt_top).ne
    · exact (ENNReal.sum_lt_top.2 fun i _ =>
        (enorm_ne_top (sob_order (Nat.sub_le k 1) (Sa i))).lt_top).ne
  obtain ⟨η, hη, O1, hO1, haO1, hP⟩ := piece (A sgn) Pm hl hc k δ (fun b => {A b}) cut a.view
    x0.path hm (U2 := ball z (r/2)) (U := ball z (r/4)) (V := ball z (r/8)) isOpen_ball
    isOpen_ball isOpen_ball (hrel _ _ (by linarith) (by linarith))
    (hrel _ _ (by linarith) (by linarith)) isBounded_ball (cthickening δI I1) hI1c.cthickening
    hsubI Rb hRbt ε₁ hε₁
  obtain ⟨C, hC, hemb⟩ := Topo.embed (k := k) (U := ball z r) (V := ball z (r/2)) isOpen_ball
    isOpen_ball (hrel _ _ (by linarith) (by linarith)) hk
  obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = min (η / (((A sgn).n : ℝ) + 1)) (δI / (C + 1)) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := hε' ▸ lt_min (by positivity) (by positivity)
  obtain ⟨S, hS, haS, hSp⟩ := hcore ε' hε'0
  refine ⟨O1 ∩ S, @IsOpen.inter _ (TopologicalSpace.generateFrom
    {s | FloerBasic k δ (fun b => {A b}) cut s}) _ _ hO1 (Topo.pairOpen_basic hS),
    ⟨haO1, haS _⟩, fun b hb => ?_⟩
  obtain ⟨hbim, hbn⟩ := hSp b.view hb.2
  change ∀ y ∈ ball z rc, b.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) at hbim
  change ∀ l, chartSobolevENorm (ball z rc) k 2 (fun y => b.map.logAt sgn (A sgn) y l -
    a.map.logAt sgn (A sgn) y l) ≤ ENNReal.ofReal ε' at hbn
  have hrrc : ball z r ⊆ ball z rc := ball_subset_ball hrc
  have h2r : ball z (r/2) ⊆ ball z r := ball_subset_ball (by linarith)
  have cb : ContinuousOn (b.map.logAt sgn (A sgn)) (ball z r) :=
    logAt_contOn b.map sgn (A sgn) fun y hy => hbim y (hrrc hy)
  have cdiff : ∀ l, ContinuousOn (fun y => b.map.logAt sgn (A sgn) y l -
      a.map.logAt sgn (A sgn) y l) (ball z r) := fun l =>
    ((continuous_apply l).comp_continuousOn cb).sub
      ((continuous_apply l).comp_continuousOn (ca.mono ball_subset_closedBall))
  have hn1 : ∀ l, chartSobolevENorm (ball z r) k 2 (fun y => b.map.logAt sgn (A sgn) y l -
      a.map.logAt sgn (A sgn) y l) ≤ ENNReal.ofReal ε' := fun l =>
    (enorm_mono_set (U := ball z rc) (V := ball z r) isOpen_ball isOpen_ball hrrc _).trans (hbn l)
  have hC0 : ∀ y ∈ ball z (r/2), ∀ l, |b.map.logAt sgn (A sgn) y l -
      a.map.logAt sgn (A sgn) y l| ≤ C * ε' := fun y hy l =>
    hemb _ (cdiff l) ε' hε'0.le (hn1 l) y hy
  have hn2 : ∀ l, chartSobolevENorm (ball z (r/2)) (k-1) 2 (fun y =>
      b.map.logAt sgn (A sgn) y l - a.map.logAt sgn (A sgn) y l) ≤ ENNReal.ofReal ε' := fun l =>
    (enorm_mono_order (Nat.sub_le k 1) _).trans
      ((enorm_mono_set (U := ball z r) (V := ball z (r/2)) isOpen_ball isOpen_ball h2r _).trans
        (hn1 l))
  have hsum : (∑ l, chartSobolevENorm (ball z (r/2)) (k-1) 2 (fun y =>
      b.map.logAt sgn (A sgn) y l - a.map.logAt sgn (A sgn) y l)) ≤ ENNReal.ofReal η := by
    refine (Finset.sum_le_sum fun l _ => hn2 l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ε' ≤ η / (((A sgn).n : ℝ) + 1) := hε' ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hε'0.le]
  have hCe : C * ε' ≤ δI := by
    have h1 : ε' ≤ δI / (C + 1) := hε' ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hε'0.le]
  refine ⟨fun y hy => hbim y (ball_subset_ball (by linarith) hy), fun g hg => ?_⟩
  have hmem : ∀ y ∈ ball z (r/2), φ y ∈ I1 := fun y hy =>
    hI1 ▸ ⟨y, ball_subset_closedBall hy, rfl⟩
  refine hP b.view hb.1 (sig sgn) (x0.map.logAt sgn (A sgn)) (a.map.logAt sgn (A sgn))
    (b.map.logAt sgn (A sgn)) (sig_smooth sgn).continuous.continuousOn
    (c0.mono (ball_subset_closedBall.trans hsub2)) (ca.mono (ball_subset_closedBall.trans hsub2))
    (cb.mono h2r) (fun y hy => ?_) (fun y hy => ?_) Ss
    (fun i => sob_order (Nat.sub_le k 1) (S0 i)) (fun i => sob_order (Nat.sub_le k 1) (Sa i))
    (fun i => sob_of_enorm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hn2 i)))
    (hRb ▸ le_self_add.trans le_self_add) (hRb ▸ le_add_self.trans le_self_add)
    (hRb ▸ le_add_self) hsum g hg
  · exact self_subset_cthickening _ (hφ y ▸ hmem y hy)
  · refine mem_cthickening_of_dist_le _ (φ y) δI I1 (hmem y hy) ?_
    rw [hφ, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self]
    refine max_le hδI.le (max_le hδI.le (max_le hδI.le ?_))
    rw [dist_pi_le_iff hδI.le]
    intro l
    rw [Real.dist_eq]
    exact (hC0 y hy l).trans hCe

end Ball

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
