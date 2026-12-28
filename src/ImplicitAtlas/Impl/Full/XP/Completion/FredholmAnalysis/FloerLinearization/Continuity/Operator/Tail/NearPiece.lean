import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Piece
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Dom
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Form
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp.Main

/-! The estimate of the tail of the difference on a compact window, uniformly for the data near
the reference. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Dlog refl_iso refl_zero refl_one refl_sob log_sob logAt_contOn outward_refl enorm_ne_top
    sob_of_enorm enorm_mono_set sob_restrict)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
  (tau nb basic_mem_nb transport_cond patch_cond isUnit_diag)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open scoped Manifold ContDiff Topology ENNReal

theorem refl_dist (b : Bool) (x y : PlaneCoord) :
    dist (reflectAt b x) (reflectAt b y) = dist x y := by
  obtain ⟨E, hE⟩ := refl_iso b
  rw [hE, hE, E.dist_map]

theorem refl_refl (b : Bool) (x : PlaneCoord) : reflectAt b (reflectAt b x) = x :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.reflectAt_reflectAt
    b x

theorem refl_mem_ball (b : Bool) {x z : PlaneCoord} {r : ℝ} (h : x ∈ ball (reflectAt b z) r) :
    reflectAt b x ∈ ball z r := by
  rw [mem_ball] at h ⊢
  rw [← refl_dist b, refl_refl]
  exact h

theorem refl_mem_ball' (b : Bool) {x z : PlaneCoord} {r : ℝ} (h : x ∈ ball z r) :
    reflectAt b x ∈ ball (reflectAt b z) r := by
  rw [mem_ball] at h ⊢
  rw [refl_dist b]
  exact h

theorem out_refl {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q) (b : Bool)
    (x : PlaneCoord) : u.outward true x = u.outward b (reflectAt b x) := by
  have h := outward_refl u b (reflectAt b x)
  rwa [refl_refl] at h

theorem log_refl {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (x : PlaneCoord) :
    u.logAt b A (reflectAt b x) = A.log (x 0 : FloerTime) (u.outward true x) := by
  unfold FloerCylinderMap.logAt
  rw [refl_zero, ← out_refl u b x]

/-- **The estimate on a compact window.** -/
theorem near_core {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    (ha : a.includeData ∈ U)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ) (hcut : 0 ≤ cut)
    (b : Bool) (dd : Fin 2) (z : PlaneCoord) (aa bx : T.M) {m' : ℕ}
    (M0 : ℝ × (Fin (A b).n → ℝ) → (Fin m' → ℝ) →L[ℝ] T.E)
    (ΩM : Set (ℝ × (Fin (A b).n → ℝ))) (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM)
    (r rc : ℝ) (hr : 0 < r) (hrc : r ≤ rc)
    (hcore : ∀ ε' > 0, ∃ S : Set (FloerPair T p q),
      FloerBasic k δ (fun b' => {A b'}) cut S ∧ (∀ P, (P, a.map) ∈ S) ∧
      ∀ w ∈ S, (∀ y ∈ ball z rc, w.2.outward b y ∈ (A b).image (y 0 : FloerTime)) ∧
        ∀ l, chartSobolevENorm (ball z rc) k 2
          (fun y => w.2.logAt b (A b) y l - a.map.logAt b (A b) y l) ≤ ENNReal.ofReal ε')
    (hG : ∀ y ∈ closedBall z (2*r),
      x0.map.outward b y ∈ (A b).image (y 0 : FloerTime) ∧
      x0.map.outward b y ∈ (extChartAt T.I bx).source ∧
      a.map.outward b y ∈ (A b).image (y 0 : FloerTime) ∧
      a.map.outward b y ∈ (extChartAt T.I aa).source ∧
      (y 0, x0.map.logAt b (A b) y) ∈ ΩM)
    (g0raw : FloerAlong x0.includeData.1.raw → PlaneCoord → Fin m' → ℝ) (Cg : ℝ≥0∞)
    (hg : ∀ ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier,
      (∀ i, IsChartSobolev (ball (reflectAt b z) (r/2)) k 2 (fun y => g0raw ξ y i)) ∧
      (∑ i, chartSobolevENorm (ball (reflectAt b z) (r/2)) k 2 (fun y => g0raw ξ y i)) ≤
        Cg * ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ))
    (hξeq : ∀ ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier,
      ∀ u ∈ ball (reflectAt b z) (r/4), (ξ u : T.E) = T.fromCoords bx (x0.map.outward true u)
        (M0 (u 0, (A b).log (u 0 : FloerTime) (x0.map.outward true u)) (g0raw ξ u)))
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
        (∀ i, IsChartSobolev (ball z (r/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ∧
        (∑ i, chartSobolevENorm (ball z (r/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ≤
          ENNReal.ofReal ε * (Cg * ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ)) := by
  haveI := T.σ.finite
  have hk6 : 6 ≤ k := a.small.1
  have hk4 : 4 ≤ k := by omega
  obtain ⟨zt, hzt⟩ : ∃ zt, zt = reflectAt b z := ⟨_, rfl⟩
  have hztz : ∀ {x : PlaneCoord} {s : ℝ}, x ∈ ball zt s → reflectAt b x ∈ ball z s := by
    intro x s hx
    rw [hzt] at hx
    exact refl_mem_ball b hx
  have hbr : ball z r ⊆ closedBall z (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hh2r : 2*r/2 = r := by ring
  -- the logarithms of the reference data on the window
  have himg : ∀ (u : FloerCylinderMap T p q),
      (∀ y ∈ closedBall z (2*r), u.outward b y ∈ (A b).image (y 0 : FloerTime)) →
      ∀ x ∈ ball zt r, u.outward true x ∈ (A b).image (x 0 : FloerTime) := by
    intro u hu x hx
    have h := hu _ (hbr (hztz hx))
    rwa [refl_zero, ← out_refl u b x] at h
  have hlog : ∀ (u : FloerCylinderMap T p q), u.localW k →
      (∀ y ∈ closedBall z (2*r), u.outward b y ∈ (A b).image (y 0 : FloerTime)) →
      ∀ bb : T.M, (∀ y ∈ closedBall z (2*r), u.outward b y ∈ (extChartAt T.I bb).source) →
      ∀ v : PlaneCoord → Fin (A b).n → ℝ,
        (∀ x ∈ ball zt r, v x = (A b).log (x 0 : FloerTime) (u.outward true x)) →
        ContinuousOn v (ball zt r) ∧ (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i)) := by
    intro u hu him bb hbb v hv
    have h1 : ∀ i, IsChartSobolev (ball z r) k 2 (fun y => u.logAt b (A b) y i) := by
      have h := log_sob ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp.proved
        u hk4 hu x0.path x0.small b (A b) z (r := 2*r) (by linarith) bb
        (fun y hy => ⟨him y hy, hbb y hy⟩)
      rwa [hh2r] at h
    have h2 : ∀ x ∈ ball zt r, v x = u.logAt b (A b) (reflectAt b x) := by
      intro x hx
      rw [hv x hx, log_refl]
    have h3 : ContinuousOn (fun x => u.logAt b (A b) (reflectAt b x)) (ball zt r) := by
      have hc := logAt_contOn u b (A b) (S := ball z r) (fun y hy => him y (hbr hy))
      obtain ⟨E, hE⟩ := refl_iso b
      have hf : Continuous (reflectAt b) := by
        have : reflectAt b = E := funext hE
        rw [this]
        exact E.continuous
      exact hc.comp hf.continuousOn (fun x hx => hztz hx)
    refine ⟨h3.congr h2, fun i => ?_⟩
    have h4 := (refl_sob b (V := ball z r) (W := ball zt r) isOpen_ball isOpen_ball
      (fun y hy => hztz hy) (h1 i)).1
    refine sob_congr isOpen_ball (fun x hx => ?_) h4
    rw [h2 x hx]
  obtain ⟨v0, hv0⟩ : ∃ v : PlaneCoord → Fin (A b).n → ℝ,
      v = fun x => (A b).log (x 0 : FloerTime) (x0.map.outward true x) := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v : PlaneCoord → Fin (A b).n → ℝ,
      v = fun x => (A b).log (x 0 : FloerTime) (a.map.outward true x) := ⟨_, rfl⟩
  obtain ⟨c0, s0⟩ := hlog x0.map (x0.weighted.1) (fun y hy => (hG y hy).1) bx
    (fun y hy => (hG y hy).2.1) v0 (fun x _ => by rw [hv0])
  obtain ⟨c1, s1⟩ := hlog a.map (a.weighted.1) (fun y hy => (hG y hy).2.2.1) aa
    (fun y hy => (hG y hy).2.2.2.1) v1 (fun x _ => by rw [hv1])
  obtain ⟨R1, hR1def⟩ : ∃ R1 : ℝ≥0∞,
      R1 = (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v0 y i)) +
        ∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v1 y i) := ⟨_, rfl⟩
  have hR1 : R1 ≠ ⊤ := by
    rw [hR1def]
    refine ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun i _ => ?_).ne,
      (ENNReal.sum_lt_top.2 fun i _ => ?_).ne⟩
    · exact (enorm_ne_top (s0 i)).lt_top
    · exact (enorm_ne_top (s1 i)).lt_top
  -- the compact set of values
  have hhalf : closedBall zt (r/2) ⊆ ball zt r := closedBall_subset_ball (by linarith)
  obtain ⟨K3, hK3def⟩ : ∃ K3 : Set (ℝ × ℝ × (Fin (A b).n → ℝ) × (Fin (A b).n → ℝ)),
      K3 = (fun y : PlaneCoord => (y 0, y 1, v0 y, v1 y)) '' closedBall zt (r/2) := ⟨_, rfl⟩
  have hK3 : IsCompact K3 := by
    rw [hK3def]
    refine (isCompact_closedBall _ _).image_of_continuousOn ?_
    have e0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have e1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact e0.continuousOn.prod (e1.continuousOn.prod ((c0.mono hhalf).prod (c1.mono hhalf)))
  obtain ⟨e, -⟩ : ∃ e : T.E ≃L[ℝ] (Fin (A b).n → ℝ), True :=
    ⟨(show (Fin (A b).n → ℝ) ≃L[ℝ] T.E from (A b).frame 0).symm, trivial⟩
  have hdaa : ∀ y, (a.map.outward true y, a.map.outward true y) ∈ g.transport.diagNbhd ∧
      IsUnit (g.transport.map (a.map.outward true y) (a.map.outward true y)) ∧
      IsUnit (g.transport.complexMap (a.path.J (y 1)) (a.path.J (y 1))
        (a.map.outward true y) (a.map.outward true y)) := fun y => by
    refine ⟨g.transport.diag_mem _, ?_,
      isUnit_diag g.transport (a.path.compatible (y 1)) (a.path.compatible (y 1)) _⟩
    rw [g.transport.map_diag]
    exact isUnit_one
  have htgt : ∀ y (v : T.E), g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩ y v =
      g.transport.complexMap (x0.path.J (y 1)) (a.path.J (y 1)) (x0.map.outward true y)
        (a.map.outward true y) v := fun y v => g.tgtTransport_eq ⟨a.includeData, ha⟩ y v
  have hunit : ∀ y, IsUnit (g.transport.complexMap (x0.path.J (y 1)) (a.path.J (y 1))
      (x0.map.outward true y) (a.map.outward true y)) := by
    intro y
    obtain ⟨σy, hσy⟩ : ∃ σy : T.E ≃L[ℝ] T.E,
        σy = g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩ y := ⟨_, rfl⟩
    have he : g.transport.complexMap (x0.path.J (y 1)) (a.path.J (y 1))
        (x0.map.outward true y) (a.map.outward true y) = (σy : T.E →L[ℝ] T.E) := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [hσy]
      exact (htgt y v).symm
    rw [he]
    exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ T.E).symm σy, rfl⟩
  have hdiag : ∀ y, (x0.map.outward true y, a.map.outward true y) ∈ g.transport.diagNbhd :=
    fun y => g.inDiagNbhd ⟨a.includeData, ha⟩ y
  have hK3W : ∀ w ∈ K3, packB ![w.1, w.2.1] ![w.2.2.1, w.2.2.2, w.2.2.2, 0, 0, 0, 0, 0, 0] ∈
      WT g.transport x0.path a.path a.map a.small aa bx e (A b) ΩM := by
    rw [hK3def]
    rintro _ ⟨y, hy, rfl⟩
    have hyb : y ∈ ball zt r := hhalf hy
    have hyz : reflectAt b y ∈ closedBall z (2*r) := hbr (hztz hyb)
    have hG' := hG _ hyz
    rw [refl_zero, ← out_refl x0.map b y, ← out_refl a.map b y, log_refl] at hG'
    obtain ⟨F, hF⟩ : ∃ F : Fin (bDim (A b).n) → ℝ,
        F = packB ![y 0, y 1] ![v0 y, v1 y, v1 y, 0, 0, 0, 0, 0, 0] := ⟨_, rfl⟩
    have hT0 : bT 0 F = y 0 := by rw [hF, bT_packB]; rfl
    have hT1 : bT 1 F = y 1 := by rw [hF, bT_packB]; rfl
    have hV0 : bV 0 F = v0 y := by rw [hF, bV_packB]; rfl
    have hV1 : bV 1 F = v1 y := by rw [hF, bV_packB]; rfl
    have hV2 : bV 2 F = v1 y := by rw [hF, bV_packB]; rfl
    have hat : AtPoint aa bx (A b) F (x0.map.outward true y) (a.map.outward true y)
        (a.map.outward true y) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hT0]; exact hG'.1
      · rw [hT0]; exact hG'.2.2.1
      · rw [hT0]; exact hG'.2.2.1
      · rw [hV0, hT0, hv0]
      · rw [hV1, hT0, hv1]
      · rw [hV2, hT0, hv1]
      · exact hG'.2.1
      · exact hG'.2.2.2.1
      · exact hG'.2.2.2.1
    rw [← hF]
    refine WT_mem g.transport x0.path a.path a.map a.small aa bx e (A b) ΩM F _ _ hat ?_
      (hdiag y) ?_
    · rw [hT0, hV0, hv0]
      exact hG'.2.2.2.2
    · rw [hT1]
      exact hunit y
  obtain ⟨η, hη, S', hS', hest⟩ := piece_est x0 g a ha (fun y => ⟨(hdaa y).2.1, (hdaa y).2.2⟩)
    (A b) aa bx e M0 ΩM hΩ hM dd (fun y => y 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff) zt r hr K3 hK3 hK3W R1 hR1 ε hε
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = η / ((A b).n + 1) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by
    rw [hε'def]
    positivity
  obtain ⟨S, hS, hSa, hSp⟩ := hcore ε' hε'
  -- the neighbourhood
  have hopen : @IsOpen _ (FloerStage.standard T p q k δ R) (FloerStage.view ⁻¹' S) := by
    rw [← ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.stage_topology_eq
      (fun b' => A b') cut hcut]
    exact ⟨S, ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.pairOpen_basic
      hS, rfl⟩
  have hF1 : ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a, c.view ∈ S := by
    letI := FloerStage.standard T p q k δ R
    exact hopen.mem_nhds (hSa a.path)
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
  have hin : a.map.inPatch aa (ball zt r) := fun y hy => by
    have hy2 : reflectAt b y ∈ closedBall z (2*r) := by
      have h1 := closure_ball_subset_closedBall hy
      rw [mem_closedBall, hzt] at h1
      rw [mem_closedBall, ← refl_dist b, refl_refl]
      linarith
    have h := (hG _ hy2).2.2.2.1
    rwa [← out_refl a.map b y] at h
  have hF4 := patch_cond a aa (ball zt r)
    ((isCompact_closedBall zt r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    hin
  have hF : ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a,
      (∀ t ∈ S', (c.path, c.map) ∈ t) ∧
      (∀ y, (a.map.outward true y, c.map.outward true y) ∈ g.transport.diagNbhd ∧
        IsUnit (g.transport.map (a.map.outward true y) (c.map.outward true y)) ∧
        IsUnit (g.transport.complexMap (a.path.J (y 1)) (c.path.J (y 1))
          (a.map.outward true y) (c.map.outward true y))) ∧
      c.map.inPatch aa (ball zt r) := by
    have h : ∀ᶠ z' in nb k δ a.view, ∀ c : FloerStage T p q k δ R, c.view = z' →
        (∀ t ∈ S', (c.path, c.map) ∈ t) ∧
        (∀ y, (a.map.outward true y, c.map.outward true y) ∈ g.transport.diagNbhd ∧
          IsUnit (g.transport.map (a.map.outward true y) (c.map.outward true y)) ∧
          IsUnit (g.transport.complexMap (a.path.J (y 1)) (c.path.J (y 1))
            (a.map.outward true y) (c.map.outward true y))) ∧
        c.map.inPatch aa (ball zt r) := by
      filter_upwards [hF2, hF3, hF4] with z' h2 h3 h4 c hc
      refine ⟨h2 c hc, h3 c hc, ?_⟩
      have : c.map = z'.2 := by rw [← hc]; rfl
      rw [this]
      exact h4
    have e : @nhds _ (FloerStage.standard T p q k δ R) a =
        comap FloerStage.view (nb k δ a.view) :=
      @nhds_induced _ _ (tau T p q k δ) FloerStage.view a
    rw [e, eventually_comap]
    exact h
  filter_upwards [hF1, hF] with c hcS hc4 hc w ξ hξ η0 η1 C C1 hsol
  obtain ⟨hcS', hcd, hcin⟩ := hc4
  have hcim := (hSp _ hcS).1
  have hcle := (hSp _ hcS).2
  -- the logarithm of the nearby map
  obtain ⟨v, hv⟩ : ∃ v : PlaneCoord → Fin (A b).n → ℝ,
      v = fun x => (A b).log (x 0 : FloerTime) (c.map.outward true x) := ⟨_, rfl⟩
  have hbrc : ball z r ⊆ ball z rc := ball_subset_ball hrc
  have hcim' : ∀ x ∈ ball zt r, c.map.outward true x ∈ (A b).image (x 0 : FloerTime) := by
    intro x hx
    have h := hcim _ (hbrc (hztz hx))
    change c.map.outward b (reflectAt b x) ∈ _ at h
    rwa [refl_zero, ← out_refl c.map b x] at h
  have cv : ContinuousOn v (ball zt r) := by
    have hc' := logAt_contOn c.map b (A b) (S := ball z r)
      (fun y hy => hcim y (hbrc hy))
    obtain ⟨E, hE⟩ := refl_iso b
    have hf : Continuous (reflectAt b) := by
      have : reflectAt b = E := funext hE
      rw [this]
      exact E.continuous
    have h3 : ContinuousOn (fun x => c.map.logAt b (A b) (reflectAt b x)) (ball zt r) :=
      hc'.comp hf.continuousOn (fun x hx => hztz hx)
    refine h3.congr fun x _ => ?_
    rw [hv, log_refl]
  have hdl : ∀ i, IsChartSobolev (ball z r) k 2
      (fun y => c.map.logAt b (A b) y i - a.map.logAt b (A b) y i) ∧
      chartSobolevENorm (ball z r) k 2
        (fun y => c.map.logAt b (A b) y i - a.map.logAt b (A b) y i) ≤ ENNReal.ofReal ε' := by
    intro i
    have h1 : chartSobolevENorm (ball z rc) k 2
        (fun y => c.map.logAt b (A b) y i - a.map.logAt b (A b) y i) ≤ ENNReal.ofReal ε' :=
      hcle i
    have h2 := sob_of_enorm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    exact ⟨sob_restrict isOpen_ball isOpen_ball hbrc h2,
      (enorm_mono_set isOpen_ball isOpen_ball hbrc _).trans h1⟩
  have hdz : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i - v1 y i) ∧
      chartSobolevENorm (ball zt r) k 2 (fun y => v y i - v1 y i) ≤ ENNReal.ofReal ε' := by
    intro i
    have h := refl_sob b (V := ball z r) (W := ball zt r) isOpen_ball isOpen_ball
      (fun y hy => hztz hy) (hdl i).1
    have e1 : ∀ x ∈ ball zt r, c.map.logAt b (A b) (reflectAt b x) i -
        a.map.logAt b (A b) (reflectAt b x) i = v x i - v1 x i := by
      intro x _
      rw [hv, hv1, log_refl, log_refl]
    refine ⟨sob_congr isOpen_ball e1 h.1, le_trans (le_of_eq ?_) (h.2.trans (hdl i).2)⟩
    refine ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.enorm_congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := zt) (ε := r))] with x hx
    exact (e1 x hx).symm
  have hsd : (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v y i - v1 y i)) ≤
      ENNReal.ofReal η := by
    refine (Finset.sum_le_sum fun i _ => (hdz i).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((A b).n : ℝ) * ε' ≤ ((A b).n + 1) * ε' :=
      mul_le_mul_of_nonneg_right (by linarith) hε'.le
    refine h1.trans (le_of_eq ?_)
    rw [hε'def]
    field_simp
  -- the representative on the window
  have hξc : ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier :=
    g.toTrivialization.srcRef.isRealization.rep_mem _ _ hξ
  obtain ⟨hg1, hg2⟩ := hg ξ hξc
  obtain ⟨g0c, g0cont, g0ae, g0S, g0N⟩ := sob_rep hk4 (isOpen_ball (x := zt) (ε := r/2))
    (f := g0raw ξ) (by rw [hzt]; exact hg1)
  have h42 : ball zt (r/4) ⊆ ball zt (r/2) := ball_subset_ball (by linarith)
  obtain ⟨Fx, hFx⟩ : ∃ Fx : FloerAlong x0.includeData.1.raw, ∀ u,
      (Fx u : T.E) = T.fromCoords bx (x0.map.outward true u)
        (M0 (u 0, (A b).log (u 0 : FloerTime) (x0.map.outward true u)) (g0c u)) :=
    ⟨fun u => T.fromCoords bx (x0.map.outward true u)
      (M0 (u 0, (A b).log (u 0 : FloerTime) (x0.map.outward true u)) (g0c u)), fun u => rfl⟩
  have hae : ∀ᵐ u ∂(volume.restrict (ball zt (r/4))), ξ u = Fx u := by
    have h1 : ∀ᵐ u ∂(volume.restrict (ball zt (r/4))), ∀ i, g0raw ξ u i = g0c u i :=
      ae_restrict_of_ae_restrict_of_subset h42 (ae_all_iff.2 g0ae)
    filter_upwards [h1, ae_restrict_mem (measurableSet_ball (x := zt) (ε := r/4))] with u hu hm
    refine (hξeq ξ hξc u (by rw [← hzt]; exact hm)).trans ?_
    rw [funext hu]
    exact (hFx u).symm
  obtain ⟨ξ', hξ', hξ'F⟩ := exists_rep_on g.toTrivialization.srcRef hξ
    (measurableSet_ball (x := zt) (ε := r/4)) Fx hae
  obtain ⟨hwc, hwa⟩ := hsol ξ' hξ'
  have h4r : ball zt (r/4) ⊆ ball zt r := ball_subset_ball (by linarith)
  have hsmall := hest c hc hcS' hcd 0 (by simp)
    (fun y hy => by
      have hyz : reflectAt b y ∈ closedBall z (2*r) := hbr (hztz hy)
      have hG' := hG _ hyz
      rw [refl_zero, ← out_refl x0.map b y, ← out_refl a.map b y] at hG'
      rw [add_zero]
      exact ⟨hG'.1, hG'.2.1, hG'.2.2.1, hG'.2.2.2.1, hcim' y hy, hcin (subset_closure hy)⟩)
    (fun y _ => by
      have h0 : (0 : PlaneCoord) 1 = 0 := by simp
      rw [h0, add_zero]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    v0 v1 v (fun y _ => by
      rw [add_zero, hv0, hv1, hv]
      exact ⟨rfl, rfl, rfl⟩)
    c0 c1 cv s0 s1
    (by
      rw [hR1def]
      exact le_self_add)
    (by
      rw [hR1def]
      exact le_add_self)
    (fun i => (hdz i).1) hsd
    (fun y hy => by
      rw [hK3def]
      exact ⟨y, closure_ball_subset_closedBall hy, rfl⟩)
    (fun y hy => by
      have hyz : reflectAt b y ∈ closedBall z (2*r) := hbr (hztz hy)
      have h := (hG _ hyz).2.2.2.2
      rw [refl_zero, log_refl] at h
      rw [hv0]
      exact h)
    g0c (g0cont.mono h42)
    (fun i => sob_restrict isOpen_ball isOpen_ball h42 (g0S i))
    ξ' η0 η1
    (fun y hy => by
      rw [add_zero, hv0]
      exact (hξ'F y hy).trans (hFx y))
    C C1 hwc hwa
  -- back to the outward variable
  have h8 : ball zt (r/8) ⊆ ball zt r := ball_subset_ball (by linarith)
  have hw : ∀ y ∈ ball z (r/8), reflectAt b y ∈ ball zt (r/8) := fun y hy => by
    rw [hzt]
    exact refl_mem_ball' b hy
  have hfin := fun i => refl_sob b (V := ball zt (r/8)) (W := ball z (r/8)) isOpen_ball isOpen_ball
    hw (hsmall.1 i)
  have eG : ∀ i, ∀ y ∈ ball z (r/8),
      Dlog (A b) (reflectAt b y 0) (x0.map.outward true (reflectAt b y + 0))
        ((η0 (reflectAt b y + 0) - η1 (reflectAt b y + 0)) (planeDir dd)) i =
      x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i := by
    intro i y _
    rw [add_zero, refl_zero, outward_refl]
    rfl
  refine ⟨fun i => sob_congr isOpen_ball (eG i) (hfin i).1, ?_⟩
  have hsum : (∑ i, chartSobolevENorm (ball z (r/8)) (k-1) 2 (fun y =>
        x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ≤
      ∑ i, chartSobolevENorm (ball zt (r/8)) (k-1) 2 (fun y =>
        Dlog (A b) (y 0) (x0.map.outward true (y + 0))
          ((η0 (y + 0) - η1 (y + 0)) (planeDir dd)) i) := by
    refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hfin i).2
    refine ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.enorm_congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := z) (ε := r/8))] with y hy
    exact (eG i y hy).symm
  refine hsum.trans (hsmall.2.trans (mul_le_mul_left' ?_ _))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hg2
  rw [← hzt, ← g0N i]
  exact enorm_mono_set isOpen_ball isOpen_ball h42 _

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
