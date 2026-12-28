import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.NearPiece
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Ball
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Complete

/-! The compact window inside the region of a source tube: the reference coordinates are the tail
expression of the source norm. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Dlog Dexp Ex eS ex De De_smooth isOpen_eS Ex_smooth isOpen_domS domS Dexp_Dlog Dexp_eq
    refl_zero refl_sob tail_ball)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open scoped Manifold ContDiff Topology ENNReal

/-- Changing from one tube to another is smooth, after differentiating the exponential. -/
theorem tube_change {T : FloerTarget} {o o' : FloerEnd T} (A : FloerTube o) (B : FloerTube o')
    (bx : T.M) :
    let Ω : Set (ℝ × (Fin A.n → ℝ)) := {w | w.2 ∈ A.dom (w.1 : FloerTime) ∧
      Ex A w.1 w.2 ∈ (extChartAt T.I bx).source ∧ Ex A w.1 w.2 ∈ B.image (w.1 : FloerTime)}
    IsOpen Ω ∧ ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) =>
      De B bx (w.1, B.log (w.1 : FloerTime) (Ex A w.1 w.2))) Ω := by
  intro Ω
  letI := T.σ.manifold
  have hΩsub : Ω ⊆ eS A bx := fun w hw => ⟨hw.1, hw.2.1⟩
  have hpair : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) (𝓘(ℝ, ℝ).prod T.I) ∞
      (fun w : ℝ × (Fin A.n → ℝ) => (w.1, Ex A w.1 w.2)) (domS A) :=
    contMDiffOn_fst.prod_mk (Ex_smooth A)
  have hopen : IsOpen Ω := by
    have h1 : IsOpen (eS A bx ∩ (fun w : ℝ × (Fin A.n → ℝ) => (w.1, Ex A w.1 w.2)) ⁻¹'
        {z : ℝ × T.M | z.2 ∈ B.image (z.1 : FloerTime)}) :=
      (hpair.continuousOn.mono (fun w hw => hw.1)).isOpen_inter_preimage (isOpen_eS A bx)
        B.openImage
    have e : Ω = eS A bx ∩ (fun w : ℝ × (Fin A.n → ℝ) => (w.1, Ex A w.1 w.2)) ⁻¹'
        {z : ℝ × T.M | z.2 ∈ B.image (z.1 : FloerTime)} := by
      ext w
      constructor
      · intro hw
        exact ⟨hΩsub hw, hw.2.2⟩
      · intro hw
        exact ⟨hw.1.1, hw.1.2, hw.2⟩
    rw [e]
    exact h1
  refine ⟨hopen, ?_⟩
  have hlog : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, Fin B.n → ℝ) ∞
      (fun w : ℝ × (Fin A.n → ℝ) => B.log (w.1 : FloerTime) (Ex A w.1 w.2)) Ω :=
    B.smoothLog.comp (hpair.mono (fun w hw => hw.1)) fun w hw => hw.2.2
  have hlog' : ContDiffOn ℝ ∞
      (fun w : ℝ × (Fin A.n → ℝ) => B.log (w.1 : FloerTime) (Ex A w.1 w.2)) Ω := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hlog
    exact hlog.contDiffOn
  have hφ : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin A.n → ℝ) =>
      (w.1, B.log (w.1 : FloerTime) (Ex A w.1 w.2))) Ω := contDiffOn_fst.prod hlog'
  have hmaps : MapsTo (fun w : ℝ × (Fin A.n → ℝ) =>
      (w.1, B.log (w.1 : FloerTime) (Ex A w.1 w.2))) Ω (eS B bx) := by
    intro w hw
    have h := B.exp_log (w.1 : FloerTime) _ hw.2.2
    refine ⟨h.1, ?_⟩
    show B.exp (w.1 : FloerTime) (B.log (w.1 : FloerTime) (Ex A w.1 w.2)) ∈
      (extChartAt T.I bx).source
    rw [h.2]
    exact hw.2.1
  exact (De_smooth B bx).comp hφ hmaps

/-- **The estimate on a compact window inside the region of a source tube.** -/
theorem near_tube {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    (ha : a.includeData ∈ U)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ) (hcut : 0 ≤ cut)
    (b : Bool) (dd : Fin 2) (z : PlaneCoord) (aa : T.M)
    (r rc : ℝ) (hr : 0 < r) (hrc : r ≤ rc) (hr1 : r ≤ 1) (hz0 : z 0 ∈ Icc (0:ℝ) 1)
    (hzc : g.toTrivialization.srcRef.choice.cut + r ≤ z 1)
    (hcore : ∀ ε' > 0, ∃ S : Set (FloerPair T p q),
      FloerBasic k δ (fun b' => {A b'}) cut S ∧ (∀ P, (P, a.map) ∈ S) ∧
      ∀ w ∈ S, (∀ y ∈ ball z rc, w.2.outward b y ∈ (A b).image (y 0 : FloerTime)) ∧
        ∀ l, chartSobolevENorm (ball z rc) k 2
          (fun y => w.2.logAt b (A b) y l - a.map.logAt b (A b) y l) ≤ ENNReal.ofReal ε')
    (hG : ∀ y ∈ closedBall z (2*r),
      x0.map.outward b y ∈ (A b).image (y 0 : FloerTime) ∧
      x0.map.outward b y ∈ (extChartAt T.I (x0.map.outward b z)).source ∧
      a.map.outward b y ∈ (A b).image (y 0 : FloerTime) ∧
      a.map.outward b y ∈ (extChartAt T.I aa).source ∧
      x0.map.outward b y ∈ (g.toTrivialization.srcRef.choice.tube b).image (y 0 : FloerTime))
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
          ENNReal.ofReal ε *
            (((2 * (g.toTrivialization.srcRef.choice.tube b).n : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ)) := by
  haveI := T.σ.finite
  have hδ : 0 ≤ δ := a.small.2.1.le
  have hcS : 0 ≤ g.toTrivialization.srcRef.choice.cut := g.toTrivialization.srcRef.choice.zero_le_cut
  obtain ⟨B, hB⟩ : ∃ B : FloerTube (floerOrbitAt p q b),
      B = g.toTrivialization.srcRef.choice.tube b := ⟨_, rfl⟩
  rw [← hB] at hG
  rw [← hB]
  obtain ⟨bx, hbx⟩ : ∃ bx : T.M, bx = x0.map.outward b z := ⟨_, rfl⟩
  rw [← hbx] at hG
  obtain ⟨hΩ, hM⟩ := tube_change (A b) B bx
  have hsub4 : ∀ u ∈ ball (reflectAt b z) (r/2), reflectAt b u ∈ ball z (r/2) := fun u hu =>
    refl_mem_ball b hu
  have hbig : ball z (r/2) ⊆ closedBall z (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hmem : ∀ y ∈ closedBall z (2*r), (y 0, x0.map.logAt b (A b) y) ∈
      {w : ℝ × (Fin (A b).n → ℝ) | w.2 ∈ (A b).dom (w.1 : FloerTime) ∧
        Ex (A b) w.1 w.2 ∈ (extChartAt T.I bx).source ∧
        Ex (A b) w.1 w.2 ∈ B.image (w.1 : FloerTime)} := by
    intro y hy
    have h := (A b).exp_log (y 0 : FloerTime) _ (hG y hy).1
    have e : Ex (A b) (y 0) (x0.map.logAt b (A b) y) = x0.map.outward b y := h.2
    refine ⟨h.1, ?_, ?_⟩
    · show Ex (A b) (y 0) (x0.map.logAt b (A b) y) ∈ _
      rw [e]
      exact (hG y hy).2.1
    · show Ex (A b) (y 0) (x0.map.logAt b (A b) y) ∈ _
      rw [e]
      exact (hG y hy).2.2.2.2
  refine near_core x0 g a ha A cut hcut b dd z aa bx
    (fun w => De B bx (w.1, B.log (w.1 : FloerTime) (Ex (A b) w.1 w.2))) _ hΩ hM r rc hr hrc
    hcore
    (fun y hy => ⟨(hG y hy).1, (hG y hy).2.1, (hG y hy).2.2.1, (hG y hy).2.2.2.1, hmem y hy⟩)
    (fun ξ u => x0.includeData.1.raw.tubeExpr b B ξ (reflectAt b u))
    (((2 * B.n : ℕ) : ℝ≥0∞)) ?_ ?_ ε hε
  · intro ξ hξ
    have htail : IsFloerTail k δ g.toTrivialization.srcRef.choice.cut
        (x0.includeData.1.raw.tubeExpr b B ξ) := by
      rw [hB]
      exact hξ.2.2 b
    obtain ⟨Γ, hΓ, hΓf⟩ := htail
    have hQ : floerTailJetPow k δ g.toTrivialization.srcRef.choice.cut Γ ≤
        ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ) ^ 2 := by
      obtain ⟨Γ', hΓ', hfin'⟩ := Seminorm.isFloerTail_iff_jetQ.1 ⟨Γ, hΓ, hΓf⟩
      have hpow : floerTailJetPow k δ g.toTrivialization.srcRef.choice.cut Γ =
          Seminorm.jetQ k δ g.toTrivialization.srcRef.choice.cut Γ' ^ 2 := by
        rw [Seminorm.floerTailJetPow_eq hΓ, Seminorm.jetQ_unique hΓ hΓ']
      rw [hpow]
      refine pow_le_pow_left' ?_ 2
      rw [← ENNReal.ofReal_toReal hfin'.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Seminorm.floerTailNorm_eq hΓ', hB]
      exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.tail_le_alongNorm
        (x := x0.includeData.1) (c := g.toTrivialization.srcRef.choice) (m := k) b ξ
    have hrow := fun i => tail_ball (δ := δ) hδ hcS hΓ hΓf (z := z) (r := r/2)
      (by linarith) hz0 (by linarith) i
    have hrefl := fun i => refl_sob b (V := ball z (r/2)) (W := ball (reflectAt b z) (r/2))
      isOpen_ball isOpen_ball hsub4 (hrow i).1
    refine ⟨fun i => (hrefl i).1, ?_⟩
    have hi : ∀ i, chartSobolevENorm (ball (reflectAt b z) (r/2)) k 2
        (fun y => x0.includeData.1.raw.tubeExpr b B ξ (reflectAt b y) i) ≤
        2 * ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ) := by
      intro i
      refine (hrefl i).2.trans ?_
      refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
      rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
      exact (hrow i).2.trans (mul_le_mul' (by norm_num) hQ)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    push_cast
    ring
  · intro ξ _ u hu
    have hu' : reflectAt b u ∈ closedBall z (2*r) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        (refl_mem_ball b hu)
    have hx := hG _ hu'
    rw [← out_refl x0.map b u, refl_zero] at hx
    obtain ⟨hxA, hxc, -, -, hxB⟩ := hx
    set x := x0.map.outward true u with hxdef
    have eA : Ex (A b) (u 0) ((A b).log (u 0 : FloerTime) x) = x :=
      ((A b).exp_log (u 0 : FloerTime) x hxA).2
    have hB1 := B.exp_log (u 0 : FloerTime) x hxB
    have hg0 : x0.includeData.1.raw.tubeExpr b B ξ (reflectAt b u) =
        Dlog B (u 0) x (ξ u) := by
      show mfderiv T.I 𝓘(ℝ, Fin B.n → ℝ) (B.log ((reflectAt b u) 0 : FloerTime))
        (x0.map.outward b (reflectAt b u)) (ξ (reflectAt b (reflectAt b u))) = _
      rw [refl_zero, refl_refl, ← out_refl x0.map b u]
      rfl
    show (ξ u : T.E) = T.fromCoords bx x
      (De B bx (u 0, B.log (u 0 : FloerTime) (Ex (A b) (u 0) ((A b).log (u 0 : FloerTime) x)))
        (x0.includeData.1.raw.tubeExpr b B ξ (reflectAt b u)))
    rw [eA, hg0]
    have hz : (u 0, B.log (u 0 : FloerTime) x) ∈ eS B bx := by
      refine ⟨hB1.1, ?_⟩
      show B.exp (u 0 : FloerTime) (B.log (u 0 : FloerTime) x) ∈ (extChartAt T.I bx).source
      rw [hB1.2]
      exact hxc
    have hex : ex B bx (u 0, B.log (u 0 : FloerTime) x) = extChartAt T.I bx x := by
      show extChartAt T.I bx (B.exp (u 0 : FloerTime) (B.log (u 0 : FloerTime) x)) = _
      rw [hB1.2]
    have h1 := Dexp_Dlog B (u 0) hxB (ξ u)
    have h2 := Dexp_eq B bx hz (Dlog B (u 0) x (ξ u))
    rw [hex] at h2
    exact h1.symm.trans h2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
