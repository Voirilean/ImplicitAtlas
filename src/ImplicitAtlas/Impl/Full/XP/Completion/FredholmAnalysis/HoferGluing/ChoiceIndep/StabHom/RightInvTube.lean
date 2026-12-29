import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers

/-!
# Neck Tube Containment and Local Sobolev Transfer (`StabHom.RightInvTube`)

Provides three reusable lemmas shared by target splitting (`m = k - 1`) and section gluing
(`m = k`):
1. `exists_neck_inTube`: for sufficiently large `L`, `u₁(t, s - L)`, `u₂(t, s + L)`, and
   `u_L(t, s)` all lie in `A.image t` on `|s| ≤ 3`.
2. `tubeCoord_local_sobolev`: if `f` is `IsLocalSobolev m` (`4 ≤ m ≤ k`) along `u` and
   `u y ∈ A.image (y 0)` on an open set `U`, then `y ↦ mfderiv (A.log (y 0)) (u y) (f y)` is
   locally `W^{m, 2}` on `U`.
3. `tubeExp_local_sobolev`: conversely, if `g : PlaneCoord → Fin A.n → ℝ` is `W^{m, 2}` on `U`,
   then `y ↦ mfderiv (A.exp (y 0)) (A.log (y 0) (u y)) (g y)` is locally `W^{m, 2}` in any patch
   on `P.region ∩ U`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_restrict)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Uniform tube containment on the gluing neck `|s| ≤ 3` -/
section NeckTube

/-- Compactness of `[0, 1]` yields a uniform ball around `0` inside `A.dom t` for all `t`. -/
private theorem exists_tube_dom_ball {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ < ρ → v ∈ A.dom t := by
  have hcov : ∀ r : ℝ, ∃ ε : ℝ, 0 < ε ∧
      Metric.ball r ε ×ˢ Metric.ball (0 : Fin A.n → ℝ) ε ⊆
        {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    intro r
    have hmem : (r, (0 : Fin A.n → ℝ)) ∈ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} :=
      A.zero (r : FloerTime)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 A.openDom (r, (0 : Fin A.n → ℝ)) hmem
    refine ⟨ε, hε, fun z hz => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.1 hz.1, Metric.mem_ball.1 hz.2⟩
  choose ε hε_pos hε_sub using hcov
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun r : ℝ => Metric.ball r (ε r))
    (fun _ => isOpen_ball)
    (fun r _ => Set.mem_iUnion.2 ⟨r, Metric.mem_ball_self (hε_pos r)⟩)
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := hs h0
    simp [hemp] at this
  let ρ : ℝ := (s.image ε).min' (hne.image ε)
  have hρ_pos : 0 < ρ := by
    have hmem : ρ ∈ s.image ε := Finset.min'_mem _ _
    obtain ⟨r, _, hr⟩ := Finset.mem_image.1 hmem
    rw [← hr]
    exact hε_pos r
  refine ⟨ρ, hρ_pos, fun t v hv => ?_⟩
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  let r : ℝ := Int.fract r₀
  have hr_eq : (r : FloerTime) = (r₀ : FloerTime) := by
    have : r₀ = r + (⌊r₀⌋ : ℝ) := (Int.fract_add_floor r₀).symm
    conv_rhs => rw [this]
    have hfl : ((⌊r₀⌋ : ℝ) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨⌊r₀⌋, by simp⟩
    rw [AddCircle.coe_add, hfl, add_zero]
  rw [← hr_eq]
  have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg r₀, (Int.fract_lt_one r₀).le⟩
  obtain ⟨r', hr's, hrr'⟩ := Set.mem_iUnion₂.1 (hs hr_Icc)
  have hρ_le : ρ ≤ ε r' := Finset.min'_le _ _ (Finset.mem_image_of_mem ε hr's)
  exact hε_sub r' (show (r, v) ∈ Metric.ball r' (ε r') ×ˢ Metric.ball (0 : Fin A.n → ℝ) (ε r') from
    ⟨hrr', Metric.mem_ball.2 (by simpa [dist_zero_right] using hv.trans_le hρ_le)⟩)

/-- At sufficiently large neck length `L`, `u₁(t, s - L)`, `u₂(t, s + L)`, and `u_L(t, s)` all
lie inside `A.image t` for every `y = (t, s)` with `|s| ≤ 3`. -/
theorem exists_neck_inTube {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) :
    ∃ L_tube : ℝ, 4 ≤ L_tube ∧
      ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
        d.IsPregluing A L → L_tube ≤ L →
        ∀ y : PlaneCoord, |y 1| ≤ 3 →
          m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
          m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
          d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime) := by
  letI := T.σ.manifold
  obtain ⟨ρ, hρ_pos, hρ_dom⟩ := exists_tube_dom_ball A
  -- Open neighborhood `{ (x, t) | x ∈ A.image t ∧ ‖A.log t x‖ < ρ }` of the orbit `q.loop`
  let U_lift : Set (ℝ × T.M) :=
    {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} ∩
      (fun z : ℝ × T.M => ‖A.log (z.1 : FloerTime) z.2‖) ⁻¹' Set.Iio ρ
  have hU_lift_open : IsOpen U_lift := by
    have hcont : ContinuousOn (fun z : ℝ × T.M => ‖A.log (z.1 : FloerTime) z.2‖)
        {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} :=
      A.smoothLog.continuousOn.norm
    exact hcont.isOpen_inter_preimage A.openImage isOpen_Iio
  have hopen : IsOpen {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ρ} := by
    have hm : IsOpenMap (fun z : ℝ × T.M => (z.2, (z.1 : FloerTime))) :=
      (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).comp
        (Homeomorph.prodComm ℝ T.M).isOpenMap
    have heq : {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ρ} =
        (fun z : ℝ × T.M => (z.2, (z.1 : FloerTime))) '' U_lift := by
      ext ⟨x, t⟩
      constructor
      · intro h
        obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective t
        exact ⟨(r₀, x), ⟨h.1, h.2⟩, rfl⟩
      · rintro ⟨⟨r₀, x'⟩, ⟨h1, h2⟩, he⟩
        cases he
        exact ⟨h1, h2⟩
    rw [heq]
    exact hm _ hU_lift_open
  have hloop : ∀ t : FloerTime,
      q.loop t ∈ A.image t ∧ ‖A.log t (q.loop t)‖ < ρ := fun t => by
    refine ⟨?_, ?_⟩
    · have h := (A.log_exp t 0 (A.zero t)).1
      rwa [A.center] at h
    · rw [A.log_center, norm_zero]
      exact hρ_pos
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.1
    (tendstoLoop_of_angle m₁.stage.map.negative _ hopen hloop)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1
    (tendstoLoop_of_angle m₂.stage.map.positive _ hopen hloop)
  let L_tube : ℝ := max 4 (max (-M₁ + 3) (M₂ + 3))
  refine ⟨L_tube, le_max_left _ _, fun L d hd hL y hy => ?_⟩
  have hy_lo : -3 ≤ y 1 := (abs_le.1 hy).1
  have hy_hi : y 1 ≤ 3 := (abs_le.1 hy).2
  have hL1 : -M₁ + 3 ≤ L := ((le_max_left _ _).trans (le_max_right 4 _)).trans hL
  have hL2 : M₂ + 3 ≤ L := ((le_max_right _ _).trans (le_max_right 4 _)).trans hL
  have h1 := hM₁ (y 1 - L) (by linarith) (y 0 : FloerTime)
  have h2 := hM₂ (y 1 + L) (by linarith) (y 0 : FloerTime)
  refine ⟨h1.1, h2.1, ?_⟩
  by_cases hge1 : 1 ≤ y 1
  · rw [hd.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hge1]
    exact h1.1
  · by_cases hle1 : y 1 ≤ -1
    · rw [hd.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hle1]
      exact h2.1
    · have habs1 : |y 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have hmid := (hd.2.2.2.2.2.2.2 (y 0 : FloerTime) (y 1) habs1).2.2
      rw [hmid]
      let a : ℝ := floerStep (y 1)
      have ha0 : 0 ≤ a := floerStep_nonneg (y 1)
      have ha1 : a ≤ 1 := floerStep_le_one (y 1)
      have hnorm_lt : ‖a • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) +
          (1 - a) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ < ρ := by
        calc
          ‖a • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L)) +
              (1 - a) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖
              ≤ ‖a • A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ +
                ‖(1 - a) • A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ :=
                norm_add_le _ _
          _ = a * ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ +
              (1 - a) * ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg (by linarith)]
          _ < a * ρ + (1 - a) * ρ := by
                by_cases ha_zero : a = 0
                · rw [ha_zero]; simpa using h2.2
                · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
                  have h1_lt : a * ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ < a * ρ :=
                    mul_lt_mul_of_pos_left h1.2 ha_pos
                  have h2_le : (1 - a) * ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ ≤ (1 - a) * ρ :=
                    mul_le_mul_of_nonneg_left h2.2.le (by linarith)
                  linarith
          _ = ρ := by ring
      exact (A.log_exp (y 0 : FloerTime) _ (hρ_dom (y 0 : FloerTime) _ hnorm_lt)).1

end NeckTube

/-! ### 2. Local Sobolev transfer between patch coordinates and tube coordinates -/

section TubeSobolev

private theorem coord_sobolev_true {X : FloerCylinderInput} (hl : X.map.localW X.k)
    (p : X.target.M) {d : ℕ} (e : X.target.E ≃L[ℝ] (Fin d → ℝ))
    (z : PlaneCoord) {r : ℝ}
    (hsub : ∀ y ∈ closedBall z r, X.map.outward true y ∈ (extChartAt X.target.I p).source) :
    ∀ i, IsChartSobolev (ball z r) X.k 2 (fun y => e (extChartAt X.target.I p (X.map.outward true y)) i) := by
  have hcl : closure (ball z r) ⊆ closedBall z r := closure_ball_subset_closedBall
  exact hl p (ball z r) isOpen_ball
    ((isCompact_closedBall z r).of_isClosed_subset isClosed_closure hcl)
    (fun y hy => hsub y (hcl hy)) d e

private theorem enorm_lt_top_of_isChartSobolev {U : Set PlaneCoord} {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) :
    chartSobolevENorm U m 2 f < ⊤ := by
  obtain ⟨G, hG⟩ := hf
  have hle : chartSobolevENorm U m 2 f ≤ (chartJetNormPow U m 2 G) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    unfold chartSobolevENorm chartSobolevNormPow
    exact ENNReal.rpow_le_rpow (iInf₂_le G hG) (by norm_num)
  refine lt_of_le_of_lt hle (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
  unfold chartJetNormPow
  refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
  have hmem := (hG ab hab).2
  have hlt : eLpNorm (G ab) 2 (volume.restrict U) < ⊤ := hmem.2
  have hsq : (∫⁻ y in U, (‖G ab y‖ₑ) ^ (2 : ℝ≥0∞).toReal) =
      (eLpNorm (G ab) 2 (volume.restrict U)) ^ (2 : ℝ≥0∞).toReal := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hpow_lt : (eLpNorm (G ab) 2 (volume.restrict U)) ^ (2 : ℝ≥0∞).toReal < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  rw [← hsq] at hpow_lt
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hpow_lt
  simp only [ENNReal.toReal_ofNat]
  exact le_rfl

private theorem word_congr_left {U : Set PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) (w : List PlaneCoord) (h' : PlaneCoord → ℝ)
    (hw : chartWeakDerivWord U w f h') : chartWeakDerivWord U w g h' :=
  (chartWeakDerivWord_congr U w h.symm h').2 hw

/-- If `f` is `IsLocalSobolev m` (`4 ≤ m ≤ k`) along `x` and `x.raw.map.outward true y ∈ A.image (y 0)`
on an open set `U`, then `y ↦ mfderiv (A.log (y 0)) (x.raw.map.outward true y) (f y)` is locally
`W^{m, 2}` on `U`. -/
theorem tubeCoord_local_sobolev {x : FloerOperatorDatum} {q : FloerEnd x.raw.target}
    (A : FloerTube q) {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {U : Set PlaneCoord} (hU : IsOpen U)
    (hin : ∀ y ∈ U, x.raw.map.outward true y ∈ A.image (y 0 : FloerTime))
    {f : FloerAlong x.raw} (hf : x.raw.IsLocalSobolev m f)
    {z : PlaneCoord} (hz : z ∈ U) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      IsChartSobolevVec V m 2 (fun y =>
        mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (x.raw.map.outward true y) (f y)) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  have hindex : chartMultiIndices m ⊆ chartMultiIndices x.raw.k := by
    intro ab hab
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_of_le ((Finset.mem_filter.1 hab).2.trans' (Nat.le_add_right _ _))) (Nat.succ_le_succ hmk)),
       Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_of_le ((Finset.mem_filter.1 hab).2.trans' (Nat.le_add_left _ _))) (Nat.succ_le_succ hmk))⟩,
      (Finset.mem_filter.1 hab).2.trans hmk⟩
  set p : x.raw.target.M := x.raw.map.outward true z with hp
  set ch := extChartAt x.raw.target.I p with hch
  set d := Module.finrank ℝ x.raw.target.E with hd
  haveI : T2Space x.raw.target.E := by
    refine ⟨fun a b hab => ?_⟩
    have hd_pos : 0 < dist a b := dist_pos.2 hab
    exact ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun u ha hb => by
        have h1 := Metric.mem_ball.1 ha
        have h2 := Metric.mem_ball.1 hb
        have h3 := dist_triangle a u b
        rw [dist_comm a u] at h3; linarith⟩
  haveI : T2Space (Fin d → ℝ) := by
    refine ⟨fun a b hab => ?_⟩
    have hd_pos : 0 < dist a b := dist_pos.2 hab
    exact ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun u ha hb => by
        have h1 := Metric.mem_ball.1 ha
        have h2 := Metric.mem_ball.1 hb
        have h3 := dist_triangle a u b
        rw [dist_comm a u] at h3; linarith⟩
  set e : x.raw.target.E ≃L[ℝ] (Fin d → ℝ) :=
    (Module.finBasis ℝ x.raw.target.E).equivFun.toContinuousLinearEquiv with he
  have huc : Continuous (x.raw.map.outward true) := Tube.outward_cont x.raw.map true
  have hS : IsOpen ((x.raw.map.outward true ⁻¹' ch.source) ∩ U) :=
    ((isOpen_extChartAt_source (I := x.raw.target.I) p).preimage huc).inter hU
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨mem_extChartAt_source _, hz⟩
  have hclos : closedBall z (r / 2) ⊆ (x.raw.map.outward true ⁻¹' ch.source) ∩ U :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hcl : closure (ball z (r / 2)) ⊆ closedBall z (r / 2) := closure_ball_subset_closedBall
  let P : FloerPatch x.raw :=
    { base := p
      dim := d
      frame := e
      region := ball z (r / 2)
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl
      inPatch := fun w hw => (hclos (hcl hw)).1 }
  set w : PlaneCoord → Fin d → ℝ := fun y => e (ch (x.raw.map.outward true y)) with hw
  set g : PlaneCoord → Fin d → ℝ := fun y => P.expr f y with hg
  have hgS : ∀ i, IsChartSobolev (ball z (r / 2)) m 2 (fun y => g y i) := hf P
  have hwk := coord_sobolev_true x.weighted.1 p e z (r := r / 2) fun y hy => (hclos hy).1
  have hwS : ∀ i, IsChartSobolev (ball z (r / 2)) m 2 (fun y => w y i) := by
    intro i
    obtain ⟨G, hG⟩ := hwk i
    exact ⟨G, fun ab hab => hG ab (hindex hab)⟩
  have hwc : ContinuousOn w (closedBall z (r / 2)) :=
    e.continuous.comp_continuousOn <|
      (continuousOn_extChartAt (I := x.raw.target.I) p).comp huc.continuousOn
        fun y hy => (hclos hy).1
  set D : Set (ℝ × (Fin d → ℝ)) := {u | e.symm u.2 ∈ ch.target} with hD
  have hDo : IsOpen D :=
    (isOpen_extChartAt_target (I := x.raw.target.I) p).preimage
      (e.symm.continuous.comp continuous_snd)
  set F : ℝ × (Fin d → ℝ) → ℝ × x.raw.target.M := fun u => (u.1, ch.symm (e.symm u.2)) with hF
  have hFc : ContinuousOn F D :=
    continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm (I := x.raw.target.I) p).comp
        (e.symm.continuous.comp continuous_snd).continuousOn fun _ hu => hu)
  set W : Set (ℝ × (Fin d → ℝ)) := D ∩ F ⁻¹' {v | v.2 ∈ A.image (v.1 : FloerTime)} with hW
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hDo A.openImage
  set Ψ : ℝ × (Fin d → ℝ) → Fin A.n → ℝ := fun u =>
    A.log (u.1 : FloerTime) (ch.symm (e.symm u.2)) with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) x.raw.target.I ∞
        (fun u : ℝ × (Fin d → ℝ) => ch.symm (e.symm u.2)) W := by
      have hsymm := contMDiffOn_extChartAt_symm (I := x.raw.target.I) (n := ∞) p
      have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, x.raw.target.E) ∞
          (fun u : ℝ × (Fin d → ℝ) => e.symm u.2) W :=
        ((e.symm : (Fin d → ℝ) →L[ℝ] x.raw.target.E).contMDiff.comp contMDiff_snd).contMDiffOn
      exact hsymm.comp hlin fun _ hu => hu.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℝ).prod x.raw.target.I) ∞
        (fun u => (u.1, ch.symm (e.symm u.2))) W := contMDiffOn_fst.prod_mk h1
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, Fin A.n → ℝ) ∞ Ψ W :=
      A.smoothLog.comp h2 fun _ hu => hu.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact h3.contDiffOn
  set Φ : ℝ × (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
    fun u => fderiv ℝ (fun v => Ψ (u.1, v)) u.2 with hΦ
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hΨAt : ∀ u ∈ W, ContDiffAt ℝ ∞ Ψ u := fun u hu => hΨs.contDiffAt (hWo.mem_nhds hu)
  have hΦs : ContDiffOn ℝ ∞ Φ W := by
    refine ((hΨs.fderiv_of_isOpen hWo (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)))).congr ?_
    intro u hu
    exact ((((hΨAt u hu).differentiableAt hone).hasFDerivAt).comp u.2
      (hasFDerivAt_prod_mk_right (𝕜 := ℝ) u.1 u.2)).fderiv
  set K : Set (ℝ × (Fin d → ℝ)) := (fun y => (y 0, w y)) '' closedBall z (r / 2) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall z (r / 2)).image_of_continuousOn
      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod hwc)
  have hmemW : ∀ (t : ℝ) (pt : x.raw.target.M), pt ∈ ch.source → pt ∈ A.image (t : FloerTime) →
      (t, e (ch pt)) ∈ W := by
    intro t pt hpt hptA
    refine ⟨?_, ?_⟩
    · show e.symm (e (ch pt)) ∈ ch.target
      rw [e.symm_apply_apply]; exact ch.map_source hpt
    · show ch.symm (e.symm (e (ch pt))) ∈ A.image (t : FloerTime)
      rw [e.symm_apply_apply, ch.left_inv hpt]; exact hptA
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmemW _ _ (hclos hy).1 (hin y (hclos hy).2)
  have hfin : (∑ i, chartSobolevENorm (ball z (r / 2)) m 2 (fun y => w y i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => enorm_lt_top_of_isChartSobolev (hwS i)).ne
  have hrel : IsChartRelCompact (ball z (r / 4)) (ball z (r / 2)) := by
    have h1 : closure (ball z (r / 4)) ⊆ closedBall z (r / 4) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall z (r / 4)).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨_, _, hC⟩ := Multiplier.linearMultiplier d d A.n m hm (ball z (r / 2))
    (ball z (r / 4)) isOpen_ball isOpen_ball hrel W K hWo hKc hKW Φ hΦs _ hfin
  have hres := (hC w g (hwc.mono ball_subset_closedBall)
    (fun y hy => ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl hgS).1
  have hsmall : ball z (r / 4) ⊆ closedBall z (r / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨ball z (r / 4), isOpen_ball, mem_ball_self (by linarith),
    fun y hy => (hclos (hsmall hy)).2, fun j => ?_⟩
  have heq : (fun y => Φ (y 0, w y) (g y) j) =ᵐ[volume.restrict (ball z (r / 4))]
      fun y => mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (x.raw.map.outward true y) (f y) j := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hq : x.raw.map.outward true y ∈ ch.source := (hclos (hsmall hy)).1
    have hqA : x.raw.map.outward true y ∈ A.image (y 0 : FloerTime) :=
      hin y (hclos (hsmall hy)).2
    have hΨd : DifferentiableAt ℝ (fun v => Ψ (y 0, v)) (w y) :=
      ((hΨAt _ (hmemW _ _ hq hqA)).differentiableAt hone).comp (w y)
        (hasFDerivAt_prod_mk_right (𝕜 := ℝ) (y 0) (w y)).differentiableAt
    have hev : A.log (y 0 : FloerTime) =ᶠ[𝓝 (x.raw.map.outward true y)]
        fun pt => Ψ (y 0, e (ch pt)) := by
      filter_upwards [(isOpen_extChartAt_source (I := x.raw.target.I) p).mem_nhds hq] with pt hpt'
      show A.log (y 0 : FloerTime) pt = A.log (y 0 : FloerTime) (ch.symm (e.symm (e (ch pt))))
      rw [e.symm_apply_apply, ch.left_inv hpt']
    have h1 : HasMFDerivAt x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y)
        (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y)) := by
      refine (mdifferentiableAt_extChartAt (I := x.raw.target.I) (x := p) ?_).hasMFDerivAt
      rwa [extChartAt_source] at hq
    have h2 : HasMFDerivAt 𝓘(ℝ, x.raw.target.E) 𝓘(ℝ, Fin A.n → ℝ) (fun u => Ψ (y 0, e u))
        (ch (x.raw.map.outward true y))
        ((fderiv ℝ (fun v => Ψ (y 0, v)) (w y)).comp
          (e : x.raw.target.E →L[ℝ] (Fin d → ℝ))) := by
      rw [hasMFDerivAt_iff_hasFDerivAt]
      exact hΨd.hasFDerivAt.comp (ch (x.raw.map.outward true y))
        (e : x.raw.target.E →L[ℝ] (Fin d → ℝ)).hasFDerivAt
    have h3 := (h2.comp (x.raw.map.outward true y) h1).congr_of_eventuallyEq hev
    have h4 : mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (x.raw.map.outward true y) (f y) = Φ (y 0, w y) (g y) := by
      show mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (x.raw.map.outward true y) (f y) =
        (fderiv ℝ (fun v => Ψ (y 0, v)) (w y))
          (e (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch
            (x.raw.liftMap y) (f y)))
      rw [h3.mfderiv]
      rfl
    exact (congrFun h4 j).symm
  obtain ⟨G, hG⟩ := hres j
  exact ⟨G, fun ab hab => ⟨word_congr_left heq _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

/-- Conversely, if `g : PlaneCoord → Fin A.n → ℝ` is `W^{m, 2}` on `U` (`4 ≤ m ≤ k`),
`x.raw.map.outward true y ∈ A.image (y 0)` on `U`, and `P : FloerPatch x.raw` contains `z ∈ U`,
then `P.expr (fun y => mfderiv (A.exp (y 0)) (A.log (y 0) (u y)) (g y))` is `W^{m, 2}` on an open
ball around `z`. -/
theorem tubeExp_local_sobolev {x : FloerOperatorDatum} {q : FloerEnd x.raw.target}
    (A : FloerTube q) {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    {U : Set PlaneCoord} (hU : IsOpen U)
    (hin : ∀ y ∈ U, x.raw.map.outward true y ∈ A.image (y 0 : FloerTime))
    {g : PlaneCoord → Fin A.n → ℝ} (hg : IsChartSobolevVec U m 2 g)
    (P : FloerPatch x.raw) {z : PlaneCoord} (hzP : z ∈ P.region) (hzU : z ∈ U) :
    ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧ V ⊆ P.region ∩ U ∧
      IsChartSobolevVec V m 2 (P.expr (fun y =>
        mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y 0 : FloerTime))
          (A.log (y 0 : FloerTime) (x.raw.map.outward true y)) (g y))) := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  have hindex : chartMultiIndices m ⊆ chartMultiIndices x.raw.k := by
    intro ab hab
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_of_le ((Finset.mem_filter.1 hab).2.trans' (Nat.le_add_right _ _))) (Nat.succ_le_succ hmk)),
       Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_of_le ((Finset.mem_filter.1 hab).2.trans' (Nat.le_add_left _ _))) (Nat.succ_le_succ hmk))⟩,
      (Finset.mem_filter.1 hab).2.trans hmk⟩
  set ch := extChartAt x.raw.target.I P.base with hch
  have huc : Continuous (x.raw.map.outward true) := Tube.outward_cont x.raw.map true
  have hS : IsOpen (P.region ∩ U) := P.isOpen_region.inter hU
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨hzP, hzU⟩
  have hclos : closedBall z (r / 2) ⊆ P.region ∩ U :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hclos_src : ∀ y ∈ closedBall z (r / 2), x.raw.map.outward true y ∈ ch.source :=
    fun y hy => P.inPatch (subset_closure (hclos hy).1)
  set w : PlaneCoord → Fin P.dim → ℝ := fun y => P.frame (ch (x.raw.map.outward true y)) with hw
  have hwk := coord_sobolev_true x.weighted.1 P.base P.frame z (r := r / 2) hclos_src
  have hwS : ∀ i, IsChartSobolev (ball z (r / 2)) m 2 (fun y => w y i) := by
    intro i
    obtain ⟨G, hG⟩ := hwk i
    exact ⟨G, fun ab hab => hG ab (hindex hab)⟩
  have hwc : ContinuousOn w (closedBall z (r / 2)) :=
    P.frame.continuous.comp_continuousOn <|
      (continuousOn_extChartAt (I := x.raw.target.I) P.base).comp huc.continuousOn hclos_src
  have hgB : ∀ i, IsChartSobolev (ball z (r / 2)) m 2 (fun y => g y i) := fun i => by
    obtain ⟨G, hG⟩ := hg i
    have hsubU : ball z (r / 2) ⊆ U := fun y hy => (hclos (ball_subset_closedBall hy)).2
    exact ⟨G, fun ab hab => ⟨word_restrict isOpen_ball hU hsubU _ _ _ (hG ab hab).1,
      (hG ab hab).2.mono_measure (Measure.restrict_mono hsubU le_rfl)⟩⟩
  -- Open domain `W ⊆ ℝ × (Fin P.dim → ℝ)` of chart points lying in `A.image`
  set D : Set (ℝ × (Fin P.dim → ℝ)) := {u | P.frame.symm u.2 ∈ ch.target} with hD
  have hDo : IsOpen D :=
    (isOpen_extChartAt_target (I := x.raw.target.I) P.base).preimage
      (P.frame.symm.continuous.comp continuous_snd)
  set F : ℝ × (Fin P.dim → ℝ) → ℝ × x.raw.target.M := fun u => (u.1, ch.symm (P.frame.symm u.2))
  have hFc : ContinuousOn F D :=
    continuous_fst.continuousOn.prod
      ((continuousOn_extChartAt_symm (I := x.raw.target.I) P.base).comp
        (P.frame.symm.continuous.comp continuous_snd).continuousOn fun _ hu => hu)
  set W : Set (ℝ × (Fin P.dim → ℝ)) := D ∩ F ⁻¹' {v | v.2 ∈ A.image (v.1 : FloerTime)}
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hDo A.openImage
  -- Open domain `W_exp ⊆ ℝ × (Fin A.n → ℝ)` where `A.exp t v ∈ ch.source`
  set W_exp : Set (ℝ × (Fin A.n → ℝ)) :=
    {v : ℝ × (Fin A.n → ℝ) | v.2 ∈ A.dom (v.1 : FloerTime)} ∩
      (fun v : ℝ × (Fin A.n → ℝ) => A.exp (v.1 : FloerTime) v.2) ⁻¹' ch.source
  have hW_exp_open : IsOpen W_exp :=
    A.smoothExp.continuousOn.isOpen_inter_preimage A.openDom
      (isOpen_extChartAt_source (I := x.raw.target.I) P.base)
  set Ψ_exp : ℝ × (Fin A.n → ℝ) → Fin P.dim → ℝ :=
    fun v => P.frame (ch (A.exp (v.1 : FloerTime) v.2))
  have hΨ_exp_s : ContDiffOn ℝ ∞ Ψ_exp W_exp := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) x.raw.target.I ∞
        (fun v : ℝ × (Fin A.n → ℝ) => A.exp (v.1 : FloerTime) v.2) W_exp :=
      A.smoothExp.mono Set.inter_subset_left
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, x.raw.target.E) ∞
        (fun v : ℝ × (Fin A.n → ℝ) => ch (A.exp (v.1 : FloerTime) v.2)) W_exp :=
      (contMDiffOn_extChartAt (I := x.raw.target.I) (x := P.base)).comp h1 fun _ hv => by
        simpa [ch, extChartAt_source] using hv.2
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A.n → ℝ)) 𝓘(ℝ, Fin P.dim → ℝ) ∞ Ψ_exp W_exp :=
      P.frame.toContinuousLinearMap.contMDiff.comp_contMDiffOn h2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact h3.contDiffOn
  have hone : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hΨ_exp_At : ∀ v ∈ W_exp, ContDiffAt ℝ ∞ Ψ_exp v :=
    fun v hv => hΨ_exp_s.contDiffAt (hW_exp_open.mem_nhds hv)
  set D_exp : ℝ × (Fin A.n → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin P.dim → ℝ) :=
    fun v => fderiv ℝ (fun u => Ψ_exp (v.1, u)) v.2
  have hD_exp_s : ContDiffOn ℝ ∞ D_exp W_exp := by
    refine ((hΨ_exp_s.fderiv_of_isOpen hW_exp_open (le_of_eq rfl)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin A.n → ℝ)))).congr ?_
    intro v hv
    exact ((((hΨ_exp_At v hv).differentiableAt hone).hasFDerivAt).comp v.2
      (hasFDerivAt_prod_mk_right (𝕜 := ℝ) v.1 v.2)).fderiv
  -- Smooth map `L_map : W → W_exp` sending `(t, u) ↦ (t, A.log t (ch.symm (P.frame.symm u)))`
  set L_map : ℝ × (Fin P.dim → ℝ) → ℝ × (Fin A.n → ℝ) :=
    fun u => (u.1, A.log (u.1 : FloerTime) (ch.symm (P.frame.symm u.2)))
  have hL_map_s : ContDiffOn ℝ ∞ L_map W := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin P.dim → ℝ)) x.raw.target.I ∞
        (fun u : ℝ × (Fin P.dim → ℝ) => ch.symm (P.frame.symm u.2)) W := by
      have hsymm := contMDiffOn_extChartAt_symm (I := x.raw.target.I) (n := ∞) P.base
      have hlin : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin P.dim → ℝ)) 𝓘(ℝ, x.raw.target.E) ∞
          (fun u : ℝ × (Fin P.dim → ℝ) => P.frame.symm u.2) W :=
        ((P.frame.symm : (Fin P.dim → ℝ) →L[ℝ] x.raw.target.E).contMDiff.comp contMDiff_snd).contMDiffOn
      exact hsymm.comp hlin fun _ hu => hu.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin P.dim → ℝ)) (𝓘(ℝ, ℝ).prod x.raw.target.I) ∞
        (fun u => (u.1, ch.symm (P.frame.symm u.2))) W := contMDiffOn_fst.prod_mk h1
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin P.dim → ℝ)) 𝓘(ℝ, Fin A.n → ℝ) ∞
        (fun u => A.log (u.1 : FloerTime) (ch.symm (P.frame.symm u.2))) W :=
      A.smoothLog.comp h2 fun _ hu => hu.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact contDiffOn_fst.prod h3.contDiffOn
  have hL_mapsTo : Set.MapsTo L_map W W_exp := by
    intro u hu
    have hexp := A.exp_log (u.1 : FloerTime) (ch.symm (P.frame.symm u.2)) hu.2
    refine ⟨hexp.1, ?_⟩
    change A.exp (u.1 : FloerTime) (A.log (u.1 : FloerTime) (ch.symm (P.frame.symm u.2))) ∈ ch.source
    rw [hexp.2]
    exact ch.map_target hu.1
  set Φ : ℝ × (Fin P.dim → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin P.dim → ℝ) := fun u => D_exp (L_map u)
  have hΦs : ContDiffOn ℝ ∞ Φ W := hD_exp_s.comp hL_map_s hL_mapsTo
  set K : Set (ℝ × (Fin P.dim → ℝ)) := (fun y => (y 0, w y)) '' closedBall z (r / 2)
  have hKc : IsCompact K :=
    (isCompact_closedBall z (r / 2)).image_of_continuousOn
      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod hwc)
  have hmemW : ∀ (t : ℝ) (pt : x.raw.target.M), pt ∈ ch.source → pt ∈ A.image (t : FloerTime) →
      (t, P.frame (ch pt)) ∈ W := by
    intro t pt hpt hptA
    refine ⟨?_, ?_⟩
    · show P.frame.symm (P.frame (ch pt)) ∈ ch.target
      rw [P.frame.symm_apply_apply]; exact ch.map_source hpt
    · show ch.symm (P.frame.symm (P.frame (ch pt))) ∈ A.image (t : FloerTime)
      rw [P.frame.symm_apply_apply, ch.left_inv hpt]; exact hptA
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hmemW _ _ (hclos_src y hy) (hin y (hclos hy).2)
  have hfin : (∑ i, chartSobolevENorm (ball z (r / 2)) m 2 (fun y => w y i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => enorm_lt_top_of_isChartSobolev (hwS i)).ne
  have hrel : IsChartRelCompact (ball z (r / 4)) (ball z (r / 2)) := by
    have h1 : closure (ball z (r / 4)) ⊆ closedBall z (r / 4) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall z (r / 4)).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨_, _, hC⟩ := Multiplier.linearMultiplier P.dim A.n P.dim m hm (ball z (r / 2))
    (ball z (r / 4)) isOpen_ball isOpen_ball hrel W K hWo hKc hKW Φ hΦs _ hfin
  have hres := (hC w g (hwc.mono ball_subset_closedBall)
    (fun y hy => ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl hgB).1
  have hsmall : ball z (r / 4) ⊆ closedBall z (r / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨ball z (r / 4), isOpen_ball, mem_ball_self (by linarith),
    fun y hy => hclos (hsmall hy), fun j => ?_⟩
  have heq : (fun y => Φ (y 0, w y) (g y) j) =ᵐ[volume.restrict (ball z (r / 4))]
      fun y => P.expr (fun y' =>
        mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y' 0 : FloerTime))
          (A.log (y' 0 : FloerTime) (x.raw.map.outward true y')) (g y')) y j := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hq : x.raw.map.outward true y ∈ ch.source := hclos_src y (hsmall hy)
    have hqA : x.raw.map.outward true y ∈ A.image (y 0 : FloerTime) :=
      hin y (hclos (hsmall hy)).2
    have hexp := A.exp_log (y 0 : FloerTime) (x.raw.map.outward true y) hqA
    have hL_eq : L_map (y 0, w y) = (y 0, A.log (y 0 : FloerTime) (x.raw.map.outward true y)) := by
      simp only [L_map, w, P.frame.symm_apply_apply, ch.left_inv hq]
    have h1 : HasMFDerivAt 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y 0 : FloerTime))
        (A.log (y 0 : FloerTime) (x.raw.map.outward true y))
        (mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y 0 : FloerTime))
          (A.log (y 0 : FloerTime) (x.raw.map.outward true y))) :=
      (mdifferentiableAt_tube_exp A (y 0 : FloerTime) hexp.1).hasMFDerivAt
    have h2 : HasMFDerivAt x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch
        (A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (x.raw.map.outward true y)))
        (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y)) := by
      rw [hexp.2]
      refine (mdifferentiableAt_extChartAt (I := x.raw.target.I) (x := P.base) ?_).hasMFDerivAt
      rwa [extChartAt_source] at hq
    have h3 : HasMFDerivAt 𝓘(ℝ, x.raw.target.E) 𝓘(ℝ, Fin P.dim → ℝ)
        (P.frame : x.raw.target.E → Fin P.dim → ℝ) (ch (x.raw.map.outward true y))
        (P.frame : x.raw.target.E →L[ℝ] (Fin P.dim → ℝ)) := by
      rw [hasMFDerivAt_iff_hasFDerivAt]
      exact P.frame.toContinuousLinearMap.hasFDerivAt
    have h23 : HasMFDerivAt x.raw.target.I 𝓘(ℝ, Fin P.dim → ℝ)
        (fun pt => P.frame (ch pt)) (x.raw.map.outward true y)
        (P.frame.toContinuousLinearMap.comp
          (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y))) := by
      have h2' : HasMFDerivAt x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y)
          (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y)) := by
        rwa [hexp.2] at h2
      exact h3.comp (x.raw.map.outward true y) h2'
    have hcomp : HasMFDerivAt 𝓘(ℝ, Fin A.n → ℝ) 𝓘(ℝ, Fin P.dim → ℝ)
        (fun u => Ψ_exp (y 0, u)) (A.log (y 0 : FloerTime) (x.raw.map.outward true y))
        ((P.frame.toContinuousLinearMap.comp
          (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y))).comp
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y 0 : FloerTime))
            (A.log (y 0 : FloerTime) (x.raw.map.outward true y)))) := by
      have h23' : HasMFDerivAt x.raw.target.I 𝓘(ℝ, Fin P.dim → ℝ) (fun pt => P.frame (ch pt))
          (A.exp (y 0 : FloerTime) (A.log (y 0 : FloerTime) (x.raw.map.outward true y)))
          (P.frame.toContinuousLinearMap.comp
            (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y))) := by
        rwa [hexp.2]
      exact h23'.comp (A.log (y 0 : FloerTime) (x.raw.map.outward true y)) h1
    rw [hasMFDerivAt_iff_hasFDerivAt] at hcomp
    have hΦ_eq : Φ (y 0, w y) =
        (P.frame.toContinuousLinearMap.comp
          (mfderiv x.raw.target.I 𝓘(ℝ, x.raw.target.E) ch (x.raw.map.outward true y))).comp
          (mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y 0 : FloerTime))
            (A.log (y 0 : FloerTime) (x.raw.map.outward true y))) := by
      simp only [Φ, D_exp, hL_eq]
      exact hcomp.fderiv
    have hpt : Φ (y 0, w y) (g y) = P.expr (fun y' =>
        mfderiv 𝓘(ℝ, Fin A.n → ℝ) x.raw.target.I (A.exp (y' 0 : FloerTime))
          (A.log (y' 0 : FloerTime) (x.raw.map.outward true y')) (g y')) y := by
      rw [hΦ_eq]
      rfl
    exact congrFun hpt j
  obtain ⟨G, hG⟩ := hres j
  exact ⟨G, fun ab hab => ⟨word_congr_left heq _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

end TubeSobolev

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube

end
