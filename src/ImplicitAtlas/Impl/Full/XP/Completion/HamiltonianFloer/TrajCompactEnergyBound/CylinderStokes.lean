import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains

/-!
# Smooth-strip Stokes formula for `stdStripChain`

For any smooth `2π`-periodic map `F : ℝ × ℝ → X` and `a ≤ b`, evaluates
`ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain ⟨F, _⟩ a b)))` for all sufficiently large `m`
as the symplectic area integral `∫ s in a..b, ∫ t in 0..2π, ω(∂_s F, ∂_t F)` plus the
boundary loop difference `loopBdVal M gX m (F(·, b)) - loopBdVal M gX m (F(·, a))`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes

abbrev GoodAtlas := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh.Good

section Stokes

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Edge discrepancy for a loop `γ : ℝ → X` between parameters `t₀, t₁`. -/
def loopEdgeVal (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    (γ : ℝ → X) (t₀ t₁ : ℝ) : ℝ :=
  Fx M gX (γ t₀) (γ t₀) (γ t₁) -
    pathInt (one M (gX.idx (γ t₀)))
      (fun r => chartAt E (gX.idx (γ t₀)) (γ (t₀ + r * (t₁ - t₀))))

/-- Boundary loop functional at barycentric subdivision level `m`. Depends only on `γ : ℝ → X`. -/
def loopBdVal (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X) (m : ℕ) (γ : ℝ → X) : ℝ :=
  ev (fun e : C(DeltaQ 1, ℝ) => loopEdgeVal M gX γ (e (vtx 1 0)) (e (vtx 1 1)))
    (Sp ℝ 1 m (toQ 1 loopChainRaw))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
private lemma edgeDiff_horiz (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    (F : ℝ × ℝ → X) (c t₀ t₁ : ℝ) :
    edgeDiff M gX (fun z : ℂ => F (z.im, z.re)) ⟨c, t₀⟩ ⟨c, t₁⟩ =
      loopEdgeVal M gX (fun t => F (t, c)) t₀ t₁ := by
  unfold edgeDiff loopEdgeVal
  congr 1; congr 1; funext r
  have hseg : seg (⟨c, t₀⟩ : ℂ) ⟨c, t₁⟩ r = ⟨c, t₀ + r * (t₁ - t₀)⟩ := by
    apply Complex.ext <;> simp [seg, Complex.real_smul]
  rw [hseg]

private lemma strip_triangle_coboundary (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    {f : ℂ → X} {β : ℂ → ℂ →L[ℝ] ℝ} {R₀ δ : ℝ} (hδpos : 0 < δ)
    (hfsm : ∀ z : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z)
    (hβsm : ContDiff ℝ 1 β)
    (hβd : ∀ z a b : ℂ, fderiv ℝ β z a b - fderiv ℝ β z b a = diskDensity M f z * det2 a b)
    (huc : ∀ w1 ∈ closedBall (0 : ℂ) (R₀ + 2 * δ), ∀ w2 ∈ closedBall (0 : ℂ) (R₀ + 2 * δ),
      dist w1 w2 < 2 * δ → dist (f w1) (f w2) < min gX.δ gX.δ₁)
    {p0 p1 p2 : ℂ} (hp0 : p0 ∈ closedBall (0 : ℂ) R₀)
    (h10 : dist p1 p0 < δ) (h20 : dist p2 p0 < δ) (h21 : dist p2 p1 < δ) :
    V3 M gX (f p0) (f p1) (f p2) =
      (segInt β p0 p1 + edgeDiff M gX f p0 p1) +
      (segInt β p1 p2 + edgeDiff M gX f p1 p2) -
      (segInt β p0 p2 + edgeDiff M gX f p0 p2) := by
  have hB_sub : ball p0 (2 * δ) ⊆ closedBall (0 : ℂ) (R₀ + 2 * δ) := fun w hw => by
    have h0 : dist p0 0 ≤ R₀ := Metric.mem_closedBall.mp hp0
    have hw' : dist w p0 < 2 * δ := Metric.mem_ball.mp hw
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle w p0 0])
  have hp0_cl : p0 ∈ closedBall (0 : ℂ) (R₀ + 2 * δ) := hB_sub (mem_ball_self (by positivity))
  have hB_dist : ∀ w ∈ ball p0 (2 * δ), dist (f w) (f p0) < gX.δ₁ := fun w hw =>
    (huc w (hB_sub hw) p0 hp0_cl (Metric.mem_ball.mp hw)).trans_le (min_le_right _ _)
  set y := f p0; set x := gX.idx y; set U : ℂ → E := fun w => chartAt E x (f w)
  have hnear : ∀ w ∈ ball p0 (2 * δ), f w ∈ (chartAt E x).source ∧ U w ∈ Bx gX y := fun w hw =>
    ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.near_source gX y (f w)
      ((hB_dist w hw).trans_le gX.δ₁le)
  have hU2 : ∀ w ∈ ball p0 (2 * δ), ContDiffAt ℝ 2 U w := fun w hw => by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f w) :=
      (contMDiffAt_extChartAt' (hnear w hw).1).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (h1.comp w (hfsm w)).contDiffAt
  have hcl : Closed (fun w => pull U (one M x) w - β w) (ball p0 (2 * δ)) := by
    refine ⟨fun w hw => (pull_smooth (hU2 w hw) (one_smooth M gX y (hnear w hw).2)).sub
      hβsm.contDiffAt, fun w hw u v => ?_⟩
    have hs1 := pull_smooth (hU2 w hw) (one_smooth M gX y (hnear w hw).2)
    rw [fderiv_sub (hs1.differentiableAt le_rfl) (hβsm.contDiffAt.differentiableAt le_rfl)]
    simp only [ContinuousLinearMap.sub_apply]
    have hp := pull_d (hU2 w hw) (one_smooth M gX y (hnear w hw).2) u v
    rw [one_d M gX y (hnear w hw).2] at hp
    set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (form M x (U w)).bilinearComp (fderiv ℝ U w) (fderiv ℝ U w)
    have hskew : ∀ s t, B s t = -B t s := fun s t =>
      form_skew M x ((chartAt E x).map_source (hnear w hw).1) _ _
    have hpull_eq : form M x (U w) (fderiv ℝ U w u) (fderiv ℝ U w v) =
        diskDensity M f w * det2 u v := by
      change B u v = _
      rw [skew_det2 hskew]
      change det2 u v * form M x (U w) (fderiv ℝ U w 1) (fderiv ℝ U w Complex.I) = _
      rw [← diskDensity_eq_form M (hfsm w) (hnear w hw).1]; ring
    linarith [hβd w u v]
  have hp0m : p0 ∈ ball p0 (2 * δ) := mem_ball_self (by positivity)
  have hp1m : p1 ∈ ball p0 (2 * δ) := Metric.mem_ball.mpr (by linarith)
  have hp2m : p2 ∈ ball p0 (2 * δ) := Metric.mem_ball.mpr (by linarith)
  have hloop0 := loop_closed hcl (convex_ball p0 (2 * δ)) isOpen_ball hp0m hp1m hp2m
  have hpull_cont : ContinuousOn (pull U (one M x)) (ball p0 (2 * δ)) := fun w hw =>
    (pull_smooth (hU2 w hw) (one_smooth M gX y (hnear w hw).2)).continuousAt.continuousWithinAt
  have hseg_eq : ∀ a b : ℂ, a ∈ ball p0 (2 * δ) → b ∈ ball p0 (2 * δ) →
      segInt (fun w => pull U (one M x) w - β w) a b =
        pathInt (one M x) (fun s => U (seg a b s)) - segInt β a b := fun a b ha hb => by
    have hgp := good_seg (convex_ball p0 (2 * δ)) ha hb
    rw [segInt_eq, pathInt_sub hgp hpull_cont hβsm.continuous.continuousOn, segInt_eq]
    congr 1
    exact (pathInt_pull (fun s hs => ((hU2 _ (hgp.mem s hs)).of_le (by norm_num)).differentiableAt le_rfl)
      (fun s _ => (seg_deriv a b s).differentiableAt)).symm
  have hloop0' : segInt (fun w => pull U (one M x) w - β w) p0 p1 +
      segInt (fun w => pull U (one M x) w - β w) p1 p2 -
      segInt (fun w => pull U (one M x) w - β w) p0 p2 = 0 := hloop0
  rw [hseg_eq p0 p1 hp0m hp1m, hseg_eq p1 p2 hp1m hp2m, hseg_eq p0 p2 hp0m hp2m] at hloop0'
  have htrans : ∀ a b : ℂ, dist a p0 < δ → dist b p0 < δ → dist b a < δ →
      edgeDiff M gX f a b =
        Fx M gX y (f a) (f b) - pathInt (one M x) (fun s => U (seg a b s)) := fun a b ha hb hba => by
    have ha_cl : a ∈ closedBall (0 : ℂ) (R₀ + 2 * δ) := hB_sub (Metric.mem_ball.mpr (by linarith))
    have hb_cl : b ∈ closedBall (0 : ℂ) (R₀ + 2 * δ) := hB_sub (Metric.mem_ball.mpr (by linarith))
    have hfay : dist (f a) y < gX.δ := (huc a ha_cl p0 hp0_cl (by linarith)).trans_le (min_le_left _ _)
    have hfba : dist (f b) (f a) < gX.δ := (huc b hb_cl a ha_cl (by linarith)).trans_le (min_le_left _ _)
    obtain ⟨H, hH⟩ := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.transfer M gX (f a) y hfay
    obtain ⟨e0, e1, ec, ed, es⟩ := edge_facts (E := E) gX (f a) (f a) (f b) (by simpa using gX.δpos) hfba
    have h1 := hH (edge (E := E) gX (f a) (f b)) ec ed es; rw [e0, e1] at h1
    have hseg_cl : ∀ s ∈ Icc (0 : ℝ) 1, seg a b s ∈ closedBall (0 : ℂ) (R₀ + 2 * δ) := fun s hs =>
      hB_sub ((convex_ball p0 (2 * δ)).add_smul_sub_mem
        (Metric.mem_ball.mpr (by linarith)) (Metric.mem_ball.mpr (by linarith)) hs)
    have hseg_df : ∀ s ∈ Icc (0 : ℝ) 1, dist (f (seg a b s)) (f a) < gX.δ₁ := fun s hs => by
      refine (huc _ (hseg_cl s hs) a ha_cl ?_).trans_le (min_le_right _ _)
      rw [seg, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have : ‖b - a‖ < δ := by rwa [← dist_eq_norm]
      linarith [mul_le_mul_of_nonneg_right hs.2 (norm_nonneg (b - a))]
    have h2 := hH (fun s => f (seg a b s))
      (fun s _ => (hfsm _).continuousAt.comp (seg_contDiff a b).continuous.continuousAt) hseg_df
      (fun s hs => by
        have hns := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target.near_source gX (f a)
          (f (seg a b s)) ((hseg_df s hs).trans_le gX.δ₁le)
        have hch : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) (gX.idx (f a))) (f (seg a b s)) :=
          (contMDiffAt_extChartAt' hns.1).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
        exact ((hch.comp (seg a b s) (hfsm _)).contDiffAt.of_le (by norm_num)).comp s
          ((seg_contDiff a b).contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))))
    simp only [seg_zero, seg_one] at h2; unfold edgeDiff Fx; linarith
  have ht01 := htrans p0 p1 (by simpa using hδpos) h10 h10
  have ht12 := htrans p1 p2 h10 h20 h21
  have ht02 := htrans p0 p2 (by simpa using hδpos) h20 h20
  unfold V3; linarith

/-- Main smooth-strip Stokes formula for `stdStripChain`. -/
theorem ev_stdStripChain_eventually
    (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    {F : ℝ × ℝ → X} (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ F)
    (hper : ∀ t s, F (t + 2 * Real.pi, s) = F (t, s))
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᶠ m in atTop,
      ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain ⟨F, hF.continuous⟩ a b))) =
        (∫ s in a..b, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (fun z : ℂ => F (z.im, z.re)) ⟨s, t⟩) +
        loopBdVal M gX m (fun t => F (t, b)) -
        loopBdVal M gX m (fun t => F (t, a)) := by
  set φ : ℝ × ℝ → ℂ := fun q => ⟨q.2, q.1⟩
  set f : ℂ → X := fun z => F (z.im, z.re)
  have hfsm : ∀ z : ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z := fun z => by
    have hsw : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun w : ℂ => (w.im, w.re)) z :=
      (Complex.imCLM.contDiff.prod Complex.reCLM.contDiff).contMDiff.contMDiffAt
    exact (hF.contMDiffAt.comp z hsw).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  set h : ℂ → ℝ := diskDensity M f
  have hh : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.2 fun z => diskDensity_contDiffAt M (hfsm z)
  set β : ℂ → ℂ →L[ℝ] ℝ := beta h
  have hβsm : ContDiff ℝ 1 β := beta_smooth hh
  have hβd : ∀ z u v : ℂ, fderiv ℝ β z u v - fderiv ℝ β z v u = h z * det2 u v := beta_d hh
  set R₀ : ℝ := max |a| |b| + 2 * Real.pi + 1
  have hR₀_mem : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) (2 * Real.pi) → q.2 ∈ Icc a b →
      φ q ∈ closedBall (0 : ℂ) R₀ := fun q h1 h2 => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖φ q‖ ≤ |q.2| + |q.1| := by
      calc ‖(⟨q.2, q.1⟩ : ℂ)‖ = ‖(q.2 : ℂ) + (q.1 : ℂ) * Complex.I‖ := by
            congr 1; apply Complex.ext <;> simp
        _ ≤ ‖(q.2 : ℂ)‖ + ‖(q.1 : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |q.2| + |q.1| := by simp
    have hq1 : |q.1| ≤ 2 * Real.pi := abs_le.mpr ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩
    have hq2 : |q.2| ≤ max |a| |b| := abs_le.mpr
      ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le a, h2.1]),
       le_trans h2.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩
    dsimp only [R₀]; linarith
  have hfc_cl : ContinuousOn f (closedBall (0 : ℂ) (R₀ + 2)) :=
    fun z _ => (hfsm z).continuousAt.continuousWithinAt
  obtain ⟨df, hdfpos, hucf⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) (R₀ + 2)).uniformContinuousOn_of_continuous hfc_cl)
    (min gX.δ gX.δ₁) (lt_min gX.δpos gX.δ₁pos)
  set δ : ℝ := min (df / 2) 1
  have hδpos : 0 < δ := lt_min (half_pos hdfpos) one_pos
  have huc : ∀ w1 ∈ closedBall (0 : ℂ) (R₀ + 2 * δ), ∀ w2 ∈ closedBall (0 : ℂ) (R₀ + 2 * δ),
      dist w1 w2 < 2 * δ → dist (f w1) (f w2) < min gX.δ gX.δ₁ := fun w1 h1 w2 h2 hd => by
    have hle : R₀ + 2 * δ ≤ R₀ + 2 := by linarith [min_le_right (df / 2) 1]
    have hdf : 2 * δ ≤ df := by linarith [min_le_left (df / 2) 1]
    exact hucf w1 (closedBall_subset_closedBall hle h1) w2 (closedBall_subset_closedBall hle h2) (by linarith)
  set box : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc a b
  have hcar_box : Carried (fun ρ : C(DeltaQ 2, ℝ × ℝ) => range ρ ⊆ box)
      (toQ 2 (stdStripChain (ContinuousMap.id (ℝ × ℝ)) a b)) := by
    have htri : ∀ p q r : ℝ × ℝ, p ∈ box → q ∈ box → r ∈ box →
        range ((stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) p q r).comp (toStd 2)) ⊆ box := by
      intro p q r hp hq hr; rintro _ ⟨w, rfl⟩
      set u := stdToFloer2 (toStd 2 w)
      have hu0 : 0 ≤ u.1 0 := (u.2.2 0).1
      have hu1 : u.1 0 ≤ u.1 1 := u.2.1 (by decide)
      have hu2 : u.1 1 ≤ 1 := (u.2.2 1).2
      change ((1 - u.1 1) * p.1 + (u.1 1 - u.1 0) * q.1 + u.1 0 * r.1,
              (1 - u.1 1) * p.2 + (u.1 1 - u.1 0) * q.2 + u.1 0 * r.2) ∈ box
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        (dsimp only; nlinarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, hr.1.1, hr.1.2,
          hp.2.1, hp.2.2, hq.2.1, hq.2.2, hr.2.1, hr.2.2])
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmem : ∀ (t s : ℝ), 0 ≤ t → t ≤ 2 * Real.pi → a ≤ s → s ≤ b → (t, s) ∈ box :=
      fun t s ht1 ht2 hs1 hs2 => ⟨⟨ht1, ht2⟩, ⟨hs1, hs2⟩⟩
    unfold stdStripChain; simp only [map_add, toQ_single]
    repeat apply Submodule.add_mem _
    all_goals
      exact Submodule.smul_of_tower_mem _ _ (carried_simplex (htri _ _ _
        (hmem _ _ (by linarith) (by linarith) (by linarith) (by linarith))
        (hmem _ _ (by linarith) (by linarith) (by linarith) (by linarith))
        (hmem _ _ (by linarith) (by linarith) (by linarith) (by linarith))))
  have hsmall := eventually_small (fun q : ℝ × ℝ => Metric.ball q (δ / 4))
    (fun _ => isOpen_ball) (fun q => ⟨q, mem_ball_self (by linarith)⟩) hcar_box
  filter_upwards [hsmall] with m hm_small
  set c2 : (CQ (ℝ × ℝ)).X 2 := Sp (ℝ × ℝ) 2 m (toQ 2 (stdStripChain (ContinuousMap.id (ℝ × ℝ)) a b))
  have hpush : stdStripChain (⟨F, hF.continuous⟩ : C(ℝ × ℝ, X)) a b =
      pushChain ⟨F, hF.continuous⟩ 2 (stdStripChain (ContinuousMap.id (ℝ × ℝ)) a b) := by
    rw [pushChain_stdStripChain]; rfl
  rw [hpush, toQ_push, Sp_natural, ev_onL]
  set W : ℝ × ℝ → ℝ × ℝ → ℝ := fun q0 q1 => segInt β (φ q0) (φ q1) + edgeDiff M gX f (φ q0) (φ q1)
  have htri_ev : ev (fun σ => valX M gX ((⟨F, hF.continuous⟩ : C(ℝ × ℝ, X)).comp σ)) c2 =
      (ev (fun e : C(DeltaQ 1, ℝ × ℝ) => W (e (vtx 1 0)) (e (vtx 1 1))) ∘ₗ dL 1) c2 := by
    refine eq_of_carried hm_small _ _ fun σ hσ => ?_
    obtain ⟨q₀, hq₀⟩ := hσ.1
    have hdist : ∀ j k : Fin 3, dist (φ (σ (vtx 2 j))) (φ (σ (vtx 2 k))) < δ := fun j k => by
      have hj : dist (σ (vtx 2 j)) q₀ < δ / 4 := hq₀ (mem_range_self _)
      have hk : dist (σ (vtx 2 k)) q₀ < δ / 4 := hq₀ (mem_range_self _)
      have hd : dist (σ (vtx 2 j)) (σ (vtx 2 k)) < δ / 2 := lt_of_le_of_lt (dist_triangle_right _ _ q₀) (by linarith)
      have h1 : |((σ (vtx 2 j)).1 - (σ (vtx 2 k)).1)| < δ / 2 := lt_of_le_of_lt (le_max_left _ _) hd
      have h2 : |((σ (vtx 2 j)).2 - (σ (vtx 2 k)).2)| < δ / 2 := lt_of_le_of_lt (le_max_right _ _) hd
      have hφ : dist (φ (σ (vtx 2 j))) (φ (σ (vtx 2 k))) ≤
          |((σ (vtx 2 j)).2 - (σ (vtx 2 k)).2)| + |((σ (vtx 2 j)).1 - (σ (vtx 2 k)).1)| := by
        rw [dist_eq_norm, show φ (σ (vtx 2 j)) - φ (σ (vtx 2 k)) =
            (((σ (vtx 2 j)).2 - (σ (vtx 2 k)).2 : ℝ) : ℂ) + (((σ (vtx 2 j)).1 - (σ (vtx 2 k)).1 : ℝ) : ℂ) * Complex.I
            from Complex.ext (by simp [φ]) (by simp [φ])]
        exact (norm_add_le _ _).trans_eq (by
          simp only [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs])
      linarith
    rw [ev_simplex, LinearMap.comp_apply, ev_dL2]
    have h0box : σ (vtx 2 0) ∈ box := hσ.2 (mem_range_self _)
    have hcob := strip_triangle_coboundary M gX hδpos hfsm hβsm hβd huc
      (hR₀_mem _ h0box.1 h0box.2) (hdist 1 0) (hdist 2 0) (hdist 2 1)
    change V3 M gX (f (φ (σ (vtx 2 0)))) (f (φ (σ (vtx 2 1)))) (f (φ (σ (vtx 2 2)))) =
      W (σ (vtx 2 1)) (σ (vtx 2 2)) - W (σ (vtx 2 0)) (σ (vtx 2 2)) + W (σ (vtx 2 0)) (σ (vtx 2 1))
    dsimp only [W]; linarith
  rw [htri_ev, LinearMap.comp_apply]
  have hd_eq : dL 1 c2 =
      onL 1 (horizMap b) (Sp ℝ 1 m (toQ 1 loopChainRaw)) -
      onL 1 (horizMap a) (Sp ℝ 1 m (toQ 1 loopChainRaw)) +
      onL 1 (vertMap 0) (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex a b) 1))) -
      onL 1 (vertMap (2 * Real.pi)) (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex a b) 1))) := by
    dsimp only [c2]
    rw [Sp_d, toQ_boundary, boundary_stdStripChain_id]
    simp only [map_add, map_sub, toQ_push, Sp_natural]
  rw [hd_eq]
  simp only [map_add, map_sub, ev_onL, ContinuousMap.comp_apply]
  have hsplit : ∀ (g : C(ℝ, ℝ × ℝ)) (c1 : (CQ ℝ).X 1),
      ev (fun e : C(DeltaQ 1, ℝ) => W (g (e (vtx 1 0))) (g (e (vtx 1 1)))) c1 =
      ev (fun e : C(DeltaQ 1, ℝ) => segInt β (φ (g (e (vtx 1 0)))) (φ (g (e (vtx 1 1))))) c1 +
      ev (fun e : C(DeltaQ 1, ℝ) => edgeDiff M gX f (φ (g (e (vtx 1 0)))) (φ (g (e (vtx 1 1))))) c1 := by
    intro g c1; rw [← LinearMap.add_apply]
    refine eq_of_carried (carried_any c1) _ _ fun e _ => by simp [ev_simplex, W]
  rw [hsplit (horizMap b), hsplit (horizMap a), hsplit (vertMap 0), hsplit (vertMap (2 * Real.pi))]
  have hvert_cancel :
      ev (fun e : C(DeltaQ 1, ℝ) =>
        edgeDiff M gX f (φ (vertMap (2 * Real.pi) (e (vtx 1 0))))
          (φ (vertMap (2 * Real.pi) (e (vtx 1 1)))))
        (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex a b) 1))) =
      ev (fun e : C(DeltaQ 1, ℝ) =>
        edgeDiff M gX f (φ (vertMap 0 (e (vtx 1 0)))) (φ (vertMap 0 (e (vtx 1 1)))))
        (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex a b) 1))) := by
    refine congrArg (fun fn => ev fn _) (funext fun e => ?_)
    unfold edgeDiff
    have h0 : f (φ (vertMap (2 * Real.pi) (e (vtx 1 0)))) = f (φ (vertMap 0 (e (vtx 1 0)))) := by
      simpa [f, φ, vertMap] using hper 0 (e (vtx 1 0))
    have h1 : f (φ (vertMap (2 * Real.pi) (e (vtx 1 1)))) = f (φ (vertMap 0 (e (vtx 1 1)))) := by
      simpa [f, φ, vertMap] using hper 0 (e (vtx 1 1))
    have hseg : ∀ r : ℝ,
        f (seg (φ (vertMap (2 * Real.pi) (e (vtx 1 0)))) (φ (vertMap (2 * Real.pi) (e (vtx 1 1)))) r) =
        f (seg (φ (vertMap 0 (e (vtx 1 0)))) (φ (vertMap 0 (e (vtx 1 1)))) r) := fun r => by
      dsimp only [f]
      rw [show (seg (φ (vertMap (2 * Real.pi) (e (vtx 1 0)))) (φ (vertMap (2 * Real.pi) (e (vtx 1 1)))) r).im =
          0 + 2 * Real.pi by simp [seg, φ, vertMap, Complex.real_smul],
        show (seg (φ (vertMap 0 (e (vtx 1 0)))) (φ (vertMap 0 (e (vtx 1 1)))) r).im = 0 by
          simp [seg, φ, vertMap, Complex.real_smul],
        show (seg (φ (vertMap (2 * Real.pi) (e (vtx 1 0)))) (φ (vertMap (2 * Real.pi) (e (vtx 1 1)))) r).re =
          (seg (φ (vertMap 0 (e (vtx 1 0)))) (φ (vertMap 0 (e (vtx 1 1)))) r).re by
          simp [seg, φ, vertMap, Complex.real_smul], hper]
    simp only [h0, h1, hseg]
  have hhoriz_ed : ∀ c : ℝ,
      ev (fun e : C(DeltaQ 1, ℝ) => edgeDiff M gX f (φ (horizMap c (e (vtx 1 0)))) (φ (horizMap c (e (vtx 1 1)))))
        (Sp ℝ 1 m (toQ 1 loopChainRaw)) = loopBdVal M gX m (fun t => F (t, c)) := fun c => by
    unfold loopBdVal
    exact congrArg (fun fn => ev fn _) (funext fun e => edgeDiff_horiz M gX F c _ _)
  have hhoriz_seg : ∀ c : ℝ,
      ev (fun e : C(DeltaQ 1, ℝ) => segInt β (φ (horizMap c (e (vtx 1 0)))) (φ (horizMap c (e (vtx 1 1)))))
        (Sp ℝ 1 m (toQ 1 loopChainRaw)) = ∫ t in (0 : ℝ)..(2 * Real.pi), β ⟨c, t⟩ Complex.I := fun c => by
    have hψ : Continuous (fun t : ℝ => β ⟨c, t⟩ Complex.I) :=
      (hβsm.continuous.comp (by
        rw [show Complex.mk c = fun (t : ℝ) => (c : ℂ) + (t : ℂ) * Complex.I from
          funext fun t => Complex.ext (by simp) (by simp)]
        exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).clm_apply continuous_const
    rw [show (fun e : C(DeltaQ 1, ℝ) => segInt β (φ (horizMap c (e (vtx 1 0)))) (φ (horizMap c (e (vtx 1 1))))) =
        (fun e : C(DeltaQ 1, ℝ) => ∫ t in (e (vtx 1 0))..(e (vtx 1 1)), β ⟨c, t⟩ Complex.I) from
        funext fun e => segInt_horiz β c _ _]
    unfold loopChainRaw; simp only [map_add, map_sub, ev_intervalIntegral_subdiv hψ]
    rw [intervalIntegral.integral_symm (4 * Real.pi / 3) (2 * Real.pi), sub_neg_eq_add,
      intervalIntegral.integral_add_adjacent_intervals (hψ.intervalIntegrable _ _) (hψ.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hψ.intervalIntegrable _ _) (hψ.intervalIntegrable _ _)]
  have hvert_seg : ∀ c : ℝ,
      ev (fun e : C(DeltaQ 1, ℝ) => segInt β (φ (vertMap c (e (vtx 1 0)))) (φ (vertMap c (e (vtx 1 1)))))
        (Sp ℝ 1 m (toQ 1 (Finsupp.single (segSimplex a b) 1))) = ∫ s in a..b, β ⟨s, c⟩ 1 := fun c => by
    have hψ : Continuous (fun s : ℝ => β ⟨s, c⟩ 1) :=
      (hβsm.continuous.comp (by
        rw [show (fun s : ℝ => (⟨s, c⟩ : ℂ)) = fun (s : ℝ) => (s : ℂ) + (c : ℂ) * Complex.I from
          funext fun s => Complex.ext (by simp) (by simp)]
        exact Complex.continuous_ofReal.add continuous_const)).clm_apply continuous_const
    rw [show (fun e : C(DeltaQ 1, ℝ) => segInt β (φ (vertMap c (e (vtx 1 0)))) (φ (vertMap c (e (vtx 1 1))))) =
        (fun e : C(DeltaQ 1, ℝ) => ∫ s in (e (vtx 1 0))..(e (vtx 1 1)), β ⟨s, c⟩ 1) from
        funext fun e => segInt_vert β c _ _, ev_intervalIntegral_subdiv hψ]
  rw [hvert_cancel, hhoriz_ed b, hhoriz_ed a, hhoriz_seg b, hhoriz_seg a, hvert_seg 0, hvert_seg (2 * Real.pi)]
  have hgr := green_rect_beta hh hab; dsimp only [β, h] at hgr ⊢; linarith

end Stokes

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes
end
