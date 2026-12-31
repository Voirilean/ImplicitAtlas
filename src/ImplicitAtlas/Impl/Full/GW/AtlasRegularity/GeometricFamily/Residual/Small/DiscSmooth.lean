import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscSmoothHelpers

/-! Removable singularity of `g.c.cyl 0 j b` on a small disc around `0`. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Topology Filter
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
set_option maxHeartbeats 800000
/-- Removable singularity for `g.c.cyl 0 j b` on a small disc around `0`. -/
theorem cyl_disc_extend {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < 1 ∧ ∃ φ₀ : ℂ → g.D.Riem 0,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ₀ (Metric.ball (0 : ℂ) r₁) ∧
      (g.D.norm 0).ν (φ₀ 0) = g.c.pair 0 j 0 ∧
      ∀ y : PlaneCoord, -Real.log r₁ < y 1 → g.c.cyl 0 j b y = φ₀ (disc y) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbase_inv : LeftInvOn g.D.inv g.D.base g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcore := hg.2.1.2 0 hp0
  have hnode := hg.2.2.1.2 0 hp0
  have hcyl_smooth := (hnode.2.2 j).2.2.2 b |>.1
  have hcyl_prop := (hnode.2.2 j).2.2.2 b |>.2
  let φ : ℂ → g.D.Riem 0 := fun z =>
    g.c.cyl 0 j b (plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi)))
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  have hwide_of_pos : ∀ {y : PlaneCoord}, 0 < y 1 → y ∈ wide (0 : ℂ) := fun hy =>
    ⟨by linarith, Or.inl rfl⟩
  have hcyl_eq_φ : ∀ {y : PlaneCoord}, 0 < y 1 → g.c.cyl 0 j b y = φ (disc y) := by
    intro y hy
    have hyw : y ∈ wide (0 : ℂ) := hwide_of_pos hy
    have hdy_ne : disc y ≠ 0 := by rw [← norm_pos_iff, norm_disc]; exact Real.exp_pos _
    let y' : PlaneCoord := plane (-Real.log ‖disc y‖) (-Complex.arg (disc y) / (2 * Real.pi))
    have hy'1 : y' 1 = y 1 := by
      dsimp only [y']; rw [plane_apply_one, norm_disc, Real.log_exp, neg_neg]
    have hy'w : y' ∈ wide (0 : ℂ) := by
      rw [wide, mem_setOf_eq, hy'1]; exact ⟨by linarith, Or.inl rfl⟩
    have hdisc_y' : disc y' = disc y := disc_plane_log_arg hdy_ne
    have hbox_eq : box (0 : ℂ) b y' = box (0 : ℂ) b y := by simp [box, hdisc_y']
    have hend1 := (hcyl_prop y hyw).1
    have hend2 := (hcyl_prop y' hy'w).1
    have hreg := (hcyl_prop y hyw).2.1
    refine (g.D.norm 0).unique_lift _ _ hreg ?_
    change g.c.endPt 0 j b y = g.c.endPt 0 j b y'
    rw [hend1, hend2]; simp only [h0j, hbox_eq]
  have hνφ : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      (g.D.norm 0).ν (φ z) = g.c.pair 0 j (if b then (z, 0) else (0, z)) := by
    intro z ⟨hz1, hz0⟩
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnorm_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz1
    let y : PlaneCoord := plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))
    have hy1 : 0 < y 1 := by
      dsimp only [y]; rw [plane_apply_one]; linarith [Real.log_neg hnorm_pos hnorm_lt]
    have h1 := (hcyl_prop y (hwide_of_pos hy1)).1
    have hdisc_y : disc y = z := disc_plane_log_arg hz0
    have hbox : box (0 : ℂ) b y = if b then (z, 0) else (0, z) := by
      simp only [box, hdisc_y, zero_div]
    change g.c.endPt 0 j b y = _
    rw [h1]; simp only [h0j, hbox]
  have hφ_local : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z₀ ∧
      let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀
      ∀ v : ℂ, L (Complex.I * v) = Complex.I * L v := by
    intro z₀ ⟨hz₀1, hz₀0⟩
    have hnorm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
    have hnorm_lt : ‖z₀‖ < 1 := by simpa [Metric.mem_ball] using hz₀1
    let y₀ : PlaneCoord := plane (-Real.log ‖z₀‖) (-Complex.arg z₀ / (2 * Real.pi))
    have hy₀1 : 0 < y₀ 1 := by
      dsimp only [y₀]; rw [plane_apply_one]; linarith [Real.log_neg hnorm_pos hnorm_lt]
    have hdisc_y₀ : disc y₀ = z₀ := disc_plane_log_arg hz₀0
    let divz : ℂ → ℂ := fun w => w / z₀
    let ψ : ℂ → PlaneCoord := fun w => y₀ + discLogInvCLM (Complex.log (divz w))
    have hψ_at : ψ z₀ = y₀ := by simp [ψ, divz, div_self hz₀0]
    have hlog_slit : divz z₀ ∈ Complex.slitPlane := by
      change z₀ / z₀ ∈ Complex.slitPlane; rw [div_self hz₀0]; exact Complex.one_mem_slitPlane
    have hlog_smooth : ContDiffAt ℝ ∞ (Complex.log ∘ divz) z₀ := by
      have hdiv : ContDiffAt ℂ ∞ divz z₀ := contDiffAt_id.div_const z₀
      have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
        (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
      have hlog : ContDiffAt ℂ ∞ Complex.log (divz z₀) :=
        (hlog_diff.contDiffOn Complex.isOpen_slitPlane).contDiffAt
          (Complex.isOpen_slitPlane.mem_nhds hlog_slit)
      exact (hlog.comp z₀ hdiv).restrict_scalars ℝ
    have hψ_smooth : ContDiffAt ℝ ∞ ψ z₀ :=
      contDiffAt_const.add (discLogInvCLM.contDiff.contDiffAt.comp z₀ hlog_smooth)
    have hopen_wide : IsOpen (wide (0 : ℂ)) := by
      have : wide (0 : ℂ) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} := by ext y; simp [wide]
      rw [this]
      exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hopen_pos : IsOpen {y : PlaneCoord | (0 : ℝ) < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hφ_eq_near : φ =ᶠ[𝓝 z₀] (fun w => g.c.cyl 0 j b (ψ w)) := by
      have h1 : ∀ᶠ w in 𝓝 z₀, 0 < (ψ w) 1 :=
        hψ_smooth.continuousAt.eventually (hopen_pos.mem_nhds (by rwa [hψ_at]))
      have h2 : ∀ᶠ w in 𝓝 z₀, w ≠ 0 := isOpen_ne.mem_nhds hz₀0
      filter_upwards [h1, h2] with w hw1 hw0
      have hdw : disc (ψ w) = w := by
        rw [disc_eq_exp, map_add, discLogCLM_comp_inv, Complex.exp_add, ← disc_eq_exp,
          hdisc_y₀, Complex.exp_log (div_ne_zero hw0 hz₀0), mul_div_cancel₀ _ hz₀0]
      conv_lhs => rw [← hdw]
      exact (hcyl_eq_φ hw1).symm
    have hcomp_smooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => g.c.cyl 0 j b (ψ w)) z₀ :=
      (hcyl_smooth.contMDiffAt (hopen_wide.mem_nhds (by rw [hψ_at]; exact hwide_of_pos hy₀1))).comp
        z₀ hψ_smooth.contMDiffAt
    refine ⟨hcomp_smooth.congr_of_eventuallyEq hφ_eq_near, fun v => ?_⟩
    have hmf_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b ∘ ψ) z₀ := hφ_eq_near.mfderiv_eq
    have hmd_cyl : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b) (ψ z₀) :=
      (hcyl_smooth.contMDiffAt (hopen_wide.mem_nhds (by rw [hψ_at]; exact hwide_of_pos hy₀1))).mdifferentiableAt (by simp)
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ z₀ :=
      hψ_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hchain := mfderiv_comp z₀ hmd_cyl hmd_ψ
    have hlog_deriv : HasDerivAt (Complex.log ∘ divz) (z₀⁻¹) z₀ := by
      have h1 : HasDerivAt divz (1 / z₀) z₀ := (hasDerivAt_id z₀).div_const z₀
      simpa [divz, div_self hz₀0] using (Complex.hasDerivAt_log hlog_slit).comp z₀ h1
    have hψ_fderiv : HasFDerivAt ψ
        (discLogInvCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z₀⁻¹).restrictScalars ℝ)) z₀ := by
      have h1 := hlog_deriv.hasFDerivAt.restrictScalars ℝ
      exact ((hasFDerivAt_const y₀ z₀).add (discLogInvCLM.hasFDerivAt.comp z₀ h1)).congr_fderiv
        (by ext u; simp)
    have hmd_ψ_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ z₀ =
        discLogInvCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z₀⁻¹).restrictScalars ℝ) := by
      rw [mfderiv_eq_fderiv, hψ_fderiv.fderiv]
    let D : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b) y₀
    have hcr : D (planeDir 0) = (2 * Real.pi) • (Complex.I * D (planeDir 1)) :=
      (hcyl_prop y₀ (hwide_of_pos hy₀1)).2.2.2.1
    have hD_inv_I : ∀ u : ℂ, D (discLogInvCLM (Complex.I * u)) = Complex.I * D (discLogInvCLM u) := by
      intro u
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have hpiC : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
      have h1 : discLogInvCLM (Complex.I * u) = (-(u.re / (2 * Real.pi))) • planeDir 0 + u.im • planeDir 1 := by
        simp [discLogInvCLM, div_eq_mul_inv]; ring_nf
      have h2 : discLogInvCLM u = (-(u.im / (2 * Real.pi))) • planeDir 0 + (-u.re) • planeDir 1 := by
        simp [discLogInvCLM, div_eq_mul_inv]; ring_nf
      rw [h1, h2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hcr]
      simp only [Complex.real_smul, mul_add]
      push_cast; field_simp [hpiC]; ring_nf; rw [Complex.I_sq]; ring
    have heval : ∀ u : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀ u = D (discLogInvCLM (u * z₀⁻¹)) := by
      intro u; rw [hmf_eq, hchain]; dsimp only [ContinuousLinearMap.comp_apply]; rw [hmd_ψ_eq, hψ_at]; rfl
    exact (heval (Complex.I * v)).trans (by rw [mul_assoc, hD_inv_I, ← heval v]; rfl)
  have hφ_cont : ContinuousOn φ (Metric.ball (0 : ℂ) 1 \ {0}) := fun z hz =>
    (hφ_local z hz).1.continuousAt.continuousWithinAt
  let q₀ : g.D.C 0 := g.c.pair 0 j 0
  have hq₀_sing : q₀.val ∉ g.D.reg := (hnode.1 q₀).mpr ⟨j, rfl, rfl⟩
  obtain ⟨z₁, z₂, hz₁₂, hlifts⟩ := (g.D.norm 0).two_lifts q₀ hq₀_sing
  -- Every point outside `{z₁, z₂}` has an open neighborhood disjoint from `φ '' (ball 0 r \ {0})`
  have hsep_pt : ∀ x : g.D.Riem 0, x ≠ z₁ → x ≠ z₂ →
      ∃ V : Set (g.D.Riem 0), IsOpen V ∧ x ∈ V ∧
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, φ z ∉ V := by
    intro x hx1 hx2
    have hx_ne : (g.D.norm 0).ν x ≠ q₀ := fun h => by
      rcases (hlifts x).mp h with rfl | rfl <;> contradiction
    by_cases hx_j : (g.D.norm 0).ν x ∈ g.c.pair 0 j '' ann (0 : ℂ) 2
    · rcases hx_j with ⟨w, hw_ann, hw_eq⟩
      have hw_ne : w ≠ 0 := fun h => hx_ne (by rw [← hw_eq, h])
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let O : Set (g.D.Riem 0) := (g.D.norm 0).ν ⁻¹' (g.c.pair 0 j '' ann (0 : ℂ) 2)
      have hO_open : IsOpen O := (hnode.2.2 j).2.1.preimage (g.D.norm 0).continuous
      have hxO : x ∈ O := ⟨w, hw_ann, hw_eq⟩
      let F : g.D.Riem 0 → ℂ × ℂ := fun y => g.c.xy j ((g.D.norm 0).ν y).val
      have hF_cont : ContinuousOn F O := by
        have hxy_cont := (hg.2.2.1.1 j).1.continuousOn
        refine hxy_cont.comp (continuous_subtype_val.comp (g.D.norm 0).continuous).continuousOn ?_
        rintro y ⟨u, hu, huy⟩
        exact ⟨0, hp0, u, hu, congrArg Subtype.val huy⟩
      have hFx : F x = w := by
        simp only [F, ← hw_eq]
        exact (hnode.2.2 j).2.2.1 w hw_ann
      have hV_open : IsOpen (O ∩ F ⁻¹' {u : ℂ × ℂ | ‖w‖ / 2 < ‖u‖}) :=
        hF_cont.isOpen_inter_preimage hO_open (isOpen_lt continuous_const continuous_norm)
      refine ⟨O ∩ F ⁻¹' {u : ℂ × ℂ | ‖w‖ / 2 < ‖u‖}, hV_open,
        ⟨hxO, by rw [mem_preimage, mem_setOf_eq, hFx]; linarith⟩, min (‖w‖ / 2) (1 / 2),
        lt_min (half_pos hw_pos) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num), fun z ⟨hzr, hz0⟩ ⟨_, hFz⟩ => ?_⟩
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
        ⟨Metric.ball_subset_ball ((min_le_right _ _).trans (by norm_num)) hzr, hz0⟩
      have hz_lt : ‖z‖ < ‖w‖ / 2 := (by simpa [Metric.mem_ball] using hzr : ‖z‖ < _).trans_le (min_le_left _ _)
      have hwz : (if b then (z, (0 : ℂ)) else ((0 : ℂ), z)) ∈ ann (0 : ℂ) 2 := by
        have hz2 : ‖z‖ < 2 := by linarith [show ‖z‖ < 1 by simpa [Metric.mem_ball] using hz1.1]
        cases b <;> simp [ann, ← Complex.norm_eq_abs, hz2]
      have hFφ : F (φ z) = if b then (z, 0) else (0, z) := by
        simp only [F, hνφ z hz1]; exact (hnode.2.2 j).2.2.1 _ hwz
      have hnormF : ‖F (φ z)‖ = ‖z‖ := by rw [hFφ]; cases b <;> simp [Prod.norm_def]
      linarith [show ‖w‖ / 2 < ‖F (φ z)‖ from hFz]
    · by_cases hx_mid : (g.D.norm 0).ν x ∈ g.c.middle 0 (Real.exp (-1 / 4))
      · rcases hx_mid with ⟨l, w, hw, hwl⟩
        have hw2 : w ∈ ann (0 : ℂ) 2 :=
          ⟨hw.1, hw.2.1.trans (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) / 4 ≤ 0)]),
           hw.2.2.trans (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) / 4 ≤ 0)])⟩
        have hlj : l ≠ j := fun h => by subst h; exact hx_j ⟨w, hw2, hwl⟩
        let V : Set (g.D.Riem 0) := (g.D.norm 0).ν ⁻¹' (g.c.pair 0 l '' ann (0 : ℂ) 2)
        have hV_open : IsOpen V := (hnode.2.2 l).2.1.preimage (g.D.norm 0).continuous
        refine ⟨V, hV_open, ⟨w, hw2, hwl⟩, 1 / 2, by norm_num, by norm_num, fun z ⟨hzr, hz0⟩ hφV => ?_⟩
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
          ⟨Metric.ball_subset_ball (by norm_num) hzr, hz0⟩
        have hwz : (if b then (z, (0 : ℂ)) else ((0 : ℂ), z)) ∈ ann (0 : ℂ) 2 := by
          have hz2 : ‖z‖ < 2 := by linarith [show ‖z‖ < 1 by simpa [Metric.mem_ball] using hz1.1]
          cases b <;> simp [ann, ← Complex.norm_eq_abs, hz2]
        exact Set.disjoint_left.mp (hnode.2.1 l j hlj) hφV ⟨_, hwz, (hνφ z hz1).symm⟩
      · obtain ⟨i, u, hu1, hui⟩ := hcore.2.1 hx_mid
        let U_d := g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)
        let V : Set (g.D.Riem 0) := (fun y => ((g.D.norm 0).ν y).val) ⁻¹' U_d
        have hV_open : IsOpen V := (hg.2.1.1 i).1.preimage (continuous_subtype_val.comp (g.D.norm 0).continuous)
        have hxV : x ∈ V :=
          ⟨(0, u), ⟨hp0, Metric.ball_subset_ball (by norm_num) hu1⟩, congrArg Subtype.val hui⟩
        refine ⟨V, hV_open, hxV, Real.exp (-1), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num),
          fun z ⟨hzr, hz0⟩ hφV => ?_⟩
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
          ⟨Metric.ball_subset_ball (Real.exp_le_one_iff.mpr (by norm_num)) hzr, hz0⟩
        rcases hφV with ⟨⟨p, w⟩, ⟨hpΩ, hw2⟩, hval⟩
        dsimp only at hpΩ hw2
        have hbase_eq : g.D.base p = g.D.base 0 := by
          have h1 : g.D.S.P.F.proj (g.c.pos p i w).val = g.D.base p := (g.c.pos p i w).property
          have h2 : g.D.S.P.F.proj ((g.D.norm 0).ν (φ z)).val = g.D.base 0 := ((g.D.norm 0).ν (φ z)).property
          rw [← h1, ← h2]; exact congrArg g.D.S.P.F.proj hval
        have hp_eq : p = 0 := by rw [← hbase_inv hpΩ, ← hbase_inv hp0, hbase_eq]
        subst hp_eq
        have hφ_disk : (g.D.norm 0).ν (φ z) ∈ g.c.disks 0 2 := ⟨i, w, hw2, Subtype.ext hval⟩
        have hz_exp : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball] using hzr
        have hφ_mid : (g.D.norm 0).ν (φ z) ∈ g.c.middle 0 (Real.exp (-1)) :=
          ⟨j, if b then (z, 0) else (0, z),
            by cases b <;> simp [ann, ← Complex.norm_eq_abs, hz_exp, Real.exp_pos], (hνφ z hz1).symm⟩
        exact Set.disjoint_left.mp hcore.2.2.1 hφ_disk hφ_mid
  have hclosed_img : ∀ W : Set (g.D.Riem 0), IsOpen W → z₁ ∈ W → z₂ ∈ W →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r \ {0}, φ z ∈ W := by
    intro W hW hz₁W hz₂W
    have hKcpt : IsCompact (Wᶜ : Set (g.D.Riem 0)) := hW.isClosed_compl.isCompact
    choose V hV_open hxV r hr_pos hr_lt hdisj_r using fun x (hx : x ∈ Wᶜ) =>
      hsep_pt x (fun h => hx (h ▸ hz₁W)) (fun h => hx (h ▸ hz₂W))
    obtain ⟨t, ht_cov⟩ := hKcpt.elim_finite_subcover (fun x : ↥(Wᶜ) => V x.1 x.2)
      (fun x => hV_open x.1 x.2) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩)
    let S : Finset ℝ := insert (1 / 2 : ℝ) (t.image fun x => r x.1 x.2)
    let R : ℝ := S.inf' (Finset.insert_nonempty _ _) id
    have hR_pos : 0 < R := (Finset.lt_inf'_iff _).mpr fun s hs => by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · norm_num
      · rcases Finset.mem_image.mp hs' with ⟨x, _, rfl⟩; exact hr_pos x.1 x.2
    have hR_le_half : R ≤ 1 / 2 := Finset.inf'_le id (Finset.mem_insert_self _ _)
    refine ⟨R, hR_pos, by linarith, fun z ⟨hzR, hz0⟩ => ?_⟩
    by_contra hnotW
    rcases mem_iUnion₂.mp (ht_cov hnotW) with ⟨x, hxt, hxVx⟩
    have hR_le_rx : R ≤ r x.1 x.2 := Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxt))
    exact hdisj_r x.1 x.2 z ⟨Metric.ball_subset_ball hR_le_rx hzR, hz0⟩ hxVx
  obtain ⟨U₁, U₂, hU₁, hU₂, hz₁U₁, hz₂U₂, hdisj⟩ := t2_separation hz₁₂
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hr₀_mem⟩ := hclosed_img (U₁ ∪ U₂) (hU₁.union hU₂)
    (Or.inl hz₁U₁) (Or.inr hz₂U₂)
  have hconn : IsConnected (φ '' (Metric.ball (0 : ℂ) r₀ \ {0})) :=
    (isConnected_punctured_ball hr₀_pos).image φ
      (hφ_cont.mono (Set.diff_subset_diff_left (Metric.ball_subset_ball hr₀_lt.le)))
  have hsub_union : φ '' (Metric.ball (0 : ℂ) r₀ \ {0}) ⊆ U₁ ∪ U₂ := by
    rintro _ ⟨z, hz, rfl⟩; exact hr₀_mem z hz
  have hchoice : (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, φ z ∈ U₁) ∨
      (∀ z ∈ Metric.ball (0 : ℂ) r₀ \ {0}, φ z ∈ U₂) := by
    rcases hconn.isPreconnected.subset_or_subset hU₁ hU₂ hdisj hsub_union with h1 | h2
    · exact Or.inl fun z hz => h1 ⟨z, hz, rfl⟩
    · exact Or.inr fun z hz => h2 ⟨z, hz, rfl⟩
  have hlimit : ∃ p₀ : g.D.Riem 0, (g.D.norm 0).ν p₀ = q₀ ∧
      Tendsto φ (𝓝[≠] (0 : ℂ)) (𝓝 p₀) := by
    rcases hchoice with h1 | h2
    · refine ⟨z₁, (hlifts z₁).mpr (Or.inl rfl), tendsto_nhds.mpr fun V hV hz₁V => ?_⟩
      obtain ⟨r', hr'_pos, _, hr'_mem⟩ := hclosed_img (V ∪ U₂) (hV.union hU₂)
        (Or.inl hz₁V) (Or.inr hz₂U₂)
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr₀_pos hr'_pos)] with z hz hz0
      rcases hr'_mem z ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hz0⟩ with hv | hu2
      · exact hv
      · exact absurd hu2 (Set.disjoint_left.mp hdisj
          (h1 z ⟨Metric.ball_subset_ball (min_le_left _ _) hz, hz0⟩))
    · refine ⟨z₂, (hlifts z₂).mpr (Or.inr rfl), tendsto_nhds.mpr fun V hV hz₂V => ?_⟩
      obtain ⟨r', hr'_pos, _, hr'_mem⟩ := hclosed_img (U₁ ∪ V) (hU₁.union hV)
        (Or.inl hz₁U₁) (Or.inr hz₂V)
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr₀_pos hr'_pos)] with z hz hz0
      rcases hr'_mem z ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hz0⟩ with hu1 | hv
      · exact absurd hu1 (Set.disjoint_right.mp hdisj
          (h2 z ⟨Metric.ball_subset_ball (min_le_left _ _) hz, hz0⟩))
      · exact hv
  obtain ⟨p₀, hνp₀, hφ_tendsto⟩ := hlimit
  let φ₀ : ℂ → g.D.Riem 0 := Function.update φ 0 p₀
  have hφ₀0 : φ₀ 0 = p₀ := by simp [φ₀]
  have hφ₀_cont0 : ContinuousAt φ₀ 0 := by
    rw [ContinuousAt, hφ₀0]
    refine tendsto_nhds.mpr fun s hs hs0 => ?_
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z ∈ s := hφ_tendsto (hs.mem_nhds hs0)
    filter_upwards [eventually_nhdsWithin_iff.mp h1] with z hz
    by_cases h : z = 0
    · subst h; simpa [φ₀] using hs0
    · simpa [φ₀, h] using hz h
  let e := chartAt ℂ p₀
  obtain ⟨r₁', hr₁'_pos, hr₁'_mem⟩ := Metric.eventually_nhds_iff.mp
    (hφ₀_cont0 (e.open_source.mem_nhds (by rw [hφ₀0]; exact mem_chart_source ℂ p₀)))
  let r₁ : ℝ := min r₁' (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₁'_pos (by norm_num)
  have hr₁_lt : r₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hφ₀_src : ∀ z ∈ Metric.ball (0 : ℂ) r₁, φ₀ z ∈ e.source := fun z hz =>
    hr₁'_mem ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
  let ψ : ℂ → ℂ := e ∘ φ₀
  have hψ_cont0 : ContinuousAt ψ 0 :=
    (e.continuousAt (by rw [hφ₀0]; exact mem_chart_source ℂ p₀)).comp hφ₀_cont0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r₁ \ {0}) := by
    intro z ⟨hzr₁, hz0⟩
    have hz0' : z ≠ 0 := hz0
    have hloc := hφ_local z ⟨Metric.ball_subset_ball hr₁_lt.le hzr₁, hz0⟩
    let ez := chartAt ℂ (φ z)
    have hφz_ez : φ z ∈ ez.source := mem_chart_source ℂ (φ z)
    have hφz_e : φ z ∈ e.source := by
      have h := hφ₀_src z hzr₁; dsimp only [φ₀] at h; rwa [Function.update_of_ne hz0'] at h
    have hψ_eq : ψ =ᶠ[𝓝 z] fun w => (e ∘ ez.symm) (ez (φ w)) := by
      filter_upwards [isOpen_ne.mem_nhds hz0',
        hloc.1.continuousAt (ez.open_source.mem_nhds hφz_ez)] with w hw0 hw_ez
      simp only [ψ, Function.comp_apply, φ₀, Function.update_of_ne hw0, ez.left_inv hw_ez]
    have hchart_fderiv : HasFDerivAt (ez ∘ φ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) z := by
      have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z := hloc.1.mdifferentiableAt (by simp)
      simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, hasFDerivWithinAt_univ, Function.comp_def, ez]
        using hmd.hasMFDerivAt.2
    have hcomp1 : DifferentiableAt ℂ (ez ∘ φ) z :=
      differentiableAt_complex_of_real_fderiv hchart_fderiv hloc.2
    have htrans_raw :=
      ((contDiffGroupoid ω 𝓘(ℂ, ℂ)).compatible (chart_mem_atlas ℂ (φ z)) (chart_mem_atlas ℂ p₀)).1
    have htrans : ContDiffOn ℂ ω (e ∘ ez.symm) (ez.symm.trans e).source := by
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_def, ez, e] using htrans_raw
    have htrans_mem : ez (φ z) ∈ (ez.symm.trans e).source :=
      ⟨ez.map_source hφz_ez, by change ez.symm (ez (φ z)) ∈ e.source; rw [ez.left_inv hφz_ez]; exact hφz_e⟩
    have hcomp2 : DifferentiableAt ℂ (e ∘ ez.symm) (ez (φ z)) :=
      (htrans.differentiableOn (by simp)).differentiableAt ((ez.symm.trans e).open_source.mem_nhds htrans_mem)
    exact ((hcomp2.comp z hcomp1).congr_of_eventuallyEq hψ_eq).differentiableWithinAt
  have hψ_holo : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r₁) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds (0 : ℂ) hr₁_pos)).mp
      ⟨hψ_diff, hψ_cont0⟩
  have hψ_smooth : ContDiffOn ℝ ∞ ψ (Metric.ball (0 : ℂ) r₁) :=
    (hψ_holo.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have hφ₀_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ₀ (Metric.ball (0 : ℂ) r₁) :=
    (contMDiffOn_chart_symm.comp hψ_smooth.contMDiffOn fun z hz => e.map_source (hφ₀_src z hz)).congr
      fun z hz => (e.left_inv (hφ₀_src z hz)).symm
  refine ⟨r₁, hr₁_pos, hr₁_lt, φ₀, hφ₀_smooth, ?_, fun y hy => ?_⟩
  · dsimp only [φ₀]; rw [Function.update_self]; exact hνp₀
  · have hy0 : 0 < y 1 := by linarith [Real.log_neg hr₁_pos hr₁_lt]
    have hdy0 : disc y ≠ 0 := by rw [← norm_pos_iff, norm_disc]; exact Real.exp_pos _
    rw [hcyl_eq_φ hy0]; dsimp only [φ₀]; rw [Function.update_of_ne hdy0]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
