import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FormExtCore
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.EndInvert

/-!
# Local polar inversion on neck/end annuli

Constructs a local smooth map `ψ : PlaneCoord → PlaneCoord` inverting `g.c.cyl p j b`
around any regular point in `g.c.middle p (Real.exp (-1 / 4))` via `Real.log` and `Real.arctan`.
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

private lemma disc_eq_exp_polar (y : PlaneCoord) :
    disc y = Complex.exp ((-(y 1 : ℝ) : ℂ) - ((2 * Real.pi * y 0 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [disc, endToDisc, Complex.exp_re, Complex.cos_neg]
  · simp [disc, endToDisc, Complex.exp_im, Complex.sin_neg]

private lemma exp_log_arctan_eq {u : ℂ} (hu : 0 < u.re) :
    Complex.exp ((Real.log ‖u‖ : ℂ) + (Real.arctan (u.im / u.re) : ℂ) * Complex.I) = u := by
  have hu_ne : u ≠ 0 := fun h => by simp [h] at hu
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hsq : Real.sqrt (1 + (u.im / u.re) ^ 2) = ‖u‖ / u.re := by
    have h1 : 1 + (u.im / u.re) ^ 2 = (u.re ^ 2 + u.im ^ 2) / u.re ^ 2 := by
      field_simp [hu.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]
    congr 1
    rw [Complex.norm_eq_abs, Complex.abs_apply, Complex.normSq_apply]
    simp [sq]
  have habs_ne : Complex.abs u ≠ 0 := by simpa [Complex.norm_eq_abs] using hnorm_pos.ne'
  apply Complex.ext
  · simp only [Complex.exp_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, zero_mul, zero_add]
    rw [Real.exp_log hnorm_pos, Real.cos_arctan, hsq]
    field_simp [hu.ne', habs_ne]
  · simp only [Complex.exp_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, zero_mul, zero_add]
    rw [Real.exp_log hnorm_pos, Real.sin_arctan, hsq]
    field_simp [hu.ne', habs_ne]

/-- Around any regular point in `g.c.middle p (Real.exp (-1 / 4))`, `chartMap B a` locally
factors through a cylindrical neck/end chart `g.c.cyl p j b ∘ ψ` with smooth `ψ`. -/
lemma exists_neck_chart_inv {I : Context} {g : G I}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hreg₀ : (point g p ((B.bundle.S.chart a).symm y₀)).val ∈ g.D.reg)
    (hmid : point g p ((B.bundle.S.chart a).symm y₀) ∈ g.c.middle p (Real.exp (-1 / 4))) :
    ∃ (j : Fin g.D.N) (b : Bool) (ψ : PlaneCoord → PlaneCoord),
      (p.1 j ≠ 0 → b = true) ∧
      ContDiffAt ℝ ∞ ψ y₀ ∧
      (0 < ψ y₀ 1 ∧ (p.1 j = 0 ∨ ψ y₀ 1 < 6 * length (p.1 j))) ∧
      (∀ᶠ y in 𝓝 y₀,
        valid (p.1 j) (ψ y 1) ∧ ψ y ∈ wide (p.1 j) ∧ chartMap B a y = g.c.cyl p j b (ψ y)) := by
  letI := g.D.S.P.geom.total
  set q₀ : g.D.C p := point g p ((B.bundle.S.chart a).symm y₀)
  have hpt_smooth := point_contMDiffAt B a hy₀
  have hreg_ev : ∀ᶠ y in 𝓝 y₀, (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg :=
    hpt_smooth.continuousAt.eventually (g.D.S.P.geom.open_smooth.mem_nhds hreg₀)
  rcases hmid with ⟨j, z, hz_ann, hqz⟩
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0] at hqz
    have hpa : p.1 j = 0 := by have := hz_ann.1; simp [h0] at this; exact this.symm
    exact (((hg.2.2.1.2 p hp).1 q₀).2 ⟨j, hpa, hqz.symm⟩) hreg₀
  set b : Bool := decide (z.1 ≠ 0)
  set w₀ : ℂ := if b then z.1 else z.2
  have hw₀_ne : w₀ ≠ 0 := by
    by_cases h1 : z.1 ≠ 0
    · simp [w₀, b, h1]
    · push_neg at h1
      have h2 : z.2 ≠ 0 := fun h2 => hz_ne (Prod.ext h1 h2)
      simp [w₀, b, h1, h2]
  have hw₀_lt : ‖w₀‖ < Real.exp (-1 / 4) := by
    by_cases h1 : z.1 ≠ 0
    · simpa [w₀, b, h1] using hz_ann.2.1
    · simpa [w₀, b, h1] using hz_ann.2.2
  have hb_of_ne : p.1 j ≠ 0 → b = true := by
    intro ha; simp only [b, decide_eq_true_eq]; intro h1; apply ha; rw [← hz_ann.1, h1, zero_mul]
  have hpair_open : IsOpen (g.c.pair p j '' ann (p.1 j) 2) := ((hg.2.2.1.2 p hp).2.2 j).2.1
  have hV_open : IsOpen {y ∈ (B.bundle.S.chart a).target |
      point g p ((B.bundle.S.chart a).symm y) ∈ g.c.pair p j '' ann (p.1 j) 2} := by
    have hcont : ContinuousOn (fun y => point g p ((B.bundle.S.chart a).symm y))
        (B.bundle.S.chart a).target := by
      intro y hy
      have h1 := ((chartMap_contMDiffOn B a).contMDiffAt
        ((B.bundle.S.isOpen_target a).mem_nhds hy)).continuousAt
      have heq : (fun u => point g p ((B.bundle.S.chart a).symm u)) =
          (g.D.norm p).ν ∘ chartMap B a := funext fun u => point_eq_norm_ν g p _
      rw [heq]; exact ((g.D.norm p).continuous.continuousAt.comp h1).continuousWithinAt
    exact hcont.isOpen_inter_preimage (B.bundle.S.isOpen_target a) hpair_open
  have hq₀_ann2 : z ∈ ann (p.1 j) 2 :=
    ⟨hz_ann.1, hz_ann.2.1.trans (by have : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith),
      hz_ann.2.2.trans (by have : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith)⟩
  have hy₀_V : y₀ ∈ {y ∈ (B.bundle.S.chart a).target |
      point g p ((B.bundle.S.chart a).symm y) ∈ g.c.pair p j '' ann (p.1 j) 2} :=
    ⟨hy₀, z, hq₀_ann2, hqz⟩
  have hxy_cd : ContDiffAt ℝ ∞
      (fun y => g.c.xy j (point g p ((B.bundle.S.chart a).symm y)).val) y₀ := by
    have hmaps : MapsTo (fun y => (point g p ((B.bundle.S.chart a).symm y)).val)
        {y ∈ (B.bundle.S.chart a).target |
          point g p ((B.bundle.S.chart a).symm y) ∈ g.c.pair p j '' ann (p.1 j) 2}
        {q | ∃ p' ∈ g.D.Ω, ∃ z' ∈ ann (p'.1 j) 2, (g.c.pair p' j z').val = q} := by
      rintro y ⟨_, z', hz', hqz'⟩; exact ⟨p, hp, z', hz', congrArg Subtype.val hqz'⟩
    have hcomp := (contMDiffWithinAt_comp_poly
      (g := g.c.xy j) (f := fun y => (point g p ((B.bundle.S.chart a).symm y)).val)
      ((hg.2.2.1.1 j).1 (point g p ((B.bundle.S.chart a).symm y₀)).val (hmaps hy₀_V))
      hpt_smooth.contMDiffWithinAt hmaps).contMDiffAt (hV_open.mem_nhds hy₀_V)
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  let ζ : PlaneCoord → ℂ := fun y =>
    if b then (g.c.xy j (point g p ((B.bundle.S.chart a).symm y)).val).1
    else (g.c.xy j (point g p ((B.bundle.S.chart a).symm y)).val).2
  have hζ_cd : ContDiffAt ℝ ∞ ζ y₀ := by
    by_cases hb : b = true
    · simpa [ζ, hb] using contDiffAt_fst.comp y₀ hxy_cd
    · simpa [ζ, hb] using contDiffAt_snd.comp y₀ hxy_cd
  have hζ_y₀ : ζ y₀ = w₀ := by
    have hxy0 : g.c.xy j q₀.val = z := by
      rw [← hqz]; exact ((hg.2.2.1.2 p hp).2.2 j).2.2.1 z hq₀_ann2
    dsimp only [ζ, w₀]; rw [hxy0]
  obtain ⟨y₁, _, _, hy₁_s, hy₁_disc⟩ := exists_endToDisc_eq hw₀_ne
  let u : PlaneCoord → ℂ := fun y => ζ y / w₀
  have hu_cd : ContDiffAt ℝ ∞ u y₀ := hζ_cd.div_const w₀
  have hu_y₀ : u y₀ = 1 := by simp [u, hζ_y₀, div_self hw₀_ne]
  let ψ : PlaneCoord → PlaneCoord := fun y =>
    !₂[y₁ 0 - Real.arctan ((u y).im / (u y).re) / (2 * Real.pi),
       y₁ 1 - Real.log ‖u y‖]
  have hψ_cd : ContDiffAt ℝ ∞ ψ y₀ := by
    have hre : ContDiffAt ℝ ∞ (fun y => (u y).re) y₀ := Complex.reCLM.contDiff.contDiffAt.comp y₀ hu_cd
    have him : ContDiffAt ℝ ∞ (fun y => (u y).im) y₀ := Complex.imCLM.contDiff.contDiffAt.comp y₀ hu_cd
    have hre0 : (u y₀).re ≠ 0 := by simp [hu_y₀]
    have h0 : ContDiffAt ℝ ∞ (fun y => y₁ 0 - Real.arctan ((u y).im / (u y).re) / (2 * Real.pi)) y₀ :=
      contDiffAt_const.sub (((Real.contDiff_arctan.contDiffAt.of_le le_top).comp y₀ (him.div hre hre0)).div_const _)
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y => ‖u y‖) y₀ := hu_cd.norm ℝ (by simp [hu_y₀])
    have h1 : ContDiffAt ℝ ∞ (fun y => y₁ 1 - Real.log ‖u y‖) y₀ :=
      contDiffAt_const.sub ((Real.contDiffAt_log.mpr (by simp [hu_y₀])).comp y₀ hnorm_cd)
    have hpi : ContDiffAt ℝ ∞ (fun y => ![y₁ 0 - Real.arctan ((u y).im / (u y).re) / (2 * Real.pi),
        y₁ 1 - Real.log ‖u y‖]) y₀ :=
      contDiffAt_pi.mpr fun k => by fin_cases k <;> simpa using ‹_›
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y₀ hpi
  have hψ_y₀ : ψ y₀ = y₁ := by ext k; fin_cases k <;> simp [ψ, hu_y₀]
  have hval_y₁ : 0 < y₁ 1 ∧ (p.1 j = 0 ∨ y₁ 1 < 6 * length (p.1 j)) := by
    refine ⟨?_, ?_⟩
    · rw [hy₁_s]
      have hlt : Real.log ‖w₀‖ < -1 / 4 := by
        rw [← Real.log_exp (-1 / 4)]; exact Real.log_lt_log (norm_pos_iff.mpr hw₀_ne) hw₀_lt
      linarith
    · by_cases ha : p.1 j = 0
      · exact Or.inl ha
      · right; rw [hy₁_s, length]
        have h1 : z.1 ≠ 0 := by intro h; apply ha; rw [← hz_ann.1, h, zero_mul]
        have hw1 : w₀ = z.1 := by simp [w₀, b, h1]
        have hz2_ne : z.2 ≠ 0 := by intro h; apply ha; rw [← hz_ann.1, h, mul_zero]
        have hlog : Real.log ‖p.1 j‖ = Real.log ‖w₀‖ + Real.log ‖z.2‖ := by
          rw [← hz_ann.1, norm_mul, ← hw1,
            Real.log_mul (norm_pos_iff.mpr hw₀_ne).ne' (norm_pos_iff.mpr hz2_ne).ne']
        have hz2_lt : Real.log ‖z.2‖ < -1 / 4 := by
          rw [← Real.log_exp (-1 / 4)]
          exact Real.log_lt_log (norm_pos_iff.mpr hz2_ne) hz_ann.2.2
        linarith
  have hcyl_ev : ∀ᶠ y in 𝓝 y₀,
      valid (p.1 j) (ψ y 1) ∧ ψ y ∈ wide (p.1 j) ∧ chartMap B a y = g.c.cyl p j b (ψ y) := by
    have hψ1 : ContinuousAt (fun y => ψ y 1) y₀ := (continuous_apply 1).continuousAt.comp hψ_cd.continuousAt
    have hval_ev : ∀ᶠ y in 𝓝 y₀, 0 < ψ y 1 ∧ (p.1 j = 0 ∨ ψ y 1 < 6 * length (p.1 j)) := by
      have hpos_ev : ∀ᶠ y in 𝓝 y₀, 0 < ψ y 1 :=
        hψ1.eventually (isOpen_Ioi.mem_nhds (show (0 : ℝ) < ψ y₀ 1 by rw [hψ_y₀]; exact hval_y₁.1))
      refine hpos_ev.and ?_
      rcases hval_y₁.2 with ha | hlt
      · exact Eventually.of_forall fun _ => Or.inl ha
      · exact (hψ1.eventually (isOpen_Iio.mem_nhds (show ψ y₀ 1 < 6 * length (p.1 j) by
          rw [hψ_y₀]; exact hlt))).mono fun _ h => Or.inr h
    have hu_re_ev : ∀ᶠ y in 𝓝 y₀, 0 < (u y).re :=
      (Complex.reCLM.continuous.continuousAt.comp hu_cd.continuousAt).eventually
        (isOpen_Ioi.mem_nhds (by simp [hu_y₀]))
    filter_upwards [hV_open.mem_nhds hy₀_V, hreg_ev, hval_ev, hu_re_ev]
      with y hyV hy_reg ⟨hpos, hhi⟩ hure
    have hζ_ne : ζ y ≠ 0 := by
      intro h0; have : u y = 0 := by simp [u, h0]
      simp [this] at hure
    refine ⟨⟨le_of_lt hpos, hhi.imp id le_of_lt⟩, ⟨by linarith, hhi.imp id fun h => by linarith⟩, ?_⟩
    have hdisc : disc (ψ y) = ζ y := by
      rw [disc_eq_exp_polar]
      have hre_eq : -(ψ y 1) = -(y₁ 1) + Real.log ‖u y‖ := by
        have : ψ y 1 = y₁ 1 - Real.log ‖u y‖ := by simp [ψ]
        linarith
      have him_eq : -(2 * Real.pi * ψ y 0) =
          -(2 * Real.pi * y₁ 0) + Real.arctan ((u y).im / (u y).re) := by
        have : ψ y 0 = y₁ 0 - Real.arctan ((u y).im / (u y).re) / (2 * Real.pi) := by simp [ψ]
        rw [this]; field_simp [Real.pi_ne_zero]; ring
      have harg : (-(ψ y 1 : ℝ) : ℂ) - ((2 * Real.pi * ψ y 0 : ℝ) : ℂ) * Complex.I =
          ((-(y₁ 1 : ℝ) : ℂ) - ((2 * Real.pi * y₁ 0 : ℝ) : ℂ) * Complex.I) +
            ((Real.log ‖u y‖ : ℂ) + (Real.arctan ((u y).im / (u y).re) : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, zero_mul, add_zero]
          exact hre_eq
        · simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, zero_mul, zero_add, add_zero, neg_zero]
          linarith [him_eq]
      rw [harg, Complex.exp_add, ← disc_eq_exp_polar, hy₁_disc, exp_log_arctan_eq hure]
      simp [u, mul_div_cancel₀ _ hw₀_ne]
    rcases hyV.2 with ⟨z', hz'_ann, hqz'⟩
    have hxy_y : g.c.xy j (point g p ((B.bundle.S.chart a).symm y)).val = z' := by
      rw [← hqz']; exact ((hg.2.2.1.2 p hp).2.2 j).2.2.1 z' hz'_ann
    have hbox : box (p.1 j) b (ψ y) = z' := by
      by_cases hb : b = true
      · have h1 : z'.1 = ζ y := by simp [ζ, hb, hxy_y]
        have h2 : z'.2 = p.1 j / ζ y := by rw [← hz'_ann.1, h1, mul_div_cancel_left₀ _ hζ_ne]
        exact Prod.ext (by simp [box, hb, hdisc, h1]) (by simp [box, hb, hdisc, h2])
      · have h2 : z'.2 = ζ y := by simp [ζ, hb, hxy_y]
        have h1 : z'.1 = p.1 j / ζ y := by rw [← hz'_ann.1, h2, mul_div_cancel_right₀ _ hζ_ne]
        exact Prod.ext (by simp [box, hb, hdisc, h1]) (by simp [box, hb, hdisc, h2])
    have hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg := by
      unfold chartMap
      rwa [← congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y))]
    apply (g.D.norm p).unique_lift _ _ hreg_r
    rw [show (g.D.norm p).ν (chartMap B a y) = point g p ((B.bundle.S.chart a).symm y) from
      (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y)).symm, ← hqz', ← hbox]
    exact (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 (ψ y) ⟨by linarith, hhi.imp id fun h => by linarith⟩).1).symm
  exact ⟨j, b, ψ, hb_of_ne, hψ_cd, by rw [hψ_y₀]; exact hval_y₁, hcyl_ev⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
