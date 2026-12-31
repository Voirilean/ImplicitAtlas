import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidual

/-!
# Linearity of `w.pre p` and reduction of `PregluedSmallBound`

For `p` near `0`, `w.pre p : w.K → (w.f p).X` is `ℝ`-linear because `w.Insert p true`
specifies `w.coeff p` and `w.fld p` on a cover of `g.D.C p` linearly in `κ`, and
`(w.fld p, w.coeff p)` is injective by `w.SpacesAt p`. Since `w.K` is finite-dimensional
(from `Indexed σ`), `PregluedSmall (𝓝 0) w.f (w.f 0).F w.pre` reduces to bounding
`‖w.pre p κ‖` near `p = 0` for each fixed `κ : w.K`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- `disc (plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))) = z` for `z ≠ 0`. -/
lemma disc_plane_log_arg {z : ℂ} (hz : z ≠ 0) :
    disc (plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))) = z := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  apply Complex.ext
  · have hmul : 2 * Real.pi * (-Complex.arg z / (2 * Real.pi)) = -Complex.arg z := by
      field_simp [hpi]; ring
    change Real.exp (-(-Real.log ‖z‖)) * Real.cos (2 * Real.pi * (-Complex.arg z / (2 * Real.pi))) = z.re
    rw [neg_neg, Real.exp_log hnorm, hmul, Real.cos_neg, Complex.cos_arg hz,
      Complex.norm_eq_abs, mul_div_cancel₀ _ (Complex.abs.ne_zero hz)]
  · have hmul : 2 * Real.pi * (-Complex.arg z / (2 * Real.pi)) = -Complex.arg z := by
      field_simp [hpi]; ring
    change -(Real.exp (-(-Real.log ‖z‖)) * Real.sin (2 * Real.pi * (-Complex.arg z / (2 * Real.pi)))) = z.im
    rw [neg_neg, Real.exp_log hnorm, hmul, Real.sin_neg, mul_neg, neg_neg, Complex.sin_arg,
      Complex.norm_eq_abs, mul_div_cancel₀ _ (Complex.abs.ne_zero hz)]

/-- Every point of `g.D.C p` (`p ∈ g.D.Ω`) is covered by `pos`, a nodal point `pair p j 0`,
or a cylinder coordinate `endPt p j b y` with `valid (p.1 j) (y 1)`. -/
lemma cover_points {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (q : g.D.C p) :
    (∃ i, ∃ z ∈ disk 2, q = g.c.pos p i z) ∨
    (∃ j, p.1 j = 0 ∧ q = g.c.pair p j 0) ∨
    (∃ j b y, valid (p.1 j) (y 1) ∧ q = g.c.endPt p j b y) := by
  by_cases hmid : q ∈ g.c.middle p (Real.exp (-1 / 4))
  · rcases hmid with ⟨j, ⟨z, hz, rfl⟩⟩
    obtain ⟨hzmul, hz1, hz2⟩ := hz
    have hexp_lt : Real.exp (-(1 : ℝ) / 4) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    by_cases h1 : z.1 = 0
    · by_cases h2 : z.2 = 0
      · right; left
        refine ⟨j, ?_, ?_⟩
        · rw [← hzmul, h1, zero_mul]
        · have hz0 : z = 0 := Prod.ext h1 h2
          rw [hz0]
      · right; right
        let s : ℝ := -Real.log ‖z.2‖
        let t : ℝ := -Complex.arg z.2 / (2 * Real.pi)
        let y : PlaneCoord := plane s t
        have hy1 : y 1 = s := by simp [y, plane]
        have hnorm2 : 0 < ‖z.2‖ := norm_pos_iff.mpr h2
        have hs_gt : (1 : ℝ) / 4 < s := by
          have hlog : Real.log ‖z.2‖ < -(1 : ℝ) / 4 := by
            have := Real.log_lt_log hnorm2 hz2
            rwa [Real.log_exp] at this
          linarith
        have hval : valid (p.1 j) (y 1) := by
          rw [hy1]
          refine ⟨le_of_lt (lt_trans (by norm_num) hs_gt), ?_⟩
          by_cases ha : p.1 j = 0
          · left; exact ha
          · right
            have hnorm_a : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
            have hle : ‖p.1 j‖ ≤ ‖z.2‖ := by
              rw [← hzmul, norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (hz1.le.trans hexp_lt.le)
            have hlog := Real.log_le_log hnorm_a hle
            have h6 : 6 * length (p.1 j) = -Real.log ‖p.1 j‖ := by
              unfold length; ring
            dsimp only [s]
            linarith
        have hwide : y ∈ wide (p.1 j) := by
          rw [wide, Set.mem_setOf_eq, hy1]
          refine ⟨lt_trans (by norm_num) hs_gt, ?_⟩
          rcases hval.2 with ha | hle
          · left; exact ha
          · right
            rw [hy1] at hle
            exact lt_of_le_of_lt hle (by linarith)
        have hbox : box (p.1 j) false y = z := by
          simp only [box, Bool.false_eq_true, ↓reduceIte, y, s, t]
          rw [disc_plane_log_arg h2]
          exact Prod.ext (by rw [← hzmul, mul_div_cancel_right₀ _ h2]) rfl
        have hend := (hg.2.2.1.2 p hp).2.2 j |>.2.2.2 false |>.2 y hwide |>.1
        exact ⟨j, false, y, hval, by rw [hend, hbox]⟩
    · right; right
      let s : ℝ := -Real.log ‖z.1‖
      let t : ℝ := -Complex.arg z.1 / (2 * Real.pi)
      let y : PlaneCoord := plane s t
      have hy1 : y 1 = s := by simp [y, plane]
      have hnorm1 : 0 < ‖z.1‖ := norm_pos_iff.mpr h1
      have hs_gt : (1 : ℝ) / 4 < s := by
        have hlog : Real.log ‖z.1‖ < -(1 : ℝ) / 4 := by
          have := Real.log_lt_log hnorm1 hz1
          rwa [Real.log_exp] at this
        linarith
      have hval : valid (p.1 j) (y 1) := by
        rw [hy1]
        refine ⟨le_of_lt (lt_trans (by norm_num) hs_gt), ?_⟩
        by_cases ha : p.1 j = 0
        · left; exact ha
        · right
          have hnorm_a : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
          have hle : ‖p.1 j‖ ≤ ‖z.1‖ := by
            rw [← hzmul, norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hz2.le.trans hexp_lt.le)
          have hlog := Real.log_le_log hnorm_a hle
          have h6 : 6 * length (p.1 j) = -Real.log ‖p.1 j‖ := by
            unfold length; ring
          dsimp only [s]
          linarith
      have hwide : y ∈ wide (p.1 j) := by
        rw [wide, Set.mem_setOf_eq, hy1]
        refine ⟨lt_trans (by norm_num) hs_gt, ?_⟩
        rcases hval.2 with ha | hle
        · left; exact ha
        · right
          rw [hy1] at hle
          exact lt_of_le_of_lt hle (by linarith)
      have hbox : box (p.1 j) true y = z := by
        simp only [box, ↓reduceIte, y, s, t]
        rw [disc_plane_log_arg h1]
        exact Prod.ext rfl (by rw [← hzmul, mul_div_cancel_left₀ _ h1])
      have hend := (hg.2.2.1.2 p hp).2.2 j |>.2.2.2 true |>.2 y hwide |>.1
      exact ⟨j, true, y, hval, by rw [hend, hbox]⟩
  · left
    have hdisk1 : q ∈ g.c.disks p 1 := (hg.2.1.2 p hp).2.1 hmid
    rcases hdisk1 with ⟨i, z, hz, rfl⟩
    have hz2 : z ∈ disk 2 := by
      simp only [disk, Metric.mem_ball] at hz ⊢
      linarith
    exact ⟨i, z, hz2, rfl⟩

lemma pregluedBubbleField_add {T V : Type} [AddCommGroup T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (θ : T) (PT : T → V → V → V →ₗ[ℝ] V)
    (u u' ξ₁ ξ₁' ξ₂ ξ₂' : ℝ × T → V) (ξn₁ ξn₂ : V) (U : ℝ × T → V) (q : ℝ × T) :
    pregluedBubbleField χ S θ PT u u' (fun x => ξ₁ x + ξ₂ x) (fun x => ξ₁' x + ξ₂' x)
      (ξn₁ + ξn₂) U q =
      pregluedBubbleField χ S θ PT u u' ξ₁ ξ₁' ξn₁ U q +
      pregluedBubbleField χ S θ PT u u' ξ₂ ξ₂' ξn₂ U q := by
  unfold pregluedBubbleField
  split_ifs <;> simp [map_add, smul_add, add_assoc, add_left_comm, add_comm]

lemma pregluedBubbleField_smul {T V : Type} [AddCommGroup T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : ℝ → ℝ) (S : ℝ) (θ : T) (PT : T → V → V → V →ₗ[ℝ] V)
    (u u' ξ ξ' : ℝ × T → V) (ξn : V) (U : ℝ × T → V) (c : ℝ) (q : ℝ × T) :
    pregluedBubbleField χ S θ PT u u' (fun x => c • ξ x) (fun x => c • ξ' x)
      (c • ξn) U q =
      c • pregluedBubbleField χ S θ PT u u' ξ ξ' ξn U q := by
  unfold pregluedBubbleField
  split_ifs <;> simp only [map_smul, smul_add, smul_smul] <;> ring_nf

/-- For `p ∈ g.D.Ω` with `w.SpacesAt p` and `w.Insert p true`, `w.pre p` is `ℝ`-linear on `w.K`. -/
def preLinear {I : Context} {g : G I} {w : W g} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (hins : ∀ κ : w.K, w.Insert p true κ.val (w.pre p κ)) :
    w.K →ₗ[ℝ] (w.f p).X where
  toFun := w.pre p
  map_add' κ₁ κ₂ := by
    apply hsp.2.2.2.2.1
    refine Prod.ext ?_ ?_
    · funext q
      dsimp only
      rw [map_add, Pi.add_apply]
      rcases cover_points hg hp q with ⟨i, z, hz, rfl⟩ | ⟨j, ha, rfl⟩ | ⟨j, b, y, hval, rfl⟩
      · have h1 := (hins (κ₁ + κ₂)).2.1 i z hz
        have h2 := (hins κ₁).2.1 i z hz
        have h3 := (hins κ₂).2.1 i z hz
        apply (g.frame i z).injective
        change g.coreField p (w.fld p (w.pre p (κ₁ + κ₂))) i z =
          g.frame i z (w.fld p (w.pre p κ₁) (g.c.pos p i z) +
            w.fld p (w.pre p κ₂) (g.c.pos p i z))
        rw [map_add, h1]
        change g.coreField 0 (w.fld 0 (κ₁.val + κ₂.val)) i z =
          g.coreField p (w.fld p (w.pre p κ₁)) i z + g.coreField p (w.fld p (w.pre p κ₂)) i z
        rw [h2, h3]
        simp [G.coreField, map_add]
      · have h1 := ((hins (κ₁ + κ₂)).2.2 j).1 ha
        have h2 := ((hins κ₁).2.2 j).1 ha
        have h3 := ((hins κ₂).2.2 j).1 ha
        rw [h1, h2, h3]
        change w.fld 0 (κ₁.val + κ₂.val) _ = _
        rw [map_add]; rfl
      · have h1 := ((hins (κ₁ + κ₂)).2.2 j).2 b y hval
        have h2 := ((hins κ₁).2.2 j).2 b y hval
        have h3 := ((hins κ₂).2.2 j).2 b y hval
        rw [h1, h2, h3]
        by_cases ha : p.1 j = 0
        · simp only [ha, ↓reduceIte]
          change w.fld 0 (κ₁.val + κ₂.val) _ = _
          rw [map_add]; rfl
        · simp only [ha, ↓reduceIte]
          have hadd1 : (fun l : ℝ × ℝ => w.fld 0 (κ₁ + κ₂).val (g.c.endPt 0 j b (plane l.1 l.2))) =
              fun l => w.fld 0 κ₁.val (g.c.endPt 0 j b (plane l.1 l.2)) +
                w.fld 0 κ₂.val (g.c.endPt 0 j b (plane l.1 l.2)) := by
            funext l; change w.fld 0 (κ₁.val + κ₂.val) _ = _; rw [map_add]; rfl
          have hadd2 : (fun l : ℝ × ℝ => w.fld 0 (κ₁ + κ₂).val (g.c.endPt 0 j (!b) (plane l.1 l.2))) =
              fun l => w.fld 0 κ₁.val (g.c.endPt 0 j (!b) (plane l.1 l.2)) +
                w.fld 0 κ₂.val (g.c.endPt 0 j (!b) (plane l.1 l.2)) := by
            funext l; change w.fld 0 (κ₁.val + κ₂.val) _ = _; rw [map_add]; rfl
          have haddn : w.fld 0 (κ₁ + κ₂).val (g.c.pair 0 j 0) =
              w.fld 0 κ₁.val (g.c.pair 0 j 0) + w.fld 0 κ₂.val (g.c.pair 0 j 0) := by
            change w.fld 0 (κ₁.val + κ₂.val) _ = _; rw [map_add]; rfl
          rw [hadd1, hadd2, haddn]
          exact pregluedBubbleField_add _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · dsimp only
      rw [map_add, (hins (κ₁ + κ₂)).1, (hins κ₁).1, (hins κ₂).1]
      change w.coeff 0 (κ₁.val + κ₂.val) = _
      exact map_add (w.coeff 0) κ₁.val κ₂.val
  map_smul' c κ := by
    apply hsp.2.2.2.2.1
    refine Prod.ext ?_ ?_
    · funext q
      dsimp only [RingHom.id_apply]
      rw [map_smul, Pi.smul_apply]
      rcases cover_points hg hp q with ⟨i, z, hz, rfl⟩ | ⟨j, ha, rfl⟩ | ⟨j, b, y, hval, rfl⟩
      · have h1 := (hins (c • κ)).2.1 i z hz
        have h2 := (hins κ).2.1 i z hz
        apply (g.frame i z).injective
        change g.coreField p (w.fld p (w.pre p (c • κ))) i z =
          g.frame i z (c • w.fld p (w.pre p κ) (g.c.pos p i z))
        rw [map_smul, h1]
        change g.coreField 0 (w.fld 0 (c • κ.val)) i z =
          c • g.coreField p (w.fld p (w.pre p κ)) i z
        rw [h2]
        simp [G.coreField, map_smul]
      · have h1 := ((hins (c • κ)).2.2 j).1 ha
        have h2 := ((hins κ).2.2 j).1 ha
        rw [h1, h2]
        change w.fld 0 (c • κ.val) _ = _
        rw [map_smul]; rfl
      · have h1 := ((hins (c • κ)).2.2 j).2 b y hval
        have h2 := ((hins κ).2.2 j).2 b y hval
        rw [h1, h2]
        by_cases ha : p.1 j = 0
        · simp only [ha, ↓reduceIte]
          change w.fld 0 (c • κ.val) _ = _
          rw [map_smul]; rfl
        · simp only [ha, ↓reduceIte]
          have hsm1 : (fun l : ℝ × ℝ => w.fld 0 (c • κ).val (g.c.endPt 0 j b (plane l.1 l.2))) =
              fun l => c • w.fld 0 κ.val (g.c.endPt 0 j b (plane l.1 l.2)) := by
            funext l; change w.fld 0 (c • κ.val) _ = _; rw [map_smul]; rfl
          have hsm2 : (fun l : ℝ × ℝ => w.fld 0 (c • κ).val (g.c.endPt 0 j (!b) (plane l.1 l.2))) =
              fun l => c • w.fld 0 κ.val (g.c.endPt 0 j (!b) (plane l.1 l.2)) := by
            funext l; change w.fld 0 (c • κ.val) _ = _; rw [map_smul]; rfl
          have hsmn : w.fld 0 (c • κ).val (g.c.pair 0 j 0) =
              c • w.fld 0 κ.val (g.c.pair 0 j 0) := by
            change w.fld 0 (c • κ.val) _ = _; rw [map_smul]; rfl
          rw [hsm1, hsm2, hsmn]
          exact pregluedBubbleField_smul _ _ _ _ _ _ _ _ _ _ _ _
    · dsimp only [RingHom.id_apply]
      rw [map_smul, (hins (c • κ)).1, (hins κ).1]
      change w.coeff 0 (c • κ.val) = _
      exact map_smul (w.coeff 0) c κ.val

/-- If `w.pre p κ` is bounded near `p = 0` for each fixed `κ : w.K`, then `PregluedSmall` holds. -/
theorem pregluedSmall_of_pointwise_bounded {I : Context} {g : G I} {w : W g} {σ : Sites w}
    (hg : g.Good) (hw : w.Good) (hσ : Indexed σ)
    (hbdd : ∀ κ : w.K, ∃ B : ℝ, ∀ᶠ p in 𝓝 (0 : g.D.P), ‖w.pre p κ‖ ≤ B) :
    PregluedSmall (𝓝 0) w.f (w.f 0).F w.pre := by
  haveI : FiniteDimensional ℝ w.K := hσ.2.2.1
  let d := Module.finrank ℝ w.K
  let e := Module.finBasis ℝ w.K
  have hcont : Continuous e.equivFun.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional _
  let L : w.K →L[ℝ] (Fin d → ℝ) := ⟨e.equivFun.toLinearMap, hcont⟩
  choose B hB using fun i : Fin d => hbdd (e i)
  have hBall : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ i : Fin d, ‖w.pre p (e i)‖ ≤ B i :=
    Filter.eventually_all.mpr hB
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let M : ℝ := ∑ i : Fin d, max (B i) 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => le_max_right _ _
  let C : ℝ := M * ‖L‖
  have hC : 0 ≤ C := mul_nonneg hM (norm_nonneg L)
  have hbound : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ κ : w.K, ‖w.pre p κ‖ ≤ C * ‖κ‖ := by
    filter_upwards [hΩ, hw.2.2.2.2.2, hBall] with p hp hwp hBp κ
    let fL := preLinear hg hp hwp.1 hwp.2.2.1
    have hsum : κ = ∑ i : Fin d, e.equivFun κ i • e i := (e.sum_equivFun κ).symm
    have hpre_eq : w.pre p κ = ∑ i : Fin d, e.equivFun κ i • w.pre p (e i) := by
      conv_lhs => rw [hsum]
      change fL (∑ i : Fin d, e.equivFun κ i • e i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    rw [hpre_eq]
    calc ‖∑ i : Fin d, e.equivFun κ i • w.pre p (e i)‖
        ≤ ∑ i : Fin d, ‖e.equivFun κ i • w.pre p (e i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖e.equivFun κ i‖ * ‖w.pre p (e i)‖ := by
          simp only [norm_smul]
      _ ≤ ∑ i : Fin d, (‖L‖ * ‖κ‖) * max (B i) 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖e.equivFun κ i‖ ≤ ‖L κ‖ := norm_le_pi_norm (L κ) i
          have h2 : ‖L κ‖ ≤ ‖L‖ * ‖κ‖ := L.le_opNorm κ
          exact mul_le_mul (h1.trans h2) ((hBp i).trans (le_max_left _ _))
            (norm_nonneg _) (mul_nonneg (norm_nonneg L) (norm_nonneg κ))
      _ = C * ‖κ‖ := by
          rw [← Finset.mul_sum]; ring
  have hupp : Tendsto (fun q : g.D.P × w.K => C * ‖q.2‖) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    have h2 : Tendsto (fun q : g.D.P × w.K => ‖q.2‖) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using
        (show Tendsto (Prod.snd : g.D.P × w.K → w.K) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) from tendsto_snd).norm
    simpa only [mul_zero] using h2.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [tendsto_fst.eventually hbound] with q hq
    exact hq q.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
