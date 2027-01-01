import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont.DomainNear
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic

/-!
# Lifting holomorphic discs and annuli into `FloerGraphTarget`

Given a holomorphic disc or annulus `Φ : D → P.T` in the smooth locus of a fibre of a
holomorphic `CurvePatch 0 (2 + r)` over a Floer trajectory `a` with auxiliary marks `L`,
lifts `Φ` to a single branch `c` of `a.tree` (using connectedness of `D`) and applies
`GT.holomorphic_and_energy` to produce a `GT.J_big`-holomorphic map with local energy
bounded by `GT.C_upper * (floerEnergyOn ... + (2 * ε)^2)`.
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

section Connectedness

theorem isPreconnected_punctured_ball (r : ℝ) :
    IsPreconnected (Metric.ball (0 : ℂ) r \ {0}) := by
  by_cases hr : 0 < r
  · have hconv : Convex ℝ {w : ℂ | w.re < Real.log r} := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).re < Real.log r
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have h1 : a * x.re + b * y.re < a * Real.log r + b * Real.log r := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
            (mul_le_mul_of_nonneg_left hy.le hb)
      linarith [show a * Real.log r + b * Real.log r = Real.log r by
        rw [← add_mul, hab, one_mul]]
    have himg : Complex.exp '' {w : ℂ | w.re < Real.log r} = Metric.ball (0 : ℂ) r \ {0} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨?_, Complex.exp_ne_zero w⟩
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_eq_abs, Complex.abs_exp]
        exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr)
      · rintro ⟨hz1, hz2⟩
        have hz0 : z ≠ 0 := by simpa using hz2
        rw [Metric.mem_ball, dist_zero_right] at hz1
        refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
        change (Complex.log z).re < Real.log r
        rw [Complex.log_re]
        exact Real.log_lt_log (norm_pos_iff.mpr hz0) hz1
    rw [← himg]
    exact hconv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn
  · have hemp : Metric.ball (0 : ℂ) r \ {0} = ∅ := by
      ext z
      simp only [Set.mem_diff, Metric.mem_ball, dist_zero_right, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h
      exact absurd (lt_of_le_of_lt (norm_nonneg z) h) hr
    rw [hemp]
    exact isPreconnected_empty

theorem isPreconnected_annulus {ρ r : ℝ} (hρ : 0 < ρ) :
    IsPreconnected {t : ℂ | ρ < ‖t‖ ∧ ‖t‖ < r} := by
  by_cases hlt : ρ < r
  · have hr : 0 < r := hρ.trans hlt
    have hconv : Convex ℝ {w : ℂ | Real.log ρ < w.re ∧ w.re < Real.log r} := by
      intro x hx y hy a b ha hb hab
      change Real.log ρ < (a • x + b • y).re ∧ (a • x + b • y).re < Real.log r
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      constructor
      · have h1 : a * Real.log ρ + b * Real.log ρ < a * x.re + b * y.re := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hy.1
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.1 ha')
              (mul_le_mul_of_nonneg_left hy.1.le hb)
        linarith [show a * Real.log ρ + b * Real.log ρ = Real.log ρ by
          rw [← add_mul, hab, one_mul]]
      · have h1 : a * x.re + b * y.re < a * Real.log r + b * Real.log r := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simpa using hy.2
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha')
              (mul_le_mul_of_nonneg_left hy.2.le hb)
        linarith [show a * Real.log r + b * Real.log r = Real.log r by
          rw [← add_mul, hab, one_mul]]
    have himg : Complex.exp '' {w : ℂ | Real.log ρ < w.re ∧ w.re < Real.log r} =
        {t : ℂ | ρ < ‖t‖ ∧ ‖t‖ < r} := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
        rw [Set.mem_setOf_eq, Complex.norm_eq_abs, Complex.abs_exp]
        exact ⟨(Real.exp_log hρ).symm.trans_lt (Real.exp_lt_exp.mpr hw1),
          (Real.exp_lt_exp.mpr hw2).trans_eq (Real.exp_log hr)⟩
      · rintro ⟨hz1, hz2⟩
        have hz0 : z ≠ 0 := norm_pos_iff.mp (hρ.trans hz1)
        refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
        change Real.log ρ < (Complex.log z).re ∧ (Complex.log z).re < Real.log r
        rw [Complex.log_re]
        exact ⟨Real.log_lt_log hρ hz1, Real.log_lt_log (norm_pos_iff.mpr hz0) hz2⟩
    rw [← himg]
    exact hconv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn
  · have hemp : {t : ℂ | ρ < ‖t‖ ∧ ‖t‖ < r} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro h
      exact le_trans (not_lt.mp hlt) h.le
    rw [hemp]
    exact isPreconnected_empty

end Connectedness

section DiscLift

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Lifting a holomorphic disc or annulus `Φ : D → P.T` in `NodalSmooth P` (with `D` open and
preconnected) to a single branch of `a.tree` and into `GT.X_big`, obtaining `GT.J_big`-holomorphy
and the local energy bound in terms of `floerEnergyOn`. -/
theorem floer_disc_data
    {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    [Nonempty X]
    (GT : FloerGraphTarget σ) {k r : ℕ} (a : FloerTrajectory σ γm γp k)
    (L : FloerAuxMarks a.tree r)
    (P : CurvePatch 0 (2 + r)) (hP : CurvePatchHolomorphic P) (b : P.B)
    (e : MarkedCurve.Iso (P.obj b).val L.markedCurve.val)
    (Φ : ℂ → P.T) (D : Set ℂ) (hD : IsOpen D) (hDc : IsPreconnected D)
    (hΦ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel 0 (2 + r)) ω Φ D) (hinj : Set.InjOn Φ D)
    (hb : ∀ t ∈ D, P.F.proj (Φ t) = b ∧ Φ t ∈ NodalSmooth P)
    (i : Fin k) (s₀ : ℝ) (θ : GT.T_param) (hθ : GT.paramMap θ = a.line.line i s₀)
    (t_star : AN.AngleCircle) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hnear : ∀ q : a.tree.Preimage, (∃ t ∈ D, L.point q = P.total (Φ t)) →
      q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf q.1) q.1 ∧
      a.tree.pieceOf q.1 = i ∧
      dist (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1 t_star < ε ∧
      |(a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2 - s₀| < ε)
    (v : ℂ → GT.X_big)
    (hv : ∀ t ∈ D, ∀ h : P.F.proj (Φ t) = b,
      let ptC : a.tree.Curve := L.presentation.curve (e.hom ((P.realise b).symm ⟨Φ t, h⟩))
      v t = GT.mkPoint
        (uCurve a.tree a.building.map ptC)
        (cylCurve a.tree ptC).1
        ((cylCurve a.tree ptC).2 - s₀)
        θ) :
    HolomorphicOn GT.J_big v D ∧
    localEnergy GT.J_big v D ≤
      ENNReal.ofReal GT.C_upper *
        (floerEnergyOn σ a.toData {q : a.tree.Preimage | ∃ t ∈ D, L.point q = P.total (Φ t)} +
          ENNReal.ofReal ((2 * ε) ^ 2)) := by
  by_cases hDne : D.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hDne
    obtain ⟨σ_lift, hσ, hσi, hσν⟩ := exists_lift P hP b Φ D hD hΦ hinj hb
    set σ' : ℂ → L.markedCurve.val.curve.N := fun t => e.lift ((P.norm b).symm (σ_lift t)) with hσ'
    have hσ'h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ' D :=
      (e.lift.contMDiff.comp (P.norm b).symm.contMDiff).comp_contMDiffOn hσ
    have hσ'i : Set.InjOn σ' D := fun s hs t ht h =>
      hσi hs ht ((P.norm b).symm.injective (e.lift.injective h))
    have hpt : ∀ t ∈ D, ∀ h : P.F.proj (Φ t) = b,
        L.markedCurve.val.curve.ν (σ' t) = e.hom ((P.realise b).symm ⟨Φ t, h⟩) := by
      intro t ht h
      have h1 : P.realise b ((P.obj b).val.curve.ν ((P.norm b).symm (σ_lift t))) = ⟨Φ t, h⟩ := by
        rw [P.descent, (P.norm b).apply_symm_apply]
        exact Subtype.ext (hσν t ht)
      have h2 : (P.obj b).val.curve.ν ((P.norm b).symm (σ_lift t)) =
          (P.realise b).symm ⟨Φ t, h⟩ := by
        rw [← h1, (P.realise b).symm_apply_apply]
      rw [← h2]
      exact (e.hom_ν _).symm
    set q : ℂ → a.tree.Preimage := fun t => L.presentation.normal (σ' t) with hqdef
    have hq_cont : ContinuousOn q D :=
      L.presentation.normal.continuous.comp_continuousOn hσ'h.continuousOn
    -- Since `D` is preconnected and `a.tree.Branch` is discrete, `q` lands in a single branch `c`
    set c : a.tree.Branch := (q t₀).1 with hcdef
    have hbranch : ∀ t ∈ D, (q t).1 = c := by
      have hcont_fst : ContinuousOn (fun t => (q t).1) D := continuous_fst.comp_continuousOn hq_cont
      have hsub := hDc.image _ hcont_fst
      intro t ht
      by_contra hne
      obtain ⟨b', -, hb'1, hb'2⟩ := hsub {c} {c}ᶜ (isOpen_discrete _) (isOpen_discrete _)
        (fun b _ => by by_cases h : b = c; exact Or.inl h; exact Or.inr h)
        ⟨c, ⟨t₀, ht₀, rfl⟩, rfl⟩ ⟨(q t).1, ⟨t, ht, rfl⟩, hne⟩
      exact hb'2 hb'1
    set φ : ℂ → AN.RiemannSphere := fun t => (q t).2 with hφdef
    have hq_eq : ∀ t ∈ D, q t = (c, φ t) := fun t ht => Prod.ext (hbranch t ht) rfl
    have hφ_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ D := by
      have hfw := L.presentation.forwardHolomorphic c
      exact hfw.comp hσ'h fun t ht => hbranch t ht
    have hφ_inj : Set.InjOn φ D := by
      intro s hs t ht hst
      have hqst : q s = q t := by rw [hq_eq s hs, hq_eq t ht, hst]
      exact hσ'i hs ht (L.presentation.normal.injective hqst)
    have hLpt : ∀ t ∈ D, L.point (c, φ t) = P.total (Φ t) := by
      intro t ht
      rw [← hq_eq t ht]
      have h := (hb t ht).1
      have hcomm := L.presentation.commute (σ' t)
      unfold FloerAuxMarks.point
      rw [← hcomm, Homeomorph.symm_apply_apply]
      change intoUniversal L.markedCurve (L.markedCurve.val.curve.ν (σ' t)) = P.total (Φ t)
      rw [hpt t ht h, Basic.total_eq P (Φ t) b h]
      exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation 0 (2 + r)))
        (a := ⟨P.obj b, (P.realise b).symm ⟨Φ t, h⟩⟩)
        (b := ⟨L.markedCurve, e.hom ((P.realise b).symm ⟨Φ t, h⟩)⟩)
        ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩).symm
    have hnear_t : ∀ t ∈ D,
        φ t ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c ∧
        a.tree.pieceOf c = i ∧
        dist (a.tree.cylinder (a.tree.pieceOf c) c (φ t)).1 t_star < ε ∧
        |(a.tree.cylinder (a.tree.pieceOf c) c (φ t)).2 - s₀| < ε := fun t ht =>
      hnear (c, φ t) ⟨t, ht, hLpt t ht⟩
    have hc_piece : a.tree.pieceOf c = i := (hnear_t t₀ ht₀).2.1
    have hdom : ∀ t ∈ D, φ t ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c := by
      intro t ht
      simpa [hc_piece] using (hnear_t t ht).1
    have hs1 : ∀ t ∈ D, |(a.tree.cylinder i c (φ t)).2 - s₀| < 1 := by
      intro t ht
      have h := (hnear_t t ht).2.2.2
      rw [hc_piece] at h
      linarith
    obtain ⟨hhol_v, -, henergy_v⟩ :=
      GT.holomorphic_and_energy a i s₀ θ hθ c hc_piece D hD φ hφ_hol hφ_inj hdom hs1
    set v_lift : ℂ → GT.X_big := fun t =>
      GT.mkPoint (a.building.map i c (φ t)) (a.tree.cylinder i c (φ t)).1
        ((a.tree.cylinder i c (φ t)).2 - s₀) θ
    have heq_v : Set.EqOn v v_lift D := by
      intro t ht
      rw [hv t ht (hb t ht).1]
      have hcurve : L.presentation.curve (e.hom ((P.realise b).symm ⟨Φ t, (hb t ht).1⟩)) =
          a.tree.curveMk (c, φ t) := by
        rw [← hpt t ht (hb t ht).1]
        change L.presentation.curve (L.presentation.marked.curve.ν (σ' t)) = a.tree.curveMk (c, φ t)
        rw [L.presentation.commute (σ' t), ← hq_eq t ht]
      have hdom' : (c, φ t).2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
          (a.tree.pieceOf (c, φ t).1) (c, φ t).1 := by
        simpa [hc_piece] using hdom t ht
      have hu := uCurve_curveMk a.tree a.building.map a.building.map_node (c, φ t) hdom'
      have hcyl := cylCurve_curveMk a.tree (c, φ t) hdom'
      dsimp only [v_lift]
      rw [hcurve, hu, hcyl]
      simp only [hc_piece]
    refine ⟨holomorphicOn_congr GT.J_big hD heq_v hhol_v, ?_⟩
    rw [localEnergy_congr GT.J_big hD heq_v]
    have hE := henergy_v t_star s₀ ε hε hε2 (fun _ t ht => by
      have h := hnear_t t ht
      rw [hc_piece] at h
      exact ⟨h.2.2.1, h.2.2.2⟩)
    refine hE.trans (mul_le_mul_left' (add_le_add_right (floerEnergyOn_mono σ a.toData ?_) _) _)
    rintro p ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, hLpt t ht⟩
  · have hDemp : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hDne
    subst hDemp
    refine ⟨⟨fun _ hx => hx.elim, fun _ hw => hw.elim⟩, ?_⟩
    unfold localEnergy
    simp

end DiscLift

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont
end
