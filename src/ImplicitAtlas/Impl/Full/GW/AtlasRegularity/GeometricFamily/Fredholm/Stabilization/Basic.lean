import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TargetEmbed
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.VelCont
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.PertId
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.Boot
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.Weak
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic

/-!
# Stabilization (`XT3_GW_REG_FAMILY_FREDHOLM_STAB`)

Proves `ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Stabilization`: near `p = 0`, any
sufficiently small zero `ξ ∈ w.dom p` of `(w.f p).F` where `fderiv ℝ (w.f p).F ξ` is surjective
corresponds via `Slice.Same` to a `StableThickened` representative `a` with `a.classOf = (g.D.e y).val`
admitting an ordinary chart `b : Chart M` whose linearization `fderiv ℝ b.F b.center` is surjective.
-/
noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set Metric MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Basic

private lemma eqOn_of_eqOn_sdiff_finite {U N : Set PlaneCoord} (hU : IsOpen U) (hN : N.Finite)
    {f g : PlaneCoord → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : EqOn f g (U \ N)) : EqOn f g U := by
  intro x hx
  have hd : x ∈ closure (U \ N) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hx
    let r : ℝ := min ε δ
    have hr_pos : 0 < r := lt_min hε hδ_pos
    let S : Set PlaneCoord := (fun t : ℝ => x + t • planeDir 0) '' Ioo (0 : ℝ) (r / 2)
    have hS_inf : S.Infinite := by
      have hinj : Function.Injective (fun t : ℝ => x + t • planeDir 0) := fun t₁ t₂ h => by
        have h1 := congrArg (fun v : PlaneCoord => v 0) (add_left_cancel h)
        simpa [planeDir] using h1
      exact (Set.Ioo_infinite (half_pos hr_pos)).image hinj.injOn
    obtain ⟨z, hzS, hzN⟩ := (hS_inf.diff hN).nonempty
    obtain ⟨t, ht, rfl⟩ := hzS
    have hnorm : ‖t • planeDir 0‖ < r := by
      have hp0 : ‖(planeDir 0 : PlaneCoord)‖ = 1 := by
        simp [planeDir, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      rw [norm_smul, hp0, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      linarith [ht.2]
    have hdist : dist x (x + t • planeDir 0) < r := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact hnorm
    refine ⟨x + t • planeDir 0, ⟨hδ_sub ?_, hzN⟩, hdist.trans_le (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_comm]; exact hdist.trans_le (min_le_right _ _)
  by_contra hne
  have hε : 0 < dist (f x) (g x) / 2 := half_pos (dist_pos.mpr hne)
  have h1 : ∀ᶠ z in 𝓝[U \ N] x, dist (f z) (f x) < dist (f x) (g x) / 2 :=
    (hf x hx).mono_left (nhdsWithin_mono x diff_subset) (Metric.ball_mem_nhds _ hε)
  have h2 : ∀ᶠ z in 𝓝[U \ N] x, dist (g z) (g x) < dist (f x) (g x) / 2 :=
    (hg x hx).mono_left (nhdsWithin_mono x diff_subset) (Metric.ball_mem_nhds _ hε)
  haveI : NeBot (𝓝[U \ N] x) := mem_closure_iff_nhdsWithin_neBot.mp hd
  obtain ⟨z, hz1, hz2, hzU⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  have htri : dist (f x) (g x) ≤ dist (f z) (f x) + dist (g z) (g x) := by
    rw [← heq hzU]
    exact dist_triangle_left (f x) (g x) (f z)
  linarith

private lemma isSobolevExponent_two_stab : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, by norm_num⟩

/-- Proof of `XT3_GW_REG_FAMILY_FREDHOLM_STAB` (`Stabilization`). -/theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Stabilization := by
  intro I g w hg hw
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨C_emb, r₀, _hC_pos, hr₀_pos, hemb⟩ := hw.2.2.2.2.1
  refine ⟨r₀ / 2, half_pos hr₀_pos, ?_⟩
  have hΩ_ev : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ_ev, hemb, hw.2.2.2.2.2] with p hp hemb_p ⟨hw_sp, hw_eq, _, _, _⟩
  intro ξ hξ_norm hdom hF0 y hy_eq hsurj
  obtain ⟨a, ha_class, e, hcoeff_same, hmap, hdom_lift, hφ_same⟩ :
      ∃ (a : StableThickened I.J I.β (FinFam I.data I.B)),
        a.classOf = (g.D.e y).val ∧
        ∃ (e : a.val.domain.Iso (dropAux (g.D.S.P.obj (g.D.base p)).val)),
          g.D.S.coeff (g.D.S.center.param + w.coeff p ξ) = a.val.param ∧
          (∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c) ∧
          (∀ i, (g.D.base p, fun r => (w.pts p ξ (g.D.S.index ⟨i, r⟩)).val) ∈ (g.D.S.lift i).domain) ∧
          (∀ i c, g.D.S.lifting (fun k => (w.pts p ξ k).val) i
            (g.D.S.P.realise (g.D.base p) (e.hom c)).val = a.val.φ i c) := by
    obtain ⟨a, ha_class, hsame⟩ := hg.1.2.2.2.2.2.2.2.1 y
    refine ⟨a, ha_class, ?_⟩
    rw [hy_eq] at hsame
    exact hsame
  have hC : AtlasRegularityStages.Construction I.data I.β :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Basic.proved
      I.M I.atlas I.J I.β I.D I.g I.n I.dm I.hol I.Idx I.data
  -- Build a `(k₀, 2)` model `M₀` and chart `f₀` with `max (g.D.k + 2) 6 ≤ k₀`.
  obtain ⟨k_min, hk_min⟩ := hC I.B a 2 (by norm_num) 1
  let k₀ : ℕ := max k_min (max (g.D.k + 2) 6)
  have hk₀_min : k₀ ≥ k_min := le_max_left _ _
  have hk₀_gd : g.D.k + 2 ≤ k₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk₀_ge6 : 6 ≤ k₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hord₀ : EL.evaluationOrder k₀ 1 2 := by
    refine ⟨by norm_num, ?_⟩
    have h6 : (6 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge6
    norm_num; linarith
  obtain ⟨H_init, _, _⟩ := Vertical.exists_cover a.val
  obtain ⟨M_init, _⟩ := Vertical.exists_model a.val H_init k₀ 2 hord₀
  obtain ⟨c_init, O_init, hO_init, h0_init, hexp_init⟩ := Vertical.exists_coordinates M_init
  obtain ⟨M₀, f₀, _, _⟩ := hk_min k₀ hk₀_min ⟨M_init, c_init, O_init, hO_init, h0_init, hexp_init⟩
  refine ⟨a, ha_class, k₀, 2, M₀, f₀, ?_⟩
  haveI : T1Space PlaneCoord := ⟨fun x => isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun z hz =>
    ⟨dist z x, dist_pos.mpr hz, fun q hq hqx => by
      rw [hqx, Metric.mem_ball, dist_comm] at hq; exact lt_irrefl _ hq⟩)⟩
  -- Handle the degenerate case where `(w.f p).F` is not Fréchet differentiable at `ξ`.
  by_cases hF_diff : DifferentiableAt ℝ (w.f p).F ξ
  · -- Non-degenerate case: build smooth-lift chart `(M₁, b₁)` at order `k₀ + 2` and apply elliptic
    -- bootstrap with nodal removability.
    obtain ⟨k₁, M₁, b₁, _, hb₁_φ⟩ := exists_smooth_lift_chart I.data hC I.B a (k₀ + 2)
    have hall_op : ∀ i' : Fin M₀.H.count,
        ∃ (B_pert : PlaneCoord → Matrix (Fin M₀.H.dim) (Fin M₀.H.dim) ℝ)
          (η_pert : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) →
            (∀ j : ↥I.B, (FinFam I.data I.B j).E) → PlaneCoord → Fin M₀.H.dim → ℝ),
          (fullOp M₀.H i' B_pert).SmoothEllipticOn (chartDomain M₀.H i') ∧
          (∀ ξ_sec e_sec, ContDiffOn ℝ k₀ (η_pert ξ_sec e_sec) (chartDomain M₀.H i')) ∧
          (∀ {k : ℕ} {p' : ℝ} (M : Model a.val k p') (f : Chart M) (v : M.U) (e_m : M.E)
            {y : PlaneCoord} (_hy : y ∈ chartDomain M₀.H i'),
            (fun j => M₀.H.target (M.η (fderiv ℝ f.F f.center (v, e_m))) 0 i' j y) =
              (fullOp M₀.H i' B_pert).applySmooth (fun x j => M₀.H.source (M.ξ v) i' j x) y +
              η_pert (M.ξ v) (M.coeff e_m) y) ∧
          (∀ (ξ' : (w.f p).X) (_hdom_ev : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • ξ' ∈ w.dom p)
            {y : PlaneCoord} (_hy : y ∈ M₀.H.core i' \ nodeSet (g := g) (p := p) M₀.H i' e),
            let z := (M₀.H.coord i').symm y
            let q := (g.D.norm p).ν (normIso (g := g) (p := p) e z)
            M₀.H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (M₀.H.center i')) (a.val.u (a.val.domain.curve.ν z))
              (g.tube.pt (g.u p q) (a.val.u (a.val.domain.curve.ν z))
                (w.form p (fderiv ℝ (w.f p).F ξ ξ') (normIso (g := g) (p := p) e z)
                  (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z
                    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm y (planeDir 0)))))) =
              (fullOp M₀.H i' B_pert).applySmooth (fun x j => M₀.H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x) y +
              η_pert (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) y) := fun i' => by
      have h := target_deriv_eq_fullOp_both hg hp hw_sp hw_eq hdom hF0 hF_diff e
        hcoeff_same hmap hdom_lift hφ_same M₁ b₁ M₀.H i' (k₀ + 2) (by omega) hb₁_φ
      simp only [Nat.add_sub_cancel] at h
      exact h
    choose B_pert η_pert hD_ell hη_cd hderiv_ord hderiv_glue using hall_op
    intro y₀
    obtain ⟨η_w, hη_w⟩ := exists_weighted_form hg hp hw_sp hdom e hmap M₀ hk₀_gd y₀
    obtain ⟨ξ', hξ'⟩ := hsurj η_w
    have hdom_ev : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • ξ' ∈ w.dom p := by
      have hnorm_ev : ∀ᶠ t : ℝ in 𝓝 0, ‖ξ + t • ξ'‖ ≤ r₀ := by
        have hcont : ContinuousAt (fun t : ℝ => ‖ξ + t • ξ'‖) 0 :=
          (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).norm
        have hlt : ‖ξ + (0 : ℝ) • ξ'‖ < r₀ := by
          rw [zero_smul, add_zero]; linarith
        exact (hcont.eventually (Iio_mem_nhds hlt)).mono fun _ ht => ht.le
      filter_upwards [hnorm_ev] with t ht
      exact (hemb_p (ξ + t • ξ')).1 ht
    -- Helper: on `M₀.H.core i' \ nodeSet M₀.H i' e`, the transported image of `w.form p (fderiv F ξ ξ')`
    -- simplifies to `M₀.H.target (M₀.η y₀) 0 i' · x`.
    have htarget_eq : ∀ (i' : Fin M₀.H.count) {x : PlaneCoord}
        (hx : x ∈ M₀.H.core i' \ nodeSet (g := g) (p := p) M₀.H i' e),
        let z := (M₀.H.coord i').symm x
        let q := (g.D.norm p).ν (normIso (g := g) (p := p) e z)
        M₀.H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (M₀.H.center i')) (a.val.u (a.val.domain.curve.ν z))
          (g.tube.pt (g.u p q) (a.val.u (a.val.domain.curve.ν z))
            (w.form p (fderiv ℝ (w.f p).F ξ ξ') (normIso (g := g) (p := p) e z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm x (planeDir 0)))))) =
        fun j => M₀.H.target (M₀.η y₀) 0 i' j x := by
      intro i' x hx
      set z := (M₀.H.coord i').symm x
      set z_g := normIso (g := g) (p := p) e z
      set q := (g.D.norm p).ν z_g
      have hreg : q.val ∈ g.D.reg := by by_contra hn; exact hx.2 ⟨hx.1, hn⟩
      have huq : (w.tuple p ξ).map q = a.val.u (a.val.domain.curve.ν z) := by
        dsimp only [q, z_g]; rw [← hmap, normIso_ν (g := g) (p := p) e z]
      have htgt : (g.u p q, a.val.u (a.val.domain.curve.ν z)) ∈ g.tube.target := by
        have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ (hdom.2.2.1 q)).1
        exact huq ▸ h1
      have htgt_rev : (a.val.u (a.val.domain.curve.ν z), g.u p q) ∈ g.tube.target :=
        (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).1
      have hmf_inv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z_g
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm x (planeDir 0))) =
          mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm x (planeDir 0) := by
        have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z_g :=
          (contMDiff_normIso_symm_real (g := g) (p := p) e).mdifferentiable (mod_cast le_top) z_g
        have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z :=
          (contMDiff_normIso_real (g := g) (p := p) e).mdifferentiable (mod_cast le_top) z
        have hcomp := mfderiv_comp z hd1 hd2
        have hid : (normIso (g := g) (p := p) e).symm ∘ normIso (g := g) (p := p) e = id := by
          funext w; exact (normIso (g := g) (p := p) e).symm_apply_apply w
        rw [hid, mfderiv_id] at hcomp
        exact congrArg (fun (L : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z) =>
          L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm x (planeDir 0))) hcomp.symm
      rw [hξ', hη_w]
      dsimp only [transportForm]
      simp only [z_g, (normIso (g := g) (p := p) e).symm_apply_apply]
      rw [show (g.D.norm p).ν (normIso (g := g) (p := p) e z) = q from rfl, if_pos hreg,
        hmf_inv, ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt_rev).2.2.2 _).1]
      have haux : ∀ (z₁ z₂ : a.val.domain.curve.N) (v : ℂ), z₁ = z₂ → M₀.η y₀ z₁ v = M₀.η y₀ z₂ v := by
        rintro _ _ _ rfl; rfl
      rw [haux _ _ _ ((normIso (g := g) (p := p) e).symm_apply_apply z)]
      rfl
    have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
    -- Elliptic bootstrap across nodes on every core `M₀.H.core i'`.
    have hloc : ∀ i' : Fin M₀.H.count,
        IsChartSobolevLocVec (M₀.H.core i') k₀ 2
          (fun x j => M₀.H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x) := by
      intro i'
      have hU'_open : IsOpen (M₀.H.core i') := M₀.H.isOpen i'
      have hU'_sub : M₀.H.core i' ⊆ chartDomain M₀.H i' := core_subset_chartDomain M₀.H i'
      let N := nodeSet (g := g) (p := p) M₀.H i' e
      have hN_fin : N.Finite := nodeSet_finite hg hp M₀.H i' e
      have hN_sub : N ⊆ M₀.H.core i' := fun _ h => h.1
      have hUN_open : IsOpen (M₀.H.core i' \ N) := hU'_open.sdiff hN_fin.isClosed
      have hD_U' : (fullOp M₀.H i' (B_pert i')).SmoothEllipticOn (M₀.H.core i') :=
        ⟨fun l r s m => ((hD_ell i').1 l r s m).mono hU'_sub,
          fun r s m => ((hD_ell i').2.1 r s m).mono hU'_sub,
          fun x hx => (hD_ell i').2.2 x (hU'_sub hx)⟩
      have hD_UN : (fullOp M₀.H i' (B_pert i')).SmoothEllipticOn (M₀.H.core i' \ N) :=
        ⟨fun l r s m => (hD_U'.1 l r s m).mono diff_subset,
          fun r s m => (hD_U'.2.1 r s m).mono diff_subset,
          fun x hx => hD_U'.2.2 x hx.1⟩
      let u_src : PlaneCoord → Fin M₀.H.dim → ℝ :=
        fun x j => M₀.H.source (velDir (g := g) (p := p) ξ ξ' e) i' j x
      let η_rhs : PlaneCoord → Fin M₀.H.dim → ℝ :=
        fun x j => M₀.H.target (M₀.η y₀) 0 i' j x -
          η_pert i' (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) x j
      have hu_c1 : ∀ j, ContDiffOn ℝ 1 (fun x => u_src x j) (M₀.H.core i' \ N) := fun j =>
        velDir_contDiffOn_reg hg hp hw_sp hdom ξ' e hmap M₀.H i' j
      have hu_cont : ContinuousOn u_src (M₀.H.core i') :=
        continuousOn_pi.mpr fun j => velDir_continuousOn hg hp hw_sp hdom ξ' e hmap M₀.H i' j
      have hη_cont : ContinuousOn η_rhs (M₀.H.core i') :=
        continuousOn_pi.mpr fun j =>
          ((((M₀.target (M₀.η y₀)).mp ⟨y₀, rfl⟩).2 0 i' j).2).sub
            (((contDiffOn_pi.mp (hη_cd i' (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ'))) j).continuousOn).mono hU'_sub)
      have hcl_eq : ∀ x ∈ M₀.H.core i' \ N, η_rhs x = (fullOp M₀.H i' (B_pert i')).applySmooth u_src x := by
        intro x hx
        have h1 := hderiv_glue i' ξ' hdom_ev hx
        have ht := htarget_eq i' hx
        dsimp only at h1 ht
        rw [ht] at h1
        ext j
        have hj := congrFun h1 j
        dsimp only [η_rhs, Pi.add_apply] at hj ⊢
        linarith
      have hweak : (fullOp M₀.H i' (B_pert i')).WeakEquation (M₀.H.core i' \ N) u_src η_rhs :=
        ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting.weak_of_classical
          hUN_open (fullOp M₀.H i' (B_pert i')) hD_UN (r := u_src) (s := u_src) (η := η_rhs)
          hu_c1 EventuallyEq.rfl ((ae_restrict_mem hUN_open.measurableSet).mono hcl_eq)
      have hη_loc : IsChartSobolevLocVec (M₀.H.core i') (k₀ - 1) 2 η_rhs := by
        intro j W_sub hW_open hW_rc
        have h1_U' : IsChartSobolev (M₀.H.core i') (k₀ - 1) 2 (M₀.H.target (M₀.η y₀) 0 i' j) := by
          have hmem := (((M₀.target (M₀.η y₀)).mp ⟨y₀, rfl⟩).2 0 i' j).1
          rwa [htwo] at hmem
        have h1_W : IsChartSobolev W_sub (k₀ - 1) 2 (M₀.H.target (M₀.η y₀) 0 i' j) :=
          (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.isChartSobolevVec_restrict
            (M₀.H.core i') W_sub hW_open (subset_closure.trans hW_rc.2) (k₀ - 1) 2
            (f := fun x (_ : Unit) => M₀.H.target (M₀.η y₀) 0 i' j x) (fun _ => h1_U')) ()
        have h2_cd : ContDiffOn ℝ (k₀ - 1 : ℕ)
            (fun x => η_pert i' (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) x j)
            (chartDomain M₀.H i') :=
          ((contDiffOn_pi.mp (hη_cd i' (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ'))) j).of_le
            (by exact_mod_cast (Nat.sub_le k₀ 1)))
        have h2_W : IsChartSobolev W_sub (k₀ - 1) 2
            (fun x => η_pert i' (velDir (g := g) (p := p) ξ ξ' e) (g.D.S.coeff (w.coeff p ξ')) x j) :=
          isChartSobolev_of_contDiffOn hW_open (isOpen_chartDomain M₀.H i') hW_rc.1
            (hW_rc.2.trans hU'_sub) h2_cd
        exact ImplicitAtlas.Full.GW.Vertical.Impl.isChartSobolev_sub
          hW_open isSobolevExponent_two_stab h1_W h2_W
      exact (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.localEllipticAnalysis.2.2.2.2
        (fullOp M₀.H i' (B_pert i')) (M₀.H.core i') N hU'_open hD_U' hN_fin hN_sub
        k₀ hk₀_ge6 u_src η_rhs hu_cont hη_cont hη_loc hweak).2
    have hcont_src : ∀ i j, ContinuousOn (M₀.H.source (velDir (g := g) (p := p) ξ ξ' e) i j) (M₀.H.core i) :=
      fun i j => velDir_continuousOn hg hp hw_sp hdom ξ' e hmap M₀.H i j
    have hsob_src : M₀.H.sobolev k₀ 2 (M₀.H.source (velDir (g := g) (p := p) ξ ξ' e)) :=
      source_sobolev_of_loc M₀.H k₀ (velDir (g := g) (p := p) ξ ξ' e) hcont_src hloc
    obtain ⟨v₀, hv₀⟩ : velDir (g := g) (p := p) ξ ξ' e ∈ Set.range M₀.ξ :=
      (M₀.source (velDir (g := g) (p := p) ξ ξ' e)).mpr hsob_src
    let e₀ : M₀.E := M₀.coeff.symm (g.D.S.coeff (w.coeff p ξ'))
    refine ⟨(v₀, e₀), ?_⟩
    have he₀ : M₀.coeff e₀ = g.D.S.coeff (w.coeff p ξ') := LinearEquiv.apply_symm_apply _ _
    have hform_lhs : Form a.val (M₀.η (fderiv ℝ f₀.F f₀.center (v₀, e₀))) :=
      ((M₀.target _).mp ⟨_, rfl⟩).1
    have hform_rhs : Form a.val (M₀.η y₀) := ((M₀.target _).mp ⟨y₀, rfl⟩).1
    have hη_eq : M₀.η (fderiv ℝ f₀.F f₀.center (v₀, e₀)) = M₀.η y₀ := by
      refine form_eq_of_target_zero M₀.H hform_lhs hform_rhs fun i' j x hx => ?_
      have hcont_lhs : ContinuousOn (M₀.H.target (M₀.η (fderiv ℝ f₀.F f₀.center (v₀, e₀))) 0 i' j) (M₀.H.core i') :=
        (((M₀.target _).mp ⟨_, rfl⟩).2 0 i' j).2
      have hcont_rhs : ContinuousOn (M₀.H.target (M₀.η y₀) 0 i' j) (M₀.H.core i') :=
        (((M₀.target _).mp ⟨y₀, rfl⟩).2 0 i' j).2
      refine eqOn_of_eqOn_sdiff_finite (M₀.H.isOpen i') (nodeSet_finite hg hp M₀.H i' e)
        hcont_lhs hcont_rhs (fun z hz => ?_) hx
      have h0 := congrFun (hderiv_ord i' M₀ f₀ v₀ e₀ (core_subset_chartDomain M₀.H i' hz.1)) j
      have h1 := congrFun (hderiv_glue i' ξ' hdom_ev hz) j
      rw [hv₀, he₀] at h0
      rw [htarget_eq i' hz] at h1
      exact h0.trans h1.symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [M₀.tnorm, map_sub, hη_eq, sub_self]
    simpa only [map_zero, norm_zero] using (M₀.tnorm 0).symm
  · -- Degenerate case: `fderiv ℝ (w.f p).F ξ = 0` is surjective, so `(w.f p).H` is trivial, hence `M₀.Y` is trivial.
    have hfderiv0 : fderiv ℝ (w.f p).F ξ = 0 := fderiv_zero_of_not_differentiableAt hF_diff
    intro y₀
    obtain ⟨η_w, hη_w⟩ := exists_weighted_form hg hp hw_sp hdom e hmap M₀ hk₀_gd y₀
    obtain ⟨ξ', hξ'⟩ := hsurj η_w
    have hη_w0 : η_w = 0 := by rw [← hξ', hfderiv0]; rfl
    have htr0 : transportForm (g := g) (p := p) e (M₀.η y₀) = 0 := by
      rw [← hη_w, hη_w0, map_zero]
    have hform_y₀ : Form a.val (M₀.η y₀) := ((M₀.target _).mp ⟨y₀, rfl⟩).1
    have hform_0 : Form a.val (M₀.η 0) := ((M₀.target _).mp ⟨0, rfl⟩).1
    have hη_eq : M₀.η y₀ = M₀.η 0 := by
      refine form_eq_of_target_zero M₀.H hform_y₀ hform_0 fun i' j x hx => ?_
      have hcont_lhs : ContinuousOn (M₀.H.target (M₀.η y₀) 0 i' j) (M₀.H.core i') :=
        (((M₀.target _).mp ⟨y₀, rfl⟩).2 0 i' j).2
      have hcont_rhs : ContinuousOn (M₀.H.target (M₀.η 0) 0 i' j) (M₀.H.core i') :=
        (((M₀.target _).mp ⟨0, rfl⟩).2 0 i' j).2
      refine eqOn_of_eqOn_sdiff_finite (M₀.H.isOpen i') (nodeSet_finite hg hp M₀.H i' e)
        hcont_lhs hcont_rhs (fun z hz => ?_) hx
      set z_N := (M₀.H.coord i').symm z
      set z_g := normIso (g := g) (p := p) e z_N
      set q := (g.D.norm p).ν z_g
      have hreg : q.val ∈ g.D.reg := by by_contra hn; exact hz.2 ⟨hz.1, hn⟩
      have huq : (w.tuple p ξ).map q = a.val.u (a.val.domain.curve.ν z_N) := by
        dsimp only [q, z_g]; rw [← hmap, normIso_ν (g := g) (p := p) e z_N]
      have htgt : (g.u p q, a.val.u (a.val.domain.curve.ν z_N)) ∈ g.tube.target :=
        huq ▸ (hg.2.2.2.1.2.2.2.2.2.2.1 _ (hdom.2.2.1 q)).1
      have htgt_rev : (a.val.u (a.val.domain.curve.ν z_N), g.u p q) ∈ g.tube.target :=
        (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).1
      have hmf_inv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z_g
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z_N
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm z (planeDir 0))) =
          mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm z (planeDir 0) := by
        have hd1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z_g :=
          (contMDiff_normIso_symm_real (g := g) (p := p) e).mdifferentiable (mod_cast le_top) z_g
        have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z_N :=
          (contMDiff_normIso_real (g := g) (p := p) e).mdifferentiable (mod_cast le_top) z_N
        have hcomp := mfderiv_comp z_N hd1 hd2
        have hid : (normIso (g := g) (p := p) e).symm ∘ normIso (g := g) (p := p) e = id := by
          funext u; exact (normIso (g := g) (p := p) e).symm_apply_apply u
        rw [hid, mfderiv_id] at hcomp
        exact congrArg (fun (L : TangentSpace 𝓘(ℝ, ℂ) z_N →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z_N) =>
          L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm z (planeDir 0))) hcomp.symm
      have hpt0 := congrFun (congrFun htr0 z_g)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z_N
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm z (planeDir 0)))
      dsimp only [transportForm] at hpt0
      simp only [z_g, (normIso (g := g) (p := p) e).symm_apply_apply, Pi.zero_apply] at hpt0
      rw [show (g.D.norm p).ν (normIso (g := g) (p := p) e z_N) = q from rfl, if_pos hreg, hmf_inv] at hpt0
      have hzero_vec : M₀.η y₀ z_N (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₀.H.coord i').symm z (planeDir 0)) = 0 := by
        have h1 := congrArg (g.tube.pt (g.u p q) (a.val.u (a.val.domain.curve.ν z_N))) hpt0
        rw [((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt_rev).2.2.2 _).1, map_zero] at h1
        have haux : ∀ (z₁ z₂ : a.val.domain.curve.N) (v : ℂ), z₁ = z₂ → M₀.η y₀ z₁ v = M₀.η y₀ z₂ v := by
          rintro _ _ _ rfl; rfl
        exact (haux _ _ _ ((normIso (g := g) (p := p) e).symm_apply_apply z_N)).symm.trans h1
      dsimp only [Cover.target, Cover.components, z_N]
      rw [hzero_vec, map_zero M₀.η]
      rfl
    have hy0 : y₀ = 0 := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [M₀.tnorm, map_sub, hη_eq, sub_self]
      simpa only [map_zero, norm_zero] using (M₀.tnorm 0).symm
    exact ⟨0, by rw [map_zero, hy0]⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Basic
