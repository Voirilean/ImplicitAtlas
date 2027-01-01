import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.VelChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Neck

/-!
# Continuity of `velDir` across nodes on ordinary cover charts

Proves `velDir_continuousOn`: `H.source (velDir ξ ξ' e) i' j` is continuous on the entire core
`H.core i'`, including at nodal points in `nodeSet H i' e`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
open Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section VelCont

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

local instance : FiniteDimensional ℝ I.V := I.J.ac.finite

/-- `H.source (velDir ξ ξ' e) i' j` is continuous on the entire core `H.core i'`, including at nodes. -/
theorem velDir_continuousOn (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (H : Cover a.val) (i' : Fin H.count) (j_dim : Fin H.dim) :
    ContinuousOn (H.source (velDir (g := g) (p := p) ξ ξ' e) i' j_dim) (H.core i') := by
  classical
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  intro x₀ hx₀
  haveI : T1Space PlaneCoord := ⟨fun x => isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun y hy =>
    ⟨dist y x, dist_pos.mpr hy, fun z hz hzx => by
      rw [hzx, Metric.mem_ball, dist_comm] at hz; exact lt_irrefl _ hz⟩)⟩
  by_cases hreg₀ : ((g.D.norm p).ν (normIso (g := g) (p := p) e ((H.coord i').symm x₀))).val ∈ g.D.reg
  · have hopen_reg : IsOpen (H.core i' \ nodeSet (g := g) (p := p) H i' e) :=
      (H.isOpen i').sdiff (nodeSet_finite hg hp H i' e).isClosed
    have hcont := (velDir_contDiffOn_reg hg hp hw_sp hdom ξ' e hmap H i' j_dim).continuousOn
    exact (hcont.continuousAt (hopen_reg.mem_nhds ⟨hx₀, fun h => h.2 hreg₀⟩)).continuousWithinAt
  · let z_of : PlaneCoord → g.D.Riem p := fun x => normIso (g := g) (p := p) e ((H.coord i').symm x)
    let q_of : PlaneCoord → g.D.C p := fun x => (g.D.norm p).ν (z_of x)
    have hz_cont : ContinuousAt z_of x₀ :=
      (contMDiff_normIso_real (g := g) (p := p) e).continuous.continuousAt.comp
        ((H.coord i').continuousOn_symm.continuousAt
          ((H.coord i').open_target.mem_nhds ((H.compact i').2 (subset_closure hx₀))))
    obtain ⟨d⟩ := exists_nodeCoordData hg hp hreg₀
    have hu₀_eq : g.u p (q_of x₀) = g.node d.j := by
      rw [show q_of x₀ = g.c.pair p d.j 0 from d.hν₀]
      exact ((hg.2.2.2.2.1.2.2 p hp).2.2.2 d.j).1 d.ha
    let c₀ := chartAt I.V (H.center i')
    let c₁ := chartAt I.V (g.node d.j)
    have hu_cont : ContinuousAt (fun x => g.u p (q_of x)) x₀ :=
      ((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt).comp hz_cont
    have hc1_cont : ContinuousAt (fun x => c₁ (g.u p (q_of x))) x₀ :=
      (c₁.continuousOn.continuousAt
        (c₁.open_source.mem_nhds (by rw [hu₀_eq]; exact mem_chart_source I.V _))).comp hu_cont
    have hdiag : (g.node d.j, g.node d.j) ∈ g.tube.target := by
      have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ (hg.2.2.2.1.2.2.2.2.2.1 (g.node d.j)).1).1
      rwa [(hg.2.2.2.1.2.2.2.2.2.1 (g.node d.j)).2.1] at h1
    have hfld_cont : ∀ ξ_a : (w.f p).X,
        ContinuousAt (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ_a (q_of x))) x₀ := fun ξ_a => by
      have hisc : PieceKind.bubbleEnd.IsConstant (g.neckField p (w.fld p ξ_a) d.j d.b)
          (g.nodeFrame d.j (w.fld p ξ_a (g.c.pair p d.j 0))) := by
        obtain ⟨_, _, _, _, hcyl_sq, _⟩ := hw_sp.2.2.1 ξ_a
        have hcyl := hcyl_sq d.j
        simp only [CylSq, if_pos d.ha, if_true] at hcyl
        obtain ⟨_, _, hT, hF, _⟩ := hcyl
        cases d.b
        · exact hF.2.2.1
        · exact hT.2.2.1
      let φ := extChartAt 𝓘(ℝ, ℂ) (z_of x₀)
      let w_of : PlaneCoord → ℂ := fun x => φ (z_of x) - φ (z_of x₀)
      have hw_cont : ContinuousAt w_of x₀ :=
        ((continuousAt_extChartAt _).comp hz_cont).sub continuousAt_const
      have hw0 : w_of x₀ = 0 := sub_self _
      let nf_val : PlaneCoord → I.R := fun x =>
        if h : x = x₀ then g.nodeFrame d.j (w.fld p ξ_a (g.c.pair p d.j 0))
        else g.anchored p d.j d.b (if hw : w_of x ∈ ball 0 d.ρ \ {0} then (d.hcyl (w_of x) hw).choose else 0)
          (w.fld p ξ_a (q_of x))
      have hnf_cont : ContinuousAt nf_val x₀ := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨R, hR⟩ := hisc ε hε
        let δ₁ : ℝ := min d.ρ (Real.exp (-max R 1) / d.c₂)
        have hδ₁_pos : 0 < δ₁ := lt_min d.hρ_pos (div_pos (Real.exp_pos _) d.hc₂_pos)
        have hnhds : ∀ᶠ x in 𝓝 x₀, x ∈ (H.coord i').target ∧ z_of x ∈ φ.source ∧ w_of x ∈ ball 0 δ₁ :=
          Filter.inter_mem
            ((H.coord i').open_target.mem_nhds ((H.compact i').2 (subset_closure hx₀)))
            (Filter.inter_mem
              (hz_cont.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)))
              (hw_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hw0]; exact mem_ball_self hδ₁_pos))))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hnhds
        refine ⟨δ, hδ_pos, fun x hx => ?_⟩
        by_cases hxeq : x = x₀
        · simp [hxeq, hε]
        · obtain ⟨hx_tgt, hzx_src, hwx_ball⟩ := hδ_sub hx
          have hzx_ne : z_of x ≠ z_of x₀ := fun heq => hxeq <|
            (H.coord i').symm.injOn hx_tgt ((H.compact i').2 (subset_closure hx₀))
              ((normIso (g := g) (p := p) e).injective heq)
          have hwx_ne : w_of x ≠ 0 := fun h0 => hzx_ne (φ.injOn hzx_src (mem_extChartAt_source _) (sub_eq_zero.mp h0))
          have hwx_ρ : w_of x ∈ ball 0 d.ρ \ {0} :=
            ⟨mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hwx_ball).trans_le (min_le_left _ _)), hwx_ne⟩
          set y := (d.hcyl (w_of x) hwx_ρ).choose
          have hy_spec := (d.hcyl (w_of x) hwx_ρ).choose_spec
          have hcyl_x : g.c.cyl p d.j d.b y = z_of x := by
            have h1 := hy_spec.2.2.2.1
            change g.c.cyl p d.j d.b y = φ.symm (w_of x + φ (z_of x₀)) at h1
            rw [h1, show w_of x + φ (z_of x₀) = φ (z_of x) from sub_add_cancel _ _, φ.left_inv hzx_src]
          have hq_x : q_of x = g.c.endPt p d.j d.b y := congrArg (g.D.norm p).ν hcyl_x.symm
          have hζ_pos : 0 < ‖d.ζ (w_of x)‖ :=
            lt_of_lt_of_le (mul_pos d.hc₁_pos (norm_pos_iff.mpr hwx_ne)) (d.hζ_lower _ hwx_ρ.1)
          have hζ_lt : ‖d.ζ (w_of x)‖ < Real.exp (-max R 1) := by
            have h1 := d.hζ_upper (w_of x) hwx_ρ.1
            have h2 : ‖w_of x‖ < Real.exp (-max R 1) / d.c₂ :=
              (mem_ball_zero_iff.mp hwx_ball).trans_le (min_le_right _ _)
            have h3 := (lt_div_iff₀ d.hc₂_pos).mp h2
            linarith
          have hy1_ge : max R 1 ≤ y 1 := by
            have hy1_eq : y 1 = -Real.log ‖d.ζ (w_of x)‖ := hy_spec.2.2.1
            rw [hy1_eq]
            have hlog := Real.log_lt_log hζ_pos hζ_lt
            rw [Real.log_exp] at hlog; linarith
          have hdist := hR y (by linarith [le_max_right R 1]) (le_trans (le_max_left R 1) hy1_ge)
          simp only [nf_val, hxeq, ↓reduceDIte, hwx_ρ, dist_eq_norm]
          rw [hq_x]
          exact hdist
      have hpt_cd := contDiffAt_pt_triple hg (g.node d.j) (g.node d.j) (g.node d.j) (g.u p (q_of x₀))
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.node d.j) ((g.nodeFrame d.j).symm (nf_val x₀)))
        (mem_chart_source I.V _) (by rw [hu₀_eq]; exact mem_chart_source I.V _)
        (by rw [hu₀_eq]; exact hdiag)
      have hv_cont : ContinuousAt (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.node d.j)
          ((g.nodeFrame d.j).symm (nf_val x))) x₀ :=
        ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.node d.j)).comp
          (nodeFrameSymmCLM g d.j)).continuous.continuousAt.comp hnf_cont
      have hcomp_cont : ContinuousAt (fun x =>
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (c₁.symm (c₁ (g.u p (q_of x))))
            (g.tube.pt (c₁.symm (c₁ (g.node d.j))) (c₁.symm (c₁ (g.u p (q_of x))))
              (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁.symm (c₁ (g.node d.j))
                (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.node d.j) ((g.nodeFrame d.j).symm (nf_val x)))))) x₀ :=
        hpt_cd.continuousAt.comp
          (f := fun x => ((c₁ (g.node d.j),
            mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.node d.j) ((g.nodeFrame d.j).symm (nf_val x))),
            c₁ (g.u p (q_of x))))
          ((continuousAt_const.prod hv_cont).prod hc1_cont)
      refine hcomp_cont.congr ?_
      have hu_src : ∀ᶠ x in 𝓝 x₀, g.u p (q_of x) ∈ c₁.source :=
        hu_cont.preimage_mem_nhds (c₁.open_source.mem_nhds (by rw [hu₀_eq]; exact mem_chart_source I.V _))
      have hu_tgt : ∀ᶠ x in 𝓝 x₀, (g.u p (q_of x), g.node d.j) ∈ g.tube.target :=
        (hu_cont.prod continuousAt_const).preimage_mem_nhds (hg.2.2.2.1.2.1.mem_nhds (by rwa [hu₀_eq]))
      have hnhds : ∀ᶠ x in 𝓝 x₀, x ∈ (H.coord i').target ∧ z_of x ∈ φ.source ∧ w_of x ∈ ball 0 d.ρ :=
        Filter.inter_mem
          ((H.coord i').open_target.mem_nhds ((H.compact i').2 (subset_closure hx₀)))
          (Filter.inter_mem
            (hz_cont.preimage_mem_nhds ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)))
            (hw_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hw0]; exact mem_ball_self d.hρ_pos))))
      filter_upwards [hu_src, hu_tgt, hnhds] with x hux_src hux_tgt ⟨hx_tgt, hzx_src, hwx_ball⟩
      rw [c₁.left_inv hux_src, c₁.left_inv (mem_chart_source I.V _)]
      congr 1
      erw [mfderiv_chart_symm_comp_chart (g.node d.j) (mem_chart_source I.V _)]
      by_cases hxeq : x = x₀
      · subst hxeq
        simp only [nf_val, ↓reduceDIte, LinearEquiv.symm_apply_apply]
        rw [← d.hν₀, hu₀_eq]
        exact (hg.2.2.2.1.2.2.2.2.2.1 _).2.2.2 _
      · have hzx_ne : z_of x ≠ z_of x₀ := fun heq => hxeq <|
          (H.coord i').symm.injOn hx_tgt ((H.compact i').2 (subset_closure hx₀))
            ((normIso (g := g) (p := p) e).injective heq)
        have hwx_ne : w_of x ≠ 0 := fun h0 => hzx_ne (φ.injOn hzx_src (mem_extChartAt_source _) (sub_eq_zero.mp h0))
        have hwx_ρ : w_of x ∈ ball 0 d.ρ \ {0} := ⟨hwx_ball, hwx_ne⟩
        set y := (d.hcyl (w_of x) hwx_ρ).choose
        have hy_spec := (d.hcyl (w_of x) hwx_ρ).choose_spec
        have hcyl_x : g.c.cyl p d.j d.b y = z_of x := by
          have h1 := hy_spec.2.2.2.1
          change g.c.cyl p d.j d.b y = φ.symm (w_of x + φ (z_of x₀)) at h1
          rw [h1, show w_of x + φ (z_of x₀) = φ (z_of x) from sub_add_cancel _ _, φ.left_inv hzx_src]
        have hq_x : q_of x = g.c.endPt p d.j d.b y := congrArg (g.D.norm p).ν hcyl_x.symm
        simp only [nf_val, hxeq, ↓reduceDIte, hwx_ρ, G.anchored, LinearEquiv.symm_apply_apply]
        rw [← hq_x]
        exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hux_tgt).2.2.2 (w.fld p ξ_a (q_of x))).1
    have hE_at := (expChart_deriv_formula hg (g.node d.j) (H.center i') (g.u p (q_of x₀))
      (w.fld p ξ (q_of x₀)) (w.fld p ξ' (q_of x₀)) (by rw [hu₀_eq]; exact mem_chart_source I.V _)
      (hdom.2.2.1 _) (by
        have hu_eq : g.tube.exp (g.u p (q_of x₀)) (w.fld p ξ (q_of x₀)) =
            a.val.u (a.val.domain.curve.ν ((H.coord i').symm x₀)) := by
          dsimp only [q_of, z_of]; rw [← hmap, normIso_ν]; rfl
        rw [hu_eq]; exact H.fits i' x₀ (subset_closure hx₀))).1
    have hfd_E : ContinuousAt (fderiv ℝ (expChart g (g.node d.j) (H.center i')))
        (c₁ (g.u p (q_of x₀)), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x₀)) (w.fld p ξ (q_of x₀))) :=
      (hE_at.fderiv_right (m := 0) (by simp)).continuousAt
    have hfull_cont : ContinuousAt (fun x => H.frame (fderiv ℝ (expChart g (g.node d.j) (H.center i'))
        (c₁ (g.u p (q_of x)), mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x)))
        (0, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x)))) j_dim) x₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) j_dim).comp H.frame.toContinuousLinearMap).continuous.continuousAt.comp
        (isBoundedBilinearMap_apply.continuous.continuousAt.comp
          ((hfd_E.comp (f := fun x => (c₁ (g.u p (q_of x)),
            mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x))))
            (hc1_cont.prod (hfld_cont ξ))).prod (continuousAt_const.prod (hfld_cont ξ'))))
    refine (hfull_cont.congr ?_).continuousWithinAt
    have hu_src : ∀ᶠ x in 𝓝 x₀, g.u p (q_of x) ∈ c₁.source :=
      hu_cont.preimage_mem_nhds (c₁.open_source.mem_nhds (by rw [hu₀_eq]; exact mem_chart_source I.V _))
    have hexp_src : ∀ᶠ x in 𝓝 x₀, g.tube.exp (g.u p (q_of x)) (w.fld p ξ (q_of x)) ∈ c₀.source := by
      filter_upwards [(H.isOpen i').mem_nhds hx₀] with x hx
      have hu_eq : g.tube.exp (g.u p (q_of x)) (w.fld p ξ (q_of x)) =
          a.val.u (a.val.domain.curve.ν ((H.coord i').symm x)) := by
        dsimp only [q_of, z_of]; rw [← hmap, normIso_ν]; rfl
      rw [hu_eq]; exact H.fits i' x (subset_closure hx)
    filter_upwards [hu_src, hexp_src] with x hux hexpx
    have hfm := (expChart_deriv_formula hg (g.node d.j) (H.center i') (g.u p (q_of x))
      (w.fld p ξ (q_of x)) (w.fld p ξ' (q_of x)) hux (hdom.2.2.1 _) hexpx).2
    change H.frame (fderiv ℝ _ _ _) j_dim = H.frame (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ _ _) j_dim
    have hq_norm : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((H.coord i').symm x))) = q_of x := by
      dsimp only [q_of, z_of]; exact (normIso_ν (g := g) (p := p) e ((H.coord i').symm x)).symm
    have hu_eq : a.val.u (a.val.domain.curve.ν ((H.coord i').symm x)) =
        g.tube.exp (g.u p (q_of x)) (w.fld p ξ (q_of x)) := by
      rw [← hmap, hq_norm]; rfl
    dsimp only [velDir]
    rw [hq_norm, hu_eq]
    exact congrArg (fun v => H.frame v j_dim) hfm.symm

end VelCont

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
