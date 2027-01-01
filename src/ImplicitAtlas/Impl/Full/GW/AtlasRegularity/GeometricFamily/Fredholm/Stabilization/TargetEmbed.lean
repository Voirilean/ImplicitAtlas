import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TargetSmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TargetNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.TargetEndChart

/-!
# Target embedding of ordinary-model `(0,1)`-forms into the weighted target space

Proves `exists_weighted_form`: for any `y₀ : M.Y` in a model `M : Model a.val k 2` with
`g.D.k + 2 ≤ k`, the transported form `transportForm e (M.η y₀)` lies in `range (w.form p)`.
At nodal ends (`p.1 j = 0`), we pull back via `exists_end_disc_chart` and combine
`disc_decay_of_contDiffOn` with `partialWord_mul_bound` to obtain `O(exp (-y 1))` decay of all
derivatives up to order `g.D.k - 1`.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section TargetEmbed

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

private lemma transportRaw_add_smul {k : ℕ} (M : Model a.val k 2) (y₀ : M.Y)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (z : g.D.Riem p) (c₁ c₂ : ℝ) (v₁ v₂ : ℂ) :
    transportRaw (g := g) (p := p) e (M.η y₀) z (c₁ • v₁ + c₂ • v₂) =
      c₁ • transportRaw (g := g) (p := p) e (M.η y₀) z v₁ +
      c₂ • transportRaw (g := g) (p := p) e (M.η y₀) z v₂ := by
  obtain ⟨Lη, hLη⟩ := (((M.target (M.η y₀)).mp ⟨y₀, rfl⟩).1
    ((normIso (g := g) (p := p) e).symm z)).1
  dsimp only [transportRaw]
  set dsymm : ℂ →L[ℝ] ℂ :=
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z
  set pt_map := g.tube.pt
    (a.val.u (a.val.domain.curve.ν ((normIso (g := g) (p := p) e).symm z)))
    (g.u p ((g.D.norm p).ν z))
  change pt_map (M.η y₀ ((normIso (g := g) (p := p) e).symm z) (dsymm (c₁ • v₁ + c₂ • v₂))) =
    c₁ • pt_map (M.η y₀ ((normIso (g := g) (p := p) e).symm z) (dsymm v₁)) +
    c₂ • pt_map (M.η y₀ ((normIso (g := g) (p := p) e).symm z) (dsymm v₂))
  rw [dsymm.map_add, dsymm.map_smul, dsymm.map_smul, hLη,
    Lη.map_add, Lη.map_smul, Lη.map_smul,
    pt_map.map_add, pt_map.map_smul, pt_map.map_smul]

/-- Exponential `O(exp (-y 1))` decay of `g.neckForm p (transportForm e (M.η y₀)) j b` and its
derivatives up to order `g.D.k - 1` on `PieceKind.bubbleEnd.region.period` when `p.1 j = 0`. -/
private lemma neckForm_end_exp_decay (hg : g.Good) (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {k : ℕ} (M : Model a.val k 2) (hk : g.D.k + 2 ≤ k) (y₀ : M.Y)
    (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool)
    {U : Set PlaneCoord} (hU_open : IsOpen U) (hU_sub : {y : PlaneCoord | valid 0 (y 1)} ⊆ U)
    (hU_cd : ∀ l : Fin 2 × G.UnitFrame (I := I),
      ContDiffOn ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
        (fun y => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b y l) U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ PieceKind.bubbleEnd.region.period, ∀ w_l : List (Fin 2), w_l.length ≤ g.D.k - 1 →
        ∀ l, |partialWord w_l
          (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y| ≤
          C * Real.exp (-y 1) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : IsManifold 𝓘(ℝ, I.V) 1 I.X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 (g.D.Riem p) := IsManifold.of_le (n := ∞) (mod_cast le_top)
  obtain ⟨r, Ψ, hr_pos, hr_le, hΨ_md, hΨ_tube, hcyl_eq⟩ := exists_end_disc_chart hg hp j ha b
  set m := g.D.k - 1
  have hper_l : ∀ l : Fin 2 × G.UnitFrame (I := I),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ PieceKind.bubbleEnd.region.period, ∀ w_l : List (Fin 2), w_l.length ≤ m →
          |partialWord w_l
            (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y| ≤
            C * Real.exp (-y 1) := by
    intro l
    let H : ℂ → ℂ → ℝ := fun v z =>
      g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (Ψ z))) (g.node j)
        (transportRaw (g := g) (p := p) e (M.η y₀) (Ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ z v))) l.2
    have hH_cd : ∀ v : ℂ, ContDiffOn ℝ (m : WithTop ℕ∞) (H v) (ball 0 r) := by
      intro v z₀ hz₀
      have hΨ_at := hΨ_md.contMDiffAt (isOpen_ball.mem_nhds hz₀)
      have hraw := transportRaw_chart_contDiffAt hg hp hdom e hmap M hk y₀ hΨ_at v
      let u_ψ : ℂ → I.X := fun z => g.u p ((g.D.norm p).ν (Ψ z))
      let x₀ := u_ψ z₀
      let c₀ := chartAt I.V x₀
      let bV : Basis (Fin (Module.finrank ℝ I.V)) ℝ I.V := Module.finBasis ℝ I.V
      have hu_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ u_ψ z₀ :=
        (hg.2.2.2.2.1.2.2 p hp).1.contMDiffAt.comp z₀ hΨ_at
      have hMat_cd : ∀ s : Fin (Module.finrank ℝ I.V),
          ContDiffAt ℝ ∞ (fun z => g.nodeFrame j
            (g.tube.pt (u_ψ z) (g.node j) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_ψ z)) (bV s))) l.2) z₀ := by
        intro s
        have hpt := contDiffAt_pt_chart hg hu_at (contMDiffAt_const (c := g.node j))
          (mem_chart_source I.V x₀) (mem_chart_source I.V (g.node j)) (hΨ_tube z₀ hz₀) (bV s)
        let L_node : I.V →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) l.2).comp
            (((g.nodeFrame j).toLinearMap.toContinuousLinearMap).comp
              (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)).symm
                (chartAt I.V (g.node j) (g.node j))))
        refine ((L_node.contDiff.contDiffAt).comp z₀ hpt).congr_of_eventuallyEq ?_
        filter_upwards with z
        dsimp only [Function.comp_def, L_node, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
        exact congrArg (fun v => g.nodeFrame j v l.2)
          (mfderiv_chart_symm_comp_chart (g.node j) (mem_chart_source I.V (g.node j))
            (g.tube.pt (u_ψ z) (g.node j) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_ψ z)) (bV s)))).symm
      have hsum_cd : ContDiffAt ℝ (m : WithTop ℕ∞)
          (fun z => ∑ s : Fin (Module.finrank ℝ I.V),
            (bV.repr (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_ψ z)
              (transportRaw (g := g) (p := p) e (M.η y₀) (Ψ z)
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ z v))) s) *
            g.nodeFrame j (g.tube.pt (u_ψ z) (g.node j)
              (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_ψ z)) (bV s))) l.2) z₀ := by
        refine ContDiffAt.sum fun s _ => ContDiffAt.mul ?_
          ((hMat_cd s).of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
        let Lr : I.V →L[ℝ] ℝ := (bV.coord s).toContinuousLinearMap
        exact (Lr.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).comp z₀ hraw
      refine (hsum_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hu_at.continuousAt.preimage_mem_nhds
        (c₀.open_source.mem_nhds (mem_chart_source I.V x₀))] with z hzc
      set vec := transportRaw (g := g) (p := p) e (M.η y₀) (Ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ z v)
      have hvec_rec : vec = mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀.symm (c₀ (u_ψ z))
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_ψ z) vec) :=
        (mfderiv_chart_symm_comp_chart x₀ hzc vec).symm
      have hexp : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_ψ z) vec =
          ∑ s : Fin (Module.finrank ℝ I.V),
            bV.repr (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₀ (u_ψ z) vec) s • bV s := (bV.sum_repr _).symm
      change (g.nodeFrame j) ((g.tube.pt (u_ψ z) (g.node j)) vec) l.2 = _
      conv_lhs => rw [hvec_rec, hexp]
      rw [map_sum, map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    let U_half : Set PlaneCoord := {y : PlaneCoord | -Real.log (r / 2) < y 1}
    have hUh_open : IsOpen U_half :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hUh_disc : ∀ y ∈ U_half, disc y ∈ ball (0 : ℂ) (r / 2) := fun y hy => by
      have hy' : -Real.log (r / 2) < y 1 := hy
      rw [mem_ball_zero_iff, norm_disc]
      calc Real.exp (-y 1) < Real.exp (Real.log (r / 2)) := Real.exp_lt_exp.mpr (by linarith)
        _ = r / 2 := Real.exp_log (by linarith)
    have hUh_tail : ∀ y ∈ U_half, -Real.log r < y 1 := fun y hy => by
      have hy' : -Real.log (r / 2) < y 1 := hy
      have hlog : Real.log (r / 2) < Real.log r := Real.log_lt_log (by linarith) (by linarith)
      linarith
    let f_re : PlaneCoord → ℝ := fun y => (discDirCoeff l.1 * disc y).re
    let f_im : PlaneCoord → ℝ := fun y => (discDirCoeff l.1 * disc y).im
    have hfactor : ∀ y ∈ U_half,
        g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b y l =
          f_re y * H 1 (disc y) + f_im y * H Complex.I (disc y) := by
      intro y hy
      have htail := hUh_tail y hy
      have hwide_y : y ∈ wide (p.1 j) := by
        have hlog_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_le)
        exact ⟨by linarith, Or.inl ha⟩
      have hreg_y : (g.c.endPt p j b y).val ∈ g.D.reg :=
        ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hwide_y).2.1
      have hcyl_y : g.c.cyl p j b y = Ψ (disc y) := hcyl_eq y htail
      have hev_cyl : g.c.cyl p j b =ᶠ[𝓝 y] (Ψ ∘ disc) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mem_nhds htail) fun z hz => hcyl_eq z hz
      have hdy_ball : disc y ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) (hUh_disc y hy)
      have hd_Ψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y) :=
        (hΨ_md.contMDiffAt (isOpen_ball.mem_nhds hdy_ball)).mdifferentiableAt (by simp)
      have hd_disc : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) disc y :=
        (hasFDerivAt_disc y).differentiableAt.mdifferentiableAt
      have hderiv_eq : g.deriv p (g.c.cyl p j b) y (planeDir l.1) =
          f_re y • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y) (1 : ℂ) +
          f_im y • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y) Complex.I := by
        have h1 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y =
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y)).comp (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) disc y) := by
          rw [hev_cyl.mfderiv_eq]; exact mfderiv_comp y hd_Ψ hd_disc
        change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y) (planeDir l.1) = _
        rw [h1]
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) disc y (planeDir l.1)) = _
        have hfd : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) disc y (planeDir l.1) =
            discDirCoeff l.1 * disc y := by
          rw [mfderiv_eq_fderiv]; exact fderiv_disc_planeDir y l.1
        rw [hfd]
        have hdecomp : discDirCoeff l.1 * disc y =
            f_re y • (1 : ℂ) + f_im y • Complex.I := by
          apply Complex.ext <;> simp [f_re, f_im, Complex.real_smul]
        rw [hdecomp]
        let dΨ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y)
        change dΨ (f_re y • (1 : ℂ) + f_im y • Complex.I) = _
        rw [dΨ.map_add, dΨ.map_smul, dΨ.map_smul]
      set w1 : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y) (1 : ℂ)
      set wI : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (disc y) Complex.I
      have hraw_lin := transportRaw_add_smul M y₀ e (Ψ (disc y)) (f_re y) (f_im y) w1 wI
      dsimp only [G.neckForm]
      rw [transportForm_eq_raw_of_reg (g := g) (p := p) e (M.η y₀) hreg_y]
      dsimp only [G.anchored, Cover.endPt]
      rw [hcyl_y, hderiv_eq, hraw_lin]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H, w1, wI]
    have hf_bnd : ∀ (g_lin : ℂ →L[ℝ] ℝ) (w_l : List (Fin 2)), w_l.length ≤ m →
        ∃ C ≥ 0, ∀ y ∈ U_half, ‖partialWord w_l (fun z => g_lin (disc z)) y‖ ≤ C * Real.exp (-y 1) := by
      intro g_lin w_l hwl
      obtain ⟨C, hC, hdec⟩ := disc_decay_of_contDiffOn hr_pos
        (g_lin.contDiff.contDiffOn (s := ball 0 r)) m
      refine ⟨C, hC, fun y hy => ?_⟩
      have hy_ge : -Real.log (r / 2) ≤ y 1 := le_of_lt hy
      cases w_l with
      | nil => simpa [partialWord] using (hdec y hy_ge).1
      | cons d ws => exact (hdec y hy_ge).2 (d :: ws) (by simp) hwl
    have hH_bnd : ∀ (v : ℂ) (w_l : List (Fin 2)), w_l.length ≤ m →
        ∃ C ≥ 0, ∀ y ∈ U_half, ‖partialWord w_l (H v ∘ disc) y‖ ≤ C * 1 := by
      intro v w_l hwl
      have hcont : ContinuousOn (fun z => ‖opDiscWord w_l (H v) z‖) (closedBall (0 : ℂ) (r / 2)) :=
        ((opDiscWord_contDiffOn_nat (hH_cd v) w_l hwl).continuousOn.mono
          (closedBall_subset_ball (by linarith))).norm
      obtain ⟨M_w, hM_w⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn hcont
      refine ⟨max M_w 0, le_max_right _ _, fun y hy => ?_⟩
      rw [mul_one, partialWord_comp_disc_nat (hH_cd v) w_l hwl y (ball_subset_ball (by linarith) (hUh_disc y hy))]
      have h1 := hM_w (disc y) (ball_subset_closedBall (hUh_disc y hy))
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    let L_re : ℂ →L[ℝ] ℝ :=
      { toFun := fun z => (discDirCoeff l.1 * z).re
        map_add' := fun z₁ z₂ => by simp [mul_add]
        map_smul' := fun c z => by simp [Complex.real_smul, mul_left_comm]
        cont := Complex.continuous_re.comp (continuous_const.mul continuous_id) }
    let L_im : ℂ →L[ℝ] ℝ :=
      { toFun := fun z => (discDirCoeff l.1 * z).im
        map_add' := fun z₁ z₂ => by simp [mul_add]
        map_smul' := fun c z => by simp [Complex.real_smul, mul_left_comm]
        cont := Complex.continuous_im.comp (continuous_const.mul continuous_id) }
    have htail_word : ∀ w_l : List (Fin 2), w_l.length ≤ m →
        ∃ C ≥ 0, ∀ y ∈ U_half,
          ‖partialWord w_l (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y‖ ≤
            C * Real.exp (-y 1) := by
      intro w_l hwl
      have hH_cd_Uh : ∀ v : ℂ, ContDiffOn ℝ (m : WithTop ℕ∞) (H v ∘ disc) U_half := fun v =>
        (hH_cd v).comp (contDiff_disc.contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
          fun y hy => ball_subset_ball (by linarith) (hUh_disc y hy)
      obtain ⟨C1, hC1, hb1⟩ := partialWord_mul_bound hUh_open
        ((L_re.contDiff.comp contDiff_disc).contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
        (hH_cd_Uh 1) (fun y _ => (Real.exp_pos _).le) (hf_bnd L_re) (hH_bnd 1) w_l hwl
      obtain ⟨C2, hC2, hb2⟩ := partialWord_mul_bound hUh_open
        ((L_im.contDiff.comp contDiff_disc).contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
        (hH_cd_Uh Complex.I) (fun y _ => (Real.exp_pos _).le) (hf_bnd L_im) (hH_bnd Complex.I) w_l hwl
      refine ⟨C1 + C2, add_nonneg hC1 hC2, fun y hy => ?_⟩
      have hev : (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) =ᶠ[𝓝 y]
          (fun z => L_re (disc z) * H 1 (disc z) + L_im (disc z) * H Complex.I (disc z)) :=
        Filter.eventually_of_mem (hUh_open.mem_nhds hy) hfactor
      have hpw_congr : ∀ (w_c : List (Fin 2)) {f₁ f₂ : PlaneCoord → ℝ} {y' : PlaneCoord},
          f₁ =ᶠ[𝓝 y'] f₂ → partialWord w_c f₁ y' = partialWord w_c f₂ y' := by
        intro w_c
        induction w_c with
        | nil => intro _ _ _ h; exact h.eq_of_nhds
        | cons d w_c ih =>
          intro f₁ f₂ y' h
          have hpw : partialWord w_c f₁ =ᶠ[𝓝 y'] partialWord w_c f₂ :=
            h.eventuallyEq_nhds.mono fun z hz => ih hz
          simp only [partialWord, hpw.fderiv_eq]
      have hpw_add : ∀ (w_c : List (Fin 2)) (f₁ f₂ : PlaneCoord → ℝ),
          w_c.length ≤ m →
          ContDiffOn ℝ (m : WithTop ℕ∞) f₁ U_half →
          ContDiffOn ℝ (m : WithTop ℕ∞) f₂ U_half →
          ∀ y' ∈ U_half, partialWord w_c (fun z => f₁ z + f₂ z) y' =
            partialWord w_c f₁ y' + partialWord w_c f₂ y' := by
        intro w_c
        induction w_c with
        | nil => intro _ _ _ _ _ _ _; rfl
        | cons d w_c ih =>
          intro f₁ f₂ hlen hf₁ hf₂ y' hy'
          have hw_le : w_c.length + 1 ≤ m := by simpa using hlen
          have h1 : ContDiffOn ℝ ((m - w_c.length : ℕ) : WithTop ℕ∞) (partialWord w_c f₁) U_half :=
            partialWord_contDiffOn_nat hUh_open hf₁ w_c (Nat.le_of_succ_le hw_le)
          have h2 : ContDiffOn ℝ ((m - w_c.length : ℕ) : WithTop ℕ∞) (partialWord w_c f₂) U_half :=
            partialWord_contDiffOn_nat hUh_open hf₂ w_c (Nat.le_of_succ_le hw_le)
          have h1_diff : DifferentiableAt ℝ (partialWord w_c f₁) y' :=
            (h1.differentiableOn (by exact_mod_cast (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hw_le)))).differentiableAt (hUh_open.mem_nhds hy')
          have h2_diff : DifferentiableAt ℝ (partialWord w_c f₂) y' :=
            (h2.differentiableOn (by exact_mod_cast (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hw_le)))).differentiableAt (hUh_open.mem_nhds hy')
          have hev_pw : partialWord w_c (fun z => f₁ z + f₂ z) =ᶠ[𝓝 y']
              (fun z => partialWord w_c f₁ z + partialWord w_c f₂ z) :=
            Filter.eventually_of_mem (hUh_open.mem_nhds hy') fun z hz => ih f₁ f₂ (Nat.le_of_succ_le hw_le) hf₁ hf₂ z hz
          simp only [partialWord, hev_pw.fderiv_eq, fderiv_add h1_diff h2_diff, ContinuousLinearMap.add_apply]
      have hpw_eq : partialWord w_l
          (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y =
          partialWord w_l (fun z => L_re (disc z) * H 1 (disc z)) y +
          partialWord w_l (fun z => L_im (disc z) * H Complex.I (disc z)) y := by
        rw [hpw_congr w_l hev]
        exact hpw_add w_l _ _ hwl
          (((L_re.contDiff.comp contDiff_disc).contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).mul (hH_cd_Uh 1))
          (((L_im.contDiff.comp contDiff_disc).contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))).mul (hH_cd_Uh Complex.I))
          y hy
      rw [hpw_eq]
      calc ‖partialWord w_l (fun z => L_re (disc z) * H 1 (disc z)) y +
            partialWord w_l (fun z => L_im (disc z) * H Complex.I (disc z)) y‖
          ≤ ‖partialWord w_l (fun z => L_re (disc z) * H 1 (disc z)) y‖ +
            ‖partialWord w_l (fun z => L_im (disc z) * H Complex.I (disc z)) y‖ := norm_add_le _ _
        _ ≤ C1 * (Real.exp (-y 1) * 1) + C2 * (Real.exp (-y 1) * 1) := add_le_add (hb1 y hy) (hb2 y hy)
        _ = (C1 + C2) * Real.exp (-y 1) := by ring
    let R : ℝ := max 0 (-Real.log (r / 2) + 1)
    let K : Set PlaneCoord := {y | y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) R}
    have hK_cpt : IsCompact K := by
      have hhomeo : IsCompact ((EuclideanSpace.equiv (Fin 2) ℝ).symm ''
          (Set.pi Set.univ (fun i : Fin 2 => if i = 0 then Icc (0 : ℝ) 1 else Icc (0 : ℝ) R))) :=
        (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
      convert hhomeo using 1; ext y; constructor
      · rintro ⟨h0, h1⟩; refine ⟨fun i => y i, fun i _ => by fin_cases i <;> simpa using ‹_›, by ext i; simp⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨by simpa using hx 0 (mem_univ _), by simpa using hx 1 (mem_univ _)⟩
    have hK_sub : K ⊆ U := fun y hy => hU_sub ⟨hy.2.1, Or.inl rfl⟩
    have hword_all : ∀ (n : ℕ) (hn : n ≤ m) (u : Fin n → Fin 2),
        ∃ C ≥ 0, ∀ y ∈ PieceKind.bubbleEnd.region.period,
          |partialWord (List.ofFn u)
            (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y| ≤
            C * Real.exp (-y 1) := by
      intro n hn u
      obtain ⟨Ct, hCt, hbt⟩ := htail_word (List.ofFn u) (by simpa using hn)
      have hcont_K : ContinuousOn (fun y => ‖partialWord (List.ofFn u)
          (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y‖) K :=
        ((partialWord_contDiffOn_nat hU_open (hU_cd l) (List.ofFn u) (by simpa using hn)).continuousOn.mono hK_sub).norm
      obtain ⟨MK, hMK⟩ := hK_cpt.exists_bound_of_continuousOn hcont_K
      refine ⟨max Ct (max MK 0 * Real.exp R), le_trans hCt (le_max_left _ _), fun y hy => ?_⟩
      rw [← Real.norm_eq_abs]
      by_cases hyR : R ≤ y 1
      · have hyU : y ∈ U_half := by change -Real.log (r / 2) < y 1; linarith [le_max_right (0 : ℝ) (-Real.log (r / 2) + 1)]
        exact (hbt y hyU).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · push_neg at hyR
        have hyK : y ∈ K := ⟨⟨hy.1, hy.2.1.le⟩, ⟨hy.2.2, hyR.le⟩⟩
        have h1 : ‖partialWord (List.ofFn u)
            (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y‖ ≤ max MK 0 := by
          have := hMK y hyK; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        have hexp : 1 ≤ Real.exp R * Real.exp (-y 1) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
        calc ‖partialWord (List.ofFn u)
              (fun z => g.neckForm p (transportForm (g := g) (p := p) e (M.η y₀)) j b z l) y‖ ≤ max MK 0 := h1
          _ ≤ max MK 0 * (Real.exp R * Real.exp (-y 1)) := le_mul_of_one_le_right (le_max_right _ _) hexp
          _ = (max MK 0 * Real.exp R) * Real.exp (-y 1) := by ring
          _ ≤ max Ct (max MK 0 * Real.exp R) * Real.exp (-y 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    choose Cw hCw_nn hCw using hword_all
    let C : ℝ := ∑ n : Fin (m + 1), ∑ u : Fin n.1 → Fin 2, Cw n.1 (Nat.lt_succ_iff.mp n.2) u
    refine ⟨C, Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun u _ => hCw_nn _ _ _,
      fun y hy w_l hwl => ?_⟩
    let wf : Fin w_l.length → Fin 2 := fun i => w_l.get i
    have hofFn : List.ofFn wf = w_l := List.ofFn_get w_l
    rw [← hofFn]
    have hle : Cw w_l.length hwl wf ≤ C := by
      have h1 : Cw w_l.length hwl wf ≤ ∑ u : Fin w_l.length → Fin 2, Cw w_l.length hwl u :=
        Finset.single_le_sum (f := fun u : Fin w_l.length → Fin 2 => Cw w_l.length hwl u)
          (fun u _ => hCw_nn _ _ _) (Finset.mem_univ wf)
      have h2 : ∑ u : Fin w_l.length → Fin 2, Cw w_l.length hwl u ≤ C :=
        Finset.single_le_sum (f := fun n : Fin (m + 1) => ∑ u : Fin n.1 → Fin 2, Cw n.1 (Nat.lt_succ_iff.mp n.2) u)
          (fun n _ => Finset.sum_nonneg fun u _ => hCw_nn _ _ _)
          (Finset.mem_univ (⟨w_l.length, Nat.lt_succ_of_le hwl⟩ : Fin (m + 1)))
      exact h1.trans h2
    exact (hCw w_l.length hwl wf y hy).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  choose Cl hCl_nn hCl using hper_l
  refine ⟨∑ l, Cl l, Finset.sum_nonneg fun l _ => hCl_nn l, fun y hy w_l hwl l => ?_⟩
  exact (hCl l y hy w_l hwl).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun l' _ => hCl_nn l') (Finset.mem_univ l)) (Real.exp_pos _).le)

/-- Every `y₀ : M.Y` in an ordinary model `M : Model a.val k 2` (`g.D.k + 2 ≤ k`) lifts via
`transportForm` to an element `η_w : (w.f p).H` of the weighted target space. -/
theorem exists_weighted_form (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {k : ℕ} (M : Model a.val k 2) (hk : g.D.k + 2 ≤ k) (y₀ : M.Y) :
    ∃ η_w : (w.f p).H, w.form p η_w = transportForm (g := g) (p := p) e (M.η y₀) := by
  let h := transportForm (g := g) (p := p) e (M.η y₀)
  have halg := transportForm_alg hg hdom e hmap (((M.target (M.η y₀)).mp ⟨y₀, rfl⟩).1)
  have hcore : ∀ i : Fin g.c.m, ∃ a_i : ℝ, CompactSq (g.D.k - 1) (g.coreForm p h i) a_i :=
    fun i => compactSq_of_contDiffOn (coreForm_contDiffOn hg hp hdom e hmap M hk y₀ i)
  choose a_vec ha_vec using hcore
  have hneck : ∀ j : Fin g.D.N, ∃ b_j : ℝ,
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p h j) 0 b_j := by
    intro j
    have hU_all : ∀ b : Bool, ∃ U : Set PlaneCoord, IsOpen U ∧ {y | valid (p.1 j) (y 1)} ⊆ U ∧
        U ⊆ wide (p.1 j) ∧ ∀ l, ContDiffOn ℝ ((g.D.k - 1 : ℕ) : WithTop ℕ∞)
          (fun y => g.neckForm p h j b y l) U :=
      fun b => neckForm_contDiffOn hg hp hdom e hmap M hk y₀ j b
    choose U hU_open hU_sub hU_wide hU_cd using hU_all
    by_cases ha : p.1 j = 0
    · have hδ : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
      have hper : ∀ b, IsPeriodicIn PieceKind.bubbleEnd.region (g.neckForm p h j b) := fun b => by
        refine (MeasureTheory.ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet).mono
          fun y hy => ?_
        exact neckForm_add_planeDir0 hg hp j b h (hU_wide b (hU_sub b ⟨hy.le, Or.inl ha⟩))
      have hdec : ∀ b, ∃ C ≥ 0, ∀ y ∈ PieceKind.bubbleEnd.region.period,
          ∀ w_l : List (Fin 2), w_l.length ≤ g.D.k - 1 →
            ∀ l, |partialWord w_l (fun z => g.neckForm p h j b z l) y| ≤ C * Real.exp (-y 1) :=
        fun b => neckForm_end_exp_decay hg hp hdom e hmap M hk y₀ j ha b
          (hU_open b) (by simpa [ha] using hU_sub b) (hU_cd b)
      rw [ha]
      exact cylSq_end_of_exp_decay hδ hU_open (fun b => by simpa [ha] using hU_sub b) hU_cd hper hdec
    · have hper : IsPeriodicIn (PieceKind.bubbleNeck (length (p.1 j))).region (g.neckForm p h j true) := by
        have hstrip_open : IsOpen (PieceKind.bubbleNeck (length (p.1 j))).region.strip :=
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)
        refine (MeasureTheory.ae_restrict_mem hstrip_open.measurableSet).mono fun y hy => ?_
        exact neckForm_add_planeDir0 hg hp j true h
          (hU_wide true (hU_sub true ⟨hy.1.le, Or.inr hy.2.le⟩))
      exact cylSq_neck_of_contDiffOn ha (hU_open true) (hU_sub true) (hU_cd true) hper
  choose b_vec hb_vec using hneck
  have htsq : g.TargetSq p h ((∑ i, a_vec i) + ∑ j, b_vec j) :=
    ⟨halg, a_vec, b_vec, ha_vec, hb_vec, rfl⟩
  exact (hw_sp.2.1 h).mpr ⟨_, htsq⟩

end TargetEmbed

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
