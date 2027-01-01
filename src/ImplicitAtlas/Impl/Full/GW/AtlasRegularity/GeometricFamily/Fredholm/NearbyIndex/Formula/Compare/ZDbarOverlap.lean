import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.LinearizeDbar
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Cocycle

/-!
# Nonlinear overlap transformation of `dbarCoord`

Proves `dbarCoord_overlap_eq`: on a chart overlap `B.bundle.S.overlap a b`, the nonlinear
chartwise `∂̄`-expression `dbarCoord` transforms by the `(0,1)`-form cocycle `B.bundle.F.trans`.
Factored with an abstract linear-map step `dbar_overlap_algebra` to avoid kernel `let`-unfolding.
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

/-- Pure linear-algebraic overlap step: given an abstract differential `dU : ℂ →ₗ[ℝ] I.V`
at `x` matching `dExpChart` on charts `a` and `b`, `dbarCoord` transforms by `B.bundle.F.trans`. -/
private lemma dbar_overlap_algebra {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (a b : B.A) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ B.bundle.S.overlap a b)
    (va vb : I.R) (La Lb : PlaneCoord →L[ℝ] I.R)
    (x : I.X) (hx_a : expChart B a (y₀, va) = x)
    (hx_b : expChart B b (B.bundle.S.change a b y₀, vb) = x)
    (htgt : (x, baseMap B a y₀) ∈ g.tube.target)
    (dU : ℂ →ₗ[ℝ] I.V)
    (h0a : dU (chartDir B a y₀) = (dExpChart B a y₀ va La (planeDir 0)).2)
    (h1a : dU (Complex.I * chartDir B a y₀) = (dExpChart B a y₀ va La (planeDir 1)).2)
    (h0b : dU (chartDir B b (B.bundle.S.change a b y₀)) =
      (dExpChart B b (B.bundle.S.change a b y₀) vb Lb (planeDir 0)).2)
    (h1b : dU (Complex.I * chartDir B b (B.bundle.S.change a b y₀)) =
      (dExpChart B b (B.bundle.S.change a b y₀) vb Lb (planeDir 1)).2) :
    dbarCoord B b (B.bundle.S.change a b y₀) vb Lb =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y₀)).mulVec (dbarCoord B a y₀ va La) := by
  set z₀ := (B.bundle.S.chart a).symm y₀
  set y₀' := B.bundle.S.change a b y₀
  have hsymm₀ : (B.bundle.S.chart b).symm y₀' = z₀ := (B.bundle.S.chart b).left_inv hy₀.2
  have hbase_eq : baseMap B b y₀' = baseMap B a y₀ := by simp [baseMap, hsymm₀, z₀]
  let Jx : I.V →L[ℝ] I.V := I.J.ac.endo x
  let om : ℂ →ₗ[ℝ] I.V :=
    { toFun := fun u => g.tube.pt x (baseMap B a y₀)
        ((1 / 2 : ℝ) • (dU u + Jx (dU (Complex.I * u))))
      map_add' := fun u₁ u₂ => by simp [mul_add, map_add, smul_add]; abel
      map_smul' := fun r u => by
        have hr : Complex.I * (r • u) = r • (Complex.I * u) := by simp [Complex.real_smul]; ring
        change g.tube.pt _ _ ((1 / 2 : ℝ) • (dU (r • u) + Jx (dU (Complex.I * (r • u))))) =
          r • g.tube.pt _ _ ((1 / 2 : ℝ) • (dU u + Jx (dU (Complex.I * u))))
        rw [hr, dU.map_smul, dU.map_smul, Jx.map_smul, ← smul_add,
          smul_comm (1 / 2 : ℝ) r, map_smul] }
  have hanti : ∀ u : ℂ, om (Complex.I * u) = -(I.J.ac.endo (baseMap B a y₀) (om u)) := by
    intro u
    have hJsq : ∀ w : I.V, Jx (Jx w) = -w := I.J.ac.sq x
    have hI2 : Complex.I * (Complex.I * u) = -u := by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    have hinner : (1 / 2 : ℝ) • (dU (Complex.I * u) + Jx (dU (Complex.I * (Complex.I * u)))) =
        -(Jx ((1 / 2 : ℝ) • (dU u + Jx (dU (Complex.I * u))))) := by
      rw [hI2, map_neg, map_neg, map_smul, map_add, hJsq]; module
    change g.tube.pt _ _ ((1 / 2 : ℝ) • (dU (Complex.I * u) + Jx (dU (Complex.I * (Complex.I * u))))) = _
    rw [hinner, map_neg]
    exact congrArg Neg.neg ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 _).2
  have hcoc := antilinear_cocycle_F B a b hy₀ om hanti
  have hJ_congr : ∀ (x₁ x₂ : I.X) (v₁ : TangentSpace 𝓘(ℝ, I.V) x₁)
      (v₂ : TangentSpace 𝓘(ℝ, I.V) x₂), x₁ = x₂ → (v₁ : I.V) = (v₂ : I.V) →
      (I.J.ac.endo x₁ v₁ : I.V) = (I.J.ac.endo x₂ v₂ : I.V) := by
    rintro x₁ _ v₁ v₂ rfl hv; exact congrArg (I.J.ac.endo x₁) hv
  have hpt_congr : ∀ (c : B.A) (z₁ z₂ : (fibCurve g p).N) (x₁ x₂ b₁ b₂ : I.X)
      (w₁ : TangentSpace 𝓘(ℝ, I.V) x₁) (w₂ : TangentSpace 𝓘(ℝ, I.V) x₂),
      z₁ = z₂ → x₁ = x₂ → b₁ = b₂ → (w₁ : I.V) = (w₂ : I.V) →
      (B.e c z₁).symm (g.tube.pt x₁ b₁ w₁) = (B.e c z₂).symm (g.tube.pt x₂ b₂ w₂) := by
    rintro c z₁ _ x₁ _ b₁ _ w₁ w₂ rfl rfl rfl hw
    exact congrArg (fun u => (B.e c z₁).symm (g.tube.pt x₁ b₁ u)) hw
  have hLa : dbarCoord B a y₀ va La = (B.e a z₀).symm (om (chartDir B a y₀)) := by
    let wa0 : I.V := (dExpChart B a y₀ va La (planeDir 0)).2
    let wa1 : I.V := (dExpChart B a y₀ va La (planeDir 1)).2
    let Ja1 : I.V := I.J.ac.endo (expChart B a (y₀, va)) wa1
    have hJa : Ja1 = Jx (dU (Complex.I * chartDir B a y₀)) := hJ_congr _ _ _ _ hx_a h1a.symm
    have hw : ((1 / 2 : ℝ) • (wa0 + Ja1) : I.V) =
        (1 / 2 : ℝ) • (dU (chartDir B a y₀) + Jx (dU (Complex.I * chartDir B a y₀))) := by
      rw [show wa0 = dU (chartDir B a y₀) from h0a.symm, hJa]
    exact hpt_congr a _ _ _ _ _ _ _ _ rfl hx_a rfl hw
  have hLb : dbarCoord B b y₀' vb Lb = (B.e b z₀).symm (om (chartDir B b y₀')) := by
    let wb0 : I.V := (dExpChart B b y₀' vb Lb (planeDir 0)).2
    let wb1 : I.V := (dExpChart B b y₀' vb Lb (planeDir 1)).2
    let Jb1 : I.V := I.J.ac.endo (expChart B b (y₀', vb)) wb1
    have hJb : Jb1 = Jx (dU (Complex.I * chartDir B b y₀')) := hJ_congr _ _ _ _ hx_b h1b.symm
    have hw : ((1 / 2 : ℝ) • (wb0 + Jb1) : I.V) =
        (1 / 2 : ℝ) • (dU (chartDir B b y₀') + Jx (dU (Complex.I * chartDir B b y₀'))) := by
      rw [show wb0 = dU (chartDir B b y₀') from h0b.symm, hJb]
    exact hpt_congr b _ _ _ _ _ _ _ _ hsymm₀ hx_b hbase_eq hw
  rw [hLb, hLa]; exact hcoc

/-- Constructs the local Riemann-surface map `U_s` on `g.D.Riem p` agreeing with both
`expChart B a (·, s • fa ·)` and `expChart B b (·, s • fb ·)`, yielding its differential `dU`. -/
private lemma exists_local_exp_deriv {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a b : B.A) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ B.bundle.S.overlap a b) (v₀ : I.R)
    {fb : PlaneCoord → I.R}
    (hfb_def : ∀ u, fb u = (B.bundle.T.trans a b ((B.bundle.S.chart b).symm u)).mulVec v₀)
    (hfb_d : DifferentiableAt ℝ fb (B.bundle.S.change a b y₀))
    {s : ℝ} (hs_src : frameTX B a (y₀, s • v₀) ∈ g.tube.source) :
    expChart B b (B.bundle.S.change a b y₀, s • fb (B.bundle.S.change a b y₀)) =
      expChart B a (y₀, s • v₀) ∧
    ∃ dU : ℂ →ₗ[ℝ] I.V,
      (∀ dir : PlaneCoord,
        dU (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y₀ dir) =
          (dExpChart B a y₀ (s • v₀) (s • fderiv ℝ (fun _ : PlaneCoord => v₀) y₀) dir).2) ∧
      (∀ dir : PlaneCoord,
        dU (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B b) (B.bundle.S.change a b y₀) dir) =
          (dExpChart B b (B.bundle.S.change a b y₀)
            (s • fb (B.bundle.S.change a b y₀)) (s • fderiv ℝ fb (B.bundle.S.change a b y₀)) dir).2) := by
  letI := I.J.ac.manifold
  set z₀ := (B.bundle.S.chart a).symm y₀; set y₀' := B.bundle.S.change a b y₀
  let fa : PlaneCoord → I.R := fun _ => v₀
  have hfa_d : DifferentiableAt ℝ fa y₀ := differentiableAt_const v₀
  have hy₀_a : y₀ ∈ (B.bundle.S.chart a).target := hy₀.1
  have hz₀_a : z₀ ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hy₀_a
  have hz₀_b : z₀ ∈ (B.bundle.S.chart b).source := hy₀.2
  have hy₀'_b : y₀' ∈ (B.bundle.S.chart b).target := (B.bundle.S.chart b).map_source hz₀_b
  have hsymm₀ : (B.bundle.S.chart b).symm y₀' = z₀ := (B.bundle.S.chart b).left_inv hz₀_b
  have hfb_y₀' : fb y₀' = (B.bundle.T.trans a b z₀).mulVec v₀ := by rw [hfb_def, hsymm₀]
  have hbase_eq : baseMap B b y₀' = baseMap B a y₀ := by simp [baseMap, hsymm₀, z₀]
  have hvec_eq : (B.e b ((B.bundle.S.chart b).symm y₀') (s • fb y₀') : I.V) =
      (B.e a ((B.bundle.S.chart a).symm y₀) (s • fa y₀) : I.V) := by
    rw [hfb_y₀', ← Matrix.mulVec_smul]; exact e_trans_chart B a b hy₀ (s • v₀)
  have hframe_eq : frameTX B b (y₀', s • fb y₀') = frameTX B a (y₀, s • fa y₀) :=
    Bundle.TotalSpace.ext hbase_eq (heq_of_eq hvec_eq)
  have hexp_eq : expChart B b (y₀', s • fb y₀') = expChart B a (y₀, s • fa y₀) := by
    change g.tube.exp (frameTX B b (y₀', s • fb y₀')).1 (frameTX B b (y₀', s • fb y₀')).2 =
      g.tube.exp (frameTX B a (y₀, s • fa y₀)).1 (frameTX B a (y₀, s • fa y₀)).2
    rw [hframe_eq]
  let ginv_a : g.D.Riem p → PlaneCoord := fun r => B.bundle.S.chart a ((g.D.S.P.norm (g.D.base p)).symm r)
  let U_s : g.D.Riem p → I.X := fun r => expChart B a (ginv_a r, s • fa (ginv_a r))
  have hch_a_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ginv_a (chartMap B a y₀) := by
    have hhol := (B.chart_holo a).2.1.contMDiffAt ((B.chart_holo a).1.mem_nhds hz₀_a)
    have hreal : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : (fibCurve g p).N => planeToComplex (B.bundle.S.chart a z)) z₀ := by
      rw [contMDiffAt_iff] at hhol ⊢
      exact ⟨hhol.1, (((hhol.2.contDiffAt (by simp)).restrict_scalars ℝ).of_le le_top).contDiffWithinAt⟩
    have hch : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart a) ((g.D.S.P.norm (g.D.base p)).symm (chartMap B a y₀)) := by
      have hc := planeToComplex.symm.contDiff.contDiffAt.contMDiffAt.comp z₀ hreal
      have heq : (⇑planeToComplex.symm ∘ fun z => planeToComplex (B.bundle.S.chart a z)) = B.bundle.S.chart a := funext fun z => by simp
      rw [heq] at hc; simpa [chartMap, toRiem, z₀] using hc
    exact (hch.comp (chartMap B a y₀) (contMDiff_real_of_complex (g.D.S.P.norm (g.D.base p)).symm.contMDiff).contMDiffAt).mdifferentiableAt (by simp)
  have hexp_a_md := (expChart_contMDiffAt hg B hS a hy₀_a hs_src).mdifferentiableAt (by simp)
  have hexp_b_md := (expChart_contMDiffAt hg B hS b hy₀'_b (hframe_eq.symm ▸ hs_src)).mdifferentiableAt (by simp)
  have hpa_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun u => (u, s • fa u)) y₀ := (differentiableAt_id.prod (hfa_d.const_smul s)).mdifferentiableAt
  have hpb_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun u => (u, s • fb u)) y₀' := (differentiableAt_id.prod (hfb_d.const_smul s)).mdifferentiableAt
  have hginv_a_y₀ : ginv_a (chartMap B a y₀) = y₀ := by simp [ginv_a, chartMap, toRiem, (B.bundle.S.chart a).right_inv hy₀_a]
  have hUs_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) U_s (chartMap B a y₀) :=
    (show MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (fun u => expChart B a (u, s • fa u)) (ginv_a (chartMap B a y₀)) from by
      rw [hginv_a_y₀]; exact hexp_a_md.comp y₀ hpa_md).comp (chartMap B a y₀) hch_a_md
  have hcm_a_md := ((chartMap_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy₀_a)).mdifferentiableAt (by simp)
  have hcm_b_md := ((chartMap_contMDiffOn B b).contMDiffAt ((B.bundle.S.isOpen_target b).mem_nhds hy₀'_b)).mdifferentiableAt (by simp)
  have hUs_a_ev : (U_s ∘ chartMap B a) =ᶠ[𝓝 y₀] fun u => expChart B a (u, s • fa u) := by
    filter_upwards [(B.bundle.S.isOpen_target a).mem_nhds hy₀_a] with u hu
    simp [U_s, ginv_a, chartMap, toRiem, (B.bundle.S.chart a).right_inv hu]
  have hUs_b_ev : (U_s ∘ chartMap B b) =ᶠ[𝓝 y₀'] fun u => expChart B b (u, s • fb u) := by
    have hy₀'_ov : y₀' ∈ B.bundle.S.overlap b a := ⟨hy₀'_b, show (B.bundle.S.chart b).symm y₀' ∈ (B.bundle.S.chart a).source by rwa [hsymm₀]⟩
    filter_upwards [(B.bundle.hasOpenOverlaps b a).mem_nhds hy₀'_ov] with u hu
    have hu_tgt : u ∈ (B.bundle.S.chart b).target := hu.1
    set zu := (B.bundle.S.chart b).symm u
    have hzu_b : zu ∈ (B.bundle.S.chart b).source := (B.bundle.S.chart b).map_target hu_tgt
    have hzu_a : zu ∈ (B.bundle.S.chart a).source := hu.2
    have hga : ginv_a (chartMap B b u) = B.bundle.S.chart a zu := by simp [ginv_a, chartMap, toRiem, zu]
    have hga_symm : (B.bundle.S.chart a).symm (ginv_a (chartMap B b u)) = zu := by rw [hga, (B.bundle.S.chart a).left_inv hzu_a]
    have hu_ov : ginv_a (chartMap B b u) ∈ B.bundle.S.overlap a b :=
      ⟨by rw [hga]; exact (B.bundle.S.chart a).map_source hzu_a,
       show (B.bundle.S.chart a).symm (ginv_a (chartMap B b u)) ∈ (B.bundle.S.chart b).source by rw [hga_symm]; exact hzu_b⟩
    have hch_u : B.bundle.S.change a b (ginv_a (chartMap B b u)) = u := by
      change B.bundle.S.chart b ((B.bundle.S.chart a).symm (ginv_a (chartMap B b u))) = u
      rw [hga_symm]; exact (B.bundle.S.chart b).right_inv hu_tgt
    have hbase_u : baseMap B b u = baseMap B a (ginv_a (chartMap B b u)) := by unfold baseMap; rw [hga_symm]
    have hvec_u : (B.e b ((B.bundle.S.chart b).symm u) (s • fb u) : I.V) =
        (B.e a ((B.bundle.S.chart a).symm (ginv_a (chartMap B b u))) (s • fa (ginv_a (chartMap B b u))) : I.V) := by
      have h1 := e_trans_chart B a b hu_ov (s • v₀); rw [hch_u] at h1
      have hfb_u : s • fb u = (B.bundle.T.trans a b ((B.bundle.S.chart a).symm (ginv_a (chartMap B b u)))).mulVec (s • v₀) := by
        rw [hga_symm, hfb_def u, Matrix.mulVec_smul]
      rw [hfb_u]; exact h1
    have hfr_u : frameTX B b (u, s • fb u) = frameTX B a (ginv_a (chartMap B b u), s • fa (ginv_a (chartMap B b u))) :=
      Bundle.TotalSpace.ext hbase_u (heq_of_eq hvec_u)
    change g.tube.exp (frameTX B a (ginv_a (chartMap B b u), s • fa (ginv_a (chartMap B b u)))).1
        (frameTX B a (ginv_a (chartMap B b u), s • fa (ginv_a (chartMap B b u)))).2 =
      g.tube.exp (frameTX B b (u, s • fb u)).1 (frameTX B b (u, s • fb u)).2
    rw [hfr_u]
  have hcm_eq : chartMap B b y₀' = chartMap B a y₀ := by simp [chartMap, hsymm₀, z₀]
  refine ⟨hexp_eq, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) U_s (chartMap B a y₀)).toLinearMap, fun dir => ?_, fun dir => ?_⟩
  · have h1 := mfderiv_comp y₀ hUs_md hcm_a_md
    rw [hUs_a_ev.mfderiv_eq] at h1
    have h := congrArg (fun L => L dir) (h1.symm.trans (mfderiv_comp y₀ hexp_a_md hpa_md))
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) U_s (chartMap B a y₀))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y₀ dir) =
      (mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) (y₀, s • fa y₀))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun u => (u, s • fa u)) y₀ dir) at h
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) U_s (chartMap B a y₀))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B a) y₀ dir) = _
    rw [h]
    have hpd : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun u => (u, s • fa u)) y₀ dir =
        (dir, (s • fderiv ℝ fa y₀) dir) :=
      congrArg (fun L => L dir) (mfderiv_eq_fderiv.trans ((hasFDerivAt_id y₀).prod (hfa_d.hasFDerivAt.const_smul s)).fderiv)
    rw [hpd]; rfl
  · have h1 := mfderiv_comp y₀' (hcm_eq ▸ hUs_md) hcm_b_md
    rw [hUs_b_ev.mfderiv_eq] at h1
    have h := congrArg (fun L => L dir) (h1.symm.trans (mfderiv_comp y₀' hexp_b_md hpb_md))
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) U_s (chartMap B b y₀'))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B b) y₀' dir) =
      (mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B b) (y₀', s • fb y₀'))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun u => (u, s • fb u)) y₀' dir) at h
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) U_s (chartMap B a y₀))
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (chartMap B b) y₀' dir) = _
    rw [← hcm_eq, h]
    have hpd : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun u => (u, s • fb u)) y₀' dir =
        (dir, (s • fderiv ℝ fb y₀') dir) :=
      congrArg (fun L => L dir) (mfderiv_eq_fderiv.trans ((hasFDerivAt_id y₀').prod (hfb_d.hasFDerivAt.const_smul s)).fderiv)
    rw [hpd]; rfl

/-- Nonlinear chart-overlap transformation of `dbarCoord` for a compatible local pair `(fa, fb)`. -/
lemma dbarCoord_overlap_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a b : B.A) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ B.bundle.S.overlap a b) (v₀ : I.R)
    {fb : PlaneCoord → I.R}
    (hfb_def : ∀ u, fb u = (B.bundle.T.trans a b ((B.bundle.S.chart b).symm u)).mulVec v₀)
    (hfb_d : DifferentiableAt ℝ fb (B.bundle.S.change a b y₀))
    {s : ℝ} (hs_src : frameTX B a (y₀, s • v₀) ∈ g.tube.source) :
    dbarCoord B b (B.bundle.S.change a b y₀)
        (s • fb (B.bundle.S.change a b y₀)) (s • fderiv ℝ fb (B.bundle.S.change a b y₀)) =
      (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y₀)).mulVec
        (dbarCoord B a y₀ (s • v₀) (s • fderiv ℝ (fun _ : PlaneCoord => v₀) y₀)) := by
  have hy₀'_b : B.bundle.S.change a b y₀ ∈ (B.bundle.S.chart b).target :=
    (B.bundle.S.chart b).map_source hy₀.2
  have htgt : (expChart B a (y₀, s • v₀), baseMap B a y₀) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (hg.2.2.2.1.2.2.2.2.2.2.1 _ hs_src).1).1
  obtain ⟨hexp_eq, dU, hd_a, hd_b⟩ :=
    exists_local_exp_deriv hg B hS a b hy₀ v₀ hfb_def hfb_d hs_src
  exact dbar_overlap_algebra hg B a b hy₀ (s • v₀) (s • fb (B.bundle.S.change a b y₀))
    (s • fderiv ℝ (fun _ : PlaneCoord => v₀) y₀) (s • fderiv ℝ fb (B.bundle.S.change a b y₀))
    (expChart B a (y₀, s • v₀)) rfl hexp_eq htgt dU
    (hd_a (planeDir 0))
    (by have h := hd_a (planeDir 1); rw [chartMap_mfderiv_j B a hy₀.1] at h; simpa [NormalizingSurface.j] using h)
    (hd_b (planeDir 0))
    (by have h := hd_b (planeDir 1); rw [chartMap_mfderiv_j B b hy₀'_b] at h; simpa [NormalizingSurface.j] using h)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
