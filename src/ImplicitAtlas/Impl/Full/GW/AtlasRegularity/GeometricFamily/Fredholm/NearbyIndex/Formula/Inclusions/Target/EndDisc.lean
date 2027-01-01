import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.FrameRead
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.EndChainRule
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Local
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Germ

/-! Local disc chart inversion and `W^{k-1,2}` pullback near an unsmoothed node branch. -/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
  (contMDiff_norm_real contMDiff_norm_symm_real)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target

set_option maxHeartbeats 1200000

variable {I : Context}

lemma tube_diag_loc {g : G I} (hg : g.Good) (x : I.X) :
    (x, x) ∈ g.tube.target := by
  have h0 := (hg.2.2.2.1.2.2.2.2.2.1 x).1
  have h1 := (hg.2.2.2.1.2.2.2.2.2.1 x).2.1
  have hmem := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨x, (0 : I.V)⟩ h0).1
  simpa [h1] using hmem

private lemma neck_zero_chart_inv {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p)
    (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool)
    {ζ : g.D.Riem p} (hζ : (g.D.norm p).ν ζ = g.c.pair p j (inc b 0))
    (haxis : ∀ᶠ z in 𝓝 ζ, cmp (!b) (g.c.xy j ((g.D.norm p).ν z).val) = 0)
    {O : Set (g.D.Riem p)} (hO : IsOpen O) (hζO : ζ ∈ O)
    {f : g.D.Riem p → ℂ} (hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O)
    (hfζ : f ζ = 0) (hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ)) :
    ∃ (a : B.A) (W W' : Set PlaneCoord) (σ : PlaneCoord → PlaneCoord) (r₀ : ℝ),
      IsOpen W ∧ IsOpen W' ∧ W ⊆ B.bundle.S.core a ∧ W ⊆ (B.bundle.S.chart a).target ∧
      (∀ r : ℕ, ContDiffOn ℝ r σ W') ∧
      MapsTo σ W' W ∧ HasSmoothChartInverse W' σ ∧
      0 < r₀ ∧ Metric.ball (0 : PlaneCoord) r₀ ⊆ W' ∧
      (∀ y ∈ Metric.ball (0 : ℂ) r₀,
        let z := toRiem g p ((B.bundle.S.chart a).symm (σ (cToP y)))
        z ∈ O ∧ cmp (!b) (g.c.xy j ((g.D.norm p).ν z).val) = 0 ∧
        f z = y ∧ (g.u p ((g.D.norm p).ν z), g.node j) ∈ g.tube.target) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have htO : IsOpen g.tube.target := hg.2.2.2.1.2.1
  have hUs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z : g.D.Riem p => g.u p ((g.D.norm p).ν z)) :=
    (hg.2.2.2.2.1.2.2 p hp).1
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ :=
    (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
  let n := g.D.S.P.norm (g.D.base p)
  set z₀ : (fibCurve g p).N := n.symm ζ
  obtain ⟨a, hza₀, hya₀⟩ := B.bundle.S.core_cover z₀
  set y₀ : PlaneCoord := B.bundle.S.chart a z₀
  set τ : PlaneCoord → g.D.Riem p := fun y => toRiem g p ((B.bundle.S.chart a).symm y)
  have hτ_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ τ (B.bundle.S.chart a).target :=
    toRiem_chart_symm_contMDiffOn B a
  have hy₀t : y₀ ∈ (B.bundle.S.chart a).target :=
    (B.bundle.S.relCompact_core a).2 (subset_closure hya₀)
  have hτy₀ : τ y₀ = ζ := by
    change n ((B.bundle.S.chart a).symm (B.bundle.S.chart a (n.symm ζ))) = ζ
    rw [(B.bundle.S.chart a).left_inv hza₀, n.apply_symm_apply]
  set U_a : Set PlaneCoord := B.bundle.S.core a ∩ τ ⁻¹' O
  have hU_a_tgt : U_a ⊆ (B.bundle.S.chart a).target := fun y hy =>
    (B.bundle.S.relCompact_core a).2 (subset_closure hy.1)
  have hU_a_open : IsOpen U_a :=
    (hτ_sm.continuousOn.mono fun y hy =>
      (B.bundle.S.relCompact_core a).2 (subset_closure hy)).isOpen_inter_preimage
      (B.bundle.S.isOpen_core a) hO
  have hy₀U_a : y₀ ∈ U_a := ⟨hya₀, by simpa [hτy₀] using hζO⟩
  set g_loc : PlaneCoord → PlaneCoord := fun y => cToP (f (τ y))
  have hg_cd : ContDiffOn ℝ ∞ g_loc U_a := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (f ∘ τ) U_a :=
      hfs.comp (hτ_sm.mono hU_a_tgt) (fun _ hy => hy.2)
    exact (cToP.contDiff.contMDiff.comp_contMDiffOn h1).contDiffOn
  have hg_loc_y₀ : g_loc y₀ = 0 := by simp [g_loc, hτy₀, hfζ]
  have hg_bij_y₀ : Function.Bijective (fderiv ℝ g_loc y₀) := by
    have hτ_d : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ y₀ :=
      (hτ_sm.contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy₀t)).mdifferentiableAt
        (by exact_mod_cast le_top)
    have hf_d : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (τ y₀) := by rwa [hτy₀]
    have hc_d : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) cToP (f (τ y₀)) :=
      cToP.contDiff.contMDiff.mdifferentiableAt (by exact_mod_cast le_top)
    have hcomp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) g_loc y₀ =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) cToP (f (τ y₀))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (τ y₀)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ y₀)) := by
      have hft : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (f ∘ τ) y₀ := hf_d.comp y₀ hτ_d
      rw [show g_loc = cToP ∘ (f ∘ τ) from rfl,
        mfderiv_comp y₀ hc_d hft, mfderiv_comp y₀ hf_d hτ_d]; rfl
    have hτ_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ y₀) := by
      let τ_inv : g.D.Riem p → PlaneCoord := fun q => B.bundle.S.chart a (n.symm q)
      have hcn_d : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) τ_inv (τ y₀) := by
        rw [hτy₀]
        have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.bundle.S.chart a) (n.symm ζ) :=
          ((chart_contMDiffOn B a).contMDiffAt ((B.chart_holo a).1.mem_nhds hza₀)).mdifferentiableAt
            (by exact_mod_cast le_top)
        have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n.symm ζ :=
          (contMDiff_norm_symm_real (g.D.base p)).mdifferentiable (by exact_mod_cast le_top) ζ
        exact h1.comp ζ h2
      have hleft : τ_inv ∘ τ =ᶠ[𝓝 y₀] id := by
        filter_upwards [(B.bundle.S.isOpen_target a).mem_nhds hy₀t] with y hy
        change B.bundle.S.chart a (n.symm (n ((B.bundle.S.chart a).symm y))) = y
        rw [n.symm_apply_apply, (B.bundle.S.chart a).right_inv hy]
      have hright : τ ∘ τ_inv =ᶠ[𝓝 (τ y₀)] id := by
        have hopen : IsOpen (n.symm ⁻¹' (B.bundle.S.chart a).source) :=
          (B.chart_holo a).1.preimage (contMDiff_norm_symm_real (g.D.base p)).continuous
        have hmem : τ y₀ ∈ n.symm ⁻¹' (B.bundle.S.chart a).source := by
          rw [hτy₀]; exact hza₀
        filter_upwards [hopen.mem_nhds hmem] with q hq
        change n ((B.bundle.S.chart a).symm (B.bundle.S.chart a (n.symm q))) = q
        rw [(B.bundle.S.chart a).left_inv hq, n.apply_symm_apply]
      have hpt : τ_inv (τ y₀) = y₀ := by
        change B.bundle.S.chart a (n.symm (n ((B.bundle.S.chart a).symm y₀))) = y₀
        rw [n.symm_apply_apply, (B.bundle.S.chart a).right_inv hy₀t]
      exact mfderiv_bijective_of_local_inv hτ_d hcn_d hleft hright hpt
    have hc_bij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) cToP (f (τ y₀))) := by
      rw [mfderiv_eq_fderiv, cToP.hasFDerivAt.fderiv]
      exact ⟨fun u v h => by simpa [pToC_cToP] using congrArg pToC h,
        fun v => ⟨pToC v, cToP_pToC v⟩⟩
    rw [← mfderiv_eq_fderiv, hcomp]
    refine hc_bij.comp ?_
    have hbij' : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (τ y₀)) := by rwa [hτy₀]
    exact hbij'.comp hτ_bij
  set U_a' : Set PlaneCoord := U_a ∩ {y | det2 (fderiv ℝ g_loc y) ≠ 0}
  have hU_a'_open : IsOpen U_a' := by
    have hfd_cont : ContinuousOn (fun y => det2 (fderiv ℝ g_loc y)) U_a := by
      have hfd : ContinuousOn (fderiv ℝ g_loc) U_a :=
        (hg_cd.fderiv_of_isOpen hU_a_open (m := 0) (by simp)).continuousOn
      have hc : ∀ d k : Fin 2, ContinuousOn (fun y => fderiv ℝ g_loc y (planeDir d) k) U_a :=
        fun d k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
          (hfd.clm_apply continuousOn_const)
      exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
    exact hfd_cont.isOpen_inter_preimage hU_a_open isOpen_ne
  have hy₀U_a' : y₀ ∈ U_a' := ⟨hy₀U_a, (det2_ne_zero_iff_bijective _).mpr hg_bij_y₀⟩
  obtain ⟨W, W', σ, hW_open, hW'_open, hy₀W, hW_sub, hσ_cd, hg_maps, hσ_maps, hσg, hgσ⟩ :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.local_inverse hU_a'_open
      (fun deg => (contDiffOn_infty.mp (hg_cd.mono inter_subset_left)) deg)
      (fun y hy => (det2_ne_zero_iff_bijective _).mp hy.2) hy₀U_a'
  have hσ_inf : ContDiffOn ℝ ∞ σ W' := contDiffOn_infty.mpr hσ_cd
  have hW_core : W ⊆ B.bundle.S.core a := fun y hy => (hW_sub hy).1.1
  have hW_tgt : W ⊆ (B.bundle.S.chart a).target := fun y hy => hU_a_tgt (hW_sub hy).1
  have h0W' : (0 : PlaneCoord) ∈ W' := by rw [← hg_loc_y₀]; exact hg_maps hy₀W
  have hσ0 : σ 0 = y₀ := by rw [← hg_loc_y₀]; exact hσg y₀ hy₀W
  have him_σ : σ '' W' = W :=
    Set.Subset.antisymm hσ_maps.image_subset fun y hy => ⟨g_loc y, hg_maps hy, hσg y hy⟩
  have hinv_σ : HasSmoothChartInverse W' σ := by
    rw [HasSmoothChartInverse, him_σ]
    exact ⟨hW_open, g_loc,
      fun deg => ((contDiffOn_infty.mp hg_cd) deg).mono (hW_sub.trans inter_subset_left),
      fun x hx => hgσ x hx⟩
  let κ : ℂ → g.D.Riem p := fun s => τ (σ (cToP s))
  have hκ_sm_W' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ (cToP ⁻¹' W') :=
    (hτ_sm.comp hσ_inf.contMDiffOn fun x hx => hW_tgt (hσ_maps hx)).comp
      cToP.contDiff.contMDiff.contMDiffOn fun _ hs => hs
  have hκx : κ 0 = ζ := by simp [κ, hσ0, hτy₀]
  have h0c : (0 : ℂ) ∈ cToP ⁻¹' W' := by simpa using h0W'
  have hopen_c : IsOpen (cToP ⁻¹' W') := hW'_open.preimage cToP.continuous
  have hκc : Tendsto κ (𝓝 0) (𝓝 ζ) := by
    have := (hκ_sm_W'.continuousOn.continuousAt (hopen_c.mem_nhds h0c)).tendsto
    rwa [hκx] at this
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), κ s ∈ O := hκc.eventually (hO.mem_nhds hζO)
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), cmp (!b) (g.c.xy j ((g.D.norm p).ν (κ s)).val) = 0 :=
    hκc.eventually haxis
  have h3 : ∀ᶠ s in 𝓝 (0 : ℂ), cToP s ∈ W' := hopen_c.mem_nhds h0c
  have h4 : ∀ᶠ s in 𝓝 (0 : ℂ), (g.u p ((g.D.norm p).ν (κ s)), g.node j) ∈ g.tube.target := by
    have hca : ContinuousAt (fun s => (g.u p ((g.D.norm p).ν (κ s)), g.node j)) 0 :=
      (ContinuousAt.comp (g := fun z => g.u p ((g.D.norm p).ν z))
        hUs.continuous.continuousAt
        (hκ_sm_W'.continuousOn.continuousAt (hopen_c.mem_nhds h0c))).prod continuousAt_const
    have hmem : (g.u p ((g.D.norm p).ν (κ 0)), g.node j) ∈ g.tube.target := by
      have hnode : g.u p (g.c.pair p j 0) = g.node j :=
        ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).1 ha
      rw [hκx, hζ, inc_zero]
      change (g.u p (g.c.pair p j 0), g.node j) ∈ g.tube.target
      rw [hnode]; exact tube_diag_loc hg _
    exact hca.eventually_mem (htO.mem_nhds hmem)
  obtain ⟨r₀, hr₀, hall_raw⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and (h2.and (h3.and h4)))
  have hball_W' : Metric.ball (0 : PlaneCoord) r₀ ⊆ W' := fun x hx => by
    have hxC : pToC x ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, norm_pToC]; exact mem_ball_zero_iff.mp hx
    simpa [cToP_pToC] using (hall_raw _ hxC).2.2.1
  refine ⟨a, W, W', σ, r₀, hW_open, hW'_open, hW_core, hW_tgt, hσ_cd, hσ_maps, hinv_σ,
    hr₀, hball_W', fun y hy => ?_⟩
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hall_raw y hy
  refine ⟨hy1, hy2, ?_, hy4⟩
  have he := hgσ (cToP y) hy3
  simpa [g_loc, pToC_cToP] using congrArg pToC he

lemma neck_zero_local_disc {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p)
    (H : B.A → PlaneCoord → I.R)
    (hHcd : ∀ a, ContDiffOn ℝ 1 (H a) (B.bundle.S.core a))
    (hHsob : ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a))
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool)
    {ζ : g.D.Riem p} (hζ : (g.D.norm p).ν ζ = g.c.pair p j (inc b 0))
    (haxis : ∀ᶠ z in 𝓝 ζ, cmp (!b) (g.c.xy j ((g.D.norm p).ν z).val) = 0)
    {O : Set (g.D.Riem p)} (hO : IsOpen O) (hζO : ζ ∈ O)
    {f : g.D.Riem p → ℂ} (hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O)
    (hfζ : f ζ = 0) (hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ)) :
    ∃ (ψ_disc : PlaneCoord → g.D.Riem p) (κ : ℂ → g.D.Riem p) (r₀ : ℝ)
      (F : PlaneCoord → Fin 2 × G.UnitFrame (I := I) → ℝ),
      0 < r₀ ∧
      (∀ s, κ s = ψ_disc (cToP s)) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ (Metric.ball 0 r₀) ∧
      (∀ y ∈ Metric.ball (0 : ℂ) r₀,
        κ y ∈ O ∧ cmp (!b) (g.c.xy j ((g.D.norm p).ν (κ y)).val) = 0 ∧
        f (κ y) = y ∧ (g.u p ((g.D.norm p).ν (κ y)), g.node j) ∈ g.tube.target) ∧
      ContinuousOn F (Metric.ball (0 : PlaneCoord) r₀) ∧
      IsChartSobolevVec (Metric.ball (0 : PlaneCoord) (r₀ / 2)) (g.D.k - 1) 2 F ∧
      (∀ x ∈ Metric.ball (0 : PlaneCoord) r₀,
        ((g.D.norm p).ν (ψ_disc x)).val ∈ g.D.reg → ∀ l : Fin 2 × G.UnitFrame (I := I),
        g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (ψ_disc x))) (g.node j)
          (formOfRep B H (ψ_disc x) (g.deriv p ψ_disc x (planeDir l.1)))) l.2 = F x l) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have hUs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z : g.D.Riem p => g.u p ((g.D.norm p).ν z)) :=
    (hg.2.2.2.2.1.2.2 p hp).1
  obtain ⟨a, W, W', σ, r₀, hW_open, hW'_open, hW_core, hW_tgt, hσ_cd, hσ_maps, hinv_σ,
    hr₀, hball_W', hall⟩ := neck_zero_chart_inv hg hp B j ha b hζ haxis hO hζO hfs hfζ hbij
  let n := g.D.S.P.norm (g.D.base p)
  let τ : PlaneCoord → g.D.Riem p := fun y => toRiem g p ((B.bundle.S.chart a).symm y)
  have hτ_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ τ (B.bundle.S.chart a).target :=
    toRiem_chart_symm_contMDiffOn B a
  have hσ_inf : ContDiffOn ℝ ∞ σ W' := contDiffOn_infty.mpr hσ_cd
  have hσ_inf_ball : ContDiffOn ℝ ∞ σ (Metric.ball (0 : PlaneCoord) r₀) := hσ_inf.mono hball_W'
  let ψ_disc : PlaneCoord → g.D.Riem p := fun x => τ (σ x)
  let κ : ℂ → g.D.Riem p := fun s => ψ_disc (cToP s)
  have hψ_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ ψ_disc (Metric.ball (0 : PlaneCoord) r₀) :=
    hτ_sm.comp hσ_inf_ball.contMDiffOn fun x hx => hW_tgt (hσ_maps (hball_W' hx))
  have hκr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ (Metric.ball 0 r₀) :=
    hψ_sm.comp cToP.contDiff.contMDiff.contMDiffOn fun s hs => by
      show cToP s ∈ Metric.ball 0 r₀
      rw [mem_ball_zero_iff, norm_cToP]; exact mem_ball_zero_iff.mp hs
  have hns_eq : ∀ x, n.symm (ψ_disc x) = (B.bundle.S.chart a).symm (σ x) := fun x =>
    n.symm_apply_apply ((B.bundle.S.chart a).symm (σ x))
  let A_disc : PlaneCoord → I.V ≃ₗ[ℝ] I.R := fun x =>
    (g.tube.pt (g.u p ((g.D.norm p).ν (ψ_disc x))) (g.node j)).trans (g.nodeFrame j)
  have hA_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun t : PlaneCoord × I.R =>
        (⟨g.u p ((g.D.norm p).ν (ψ_disc t.1)), (A_disc t.1).symm t.2⟩ : I.TX))
      (Metric.ball (0 : PlaneCoord) r₀ ×ˢ univ) := by
    have hpt_sm := hg.2.2.2.1.2.2.2.2.1
    have hbase_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
        (fun t : PlaneCoord × I.R => g.u p ((g.D.norm p).ν (ψ_disc t.1)))
        (Metric.ball (0 : PlaneCoord) r₀ ×ˢ univ) :=
      hUs.comp_contMDiffOn (hψ_sm.comp contDiffOn_fst.contMDiffOn (fun t ht => ht.1))
    have hvec_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun t : PlaneCoord × I.R =>
          (⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX))
        (Metric.ball (0 : PlaneCoord) r₀ ×ˢ univ) :=
      (contMDiff_totalSpace_mk (g.node j)).comp_contMDiffOn
        ((LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap).contDiff.comp
          contDiff_snd).contMDiff.contMDiffOn
    have hpair_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R)
        (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
        (fun t : PlaneCoord × I.R =>
          ((⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX),
            g.u p ((g.D.norm p).ν (ψ_disc t.1))))
        (Metric.ball (0 : PlaneCoord) r₀ ×ˢ univ) :=
      hvec_sm.prod_mk hbase_sm
    have hmaps : MapsTo
        (fun t : PlaneCoord × I.R =>
          ((⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX),
            g.u p ((g.D.norm p).ν (ψ_disc t.1))))
        (Metric.ball (0 : PlaneCoord) r₀ ×ˢ univ)
        {q : I.TX × I.X | (q.1.1, q.2) ∈ g.tube.target} := by
      intro t ht
      have hxC : pToC t.1 ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [mem_ball_zero_iff, norm_pToC]; exact mem_ball_zero_iff.mp ht.1
      have hmem := (hall _ hxC).2.2.2
      rw [cToP_pToC] at hmem
      exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hmem).1
    refine (hpt_sm.comp hpair_sm hmaps).congr fun t ht => ?_
    have hxC : pToC t.1 ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, norm_pToC]; exact mem_ball_zero_iff.mp ht.1
    have hmem := (hall _ hxC).2.2.2
    rw [cToP_pToC] at hmem
    have hsymm := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _
      ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hmem).1)).2.2.2
      ((g.nodeFrame j).symm t.2)).1
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (g.tube.pt (g.u p ((g.D.norm p).ν (ψ_disc t.1))) (g.node j)).symm_apply_eq.mpr hsymm.symm
  let N_mat : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
    fun x i₁ j₁ => A_disc x (B.e a ((B.bundle.S.chart a).symm (σ x)) (Pi.single j₁ 1)) i₁
  have hN_cd : ∀ i₁ j₁, ContDiffOn ℝ ∞ (fun x => N_mat x i₁ j₁) (Metric.ball (0 : PlaneCoord) r₀) := by
    intro i₁ j₁
    have hns_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun x => n.symm (ψ_disc x))
        (Metric.ball (0 : PlaneCoord) r₀) :=
      (contMDiff_norm_symm_real (g.D.base p)).comp_contMDiffOn hψ_sm
    have hσ_src : ∀ x ∈ Metric.ball (0 : PlaneCoord) r₀,
        n.symm (ψ_disc x) ∈ (B.bundle.S.chart a).source := fun x hx => by
      rw [hns_eq x]
      exact (B.bundle.S.chart a).map_target (hW_tgt (hσ_maps (hball_W' hx)))
    have hσ_tm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun x => (⟨g.u p ((g.D.norm p).ν (ψ_disc x)),
          B.e a ((B.bundle.S.chart a).symm (σ x)) (Pi.single j₁ 1)⟩ : I.TX))
        (Metric.ball (0 : PlaneCoord) r₀) := by
      have hcomp := (B.e_smooth a (Pi.single j₁ 1)).comp hns_sm hσ_src
      refine hcomp.congr fun x hx => ?_
      have hpt : fibMap g p ((fibCurve g p).ν (n.symm (ψ_disc x))) =
          g.u p ((g.D.norm p).ν (ψ_disc x)) := by
        rw [fibMap_eq_u_norm_nu, toRiem, n.apply_symm_apply]
      exact Bundle.TotalSpace.ext hpt.symm
        (heq_of_eq (congrArg (fun z => B.e a z (Pi.single j₁ 1)) (hns_eq x).symm))
    exact contDiffOn_pi.1 (frame_read_smooth Metric.isOpen_ball hA_sm hσ_tm) i₁
  let M_mat : PlaneCoord → Matrix (Fin 2 × G.UnitFrame (I := I))
      (Fin 2 × G.UnitFrame (I := I)) ℝ := fun x l m =>
    if m.1 = 0 then
      (fderiv ℝ σ x (planeDir l.1)) 0 * N_mat x l.2 m.2 -
      (fderiv ℝ σ x (planeDir l.1)) 1 * (N_mat x * B.bundle.J.J a (σ x)) l.2 m.2
    else 0
  have hM_cd : ContDiffOn ℝ ∞ (fun x l m => M_mat x l m) (Metric.ball (0 : PlaneCoord) r₀) := by
    refine contDiffOn_pi.2 fun l => contDiffOn_pi.2 fun m => ?_
    by_cases hm : m.1 = 0
    · simp only [M_mat, if_pos hm]
      have hdf : ContDiffOn ℝ ∞ (fun x => fderiv ℝ σ x (planeDir l.1)) (Metric.ball (0 : PlaneCoord) r₀) :=
        (hσ_inf_ball.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const
      have hdf0 : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ σ x (planeDir l.1)) 0) (Metric.ball (0 : PlaneCoord) r₀) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hdf
      have hdf1 : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ σ x (planeDir l.1)) 1) (Metric.ball (0 : PlaneCoord) r₀) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hdf
      have hJ_cd : ∀ r₁ s₁, ContDiffOn ℝ ∞ (fun x => B.bundle.J.J a (σ x) r₁ s₁)
          (Metric.ball (0 : PlaneCoord) r₀) := by
        intro r₁ s₁
        have hJ_inf : ContDiffOn ℝ ∞ (fun y => fun r₁ s₁ => B.bundle.J.J a y r₁ s₁)
            (B.bundle.S.chart a).target :=
          contDiffOn_infty.mpr fun deg => B.bundle.J.smooth deg a
        have hJ_rs : ContDiffOn ℝ ∞ (fun y => B.bundle.J.J a y r₁ s₁) (B.bundle.S.chart a).target :=
          contDiffOn_pi.1 (contDiffOn_pi.1 hJ_inf r₁) s₁
        exact hJ_rs.comp hσ_inf_ball fun x hx => hW_tgt (hσ_maps (hball_W' hx))
      have hNJ_cd : ContDiffOn ℝ ∞ (fun x => (N_mat x * B.bundle.J.J a (σ x)) l.2 m.2)
          (Metric.ball (0 : PlaneCoord) r₀) := by
        change ContDiffOn ℝ ∞ (fun x => ∑ r₁, N_mat x l.2 r₁ * B.bundle.J.J a (σ x) r₁ m.2) _
        exact ContDiffOn.sum fun r₁ _ => (hN_cd l.2 r₁).mul (hJ_cd r₁ m.2)
      exact (hdf0.mul (hN_cd l.2 m.2)).sub (hdf1.mul hNJ_cd)
    · simp only [M_mat, if_neg hm]
      exact contDiffOn_const
  let Hext : PlaneCoord → (Fin 2 × G.UnitFrame (I := I)) → ℝ := fun y m => H a y m.2
  let F : PlaneCoord → Fin 2 × G.UnitFrame (I := I) → ℝ := fun x => (M_mat x).mulVec (Hext (σ x))
  have hF_cont : ContinuousOn F (Metric.ball (0 : PlaneCoord) r₀) := by
    refine continuousOn_pi.2 fun l => ?_
    change ContinuousOn (fun x => ∑ m, M_mat x l m * Hext (σ x) m) (Metric.ball (0 : PlaneCoord) r₀)
    exact continuousOn_finset_sum _ fun m _ =>
      (continuousOn_pi.1 (continuousOn_pi.1 hM_cd.continuousOn l) m).mul
        ((continuousOn_pi.1 (hHcd a).continuousOn m.2).comp
          hσ_inf_ball.continuousOn fun x hx => hW_core (hσ_maps (hball_W' hx)))
  have hF_sob : IsChartSobolevVec (Metric.ball (0 : PlaneCoord) (r₀ / 2)) (g.D.k - 1) 2 F := by
    have hrel_ball : IsChartRelCompact (Metric.ball (0 : PlaneCoord) (r₀ / 2))
        (Metric.ball (0 : PlaneCoord) r₀) := by
      have hcl := closure_minimal Metric.ball_subset_closedBall
        (isCompact_closedBall (0 : PlaneCoord) (r₀ / 2)).isClosed
      exact ⟨(isCompact_closedBall (0 : PlaneCoord) (r₀ / 2)).of_isClosed_subset isClosed_closure hcl,
        hcl.trans (Metric.closedBall_subset_ball (by linarith))⟩
    have hrel_W' : IsChartRelCompact (Metric.ball (0 : PlaneCoord) (r₀ / 2)) W' :=
      ⟨hrel_ball.1, hrel_ball.2.trans hball_W'⟩
    have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
    obtain ⟨_, _, T, hT_open, hT_rel, _, hpull⟩ := pullback (Fin 2 × G.UnitFrame (I := I)) W' W
      hW'_open hW_open σ hσ_cd hσ_maps hinv_σ
      (g.D.k - 1) 2 hp2 (Metric.ball (0 : PlaneCoord) (r₀ / 2)) Metric.isOpen_ball hrel_W'
    obtain ⟨_, _, hmul⟩ := matrixMultiplier (Fin 2 × G.UnitFrame (I := I))
      (Metric.ball (0 : PlaneCoord) r₀) Metric.isOpen_ball M_mat
      (fun deg => (contDiffOn_infty.mp hM_cd) deg) (g.D.k - 1) 2 hp2
      (Metric.ball (0 : PlaneCoord) (r₀ / 2)) Metric.isOpen_ball hrel_ball
    have hHext_T : IsChartSobolevVec T (g.D.k - 1) 2 Hext := fun m =>
      restrictChart (B.bundle.S.isOpen_core a) hT_open
        ((subset_closure.trans hT_rel.2).trans hW_core) (hHsob a m.2)
    exact (hmul _ (hpull Hext hHext_T).1).1
  have hF_eq_reg : ∀ x ∈ Metric.ball (0 : PlaneCoord) r₀,
      ((g.D.norm p).ν (ψ_disc x)).val ∈ g.D.reg → ∀ l : Fin 2 × G.UnitFrame (I := I),
      g.nodeFrame j (g.tube.pt (g.u p ((g.D.norm p).ν (ψ_disc x))) (g.node j)
        (formOfRep B H (ψ_disc x) (g.deriv p ψ_disc x (planeDir l.1)))) l.2 = F x l := by
    intro x hx hreg_x l
    rcases l with ⟨d, i₁⟩
    have hya : σ x ∈ B.bundle.S.core a := hW_core (hσ_maps (hball_W' hx))
    have hyt : σ x ∈ (B.bundle.S.chart a).target := hW_tgt (hσ_maps (hball_W' hx))
    have hns : n.symm (ψ_disc x) = (B.bundle.S.chart a).symm (σ x) := hns_eq x
    have hza : n.symm (ψ_disc x) ∈ (B.bundle.S.chart a).source := by
      rw [hns]; exact (B.bundle.S.chart a).map_target hyt
    have hch_x : B.bundle.S.chart a (n.symm (ψ_disc x)) = σ x := by
      rw [hns]; exact (B.bundle.S.chart a).right_inv hyt
    have hderiv_val : g.deriv p ψ_disc x (planeDir d) =
        (((fderiv ℝ σ x (planeDir d)) 0 : ℝ) +
          ((fderiv ℝ σ x (planeDir d)) 1 : ℝ) * Complex.I) * chartDir0 B a (σ x) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ (σ x) :=
        (hτ_sm.contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hyt)).mdifferentiableAt
          (by exact_mod_cast le_top)
      have h2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) σ x :=
        ((hσ_inf_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt
          (by exact_mod_cast le_top)).mdifferentiableAt
      have hch : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ_disc x =
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ (σ x)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) σ x) :=
        mfderiv_comp x h1 h2
      set w : PlaneCoord := fderiv ℝ σ x (planeDir d)
      have hw_dec : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
        ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
      have hval : g.deriv p ψ_disc x (planeDir d) =
          mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ (σ x) w := by
        change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ψ_disc x (planeDir d) = _
        rw [hch]
        change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ (σ x))
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) σ x (planeDir d)) = _
        rw [mfderiv_eq_fderiv]; rfl
      conv_lhs => rw [hval, hw_dec, map_add, _root_.map_smul, _root_.map_smul]
      have hhol : (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ (σ x) (planeDir 1)) =
          Complex.I * chartDir0 B a (σ x) := toRiem_chart_symm_holo B a hyt
      change (w 0 : ℝ) • chartDir0 B a (σ x) +
        (w 1 : ℝ) • (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) τ (σ x) (planeDir 1)) =
        ((w 0 : ℝ) + (w 1 : ℝ) * Complex.I) * chartDir0 B a (σ x)
      rw [hhol, Complex.real_smul, Complex.real_smul]; ring
    have hψ_tr : toRiem g p (n.symm (ψ_disc x)) = ψ_disc x := n.apply_symm_apply (ψ_disc x)
    have hform_val := formOfRep_chart_eval B H hcompat a (n.symm (ψ_disc x)) (σ x) hza hch_x hya
      (by rw [hψ_tr]; exact hreg_x)
      (g.deriv p ψ_disc x (planeDir d)) _ _ hderiv_val
    rw [hψ_tr] at hform_val
    have hA_basis : ∀ v : I.R, A_disc x (B.e a (n.symm (ψ_disc x)) v) i₁ = ∑ j₁, N_mat x i₁ j₁ * v j₁ := by
      intro v
      have hv : v = ∑ j₁ : G.UnitFrame (I := I), v j₁ • (Pi.single j₁ (1 : ℝ) : I.R) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum, map_sum]
      simp only [_root_.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, N_mat]
      refine Finset.sum_congr rfl fun j₁ _ => by rw [hns, mul_comm]
    have hstep : A_disc x (formOfRep B H (ψ_disc x) (g.deriv p ψ_disc x (planeDir d))) i₁ =
        ∑ j₁, N_mat x i₁ j₁ *
          ((fderiv ℝ σ x (planeDir d)) 0 * H a (σ x) j₁ -
           (fderiv ℝ σ x (planeDir d)) 1 * ((B.bundle.J.J a (σ x)).mulVec (H a (σ x)) j₁)) := by
      rw [hform_val, hA_basis]
      refine Finset.sum_congr rfl fun j₁ _ => rfl
    have hrhs : F x (d, i₁) =
        ∑ j₁, (((fderiv ℝ σ x (planeDir d)) 0 * N_mat x i₁ j₁ -
          (fderiv ℝ σ x (planeDir d)) 1 * (N_mat x * B.bundle.J.J a (σ x)) i₁ j₁) * H a (σ x) j₁) := by
      dsimp only [F, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have h1_zero : ∑ j₁, M_mat x (d, i₁) (1, j₁) * Hext (σ x) (1, j₁) = 0 := by
        refine Finset.sum_eq_zero fun j₁ _ => ?_
        have hne : (1 : Fin 2) ≠ 0 := by decide
        simp [M_mat, hne]
      rw [h1_zero, add_zero]
      refine Finset.sum_congr rfl fun j₁ _ => by simp [M_mat, Hext]
    change A_disc x (formOfRep B H (ψ_disc x) (g.deriv p ψ_disc x (planeDir d))) i₁ = F x (d, i₁)
    rw [hstep, hrhs]
    exact mat_mulVec_sub_eq _ _ (N_mat x) (B.bundle.J.J a (σ x)) (H a (σ x)) i₁
  exact ⟨ψ_disc, κ, r₀, F, hr₀, fun _ => rfl, hκr, hall, hF_cont, hF_sob, hF_eq_reg⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target
end
