import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FrameSmooth

/-!
# Continuity of weighted `(0,1)`-forms on core disks

Expresses `w.form p η (chartMap B a y) (chartDir B a y)` locally via `g.coreForm` away from
`g.c.middle p (Real.exp (-1 / 4))` to prove continuity in `I.TX`.
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

lemma planeCoord_decomp_aux (v : PlaneCoord) :
    v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
  ext i; fin_cases i <;> simp [planeDir]

/-- Polymorphic `ContMDiffAt.comp` to avoid unfolding concrete model spaces (`TotalM`) during `whnf`. -/
lemma contMDiffAt_comp_poly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
    {f : M → M'} {g : M' → M''} {x : M}
    (hg : ContMDiffAt I' I'' ∞ g (f x)) (hf : ContMDiffAt I I' ∞ f x) :
    ContMDiffAt I I'' ∞ (g ∘ f) x :=
  hg.comp x hf

lemma contMDiffWithinAt_comp_poly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
    {f : M → M'} {g : M' → M''} {s : Set M} {t : Set M'} {x : M}
    (hg : ContMDiffWithinAt I' I'' ∞ g t (f x)) (hf : ContMDiffWithinAt I I' ∞ f s x)
    (hst : MapsTo f s t) :
    ContMDiffWithinAt I I'' ∞ (g ∘ f) s x :=
  hg.comp x hf hst

lemma point_contMDiffAt {I : Context} {g : G I} {p : g.D.P}
    (B : BundleData I g p) (a : B.A) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ (B.bundle.S.chart a).target) :
    letI := g.D.S.P.geom.total
    ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g) ∞
      (fun y => (point g p ((B.bundle.S.chart a).symm y)).val) y₀ := by
  letI := g.D.S.P.geom.total
  have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (chartMap B a) y₀ :=
    (chartMap_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy₀)
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalM I g) ∞ (fun r : g.D.Riem p => ((g.D.norm p).ν r).val) :=
    (g.D.norm p).smooth
  have heq : (fun y => (point g p ((B.bundle.S.chart a).symm y)).val) =
      (fun r : g.D.Riem p => ((g.D.norm p).ν r).val) ∘ chartMap B a := by
    funext y; exact congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y))
  rw [heq]
  exact (h2 (chartMap B a y₀)).comp y₀ h1

/-- Continuity of `y ↦ ⟨baseMap B a y, w.form p η (chartMap B a y) (chartDir B a y)⟩` at a
regular point lying in `g.c.disks p 1`. -/
lemma form_tx_continuousAt_core {I : Context} {g : G I} {w : W g}
    (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p)
    (B : BundleData I g p) (η : (w.f p).H) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hreg₀ : (point g p ((B.bundle.S.chart a).symm y₀)).val ∈ g.D.reg)
    (hmid : point g p ((B.bundle.S.chart a).symm y₀) ∉ g.c.middle p (Real.exp (-1 / 4))) :
    letI := I.J.ac.manifold
    ContinuousAt (fun y => (⟨baseMap B a y,
      w.form p η (chartMap B a y) (chartDir B a y)⟩ : I.TX)) y₀ := by
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  letI := g.D.S.P.geom.base
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hli, -, -⟩ := hg.1
  obtain ⟨hlin_all, ac, _, hcore_sq, -, -⟩ := hsp.2.2.2.1 η
  set q₀ : g.D.C p := point g p ((B.bundle.S.chart a).symm y₀)
  have hpt_smooth := point_contMDiffAt B a hy₀
  have hreg_ev : ∀ᶠ y in 𝓝 y₀, (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg :=
    hpt_smooth.continuousAt.eventually (g.D.S.P.geom.open_smooth.mem_nhds hreg₀)
  rcases (hg.2.1.2 p hp).2.1 hmid with ⟨i, z₁, hz₁, hqz₁⟩
  have hz₁_2 : z₁ ∈ disk 2 := by
    rw [disk, Metric.mem_ball, dist_zero_right] at hz₁ ⊢; linarith
  have hopen_i : IsOpen (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).1
  have hcoord_inv : LeftInvOn (g.c.coord i) (g.c.fromDisk i) (g.D.Ω ×ˢ disk 2) := (hg.2.1.1 i).2.1
  have hcoord_sm : ContMDiffOn 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord) ∞
      (g.c.coord i) (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).2.2.2
  have hq₀_in : q₀.val ∈ g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2) :=
    ⟨(p, z₁), ⟨hp, hz₁_2⟩, congrArg Subtype.val hqz₁⟩
  let ψ : PlaneCoord → PlaneCoord :=
    fun y => (g.c.coord i (point g p ((B.bundle.S.chart a).symm y)).val).2
  have hψ_cd : ContDiffAt ℝ ∞ ψ y₀ :=
    contDiffAt_snd.comp y₀ (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_comp_poly (hcoord_sm.contMDiffAt (hopen_i.mem_nhds hq₀_in)) hpt_smooth))
  have hψ_y₀ : ψ y₀ = z₁ := by
    have hq_eq : (point g p ((B.bundle.S.chart a).symm y₀)).val = g.c.fromDisk i (p, z₁) :=
      (congrArg Subtype.val hqz₁).symm
    have hinv_eq : g.c.coord i (g.c.fromDisk i (p, z₁)) = (p, z₁) :=
      hcoord_inv (x := (p, z₁)) ⟨hp, hz₁_2⟩
    exact (congrArg (fun x => (g.c.coord i x).2) hq_eq).trans (congrArg Prod.snd hinv_eq)
  have hpatch_ev : ∀ᶠ y in 𝓝 y₀, ψ y ∈ disk 2 ∧ chartMap B a y = g.c.patch p i (ψ y) := by
    filter_upwards [hpt_smooth.continuousAt.eventually (hopen_i.mem_nhds hq₀_in), hreg_ev]
      with y hy_in hy_reg
    rcases hy_in with ⟨⟨p', z'⟩, ⟨hp', hz'⟩, heq_val⟩
    dsimp only at hp' hz'
    have hbase_eq : g.D.base p' = g.D.base p := by
      have h1 : g.D.S.P.F.proj (g.c.fromDisk i (p', z')) = g.D.base p' := (g.c.pos p' i z').2
      have h2 : g.D.S.P.F.proj (point g p ((B.bundle.S.chart a).symm y)).val = g.D.base p :=
        (point g p ((B.bundle.S.chart a).symm y)).2
      rw [← h1, heq_val, h2]
    have hp'_eq : p' = p := by rw [← hli hp', hbase_eq, hli hp]
    rw [hp'_eq] at heq_val
    have hψ_eq : ψ y = z' := by
      have hinv_eq : g.c.coord i (g.c.fromDisk i (p, z')) = (p, z') :=
        hcoord_inv (x := (p, z')) ⟨hp, hz'⟩
      exact (congrArg (fun x => (g.c.coord i x).2) heq_val.symm).trans (congrArg Prod.snd hinv_eq)
    rw [hψ_eq]
    have hreg_r : ((g.D.norm p).ν (chartMap B a y)).val ∈ g.D.reg := by
      unfold chartMap
      rwa [← congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y))]
    refine ⟨hz', (g.D.norm p).unique_lift _ _ hreg_r ?_⟩
    rw [show (g.D.norm p).ν (chartMap B a y) = point g p ((B.bundle.S.chart a).symm y) from
      (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y)).symm]
    exact Subtype.ext heq_val.symm
  have hdir_ev : ∀ᶠ y in 𝓝 y₀,
      chartDir B a y =
        (fderiv ℝ ψ y (planeDir 0)) 0 • g.deriv p (g.c.patch p i) (ψ y) (planeDir 0) +
        (fderiv ℝ ψ y (planeDir 0)) 1 • g.deriv p (g.c.patch p i) (ψ y) (planeDir 1) := by
    filter_upwards [eventually_eventually_nhds.mpr hpatch_ev,
      (hψ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by decide)]
      with y hy hψ_d
    have hcm_eq : chartMap B a =ᶠ[𝓝 y] g.c.patch p i ∘ ψ := hy.mono fun u hu => hu.2
    have hp_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) (ψ y) :=
      (((hg.2.1.2 p hp).2.2.2.1 i).1.contMDiffAt
        (Metric.isOpen_ball.mem_nhds hy.self_of_nhds.1)).mdifferentiableAt (by simp)
    unfold chartDir
    rw [hcm_eq.mfderiv_eq, mfderiv_comp y hp_md (hψ_d.differentiableAt (by norm_num)).mdifferentiableAt]
    let L : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) (ψ y)
    change L (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ψ y (planeDir 0)) = _
    rw [mfderiv_eq_fderiv]
    exact (congrArg L (planeCoord_decomp_aux (fderiv ℝ ψ y (planeDir 0)))).trans
      (by rw [map_add, map_smul, map_smul]; rfl)
  have hform_ev : ∀ᶠ y in 𝓝 y₀,
      (⟨baseMap B a y, w.form p η (chartMap B a y) (chartDir B a y)⟩ : I.TX) =
      frameInvTX g i (ψ y,
        (fderiv ℝ ψ y (planeDir 0)) 0 • (fun k => g.coreForm p (w.form p η) i (ψ y) (0, k)) +
        (fderiv ℝ ψ y (planeDir 0)) 1 • (fun k => g.coreForm p (w.form p η) i (ψ y) (1, k))) := by
    filter_upwards [hpatch_ev, hdir_ev] with y ⟨hy2, hcm⟩ hdir
    have hbase_eq : baseMap B a y = basePt g i (ψ y) := by
      show g.u p (point g p ((B.bundle.S.chart a).symm y)) = g.u 0 (g.c.pos 0 i (ψ y))
      rw [point_eq_norm_ν, show toRiem g p ((B.bundle.S.chart a).symm y) = g.c.patch p i (ψ y) from hcm]
      exact (hg.2.2.2.2.1.2.2 p hp).2.1 i (ψ y) hy2
    obtain ⟨l, hl⟩ := (hlin_all (g.c.patch p i (ψ y))).1
    have hval : w.form p η (chartMap B a y) (chartDir B a y) =
        (g.frame i (ψ y)).symm
          ((fderiv ℝ ψ y (planeDir 0)) 0 • (fun k => g.coreForm p (w.form p η) i (ψ y) (0, k)) +
           (fderiv ℝ ψ y (planeDir 0)) 1 • (fun k => g.coreForm p (w.form p η) i (ψ y) (1, k))) := by
      rw [hcm, hdir, hl, map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hl]
      congr 2 <;> simp [G.coreForm]
    exact Bundle.TotalSpace.ext hbase_eq (heq_of_eq hval)
  have hvec_cont : ContinuousAt
      (fun y => (fderiv ℝ ψ y (planeDir 0)) 0 • (fun k => g.coreForm p (w.form p η) i (ψ y) (0, k)) +
        (fderiv ℝ ψ y (planeDir 0)) 1 • (fun k => g.coreForm p (w.form p η) i (ψ y) (1, k))) y₀ := by
    have hcf : ContinuousAt (g.coreForm p (w.form p η) i) (ψ y₀) :=
      (hcore_sq i).1.continuousAt (Metric.isOpen_ball.mem_nhds (by rwa [hψ_y₀]))
    have hfd : ContinuousAt (fun y => fderiv ℝ ψ y (planeDir 0)) y₀ :=
      (ContinuousLinearMap.apply ℝ PlaneCoord (planeDir 0)).continuous.continuousAt.comp
        ((hψ_cd.fderiv_right (m := 0) (by simp)).continuousAt)
    exact (((continuous_apply 0).continuousAt.comp hfd).smul
      (continuousAt_pi.mpr fun k => (continuous_apply (0, k)).continuousAt.comp
        (hcf.comp hψ_cd.continuousAt))).add
      (((continuous_apply 1).continuousAt.comp hfd).smul
      (continuousAt_pi.mpr fun k => (continuous_apply (1, k)).continuousAt.comp
        (hcf.comp hψ_cd.continuousAt)))
  have hψ₀_mem : ψ y₀ ∈ disk 2 := by rwa [hψ_y₀]
  have hcomp := ContinuousAt.comp
    (f := fun y : PlaneCoord =>
      (ψ y, (fderiv ℝ ψ y (planeDir 0)) 0 • (fun k => g.coreForm p (w.form p η) i (ψ y) (0, k)) +
        (fderiv ℝ ψ y (planeDir 0)) 1 • (fun k => g.coreForm p (w.form p η) i (ψ y) (1, k))))
    (frameInvTX_contMDiffAt g hg i hψ₀_mem _).continuousAt
    (hψ_cd.continuousAt.prod hvec_cont)
  exact hcomp.congr (hform_ev.mono fun y hy => hy.symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
