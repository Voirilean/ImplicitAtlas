import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.CoreFieldReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Lift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Core

/-!
# Bootstrapping the central kernel: parametrized points and the core patches
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

/-- Regularity transported along a local parametrization of a surface. -/
lemma contMDiffAt_of_param {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*}
    [TopologicalSpace N] [ChartedSpace HN N] {f : PlaneCoord → M} {U : Set PlaneCoord}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f U)
    (hb : ∀ y ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f y))
    {S : M → N} (hS : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, PlaneCoord) J 2 (S ∘ f) y)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ U) :
    ∀ᶠ z in 𝓝 (f y₀), ContMDiffAt 𝓘(ℝ, ℂ) J 2 S z := by
  obtain ⟨Ω, h, hΩ, h0, -, -, hhsm, hmaps, hfh⟩ := exists_local_inverse hU hf hb hy₀
  set χ : PartialHomeomorph M ℂ := chartAt ℂ (f y₀) with hχ
  have hN : IsOpen (χ.source ∩ χ ⁻¹' Ω) := χ.continuousOn.isOpen_inter_preimage χ.open_source hΩ
  have hmem : f y₀ ∈ χ.source ∩ χ ⁻¹' Ω := ⟨mem_chart_source ℂ (f y₀), h0⟩
  filter_upwards [hN.mem_nhds hmem] with z hz
  have e : S =ᶠ[𝓝 z] (S ∘ f) ∘ (h ∘ χ) := by
    filter_upwards [hN.mem_nhds hz] with z' hz'
    show S z' = S (f (h (χ z')))
    rw [hfh _ hz'.2, χ.left_inv hz'.1]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ e
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2 χ z :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := f y₀)).contMDiffAt
      (χ.open_source.mem_nhds hz.1)).of_le (WithTop.coe_le_coe.2 le_top)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) 2 h (χ z) :=
    (contMDiffAt_iff_contDiffAt.2 (hhsm.contDiffAt (hΩ.mem_nhds hz.2))).of_le
      (WithTop.coe_le_coe.2 le_top)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) z (hS _ (hmaps hz.2))
    (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) z h2 h1)

variable {I : Context} {g : G I} {w : W g}

set_option maxHeartbeats 3200000 in
/-- The elliptic bootstrap at one point of the normalization, given the two equations in the
holomorphic chart at that point. -/
lemma smooth_of_equations (hg : g.Good) (κ : w.K) {z₀ : g.D.Riem 0}
    (hsec : letI := I.J.ac.manifold
      ∀ᶠ z' in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2
        (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
          w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) z')
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Set ℂ} {Φ : M × ℂ × I.V → I.V} {O : Set (M × ℂ × I.V)} {m₀ m' : M}
    (hΩ : IsOpen Ω) (hζ₀ : chartAt ℂ z₀ z₀ ∈ Ω) (hΩt : Ω ⊆ (chartAt ℂ z₀).target)
    (hsrc : letI := I.J.ac.manifold
      ∀ ζ ∈ Ω, g.u 0 ((g.D.norm 0).ν ((chartAt ℂ z₀).symm ζ)) ∈
        (chartAt I.V (g.u 0 ((g.D.norm 0).ν z₀))).source)
    (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hmO : letI := I.J.ac.manifold
      ∀ ζ ∈ Ω, (m₀, ζ, chartAt I.V (g.u 0 ((g.D.norm 0).ν z₀))
        (g.u 0 ((g.D.norm 0).ν ((chartAt ℂ z₀).symm ζ)))) ∈ O)
    (heq : letI := I.J.ac.manifold
      letI := I.J.ac.finite
      let x₀ : I.X := g.u 0 ((g.D.norm 0).ν z₀)
      let z : ℂ → g.D.Riem 0 := (chartAt ℂ z₀).symm
      let uh : ℂ → I.V := fun ζ => chartAt I.V x₀ (g.u 0 ((g.D.norm 0).ν (z ζ)))
      let wh : ℂ → I.V := fun ζ => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
        (⟨g.u 0 ((g.D.norm 0).ν (z ζ)), w.fld 0 κ.val ((g.D.norm 0).ν (z ζ))⟩ : I.TX)).2
      let J : I.V → I.V →L[ℝ] I.V := chartJ I.J (chartAt I.V x₀)
      ∀ ζ ∈ Ω,
        let F : I.V := (2 : ℝ) • J (uh ζ) (Φ (m₀, ζ, uh ζ))
        fderiv ℝ uh ζ Complex.I = J (uh ζ) (fderiv ℝ uh ζ 1) + F ∧
        fderiv ℝ wh ζ Complex.I = J (uh ζ) (fderiv ℝ wh ζ 1) +
          fderiv ℝ J (uh ζ) (wh ζ) (fderiv ℝ uh ζ 1) +
          (J (uh ζ) (fderiv ℝ J (uh ζ) (wh ζ) F) +
            (2 : ℝ) • J (uh ζ) (fderiv ℝ Φ (m₀, ζ, uh ζ) (m', 0, wh ζ)))) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) z₀ := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun y : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν y)) :=
    (hg.2.2.2.2.1.2.2 0 h0Ω).1
  set x₀ : I.X := g.u 0 ((g.D.norm 0).ν z₀) with hx₀
  set χ : PartialHomeomorph I.X I.V := chartAt I.V x₀ with hχ
  have hatlas : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, I.V)) x₀
  set J : I.V → I.V →L[ℝ] I.V := chartJ I.J χ with hJdef
  have hJ : ContDiffOn ℝ ∞ J χ.target := chartJ_contDiffOn I.J χ hatlas
  set z : ℂ → g.D.Riem 0 := ⇑(chartAt ℂ z₀).symm with hzdef
  set uh : ℂ → I.V := fun ζ => χ (g.u 0 ((g.D.norm 0).ν (z ζ))) with huhdef
  set σ : g.D.Riem 0 → I.TX := fun y => ⟨g.u 0 ((g.D.norm 0).ν y),
    w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ with hσdef
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ with hedef
  set wh : ℂ → I.V := fun ζ => (e (σ (z ζ))).2 with hwhdef
  have hz : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z Ω :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).mono hΩt
  have huh : ContDiffOn ℝ ∞ uh Ω :=
    contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀)).comp (hu_sm.comp_contMDiffOn hz)
        fun ζ hζ => hsrc ζ hζ)
  set ζ₀ : ℂ := chartAt ℂ z₀ z₀ with hζ₀def
  have hz0 : z ζ₀ = z₀ := (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)
  have hzat : ContinuousAt z ζ₀ := hz.continuousOn.continuousAt (hΩ.mem_nhds hζ₀)
  have hev : ∀ᶠ ζ in 𝓝 ζ₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2 σ (z ζ) := by
    have h1 : Tendsto z (𝓝 ζ₀) (𝓝 z₀) := by
      have h2 := hzat.tendsto
      rwa [hz0] at h2
    exact h1.eventually hsec
  obtain ⟨Ω₂, hΩ₂s, hΩ₂, hζΩ₂⟩ := _root_.eventually_nhds_iff.1 hev
  have huh0 : uh ζ₀ = χ x₀ := by
    simp only [huhdef, hz0, hx₀]
  have hSopen : IsOpen {p : ℂ × I.V | p.1 ∈ Ω₂ ∧ p.2 ∈ χ.target ∧ (m₀, p.1, p.2) ∈ O} := by
    refine (hΩ₂.preimage continuous_fst).inter
      ((χ.open_target.preimage continuous_snd).inter (hO.preimage ?_))
    exact continuous_const.prod_mk (continuous_fst.prod_mk continuous_snd)
  have hSmem : (ζ₀, uh ζ₀) ∈ {p : ℂ × I.V | p.1 ∈ Ω₂ ∧ p.2 ∈ χ.target ∧
      (m₀, p.1, p.2) ∈ O} := by
    refine ⟨hζΩ₂, ?_, hmO ζ₀ hζ₀⟩
    rw [huh0]
    exact χ.map_source (mem_chart_source I.V x₀)
  obtain ⟨A, B, hA, hB, hζA, huB, hAB⟩ := isOpen_prod_iff.1 hSopen ζ₀ (uh ζ₀) hSmem
  set Ω' : Set ℂ := (Ω ∩ uh ⁻¹' B) ∩ (A ∩ Ω₂) with hΩ'def
  set U : Set I.V := B ∩ χ.target with hUdef
  have hΩ' : IsOpen Ω' := (huh.continuousOn.isOpen_inter_preimage hΩ hB).inter (hA.inter hΩ₂)
  have hU : IsOpen U := hB.inter χ.open_target
  have hζ' : ζ₀ ∈ Ω' := ⟨⟨hζ₀, huB⟩, hζA, hζΩ₂⟩
  have hsub : Ω' ⊆ Ω := fun ζ hζ => hζ.1.1
  have hJU : ContDiffOn ℝ ∞ J U := hJ.mono inter_subset_right
  have hmU : MapsTo uh Ω' U := fun ζ hζ => ⟨hζ.1.2, χ.map_source (hsrc ζ (hsub hζ))⟩
  have hOmem : ∀ ζ ∈ Ω', ∀ a ∈ U, (m₀, ζ, a) ∈ O := fun ζ hζ a ha =>
    (hAB (show (ζ, a) ∈ A ×ˢ B from ⟨hζ.2.1, ha.1⟩)).2.2
  have hsq : ∀ y ∈ U, ∀ a, J y (J y a) = -a := fun y hy a => chartJ_sq I.J χ hatlas hy.2 a
  -- the source terms
  set F : ℂ × I.V → I.V := fun p => (2 : ℝ) • J p.2 (Φ (m₀, p.1, p.2)) with hFdef
  set H : ℂ × I.V × I.V → I.V := fun p =>
    J p.2.1 (fderiv ℝ J p.2.1 p.2.2 (F (p.1, p.2.1))) +
      (2 : ℝ) • J p.2.1 (fderiv ℝ Φ (m₀, p.1, p.2.1) (m', 0, p.2.2)) with hHdef
  have hF : ContDiffOn ℝ ∞ F (Ω' ×ˢ U) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × I.V => J p.2) (Ω' ×ˢ U) :=
      hJU.comp contDiffOn_snd fun p hp => hp.2
    have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × I.V => Φ (m₀, p.1, p.2)) (Ω' ×ˢ U) :=
      hΦ.comp (contDiffOn_const.prod (contDiffOn_fst.prod contDiffOn_snd))
        fun p hp => hOmem p.1 hp.1 p.2 hp.2
    exact (h1.clm_apply h2).const_smul (2 : ℝ)
  have hH : ContDiffOn ℝ ∞ H (Ω' ×ˢ (U ×ˢ univ)) := by
    have hq : MapsTo (fun p : ℂ × I.V × I.V => p.2.1) (Ω' ×ˢ (U ×ˢ univ)) U :=
      fun p hp => hp.2.1
    have h21 : ContDiffOn ℝ ∞ (fun p : ℂ × I.V × I.V => p.2.1) (Ω' ×ˢ (U ×ˢ univ)) :=
      contDiff_snd.fst.contDiffOn
    have h22 : ContDiffOn ℝ ∞ (fun p : ℂ × I.V × I.V => p.2.2) (Ω' ×ˢ (U ×ˢ univ)) :=
      contDiff_snd.snd.contDiffOn
    have hJ1 : ContDiffOn ℝ ∞ (fun p : ℂ × I.V × I.V => J p.2.1) (Ω' ×ˢ (U ×ˢ univ)) :=
      hJU.comp h21 hq
    have hdJ : ContDiffOn ℝ ∞ (fderiv ℝ J) U :=
      (hJ.fderiv_of_isOpen χ.open_target (m := ∞) (by simp)).mono inter_subset_right
    have hdJ1 : ContDiffOn ℝ ∞ (fun p : ℂ × I.V × I.V => fderiv ℝ J p.2.1)
        (Ω' ×ˢ (U ×ˢ univ)) := hdJ.comp h21 hq
    have hF1 : ContDiffOn ℝ ∞ (fun p : ℂ × I.V × I.V => F (p.1, p.2.1))
        (Ω' ×ˢ (U ×ˢ univ)) :=
      hF.comp (contDiffOn_fst.prod h21) fun p hp => ⟨hp.1, hp.2.1⟩
    have hS : ContDiffOn ℝ ∞ (fun p : ℂ × I.V × I.V =>
        fderiv ℝ Φ (m₀, p.1, p.2.1) (m', 0, p.2.2)) (Ω' ×ˢ (U ×ˢ univ)) :=
      (contDiffOn_source hO hΦ m₀ m').mono fun p hp => hOmem p.1 hp.1 p.2.1 hp.2.1
    exact (hJ1.clm_apply ((hdJ1.clm_apply h22).clm_apply hF1)).add
      ((hJ1.clm_apply hS).const_smul (2 : ℝ))
  have hwh2 : ∀ ζ ∈ Ω', ContDiffAt ℝ 2 wh ζ := by
    intro ζ hζ
    have hσat : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2 (fun ζ => σ (z ζ)) ζ :=
      (hΩ₂s ζ hζ.2.2).comp ζ
        ((hz.contMDiffAt (hΩ.mem_nhds (hsub hζ))).of_le (WithTop.coe_le_coe.2 le_top))
    have hbase : g.u 0 ((g.D.norm 0).ν (z ζ)) ∈ e.baseSet := hsrc ζ (hsub hζ)
    exact ((e.contMDiffAt_iff (e.mem_source.2 hbase)).1 hσat).2.contDiffAt
  have hsm := smooth_pair hΩ' hU hJU hsq hF hH (u := uh) (w := wh)
    ((huh.mono hsub).of_le (WithTop.coe_le_coe.2 le_top))
    (fun ζ hζ => ((hwh2 ζ hζ).of_le one_le_two).contDiffWithinAt) hmU
    (fun ζ hζ => (heq ζ (hsub hζ)).1) (fun ζ hζ => (heq ζ (hsub hζ)).2) hζ'
  have hwsm : ContDiffAt ℝ ∞ wh (extChartAt 𝓘(ℝ, ℂ) z₀ z₀) := by
    have h1 : extChartAt 𝓘(ℝ, ℂ) z₀ z₀ = ζ₀ := by simp [hζ₀def]
    rw [h1]
    exact hsm.2
  refine contMDiffAt_tangent_of_coord (f := fun y : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν y))
    (v := fun y : g.D.Riem 0 => w.fld 0 κ.val ((g.D.norm 0).ν y)) (w := wh) hu_sm.contMDiffAt
    hwsm ?_
  filter_upwards [(chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀)] with y hy
  have h1 : z (extChartAt 𝓘(ℝ, ℂ) z₀ y) = y := by
    have h2 : extChartAt 𝓘(ℝ, ℂ) z₀ y = chartAt ℂ z₀ y := by simp
    rw [h2]
    exact (chartAt ℂ z₀).left_inv hy
  show _ = (e (σ (z (extChartAt 𝓘(ℝ, ℂ) z₀ y)))).2
  rw [h1]

set_option maxHeartbeats 1600000 in
/-- The kernel section is `C²` on the unit disk of each core patch. -/
lemma core_section_two (hg : g.Good) (hw : w.Good) (κ : w.K) (i : Fin g.c.m)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ disk 1) :
    letI := I.J.ac.manifold
    ∀ᶠ z' in 𝓝 (g.c.patch 0 i y₀), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) z' := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hsub : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
  have hcore := (hg.2.1.2 0 h0Ω).2.2.2.1 i
  have hS := ((hw.2.2.2.2.2.self_of_nhds).1).2.2.1 κ.val
  obtain ⟨-, a, b, hc, -, -⟩ := hS
  have hf : ContDiffOn ℝ 3 (g.coreField 0 (w.fld 0 κ.val) i) (disk 1) :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.compactSq_contDiffOn_three
      hk (hc i)
  refine contMDiffAt_of_param (M := g.D.Riem 0) (f := g.c.patch 0 i) (U := disk 1) isOpen_ball
    (hcore.1.mono hsub) (fun y hy => (hcore.2 y (hsub hy)).2) ?_ hy₀
  intro y hy
  have hfr := hg.2.2.2.2.1.2.1 i
  have hpair : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) 2
      (fun y => (y, g.coreField 0 (w.fld 0 κ.val) i y)) y :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prod
      ((hf.contDiffAt (isOpen_ball.mem_nhds hy)).of_le
        (by exact_mod_cast (show (2 : ℕ) ≤ 3 by norm_num))))
  have hat := (hfr.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
    (show (y, g.coreField 0 (w.fld 0 κ.val) i y) ∈ disk 2 ×ˢ univ from
      ⟨hsub hy, mem_univ _⟩))).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 le_top)
  refine (ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord × I.R)) y hat hpair).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  show (⟨g.u 0 (g.c.pos 0 i t), w.fld 0 κ.val (g.c.pos 0 i t)⟩ : I.TX) =
    ⟨g.u 0 (g.c.pos 0 i t),
      (g.frame i t).symm (g.frame i t (w.fld 0 κ.val (g.c.pos 0 i t)))⟩
  rw [LinearEquiv.symm_apply_apply]

/-- The central kernel is smooth at the points of the unit disks of the core patches. -/
lemma core_smooth (hg : g.Good) (hw : w.Good) (κ : w.K) (i : Fin g.c.m)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ disk 1) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
        w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) (g.c.patch 0 i y₀) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  have hsec := core_section_two hg hw κ i hy₀
  obtain ⟨Ω, Φ, O, m₀, m', hΩ, hζ, hΩt, hsrc, hO, hΦ, hmO, heq⟩ :=
    core_equation hg hw κ i (ball_subset_ball (by norm_num) hy₀) hsec
  exact smooth_of_equations hg κ hsec hΩ hζ hΩt hsrc hO hΦ hmO heq

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
