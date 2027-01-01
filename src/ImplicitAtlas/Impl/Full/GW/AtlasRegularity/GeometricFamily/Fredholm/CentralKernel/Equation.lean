/- DRAFT, not yet type-checked. The linearized equation of the central fibre at one point,
read in a holomorphic surface coordinate and a target chart. -/
import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.PDE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Frame
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Linearize
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Assemble

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric Asymptotics
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

/-- The product rule when the second factor is only continuous and the first vanishes to
second order. -/
lemma hasDerivAt_zero_smul_continuous {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : ℝ → ℝ} {r : ℝ → Y} (hc : HasDerivAt c 0 0) (hc0 : c 0 = 0) (hr : ContinuousAt r 0) :
    HasDerivAt (fun s => c s • r s) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hc ⊢
  simp only [zero_add, hc0, sub_zero, smul_zero, zero_smul] at hc ⊢
  have hr' : r =O[𝓝 0] (fun _ => (1 : ℝ)) := hr.tendsto.isBigO_one ℝ
  simpa using hc.smul_isBigO hr'

lemma triv_snd_eq_mfderiv {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] {x x₀ : X}
    (hx : x ∈ (chartAt V x₀).source) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) X)).2 =
      (show V from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) x v) := by
  have hχ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x₀) x :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, V)) hx
  have e : (⇑(chartAt V x₀) : X → V) = ⇑(extChartAt 𝓘(ℝ, V) x₀) := rfl
  rw [e, TangentBundle.trivializationAt_apply, hχ.mfderiv]
  rfl

variable {I : Context} {g : G I} {w : W g}

set_option maxHeartbeats 1600000 in
/-- The linearized equation at the point `ζ₁`. Here `z` is a holomorphic surface coordinate,
`x₀` the centre of the target chart, and `Φ` a smooth representative of the perturbation term
along the ray through `κ`, depending on finitely many parameters `m s`. -/
lemma chart_equation (hg : g.Good) (hw : w.Good) (κ : w.K)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {z : ℂ → g.D.Riem 0}
    (hz : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z Ω)
    {ζ₁ : ℂ} (h1 : ζ₁ ∈ Ω)
    (hhol : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ₁ (Complex.I : ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ₁ (1 : ℂ)))
    (hreg : ((g.D.norm 0).ν (z ζ₁)).val ∈ g.D.reg)
    (hsec : letI := I.J.ac.manifold
      ∀ ζ ∈ Ω, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2
        (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
          w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) (z ζ))
    (x₀ : I.X)
    (hχ : letI := I.J.ac.manifold
      ∀ ζ ∈ Ω, g.u 0 ((g.D.norm 0).ν (z ζ)) ∈ (chartAt I.V x₀).source)
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {m : ℝ → M} {m' : M} (hm : HasDerivAt m m' 0)
    {Φ : M × ℂ × I.V → I.V} {O : Set (M × ℂ × I.V)} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hmO : letI := I.J.ac.manifold
      (m 0, ζ₁, chartAt I.V x₀ (g.u 0 ((g.D.norm 0).ν (z ζ₁)))) ∈ O)
    (hpert : letI := I.J.ac.manifold
      ∀ᶠ s : ℝ in 𝓝 0,
        ∀ hx : ∀ i, (w.pts 0 (s • κ.val) i).val ∈ g.D.reg,
          let T : I.X := g.tube.exp (g.u 0 ((g.D.norm 0).ν (z ζ₁)))
            (s • w.fld 0 κ.val ((g.D.norm 0).ν (z ζ₁)))
          (show I.V from mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V x₀) T
            (g.D.S.lam.pullback (w.tuple 0 (s • κ.val)).param (g.D.base 0)
              (fun i => (w.pts 0 (s • κ.val) i).val)
              (fun i => ⟨hx i, (w.pts 0 (s • κ.val) i).property⟩) (z ζ₁) T
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ₁ (1 : ℂ))))
          = Φ (m s, ζ₁, chartAt I.V x₀ T)) :
    letI := I.J.ac.manifold
    letI := I.J.ac.finite
    let uh : ℂ → I.V := fun ζ => chartAt I.V x₀ (g.u 0 ((g.D.norm 0).ν (z ζ)))
    let wh : ℂ → I.V := fun ζ => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
      (⟨g.u 0 ((g.D.norm 0).ν (z ζ)), w.fld 0 κ.val ((g.D.norm 0).ν (z ζ))⟩ : I.TX)).2
    let J : I.V → I.V →L[ℝ] I.V := chartJ I.J (chartAt I.V x₀)
    let F : I.V := (2 : ℝ) • J (uh ζ₁) (Φ (m 0, ζ₁, uh ζ₁))
    fderiv ℝ uh ζ₁ Complex.I = J (uh ζ₁) (fderiv ℝ uh ζ₁ 1) + F ∧
    fderiv ℝ wh ζ₁ Complex.I = J (uh ζ₁) (fderiv ℝ wh ζ₁ 1) +
      fderiv ℝ J (uh ζ₁) (wh ζ₁) (fderiv ℝ uh ζ₁ 1) +
      (J (uh ζ₁) (fderiv ℝ J (uh ζ₁) (wh ζ₁) F) +
        (2 : ℝ) • J (uh ζ₁) (fderiv ℝ Φ (m 0, ζ₁, uh ζ₁) (m', 0, wh ζ₁))) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  intro uh wh J F
  have hT := hg.2.2.2.1
  let ξ : ℂ → I.X := fun ζ => g.u 0 ((g.D.norm 0).ν (z ζ))
  let v : ℂ → I.V := fun ζ => w.fld 0 κ.val ((g.D.norm 0).ν (z ζ))
  let σ : ℂ → I.TX := fun ζ => ⟨ξ ζ, v ζ⟩
  have h2n : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hσat : ∀ ζ ∈ Ω, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2 σ ζ := fun ζ hζ =>
    (hsec ζ hζ).comp ζ ((hz.contMDiffAt (hΩ.mem_nhds hζ)).of_le h2n)
  have hξat : ∀ ζ ∈ Ω, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) 2 ξ ζ := fun ζ hζ =>
    ((Bundle.contMDiff_proj (n := 2) (TangentSpace 𝓘(ℝ, I.V))).contMDiffAt).comp ζ (hσat ζ hζ)
  let χ : PartialHomeomorph I.X I.V := chartAt I.V x₀
  have hatlas : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, I.V)) x₀
  have hbase : ∀ ζ ∈ Ω, ξ ζ ∈ χ.source := hχ
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hebase : ∀ x ∈ χ.source, x ∈ e.baseSet := fun x hx => hx
  have hwhat : ∀ ζ ∈ Ω, ContDiffAt ℝ 2 wh ζ := fun ζ hζ =>
    ((e.contMDiffAt_iff (e.mem_source.2 (hebase _ (hbase ζ hζ)))).1 (hσat ζ hζ)).2.contDiffAt
  have hzeroTriv : ∀ x ∈ e.baseSet, (e ⟨x, (0 : I.V)⟩).2 = (0 : I.V) :=
    fun x hx => (e.linear ℝ hx).map_zero
  have hJ : ContDiffOn ℝ ∞ J χ.target := chartJ_contDiffOn I.J χ hatlas
  have hsq : ∀ y ∈ χ.target, ∀ a, J y (J y a) = -a := fun y hy a => chartJ_sq I.J χ hatlas hy a
  -- the two-parameter family in the chart
  let H : ℝ × ℂ → I.X := fun p => g.tube.exp (ξ p.2) (p.1 • v p.2)
  let U : ℝ × ℂ → I.V := fun p => χ (H p)
  have hexp0 : ∀ x : I.X, g.tube.exp x 0 = x := fun x => (hT.2.2.2.2.2.1 x).2.1
  have ht : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V).tangent 2
      (fun p : ℝ × ℂ => (⟨ξ p.2, p.1 • v p.2⟩ : I.TX)) (0, ζ₁) := by
    have hξ2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V) 2 (fun p : ℝ × ℂ => ξ p.2) (0, ζ₁) :=
      ContMDiffAt.comp (g := ξ) (f := Prod.snd) (0, ζ₁) (hξat ζ₁ h1) contDiffAt_snd.contMDiffAt
    have hw2 : ContDiffAt ℝ 2 (fun p : ℝ × ℂ => wh p.2) (0, ζ₁) :=
      ContDiffAt.comp (g := wh) (f := Prod.snd) (0, ζ₁) (hwhat ζ₁ h1) contDiffAt_snd
    refine (e.contMDiffAt_iff (e.mem_source.2 (hebase _ (hbase ζ₁ h1)))).2 ⟨?_, ?_⟩
    · exact hξ2
    · have : ContDiffAt ℝ 2 (fun p : ℝ × ℂ => p.1 • wh p.2) (0, ζ₁) := contDiffAt_fst.smul hw2
      refine this.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hΩ.mem_nhds h1)] with p hp
      exact (e.linear ℝ (hebase _ (hbase p.2 hp))).map_smul p.1 (v p.2)
  have h0src : (⟨ξ ζ₁, (0 : ℝ) • v ζ₁⟩ : I.TX) ∈ g.tube.source := by
    rw [zero_smul]
    exact (hT.2.2.2.2.2.1 _).1
  have hH : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V) 2 H (0, ζ₁) :=
    ((hT.2.2.1.contMDiffAt (hT.1.mem_nhds h0src)).of_le h2n).comp (0, ζ₁) ht
  have hH0 : H (0, ζ₁) = ξ ζ₁ := by
    show g.tube.exp (ξ ζ₁) ((0 : ℝ) • v ζ₁) = ξ ζ₁
    rw [zero_smul, hexp0]
  have hχsm : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) 2 χ (H (0, ζ₁)) := by
    rw [hH0]
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀)).contMDiffAt
      (χ.open_source.mem_nhds (hbase ζ₁ h1))).of_le h2n
  have hUc : ContDiffAt ℝ 2 U (0, ζ₁) := (hχsm.comp (0, ζ₁) hH).contDiffAt
  have hU0 : ∀ y, U (0, y) = uh y := fun y => by
    show χ (g.tube.exp (ξ y) ((0 : ℝ) • v y)) = χ (ξ y)
    rw [zero_smul, hexp0]
  have htg : U (0, ζ₁) ∈ χ.target := by
    show χ (H (0, ζ₁)) ∈ χ.target
    rw [hH0]
    exact χ.map_source (hbase ζ₁ h1)
  have hJd : DifferentiableAt ℝ J (U (0, ζ₁)) :=
    (hJ.contDiffAt (χ.open_target.mem_nhds htg)).differentiableAt (by exact_mod_cast le_top)
  have h2 : ∀ᶠ y in 𝓝 (U (0, ζ₁)), ∀ a, J y (J y a) = -a :=
    Filter.mem_of_superset (χ.open_target.mem_nhds htg) hsq
  -- the fibre derivative of the family
  have hUsat : ∀ y ∈ Ω, HasDerivAt (fun s => U (s, y)) (wh y) 0 := by
    intro y hy
    have h0s : (⟨ξ y, 0⟩ : I.TX) ∈ g.tube.source := (hT.2.2.2.2.2.1 _).1
    have hexpd : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (ξ y)) 0 := by
      have h1' : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞
          (fun a : I.V => (⟨ξ y, a⟩ : I.TX)) 0 :=
        contMDiffAt_tangentBundle_const_base contDiffAt_id
      exact ((hT.2.2.1.contMDiffAt (hT.1.mem_nhds h0s)).comp (0 : I.V) h1').mdifferentiableAt
        (by simp)
    exact deriv_chart_exp (x₀ := x₀) (v := v y) hexpd (hexp0 _) (hT.2.2.2.2.2.1 _).2.2.1 (hbase y hy)
  -- the residual along the ray through κ
  let zz : g.D.Riem 0 := z ζ₁
  let dz : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ₁
  let v₀ : ℂ := dz 1
  let x : I.X := ξ ζ₁
  let T : ℝ → ℂ → I.X := fun s ζ => H (s, ζ)
  let A : ℝ → I.V := fun s => w.form 0 ((w.f 0).F (s • κ.val)) zz v₀
  let M' : ℝ → I.V → I.V := fun s a => (e ⟨T s ζ₁, g.tube.pt x (T s ζ₁) a⟩).2
  let Q : ℝ → I.V := fun s => Φ (m s, ζ₁, U (s, ζ₁))
  let res : ℝ → I.V := fun s => (1 / 2 : ℝ) •
    (fderiv ℝ (fun y => U (s, y)) ζ₁ 1 +
      J (U (s, ζ₁)) (fderiv ℝ (fun y => U (s, y)) ζ₁ Complex.I)) + Q s
  have hEq : w.EquationAt 0 := (hw.2.2.2.2.2.self_of_nhds).2.1
  have hF0 : (w.f 0).F 0 = 0 := hw.2.1
  have hA0 : A 0 = 0 := by
    show w.form 0 ((w.f 0).F ((0 : ℝ) • κ.val)) zz v₀ = 0
    rw [zero_smul, hF0, map_zero]
    rfl
  have hDκ : (w.f 0).D κ.val = 0 := by
    show fderiv ℝ (w.f 0).F 0 κ.val = 0
    exact LinearMap.mem_ker.1 κ.2
  have hA : HasDerivAt A 0 0 := by
    have h := hEq.2.2.2 κ.val zz hreg v₀
    have e0 : w.form 0 ((w.f 0).D κ.val) zz v₀ = 0 := by
      rw [hDκ, map_zero]
      rfl
    rwa [e0] at h
  obtain ⟨C, r, -, hr, hemb⟩ := hw.2.2.2.2.1
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, ‖s • κ.val‖ ≤ r := by
    have hc : Continuous fun s : ℝ => ‖s • κ.val‖ := (continuous_id.smul continuous_const).norm
    have : ‖(0 : ℝ) • κ.val‖ < r := by rw [zero_smul, norm_zero]; exact hr
    exact (hc.continuousAt.eventually_lt_const this).mono fun s hs => hs.le
  have hTcont : ContinuousAt (fun s : ℝ => T s ζ₁) 0 := by
    have hp : ContinuousAt (fun s : ℝ => (s, ζ₁)) 0 :=
      (continuous_id.prod_mk continuous_const).continuousAt
    exact ContinuousAt.comp (g := H) (f := fun s : ℝ => (s, ζ₁)) hH.continuousAt hp
  have hTmem : ∀ᶠ s : ℝ in 𝓝 0, T s ζ₁ ∈ χ.source := by
    refine hTcont.preimage_mem_nhds (χ.open_source.mem_nhds ?_)
    show H (0, ζ₁) ∈ χ.source
    rw [hH0]
    exact hbase ζ₁ h1
  have hres : ∀ᶠ s : ℝ in 𝓝 0, res s = M' s (A s) := by
    filter_upwards [hsmall, hTmem, hpert] with s hs hsT hps
    have hdom : s • κ.val ∈ w.dom 0 := (hemb.self_of_nhds (s • κ.val)).1 hs
    have hsrc : ∀ q : g.D.C 0, (⟨g.u 0 q, s • w.fld 0 κ.val q⟩ : I.TX) ∈ g.tube.source := by
      intro q
      have := hdom.2.2.1 q
      rwa [map_smul] at this
    obtain ⟨hx, -, hR⟩ := hEq.1 _ hdom
    -- the moved map on the whole surface
    let Hs : g.D.Riem 0 → I.X := fun z' =>
      g.tube.exp (g.u 0 ((g.D.norm 0).ν z')) (s • w.fld 0 κ.val ((g.D.norm 0).ν z'))
    have hHs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) 2 Hs zz := by
      have hsec' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2
          (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
            s • w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) zz := by
        have h1' := hsec ζ₁ h1
        have hb : g.u 0 ((g.D.norm 0).ν zz) ∈
            (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V))
              (g.u 0 ((g.D.norm 0).ν zz))).baseSet :=
          mem_chart_source I.V _
        let e' := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) (g.u 0 ((g.D.norm 0).ν zz))
        have h1'' := (e'.contMDiffAt_iff (e'.mem_source.2 hb)).1 h1'
        refine (e'.contMDiffAt_iff (e'.mem_source.2 hb)).2 ⟨h1''.1, ?_⟩
        refine ((contMDiffAt_const (c := s)).smul h1''.2).congr_of_eventuallyEq ?_
        filter_upwards [h1''.1.continuousAt.preimage_mem_nhds
          (e'.open_baseSet.mem_nhds hb)] with y hy
        exact (e'.linear ℝ hy).map_smul s _
      exact ((hT.2.2.1.contMDiffAt (hT.1.mem_nhds (hsrc _))).of_le h2n).comp zz hsec'
    have hmap : (fun l => (w.tuple 0 (s • κ.val)).map ((g.D.norm 0).ν l)) = Hs := by
      funext l
      show g.tube.exp _ (w.fld 0 (s • κ.val) _) = g.tube.exp _ (s • _)
      rw [map_smul]
      rfl
    have hpt : (w.tuple 0 (s • κ.val)).map ((g.D.norm 0).ν zz) = T s ζ₁ := congrFun hmap zz
    -- the residual of the moved map is the transport of A s
    have hR' := hR zz hreg v₀
    rw [hmap, hpt] at hR'
    let L : ℂ → I.V := fun a => g.D.S.lam.pullback (w.tuple 0 (s • κ.val)).param (g.D.base 0)
      (fun i => (w.pts 0 (s • κ.val) i).val)
      (fun i => ⟨hx i, (w.pts 0 (s • κ.val) i).property⟩) zz (T s ζ₁) a
    let R : I.V := gwResidual ((g.D.norm 0).surface.j zz) (⇑(I.J.ac.endo (T s ζ₁)))
      (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) Hs zz)) L v₀
    have hAR : A s = g.tube.pt (T s ζ₁) x R := hR'
    have htar : (x, T s ζ₁) ∈ g.tube.target :=
      (hT.2.2.2.2.2.2.1 ⟨x, s • v ζ₁⟩ (hsrc ((g.D.norm 0).ν zz))).1
    have htar' : (T s ζ₁, x) ∈ g.tube.target := (hT.2.2.2.2.2.2.2 _ _ htar).1
    have hRpt : g.tube.pt x (T s ζ₁) (A s) = R := by
      rw [hAR]
      exact ((hT.2.2.2.2.2.2.2 _ _ htar').2.2.2 R).1
    -- derivatives of the chart expression
    have hzd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ₁ :=
      (hz.contMDiffAt (hΩ.mem_nhds h1)).mdifferentiableAt (by simp)
    have hHsd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) Hs (z ζ₁) :=
      hHs.mdifferentiableAt (by norm_num)
    have hχd : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (T s ζ₁) :=
      mdifferentiableAt_atlas (I := 𝓘(ℝ, I.V)) (chart_mem_atlas I.V x₀) hsT
    let D₁ : ℂ →L[ℝ] I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) Hs zz
    let P₁ : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (T s ζ₁)
    have hdU : fderiv ℝ (fun y => U (s, y)) ζ₁ = P₁.comp (D₁.comp dz) := by
      have e1 : (fun y => U (s, y)) = χ ∘ (Hs ∘ z) := rfl
      rw [e1, ← mfderiv_eq_fderiv, mfderiv_comp (g := χ) (f := Hs ∘ z) ζ₁ hχd (hHsd.comp ζ₁ hzd),
        mfderiv_comp ζ₁ hHsd hzd]
      rfl
    have hUT : U (s, ζ₁) = χ (T s ζ₁) := rfl
    have hz1 : dz Complex.I = (g.D.norm 0).surface.j zz (dz 1) := hhol
    have hJχ : ∀ a : I.V, J (χ (T s ζ₁)) (P₁ a) = P₁ (I.J.ac.endo (T s ζ₁) a) :=
      fun a => chartJ_mfderiv I.J χ hatlas hsT a
    have hPR : P₁ R = (1 / 2 : ℝ) •
        (P₁ (D₁ (dz 1)) + P₁ (I.J.ac.endo (T s ζ₁) (D₁ (dz Complex.I)))) + P₁ (L v₀) := by
      have e2 : R = (1 / 2 : ℝ) •
          (D₁ (dz 1) + (show I.V from I.J.ac.endo (T s ζ₁) (D₁ (dz Complex.I)))) + L v₀ := by
        rw [hz1]
        rfl
      rw [e2, map_add, map_smul, map_add]
    have hQP : Q s = P₁ (L v₀) := (hps hx).symm
    have hres_s : res s = P₁ R := by
      show (1 / 2 : ℝ) • (fderiv ℝ (fun y => U (s, y)) ζ₁ 1 +
        J (U (s, ζ₁)) (fderiv ℝ (fun y => U (s, y)) ζ₁ Complex.I)) + Q s = P₁ R
      rw [hdU, hUT, hPR, hQP]
      show (1 / 2 : ℝ) • (P₁ (D₁ (dz 1)) + J (χ (T s ζ₁)) (P₁ (D₁ (dz Complex.I)))) + _ = _
      rw [hJχ]
    rw [hres_s]
    refine Eq.trans ?_ (triv_snd_eq_mfderiv hsT (g.tube.pt x (T s ζ₁) (A s))).symm
    exact congrArg (fun a => P₁ a) hRpt.symm
  have h0res : res 0 = 0 := by
    rw [hres.self_of_nhds]
    show (e ⟨T 0 ζ₁, g.tube.pt x (T 0 ζ₁) (A 0)⟩).2 = 0
    have hT0 : T 0 ζ₁ = x := hH0
    rw [hA0, map_zero, hT0]
    exact hzeroTriv _ (hebase _ (hbase ζ₁ h1))
  have hdres : HasDerivAt res 0 0 := by
    let β := Module.finBasis ℝ I.V
    have hsum : ∀ᶠ s : ℝ in 𝓝 0, (∑ i, (β.repr (A s) i) • M' s (β i)) = res s := by
      filter_upwards [hres, hTmem] with s hs hsT
      have hlin := e.linear ℝ (hebase _ hsT)
      let L : I.V →ₗ[ℝ] I.V :=
        IsLinearMap.mk' (fun u : I.V => (e ⟨T s ζ₁, u⟩).2) ⟨hlin.map_add, hlin.map_smul⟩
      have hM : ∀ a : I.V, M' s a = (L.comp (g.tube.pt x (T s ζ₁)).toLinearMap) a := fun a => rfl
      rw [hs, hM]
      conv_rhs => rw [← β.sum_repr (A s)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hM]
    have hterm : ∀ i, HasDerivAt (fun s => (β.repr (A s) i) • M' s (β i)) 0 0 := by
      intro i
      refine hasDerivAt_zero_smul_continuous (c := fun s => β.repr (A s) i) ?_ ?_ ?_
      · have := (LinearMap.toContinuousLinearMap (β.coord i)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hA
        rw [map_zero] at this
        exact this
      · show β.repr (A 0) i = 0
        rw [hA0, map_zero]
        rfl
      · have hφ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, I.V).tangent ∞
            (fun _ : ℝ => (⟨x, β i⟩ : I.TX)) 0 := contMDiffAt_const
        -- continuity only: transport is smooth along a smooth ray in the base
        have h0s : (⟨x, 0⟩ : I.TX) ∈ g.tube.source := (hT.2.2.2.2.2.1 x).1
        have hψ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, I.V) ∞
            (fun s : ℝ => g.tube.exp x (s • v ζ₁)) 0 := by
          have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, I.V).tangent ∞
              (fun s : ℝ => (⟨x, s • v ζ₁⟩ : I.TX)) 0 :=
            contMDiffAt_tangentBundle_const_base (contDiffAt_id.smul contDiffAt_const)
          have h0s' : (⟨x, (0 : ℝ) • v ζ₁⟩ : I.TX) ∈ g.tube.source := by
            rw [zero_smul]; exact h0s
          exact ContMDiffAt.comp (g := fun t : I.TX => g.tube.exp t.1 t.2)
            (f := fun s : ℝ => (⟨x, s • v ζ₁⟩ : I.TX)) (0 : ℝ)
            (hT.2.2.1.contMDiffAt (hT.1.mem_nhds h0s')) hray
        have hψ0 : g.tube.exp x ((0 : ℝ) • v ζ₁) = x := by rw [zero_smul, hexp0]
        have htgt : (x, g.tube.exp x ((0 : ℝ) • v ζ₁)) ∈ g.tube.target := by
          rw [hψ0]
          have hm' := (hT.2.2.2.2.2.2.1 ⟨x, 0⟩ h0s).1
          rwa [hexp0] at hm'
        have hall := tube_pt_contMDiffAt g hg hφ hψ htgt
        have hb0 : g.tube.exp x ((0 : ℝ) • v ζ₁) ∈ e.baseSet := by
          rw [hψ0]
          exact hebase _ (hbase ζ₁ h1)
        exact ((e.contMDiffAt_iff (e.mem_source.2 hb0)).1 hall).2.continuousAt
    have := HasDerivAt.sum (u := Finset.univ) fun i _ => hterm i
    rw [Finset.sum_const_zero] at this
    exact this.congr_of_eventuallyEq (hsum.mono fun s hs => hs.symm)
  -- the perturbation along the ray is differentiable
  have hQ : HasDerivAt Q (fderiv ℝ Φ (m 0, ζ₁, U (0, ζ₁)) (m', 0, wh ζ₁)) 0 := by
    have hp : HasDerivAt (fun s => (m s, ζ₁, U (s, ζ₁))) (m', (0 : ℂ), wh ζ₁) 0 :=
      hm.prod ((hasDerivAt_const (0 : ℝ) ζ₁).prod (hUsat ζ₁ h1))
    have hmem : (m 0, ζ₁, U (0, ζ₁)) ∈ O := by rw [hU0]; exact hmO
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (m 0, ζ₁, U (0, ζ₁))) (m 0, ζ₁, U (0, ζ₁)) :=
      ((hΦ.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    exact hΦd.comp_hasDerivAt (0 : ℝ) hp
  -- apply the linearized equation
  have hlin := linearized (E := I.V) (J := J) (U := U) (z := ζ₁) hUc hJd h2 hQ
    (P := fun _ => ContinuousLinearMap.id ℝ I.V) (P' := 0)
    (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ I.V)) (fun _ => rfl)
    res (fun _ => rfl) h0res hdres
  have hu' : (fun y => U (0, y)) = uh := funext hU0
  have hw' : (fun y => deriv (fun s => U (s, y)) 0) =ᶠ[𝓝 ζ₁] wh := by
    filter_upwards [hΩ.mem_nhds h1] with y hy
    exact (hUsat y hy).deriv
  have hQ0 : Q 0 = Φ (m 0, ζ₁, uh ζ₁) := by
    show Φ (m 0, ζ₁, U (0, ζ₁)) = _
    rw [hU0]
  have hwz : deriv (fun s => U (s, ζ₁)) 0 = wh ζ₁ := hw'.self_of_nhds
  dsimp only at hlin
  rw [hu', hw'.fderiv_eq, hwz, hQ0, hU0] at hlin
  exact hlin

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
