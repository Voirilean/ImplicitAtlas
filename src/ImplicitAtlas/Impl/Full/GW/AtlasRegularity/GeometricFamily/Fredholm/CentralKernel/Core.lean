/- DRAFT, not yet type-checked. Gap G4: the perturbation term on a core disk, written as a
smooth function in a holomorphic surface coordinate, and the resulting linearized equation. -/
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Perturb
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Charts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel.Equation

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel

variable {I : Context} {g : G I} {w : W g}

/-- The pulled back perturbation is real linear in the surface tangent vector. -/
lemma pullback_lin {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C] {mm : ℕ}
    {F : NodalCurveFamily Mbar C mm} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type} [TopologicalSpace HM] {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    {HC : Type} [TopologicalSpace HC] {IM : ModelWithCorners ℝ EM HM}
    {IC : ModelWithCorners ℝ EC HC} [ChartedSpace HM Mbar] [ChartedSpace HC C]
    {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
    {G : NodalGeometry F IM IC} {J : AlmostComplexStructure IX X} {r : ℕ}
    {E : Type} [AddCommGroup E] [Module ℝ E] (L : NodalPerturbation G J r E)
    (e : E) (s : Mbar) (t : Fin r → C)
    (ht : ∀ i, t i ∈ F.smoothLocus IM IC ∧ F.proj (t i) = s)
    (z : (G.norm s).surface.carrier) (x : X) (a b : ℝ) (u u' : TangentSpace 𝓘(ℝ, ℂ) z) :
    L.pullback e s t ht z x (a • u + b • u') =
      a • L.pullback e s t ht z x u + b • L.pullback e s t ht z x u' := by
  unfold NodalPerturbation.pullback
  dsimp only
  split
  · have hd : (G.norm s).dν z (a • u + b • u') =
        a • (G.norm s).dν z u + b • (G.norm s).dν z u' := by
      apply Subtype.ext
      show mfderiv 𝓘(ℝ, ℂ) IC (fun q => ((G.norm s).ν q).val) z (a • u + b • u') =
        a • mfderiv 𝓘(ℝ, ℂ) IC (fun q => ((G.norm s).ν q).val) z u +
          b • mfderiv 𝓘(ℝ, ℂ) IC (fun q => ((G.norm s).ν q).val) z u'
      rw [map_add, map_smul, map_smul]
    rw [hd, map_add, map_smul, map_smul]
  · rw [smul_zero, smul_zero, add_zero]

/-- The pulled back perturbation is linear in the surface tangent vector. -/
lemma pullback_lin2 (p : g.D.P) (e : g.D.S.E) (t : Fin I.r → g.D.S.P.T)
    (ht : ∀ i, t i ∈ g.D.reg ∧ g.D.S.P.F.proj (t i) = g.D.base p)
    (z : g.D.Riem p) (x : I.X) (a b : ℝ) (u u' : ℂ) :
    letI := I.J.ac.manifold
    (show I.V from g.D.S.lam.pullback e (g.D.base p) t ht z x (a • u + b • u')) =
      a • (show I.V from g.D.S.lam.pullback e (g.D.base p) t ht z x u) +
      b • (show I.V from g.D.S.lam.pullback e (g.D.base p) t ht z x u') := by
  letI := I.J.ac.manifold
  exact pullback_lin g.D.S.lam e (g.D.base p) t ht z x a b u u'

lemma pullback_congr_pts (p : g.D.P) (e : g.D.S.E) {t t' : Fin I.r → g.D.S.P.T} (h : t = t')
    (ht : ∀ i, t i ∈ g.D.reg ∧ g.D.S.P.F.proj (t i) = g.D.base p)
    (ht' : ∀ i, t' i ∈ g.D.reg ∧ g.D.S.P.F.proj (t' i) = g.D.base p)
    (z : g.D.Riem p) (x : I.X) (v : ℂ) :
    g.D.S.lam.pullback e (g.D.base p) t ht z x v =
      g.D.S.lam.pullback e (g.D.base p) t' ht' z x v := by
  subst h
  rfl

set_option maxHeartbeats 3200000 in
/-- The linearized equation near a point of a core disk, with a smooth representative `Φ` of the
perturbation term. -/
lemma core_equation (hg : g.Good) (hw : w.Good) (κ : w.K) (i : Fin g.c.m)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ disk 2)
    (hsec : letI := I.J.ac.manifold
      ∀ᶠ z' in 𝓝 (g.c.patch 0 i y₀), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2
        (fun y : g.D.Riem 0 => (⟨g.u 0 ((g.D.norm 0).ν y),
          w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) z') :
    letI := I.J.ac.manifold
    letI := I.J.ac.finite
    let z₀ : g.D.Riem 0 := g.c.patch 0 i y₀
    let x₀ : I.X := g.u 0 ((g.D.norm 0).ν z₀)
    let z : ℂ → g.D.Riem 0 := (chartAt ℂ z₀).symm
    let uh : ℂ → I.V := fun ζ => chartAt I.V x₀ (g.u 0 ((g.D.norm 0).ν (z ζ)))
    let wh : ℂ → I.V := fun ζ => (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
      (⟨g.u 0 ((g.D.norm 0).ν (z ζ)), w.fld 0 κ.val ((g.D.norm 0).ν (z ζ))⟩ : I.TX)).2
    let J : I.V → I.V →L[ℝ] I.V := chartJ I.J (chartAt I.V x₀)
    ∃ (Ω : Set ℂ) (Φ : (g.D.S.E × Mark I.r) × ℂ × I.V → I.V)
      (O : Set ((g.D.S.E × Mark I.r) × ℂ × I.V)) (m₀ m' : g.D.S.E × Mark I.r),
      IsOpen Ω ∧ chartAt ℂ z₀ z₀ ∈ Ω ∧ Ω ⊆ (chartAt ℂ z₀).target ∧
      (∀ ζ ∈ Ω, g.u 0 ((g.D.norm 0).ν (z ζ)) ∈ (chartAt I.V x₀).source) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ Φ O ∧ (∀ ζ ∈ Ω, (m₀, ζ, uh ζ) ∈ O) ∧
      ∀ ζ ∈ Ω,
        let F : I.V := (2 : ℝ) • J (uh ζ) (Φ (m₀, ζ, uh ζ))
        fderiv ℝ uh ζ Complex.I = J (uh ζ) (fderiv ℝ uh ζ 1) + F ∧
        fderiv ℝ wh ζ Complex.I = J (uh ζ) (fderiv ℝ wh ζ 1) +
          fderiv ℝ J (uh ζ) (wh ζ) (fderiv ℝ uh ζ 1) +
          (J (uh ζ) (fderiv ℝ J (uh ζ) (wh ζ) F) +
            (2 : ℝ) • J (uh ζ) (fderiv ℝ Φ (m₀, ζ, uh ζ) (m', 0, wh ζ))) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  intro z₀ x₀ z uh wh J
  have hT := hg.2.2.2.1
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcore := (hg.2.1.2 0 h0Ω).2.2.2.1 i
  obtain ⟨r, C, idx, hr, -, hmov⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.Basic.proved
      I g w hg hw
  obtain ⟨ζm, hζm⟩ := hmov.self_of_nhds
  -- local inverse of the core chart
  obtain ⟨Ω₁, h, hΩ₁, hζ₀, hΩ₁t, hh0, hhsm, hhmaps, hfh⟩ :=
    exists_local_inverse (M := g.D.Riem 0) (f := g.c.patch 0 i) (U := disk 2)
      isOpen_ball hcore.1 (fun y hy => (hcore.2 y hy).2) hy₀
  set ζ₀ : ℂ := chartAt ℂ z₀ z₀ with hζ₀def
  have hx₀ : basePt g i y₀ = x₀ := rfl
  have hhat : ∀ ζ ∈ Ω₁, ContDiffAt ℝ ∞ h ζ := fun ζ hζ => hhsm.contDiffAt (hΩ₁.mem_nhds hζ)
  -- shrink the coordinate domain
  have hb_cont : ContinuousAt (fun ζ => basePt g i (h ζ)) ζ₀ := by
    have h1 := (basePt_contMDiffAt g hg i (z := h ζ₀) (by rw [hh0]; exact hy₀)).continuousAt
    exact h1.comp (hhat ζ₀ hζ₀).continuousAt
  have hzsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z (chartAt ℂ z₀).target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)
  have hzat : ContinuousAt z ζ₀ :=
    hzsm.continuousOn.continuousAt ((chartAt ℂ z₀).open_target.mem_nhds (hΩ₁t hζ₀))
  have hz0 : z ζ₀ = z₀ := (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)
  have hev : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ Ω₁ ∧ basePt g i (h ζ) ∈ (chartAt I.V x₀).source ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent 2 (fun y : g.D.Riem 0 =>
        (⟨g.u 0 ((g.D.norm 0).ν y), w.fld 0 κ.val ((g.D.norm 0).ν y)⟩ : I.TX)) (z ζ) := by
    refine (hΩ₁.eventually_mem hζ₀).and (Filter.Eventually.and ?_ ?_)
    · refine hb_cont.preimage_mem_nhds ((chartAt I.V x₀).open_source.mem_nhds ?_)
      show basePt g i (h ζ₀) ∈ _
      rw [hh0]
      exact mem_chart_source I.V x₀
    · exact hzat.eventually (hz0.symm ▸ hsec)
  obtain ⟨Ω, hΩsub, hΩ, hζΩ⟩ := _root_.mem_nhds_iff.1 hev
  have hΩ1 : ∀ ζ ∈ Ω, ζ ∈ Ω₁ := fun ζ hζ => (hΩsub hζ).1
  have hy2 : ∀ ζ ∈ Ω, h ζ ∈ disk 2 := fun ζ hζ => hhmaps (hΩ1 ζ hζ)
  have hfz : ∀ ζ ∈ Ω, g.c.patch 0 i (h ζ) = z ζ := fun ζ hζ => hfh ζ (hΩ1 ζ hζ)
  have hub : ∀ ζ ∈ Ω, g.u 0 ((g.D.norm 0).ν (z ζ)) = basePt g i (h ζ) := fun ζ hζ => by
    rw [← hfz ζ hζ]
    rfl
  have hsrc_u : ∀ ζ ∈ Ω, g.u 0 ((g.D.norm 0).ν (z ζ)) ∈ (chartAt I.V x₀).source :=
    fun ζ hζ => by
      rw [hub ζ hζ]
      exact (hΩsub hζ).2.1
  -- the smooth representative
  let χ : PartialHomeomorph I.X I.V := chartAt I.V x₀
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  let Y := (g.D.S.E × Mark I.r) × ℂ × I.V
  let y : Y → PlaneCoord := fun q => h q.2.1
  let a : Y → I.X := fun q => χ.symm q.2.2
  let b : Y → I.X := fun q => basePt g i (y q)
  let v : Y → I.R := fun q => g.frame i (y q) (g.tube.log (b q) (a q))
  let R : Y → Fin 2 → I.R := fun q l k =>
    perturbCoord g idx i (0, y q, q.1.1, q.1.2, v q) (l, k)
  let c : Y → Fin 2 → ℝ := fun q l => (fderiv ℝ h q.2.1 1) l
  let ρ : Y → I.R := fun q => c q 0 • R q 0 + c q 1 • R q 1
  let vec : Y → I.V := fun q => g.tube.pt (b q) (a q) ((g.frame i (y q)).symm (ρ q))
  let Φ : Y → I.V := fun q => show I.V from mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (a q) (vec q)
  let O : Set Y := {q | q.2.1 ∈ Ω ∧ q.2.2 ∈ χ.target ∧ (b q, a q) ∈ g.tube.target ∧
    ∀ j, q.1.2 j ∈ disk 2}
  have hb_at : ∀ q : Y, q.2.1 ∈ Ω → ContMDiffAt 𝓘(ℝ, Y) 𝓘(ℝ, I.V) ∞ b q := by
    intro q hq
    have hyq : ContDiffAt ℝ ∞ y q :=
      (hhat _ (hΩ1 _ hq)).comp q (contDiffAt_fst.comp q contDiffAt_snd)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) (g := basePt g i) (f := y) q
      (basePt_contMDiffAt g hg i (hy2 _ hq)) hyq.contMDiffAt
  have ha_at : ∀ q : Y, q.2.2 ∈ χ.target → ContMDiffAt 𝓘(ℝ, Y) 𝓘(ℝ, I.V) ∞ a q := by
    intro q hq
    have h1 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ χ.symm q.2.2 :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀)).contMDiffAt
        (χ.open_target.mem_nhds hq)
    exact h1.comp q (contDiffAt_snd.comp q contDiffAt_snd).contMDiffAt
  have hO : IsOpen O := by
    let O₁ : Set Y := {q | q.2.1 ∈ Ω ∧ q.2.2 ∈ χ.target}
    have hO₁ : IsOpen O₁ :=
      (hΩ.preimage (continuous_fst.comp continuous_snd)).inter
        (χ.open_target.preimage (continuous_snd.comp continuous_snd))
    have hF : ContinuousOn (fun q => (b q, a q)) O₁ := fun q hq =>
      ((hb_at q hq.1).continuousAt.prod (ha_at q hq.2).continuousAt).continuousWithinAt
    have hd : IsOpen {q : Y | ∀ j, q.1.2 j ∈ disk 2} := by
      have heq : {q : Y | ∀ j, q.1.2 j ∈ disk 2} = ⋂ j : Fin I.r, {q | q.1.2 j ∈ disk 2} := by
        ext q; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_ball.preimage ((continuous_apply j).comp (continuous_snd.comp continuous_fst))
    have heq : O = (O₁ ∩ (fun q => (b q, a q)) ⁻¹' g.tube.target) ∩
        {q : Y | ∀ j, q.1.2 j ∈ disk 2} := by
      ext q
      simp only [O, O₁, mem_setOf_eq, mem_inter_iff, mem_preimage, and_assoc]
    rw [heq]
    exact (hF.isOpen_inter_preimage hO₁ hT.2.1).inter hd
  have hΦ : ContDiffOn ℝ ∞ Φ O := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨hqΩ, hqa, htgt, hqt⟩ := hq
    have hyq : ContDiffAt ℝ ∞ y q :=
      (hhat _ (hΩ1 _ hqΩ)).comp q (contDiffAt_fst.comp q contDiffAt_snd)
    have hlog : ContMDiffAt 𝓘(ℝ, Y) 𝓘(ℝ, I.V).tangent ∞
        (fun q => (⟨b q, g.tube.log (b q) (a q)⟩ : I.TX)) q := by
      have h1 : ContMDiffAt (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
          (fun z : I.X × I.X => (⟨z.1, g.tube.log z.1 z.2⟩ : I.TX)) (b q, a q) :=
        hT.2.2.2.1.contMDiffAt (hT.2.1.mem_nhds htgt)
      exact h1.comp q ((hb_at q hqΩ).prod_mk (ha_at q hqa))
    have hv : ContDiffAt ℝ ∞ v q :=
      frame_apply_contDiffAt g hg i (z := y) (w := fun q => g.tube.log (b q) (a q))
        hyq (hy2 _ hqΩ) hlog
    have hsrc : frameInvTX g i (y q, v q) ∈ g.tube.source := by
      have e1 : frameInvTX g i (y q, v q) = ⟨b q, g.tube.log (b q) (a q)⟩ := by
        show (⟨basePt g i (y q), (g.frame i (y q)).symm (v q)⟩ : I.TX) = _
        simp only [v, b, LinearEquiv.symm_apply_apply]
      rw [e1]
      exact (hT.2.2.2.2.2.2.2 _ _ htgt).2.1
    have hR' : ∀ l, ContDiffAt ℝ ∞ (fun q => R q l) q := by
      intro l
      refine contDiffAt_pi.2 fun k => ?_
      have hm1 : ContDiffAt ℝ ∞ (fun q : Y => q.1.1) q := contDiffAt_fst.comp q contDiffAt_fst
      have hm2 : ContDiffAt ℝ ∞ (fun q : Y => q.1.2) q := contDiffAt_snd.comp q contDiffAt_fst
      have hin : ContDiffAt ℝ ∞ (fun q : Y => ((0 : g.D.P), y q, q.1.1, q.1.2, v q)) q :=
        contDiffAt_const.prod (hyq.prod (hm1.prod (hm2.prod hv)))
      exact ContDiffAt.comp (g := fun r => perturbCoord g idx i r (l, k))
        (f := fun q : Y => ((0 : g.D.P), y q, q.1.1, q.1.2, v q)) q
        (perturbCoord_contDiffAt g hg idx i h0Ω (hy2 _ hqΩ) q.1.1 hqt hsrc (l, k)) hin
    have hc' : ∀ l, ContDiffAt ℝ ∞ (fun q => c q l) q := by
      intro l
      have h1 : ContDiffAt ℝ ∞ (fderiv ℝ h) q.2.1 :=
        ((hhsm.fderiv_of_isOpen hΩ₁ (m := ∞) (by simp)).contDiffAt
          (hΩ₁.mem_nhds (hΩ1 _ hqΩ)))
      have h2 : ContDiffAt ℝ ∞ (fun q : Y => fderiv ℝ h q.2.1 1) q :=
        (h1.comp q (contDiffAt_fst.comp q contDiffAt_snd)).clm_apply contDiffAt_const
      exact (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt.comp q h2
    have hρ : ContDiffAt ℝ ∞ ρ q :=
      ((hc' 0).smul (hR' 0)).add ((hc' 1).smul (hR' 1))
    have hφ : ContMDiffAt 𝓘(ℝ, Y) 𝓘(ℝ, I.V).tangent ∞
        (fun q => frameInvTX g i (y q, ρ q)) q :=
      (frameInvTX_contMDiffAt g hg i (hy2 _ hqΩ) (ρ q)).comp q (hyq.prod hρ).contMDiffAt
    have hsec' : ContMDiffAt 𝓘(ℝ, Y) 𝓘(ℝ, I.V).tangent ∞
        (fun q => (⟨a q, vec q⟩ : I.TX)) q :=
      tube_pt_contMDiffAt g hg (φ := fun q => frameInvTX g i (y q, ρ q)) (ψ := a) hφ
        (ha_at q hqa) htgt
    have hbase : a q ∈ e.baseSet := χ.map_target hqa
    have h2 : ContDiffAt ℝ ∞ (fun q => (e (⟨a q, vec q⟩ : I.TX)).2) q :=
      ((e.contMDiffAt_iff (e.mem_source.2 hbase)).1 hsec').2.contDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(χ.open_target.preimage (continuous_snd.comp continuous_snd)).mem_nhds
      (show q ∈ (fun q : Y => q.2.2) ⁻¹' χ.target from hqa)] with q' hq'
    exact (triv_snd_eq_mfderiv (x₀ := x₀) (χ.map_target hq') (vec q')).symm
  -- the moving marked points along the ray through κ
  have hball : (0 : (w.f 0).X) ∈ ball (0 : (w.f 0).X) (2 * r) :=
    mem_ball_self (by positivity)
  have hζd : ∀ j, DifferentiableAt ℝ (ζm j) (0 : (w.f 0).X) := fun j =>
    (((hζm j).1.contDiffAt (isOpen_ball.mem_nhds hball)).differentiableAt (by norm_num))
  let m : ℝ → g.D.S.E × Mark I.r := fun s =>
    (s • w.coeff 0 κ.val, fun j => ζm j (s • κ.val))
  let m' : g.D.S.E × Mark I.r :=
    (w.coeff 0 κ.val, fun j => fderiv ℝ (ζm j) 0 κ.val)
  have hm : HasDerivAt m m' 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • w.coeff 0 κ.val) (w.coeff 0 κ.val) 0 := by
      exact ((hasDerivAt_id (0 : ℝ)).smul_const (w.coeff 0 κ.val)).congr_deriv (one_smul ℝ _)
    have hray : HasDerivAt (fun s : ℝ => s • κ.val) κ.val 0 := by
      exact ((hasDerivAt_id (0 : ℝ)).smul_const κ.val).congr_deriv (one_smul ℝ _)
    refine h1.prod (hasDerivAt_pi.2 fun j => ?_)
    have h2 : HasFDerivAt (ζm j) (fderiv ℝ (ζm j) 0) ((0 : ℝ) • κ.val) := by
      rw [zero_smul]
      exact (hζd j).hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) hray
  have hm0 : m 0 = (0, fun j => ζm j 0) := by
    simp only [m, zero_smul]
  have hmem : ∀ ζ ∈ Ω, (m 0, ζ, uh ζ) ∈ O := by
    intro ζ hζ
    have hau : χ.symm (uh ζ) = basePt g i (h ζ) := by
      show χ.symm (χ (g.u 0 ((g.D.norm 0).ν (z ζ)))) = _
      rw [χ.left_inv (hsrc_u ζ hζ), hub ζ hζ]
    refine ⟨hζ, χ.map_source (hsrc_u ζ hζ), ?_, fun j => ?_⟩
    · show (basePt g i (h ζ), χ.symm (uh ζ)) ∈ g.tube.target
      rw [hau]
      have h1 := (hT.2.2.2.2.2.2.1 ⟨basePt g i (h ζ), 0⟩ (hT.2.2.2.2.2.1 _).1).1
      rwa [show g.tube.exp (basePt g i (h ζ)) 0 = basePt g i (h ζ) from
        (hT.2.2.2.2.2.1 _).2.1] at h1
    · rw [hm0]
      show ζm j 0 ∈ disk 2
      have h1 := ((hζm j).2 0 hball).1
      exact ball_subset_ball (by norm_num) h1
  refine ⟨Ω, Φ, O, m 0, m', hΩ, hζΩ, fun ζ hζ => hΩ₁t (hΩ1 ζ hζ), hsrc_u, hO, hΦ, hmem, ?_⟩
  intro ζ₁ h1
  -- the holomorphic coordinate and its derivative
  have hzΩ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ z Ω :=
    hzsm.mono fun ζ hζ => hΩ₁t (hΩ1 ζ hζ)
  have hhol := chart_symm_I z₀ (hΩ₁t (hΩ1 ζ₁ h1))
  have hreg : ((g.D.norm 0).ν (z ζ₁)).val ∈ g.D.reg := by
    rw [← hfz ζ₁ h1]
    exact (hcore.2 _ (hy2 ζ₁ h1)).1
  set y₁ : PlaneCoord := h ζ₁ with hy₁
  have hy₁2 : y₁ ∈ disk 2 := hy2 ζ₁ h1
  have hzy : z ζ₁ = g.c.patch 0 i y₁ := (hfz ζ₁ h1).symm
  have hdz : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ζ₁ (1 : ℂ)) =
      (fderiv ℝ h ζ₁ 1) 0 • g.deriv 0 (g.c.patch 0 i) y₁ (planeDir 0) +
      (fderiv ℝ h ζ₁ 1) 1 • g.deriv 0 (g.c.patch 0 i) y₁ (planeDir 1) := by
    have heq : z =ᶠ[𝓝 ζ₁] (g.c.patch 0 i ∘ h) := by
      filter_upwards [hΩ.mem_nhds h1] with ζ hζ
      exact (hfz ζ hζ).symm
    have hfd : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) (h ζ₁) :=
      (hcore.1.contMDiffAt (isOpen_ball.mem_nhds hy₁2)).mdifferentiableAt (by simp)
    have hhd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) h ζ₁ :=
      ((hhat _ (hΩ1 _ h1)).differentiableAt (by simp)).mdifferentiableAt
    rw [heq.mfderiv_eq, mfderiv_comp ζ₁ hfd hhd, mfderiv_eq_fderiv]
    have hdec : (fderiv ℝ h ζ₁ 1 : PlaneCoord) =
        (fderiv ℝ h ζ₁ 1) 0 • planeDir 0 + (fderiv ℝ h ζ₁ 1) 1 • planeDir 1 := by
      ext k
      fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
    show (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) (h ζ₁) : PlaneCoord →L[ℝ] ℂ)
      (fderiv ℝ h ζ₁ 1) = _
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul]
    rfl
  refine chart_equation hg hw κ hΩ hzΩ h1 hhol hreg
    (fun ζ hζ => (hΩsub hζ).2.2) x₀ hsrc_u (M := g.D.S.E × Mark I.r) hm (Φ := Φ) (O := O)
    hO hΦ (hmem ζ₁ h1) ?_
  -- the representative agrees with the perturbation along the ray
  have hub₁ : g.u 0 ((g.D.norm 0).ν (z ζ₁)) = basePt g i y₁ := hub ζ₁ h1
  set vf : I.V := w.fld 0 κ.val ((g.D.norm 0).ν (z ζ₁)) with hvf
  have h0src : (⟨basePt g i y₁, (0 : ℝ) • vf⟩ : I.TX) ∈ g.tube.source := by
    rw [zero_smul]
    exact (hT.2.2.2.2.2.1 _).1
  have hray : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, I.V).tangent ∞
      (fun s : ℝ => (⟨basePt g i y₁, s • vf⟩ : I.TX)) 0 :=
    contMDiffAt_tangentBundle_const_base (contDiffAt_id.smul contDiffAt_const)
  have hsrc_ev : ∀ᶠ s : ℝ in 𝓝 0, (⟨basePt g i y₁, s • vf⟩ : I.TX) ∈ g.tube.source :=
    hray.continuousAt.preimage_mem_nhds (hT.1.mem_nhds h0src)
  have hTcont : ContinuousAt (fun s : ℝ => g.tube.exp (basePt g i y₁) (s • vf)) 0 := by
    have hexp : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
        (fun t : I.TX => g.tube.exp t.1 t.2) ⟨basePt g i y₁, (0 : ℝ) • vf⟩ :=
      hT.2.2.1.contMDiffAt (hT.1.mem_nhds h0src)
    exact (ContMDiffAt.comp (g := fun t : I.TX => g.tube.exp t.1 t.2)
      (f := fun s : ℝ => (⟨basePt g i y₁, s • vf⟩ : I.TX)) (0 : ℝ) hexp hray).continuousAt
  have hTsrc : ∀ᶠ s : ℝ in 𝓝 0, g.tube.exp (basePt g i y₁) (s • vf) ∈ χ.source := by
    refine hTcont.preimage_mem_nhds (χ.open_source.mem_nhds ?_)
    rw [zero_smul, show g.tube.exp (basePt g i y₁) 0 = basePt g i y₁ from
      (hT.2.2.2.2.2.1 _).2.1]
    exact (hΩsub h1).2.1
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, s • κ.val ∈ ball (0 : (w.f 0).X) (2 * r) := by
    have hc : Continuous fun s : ℝ => s • κ.val := continuous_id.smul continuous_const
    refine hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
    rw [zero_smul]
    exact hball
  filter_upwards [hsrc_ev, hTsrc, hsmall] with s hs hsT hsb
  intro hx T
  have hTdef : T = g.tube.exp (basePt g i y₁) (s • vf) := by
    show g.tube.exp (g.u 0 ((g.D.norm 0).ν (z ζ₁))) _ = _
    rw [hub₁]
  have hTs : (⟨basePt g i y₁, s • vf⟩ : I.TX) ∈ g.tube.source := hs
  have htar : (basePt g i y₁, T) ∈ g.tube.target := by
    rw [hTdef]
    exact (hT.2.2.2.2.2.2.1 ⟨basePt g i y₁, s • vf⟩ hTs).1
  have htar' : (T, basePt g i y₁) ∈ g.tube.target := (hT.2.2.2.2.2.2.2 _ _ htar).1
  have hTχ : T ∈ χ.source := by rw [hTdef]; exact hsT
  have haq : a (m s, ζ₁, χ T) = T := χ.left_inv hTχ
  set t : Mark I.r := fun j => ζm j (s • κ.val) with ht
  have ht1 : ∀ j, t j ∈ disk 1 := fun j => ((hζm j).2 _ hsb).1
  have ht2 : ∀ j, t j ∈ disk 2 := fun j => ball_subset_ball (by norm_num) (ht1 j)
  have hpts : (fun j => (w.pts 0 (s • κ.val) j).val) =
      fun j => g.c.fromDisk (idx j) (0, t j) := by
    funext j
    exact congrArg Subtype.val ((hζm j).2 _ hsb).2.1
  have hts : ∀ j, g.c.fromDisk (idx j) (0, t j) ∈ g.D.reg ∧
      g.D.S.P.F.proj (g.c.fromDisk (idx j) (0, t j)) = g.D.base 0 := fun j =>
    ⟨(((hg.2.1.2 0 h0Ω).2.2.2.1 (idx j)).2 (t j) (ht2 j)).1, (g.c.pos 0 (idx j) (t j)).2⟩
  have hparam : (w.tuple 0 (s • κ.val)).param = g.D.S.center.param + s • w.coeff 0 κ.val := by
    show g.D.S.center.param + w.coeff 0 (s • κ.val) = _
    rw [map_smul]
  set vv : I.R := g.frame i y₁ (g.tube.log (basePt g i y₁) T) with hvv
  have hexpv : expMap g i (y₁, vv) = T := by
    show g.tube.exp (basePt g i y₁) ((g.frame i y₁).symm vv) = T
    rw [hvv, LinearEquiv.symm_apply_apply]
    exact (hT.2.2.2.2.2.2.2 _ _ htar).2.2.1
  -- abbreviations for the two values of the form
  let lamv : Fin 2 → I.V := fun l => show I.V from
    g.D.S.lam.pullback (g.D.S.center.param + s • w.coeff 0 κ.val) (g.D.base 0)
      (fun j => g.c.fromDisk (idx j) (0, t j)) hts (g.c.patch 0 i y₁) T
      (g.deriv 0 (g.c.patch 0 i) y₁ (planeDir l))
  let c₀ : ℝ := (fderiv ℝ h ζ₁ 1) 0
  let c₁ : ℝ := (fderiv ℝ h ζ₁ 1) 1
  have hR2 : ∀ l, R (m s, ζ₁, χ T) l =
      g.frame i y₁ (g.tube.pt T (basePt g i y₁) (lamv l)) := by
    intro l
    have hvq : v (m s, ζ₁, χ T) = vv := by
      show g.frame i y₁ (g.tube.log (basePt g i y₁) (a (m s, ζ₁, χ T))) = vv
      rw [haq]
    funext k
    show perturbCoord g idx i (0, y₁, s • w.coeff 0 κ.val, t, v (m s, ζ₁, χ T)) (l, k) = _
    rw [hvq, perturbCoord_eq g hg idx i h0Ω hy₁2 (s • w.coeff 0 κ.val) ht2 hts vv (l, k),
      hexpv]
  have hvec : vec (m s, ζ₁, χ T) = c₀ • lamv 0 + c₁ • lamv 1 := by
    have hρ2 : ρ (m s, ζ₁, χ T) = g.frame i y₁
        (g.tube.pt T (basePt g i y₁) (c₀ • lamv 0 + c₁ • lamv 1)) := by
      show c₀ • R (m s, ζ₁, χ T) 0 + c₁ • R (m s, ζ₁, χ T) 1 = _
      rw [hR2 0, hR2 1]
      simp only [map_add, map_smul]
    show g.tube.pt (basePt g i y₁) (a (m s, ζ₁, χ T))
      ((g.frame i y₁).symm (ρ (m s, ζ₁, χ T))) = _
    rw [haq, hρ2, LinearEquiv.symm_apply_apply]
    exact ((hT.2.2.2.2.2.2.2 _ _ htar').2.2.2 _).1
  show (show I.V from mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ T _) =
    (show I.V from mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (a (m s, ζ₁, χ T)) (vec (m s, ζ₁, χ T)))
  rw [haq, hvec]
  refine congrArg (fun u : I.V => (show I.V from mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ T u)) ?_
  have hgen : ∀ (zz : g.D.Riem 0), zz = g.c.patch 0 i y₁ → ∀ (dd : ℂ),
      dd = c₀ • g.deriv 0 (g.c.patch 0 i) y₁ (planeDir 0) +
        c₁ • g.deriv 0 (g.c.patch 0 i) y₁ (planeDir 1) →
      (show I.V from g.D.S.lam.pullback (g.D.S.center.param + s • w.coeff 0 κ.val) (g.D.base 0)
        (fun j => g.c.fromDisk (idx j) (0, t j)) hts zz T dd) = c₀ • lamv 0 + c₁ • lamv 1 := by
    intro zz hzz dd hdd
    subst hzz hdd
    exact pullback_lin2 0 _ _ hts _ _ _ _ _ _
  rw [hparam, pullback_congr_pts 0 _ hpts _ hts]
  exact hgen (z ζ₁) hzy _ hdz

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.CentralKernel
