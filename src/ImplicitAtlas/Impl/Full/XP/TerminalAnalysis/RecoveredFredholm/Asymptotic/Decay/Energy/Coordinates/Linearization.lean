import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.Invariant

/-!
# The genuine linearization of the zeroth order term along a periodic orbit

Pardon, arXiv:1309.2370v6, C.11.2 and C.11.4.  In a fixed chart around `γ t₀` the pulled-back
residual is `A(v)⁻¹ J(v) Z(v)` with `Z(0) = 0` by the orbit equation.  Its derivative at `v = 0`
is computed from the symmetry of second derivatives of the exponential family and from the
linearized flow equation, obtained by differentiating the flow equation in the initial point.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- Symmetry of the second derivative in the time and space directions. -/
theorem mixed_derivative {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ℝ × W → X) (a : ℝ × W)
    (hg : ContDiffAt ℝ 2 g a) (w : W) :
    HasDerivAt (fun t : ℝ => fderiv ℝ g (t, a.2) (0, w))
      (fderiv ℝ (fderiv ℝ g) a (0, w) (1, 0)) a.1 := by
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) a) a :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hev : ∀ᶠ b in 𝓝 a, HasFDerivAt g (fderiv ℝ g b) b := by
    filter_upwards [hg.eventually (by simp)] with b hb
    exact (hb.differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ g) a (1, 0) (0, w) =
      fderiv ℝ (fderiv ℝ g) a (0, w) (1, 0) :=
    second_derivative_symmetric_of_eventually hev hD _ _
  rw [← hsymm]
  have h7 : HasDerivAt (fun r : ℝ => (r, a.2)) ((1 : ℝ), (0 : W)) a.1 :=
    (hasDerivAt_id a.1).prod (hasDerivAt_const a.1 a.2)
  have h8 : HasDerivAt (fun r : ℝ => fderiv ℝ g (r, a.2))
      (fderiv ℝ (fderiv ℝ g) a (1, 0)) a.1 := by
    have h := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, a.2)) a.1
      (show HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) a) (a.1, a.2) from hD) h7
    exact h
  have h9 := h8.clm_apply (hasDerivAt_const a.1 ((0 : ℝ), w))
  simpa only [map_zero, add_zero] using h9

/-- The linearized equation of a solution of `∂ₜ g = f(t, g)`. -/
theorem linearized_equation {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ℝ × W → X) (f : ℝ × X → X) (a : ℝ × W)
    (hg : ContDiffAt ℝ 2 g a) (hf : DifferentiableAt ℝ f (a.1, g a))
    (hode : ∀ᶠ b in 𝓝 a, fderiv ℝ g b (1, 0) = f (b.1, g b)) (w : W) :
    HasDerivAt (fun t : ℝ => fderiv ℝ g (t, a.2) (0, w))
      (fderiv ℝ f (a.1, g a) (0, fderiv ℝ g a (0, w))) a.1 := by
  have h1 := mixed_derivative g a hg w
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) a) a :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hinner : HasFDerivAt (fun b : ℝ × W => (b.1, g b))
      ((ContinuousLinearMap.fst ℝ ℝ W).prod (fderiv ℝ g a)) a :=
    hasFDerivAt_fst.prod (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hK : HasFDerivAt (fun b : ℝ × W => f (b.1, g b))
      ((fderiv ℝ f (a.1, g a)).comp
        ((ContinuousLinearMap.fst ℝ ℝ W).prod (fderiv ℝ g a))) a :=
    HasFDerivAt.comp (f := fun b : ℝ × W => (b.1, g b)) a hf.hasFDerivAt hinner
  have hK' := hK.congr_of_eventuallyEq hode
  have hD' := hD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : W)) a)
  have huniq := DFunLike.congr_fun (hD'.unique hK') ((0 : ℝ), w)
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst'] at huniq
  rw [huniq] at h1
  exact h1

set_option maxHeartbeats 2000000 in
/-- The derivative of the pulled-back zeroth order term at the zero section. -/
theorem cylinderPulledLinearization {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (_hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (_hA : G.isAsymptoticOperator A) (_hg : isEndGap (orbitH1 V) A gap)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    let _C : ℝ × V → V →L[ℝ] V := fun p =>
      (vertical p).inverse.comp ((J.endo (e p.1 p.2)).comp (vertical p))
    let R₀ : ℝ × V → V := fun p =>
      (vertical p).inverse (J.endo (e p.1 p.2)
        (timeDeriv p - (show E from hamiltonianField σ (H p.1) (e p.1 p.2))))
    let L : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
    let K : ℝ → V →L[ℝ] V := fun t =>
      -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse)
    ContDiff ℝ ∞ K ∧
      (∀ t : ℝ, fderiv ℝ (fun v : V => R₀ (t,v)) 0 = K t) := by
  intro vertical timeDeriv _C R₀ L K
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  have h2top : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hb := transportBijective I hI G
  have hcoef := geometryCoefficients I hI G hb
  have hP : ContDiff ℝ ∞ (fun t : ℝ => G.transport t) := hcoef.1
  have hL : ContDiff ℝ ∞ L := hcoef.2.1
  have hPe : ∀ t, ∃ Pe : V ≃L[ℝ] V, (Pe : V →L[ℝ] V) = G.transport t := fun t =>
    ⟨(LinearEquiv.ofBijective (G.transport t : V →ₗ[ℝ] V) (hb t)).toContinuousLinearEquiv,
      by ext v; rfl⟩
  have hKsmooth : ContDiff ℝ ∞ K := by
    have hd : ContDiff ℝ ∞ (deriv (fun t : ℝ => G.transport t)) :=
      (contDiff_infty_iff_deriv.1 hP).2
    have hinv : ContDiff ℝ ∞ (fun t : ℝ => (G.transport t).inverse) := by
      refine contDiff_iff_contDiffAt.2 fun t => ?_
      obtain ⟨Pe, hPt⟩ := hPe t
      have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := V) (M₂ := V))
          (G.transport t) := by
        rw [← hPt]
        exact contDiffAt_map_inverse Pe
      exact h.comp t hP.contDiffAt
    exact (hL.clm_comp (hd.clm_comp hinv)).neg
  refine ⟨hKsmooth, fun t0 => ?_⟩
  obtain ⟨hρ, -, hsm, hat⟩ := he
  set p := γ t0 with hp
  set x0 := γ 0 with hx0
  set e0 := extChartAt I x0 with he0
  set y0 := e0 x0 with hy0
  set φ := extChartAt I p with hφ
  set z0 := φ p with hz0
  have hy0t : y0 ∈ e0.target := mem_extChartAt_target x0
  have hψ0 : e0.symm y0 = x0 := e0.left_inv (mem_extChartAt_source x0)
  have hpsrc : p ∈ φ.source := mem_extChartAt_source p
  have hz0t : z0 ∈ φ.target := φ.map_source hpsrc
  have hflow : ∀ a : ℝ × M, a ∈ G.region →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry G.flow) a := fun a ha =>
    G.smooth.contMDiffAt (G.opened.mem_nhds ha)
  have hγ : Continuous γ := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => G.flow r x0) t :=
      ContMDiffAt.comp (f := fun r : ℝ => (r, x0)) t (hflow _ (G.along t))
        (contMDiffAt_id.prod_mk contMDiffAt_const)
    exact h2.continuousAt.congr (Eventually.of_forall fun r => G.trajectory r)
  have hφsm : ∀ q ∈ φ.source, ContMDiffAt I 𝓘(ℝ, E) ∞ φ q := by
    intro q hq
    rw [hφ, extChartAt_source] at hq
    exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).contMDiffAt
      ((chartAt F p).open_source.mem_nhds hq)
  have heat : ∀ a : ℝ × V, ‖a.2‖ < ρ →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) a := by
    intro a ha
    exact hsm.contMDiffAt ((isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const).mem_nhds ha)
  have he0x : ∀ t, e t 0 = γ t := fun t => (hat t).1
  -- the flow read in the charts
  set g := fun b : ℝ × E => φ (G.flow b.1 (e0.symm b.2)) with hgdef
  have hg : ContDiffAt ℝ ∞ g (t0, y0) := by
    have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun b : ℝ × E => (b.1, e0.symm b.2)) (t0, y0) :=
      contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) (t0, y0)
        (contMDiffAt_chart_symm (I := I) x0 hy0t) contMDiffAt_snd)
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
        (fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) (t0, y0) :=
      ContMDiffAt.comp (f := fun b : ℝ × E => (b.1, e0.symm b.2)) (t0, y0)
        (hflow _ (show (t0, e0.symm y0) ∈ G.region by rw [hψ0]; exact G.along t0)) hm
    have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (G.flow t0 (e0.symm y0)) := by
      refine hφsm _ ?_
      rw [hψ0, G.trajectory t0]
      exact hpsrc
    have hcomp := ContMDiffAt.comp (f := fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) (t0, y0)
      hc hf
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    exact hcomp.contDiffAt
  have hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    G.hSmooth.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  -- the time derivative of the flow in the chart
  have hode : ∀ᶠ b in 𝓝 (t0, y0),
      fderiv ℝ g b (1, 0) = fieldCoord σ H p b.1 (g b) := by
    have h1 : ∀ᶠ b : ℝ × E in 𝓝 (t0, y0), b.2 ∈ e0.target :=
      continuous_snd.continuousAt.eventually ((isOpen_extChartAt_target x0).mem_nhds hy0t)
    have hc1 : ContinuousAt (fun b : ℝ × E => (b.1, e0.symm b.2)) (t0, y0) :=
      continuousAt_fst.prod (ContinuousAt.comp (g := e0.symm) (f := Prod.snd)
        (x := (t0, y0)) (contMDiffAt_chart_symm (I := I) x0 hy0t).continuousAt
        continuousAt_snd)
    have h2 : ∀ᶠ b : ℝ × E in 𝓝 (t0, y0), (b.1, e0.symm b.2) ∈ G.region := by
      refine hc1.preimage_mem_nhds (G.opened.mem_nhds ?_)
      show (t0, e0.symm y0) ∈ G.region
      rw [hψ0]
      exact G.along t0
    have h3 : ∀ᶠ b : ℝ × E in 𝓝 (t0, y0), G.flow b.1 (e0.symm b.2) ∈ φ.source := by
      have hf : ContinuousAt (fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) (t0, y0) := by
        refine ContinuousAt.comp (g := Function.uncurry G.flow)
          (f := fun b : ℝ × E => (b.1, e0.symm b.2)) (x := (t0, y0)) ?_ hc1
        refine (hflow _ ?_).continuousAt
        show (t0, e0.symm y0) ∈ G.region
        rw [hψ0]
        exact G.along t0
      refine hf.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ?_)
      show G.flow t0 (e0.symm y0) ∈ φ.source
      rw [hψ0, G.trajectory t0]
      exact hpsrc
    have h4 : ∀ᶠ b : ℝ × E in 𝓝 (t0, y0), ContDiffAt ℝ 2 g b :=
      (hg.of_le h2top).eventually (by simp)
    filter_upwards [h1, h2, h3, h4] with b _ hb2 hb3 hb4
    obtain ⟨s, y⟩ := b
    set x := e0.symm y with hx
    set c := fun r => G.flow r x with hc
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c s :=
      (ContMDiffAt.comp (f := fun r : ℝ => (r, x)) s (hflow _ hb2)
        (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by norm_num)
    have hed : MDifferentiableAt I 𝓘(ℝ, E) φ (c s) :=
      (hφsm _ hb3).mdifferentiableAt (by norm_num)
    have hcomp := mfderiv_comp s hed hcd
    have hdiff : DifferentiableAt ℝ (φ ∘ c) s :=
      (MDifferentiableAt.comp s hed hcd).differentiableAt
    have h1' : HasDerivAt (φ ∘ c) (fieldCoord σ H p s (φ (c s))) s := by
      have h2' := hdiff.hasDerivAt
      have h3' : deriv (φ ∘ c) s = fieldCoord σ H p s (φ (c s)) := by
        rw [fieldCoord_eq σ H p hHs s hb3, ← fderiv_deriv, ← mfderiv_eq_fderiv, hcomp]
        have h4' := G.ode s x hb2
        exact congrArg (mfderiv I 𝓘(ℝ, E) φ (c s)) h4'
      rw [h3'] at h2'
      exact h2'
    have h5 : HasDerivAt (φ ∘ c) (fderiv ℝ g (s, y) (1, 0)) s := by
      have h6 := (hb4.differentiableAt (by norm_num)).hasFDerivAt
      have h7 : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : E)) s :=
        (hasDerivAt_id s).prod (hasDerivAt_const s y)
      exact h6.comp_hasDerivAt s h7
    exact h5.unique h1'
  -- the exponential family read in the chart
  set h := fun b : ℝ × V => φ (e b.1 b.2) with hhdef
  have hh : ContDiffAt ℝ ∞ h (t0, 0) := by
    have h1 := heat (t0, 0) (by simpa using hρ)
    have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (Function.uncurry e (t0, 0)) := by
      refine hφsm _ ?_
      show e t0 0 ∈ φ.source
      rw [he0x]
      exact hpsrc
    have hcomp := ContMDiffAt.comp (f := Function.uncurry e) (t0, (0 : V)) hc h1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    exact hcomp.contDiffAt
  have hh2 : ContDiffAt ℝ 2 h (t0, 0) :=
    hh.of_le h2top
  have hg2 : ContDiffAt ℝ 2 g (t0, y0) :=
    hg.of_le h2top
  have hgh : (fun t : ℝ => h (t, 0)) = fun t => g (t, y0) := by
    funext t
    show φ (e t 0) = φ (G.flow t (e0.symm y0))
    rw [he0x, hψ0, G.trajectory t]
  have hg0 : g (t0, y0) = z0 := by
    show φ (G.flow t0 (e0.symm y0)) = z0
    rw [hψ0, G.trajectory t0]
  have hh0 : h (t0, 0) = z0 := by
    show φ (e t0 0) = z0
    rw [he0x]
  -- the fixed chart representation of the frame
  set C : E ≃L[ℝ] E := chartEquiv I p hpsrc with hCdef
  set Φe : V ≃L[ℝ] E := (show V ≃L[ℝ] E from G.frame t0).trans C with hΦe
  have hvert : ∀ t v, vertical (t, 0) v = (show E from G.frame t v) ∧
      (∀ (_ : γ t ∈ φ.source), (mfderiv I 𝓘(ℝ, E) φ (e t 0) (vertical (t, 0) v) : E) =
        mfderiv I 𝓘(ℝ, E) φ (γ t) (G.frame t v)) := by
    intro t v
    have h2 := (hat t).2.2 v
    refine ⟨congrArg (fun z : TangentBundle I M => (show E from z.2)) h2, fun _ => ?_⟩
    exact congrArg (fun z : TangentBundle I M =>
      (mfderiv I 𝓘(ℝ, E) φ z.1 z.2 : E)) h2
  have hchartv : ∀ (t : ℝ) (v : V), ‖v‖ < ρ → ∀ (hq : e t v ∈ φ.source),
      (fderiv ℝ h (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ V) =
        (chartEquiv I p hq).toContinuousLinearMap.comp (vertical (t, v)) ∧
      DifferentiableAt ℝ h (t, v) := by
    intro t v hv hq
    have h1 := heat (t, v) hv
    have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ φ (Function.uncurry e (t, v)) := hφsm _ hq
    have hcomp := ContMDiffAt.comp (f := Function.uncurry e) (t, v) hc h1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    have hd : DifferentiableAt ℝ h (t, v) := hcomp.contDiffAt.differentiableAt (by norm_num)
    refine ⟨?_, hd⟩
    have hsl : MDifferentiableAt 𝓘(ℝ, V) I (e t) v :=
      (ContMDiffAt.comp (f := fun w : V => (t, w)) v h1
        (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by norm_num)
    have hfix := fixedChart_derivative I p (e t) v hsl hq
    have hslice : fderiv ℝ (φ ∘ e t) v =
        (fderiv ℝ h (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
      (hd.hasFDerivAt.comp v (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t v)).fderiv
    rw [← hslice]
    exact hfix
  have htime : ∀ (t : ℝ) (v : V), ‖v‖ < ρ → ∀ (hq : e t v ∈ φ.source),
      fderiv ℝ h (t, v) (1, 0) = chartEquiv I p hq (timeDeriv (t, v)) := by
    intro t v hv hq
    have h1 := heat (t, v) hv
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r => e r v) t :=
      (ContMDiffAt.comp (f := fun r : ℝ => (r, v)) t h1
        (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by norm_num)
    have hed : MDifferentiableAt I 𝓘(ℝ, E) φ (e t v) := (hφsm _ hq).mdifferentiableAt (by norm_num)
    have hcomp := mfderiv_comp t hed hcd
    have hd := (hchartv t v hv hq).2
    have h7 : HasDerivAt (fun r : ℝ => (r, v)) ((1 : ℝ), (0 : V)) t :=
      (hasDerivAt_id t).prod (hasDerivAt_const t v)
    have h8 : HasDerivAt (φ ∘ fun r => e r v) (fderiv ℝ h (t, v) (1, 0)) t :=
      hd.hasFDerivAt.comp_hasDerivAt t h7
    rw [← h8.deriv, ← fderiv_deriv, ← mfderiv_eq_fderiv, hcomp]
    rfl
  -- the families in the space variable
  set Av : V → V →L[ℝ] E := fun w =>
    (fderiv ℝ h (t0, w)).comp (ContinuousLinearMap.inr ℝ ℝ V) with hAv
  set Z : V → E := fun w => fderiv ℝ h (t0, w) (1, 0) - fieldCoord σ H p t0 (h (t0, w)) with hZ
  have hinr : ContDiffAt ℝ ∞ (fun w : V => (t0, w)) 0 := contDiffAt_const.prod contDiffAt_id
  have hDh : ContDiffAt ℝ ∞ (fun w : V => fderiv ℝ h (t0, w)) 0 :=
    (hh.fderiv_right (m := ∞) (by simp)).comp (0 : V) hinr
  have hAvs : ContDiffAt ℝ ∞ Av 0 := hDh.clm_comp contDiffAt_const
  have hAv0 : Av 0 = (Φe : V →L[ℝ] E) := by
    have hq : e t0 0 ∈ φ.source := by
      rw [he0x]
      exact hpsrc
    refine ((hchartv t0 0 (by simpa using hρ) hq).1).trans ?_
    ext v
    have h1 := (hvert t0 v).2 hpsrc
    exact h1
  -- the almost complex structure in the fixed chart
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I p) := inferInstance
  set cJ : E → M → E := fun u q => (mfderiv I 𝓘(ℝ, E) φ q
    (J.endo q (f q • (show E from mfderiv 𝓘(ℝ, E) I φ.symm (φ q) u))) : E) with hcJ
  have hcJs : ∀ u, ContDiffAt ℝ ∞ (fun w : V => cJ u (e t0 w)) 0 := by
    intro u
    have hJY := J.smooth _ (smooth_localField I p u f)
    have h1 := hJY p
    rw [Bundle.contMDiffAt_totalSpace] at h1
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (cJ u) p := by
      refine h1.2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds hpsrc] with q hq
      exact (triv_snd I p hq _).symm
    have h3 : ContMDiffAt 𝓘(ℝ, V) I ∞ (e t0) 0 :=
      ContMDiffAt.comp (f := fun w : V => (t0, w)) (0 : V)
        (heat (t0, 0) (by simpa using hρ)) (contMDiffAt_const.prod_mk contMDiffAt_id)
    have h4 : ContMDiffAt I 𝓘(ℝ, E) ∞ (cJ u) (e t0 0) := by
      rw [he0x]
      exact h2
    exact (ContMDiffAt.comp (f := e t0) (0 : V) h4 h3).contDiffAt
  set b := Module.finBasis ℝ E with hbdef
  set Jm : V → E →L[ℝ] E := fun w => ∑ i, ContinuousLinearMap.smulRightL ℝ E E
    (LinearMap.toContinuousLinearMap (b.coord i)) (cJ (b i) (e t0 w)) with hJm
  have hJms : ContDiffAt ℝ ∞ Jm 0 :=
    ContDiffAt.sum fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ E E
        (LinearMap.toContinuousLinearMap (b.coord i))).contDiff.contDiffAt.comp (0 : V)
        (hcJs (b i))
  have hJmv : ∀ (w : V) (hq : e t0 w ∈ φ.source), f (e t0 w) = 1 → ∀ z : E,
      Jm w z = chartEquiv I p hq (J.endo (e t0 w) ((chartEquiv I p hq).symm z)) := by
    intro w hq hf1 z
    have hc : ∀ u, cJ u (e t0 w) =
        chartEquiv I p hq (J.endo (e t0 w) ((chartEquiv I p hq).symm u)) := by
      intro u
      have e1 : f (e t0 w) • (show E from mfderiv 𝓘(ℝ, E) I φ.symm (φ (e t0 w)) u) =
          (chartEquiv I p hq).symm u := by
        rw [hf1, one_smul]
        rfl
      exact congrArg (fun y : E => (mfderiv I 𝓘(ℝ, E) φ (e t0 w) (J.endo (e t0 w) y) : E)) e1
    set T : E →L[ℝ] E := (chartEquiv I p hq).toContinuousLinearMap.comp
      (ContinuousLinearMap.comp (J.endo (e t0 w) : E →L[ℝ] E)
        (chartEquiv I p hq).symm.toContinuousLinearMap) with hT
    have hcT : ∀ u, cJ u (e t0 w) = T u := hc
    show Jm w z = T z
    have e2 : Jm w z = ∑ i, b.coord i z • cJ (b i) (e t0 w) := by
      rw [hJm]
      simp only [ContinuousLinearMap.sum_apply]
      rfl
    rw [e2]
    conv_rhs => rw [← b.sum_repr z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcT, _root_.map_smul]
    rfl
  -- the representation of the residual
  have hrep : ∀ᶠ w in 𝓝 (0 : V), R₀ (t0, w) = (Av w).inverse (Jm w (Z w)) := by
    have h1 : ∀ᶠ w in 𝓝 (0 : V), ‖w‖ < ρ :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
    have h3 : ContinuousAt (e t0) 0 :=
      (ContMDiffAt.comp (f := fun w : V => (t0, w)) (0 : V)
        (heat (t0, 0) (by simpa using hρ))
        (contMDiffAt_const.prod_mk contMDiffAt_id)).continuousAt
    have h4 : ∀ᶠ w in 𝓝 (0 : V), e t0 w ∈ φ.source := by
      refine h3.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds ?_)
      rw [he0x]
      exact hpsrc
    have h5 : ∀ᶠ w in 𝓝 (0 : V), f (e t0 w) = 1 := by
      refine h3.eventually (p := fun q => f q = 1) ?_
      rw [he0x]
      exact f.eventuallyEq_one
    have h6 : ∀ᶠ w in 𝓝 (0 : V),
        Av w ∈ range ((↑) : (V ≃L[ℝ] E) → V →L[ℝ] E) := by
      refine hAvs.continuousAt.preimage_mem_nhds ?_
      rw [hAv0]
      exact ContinuousLinearEquiv.nhds Φe
    filter_upwards [h1, h4, h5, h6] with w hw1 hw4 hw5 hw6
    set Cq := chartEquiv I p hw4 with hCq
    have hA1 : Av w = Cq.toContinuousLinearMap.comp (vertical (t0, w)) :=
      (hchartv t0 w hw1 hw4).1
    have hbij : Function.Bijective (vertical (t0, w)) := by
      obtain ⟨Ae, hAe⟩ := hw6
      have e1 : (vertical (t0, w) : V → E) = fun v => Cq.symm (Ae v) := by
        funext v
        have h2 : Ae v = Cq (vertical (t0, w) v) :=
          DFunLike.congr_fun (hAe.trans hA1) v
        rw [h2, Cq.symm_apply_apply]
      rw [e1]
      exact Cq.symm.bijective.comp Ae.bijective
    have hfc : fieldCoord σ H p t0 (h (t0, w)) =
        Cq (show E from hamiltonianField σ (H t0) (e t0 w)) :=
      fieldCoord_eq σ H p hHs t0 hw4
    have hZw : Z w = Cq (timeDeriv (t0, w) -
        (show E from hamiltonianField σ (H t0) (e t0 w))) := by
      show fderiv ℝ h (t0, w) (1, 0) - fieldCoord σ H p t0 (h (t0, w)) = _
      rw [htime t0 w hw1 hw4, hfc, map_sub]
    set d : E := timeDeriv (t0, w) - (show E from hamiltonianField σ (H t0) (e t0 w)) with hd
    have hJd : Jm w (Z w) = Cq (J.endo (e t0 w) d) := by
      rw [hJmv w hw4 hw5, hZw, ← hCq, Cq.symm_apply_apply]
    rw [hJd, hA1, inverse_chart_cancel Cq (vertical (t0, w)) hbij]
  -- the derivative of `Z` at zero
  have hZ0 : Z 0 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => h (t, 0)) (fderiv ℝ h (t0, 0) (1, 0)) t0 :=
      (hh2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (f := fun r : ℝ => (r, (0 : V))) t0
        ((hasDerivAt_id t0).prod (hasDerivAt_const t0 (0 : V)))
    have h2 : HasDerivAt (fun t : ℝ => g (t, y0)) (fderiv ℝ g (t0, y0) (1, 0)) t0 :=
      (hg2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (f := fun r : ℝ => (r, y0)) t0 ((hasDerivAt_id t0).prod (hasDerivAt_const t0 y0))
    rw [hgh] at h1
    have h3 := h1.unique h2
    have h4 := hode.self_of_nhds
    show fderiv ℝ h (t0, 0) (1, 0) - fieldCoord σ H p t0 (h (t0, 0)) = 0
    rw [h3, h4, hg0, hh0, sub_self]
  set Df : E →L[ℝ] E := (fderiv ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (t0, z0)).comp
    (ContinuousLinearMap.inr ℝ ℝ E) with hDf
  have hfd : DifferentiableAt ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (t0, z0) :=
    (contDiffAt_fieldCoord σ H p G.hSmooth t0 hz0t).differentiableAt (by norm_num)
  set Phi : ℝ → V →L[ℝ] E := fun t =>
    (fderiv ℝ h (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ V) with hPhi
  have hPhis : ContDiffAt ℝ ∞ Phi t0 := by
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ h (t, 0)) t0 :=
      (hh.fderiv_right (m := ∞) (by simp)).comp t0 (contDiffAt_id.prod contDiffAt_const)
    exact h1.clm_comp contDiffAt_const
  have hPhi' : HasDerivAt Phi (deriv Phi t0) t0 :=
    (hPhis.differentiableAt (by norm_num)).hasDerivAt
  have hPhimix : ∀ u : V, deriv Phi t0 u = fderiv ℝ (fderiv ℝ h) (t0, 0) (0, u) (1, 0) := by
    intro u
    have h1 : HasDerivAt (fun t => Phi t u) (deriv Phi t0 u) t0 := by
      have h := hPhi'.clm_apply (hasDerivAt_const t0 u)
      simpa only [map_zero, add_zero] using h
    exact h1.unique (mixed_derivative h (t0, 0) hh2 u)
  have hPhi0 : Phi t0 = (Φe : V →L[ℝ] E) := hAv0
  have hDZ : ∀ u : V, fderiv ℝ Z 0 u = deriv Phi t0 u - Df (Φe u) ∧ DifferentiableAt ℝ Z 0 := by
    intro u
    have hD2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (t0, 0)) (t0, 0) :=
      ((hh2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
    have h1 : HasFDerivAt (fun w : V => fderiv ℝ h (t0, w))
        ((fderiv ℝ (fderiv ℝ h) (t0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ V)) 0 :=
      HasFDerivAt.comp (f := fun w : V => (t0, w)) (g := fderiv ℝ h) (0 : V) hD2
        (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t0 (0 : V))
    have h2 := h1.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : V)) (0 : V))
    have h3 : HasFDerivAt (fun w : V => h (t0, w))
        ((fderiv ℝ h (t0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ V)) 0 :=
      (hh2.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : V)
        (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t0 (0 : V))
    have h4 : HasFDerivAt (fun w : V => fieldCoord σ H p t0 (h (t0, w)))
        (Df.comp ((fderiv ℝ h (t0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ V))) 0 := by
      have hf0 : HasFDerivAt (fun z : E => fieldCoord σ H p t0 z) Df z0 :=
        hfd.hasFDerivAt.comp z0 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t0 z0)
      rw [← hh0] at hf0
      exact HasFDerivAt.comp (f := fun w : V => h (t0, w)) (0 : V) hf0 h3
    have h5 := h2.sub h4
    refine ⟨?_, h5.differentiableAt⟩
    rw [show fderiv ℝ Z 0 = _ from h5.fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
    rw [hPhimix u]
    have e1 : fderiv ℝ h (t0, 0) (0, u) = Φe u := DFunLike.congr_fun hPhi0 u
    rw [e1]
  -- the linearized flow and the transport
  set Wf : ℝ → E →L[ℝ] E := fun t =>
    (fderiv ℝ g (t, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) with hWf
  have hWfs : ContDiffAt ℝ ∞ Wf t0 := by
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ g (t, y0)) t0 :=
      (hg.fderiv_right (m := ∞) (by simp)).comp t0 (contDiffAt_id.prod contDiffAt_const)
    exact h1.clm_comp contDiffAt_const
  have hWf' : HasDerivAt Wf (deriv Wf t0) t0 :=
    (hWfs.differentiableAt (by norm_num)).hasDerivAt
  have hWfd : ∀ w : E, deriv Wf t0 w = Df (Wf t0 w) := by
    intro w
    have h1 : HasDerivAt (fun t => Wf t w) (deriv Wf t0 w) t0 := by
      have h := hWf'.clm_apply (hasDerivAt_const t0 w)
      simpa only [map_zero, add_zero] using h
    have hfd' : DifferentiableAt ℝ (fun b : ℝ × E => fieldCoord σ H p b.1 b.2)
        (t0, g (t0, y0)) := by rwa [hg0]
    have h2 := linearized_equation g (fun b : ℝ × E => fieldCoord σ H p b.1 b.2) (t0, y0)
      hg2 hfd' hode w
    have h3 := h1.unique h2
    rw [h3, hg0]
    rfl
  set Q : V ≃L[ℝ] E := (show V ≃L[ℝ] E from G.frame 0).trans
    (chartEquiv I x0 (mem_extChartAt_source x0)) with hQ
  have hsrc : ∀ᶠ t in 𝓝 t0, γ t ∈ φ.source :=
    (hγ.continuousAt (x := t0)).preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hpsrc)
  have hPhiv : ∀ t, γ t ∈ φ.source → ∀ v : V,
      Phi t v = mfderiv I 𝓘(ℝ, E) φ (γ t) (G.frame t v) := by
    intro t ht v
    have hq : e t 0 ∈ φ.source := by
      rw [he0x]
      exact ht
    have h1 := DFunLike.congr_fun (hchartv t 0 (by simpa using hρ) hq).1 v
    exact h1.trans ((hvert t v).2 ht)
  have hfact : ∀ᶠ t in 𝓝 t0, (Phi t).comp (G.transport t) =
      (Wf t).comp (Q : V →L[ℝ] E) := by
    have hd : ∀ᶠ t in 𝓝 t0, DifferentiableAt ℝ g (t, y0) := by
      have h1 : ∀ᶠ b in 𝓝 (t0, y0), DifferentiableAt ℝ g b := by
        filter_upwards [hg2.eventually (by simp)] with b hb
        exact hb.differentiableAt (by norm_num)
      exact (continuousAt_id.prod continuousAt_const :
        ContinuousAt (fun t : ℝ => (t, y0)) t0).eventually h1
    filter_upwards [hd, hsrc] with t ht hts
    ext1 v
    have hfl : MDifferentiableAt I I (G.flow t) x0 :=
      (ContMDiffAt.comp (f := fun x' => (t, x')) x0 (hflow _ (G.along t))
        (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by norm_num)
    have hec : MDifferentiableAt I 𝓘(ℝ, E) φ (G.flow t x0) :=
      (hφsm _ (by rw [G.trajectory t]; exact hts)).mdifferentiableAt (by norm_num)
    have hec0 : MDifferentiableAt I 𝓘(ℝ, E) φ (G.flow t (e0.symm y0)) := by
      rw [hψ0]
      exact hec
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I e0.symm y0 :=
      (contMDiffAt_chart_symm (I := I) x0 hy0t).mdifferentiableAt (by norm_num)
    have hflsymm : MDifferentiableAt 𝓘(ℝ, E) I (fun y => G.flow t (e0.symm y)) y0 := by
      refine MDifferentiableAt.comp (g := G.flow t) (f := e0.symm) y0 ?_ hsymm
      rw [hψ0]
      exact hfl
    have hslice : fderiv ℝ (fun y => g (t, y)) y0 = Wf t :=
      (ht.hasFDerivAt.comp y0 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t y0)).fderiv
    have hc1 := mfderiv_comp (I' := I) y0 hec0 hflsymm
    have hfl0 : MDifferentiableAt I I (G.flow t) (e0.symm y0) := by
      rw [hψ0]
      exact hfl
    have hc2 := mfderiv_comp (I' := I) y0 hfl0 hsymm
    have hQv : (mfderiv 𝓘(ℝ, E) I e0.symm y0 (Q v) : E) = G.frame 0 v :=
      (chartEquiv I x0 (mem_extChartAt_source x0)).symm_apply_apply
        (show E from G.frame 0 v)
    have hW1 : Wf t (Q v) = mfderiv I 𝓘(ℝ, E) φ (G.flow t (e0.symm y0))
        (mfderiv I I (G.flow t) (e0.symm y0) (mfderiv 𝓘(ℝ, E) I e0.symm y0 (Q v))) := by
      rw [← hslice, ← mfderiv_eq_fderiv]
      refine (DFunLike.congr_fun hc1 (Q v)).trans ?_
      exact congrArg (fun z : E =>
        (mfderiv I 𝓘(ℝ, E) φ (G.flow t (e0.symm y0)) z : E)) (DFunLike.congr_fun hc2 (Q v))
    have hW2 : Wf t (Q v) =
        mfderiv I 𝓘(ℝ, E) φ (G.flow t x0) (mfderiv I I (G.flow t) x0 (G.frame 0 v)) := by
      rw [hW1]
      have key : ∀ (x : M), x = x0 → ∀ z : E,
          (mfderiv I 𝓘(ℝ, E) φ (G.flow t x) (mfderiv I I (G.flow t) x z) : E) =
            mfderiv I 𝓘(ℝ, E) φ (G.flow t x0) (mfderiv I I (G.flow t) x0 z) := by
        rintro x rfl z
        rfl
      rw [key _ hψ0]
      exact congrArg (fun z : E => (mfderiv I 𝓘(ℝ, E) φ (G.flow t x0)
        (mfderiv I I (G.flow t) x0 z) : E)) hQv
    show Phi t (G.transport t v) = Wf t (Q v)
    rw [hPhiv t hts, hW2]
    have e1 : (G.frame t (G.transport t v) : E) = mfderiv I I (G.flow t) x0 (G.frame 0 v) :=
      (G.frame t).apply_symm_apply (mfderiv I I (G.flow t) x0 (G.frame 0 v))
    refine (congrArg (fun z : E => (mfderiv I 𝓘(ℝ, E) φ (γ t) z : E)) e1).trans ?_
    exact (mfderiv_point I p (G.trajectory t) _).symm
  have hkey : ∀ v : V, deriv Phi t0 (G.transport t0 v) +
      Phi t0 (deriv (fun t => G.transport t) t0 v) = Df (Phi t0 (G.transport t0 v)) := by
    intro v
    have hP' : HasDerivAt (fun t => G.transport t) (deriv (fun t => G.transport t) t0) t0 :=
      (hP.differentiable (by norm_num) t0).hasDerivAt
    have h1 := hPhi'.clm_comp hP'
    have h2 := hWf'.clm_comp (hasDerivAt_const t0 (Q : V →L[ℝ] E))
    have h3 := (h1.congr_of_eventuallyEq (hfact.mono fun t ht => ht.symm)).unique h2
    have h4 := DFunLike.congr_fun h3 v
    simp only [ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply] at h4
    rw [h4, hWfd]
    have h5 := DFunLike.congr_fun hfact.self_of_nhds v
    simp only [ContinuousLinearMap.comp_apply] at h5
    rw [h5]
  -- conclusion
  have hinvd : DifferentiableAt ℝ (fun w => (Av w).inverse) 0 := by
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := V) (M₂ := E))
        (Av 0) := by
      rw [hAv0]
      exact contDiffAt_map_inverse Φe
    exact (h1.comp (0 : V) hAvs).differentiableAt (by norm_num)
  have hJmd : DifferentiableAt ℝ Jm 0 := hJms.differentiableAt (by norm_num)
  refine ContinuousLinearMap.ext fun u => ?_
  have hZd : DifferentiableAt ℝ Z 0 := (hDZ u).2
  have hw := hJmd.hasFDerivAt.clm_apply hZd.hasFDerivAt
  have hfull := hinvd.hasFDerivAt.clm_apply hw
  rw [Filter.EventuallyEq.fderiv_eq hrep, hfull.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hZ0, map_zero, add_zero]
  obtain ⟨Pe, hPt⟩ := hPe t0
  have hPv : G.transport t0 (Pe.symm u) = u := by
    rw [← hPt]
    exact Pe.apply_symm_apply u
  have hPinv : (G.transport t0).inverse u = Pe.symm u := by
    rw [← hPt, ContinuousLinearMap.inverse_equiv]
    rfl
  have hDZu : fderiv ℝ Z 0 u =
      -(Φe (deriv (fun t => G.transport t) t0 (Pe.symm u))) := by
    rw [(hDZ u).1]
    have h1 := hkey (Pe.symm u)
    rw [hPv, hPhi0] at h1
    have h2 : (Φe : V →L[ℝ] E) u = Φe u := rfl
    have h3 : ∀ y, (Φe : V →L[ℝ] E) y = Φe y := fun _ => rfl
    simp only [h3] at h1
    rw [← h1]
    abel
  have hq0 : e t0 0 ∈ φ.source := by
    rw [he0x]
    exact hpsrc
  have hf1 : f (e t0 0) = 1 := by
    rw [he0x]
    exact f.eventuallyEq_one.self_of_nhds
  have hJ0 : ∀ y : V, Jm 0 (Φe y) = C (J.endo (γ t0) (G.frame t0 y)) := by
    intro y
    rw [hJmv 0 hq0 hf1]
    have key : ∀ (q : M) (hq : q ∈ φ.source), q = p →
        ∀ z : E, chartEquiv I p hq (J.endo q ((chartEquiv I p hq).symm z)) =
          C (J.endo p (C.symm z)) := by
      rintro q hq rfl z
      rfl
    rw [key _ hq0 (he0x t0)]
    have h1 : C.symm (Φe y) = G.frame t0 y := C.symm_apply_apply (show E from G.frame t0 y)
    rw [h1]
  rw [hDZu, hAv0, ContinuousLinearMap.inverse_equiv, map_neg, map_neg, hJ0]
  show -(Φe.symm (C (J.endo (γ t0) (G.frame t0
      (deriv (fun t => G.transport t) t0 (Pe.symm u)))))) =
    -((G.frame t0).symm (J.endo (γ t0) (G.frame t0
      (deriv (fun t => G.transport t) t0 ((G.transport t0).inverse u)))))
  rw [hPinv]
  have h1 : ∀ x : E, Φe.symm (C x) = (G.frame t0).symm x := fun x =>
    congrArg (G.frame t0).symm (C.symm_apply_apply x)
  rw [h1]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
