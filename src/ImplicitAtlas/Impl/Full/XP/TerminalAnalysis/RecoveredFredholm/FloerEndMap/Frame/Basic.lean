import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Periodic

/-! Every nondegenerate endpoint has a smooth periodic unitary frame, and the spectral gap of
its asymptotic operator does not depend on the frame (Pardon, C.1.6 and C.11.1). -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open scoped ContDiff Manifold Topology RealInnerProductSpace

section Change

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ} {γ : ℝ → M}
  [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]

/-- Solutions of the Hamiltonian equation with one initial value coincide. -/
theorem curve_unique (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry H))
    (σ : SymplecticStructure I M) (c1 c2 : ℝ → M) (lo hi : ℝ)
    (h1 : ∀ r ∈ Ioo lo hi, MDifferentiableAt 𝓘(ℝ, ℝ) I c1 r ∧
      mfderiv 𝓘(ℝ, ℝ) I c1 r (1 : ℝ) = hamiltonianField σ (H r) (c1 r))
    (h2 : ∀ r ∈ Ioo lo hi, MDifferentiableAt 𝓘(ℝ, ℝ) I c2 r ∧
      mfderiv 𝓘(ℝ, ℝ) I c2 r (1 : ℝ) = hamiltonianField σ (H r) (c2 r))
    (s0 : ℝ) (hs0 : s0 ∈ Ioo lo hi) (h0 : c1 s0 = c2 s0) :
    ∀ r ∈ Ioo lo hi, c1 r = c2 r := by
  have hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    hH.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  set Z : Set (Ioo lo hi) := {r | c1 r.1 = c2 r.1} with hZ
  have hcont : ∀ c : ℝ → M, (∀ r ∈ Ioo lo hi, MDifferentiableAt 𝓘(ℝ, ℝ) I c r) →
      Continuous fun r : Ioo lo hi => c r.1 := by
    intro c hc
    refine continuous_iff_continuousAt.2 fun r => ?_
    exact ContinuousAt.comp (f := Subtype.val) (hc r.1 r.2).continuousAt
      continuous_subtype_val.continuousAt
  have hcl : IsClosed Z := isClosed_eq (hcont c1 fun r hr => (h1 r hr).1)
    (hcont c2 fun r hr => (h2 r hr).1)
  have hop : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun r1 hr1 => ?_
    have he : ∀ᶠ r in 𝓝 r1.1, c1 r = c2 r := by
      set q := c1 r1.1 with hq
      set z1 := extChartAt I q q with hz1
      have hz1t : z1 ∈ (extChartAt I q).target := mem_extChartAt_target q
      have hV : ContDiffAt ℝ 1 (Function.uncurry fun (r : ℝ) (z : E) => fieldCoord σ H q r z)
          (r1.1, z1) :=
        (contDiffAt_fieldCoord σ H q hH r1.1 hz1t).of_le (by exact_mod_cast le_top)
      obtain ⟨K, W, hW, hlip⟩ := hV.exists_lipschitzOnWith
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
      have hc2q : c2 r1.1 = q := hr1.symm
      have hchart : ∀ c : ℝ → M, c r1.1 = q →
          (∀ r ∈ Ioo lo hi, MDifferentiableAt 𝓘(ℝ, ℝ) I c r ∧
            mfderiv 𝓘(ℝ, ℝ) I c r (1 : ℝ) = hamiltonianField σ (H r) (c r)) →
          ∀ᶠ r in 𝓝 r1.1, c r ∈ (extChartAt I q).source ∧
            HasDerivAt (extChartAt I q ∘ c)
              (fieldCoord σ H q r (extChartAt I q (c r))) r ∧
            extChartAt I q (c r) ∈ Metric.ball z1 ε := by
        intro c hc hsol
        have hcc : ContinuousAt c r1.1 := (hsol r1.1 r1.2).1.continuousAt
        have hsrc : ∀ᶠ r in 𝓝 r1.1, c r ∈ (extChartAt I q).source :=
          hcc.preimage_mem_nhds (by
            rw [hc]; exact (isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
        have hball' : ∀ᶠ r in 𝓝 r1.1, extChartAt I q (c r) ∈ Metric.ball z1 ε := by
          have h : ContinuousAt (fun r => extChartAt I q (c r)) r1.1 := by
            have h' : ContinuousAt (extChartAt I q) (c r1.1) := by
              rw [hc]; exact continuousAt_extChartAt q
            exact ContinuousAt.comp (f := c) h' hcc
          exact h.preimage_mem_nhds (by rw [hc]; exact Metric.ball_mem_nhds _ hε)
        filter_upwards [hsrc, hball', Ioo_mem_nhds r1.2.1 r1.2.2] with r hr hb hI
        exact ⟨hr, chart_hasDerivAt σ H hHs q (hsol r hI).1 (hsol r hI).2 hr, hb⟩
      have hev := Filter.Eventually.and
        (Filter.Eventually.and (hchart c1 rfl h1) (hchart c2 hc2q h2))
        (Metric.ball_mem_nhds r1.1 hε)
      obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 hev
      rw [Real.ball_eq_Ioo] at hρs
      have hr1m : r1.1 ∈ Ioo (r1.1 - ρ) (r1.1 + ρ) := ⟨by linarith, by linarith⟩
      have hl : ∀ r ∈ Ioo (r1.1 - ρ) (r1.1 + ρ),
          LipschitzOnWith K (fun z => fieldCoord σ H q r z) (Metric.ball z1 ε) := by
        intro r hr
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        have hrb : r ∈ Metric.ball r1.1 ε := (hρs hr).2
        have hm : ∀ z ∈ Metric.ball z1 ε, (r, z) ∈ W := by
          intro z hz
          apply hball
          rw [← ball_prod_same]
          exact ⟨hrb, hz⟩
        have h := hlip.dist_le_mul (r, x) (hm x hx) (r, y) (hm y hy)
        rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
      have hk := ODE_solution_unique_of_mem_Ioo (s := fun _ => Metric.ball z1 ε) hl hr1m
        (f := extChartAt I q ∘ c1) (g := extChartAt I q ∘ c2)
        (fun r hr => ⟨(hρs hr).1.1.2.1, (hρs hr).1.1.2.2⟩)
        (fun r hr => ⟨(hρs hr).1.2.2.1, (hρs hr).1.2.2.2⟩)
        (by simp only [Function.comp_apply, hc2q, ← hq])
      filter_upwards [Ioo_mem_nhds hr1m.1 hr1m.2] with r hr
      exact (extChartAt I q).injOn (hρs hr).1.1.1 (hρs hr).1.2.1 (hk hr)
    exact (continuous_subtype_val.tendsto r1).eventually he
  intro r hr
  haveI : PreconnectedSpace (Ioo lo hi) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hu : Z = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨s0, hs0⟩, h0⟩
  have h : (⟨r, hr⟩ : Ioo lo hi) ∈ Z := by rw [hu]; exact mem_univ _
  exact h

/-- The flows of two frames of one orbit agree near its initial point. -/
theorem flow_agree (G G' : OrbitFrame σ J H γ V) (t : ℝ) :
    G'.flow t =ᶠ[𝓝 (γ 0)] G.flow t := by
  set lo := min 0 t - 1 with hlo
  set hi := max 0 t + 1 with hhi
  have h0lo : lo < 0 := by have := min_le_left (0 : ℝ) t; rw [hlo]; linarith
  have h0hi : 0 < hi := by have := le_max_left (0 : ℝ) t; rw [hhi]; linarith
  have htm : t ∈ Ioo lo hi := by
    have h1 := min_le_right (0 : ℝ) t
    have h2 := le_max_right (0 : ℝ) t
    exact ⟨by rw [hlo]; linarith, by rw [hhi]; linarith⟩
  have hev : ∀ᶠ x in 𝓝 (γ 0), ∀ r ∈ Icc lo hi, (r, x) ∈ G.region ∧ (r, x) ∈ G'.region := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    have h : ∀ᶠ z in 𝓝 (r, γ 0), z ∈ G.region ∧ z ∈ G'.region :=
      Filter.Eventually.and (G.opened.mem_nhds (G.along r)) (G'.opened.mem_nhds (G'.along r))
    have hs : Tendsto (fun z : M × ℝ => (z.2, z.1)) (𝓝 (γ 0, r)) (𝓝 (r, γ 0)) :=
      (continuous_snd.prod_mk continuous_fst).tendsto _
    exact hs.eventually h
  filter_upwards [hev] with x hx
  have hsol : ∀ G0 : OrbitFrame σ J H γ V, (∀ r ∈ Icc lo hi, (r, x) ∈ G0.region) →
      ∀ r ∈ Ioo lo hi, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => G0.flow s x) r ∧
        mfderiv 𝓘(ℝ, ℝ) I (fun s => G0.flow s x) r (1 : ℝ) =
          hamiltonianField σ (H r) (G0.flow r x) := by
    intro G0 hr0 r hr
    have hm := hr0 r (Ioo_subset_Icc_self hr)
    refine ⟨?_, G0.ode r x hm⟩
    have h : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry G0.flow) (r, x) :=
      G0.smooth.contMDiffAt (G0.opened.mem_nhds hm)
    exact (ContMDiffAt.comp (f := fun s : ℝ => (s, x)) r h
      (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by exact_mod_cast le_top)
  have h00 : (0 : ℝ) ∈ Icc lo hi := ⟨h0lo.le, h0hi.le⟩
  refine curve_unique G.hSmooth σ (fun s => G'.flow s x) (fun s => G.flow s x) lo hi
    (hsol G' fun r hr => (hx r hr).2) (hsol G fun r hr => (hx r hr).1) 0 ⟨h0lo, h0hi⟩ ?_ t htm
  change G'.flow 0 x = G.flow 0 x
  rw [G'.start x (hx 0 h00).2, G.start x (hx 0 h00).1]

/-- The change of frame is smooth. -/
theorem smooth_change [FiniteDimensional ℝ V] (G G' : OrbitFrame σ J H γ V)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContDiff ℝ ∞ (fun t => (G.frame t).symm.toContinuousLinearMap.comp
      (G'.frame t).toContinuousLinearMap) := by
  refine contDiff_iff_contDiffAt.2 fun s0 => ?_
  set p := γ s0 with hp
  have hsrc : ∀ᶠ t in 𝓝 s0, γ t ∈ (extChartAt I p).source :=
    (hγ.continuous.continuousAt (x := s0)).preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  set Φ : OrbitFrame σ J H γ V → ℝ → V →L[ℝ] E := fun G0 t =>
    (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) : E →L[ℝ] E).comp
      ((G0.frame t).toContinuousLinearMap : V →L[ℝ] E) with hΦdef
  have hΦ : ∀ G0, ContDiffAt ℝ ∞ (Φ G0) s0 := fun G0 =>
    contDiffAt_clm_of_apply (Φ G0) s0 fun v =>
      smooth_coord I γ (fun t => G0.frame t v) s0 (G0.frameSmooth v s0)
  have hΨ : ∀ t, γ t ∈ (extChartAt I p).source →
      ∃ Ψ : V ≃L[ℝ] E, (Ψ : V →L[ℝ] E) = Φ G t := by
    intro t ht
    refine ⟨(show V ≃L[ℝ] E from G.frame t).trans (chartEquiv I p ht), ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hinv : ContDiffAt ℝ ∞ (fun t => (Φ G t).inverse) s0 := by
    obtain ⟨Ψ, hΨ0⟩ := hΨ s0 (mem_extChartAt_source p)
    have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := V) (M₂ := E))
        (Φ G s0) := by
      rw [← hΨ0]
      exact contDiffAt_map_inverse Ψ
    exact h.comp s0 (hΦ G)
  refine (hinv.clm_comp (hΦ G')).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with t ht
  obtain ⟨Ψ, hΨt⟩ := hΨ t ht
  apply ContinuousLinearMap.ext
  intro v
  have h : Φ G' t v = Φ G t ((G.frame t).symm (G'.frame t v)) := by
    change mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t) (G'.frame t v) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) (γ t)
        (G.frame t ((G.frame t).symm (G'.frame t v)))
    rw [(G.frame t).apply_symm_apply]
  change (G.frame t).symm (G'.frame t v) = (Φ G t).inverse (Φ G' t v)
  rw [h, ← hΨt, ContinuousLinearMap.inverse_equiv]
  exact (Ψ.symm_apply_apply _).symm

/-- A continuous family of operators preserves `L²` of the period. -/
theorem change_memLp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (K : ℝ → W →L[ℝ] W) (hK : Continuous K) (z : OrbitL2 W) :
    Memℒp (fun t => K t (z t)) 2 orbitMeasure := memLp_coeff K hK z

/-- An eigenvector in one frame gives an eigenvector with the same eigenvalue in any other. -/
theorem eigen_change [FiniteDimensional ℝ V] [SecondCountableTopology M]
    (hI : Set.range I = Set.univ) (G G' : OrbitFrame σ J H γ V)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (u : ↥(orbitH1 V)) (a : ℝ) (hu : u.val ≠ 0)
    (h : G'.graph u.val (a • u.val)) :
    ∃ u0 : ↥(orbitH1 V), u0.val ≠ 0 ∧ G.graph u0.val (a • u0.val) := by
  set Q : ℝ → V →L[ℝ] V := fun t =>
    (G.frame t).symm.toContinuousLinearMap.comp (G'.frame t).toContinuousLinearMap with hQdef
  set S : ℝ → V →L[ℝ] V := fun t =>
    (G'.frame t).symm.toContinuousLinearMap.comp (G.frame t).toContinuousLinearMap with hSdef
  have hQ : ContDiff ℝ ∞ Q := smooth_change G G' hγ
  have hS : ContDiff ℝ ∞ S := smooth_change G' G hγ
  have hQv : ∀ t v, Q t v = (G.frame t).symm (G'.frame t v) := fun t v => rfl
  have hGQ : ∀ t v, G.frame t (Q t v) = G'.frame t v := fun t v =>
    (G.frame t).apply_symm_apply (G'.frame t v)
  have hQS : ∀ t x, Q t (S t x) = x := by
    intro t x
    change (G.frame t).symm (G'.frame t ((G'.frame t).symm (G.frame t x))) = x
    rw [(G'.frame t).apply_symm_apply, (G.frame t).symm_apply_apply]
  have hSQ : ∀ t x, S t (Q t x) = x := by
    intro t x
    change (G'.frame t).symm (G.frame t ((G.frame t).symm (G'.frame t x))) = x
    rw [(G.frame t).apply_symm_apply, (G'.frame t).symm_apply_apply]
  have hiso : ∀ t x y, ⟪Q t x, y⟫ = ⟪x, S t y⟫ := by
    intro t x y
    have h1 := G.metric t (Q t x) y
    have h2 := G'.metric t x (S t y)
    rw [h1, h2, hGQ]
    have h3 : G'.frame t (S t y) = G.frame t y := (G'.frame t).apply_symm_apply (G.frame t y)
    rw [h3]
  have hper : ∀ (G0 : OrbitFrame σ J H γ V) (t : ℝ) (v : V),
      (G0.frame (t + 1) v : E) = (G0.frame t v : E) := fun G0 t v =>
    congrArg (fun z : TangentBundle I M => (show E from z.2)) (G0.framePeriodic t v)
  have hpers : ∀ (G0 : OrbitFrame σ J H γ V) (t : ℝ) (w : E),
      ((G0.frame (t + 1)).symm w : V) = (G0.frame t).symm w := by
    intro G0 t w
    apply (G0.frame (t + 1)).injective
    refine ((G0.frame (t + 1)).apply_symm_apply w).trans ?_
    exact ((hper G0 t _).trans ((G0.frame t).apply_symm_apply w)).symm
  have hSper : Function.Periodic S 1 := by
    intro t
    apply ContinuousLinearMap.ext
    intro v
    change (G'.frame (t + 1)).symm (G.frame (t + 1) v) = (G'.frame t).symm (G.frame t v)
    exact (hpers G' t _).trans (congrArg (G'.frame t).symm (hper G t v))
  have hQd : Continuous (deriv Q) := hQ.continuous_deriv Angular.one_le_smooth
  have hSd : Continuous (deriv S) := hS.continuous_deriv Angular.one_le_smooth
  have hderivQS : ∀ t x y, ⟪deriv Q t x, y⟫ = ⟪x, deriv S t y⟫ := by
    intro t x y
    have hdQ := (hQ.differentiable Angular.one_le_smooth t).hasDerivAt
    have hdS := (hS.differentiable Angular.one_le_smooth t).hasDerivAt
    have h1 : HasDerivAt (fun s => ⟪Q s x, y⟫) ⟪deriv Q t x, y⟫ t := by
      have h := (hdQ.clm_apply (hasDerivAt_const t x)).inner ℝ (hasDerivAt_const t y)
      simpa using h
    have h2 : HasDerivAt (fun s => ⟪x, S s y⟫) ⟪x, deriv S t y⟫ t := by
      have h := (hasDerivAt_const t x).inner ℝ (hdS.clm_apply (hasDerivAt_const t y))
      simpa using h
    have he : (fun s => ⟪Q s x, y⟫) = fun s => ⟪x, S s y⟫ := funext fun s => hiso s x y
    rw [he] at h1
    exact h1.unique h2
  obtain ⟨w, hw, hae⟩ := h
  set u0 : OrbitL2 V := mulLp Q hQ.continuous u.val with hu0def
  set w0 : OrbitL2 V := mulLp Q hQ.continuous w + mulLp (deriv Q) hQd u.val with hw0def
  have hwd : IsOrbitDerivative u0 w0 := by
    rw [Angular.isOrbitDerivative_iff]
    intro g hg
    have hg' : Continuous (deriv g) := Angular.continuous_deriv_test hg
    have hf : Angular.IsPeriodicTest (fun t => S t (g t)) :=
      ⟨hS.clm_apply hg.1, fun t => by
        change S (t + 1) (g (t + 1)) = S t (g t)
        rw [hSper t, hg.2 t]⟩
    have h1 : Continuous fun t => deriv S t (g t) := hSd.clm_apply hg.1.continuous
    have h2 : Continuous fun t => S t (deriv g t) := hS.continuous.clm_apply hg'
    have hderiv : ∀ t, deriv (fun s => S s (g s)) t = deriv S t (g t) + S t (deriv g t) :=
      fun t => ((hS.differentiable Angular.one_le_smooth t).hasDerivAt.clm_apply
        (hg.1.differentiable Angular.one_le_smooth t).hasDerivAt).deriv
    have hsplit : Angular.toL (Angular.continuous_deriv_test hf) =
        Angular.toL h1 + Angular.toL h2 := by
      refine Lp.ext ?_
      filter_upwards [Angular.coe_toL (Angular.continuous_deriv_test hf), Angular.coe_toL h1,
        Angular.coe_toL h2, Lp.coeFn_add (Angular.toL h1) (Angular.toL h2)] with t a b c d
      rw [a, d, Pi.add_apply, b, c, hderiv]
    have hws := (Angular.isOrbitDerivative_iff u.val w).mp hw _ hf
    rw [hsplit, inner_add_right] at hws
    have m1 : ⟪mulLp Q hQ.continuous w, Angular.toL hg.1.continuous⟫ =
        ⟪w, Angular.toL hf.1.continuous⟫ := by
      rw [Angular.inner_toL, Angular.inner_toL]
      refine integral_congr_ae ?_
      filter_upwards [coe_mulLp Q hQ.continuous w] with t ht
      rw [ht, hiso]
    have m2 : ⟪mulLp (deriv Q) hQd u.val, Angular.toL hg.1.continuous⟫ =
        ⟪u.val, Angular.toL h1⟫ := by
      rw [Angular.inner_toL, Angular.inner_toL]
      refine integral_congr_ae ?_
      filter_upwards [coe_mulLp (deriv Q) hQd u.val] with t ht
      rw [ht, hderivQS]
    have m3 : ⟪u0, Angular.toL hg'⟫ = ⟪u.val, Angular.toL h2⟫ := by
      rw [Angular.inner_toL, Angular.inner_toL]
      refine integral_congr_ae ?_
      filter_upwards [coe_mulLp Q hQ.continuous u.val] with t ht
      rw [hu0def, ht, hiso]
    change ⟪w0, Angular.toL hg.1.continuous⟫ = -⟪u0, Angular.toL hg'⟫
    rw [hw0def, inner_add_left, m1, m2, m3, hws]
    ring
  have hu0 : u0 ≠ 0 := by
    intro h0
    apply hu
    refine Lp.ext ?_
    have h1 : (u0 : ℝ → V) =ᵐ[orbitMeasure] 0 := by
      rw [h0]; exact Lp.coeFn_zero V 2 orbitMeasure
    filter_upwards [h1, coe_mulLp Q hQ.continuous u.val, Lp.coeFn_zero V 2 orbitMeasure]
      with t h2 h3 h4
    have h5 : Q t (u.val t) = 0 := h3.symm.trans h2
    have h6 := hSQ t (u.val t)
    rw [h5, map_zero] at h6
    rw [h4]
    exact h6.symm
  refine ⟨⟨u0, w0, hwd⟩, hu0, w0, hwd, ?_⟩
  have htr : ∀ t v, Q t (G'.transport t v) = G.transport t (Q 0 v) := by
    intro t v
    have hm := (flow_agree G G' t).mfderiv_eq (I := I) (I' := I)
    change (G.frame t).symm (G'.frame t ((G'.frame t).symm
      (mfderiv I I (G'.flow t) (γ 0) (G'.frame 0 v)))) =
      (G.frame t).symm (mfderiv I I (G.flow t) (γ 0) (G.frame 0 (Q 0 v)))
    rw [(G'.frame t).apply_symm_apply, hGQ, hm]
    rfl
  have hcx : ∀ t v, Q t (G'.complex t v) = G.complex t (Q t v) := by
    intro t v
    change (G.frame t).symm (G'.frame t ((G'.frame t).symm (J.endo (γ t) (G'.frame t v)))) =
      (G.frame t).symm (J.endo (γ t) (G.frame t (Q t v)))
    rw [(G'.frame t).apply_symm_apply, hGQ]
  have hP' : ContDiff ℝ ∞ (fun t => G'.transport t) :=
    (geometryCoefficients I hI G' (transportBijective I hI G')).1
  filter_upwards [hae, coe_mulLp Q hQ.continuous u.val, coe_mulLp Q hQ.continuous w,
    coe_mulLp (deriv Q) hQd u.val,
    Lp.coeFn_add (mulLp Q hQ.continuous w) (mulLp (deriv Q) hQd u.val),
    Lp.coeFn_smul a u0, Lp.coeFn_smul a u.val] with t h1 h2 h3 h4 h5 h6 h7
  obtain ⟨v, hv, hz⟩ := h1
  refine ⟨Q 0 v, ?_, ?_⟩
  · rw [← htr, hv]
    exact h2.symm
  · have hd : deriv (fun r => G.transport r (Q 0 v)) t =
        deriv Q t (u.val t) + Q t (deriv (fun r => G'.transport r v) t) := by
      have he : (fun r => G.transport r (Q 0 v)) = fun r => Q r (G'.transport r v) :=
        funext fun r => (htr r v).symm
      have hdv : HasDerivAt (fun r => G'.transport r v)
          (deriv (fun r => G'.transport r v) t) t :=
        ((hP'.clm_apply contDiff_const).differentiable Angular.one_le_smooth t).hasDerivAt
      rw [he, ((hQ.differentiable Angular.one_le_smooth t).hasDerivAt.clm_apply hdv).deriv, hv]
    have hw0t : w0 t = Q t (w t) + deriv Q t (u.val t) := by
      rw [hw0def, h5, Pi.add_apply, h3, h4]
    have h2' : u0 t = Q t (u.val t) := h2
    rw [h6, Pi.smul_apply, h2', hd, hw0t]
    have e1 : Q t (w t) + deriv Q t (u.val t) -
        (deriv Q t (u.val t) + Q t (deriv (fun r => G'.transport r v) t)) =
        Q t (w t - deriv (fun r => G'.transport r v) t) := by
      rw [map_sub]; abel
    rw [e1, ← hcx, ← hz, h7, Pi.smul_apply]
    exact ((Q t).map_smul a _).symm

end Change

theorem floerEndAnalysis : FloerEndAnalysis := by
  intro T p J hJ
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : SecondCountableTopology T.M := by
    haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
    haveI : SecondCountableTopology T.B := T.I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact T.B T.M
  obtain ⟨G⟩ := exists_germ T p
  obtain ⟨Fr, hFr⟩ := exists_frame T p J hJ G
  refine ⟨⟨_, ⟨Fr⟩⟩, ?_⟩
  have hb := transportBijective T.I T.boundaryless Fr
  obtain ⟨-, A, hA, -, hgap⟩ := spectralClaim T.I T.boundaryless Fr hb
  have hnd : Fr.nonDegenerate := by
    intro v hv
    have h01 : (Fr.frame 1 v : T.E) = (Fr.frame 0 v : T.E) := by
      have h := congrArg (fun z : TangentBundle T.I T.M => (show T.E from z.2))
        (Fr.framePeriodic 0 v)
      rw [zero_add] at h
      exact h
    have h2 := congrArg (Fr.frame 1) hv
    change Fr.frame 1 ((Fr.frame 1).symm
      (mfderiv T.I T.I (Fr.flow 1) (p.loop ((0 : ℝ) : FloerTime)) (Fr.frame 0 v))) =
      Fr.frame 1 v at h2
    rw [(Fr.frame 1).apply_symm_apply, hFr] at h2
    have h3 := G.nondeg (Fr.frame 0 v) (h2.trans h01)
    exact (Fr.frame 0).injective (h3.trans (map_zero (Fr.frame 0)).symm)
  have hgap' : ∃ δ : ℝ, 0 < δ ∧ ∀ u : ↥(orbitH1
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ T.E)))),
      u.val ≠ 0 → δ * ‖u.val‖ ≤ ‖A u‖ := by
    by_cases hnt : Nontrivial (EuclideanSpace ℝ (Fin (Module.finrank ℝ T.E)))
    · obtain ⟨gap, h1, h2⟩ := hgap hnt hnd
      exact ⟨gap, h1.1, fun u _ => h2 u⟩
    · haveI := not_nontrivial_iff_subsingleton.1 hnt
      refine ⟨1, one_pos, fun u hu => absurd ?_ hu⟩
      exact Lp.ext (Eventually.of_forall fun t => Subsingleton.elim _ _)
  obtain ⟨gap, hg, hbound⟩ := hgap'
  refine ⟨min gap 1 / 2, ?_, ?_, ?_⟩
  · have : 0 < min gap 1 := lt_min hg one_pos
    positivity
  · have := min_le_right gap (1 : ℝ)
    linarith
  intro n G' u a hu hgraph
  have hn : n = Module.finrank ℝ T.E := by
    have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ T.E :=
      (G'.frame 0).toLinearEquiv.finrank_eq
    rwa [finrank_euclideanSpace_fin] at h
  subst hn
  obtain ⟨u0, hu0, hgr⟩ := eigen_change T.boundaryless Fr G' p.smooth u a hu hgraph
  have hAu : A u0 = a • u0.val := (hA.2 u0 _).mp hgr
  have h1 := hbound u0 hu0
  rw [hAu, norm_smul, Real.norm_eq_abs] at h1
  have h2 : gap ≤ |a| := le_of_mul_le_mul_right h1 (norm_pos_iff.2 hu0)
  have h3 := min_le_left gap (1 : ℝ)
  have h4 : 0 < min gap 1 := lt_min hg one_pos
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
