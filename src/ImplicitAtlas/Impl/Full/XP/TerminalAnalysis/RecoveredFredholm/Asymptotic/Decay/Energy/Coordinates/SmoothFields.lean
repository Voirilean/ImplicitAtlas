import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic

/-!
# Smoothness of the almost complex structure and the Hamiltonian field in a fixed chart

For an exponential chart `e` along an orbit (Pardon, arXiv:1309.2370v6, §C.11.4), we fix a point
`p` of the parameter ball and the target chart at `a = e p.1 p.2`.  The coordinate expressions of
`J` and of the Hamiltonian vector field along `e` are smooth at `p`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
  (fieldCoord fieldCoord_eq contDiffAt_fieldCoord)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
  (smooth_localField triv_snd)
open scoped ContDiff Manifold Topology RealInnerProductSpace

/-- A family of maps out of a finite-dimensional space, depending on a parameter in a normed
space, is smooth if it is smooth on every vector. -/
theorem contDiffAt_clm_of_apply_param {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : X → V →L[ℝ] W) (s : X) (h : ∀ v, ContDiffAt ℝ ∞ (fun t => A t v) s) :
    ContDiffAt ℝ ∞ A s := by
  let b := Module.finBasis ℝ V
  let φ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have e : A = fun t => ∑ i, ContinuousLinearMap.smulRightL ℝ V W (φ i) (A t (b i)) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    rw [_root_.ContinuousLinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul]
    rfl
  rw [e]
  exact ContDiffAt.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ V W (φ i)).contDiff.contDiffAt.comp s (h (b i))

/-- The coordinate expressions of `J` and of the Hamiltonian field in the chart at `e p` are
smooth at `p`. -/
theorem energyFixedFieldsSmooth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    ∀ p : ℝ × V, ‖p.2‖ < ρ →
      let a := e p.1 p.2
      let D : ℝ × V → E →L[ℝ] E := fun q => mfderiv I 𝓘(ℝ,E) (extChartAt I a) (e q.1 q.2)
      let Dinv : ℝ × V → E →L[ℝ] E := fun q =>
        mfderiv 𝓘(ℝ,E) I (extChartAt I a).symm (extChartAt I a (e q.1 q.2))
      let fixedJ : ℝ × V → E →L[ℝ] E := fun q =>
        ((D q).comp (J.endo (e q.1 q.2))).comp (Dinv q)
      let fixedH : ℝ × V → E := fun q =>
        D q (show E from hamiltonianField σ (H q.1) (e q.1 q.2))
      ContDiffAt ℝ ∞ fixedJ p ∧ ContDiffAt ℝ ∞ fixedH p := by
  intro p hp a D Dinv fixedJ fixedH
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  obtain ⟨_, _, hs, _⟩ := he
  -- the chart family is smooth near `p`
  have hopen : IsOpen {q : ℝ × V | ‖q.2‖ < ρ} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hfM : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) p :=
    hs.contMDiffAt (hopen.mem_nhds hp)
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × V) I ∞ (Function.uncurry e) p := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hfM
  have hcont : ContinuousAt (fun q : ℝ × V => e q.1 q.2) p := hf.continuousAt
  have hsrc : ∀ᶠ q in 𝓝 p, e q.1 q.2 ∈ (extChartAt I a).source :=
    hcont.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) a).mem_nhds (mem_extChartAt_source _))
  -- the coordinate of the chart family
  have hchart : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) a := by
    have h : a ∈ (chartAt F a).source := mem_chart_source F a
    exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
      ((chartAt F a).open_source.mem_nhds h)
  have hcoord : ContDiffAt ℝ ∞ (fun q : ℝ × V => extChartAt I a (e q.1 q.2)) p :=
    (hchart.comp p hf).contDiffAt
  constructor
  · -- the almost complex structure
    refine contDiffAt_clm_of_apply_param fixedJ p fun u => ?_
    obtain ⟨b⟩ : Nonempty (SmoothBumpFunction I a) := inferInstance
    set Y : ∀ x : M, TangentSpace I x := fun x => b x •
      (show E from mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm (extChartAt I a x) u) with hY
    have hJY := J.smooth Y (smooth_localField I a u b)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × V) I.tangent ∞
        (fun q : ℝ × V =>
          (⟨e q.1 q.2, J.endo (e q.1 q.2) (Y (e q.1 q.2))⟩ : TangentBundle I M)) p :=
      ContMDiffAt.comp (g := fun x => (⟨x, J.endo x (Y x)⟩ : TangentBundle I M))
        (f := Function.uncurry e) p (hJY _) hf
    rw [Bundle.contMDiffAt_totalSpace] at hcomp
    have h2 := hcomp.2.contDiffAt
    refine h2.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ q in 𝓝 p, b (e q.1 q.2) = 1 := by
      have h3 : ∀ᶠ x in 𝓝 a, b x = 1 := b.eventuallyEq_one
      exact hcont.eventually h3
    filter_upwards [hsrc, h1] with q hq hb
    have eY : (Y (e q.1 q.2) : E) = Dinv q u := by
      show b (e q.1 q.2) • _ = _
      rw [hb]
      exact one_smul ℝ _
    have hfix : fixedJ q u = D q (J.endo (e q.1 q.2) (Y (e q.1 q.2))) :=
      congrArg (fun w : E => (D q (J.endo (e q.1 q.2) w) : E)) eY.symm
    refine hfix.trans ?_
    exact (triv_snd I a hq _).symm
  · -- the Hamiltonian field
    have hH : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
      G.hSmooth.comp (contMDiff_const.prod_mk contMDiff_id)
    have h := contDiffAt_fieldCoord σ H a G.hSmooth p.1 (z := extChartAt I a a)
      (mem_extChartAt_target a)
    have hg : ContDiffAt ℝ ∞ (fun q : ℝ × V => (q.1, extChartAt I a (e q.1 q.2))) p :=
      contDiffAt_fst.prod hcoord
    have h' := h.comp p hg
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with q hq
    exact (fieldCoord_eq σ H a hH q.1 hq).symm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

end
