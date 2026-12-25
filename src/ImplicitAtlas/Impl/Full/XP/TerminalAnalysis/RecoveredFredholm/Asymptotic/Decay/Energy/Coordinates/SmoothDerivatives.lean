import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Coordinates.Invariant

/-!
# Regularity of the fixed chart derivatives of the exponential coordinates

Pardon, arXiv:1309.2370v6, C.11.4.  Around a point of the ball the exponential coordinates are
read in one fixed chart of the target.  The joint map is then smooth on an open neighbourhood,
so its time and vertical derivatives are smooth, and the chain rule identifies them with the
chart derivative applied to the manifold derivatives.
-/

noncomputable section

open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- In a fixed chart around `e p.1 p.2`, the joint exponential coordinates and their time and
vertical derivatives are smooth near `p`, and the derivatives are given by the chain rule. -/
theorem energyFixedDerivativeSmooth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (e : ℝ → V → M) (ρ : ℝ) (he : G.IsExpChart e ρ) :
    let vertical : ℝ × V → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ,V) I (e p.1) p.2
    let timeDeriv : ℝ × V → E := fun p => mfderiv 𝓘(ℝ,ℝ) I (fun t => e t p.2) p.1 (1 : ℝ)
    ∀ p : ℝ × V, ‖p.2‖ < ρ →
      let a := e p.1 p.2
      let fixed : ℝ × V → E := fun q => extChartAt I a (e q.1 q.2)
      let D : ℝ × V → E →L[ℝ] E := fun q => mfderiv I 𝓘(ℝ,E) (extChartAt I a) (e q.1 q.2)
      let fixedV : ℝ × V → V →L[ℝ] E := fun q => fderiv ℝ (fun v => fixed (q.1,v)) q.2
      let fixedT : ℝ × V → E := fun q => fderiv ℝ (fun t => fixed (t,q.2)) q.1 (1 : ℝ)
      ContDiffAt ℝ ∞ fixed p ∧ ContDiffAt ℝ ∞ fixedV p ∧ ContDiffAt ℝ ∞ fixedT p ∧
      (∀ᶠ q in 𝓝 p, e q.1 q.2 ∈ (extChartAt I a).source ∧
        fixedV q = (D q).comp (vertical q) ∧ fixedT q = D q (timeDeriv q)) := by
  intro vertical timeDeriv p hp a fixed D fixedV fixedT
  haveI : I.Boundaryless := ⟨hI⟩
  haveI := σ.manifold
  haveI := σ.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨_, _, hsm, _⟩ := he
  have hone : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hball : IsOpen {q : ℝ × V | ‖q.2‖ < ρ} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  let U : Set (ℝ × V) := {q | ‖q.2‖ < ρ} ∩ Function.uncurry e ⁻¹' (extChartAt I a).source
  have hU : IsOpen U :=
    hsm.continuousOn.isOpen_inter_preimage hball (isOpen_extChartAt_source a)
  have hpU : p ∈ U := ⟨hp, mem_extChartAt_source (I := I) a⟩
  have hsmAt : ∀ q ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) I ∞ (Function.uncurry e) q :=
    fun q hq => hsm.contMDiffAt (hball.mem_nhds hq.1)
  have hfix : ∀ q ∈ U, ContDiffAt ℝ ∞ fixed q := by
    intro q hq
    have hsrc : Function.uncurry e q ∈ (chartAt F a).source := by
      rw [← extChartAt_source I]
      exact hq.2
    have h : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞ fixed q :=
      (contMDiffAt_extChartAt' (I := I) (n := ∞) hsrc).comp q (hsmAt q hq)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt
  have hfixOn : ContDiffOn ℝ ∞ fixed U := fun q hq => (hfix q hq).contDiffWithinAt
  have hderiv : ContDiffOn ℝ ∞ (fderiv ℝ fixed) U :=
    hfixOn.fderiv_of_isOpen hU (le_of_eq rfl)
  have hdiff : ∀ q ∈ U, HasFDerivAt fixed (fderiv ℝ fixed q) q :=
    fun q hq => ((hfix q hq).differentiableAt hone).hasFDerivAt
  have hV : ∀ q ∈ U, fixedV q = (fderiv ℝ fixed q).comp (ContinuousLinearMap.inr ℝ ℝ V) := by
    intro q hq
    exact ((hdiff q hq).comp q.2 (hasFDerivAt_prod_mk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  have hT : ∀ q ∈ U, fixedT q = fderiv ℝ fixed q (ContinuousLinearMap.inl ℝ ℝ V 1) := by
    intro q hq
    have h : HasFDerivAt (fun t => fixed (t, q.2))
        ((fderiv ℝ fixed q).comp (ContinuousLinearMap.inl ℝ ℝ V)) q.1 :=
      HasFDerivAt.comp (g := fixed) (f := fun t => (t, q.2)) q.1 (hdiff q hq)
        (hasFDerivAt_prod_mk_left (𝕜 := ℝ) q.1 q.2)
    exact DFunLike.congr_fun h.fderiv (1 : ℝ)
  have hVOn : ContDiffOn ℝ ∞ fixedV U :=
    (hderiv.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ V))).congr hV
  have hTOn : ContDiffOn ℝ ∞ fixedT U :=
    (hderiv.clm_apply (contDiffOn_const (c := ContinuousLinearMap.inl ℝ ℝ V 1))).congr hT
  refine ⟨hfix p hpU, hVOn.contDiffAt (hU.mem_nhds hpU), hTOn.contDiffAt (hU.mem_nhds hpU), ?_⟩
  filter_upwards [hU.mem_nhds hpU] with q hq
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I a) (e q.1 q.2) :=
    Transport.mdifferentiableAt_chart a hq.2
  have hv : MDifferentiableAt 𝓘(ℝ, V) I (e q.1) q.2 :=
    ((hsmAt q hq).comp q.2 (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt hone
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => e t q.2) q.1 :=
    ((hsmAt q hq).comp q.1 (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt hone
  refine ⟨hq.2, ?_, ?_⟩
  · show fderiv ℝ (extChartAt I a ∘ e q.1) q.2 = _
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp q.2 hchart hv
  · have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt I a ∘ fun t => e t q.2) q.1 =
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) (e q.1 q.2)).comp
          (mfderiv 𝓘(ℝ, ℝ) I (fun t => e t q.2) q.1) :=
      mfderiv_comp q.1 hchart ht
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h (1 : ℝ)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
