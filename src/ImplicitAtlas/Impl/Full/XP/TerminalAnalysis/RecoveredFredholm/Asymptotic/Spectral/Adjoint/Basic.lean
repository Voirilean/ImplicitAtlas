import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Adjoint.Coefficients
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Adjoint.Abstract

/-!
# Self-adjointness of the asymptotic operator of a framed orbit (Pardon, (C.11.1))

Any operator realising the graph of an orbit frame has the coefficient formula
`A u = C (u' - P' P⁻¹ u)`, so the coefficient identities and the abstract adjoint theorem apply.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory Filter ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology

theorem asymptoticSelfAdjoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    ∀ A : OrbitOperator V, G.isAsymptoticOperator A → OrbitSelfAdjoint A := by
  intro A hA
  obtain ⟨hC, hCper, hK, hsq, hsk, hmix⟩ := adjointCoefficients I hI G hb
  obtain ⟨hP, -, -, -⟩ := geometryCoefficients I hI G hb
  set C : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
    ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap) with hCdef
  set P : ℝ → V →L[ℝ] V := G.transport with hPdef
  set K : ℝ → V →L[ℝ] V := fun t => (deriv P t).comp (P t).inverse with hKdef
  change ContDiff ℝ ∞ P at hP
  have hl : ∀ t v, (P t).inverse (P t v) = v := by
    intro t v
    obtain ⟨e, he⟩ : ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = P t :=
      ⟨(LinearEquiv.ofBijective (P t).toLinearMap (hb t)).toContinuousLinearEquiv, by
        apply ContinuousLinearMap.ext
        intro v
        rfl⟩
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply v
  have hd : ∀ t v, deriv (fun r => G.transport r v) t = K t (P t v) := by
    intro t v
    have h := ((hP.differentiable Angular.one_le_smooth) t).hasDerivAt.clm_apply
      (hasDerivAt_const t v)
    rw [_root_.map_zero, add_zero] at h
    refine h.deriv.trans ?_
    show deriv P t v = deriv P t ((P t).inverse (P t v))
    rw [hl]
  refine selfAdjointOfCoefficients C K hC hCper hK hsq hsk hmix (Angular.orbitDomainDense V) A
    fun u => ?_
  obtain ⟨w, hw, h⟩ := (hA.2 u (A u)).mpr rfl
  obtain rfl := Angular.isOrbitDerivative_unique hw (Angular.der_spec u)
  refine Lp.ext ?_
  filter_upwards [h, coe_mulLp C hC.continuous (Angular.der u - mulLp K hK u.val),
    Lp.coeFn_sub (Angular.der u) (mulLp K hK u.val), coe_mulLp K hK u.val] with t ht a b c
  obtain ⟨v, hv, hz⟩ := ht
  rw [a, b, Pi.sub_apply, c, hz, hd]
  show C t (Angular.der u t - K t (P t v)) = C t (Angular.der u t - K t (u.val t))
  rw [show P t v = u.val t from hv]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
