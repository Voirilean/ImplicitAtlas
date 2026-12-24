import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Graph.Basic

/-!
# The graph norm controls the periodic weak derivative

Pardon, arXiv:1309.2370v6, Lemma C.1.6 and (C.11.1)--(C.11.2).  For the operator
`A u = J (u' - P' P⁻¹ u)` attached to a framed periodic orbit, `J² = -1` gives
`u' = P' P⁻¹ u - J (A u)`, and both coefficients are continuous, hence bounded on one period.
No nondegeneracy and no self-adjointness is used.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology

theorem graphDerivativeBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t))
    (A : OrbitOperator V) (hA : G.isAsymptoticOperator A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ↥(orbitH1 V), ‖Angular.der u‖ ≤ C * (‖u.val‖ + ‖A u‖) := by
  obtain ⟨hP, hC, -, -⟩ := geometryCoefficients I hI G hb
  let P : ℝ → V →L[ℝ] V := fun t => G.transport t
  let C : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
    ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
  change ContDiff ℝ ∞ P at hP
  change ContDiff ℝ ∞ C at hC
  have heq : ∀ t, ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = P t := fun t =>
    ⟨(LinearEquiv.ofBijective (P t).toLinearMap (hb t)).toContinuousLinearEquiv, by
      apply ContinuousLinearMap.ext
      intro v
      rfl⟩
  have hl : ∀ t v, (P t).inverse (P t v) = v := by
    intro t v
    obtain ⟨e, he⟩ := heq t
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply v
  have hInv : Continuous (fun t => (P t).inverse) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    obtain ⟨e, he⟩ := heq s
    have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := V) (M₂ := V)) (P s) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact ContinuousAt.comp (f := P) h.continuousAt hP.continuous.continuousAt
  let K : ℝ → V →L[ℝ] V := fun t => (deriv P t).comp (P t).inverse
  have hK : Continuous K := (hP.continuous_deriv Angular.one_le_smooth).clm_comp hInv
  have hd : ∀ t v, deriv (fun r => G.transport r v) t = K t (P t v) := by
    intro t v
    have h := ((hP.differentiable Angular.one_le_smooth) t).hasDerivAt.clm_apply
      (hasDerivAt_const t v)
    rw [_root_.map_zero, add_zero] at h
    refine h.deriv.trans ?_
    show deriv P t v = deriv P t ((P t).inverse (P t v))
    rw [hl]
  have hsq : ∀ t w, C t (C t w) = -w := by
    intro t w
    change (G.frame t).symm (J.endo (γ t) ((G.frame t)
      ((G.frame t).symm (J.endo (γ t) (G.frame t w))))) = -w
    rw [ContinuousLinearEquiv.apply_symm_apply, J.sq, _root_.map_neg,
      ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨BK, hBK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hK.continuousOn
  obtain ⟨BC, hBC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hC.continuous.continuousOn
  refine ⟨|BK| + |BC| + 1, by positivity, fun u => ?_⟩
  -- the pointwise identity `u' - K u = -J (A u)`
  have hpt : ∀ᵐ t ∂orbitMeasure,
      ‖(Angular.der u - mulLp K hK u.val : OrbitL2 V) t‖ ≤ |BC| * ‖(A u : OrbitL2 V) t‖ := by
    obtain ⟨w, hw, h⟩ := (hA.2 u (A u)).mpr rfl
    obtain rfl := Angular.isOrbitDerivative_unique hw (Angular.der_spec u)
    filter_upwards [h, coe_mulLp K hK u.val, Lp.coeFn_sub (Angular.der u) (mulLp K hK u.val),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with t ht hk hs htm
    obtain ⟨v, hv, hz⟩ := ht
    have e1 : (A u : OrbitL2 V) t = C t (Angular.der u t - K t (u.val t)) := by
      rw [hz, hd, show P t v = u.val t from hv]
      rfl
    have e2 : Angular.der u t - K t (u.val t) = -C t ((A u : OrbitL2 V) t) := by
      rw [e1, hsq, neg_neg]
    rw [hs, Pi.sub_apply, hk, e2, norm_neg]
    exact (C t).le_of_opNorm_le ((hBC t (Set.Ioc_subset_Icc_self htm)).trans (le_abs_self _)) _
  have h1 : ‖Angular.der u - mulLp K hK u.val‖ ≤ |BC| * ‖A u‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul hpt
  have h2 : ‖mulLp K hK u.val‖ ≤ |BK| * ‖u.val‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coe_mulLp K hK u.val,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t hk htm
    rw [hk]
    exact (K t).le_of_opNorm_le ((hBK t (Set.Ioc_subset_Icc_self htm)).trans (le_abs_self _)) _
  have h3 : ‖Angular.der u‖ ≤
      ‖Angular.der u - mulLp K hK u.val‖ + ‖mulLp K hK u.val‖ := by
    have h := norm_add_le (Angular.der u - mulLp K hK u.val) (mulLp K hK u.val)
    rwa [sub_add_cancel] at h
  have h4 := norm_nonneg u.val
  have h5 := norm_nonneg (A u)
  have h6 := abs_nonneg BK
  have h7 := abs_nonneg BC
  nlinarith [mul_nonneg h6 h5, mul_nonneg h7 h4]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
