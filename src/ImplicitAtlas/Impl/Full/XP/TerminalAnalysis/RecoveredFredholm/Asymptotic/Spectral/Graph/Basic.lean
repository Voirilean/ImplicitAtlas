import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic

/-!
The asymptotic operator of a framed periodic orbit on the periodic first-order domain
(Pardon, (C.11.1)--(C.11.2)):  `A u = J (u' - P' P⁻¹ u)`, where `P` is the linearized flow read in
the frame.  Its graph is exactly the graph attached to the frame.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology

section Mul

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous coefficient maps `L²` of the period to itself. -/
theorem memLp_coeff (K : ℝ → V →L[ℝ] V) (hK : Continuous K) (z : OrbitL2 V) :
    Memℒp (fun t => K t (z t)) 2 orbitMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hK.continuousOn
  refine Memℒp.of_le_mul (c := C) (Lp.memℒp z)
    ((ContinuousLinearMap.id ℝ (V →L[ℝ] V)).aestronglyMeasurable_comp₂ hK.aestronglyMeasurable
      (Lp.aestronglyMeasurable z)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
    with t ht
  exact (K t).le_of_opNorm_le (hC t (Set.Ioc_subset_Icc_self ht)) _

/-- Multiplication by a continuous coefficient on `L²`. -/
def mulLp (K : ℝ → V →L[ℝ] V) (hK : Continuous K) : OrbitL2 V →ₗ[ℝ] OrbitL2 V where
  toFun z := (memLp_coeff K hK z).toLp _
  map_add' y z := by
    refine Lp.ext ?_
    filter_upwards [(memLp_coeff K hK (y + z)).coeFn_toLp, (memLp_coeff K hK y).coeFn_toLp,
      (memLp_coeff K hK z).coeFn_toLp, Lp.coeFn_add y z,
      Lp.coeFn_add ((memLp_coeff K hK y).toLp _) ((memLp_coeff K hK z).toLp _)] with t a b c d e
    rw [a, e, Pi.add_apply, b, c, d, Pi.add_apply, _root_.map_add]
  map_smul' r z := by
    refine Lp.ext ?_
    filter_upwards [(memLp_coeff K hK (r • z)).coeFn_toLp, (memLp_coeff K hK z).coeFn_toLp,
      Lp.coeFn_smul r z, Lp.coeFn_smul r ((memLp_coeff K hK z).toLp _)] with t a b c d
    rw [RingHom.id_apply, a, d, Pi.smul_apply, b, c, Pi.smul_apply, _root_.map_smul]

theorem coe_mulLp (K : ℝ → V →L[ℝ] V) (hK : Continuous K) (z : OrbitL2 V) :
    (mulLp K hK z : ℝ → V) =ᵐ[orbitMeasure] fun t => K t (z t) :=
  (memLp_coeff K hK z).coeFn_toLp

end Mul

theorem graphRealization {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    OrbitDomainDense V ∧ ∃ A : OrbitOperator V, G.isAsymptoticOperator A := by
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
  have hr : ∀ t x, P t ((P t).inverse x) = x := by
    intro t x
    obtain ⟨e, he⟩ := heq t
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply x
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
  refine ⟨Angular.orbitDomainDense V, ?_⟩
  let A : OrbitOperator V := (mulLp C hC.continuous).comp
    (Angular.derLin - (mulLp K hK).comp (orbitH1 V).subtype)
  have hA : ∀ u : ↥(orbitH1 V), ∀ᵐ t ∂orbitMeasure,
      A u t = C t (Angular.der u t - K t (u.val t)) := by
    intro u
    filter_upwards [coe_mulLp C hC.continuous (Angular.der u - mulLp K hK u.val),
      Lp.coeFn_sub (Angular.der u) (mulLp K hK u.val), coe_mulLp K hK u.val] with t a b c
    refine a.trans ?_
    rw [b, Pi.sub_apply, c]
  have hd : ∀ t v, deriv (fun r => G.transport r v) t = K t (P t v) := by
    intro t v
    have h := ((hP.differentiable Angular.one_le_smooth) t).hasDerivAt.clm_apply
      (hasDerivAt_const t v)
    rw [_root_.map_zero, add_zero] at h
    refine h.deriv.trans ?_
    show deriv P t v = deriv P t ((P t).inverse (P t v))
    rw [hl]
  refine ⟨A, hb, fun u z => ?_⟩
  constructor
  · rintro ⟨w, hw, h⟩
    obtain rfl := Angular.isOrbitDerivative_unique hw (Angular.der_spec u)
    refine Lp.ext ?_
    filter_upwards [h, hA u] with t ht ha
    obtain ⟨v, hv, hz⟩ := ht
    rw [ha, hz, hd]
    show C t (Angular.der u t - K t (u.val t)) = C t (Angular.der u t - K t (P t v))
    rw [show P t v = u.val t from hv]
  · rintro rfl
    refine ⟨Angular.der u, Angular.der_spec u, ?_⟩
    filter_upwards [hA u] with t ha
    refine ⟨(P t).inverse (u.val t), hr _ _, ?_⟩
    rw [ha, hd, hr]
    rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
