import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Basic
noncomputable section
open MeasureTheory Filter ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

theorem cylinderSpectralIntegrals {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V)
    (hG : G.nonDegenerate) (A : OrbitOperator V) (gap : ℝ)
    (hA : G.isAsymptoticOperator A) (hg : isEndGap (orbitH1 V) A gap)
    (L K : ℝ → V →L[ℝ] V) (hL : L = (fun t : ℝ => (G.frame t).symm.toContinuousLinearMap.comp
        ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)))
    (hK : K = (fun t : ℝ => -(L t).comp ((deriv G.transport t).comp (G.transport t).inverse))) :
    Continuous L ∧ Continuous K ∧ (∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖) ∧
      (∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
        gap^2 * (∫ t : ℝ, ‖f t‖^2 ∂orbitMeasure) ≤ (∫ t : ℝ, ‖(L t (deriv f t) + K t (f t))‖^2 ∂orbitMeasure)) ∧
      (∀ f g : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 → ContDiff ℝ ∞ g → Function.Periodic g 1 →
        (∫ t : ℝ, ⟪f t, (L t (deriv g t) + K t (g t))⟫ ∂orbitMeasure) =
        (∫ t : ℝ, ⟪(L t (deriv f t) + K t (f t)), g t⟫ ∂orbitMeasure)) := by
  obtain ⟨hCs, _, hPs, hCC, hskew, _⟩ := Spectral.adjointCoefficients I hI G hA.1
  obtain ⟨hP, _, _, _⟩ := Spectral.geometryCoefficients I hI G hA.1
  rw [← hL] at hCs hCC hskew
  let D : ℝ → V →L[ℝ] V := fun t => (deriv G.transport t).comp (G.transport t).inverse
  change Continuous D at hPs
  have hLc : Continuous L := hCs.continuous
  have hKc : Continuous K := by
    rw [hK]
    exact (hLc.clm_comp hPs).neg
  have hLnorm : ∀ t v, ‖L t v‖ = ‖v‖ := by
    intro t v
    have h := hskew t v (L t v)
    rw [hCC, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (L t v), norm_nonneg v]
  have hident : ∀ t v, (G.transport t).inverse (G.transport t v) = v := by
    intro t v
    obtain ⟨e, he⟩ : ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = G.transport t :=
      ⟨(LinearEquiv.ofBijective (G.transport t).toLinearMap (hA.1 t)).toContinuousLinearEquiv, by
        apply ContinuousLinearMap.ext
        intro x
        rfl⟩
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply v
  have hder : ∀ t v, deriv (fun r => G.transport r v) t = D t (G.transport t v) := by
    intro t v
    have h := ((hP.differentiable Angular.one_le_smooth) t).hasDerivAt.clm_apply
      (hasDerivAt_const t v)
    rw [_root_.map_zero, add_zero] at h
    refine h.deriv.trans ?_
    show deriv G.transport t v = deriv G.transport t ((G.transport t).inverse (G.transport t v))
    rw [hident]
  obtain ⟨_, A', hA', hSA, hmin⟩ := Spectral.spectralClaim I hI G hA.1
  have hEqA := G.operator_unique hA' hA
  subst A'
  obtain ⟨δ, hδ, hcoer⟩ := hmin inferInstance hG
  have hEqδ := isEndGap.unique (orbitH1 V) A hδ hg
  subst δ
  let U (f : ℝ → V) (hf : Angular.IsPeriodicTest f) : ↥(orbitH1 V) :=
    ⟨Angular.toL hf.1.continuous, ⟨Angular.toL (Angular.continuous_deriv_test hf),
      Angular.isOrbitDerivative_test hf⟩⟩
  let op (f : ℝ → V) (t : ℝ) : V := L t (deriv f t) + K t (f t)
  have hopc (f : ℝ → V) (hf : Angular.IsPeriodicTest f) : Continuous (op f) :=
    (hLc.clm_apply (Angular.continuous_deriv_test hf)).add (hKc.clm_apply hf.1.continuous)
  have hU (f : ℝ → V) (hf : Angular.IsPeriodicTest f) : (U f hf).val = Angular.toL hf.1.continuous := rfl
  have hop (f : ℝ → V) (hf : Angular.IsPeriodicTest f) : A (U f hf) = Angular.toL (hopc f hf) := by
    obtain ⟨w, hw, heq⟩ := (hA.2 (U f hf) (A (U f hf))).mpr rfl
    have hderiv : w = Angular.toL (Angular.continuous_deriv_test hf) :=
      Angular.isOrbitDerivative_unique hw (Angular.isOrbitDerivative_test hf)
    rw [hderiv] at heq
    apply Lp.ext
    filter_upwards [heq, Angular.coe_toL hf.1.continuous, Angular.coe_toL (Angular.continuous_deriv_test hf),
      Angular.coe_toL (hopc f hf)] with t ht hft hdt hot
    obtain ⟨v, hv, hz⟩ := ht
    rw [hot, hz, hdt, hder, show G.transport t v = f t from hv.trans hft]
    have hcplx : ∀ x, G.complex t x = L t x := by intro x; rw [hL]; rfl
    rw [hcplx]
    unfold op
    rw [hK]
    simp [D, map_sub, sub_eq_add_neg]
  have hnorm_integral (f : ℝ → V) (hf : Continuous f) :
      ‖Angular.toL hf‖^2 = ∫ t, ‖f t‖^2 ∂orbitMeasure := by
    have h := Angular.inner_toL_toL hf hf
    simpa only [real_inner_self_eq_norm_sq] using h
  refine ⟨hLc,hKc,hLnorm,?_,?_⟩
  · intro f hfs hfp
    let hf : Angular.IsPeriodicTest f := ⟨hfs,hfp⟩
    have h := hcoer (U f hf)
    rw [hU f hf, hop f hf] at h
    have h0 : 0 ≤ gap * ‖Angular.toL hf.1.continuous‖ := mul_nonneg hg.1.le (norm_nonneg _)
    have hsq : (gap * ‖Angular.toL hf.1.continuous‖)^2 ≤ ‖Angular.toL (hopc f hf)‖^2 := by
      nlinarith [norm_nonneg (Angular.toL (hopc f hf)), mul_nonneg (sub_nonneg.mpr h)
        (add_nonneg h0 (norm_nonneg (Angular.toL (hopc f hf))))]
    rw [mul_pow, hnorm_integral f hf.1.continuous, hnorm_integral (op f) (hopc f hf)] at hsq
    exact hsq
  · intro f g hfs hfp hgs hgp
    let hf : Angular.IsPeriodicTest f := ⟨hfs,hfp⟩
    let hgt : Angular.IsPeriodicTest g := ⟨hgs,hgp⟩
    have h := (hSA.2 (U g hgt).val (A (U g hgt))).mpr ⟨(U g hgt).2,rfl⟩ (U f hf)
    unfold orbitInner at h
    rw [hU f hf, hU g hgt, hop f hf, hop g hgt, Angular.inner_toL_toL, Angular.inner_toL_toL] at h
    exact h.symm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
