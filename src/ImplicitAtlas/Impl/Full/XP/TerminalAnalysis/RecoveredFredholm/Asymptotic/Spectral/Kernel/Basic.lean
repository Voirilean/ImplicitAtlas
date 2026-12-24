import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Graph.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open MeasureTheory Filter ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology

theorem nondegenerateInjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    ∀ A : OrbitOperator V, G.isAsymptoticOperator A →
      G.nonDegenerate → Function.Injective A := by
  intro A hA hn
  obtain ⟨hP, -, -, hP0⟩ := geometryCoefficients I hI G hb
  let P : ℝ → V →L[ℝ] V := G.transport
  let Q : ℝ → V →L[ℝ] V := fun t => (P t).inverse
  change ContDiff ℝ ∞ P at hP
  change P 0 = ContinuousLinearMap.id ℝ V at hP0
  have heq : ∀ t, ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = P t := fun t =>
    ⟨(LinearEquiv.ofBijective (P t).toLinearMap (hb t)).toContinuousLinearEquiv, by
      apply ContinuousLinearMap.ext
      intro v
      rfl⟩
  have hr : ∀ t x, P t (Q t x) = x := by
    intro t x
    dsimp [Q]
    obtain ⟨e, he⟩ := heq t
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply x
  have hl : ∀ t x, Q t (P t x) = x := by
    intro t x
    dsimp [Q]
    obtain ⟨e, he⟩ := heq t
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply x
  have hQ : ContDiff ℝ ∞ Q := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    obtain ⟨e, he⟩ := heq s
    have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := V) (M₂ := V)) (P s) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact h.comp s hP.contDiffAt
  have hJzero : ∀ t x, G.complex t x = 0 → x = 0 := by
    intro t x hx
    have e : J.endo (γ t) (G.frame t x) = 0 := by
      apply (G.frame t).symm.injective
      simpa only [OrbitFrame.complex, map_zero] using hx
    have e' := J.sq (γ t) (G.frame t x)
    rw [e, map_zero] at e'
    apply (G.frame t).injective
    rw [map_zero]
    exact neg_eq_zero.mp e'.symm
  have key : ∀ u : ↥(orbitH1 V), A u = 0 → u = 0 := by
    intro u hu
    obtain ⟨w, hw, hg⟩ := (hA.2 u 0).mpr hu
    obtain ⟨c, hc⟩ := Angular.exists_const_add_prim hw
    set U : ℝ → V := fun t => c + Angular.prim w t with hU
    have hUc : Continuous U := continuous_const.add (Angular.continuous_prim w)
    set K : ℝ → V := fun t => deriv P t (Q t (U t)) with hK
    have hKc : Continuous K :=
      (hP.continuous_deriv Angular.one_le_smooth).clm_apply (hQ.continuous.clm_apply hUc)
    have hwu : ∀ᵐ t ∂orbitMeasure, w t = K t := by
      filter_upwards [hc, hg, Lp.coeFn_zero V 2 orbitMeasure] with t ha hb' hz
      obtain ⟨v, hv, hvz⟩ := hb'
      rw [hz] at hvz
      have e := hJzero t _ hvz.symm
      have ev : v = Q t (U t) := by
        change u.val t = U t at ha
        change P t v = u.val t at hv
        rw [← ha, ← hv]
        exact (hl t v).symm
      have hd := ((hP.differentiable Angular.one_le_smooth) t).hasDerivAt.clm_apply
        (hasDerivAt_const t v)
      rw [_root_.map_zero, add_zero] at hd
      have hder : deriv (fun r => G.transport r v) t = deriv P t v := hd.deriv
      rw [sub_eq_zero] at e
      rw [e, hder, ev]
    set Y : ℝ → V := fun t => c + ∫ s in (0 : ℝ)..t, K s with hY
    have hYU : ∀ t ∈ Set.Icc (0 : ℝ) 1, Y t = U t := by
      intro t ht
      have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Set.Ioc (0 : ℝ) 1 → w s = K s :=
        (ae_restrict_iff' measurableSet_Ioc).mp hwu
      simp only [hY, hU]
      rw [Angular.prim]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h1] with s hs hst
      rw [Set.uIoc_of_le ht.1] at hst
      have hs1 : s ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right ht.2 hst
      rw [Set.indicator_of_mem hs1, hs hs1]
    have hY' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Y (deriv P t (Q t (Y t))) t := by
      intro t ht
      rw [hYU t ht]
      exact (Angular.hasDerivAt_primitive hKc t).const_add c
    set Z : ℝ → V := fun t => Q t (Y t) with hZ
    have hPY : ∀ t, P t (Z t) = Y t := fun t => hr t (Y t)
    have hZ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z 0 t := by
      intro t ht
      have hd := ((hQ.differentiable Angular.one_le_smooth) t).hasDerivAt.clm_apply
        (hY' t ht)
      change HasDerivAt Z (deriv Q t (Y t) + Q t (deriv P t (Q t (Y t)))) t at hd
      have he := ((hP.differentiable Angular.one_le_smooth) t).hasDerivAt.clm_apply hd
      have ee : (fun r => P r (Z r)) = Y := funext hPY
      rw [ee] at he
      have hE := he.deriv.symm.trans (hY' t ht).deriv
      change deriv P t (Z t) + P t (deriv Q t (Y t) + Q t (deriv P t (Q t (Y t)))) =
        deriv P t (Q t (Y t)) at hE
      have hh : P t (deriv Q t (Y t) + Q t (deriv P t (Q t (Y t)))) = 0 := by
        apply add_left_cancel (a := deriv P t (Z t))
        simpa only [add_zero, hZ] using hE
      have hh0 := (hb t).1 (show P t (deriv Q t (Y t) + Q t (deriv P t (Q t (Y t)))) = P t 0 by
        rw [hh, map_zero])
      rw [hh0] at hd
      exact hd
    have hZc : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t = Z 0 := by
      intro t ht
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
        (f := Z) (f' := fun _ => (0 : V)) (fun s hs => by
          rw [Set.uIcc_of_le ht.1] at hs
          exact hZ' s ⟨hs.1, hs.2.trans ht.2⟩) intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at h1
      exact sub_eq_zero.mp h1.symm
    have hY0 : Y 0 = c := by simp [hY]
    have hY1 : Y 1 = c := by
      rw [hYU 1 (Set.right_mem_Icc.mpr zero_le_one)]
      change c + Angular.prim w 1 = c
      rw [Angular.prim_one, Angular.integral_eq_zero_of_isOrbitDerivative hw, add_zero]
    have hZ0 : Z 0 = c := by
      have h := hPY 0
      rw [hP0, ContinuousLinearMap.id_apply, hY0] at h
      exact h
    have hZ1 : Z 1 = c := (hZc _ (Set.right_mem_Icc.mpr zero_le_one)).trans hZ0
    have hc0 : c = 0 := by
      apply hn c
      have h := hPY 1
      rw [hZ1, hY1] at h
      exact h
    apply Subtype.ext
    refine Lp.ext ?_
    filter_upwards [hc, Lp.coeFn_zero V 2 orbitMeasure,
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t ht hz hm
    have hm' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hm
    have hv : Z t = 0 := (hZc t hm').trans (hZ0.trans hc0)
    change u.val t = (0 : OrbitL2 V) t
    change u.val t = U t at ht
    rw [ht, hz, ← hYU t hm', ← hPY t, hv, map_zero]
    rfl
  intro u v h
  apply sub_eq_zero.mp
  apply key
  rw [map_sub, h, sub_self]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
