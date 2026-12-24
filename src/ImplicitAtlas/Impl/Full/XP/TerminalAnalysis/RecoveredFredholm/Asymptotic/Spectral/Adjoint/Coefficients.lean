import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Symplectic.Basic

/-!
Antisymmetric differential identity for the coefficients of the framed asymptotic operator
(Pardon, C.11.1, p. 188). In the orbit frame the almost complex structure `C` is smooth,
one-periodic, squares to `-1` and is skew for the inner product. With `P` the framed linearized
flow and `K = P' P⁻¹` one has `⟪K x, C y⟫ = -⟪x, C' y + C (K y)⟫`, which is the derivative of
the invariance of the symplectic form under `P`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL (OrbitFrame)
open scoped ContDiff Manifold Topology RealInnerProductSpace

theorem adjointCoefficients {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [TopologicalSpace F] (I : ModelWithCorners ℝ E F) (hI : Set.range I = Set.univ)
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [T2Space M] [SecondCountableTopology M]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ}
    {γ : ℝ → M} (G : OrbitFrame σ J H γ V) (hb : ∀ t, Function.Bijective (G.transport t)) :
    let C : ℝ → V →L[ℝ] V := fun t => (G.frame t).symm.toContinuousLinearMap.comp
      ((J.endo (γ t)).comp (G.frame t).toContinuousLinearMap)
    let P : ℝ → V →L[ℝ] V := G.transport
    let K : ℝ → V →L[ℝ] V := fun t => (deriv P t).comp (P t).inverse
    ContDiff ℝ ∞ C ∧ Function.Periodic C 1 ∧ Continuous K ∧
      (∀ t x, C t (C t x) = -x) ∧
      (∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫) ∧
      (∀ t x y, ⟪K t x, C t y⟫ = -⟪x, deriv C t y + C t (K t y)⟫) := by
  intro C P K
  obtain ⟨hP, hC, hCper, -⟩ := geometryCoefficients I hI G hb
  change ContDiff ℝ ∞ P at hP
  change ContDiff ℝ ∞ C at hC
  change Function.Periodic C 1 at hCper
  have heq : ∀ t, ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = P t := fun t =>
    ⟨(LinearEquiv.ofBijective (P t).toLinearMap (hb t)).toContinuousLinearEquiv, by
      apply ContinuousLinearMap.ext
      intro v
      rfl⟩
  have hPinv : ∀ t x, P t ((P t).inverse x) = x := by
    intro t x
    obtain ⟨e, he⟩ := heq t
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply x
  have hInv : Continuous fun t => (P t).inverse := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨e, he⟩ := heq t
    have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := V) (M₂ := V)) (P t) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact h.continuousAt.comp hP.continuous.continuousAt
  have hK : Continuous K :=
    (hP.continuous_deriv (by exact_mod_cast le_top)).clm_comp hInv
  have hfr : ∀ t x, G.frame t (C t x) = J.endo (γ t) (G.frame t x) := fun t x =>
    (G.frame t).apply_symm_apply _
  have hCC : ∀ t x, C t (C t x) = -x := by
    intro t x
    apply (G.frame t).injective
    rw [hfr, hfr, J.sq, map_neg]
  have hom : ∀ t a b, σ.omega (γ t) (G.frame t a) (G.frame t b) = -⟪a, C t b⟫ := by
    intro t a b
    have h := G.metric t a (C t b)
    rw [hfr, J.sq, map_neg] at h
    rw [h, neg_neg]
  have hskew : ∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫ := by
    intro t x y
    have h1 := hom t y x
    have h2 := hom t x y
    have h3 := σ.skew (γ t) (G.frame t y) (G.frame t x)
    have h4 : ⟪C t x, y⟫ = ⟪y, C t x⟫ := real_inner_comm _ _
    linarith
  have hconst : ∀ v w, (fun t => ⟪P t v, C t (P t w)⟫) =
      fun _ => -(σ.omega (γ 0) (G.frame 0 v) (G.frame 0 w)) := by
    intro v w
    funext t
    have h : σ.omega (γ t) (G.frame t (P t v)) (G.frame t (P t w)) =
        σ.omega (γ 0) (G.frame 0 v) (G.frame 0 w) := transportSymplectic I hI G hb t v w
    rw [hom] at h
    linarith
  refine ⟨hC, hCper, hK, hCC, hskew, ?_⟩
  intro t x y
  have hdP : HasDerivAt P (deriv P t) t :=
    (hP.differentiable (by exact_mod_cast le_top) t).hasDerivAt
  have hdC : HasDerivAt C (deriv C t) t :=
    (hC.differentiable (by exact_mod_cast le_top) t).hasDerivAt
  have h1 := hdP.clm_apply (hasDerivAt_const t ((P t).inverse x))
  have h2 := hdP.clm_apply (hasDerivAt_const t ((P t).inverse y))
  rw [map_zero, add_zero] at h1 h2
  have h4 := h1.inner ℝ (hdC.clm_apply h2)
  rw [hconst ((P t).inverse x) ((P t).inverse y)] at h4
  have h5 := h4.unique (hasDerivAt_const t _)
  rw [hPinv t x, hPinv t y] at h5
  change ⟪x, deriv C t y + C t (K t y)⟫ + ⟪K t x, C t y⟫ = 0 at h5
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
