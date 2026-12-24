import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Adjoint.Product

/-!
# Self-adjointness of the first-order orbit operator (Pardon, (C.11.1))

For `A u = C (u' - K u)` with `C` a smooth periodic skew complex structure and the mixed identity
relating `K`, `C` and `C'`, the adjoint graph of `A` is its graph, including the domain.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

open MeasureTheory Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff RealInnerProductSpace Topology

theorem selfAdjointOfCoefficients {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (C K : ℝ → V →L[ℝ] V) (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C 1) (hK : Continuous K)
    (hsq : ∀ t x, C t (C t x) = -x)
    (hsk : ∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫)
    (hmix : ∀ t x y, ⟪K t x, C t y⟫ = -⟪x, deriv C t y + C t (K t y)⟫)
    (hdense : OrbitDomainDense V)
    (A : OrbitOperator V) (hA : ∀ u : ↥(orbitH1 V), A u =
      mulLp C hC.continuous (Angular.der u - mulLp K hK u.val)) :
    OrbitSelfAdjoint A := by
  have hCd : Continuous (deriv C) := hC.continuous_deriv Angular.one_le_smooth
  set B : ℝ → V →L[ℝ] V := fun t => deriv C t + (C t).comp (K t) with hBdef
  have hB : Continuous B := hCd.add (hC.continuous.clm_comp hK)
  set mC := mulLp C hC.continuous with hmC
  set mK := mulLp K hK with hmK
  set mC' := mulLp (deriv C) hCd with hmC'
  set mB := mulLp B hB with hmB
  have skew : ∀ a b : OrbitL2 V, ⟪mC a, b⟫ = -⟪a, mC b⟫ := by
    intro a b
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [coe_mulLp C hC.continuous a, coe_mulLp C hC.continuous b] with t h1 h2
    rw [hmC, h1, h2, hsk]
  have mix : ∀ a b : OrbitL2 V, ⟪mK a, mC b⟫ = -⟪a, mB b⟫ := by
    intro a b
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [coe_mulLp K hK a, coe_mulLp C hC.continuous b, coe_mulLp B hB b]
      with t h1 h2 h3
    rw [hmK, hmC, hmB, h1, h2, h3]
    exact hmix t _ _
  have sq : ∀ a : OrbitL2 V, mC (mC a) = -a := by
    intro a
    refine Lp.ext ?_
    filter_upwards [coe_mulLp C hC.continuous (mC a), coe_mulLp C hC.continuous a,
      Lp.coeFn_neg a] with t h1 h2 h3
    rw [hmC] at h1 ⊢
    rw [h1, h3, Pi.neg_apply, h2, hsq]
  have Bsplit : ∀ a : OrbitL2 V, mB a = mC' a + mC (mK a) := by
    intro a
    refine Lp.ext ?_
    filter_upwards [coe_mulLp B hB a, coe_mulLp (deriv C) hCd a,
      coe_mulLp C hC.continuous (mK a), coe_mulLp K hK a,
      Lp.coeFn_add (mC' a) (mC (mK a))] with t h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, hmB, hmC', hmC, hmK, h1, h2]
    rw [hmK] at h3
    rw [h3, h4]
    rfl
  have pairing : ∀ (u : ↥(orbitH1 V)) (y : OrbitL2 V),
      ⟪A u, y⟫ = -⟪Angular.der u, mC y⟫ - ⟪u.val, mB y⟫ := by
    intro u y
    rw [hA u, skew, inner_sub_left, mix]
    ring
  have prod : ∀ a b : OrbitL2 V, IsOrbitDerivative a b →
      IsOrbitDerivative (mC a) (mC b + mC' a) :=
    weakSkewProduct C hC hp hsk
  refine ⟨hdense, fun y z => ?_⟩
  constructor
  · intro h
    have hw : IsOrbitDerivative (mC y) (z + mB y) := by
      intro φ dφ htest
      have hder : IsOrbitDerivative φ dφ := by
        obtain ⟨f, hf1, hf2, hφ, hdφ⟩ := htest
        have hf : Angular.IsPeriodicTest f := ⟨hf1, hf2⟩
        have e1 : φ = Angular.toL hf.1.continuous :=
          Lp.ext (EventuallyEq.trans hφ (Angular.coe_toL _).symm)
        have e2 : dφ = Angular.toL (Angular.continuous_deriv_test hf) :=
          Lp.ext (EventuallyEq.trans hdφ (Angular.coe_toL _).symm)
        rw [e1, e2]
        exact Angular.isOrbitDerivative_test hf
      let u : ↥(orbitH1 V) := ⟨φ, dφ, hder⟩
      have hu : Angular.der u = dφ :=
        Angular.isOrbitDerivative_unique (Angular.der_spec u) hder
      have h1 : ⟪A u, y⟫ = ⟪φ, z⟫ := h u
      rw [pairing, hu] at h1
      change ⟪z + mB y, φ⟫ = -⟪mC y, dφ⟫
      rw [real_inner_comm, inner_add_right, real_inner_comm dφ]
      change ⟪φ, z⟫ + ⟪φ, mB y⟫ = -⟪dφ, mC y⟫
      have h2 : -⟪dφ, mC y⟫ - ⟪φ, mB y⟫ = ⟪φ, z⟫ := h1
      linarith
    have h2 := prod _ _ hw
    rw [sq] at h2
    have h3 := Angular.isOrbitDerivative_smul (-1) h2
    rw [neg_one_smul, neg_neg] at h3
    have hy : y ∈ orbitH1 V := ⟨_, h3⟩
    refine ⟨hy, ?_⟩
    have hyd : IsOrbitDerivative y (Angular.der ⟨y, hy⟩) := Angular.der_spec ⟨y, hy⟩
    have huniq : z + mB y = mC (Angular.der ⟨y, hy⟩) + mC' y :=
      Angular.isOrbitDerivative_unique hw (prod _ _ hyd)
    rw [Bsplit] at huniq
    rw [hA, _root_.map_sub]
    have hz : z = mC (Angular.der ⟨y, hy⟩) + mC' y - (mC' y + mC (mK y)) :=
      eq_sub_of_add_eq huniq
    rw [hz]
    abel
  · rintro ⟨hy, hz⟩ u
    have hyd : IsOrbitDerivative y (Angular.der ⟨y, hy⟩) := Angular.der_spec ⟨y, hy⟩
    have hw : IsOrbitDerivative (mC y) (z + mB y) := by
      have h1 := prod _ _ hyd
      have h2 : z + mB y = mC (Angular.der ⟨y, hy⟩) + mC' y := by
        rw [← hz, hA, Bsplit, _root_.map_sub]
        show mC (Angular.der ⟨y, hy⟩) - mC (mK y) + (mC' y + mC (mK y)) = _
        abel
      rwa [h2]
    have h3 := Angular.inner_derivative_left (Angular.der_spec u) hw
    change ⟪A u, y⟫ = ⟪u.val, z⟫
    rw [pairing, h3, inner_add_right]
    ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
