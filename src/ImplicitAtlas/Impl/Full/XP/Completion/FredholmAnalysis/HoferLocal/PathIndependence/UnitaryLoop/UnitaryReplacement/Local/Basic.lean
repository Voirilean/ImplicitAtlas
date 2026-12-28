import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryBuild
import ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Fiber
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Local smooth unitary parallel transport on a neighborhood of the diagonal

Given a `FloerTarget T` and a `FloerCylinderPath T p q`, we construct a
`FloerLocalUnitaryTransport P` on an open neighborhood `dom` of the diagonal in `ℝ × T.M × T.M`:

1. Embed the compact manifold `T.M` smoothly into `ℝ^N` with a smooth tubular retraction `r`,
   yielding a global smooth real-linear transport `R(m₁, m₂) = dr_{e(m₂)} ∘ de_{m₁}` equal to
   `id` on the diagonal.
2. Complexify via `A_s(m₁, m₂) = (1/2)(R(m₁, m₂) - J_s(m₂) ∘ R(m₁, m₂) ∘ J_s(m₁))`, which is
   `J_s`-complex linear, equals `id` on the diagonal, is smooth in charts, and is constant in `s`
   outside `[-R₀, R₀]`.
3. Define `dom = {(s, m₁, m₂) | IsUnit (A_s(m₁, m₂))}`, an open neighborhood of the diagonal.
4. Apply polar decomposition with respect to the compatible metric `g_s(x)(u, v) = ω_x(u, J_s(x) v)`:
   set `S_s(m₁, m₂) = g_s(m₁)⁻¹ ∘ (A_s^* g_s(m₂))` and `U_s(m₁, m₂) = A_s(m₁, m₂) ∘ invSqrt(S_s(m₁, m₂))`.
   Then `U_s` is invertible, `J_s`-complex linear, `g_s`-isometric (hence `ω`-symplectic), equals
   `id` on the diagonal, is end-constant in `s`, and is `C^∞` in local charts.
-/

noncomputable section

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Metric Real
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex
  (qMap qMap_apply extend continuous_extend integ integ_apply invSqrt aOp
   half_pi_nonneg angle_integral contDiffOn_aOp contDiffOn_invSqrt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
  (jChartCLM contDiffOn_jChartCLM mfderiv_chart_inv)

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Local

private abbrev Ang := ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Angle

/-! ### Part 1: Smooth embedding and tubular retraction -/
section Retraction

variable {E B M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] (I : ModelWithCorners ℝ E B) [TopologicalSpace M] [ChartedSpace B M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]

private theorem exists_smooth_embedding_retraction (hI : range I = univ) :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : EuclideanSpace ℝ (Fin N) → M),
      0 < ε ∧
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧
      (∀ x, r (e x) = x) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I ∞ r (thickening ε (range e)) := by
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := toEuclidean
  let h₀ : B ≃ₜ E :=
    { toFun := I
      invFun := I.symm
      left_inv := I.left_inv
      right_inv := fun y => I.right_inv (by rw [hI]; exact mem_univ y)
      continuous_toFun := I.continuous
      continuous_invFun := I.continuous_symm }
  let h : B ≃ₜ EuclideanSpace ℝ (Fin n) := h₀.trans L.toHomeomorph
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) B :=
    h.toPartialHomeomorph.singletonChartedSpace (by simp)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) B M
  have hext : ∀ x z : M, extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x z = L (extChartAt I x z) :=
    fun _ _ => rfl
  have hsrc : ∀ x : M, (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).source =
      (extChartAt I x).source := by
    intro x
    rw [extChartAt_source, extChartAt_source]
    change ((chartAt B x).trans h.toPartialHomeomorph).source = (chartAt B x).source
    simp [PartialHomeomorph.trans_source]
  have hsymm : ∀ (x : M) w, (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).symm w =
      (extChartAt I x).symm (L.symm w) := fun _ _ => rfl
  have htarget : ∀ (x : M) w, w ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).target →
      L.symm w ∈ (extChartAt I x).target := by
    intro x w hw
    have h1 := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).map_target hw
    have h2 := (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x).right_inv hw
    rw [hsrc] at h1
    have h3 := (extChartAt I x).map_source h1
    rw [hsymm] at h3 h2
    rw [hext] at h2
    have h4 : extChartAt I x ((extChartAt I x).symm (L.symm w)) = L.symm w := by
      apply L.injective
      rw [h2, L.apply_symm_apply]
    rwa [h4] at h3
  haveI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    have hbe : b = h.toPartialHomeomorph := hb
    have hbe' : b' = h.toPartialHomeomorph := hb'
    subst hbe hbe'
    have key := ((contDiffGroupoid ∞ I).compatible ha ha').1
    refine (L.contDiff.comp_contDiffOn (key.comp L.symm.contDiff.contDiffOn ?_)).congr
      fun w _ => rfl
    intro w hw
    refine ⟨?_, by rw [hI]; exact mem_univ _⟩
    have hw1 := hw.1
    simp [PartialHomeomorph.trans_source, PartialHomeomorph.trans_target] at hw1 ⊢
    exact hw1
  have hid1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (id : M → M) := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have k := contDiffOn_ext_coord_change (I := I) (n := ∞) y x
    refine (k.comp L.symm.contDiff.contDiffOn ?_).congr fun w _ => rfl
    rintro w ⟨hw, hw'⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨htarget x w hw, hw'⟩
  have hid2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (id : M → M) := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    have k := contDiffOn_ext_coord_change (I := I) (n := ∞) y x
    refine (L.contDiff.comp_contDiffOn (k.mono ?_)).congr fun w _ => rfl
    rintro w ⟨hw, hw'⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨hw, ?_⟩
    rw [mem_preimage, hsrc] at hw'
    exact hw'
  obtain ⟨N, e, he, hemb, himm⟩ := exists_embedding_euclidean_of_compact
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨ε, r, hε, hre, hr, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.proved
      M n N e he hemb.injective himm
  exact ⟨N, e, ε, r, hε, he.comp hid2, hre, hid1.comp_contMDiffOn hr⟩

end Retraction

/-! ### Part 2: Polar decomposition via `invSqrt` for a metric-symmetric positive operator -/

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- Wrapper equipping `E` with the inner product induced by a symmetric positive-definite `G`. -/
private structure WithMetric (G : E →L[ℝ] E →L[ℝ] ℝ) where
  val : E

private instance (G : E →L[ℝ] E →L[ℝ] ℝ) : AddCommGroup (WithMetric G) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg WithMetric.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg WithMetric.mk (zero_add _)
  add_zero a := by cases a; exact congrArg WithMetric.mk (add_zero _)
  nsmul_zero a := by cases a; exact congrArg WithMetric.mk (zero_smul ℕ _)
  nsmul_succ n a := by cases a; exact congrArg WithMetric.mk (succ_nsmul _ _)
  zsmul_zero' a := by cases a; exact congrArg WithMetric.mk (zero_smul ℤ _)
  zsmul_succ' n a := by cases a; exact congrArg WithMetric.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := by cases a; exact congrArg WithMetric.mk (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel a := by cases a; exact congrArg WithMetric.mk (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congrArg WithMetric.mk (add_comm _ _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg WithMetric.mk (sub_eq_add_neg _ _)

private instance (G : E →L[ℝ] E →L[ℝ] ℝ) : Module ℝ (WithMetric G) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by cases x; exact congrArg WithMetric.mk (one_smul ℝ _)
  mul_smul c d x := by cases x; exact congrArg WithMetric.mk (mul_smul c d _)
  smul_zero c := congrArg WithMetric.mk (smul_zero c)
  smul_add c x y := by cases x; cases y; exact congrArg WithMetric.mk (smul_add c _ _)
  add_smul c d x := by cases x; exact congrArg WithMetric.mk (add_smul c d _)
  zero_smul x := by cases x; exact congrArg WithMetric.mk (zero_smul ℝ _)

private def withMetricEquiv (G : E →L[ℝ] E →L[ℝ] ℝ) : WithMetric G ≃ₗ[ℝ] E where
  toFun := WithMetric.val
  invFun := WithMetric.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem isInvertible_of_pos {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hpos : ∀ u, u ≠ 0 → 0 < G u u) : G.IsInvertible := by
  have hinj : Function.Injective G.toLinearMap := by
    intro u v huv
    have h0 : G (u - v) (u - v) = 0 := by
      have hsub : G (u - v) = 0 := by rw [map_sub, sub_eq_zero]; exact huv
      simp [hsub]
    by_contra hne
    exact (hpos (u - v) (sub_ne_zero.2 hne)).ne' h0
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    have h1 : (E →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ E :=
      { toFun := ContinuousLinearMap.toLinearMap
        invFun := LinearMap.toContinuousLinearMap
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [h1.finrank_eq, Subspace.dual_finrank_eq]
  have hsurj : Function.Surjective G.toLinearMap := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      ((LinearEquiv.ofInjective G.toLinearMap hinj).finrank_eq.symm.trans hfin)
  have hbij : Function.Bijective G.toLinearMap := ⟨hinj, hsurj⟩
  exact ⟨(LinearEquiv.ofBijective G.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

private theorem apply_aOp_of_pos {G W : E →L[ℝ] E →L[ℝ] ℝ}
    (hpos : ∀ u, u ≠ 0 → 0 < G u u) (u v : E) :
    G (aOp G W u) v = W u v := by
  have h : G.IsInvertible := isInvertible_of_pos hpos
  have h1 : G (aOp G W u) = W u := by
    change G (G.inverse (W u)) = W u
    unfold ContinuousLinearMap.inverse
    rw [dif_pos h]
    have hspec : ((Classical.choose h : E ≃L[ℝ] (E →L[ℝ] ℝ)) : E →L[ℝ] (E →L[ℝ] ℝ)) = G :=
      Classical.choose_spec h
    have happ := congrArg (fun f : E →L[ℝ] (E →L[ℝ] ℝ) => f ((Classical.choose h).symm (W u))) hspec
    exact happ.symm.trans ((Classical.choose h).apply_symm_apply (W u))
  exact congrArg (fun f : E →L[ℝ] ℝ => f v) h1

private theorem isUnit_of_injective_endo {T : E →L[ℝ] E} (hinj : Function.Injective T) :
    IsUnit T := by
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv
  refine ⟨⟨T, (e.symm : E →L[ℝ] E), ?_, ?_⟩, rfl⟩
  · ext v; exact e.apply_symm_apply v
  · ext v; exact e.symm_apply_apply v

private theorem isUnit_q_of_metric_pos {G : E →L[ℝ] E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (hGpos : ∀ u, u ≠ 0 → 0 < G u u) (hPpos : ∀ u, u ≠ 0 → 0 < G (P u) u) (θ : ℝ) :
    IsUnit (cos θ ^ 2 • P + sin θ ^ 2 • (1 : E →L[ℝ] E)) := by
  set Q : E →L[ℝ] E := cos θ ^ 2 • P + sin θ ^ 2 • (1 : E →L[ℝ] E)
  refine isUnit_of_injective_endo fun u v huv => ?_
  have hker : Q (u - v) = 0 := by rw [map_sub, sub_eq_zero]; exact huv
  by_contra hne
  have hnz : u - v ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < G (Q (u - v)) (u - v) := by
    have h1 : Q (u - v) = cos θ ^ 2 • P (u - v) + sin θ ^ 2 • (u - v) := rfl
    rw [h1, map_add, ContinuousLinearMap.add_apply, map_smul, ContinuousLinearMap.smul_apply,
      map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases eq_or_ne (sin θ) 0 with hs | hs
    · have hc : cos θ ^ 2 = 1 := by
        have h2 := sin_sq_add_cos_sq θ
        rw [hs] at h2; linarith
      rw [hs, hc]; simpa using hPpos (u - v) hnz
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hPpos _ hnz).le)
        (mul_pos (by positivity) (hGpos _ hnz))
  rw [hker, map_zero, ContinuousLinearMap.zero_apply] at hpos
  exact lt_irrefl _ hpos

private theorem isUnit_qMap_of_metric_pos {G : E →L[ℝ] E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (hGpos : ∀ u, u ≠ 0 → 0 < G u u) (hPpos : ∀ u, u ≠ 0 → 0 < G (P u) u) :
    IsUnit (qMap P) := by
  have hu : ∀ θ : Ang, IsUnit (qMap P θ) := fun θ => isUnit_q_of_metric_pos hGpos hPpos θ
  have hc : Continuous fun θ => Ring.inverse (qMap P θ) := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    obtain ⟨u, hu'⟩ := hu θ
    have h1 : ContinuousAt Ring.inverse (qMap P θ) :=
      hu' ▸ NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (g := Ring.inverse) h1 (qMap P).continuous.continuousAt
  refine ⟨⟨qMap P, ⟨_, hc⟩, ?_, ?_⟩, rfl⟩
  · exact ContinuousMap.ext fun θ => Ring.mul_inverse_cancel _ (hu θ)
  · exact ContinuousMap.ext fun θ => Ring.inverse_mul_cancel _ (hu θ)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem inverse_qMap_apply_of_isUnit {P : E →L[ℝ] E} (hunit : IsUnit (qMap P))
    (θ : Ang) :
    Ring.inverse (qMap P) θ = Ring.inverse (qMap P θ) := by
  have h1 : qMap P * Ring.inverse (qMap P) = 1 := Ring.mul_inverse_cancel _ hunit
  have h2 : Ring.inverse (qMap P) * qMap P = 1 := Ring.inverse_mul_cancel _ hunit
  have h1θ : qMap P θ * Ring.inverse (qMap P) θ = 1 :=
    congrArg (fun g : C(Ang, E →L[ℝ] E) => g θ) h1
  have h2θ : Ring.inverse (qMap P) θ * qMap P θ = 1 :=
    congrArg (fun g : C(Ang, E →L[ℝ] E) => g θ) h2
  have hu : IsUnit (qMap P θ) := ⟨⟨qMap P θ, Ring.inverse (qMap P) θ, h1θ, h2θ⟩, rfl⟩
  calc Ring.inverse (qMap P) θ
      = (Ring.inverse (qMap P θ) * qMap P θ) * Ring.inverse (qMap P) θ := by
        rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (qMap P θ) := by rw [mul_assoc, h1θ, mul_one]

private theorem invSqrt_eigen_of_metric_pos {G : E →L[ℝ] E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (hGpos : ∀ u, u ≠ 0 → 0 < G u u) (hPpos : ∀ u, u ≠ 0 → 0 < G (P u) u)
    {v : E} {μ : ℝ} (hμ : 0 < μ) (hv : P v = μ • v) :
    invSqrt P v = (√μ)⁻¹ • v := by
  have hunit : IsUnit (qMap P) := isUnit_qMap_of_metric_pos hGpos hPpos
  have hE : ∀ t : ℝ, 0 < cos t ^ 2 * μ + sin t ^ 2 := by
    intro t
    rcases eq_or_ne (sin t) 0 with h0 | h0
    · have h1 : cos t ^ 2 = 1 := by
        have h2 := sin_sq_add_cos_sq t
        rw [h0] at h2; linarith
      rw [h0, h1]; simpa using hμ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hμ.le) (by positivity)
  have hpt : ∀ t ∈ uIcc (0 : ℝ) (π / 2),
      extend (Ring.inverse (qMap P)) t v = (cos t ^ 2 * μ + sin t ^ 2)⁻¹ • v := by
    intro t ht
    rw [uIcc_of_le half_pi_nonneg] at ht
    unfold extend
    rw [projIcc_of_mem half_pi_nonneg ht, inverse_qMap_apply_of_isUnit hunit, qMap_apply]
    set Q : E →L[ℝ] E := cos t ^ 2 • P + sin t ^ 2 • (1 : E →L[ℝ] E)
    have hQv : Q v = (cos t ^ 2 * μ + sin t ^ 2) • v := by
      have h1 : Q v = cos t ^ 2 • P v + sin t ^ 2 • v := rfl
      rw [h1, hv, smul_smul, add_smul]
    have h3 : Ring.inverse Q (Q v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v)
        (Ring.inverse_mul_cancel Q (isUnit_q_of_metric_pos hGpos hPpos t))
    rw [hQv, _root_.map_smul] at h3
    exact (eq_inv_smul_iff₀ (hE t).ne').2 h3
  have hint : IntervalIntegrable (extend (Ring.inverse (qMap P)))
      MeasureTheory.volume 0 (π / 2) := (continuous_extend _).intervalIntegrable _ _
  have h5 : integ (Ring.inverse (qMap P)) v = (π / 2 / √μ) • v := by
    rw [integ_apply, ContinuousLinearMap.intervalIntegral_apply hint,
      intervalIntegral.integral_congr hpt, intervalIntegral.integral_smul_const,
      angle_integral hμ]
  unfold invSqrt
  rw [ContinuousLinearMap.smul_apply, h5, smul_smul]
  congr 1
  have h6 : √μ ≠ 0 := (sqrt_pos.2 hμ).ne'
  field_simp

private theorem invSqrt_metric_props {G : E →L[ℝ] E →L[ℝ] ℝ} {P : E →L[ℝ] E}
    (hGsym : ∀ u v, G u v = G v u) (hGpos : ∀ u, u ≠ 0 → 0 < G u u)
    (hPsym : ∀ u v, G (P u) v = G u (P v)) (hPpos : ∀ u, u ≠ 0 → 0 < G (P u) u) :
    (∀ u v, G (P (invSqrt P u)) (invSqrt P v) = G u v) ∧ IsUnit (invSqrt P) := by
  let core : InnerProductSpace.Core ℝ (WithMetric G) :=
    { inner := fun x y => G x.val y.val
      conj_symm := fun x y => by simp [hGsym]
      nonneg_re := fun x => by
        by_cases hx : x.val = 0
        · simp [hx]
        · exact (hGpos x.val hx).le
      definite := fun x hx => by
        cases x with | mk v =>
        congr 1
        by_contra hv
        exact (hGpos v hv).ne' hx
      add_left := fun x y z => by
        change G (x.val + y.val) z.val = G x.val z.val + G y.val z.val
        simp [map_add]
      smul_left := fun x y r => by
        change G (r • x.val) y.val = r * G x.val y.val
        simp [map_smul, smul_eq_mul] }
  letI : NormedAddCommGroup (WithMetric G) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (WithMetric G) := InnerProductSpace.ofCore core
  let τ : WithMetric G ≃ₗ[ℝ] E := withMetricEquiv G
  haveI : FiniteDimensional ℝ (WithMetric G) := Module.Finite.equiv τ.symm
  let T : WithMetric G →ₗ[ℝ] WithMetric G := τ.symm.toLinearMap.comp (P.toLinearMap.comp τ.toLinearMap)
  have hT : T.IsSymmetric := fun x y => hPsym x.val y.val
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ (WithMetric G)) rfl
  let μ := hT.eigenvalues (n := Module.finrank ℝ (WithMetric G)) rfl
  let b' : Basis (Fin (Module.finrank ℝ (WithMetric G))) ℝ E := b.toBasis.map τ
  have hb' : ∀ i, b' i = (b i).val := fun i => by
    change τ (b.toBasis i) = (b i).val
    rw [b.coe_toBasis]; rfl
  have horth : ∀ i j, G (b' i) (b' j) = if i = j then 1 else 0 := fun i j => by
    rw [hb', hb']
    exact orthonormal_iff_ite.1 b.orthonormal i j
  have heig : ∀ i, P (b' i) = μ i • b' i := fun i => by
    have h1 : T (b i) = μ i • b i :=
      hT.apply_eigenvectorBasis (n := Module.finrank ℝ (WithMetric G)) rfl i
    have h2 := congrArg WithMetric.val h1
    rw [hb']; exact h2
  have hμ : ∀ i, 0 < μ i := fun i => by
    have h2 : G (b' i) (b' i) = 1 := by rw [horth, if_pos rfl]
    have h1 : G (P (b' i)) (b' i) = μ i := by
      rw [heig, map_smul, ContinuousLinearMap.smul_apply, h2, smul_eq_mul, mul_one]
    rw [← h1]
    refine hPpos _ fun h0 => ?_
    simp [h0] at h2
  have hRb : ∀ i, invSqrt P (b' i) = (√(μ i))⁻¹ • b' i := fun i =>
    invSqrt_eigen_of_metric_pos hGpos hPpos (hμ i) (heig i)
  have hmet : ∀ u v, G (P (invSqrt P u)) (invSqrt P v) = G u v := by
    intro u v
    conv_lhs => rw [← b'.sum_repr u, ← b'.sum_repr v]
    conv_rhs => rw [← b'.sum_repr u, ← b'.sum_repr v]
    simp only [map_sum, _root_.map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg ((b'.repr v) i * ·)
      (Finset.sum_congr rfl fun j _ => ?_)
    simp only [hRb, map_smul, heig, ContinuousLinearMap.smul_apply, smul_eq_mul, horth]
    split_ifs with hji
    · subst hji
      have hs : √(μ j) ≠ 0 := (sqrt_pos.2 (hμ j)).ne'
      have hsq : (√(μ j))⁻¹ * μ j * (√(μ j))⁻¹ = 1 := by
        calc (√(μ j))⁻¹ * μ j * (√(μ j))⁻¹
            = (√(μ j))⁻¹ * (√(μ j) * √(μ j)) * (√(μ j))⁻¹ := by rw [mul_self_sqrt (hμ j).le]
          _ = 1 := by field_simp
      have hsq2 : (√(μ j))⁻¹ ^ 2 * μ j = 1 := by
        rw [sq]; linear_combination hsq
      linear_combination (b'.repr u) j * hsq2
    · ring
  have hinj : Function.Injective (invSqrt P) := by
    intro u v huv
    have h0 : invSqrt P (u - v) = 0 := by rw [map_sub, sub_eq_zero]; exact huv
    have hG0 : G (u - v) (u - v) = 0 := by
      rw [← hmet (u - v) (u - v), h0]
      simp
    by_contra hne
    exact (hGpos (u - v) (sub_ne_zero.2 hne)).ne' hG0
  exact ⟨hmet, isUnit_of_injective_endo hinj⟩

private theorem invSqrt_one : invSqrt (1 : E →L[ℝ] E) = 1 := by
  have hq : qMap (1 : E →L[ℝ] E) = 1 := by
    ext θ v
    simp only [qMap_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousMap.one_apply]
    rw [← add_smul, cos_sq_add_sin_sq, one_smul]
  have hint : integ (1 : C(Ang, E →L[ℝ] E)) = (π / 2) • (1 : E →L[ℝ] E) := by
    rw [integ_apply]
    have hext : extend (1 : C(Ang, E →L[ℝ] E)) = fun _ => (1 : E →L[ℝ] E) := rfl
    rw [hext, intervalIntegral.integral_const, sub_zero]
  unfold invSqrt
  rw [hq, Ring.inverse_one, hint, smul_smul]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [show (2 / π) * (π / 2) = 1 by field_simp, one_smul]

set_option synthInstance.maxHeartbeats 80000 in
private theorem invSqrt_conj {P D Dinv : E →L[ℝ] E} (hunit : IsUnit (qMap P))
    (hDD : D.comp Dinv = 1) (hDinvD : Dinv.comp D = 1) :
    invSqrt (Dinv.comp (P.comp D)) = Dinv.comp ((invSqrt P).comp D) := by
  set P' := Dinv.comp (P.comp D)
  have hq' : ∀ θ : Ang, qMap P' θ = Dinv.comp ((qMap P θ).comp D) := fun θ => by
    ext v
    simp only [P', qMap_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, map_add, map_smul]
    congr 2
    exact (congrArg (fun T : E →L[ℝ] E => T v) hDinvD).symm
  have hunit' : IsUnit (qMap P') := by
    have hinv_cont : Continuous fun θ : Ang =>
        Dinv.comp ((Ring.inverse (qMap P) θ).comp D) := by
      have hcomp1 : Continuous fun f : E →L[ℝ] E => Dinv.comp (f.comp D) :=
        ((ContinuousLinearMap.compL ℝ E E E Dinv).continuous).comp
          (((ContinuousLinearMap.compL ℝ E E E).flip D).continuous)
      exact hcomp1.comp (Ring.inverse (qMap P)).continuous
    refine ⟨⟨qMap P', ⟨_, hinv_cont⟩, ?_, ?_⟩, rfl⟩
    · ext θ v
      have h1 : qMap P θ * Ring.inverse (qMap P) θ = 1 :=
        congrArg (fun g : C(Ang, E →L[ℝ] E) => g θ) (Ring.mul_inverse_cancel _ hunit)
      change (qMap P' θ) (Dinv ((Ring.inverse (qMap P) θ) (D v))) = v
      rw [hq']
      change Dinv ((qMap P θ) (D (Dinv ((Ring.inverse (qMap P) θ) (D v))))) = v
      rw [show D (Dinv ((Ring.inverse (qMap P) θ) (D v))) = (Ring.inverse (qMap P) θ) (D v) from
        congrArg (fun T : E →L[ℝ] E => T _) hDD]
      rw [show (qMap P θ) ((Ring.inverse (qMap P) θ) (D v)) = D v from
        congrArg (fun T : E →L[ℝ] E => T (D v)) h1]
      exact congrArg (fun T : E →L[ℝ] E => T v) hDinvD
    · ext θ v
      have h1 : Ring.inverse (qMap P) θ * qMap P θ = 1 :=
        congrArg (fun g : C(Ang, E →L[ℝ] E) => g θ) (Ring.inverse_mul_cancel _ hunit)
      change Dinv ((Ring.inverse (qMap P) θ) (D ((qMap P' θ) v))) = v
      rw [hq']
      change Dinv ((Ring.inverse (qMap P) θ) (D (Dinv ((qMap P θ) (D v))))) = v
      rw [show D (Dinv ((qMap P θ) (D v))) = (qMap P θ) (D v) from
        congrArg (fun T : E →L[ℝ] E => T _) hDD]
      rw [show (Ring.inverse (qMap P) θ) ((qMap P θ) (D v)) = D v from
        congrArg (fun T : E →L[ℝ] E => T (D v)) h1]
      exact congrArg (fun T : E →L[ℝ] E => T v) hDinvD
  have hinv_eq : ∀ θ : Ang,
      Ring.inverse (qMap P') θ = Dinv.comp ((Ring.inverse (qMap P) θ).comp D) := by
    intro θ
    have h1 : qMap P' θ * Ring.inverse (qMap P') θ = 1 :=
      congrArg (fun g : C(Ang, E →L[ℝ] E) => g θ) (Ring.mul_inverse_cancel _ hunit')
    have h2 : Ring.inverse (qMap P) θ * qMap P θ = 1 :=
      congrArg (fun g : C(Ang, E →L[ℝ] E) => g θ) (Ring.inverse_mul_cancel _ hunit)
    ext v
    have h3 : (Dinv.comp ((Ring.inverse (qMap P) θ).comp D)) ((qMap P' θ) (Ring.inverse (qMap P') θ v)) =
        (Dinv.comp ((Ring.inverse (qMap P) θ).comp D)) v :=
      congrArg (fun w => (Dinv.comp ((Ring.inverse (qMap P) θ).comp D)) w)
        (congrArg (fun T : E →L[ℝ] E => T v) h1)
    rw [← h3, hq']
    change Ring.inverse (qMap P') θ v =
      Dinv ((Ring.inverse (qMap P) θ) (D (Dinv ((qMap P θ) (D (Ring.inverse (qMap P') θ v))))))
    rw [show D (Dinv ((qMap P θ) (D (Ring.inverse (qMap P') θ v)))) =
      (qMap P θ) (D (Ring.inverse (qMap P') θ v)) from congrArg (fun T : E →L[ℝ] E => T _) hDD]
    rw [show (Ring.inverse (qMap P) θ) ((qMap P θ) (D (Ring.inverse (qMap P') θ v))) =
      D (Ring.inverse (qMap P') θ v) from congrArg (fun T : E →L[ℝ] E => T _) h2]
    exact (congrArg (fun T : E →L[ℝ] E => T _) hDinvD).symm
  ext v
  unfold invSqrt
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  congr 1
  have hint : IntervalIntegrable (extend (Ring.inverse (qMap P)))
      MeasureTheory.volume 0 (π / 2) := (continuous_extend _).intervalIntegrable _ _
  have hint' : IntervalIntegrable (extend (Ring.inverse (qMap P')))
      MeasureTheory.volume 0 (π / 2) := (continuous_extend _).intervalIntegrable _ _
  rw [integ_apply, integ_apply,
    ContinuousLinearMap.intervalIntegral_apply hint',
    ContinuousLinearMap.intervalIntegral_apply hint,
    ← ContinuousLinearMap.intervalIntegral_comp_comm Dinv
      (((continuous_extend (Ring.inverse (qMap P))).clm_apply continuous_const).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold extend
  rw [hinv_eq]
  rfl

private theorem invSqrt_comm_J {P J : E →L[ℝ] E} (hunit : IsUnit (qMap P))
    (hJsq : J.comp J = -1) (hcomm : P.comp J = J.comp P) :
    (invSqrt P).comp J = J.comp (invSqrt P) := by
  have h1 : (-J).comp J = 1 := by
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.one_apply]
    have := congrArg (fun T : E →L[ℝ] E => T v) hJsq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.one_apply] at this
    rw [this, neg_neg]
  have h2 : J.comp (-J) = 1 := by
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.one_apply, map_neg]
    have := congrArg (fun T : E →L[ℝ] E => T v) hJsq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.one_apply] at this
    rw [this, neg_neg]
  have hconjP : (-J).comp (P.comp J) = P := by
    rw [hcomm, ← ContinuousLinearMap.comp_assoc, h1]
    exact ContinuousLinearMap.id_comp P
  have h := invSqrt_conj hunit h2 h1
  rw [hconjP] at h
  calc (invSqrt P).comp J
      = (J.comp (-J)).comp ((invSqrt P).comp J) := by
        rw [h2]; exact (ContinuousLinearMap.id_comp _).symm
    _ = J.comp ((-J).comp ((invSqrt P).comp J)) := by rw [ContinuousLinearMap.comp_assoc]
    _ = J.comp (invSqrt P) := by rw [← h]

end Polar

/-! ### Part 3: Construction on a `FloerTarget` along a `FloerCylinderPath` -/

section Main

variable (T : FloerTarget) {p q : FloerEnd T} (P : FloerCylinderPath T p q)

/-- Convert a bilinear form on `T.E` to a continuous bilinear map (finite-dimensional). -/
private def bilinToCLM (B : LinearMap.BilinForm ℝ T.E) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  letI := T.σ.finite
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (B u).toContinuousLinearMap
      map_add' := fun u v => by ext w; simp [map_add]
      map_smul' := fun c u => by ext w; simp [map_smul] }

/-- Symplectic form `T.σ.omega` in the extended chart at `x₀`. -/
private def omegaChartCLM (x₀ : T.M) (y : T.E) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  let φ := extChartAt T.I x₀
  let Dψ : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I φ.symm y
  (bilinToCLM T (T.σ.omega (φ.symm y))).bilinearComp Dψ Dψ

private theorem contDiffOn_omegaChartCLM (x₀ : T.M) :
    ContDiffOn ℝ ∞ (omegaChartCLM T x₀) (extChartAt T.I x₀).target := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  have hUo : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  refine contDiffOn_clm_apply.2 fun a => contDiffOn_clm_apply.2 fun b => ?_
  refine (T.σ.smooth x₀ a b).congr fun y hy => ?_
  change T.σ.omega ((extChartAt T.I x₀).symm y)
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm y a)
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm y b) =
    T.σ.omega ((extChartAt T.I x₀).symm y)
      (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀).target y a)
      (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀).target y b)
  rw [mfderivWithin_of_isOpen hUo hy]

private theorem contDiffOn_bilinearComp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : Set D} {B : D → T.E →L[ℝ] T.E →L[ℝ] ℝ} {L R : D → T.E →L[ℝ] T.E}
    (hB : ContDiffOn ℝ ∞ B U) (hL : ContDiffOn ℝ ∞ L U) (hR : ContDiffOn ℝ ∞ R U) :
    ContDiffOn ℝ ∞ (fun y => (B y).bilinearComp (L y) (R y)) U := by
  haveI := T.σ.finite
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
  exact (hB.clm_apply (hL.clm_apply contDiffOn_const)).clm_apply (hR.clm_apply contDiffOn_const)

private theorem toCoords_comp_fromCoords (a : T.M) {m : T.M}
    (hm : m ∈ (extChartAt T.I a).source) :
    (T.toCoords a m).comp (T.fromCoords a m) = 1 := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  have hT : IsOpen (extChartAt T.I a).target := isOpen_extChartAt_target a
  have hS : IsOpen (extChartAt T.I a).source := isOpen_extChartAt_source a
  have hf : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm (extChartAt T.I a m) :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) a).contMDiffAt
      (hT.mem_nhds ((extChartAt T.I a).map_source hm))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hg : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I a)
      ((extChartAt T.I a).symm (extChartAt T.I a m)) := by
    rw [(extChartAt T.I a).left_inv hm]
    exact ((contMDiffOn_extChartAt (I := T.I) (x := a) (n := ∞)).contMDiffAt
      ((chartAt T.B a).open_source.mem_nhds (by rwa [extChartAt_source] at hm))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have h := mfderiv_comp (extChartAt T.I a m) hg hf
  have he : ((extChartAt T.I a) ∘ (extChartAt T.I a).symm) =ᶠ[𝓝 (extChartAt T.I a m)] id :=
    eventually_of_mem (hT.mem_nhds ((extChartAt T.I a).map_source hm))
      (fun y hy => (extChartAt T.I a).right_inv hy)
  rw [he.mfderiv_eq, mfderiv_id, (extChartAt T.I a).left_inv hm] at h
  exact h.symm

private theorem fromCoords_comp_toCoords (a : T.M) {m : T.M}
    (hm : m ∈ (extChartAt T.I a).source) :
    (T.fromCoords a m).comp (T.toCoords a m) = 1 := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  ext v
  exact mfderiv_chart_inv a hm v

/-- Compatible Riemannian metric `g_s(x)(u, v) = ω_x(u, J_s(x) v)` as a continuous bilinear map. -/
private def compatMetric (s : ℝ) (x : T.M) : T.E →L[ℝ] T.E →L[ℝ] ℝ :=
  (bilinToCLM T (T.σ.omega x)).bilinearComp (ContinuousLinearMap.id ℝ T.E) ((P.J s).endo x)

private theorem compatMetric_apply (s : ℝ) (x : T.M) (u v : T.E) :
    compatMetric T P s x u v = T.σ.omega x u ((P.J s).endo x v) := rfl

private theorem compatMetric_symm (s : ℝ) (x : T.M) (u v : T.E) :
    compatMetric T P s x u v = compatMetric T P s x v u := by
  simp only [compatMetric_apply]
  have hcomp := (P.compatible s).2 x u ((P.J s).endo x v)
  rw [(P.J s).sq x v, map_neg] at hcomp
  rw [← hcomp, T.σ.skew x ((P.J s).endo x u) v, neg_neg]

private theorem compatMetric_pos (s : ℝ) (x : T.M) (u : T.E) (hu : u ≠ 0) :
    0 < compatMetric T P s x u u :=
  (P.compatible s).1 x u hu

private theorem compatMetric_J_left (s : ℝ) (x : T.M) (u v : T.E) :
    compatMetric T P s x ((P.J s).endo x u) v = T.σ.omega x u v :=
  (P.compatible s).2 x u v

private theorem compatMetric_J_inv (s : ℝ) (x : T.M) (u v : T.E) :
    compatMetric T P s x ((P.J s).endo x u) ((P.J s).endo x v) = compatMetric T P s x u v := by
  simp only [compatMetric_apply]
  exact (P.compatible s).2 x u ((P.J s).endo x v)

end Main

set_option maxHeartbeats 800000 in
/-- Existence of a local smooth `J_r`-complex linear symplectic parallel transport on an open
neighborhood of the diagonal in `ℝ × T.M × T.M`. -/
theorem proved : FloerLocalUnitaryTransportExists := by
  intro T p q P
  letI := T.σ.manifold
  haveI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  haveI : Nonempty T.M := ⟨p.loop 0⟩
  -- Step 1: Smooth embedding and tubular retraction
  obtain ⟨N, e, ε, r, hε, he, hre, hr⟩ :=
    exists_smooth_embedding_retraction (M := T.M) T.I T.boundaryless
  have hthick : IsOpen (thickening ε (range e)) := isOpen_thickening
  have he_mem : ∀ x : T.M, e x ∈ thickening ε (range e) := fun x =>
    self_subset_thickening hε (range e) (mem_range_self x)
  -- Step 2: Global smooth real transport `R`
  let R : T.M → T.M → (T.E →L[ℝ] T.E) := fun m₁ m₂ =>
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) T.I r (e m₂)).comp
      (mfderiv T.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e m₁)
  have hR_diag : ∀ m : T.M, R m m = ContinuousLinearMap.id ℝ T.E := by
    intro m
    have hd_e : MDifferentiableAt T.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e m :=
      he.mdifferentiable (by exact_mod_cast le_top) m
    have hd_r : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) T.I r (e m) :=
      (hr.contMDiffAt (hthick.mem_nhds (he_mem m))).mdifferentiableAt (by exact_mod_cast le_top)
    have hcomp := mfderiv_comp m hd_r hd_e
    have hid : r ∘ e = id := funext hre
    rw [hid, mfderiv_id] at hcomp
    exact hcomp.symm
  have hR_smooth : ∀ a b : T.M, ContDiffOn ℝ ∞
      (fun z : T.E × T.E =>
        let m₁ := (extChartAt T.I a).symm z.1
        let m₂ := (extChartAt T.I b).symm z.2
        (T.toCoords b m₂).comp ((R m₁ m₂).comp (T.fromCoords a m₁)))
      ((extChartAt T.I a).target ×ˢ (extChartAt T.I b).target) := by
    intro a b
    have hTa : IsOpen (extChartAt T.I a).target := isOpen_extChartAt_target a
    have hTb : IsOpen (extChartAt T.I b).target := isOpen_extChartAt_target b
    have hea : ContDiffOn ℝ ∞ (e ∘ (extChartAt T.I a).symm) (extChartAt T.I a).target :=
      (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) a)).contDiffOn
    have hdea : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ (extChartAt T.I a).symm)) (extChartAt T.I a).target :=
      (hea.fderivWithin hTa.uniqueDiffOn (by exact_mod_cast le_top)).congr fun y hy =>
        (fderivWithin_of_isOpen hTa hy).symm
    have hrb_open : IsOpen (thickening ε (range e) ∩ r ⁻¹' (extChartAt T.I b).source) :=
      hr.continuousOn.isOpen_inter_preimage hthick (isOpen_extChartAt_source b)
    have hrb : ContDiffOn ℝ ∞ ((extChartAt T.I b) ∘ r)
        (thickening ε (range e) ∩ r ⁻¹' (extChartAt T.I b).source) := by
      have hch : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I b) (extChartAt T.I b).source := by
        rw [extChartAt_source]; exact contMDiffOn_extChartAt
      exact (hch.comp (hr.mono inter_subset_left) fun _ hx => hx.2).contDiffOn
    have hdrb : ContDiffOn ℝ ∞ (fderiv ℝ ((extChartAt T.I b) ∘ r))
        (thickening ε (range e) ∩ r ⁻¹' (extChartAt T.I b).source) :=
      (hrb.fderivWithin hrb_open.uniqueDiffOn (by exact_mod_cast le_top)).congr fun y hy =>
        (fderivWithin_of_isOpen hrb_open hy).symm
    have heb : ContDiffOn ℝ ∞ (e ∘ (extChartAt T.I b).symm) (extChartAt T.I b).target :=
      (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) b)).contDiffOn
    have heb_maps : MapsTo (e ∘ (extChartAt T.I b).symm) (extChartAt T.I b).target
        (thickening ε (range e) ∩ r ⁻¹' (extChartAt T.I b).source) := by
      intro y₂ hy₂
      refine ⟨he_mem _, ?_⟩
      change r (e ((extChartAt T.I b).symm y₂)) ∈ (extChartAt T.I b).source
      rw [hre]
      exact (extChartAt T.I b).map_target hy₂
    have hdrb_comp : ContDiffOn ℝ ∞
        (fun y₂ => fderiv ℝ ((extChartAt T.I b) ∘ r) (e ((extChartAt T.I b).symm y₂)))
        (extChartAt T.I b).target :=
      hdrb.comp heb heb_maps
    have hcomb : ContDiffOn ℝ ∞
        (fun z : T.E × T.E =>
          (fderiv ℝ ((extChartAt T.I b) ∘ r) (e ((extChartAt T.I b).symm z.2))).comp
            (fderiv ℝ (e ∘ (extChartAt T.I a).symm) z.1))
        ((extChartAt T.I a).target ×ˢ (extChartAt T.I b).target) := by
      exact (hdrb_comp.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).clm_comp
        (hdea.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
    refine hcomb.congr fun z hz => ?_
    have hd_symm : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm z.1 :=
      ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) a).contMDiffAt
        (hTa.mem_nhds hz.1)).mdifferentiableAt (by exact_mod_cast le_top)
    have hd_e : MDifferentiableAt T.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e
        ((extChartAt T.I a).symm z.1) :=
      he.mdifferentiable (by exact_mod_cast le_top) _
    have h1 : (mfderiv T.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e ((extChartAt T.I a).symm z.1)).comp
        (T.fromCoords a ((extChartAt T.I a).symm z.1)) =
        fderiv ℝ (e ∘ (extChartAt T.I a).symm) z.1 := by
      unfold FloerTarget.fromCoords
      rw [(extChartAt T.I a).right_inv hz.1, ← mfderiv_comp z.1 hd_e hd_symm, mfderiv_eq_fderiv]
    have hd_r : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) T.I r
        (e ((extChartAt T.I b).symm z.2)) :=
      (hr.contMDiffAt (hthick.mem_nhds (he_mem _))).mdifferentiableAt (by exact_mod_cast le_top)
    have hxb : (extChartAt T.I b).symm z.2 ∈ (extChartAt T.I b).source :=
      (extChartAt T.I b).map_target hz.2
    have hd_b : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I b)
        (r (e ((extChartAt T.I b).symm z.2))) := by
      rw [hre]
      exact ((contMDiffOn_extChartAt (I := T.I) (x := b) (n := ∞)).contMDiffAt
        ((chartAt T.B b).open_source.mem_nhds (by rwa [extChartAt_source] at hxb))).mdifferentiableAt
        (by exact_mod_cast le_top)
    have h2 : (T.toCoords b ((extChartAt T.I b).symm z.2)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) T.I r (e ((extChartAt T.I b).symm z.2))) =
        fderiv ℝ ((extChartAt T.I b) ∘ r) (e ((extChartAt T.I b).symm z.2)) := by
      unfold FloerTarget.toCoords
      have h := mfderiv_comp (e ((extChartAt T.I b).symm z.2)) hd_b hd_r
      rw [hre] at h
      rw [← h, mfderiv_eq_fderiv]
    simp only [R, ContinuousLinearMap.comp_assoc, h1]
    rw [← ContinuousLinearMap.comp_assoc, h2]
  -- Step 3: Complexified transport `A`
  have hfc : ∀ (c : T.M) {m : T.M}, m ∈ (extChartAt T.I c).source → ∀ w : T.E,
      T.fromCoords c m (T.toCoords c m w) = w := fun c _ hm w =>
    congrArg (fun L : T.E →L[ℝ] T.E => L w) (fromCoords_comp_toCoords T c hm)
  let Jm : ℝ → T.M → (T.E →L[ℝ] T.E) := fun s m => (P.J s).endo m
  let A : ℝ → T.M → T.M → (T.E →L[ℝ] T.E) := fun s m₁ m₂ =>
    (1 / 2 : ℝ) • (R m₁ m₂ - (Jm s m₂).comp ((R m₁ m₂).comp (Jm s m₁)))
  have hA_diag : ∀ s m, A s m m = ContinuousLinearMap.id ℝ T.E := by
    intro s m
    ext v
    have hsq : Jm s m (Jm s m v) = -v := (P.J s).sq m v
    simp only [A, hR_diag, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hsq, sub_neg_eq_add]
    rw [← two_smul ℝ v, smul_smul]; norm_num
  have hA_complex : ∀ s m₁ m₂ (v : T.E),
      A s m₁ m₂ (Jm s m₁ v) = Jm s m₂ (A s m₁ m₂ v) := by
    intro s m₁ m₂ v
    have hsq1 : Jm s m₁ (Jm s m₁ v) = -v := (P.J s).sq m₁ v
    have hsq2 : ∀ w : T.E, Jm s m₂ (Jm s m₂ w) = -w := fun w => (P.J s).sq m₂ w
    simp only [A, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub, hsq1, hsq2, map_neg, sub_neg_eq_add]
    congr 1
    abel
  have hA_smooth : ∀ a b : T.M, ContDiffOn ℝ ∞
      (fun z : ℝ × T.E × T.E =>
        let m₁ := (extChartAt T.I a).symm z.2.1
        let m₂ := (extChartAt T.I b).symm z.2.2
        (T.toCoords b m₂).comp ((A z.1 m₁ m₂).comp (T.fromCoords a m₁)))
      (univ ×ˢ ((extChartAt T.I a).target ×ˢ (extChartAt T.I b).target)) := by
    intro a b
    have hJa := contDiffOn_jChartCLM P.J P.smoothJ a
    have hJb := contDiffOn_jChartCLM P.J P.smoothJ b
    have hR' : ContDiffOn ℝ ∞
        (fun z : ℝ × T.E × T.E =>
          let m₁ := (extChartAt T.I a).symm z.2.1
          let m₂ := (extChartAt T.I b).symm z.2.2
          (T.toCoords b m₂).comp ((R m₁ m₂).comp (T.fromCoords a m₁)))
        (univ ×ˢ ((extChartAt T.I a).target ×ˢ (extChartAt T.I b).target)) :=
      (hR_smooth a b).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
    have hJa' : ContDiffOn ℝ ∞ (fun z : ℝ × T.E × T.E => jChartCLM P.J a z.1 z.2.1)
        (univ ×ˢ ((extChartAt T.I a).target ×ˢ (extChartAt T.I b).target)) :=
      hJa.comp (contDiff_fst.prod (contDiff_fst.comp contDiff_snd)).contDiffOn
        (fun _ hz => ⟨mem_univ _, hz.2.1⟩)
    have hJb' : ContDiffOn ℝ ∞ (fun z : ℝ × T.E × T.E => jChartCLM P.J b z.1 z.2.2)
        (univ ×ˢ ((extChartAt T.I a).target ×ˢ (extChartAt T.I b).target)) :=
      hJb.comp (contDiff_fst.prod (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun _ hz => ⟨mem_univ _, hz.2.2⟩)
    refine ((hR'.sub (hJb'.clm_comp (hR'.clm_comp hJa'))).const_smul (1 / 2 : ℝ)).congr
      fun z hz => ?_
    set m₁ := (extChartAt T.I a).symm z.2.1
    set m₂ := (extChartAt T.I b).symm z.2.2
    have hm₁ : m₁ ∈ (extChartAt T.I a).source := (extChartAt T.I a).map_target hz.2.1
    have hm₂ : m₂ ∈ (extChartAt T.I b).source := (extChartAt T.I b).map_target hz.2.2
    ext v
    simp only [A, jChartCLM, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub]
    congr 2
    have hfrom₁ : T.fromCoords a m₁ = mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm z.2.1 := by
      unfold FloerTarget.fromCoords; rw [(extChartAt T.I a).right_inv hz.2.1]
    have hfrom₂ : T.fromCoords b m₂ = mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm z.2.2 := by
      unfold FloerTarget.fromCoords; rw [(extChartAt T.I b).right_inv hz.2.2]
    change T.toCoords b m₂ ((P.J z.1).endo m₂ (R m₁ m₂ ((P.J z.1).endo m₁ (T.fromCoords a m₁ v)))) =
      T.toCoords b m₂ ((P.J z.1).endo m₂ (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm z.2.2
        (T.toCoords b m₂ (R m₁ m₂ (T.fromCoords a m₁ (T.toCoords a m₁
          ((P.J z.1).endo m₁ (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm z.2.1 v))))))))
    rw [← hfrom₁, ← hfrom₂]
    erw [hfc a hm₁, hfc b hm₂]
    rfl
  -- Step 4: Open neighborhood `dom` of the diagonal
  let dom : Set (ℝ × T.M × T.M) := {z | IsUnit (A z.1 z.2.1 z.2.2)}
  have hdiag_mem : ∀ s m, (s, m, m) ∈ dom := by
    intro s m
    change IsUnit (A s m m)
    rw [hA_diag s m]
    exact isUnit_one
  have hisOpen_dom : IsOpen dom := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨s₀, m₁₀, m₂₀⟩ hmem
    have hcont := (hA_smooth m₁₀ m₂₀).continuousOn
    let ψ : ℝ × T.M × T.M → ℝ × T.E × T.E :=
      fun z => (z.1, extChartAt T.I m₁₀ z.2.1, extChartAt T.I m₂₀ z.2.2)
    let U₀ : Set (ℝ × T.M × T.M) :=
      univ ×ˢ ((extChartAt T.I m₁₀).source ×ˢ (extChartAt T.I m₂₀).source)
    have hU₀_open : IsOpen U₀ :=
      isOpen_univ.prod ((isOpen_extChartAt_source m₁₀).prod (isOpen_extChartAt_source m₂₀))
    have hmem_U₀ : (s₀, m₁₀, m₂₀) ∈ U₀ :=
      ⟨mem_univ _, mem_extChartAt_source m₁₀, mem_extChartAt_source m₂₀⟩
    let Φ : ℝ × T.E × T.E → (T.E →L[ℝ] T.E) := fun z =>
      let m₁ := (extChartAt T.I m₁₀).symm z.2.1
      let m₂ := (extChartAt T.I m₂₀).symm z.2.2
      (T.toCoords m₂₀ m₂).comp ((A z.1 m₁ m₂).comp (T.fromCoords m₁₀ m₁))
    have hψ_cont : ContinuousOn ψ U₀ :=
      continuous_fst.continuousOn.prod
        (((continuousOn_extChartAt m₁₀).comp (continuous_fst.comp continuous_snd).continuousOn
          (fun _ hz => hz.2.1)).prod
          ((continuousOn_extChartAt m₂₀).comp (continuous_snd.comp continuous_snd).continuousOn
            (fun _ hz => hz.2.2)))
    have hψ_maps : MapsTo ψ U₀
        (univ ×ˢ ((extChartAt T.I m₁₀).target ×ˢ (extChartAt T.I m₂₀).target)) := fun z hz =>
      ⟨mem_univ _, (extChartAt T.I m₁₀).map_source hz.2.1, (extChartAt T.I m₂₀).map_source hz.2.2⟩
    have hΦψ_cont : ContinuousOn (Φ ∘ ψ) U₀ := hcont.comp hψ_cont hψ_maps
    have hunit_iff : ∀ z ∈ U₀, IsUnit ((Φ ∘ ψ) z) ↔ z ∈ dom := by
      intro z hz
      have hl₁ : (extChartAt T.I m₁₀).symm (extChartAt T.I m₁₀ z.2.1) = z.2.1 :=
        (extChartAt T.I m₁₀).left_inv hz.2.1
      have hl₂ : (extChartAt T.I m₂₀).symm (extChartAt T.I m₂₀ z.2.2) = z.2.2 :=
        (extChartAt T.I m₂₀).left_inv hz.2.2
      have hΦz : (Φ ∘ ψ) z =
          (T.toCoords m₂₀ z.2.2).comp ((A z.1 z.2.1 z.2.2).comp (T.fromCoords m₁₀ z.2.1)) := by
        simp only [Function.comp_apply, Φ, ψ, hl₁, hl₂]
      rw [hΦz]
      have hu₁ : IsUnit (T.fromCoords m₁₀ z.2.1) :=
        ⟨⟨T.fromCoords m₁₀ z.2.1, T.toCoords m₁₀ z.2.1,
          fromCoords_comp_toCoords T m₁₀ hz.2.1, toCoords_comp_fromCoords T m₁₀ hz.2.1⟩, rfl⟩
      have hu₂ : IsUnit (T.toCoords m₂₀ z.2.2) :=
        ⟨⟨T.toCoords m₂₀ z.2.2, T.fromCoords m₂₀ z.2.2,
          toCoords_comp_fromCoords T m₂₀ hz.2.2, fromCoords_comp_toCoords T m₂₀ hz.2.2⟩, rfl⟩
      change IsUnit ((T.toCoords m₂₀ z.2.2) * (A z.1 z.2.1 z.2.2 * T.fromCoords m₁₀ z.2.1)) ↔
        IsUnit (A z.1 z.2.1 z.2.2)
      constructor
      · intro h
        obtain ⟨u₂, hu₂⟩ := hu₂
        obtain ⟨u₁, hu₁⟩ := hu₁
        obtain ⟨w, hw⟩ := h
        refine ⟨u₂⁻¹ * w * u₁⁻¹, ?_⟩
        change u₂.inv * w.val * u₁.inv = A z.1 z.2.1 z.2.2
        rw [hw, ← hu₂, ← hu₁, ← mul_assoc, u₂.inv_val, one_mul, mul_assoc, u₁.val_inv, mul_one]
      · intro h
        exact hu₂.mul (h.mul hu₁)
    have hopen_set : IsOpen (U₀ ∩ (Φ ∘ ψ) ⁻¹' {L : T.E →L[ℝ] T.E | IsUnit L}) :=
      hΦψ_cont.isOpen_inter_preimage hU₀_open Units.isOpen
    refine Filter.mem_of_superset (hopen_set.mem_nhds ⟨hmem_U₀, (hunit_iff _ hmem_U₀).2 hmem⟩) ?_
    intro z hz
    exact (hunit_iff z hz.1).1 hz.2
  -- Step 5: Polar decomposition `S` and `U = A ∘ invSqrt S`
  let S : ℝ → T.M → T.M → (T.E →L[ℝ] T.E) := fun s m₁ m₂ =>
    aOp (compatMetric T P s m₁) ((compatMetric T P s m₂).bilinearComp (A s m₁ m₂) (A s m₁ m₂))
  let U : ℝ → T.M → T.M → (T.E →L[ℝ] T.E) := fun s m₁ m₂ =>
    (A s m₁ m₂).comp (invSqrt (S s m₁ m₂))
  have hS_spec : ∀ s m₁ m₂ u v,
      compatMetric T P s m₁ (S s m₁ m₂ u) v =
        compatMetric T P s m₂ (A s m₁ m₂ u) (A s m₁ m₂ v) := fun s m₁ m₂ u v =>
    apply_aOp_of_pos (compatMetric_pos T P s m₁) u v
  have hS_symm : ∀ s m₁ m₂ u v,
      compatMetric T P s m₁ (S s m₁ m₂ u) v = compatMetric T P s m₁ u (S s m₁ m₂ v) := by
    intro s m₁ m₂ u v
    rw [hS_spec, compatMetric_symm T P s m₁ u, hS_spec, compatMetric_symm T P s m₂]
  have hS_pos : ∀ s m₁ m₂, (s, m₁, m₂) ∈ dom →
      ∀ u, u ≠ 0 → 0 < compatMetric T P s m₁ (S s m₁ m₂ u) u := by
    intro s m₁ m₂ hmem u hu
    rw [hS_spec]
    refine compatMetric_pos T P s m₂ (A s m₁ m₂ u) ?_
    intro h0
    obtain ⟨w, hw⟩ := hmem
    dsimp at hw
    have hinv : w.inv * A s m₁ m₂ = 1 := by rw [← hw]; exact w.inv_val
    have h1 : w.inv (A s m₁ m₂ u) = u := congrArg (fun L : T.E →L[ℝ] T.E => L u) hinv
    rw [h0, map_zero] at h1
    exact hu h1.symm
  have hS_comm : ∀ s m₁ m₂,
      (S s m₁ m₂).comp (Jm s m₁) = (Jm s m₁).comp (S s m₁ m₂) := by
    intro s m₁ m₂
    ext u
    have hdiff : ∀ v, compatMetric T P s m₁
        (S s m₁ m₂ (Jm s m₁ u) - Jm s m₁ (S s m₁ m₂ u)) v = 0 := by
      intro v
      rw [map_sub, ContinuousLinearMap.sub_apply, hS_spec, hA_complex]
      have h1 : compatMetric T P s m₁ (Jm s m₁ (S s m₁ m₂ u)) v =
          -compatMetric T P s m₁ (S s m₁ m₂ u) (Jm s m₁ v) := by
        have h := compatMetric_J_inv T P s m₁ (S s m₁ m₂ u) (Jm s m₁ v)
        dsimp only [Jm] at h ⊢
        erw [(P.J s).sq m₁ v, map_neg] at h
        exact neg_eq_iff_eq_neg.1 h
      rw [h1, hS_spec, hA_complex]
      have h2 := compatMetric_J_inv T P s m₂ (A s m₁ m₂ u) (Jm s m₂ (A s m₁ m₂ v))
      dsimp only [Jm] at h2 ⊢
      erw [(P.J s).sq m₂ (A s m₁ m₂ v), map_neg] at h2
      have h3 := neg_eq_iff_eq_neg.1 h2
      erw [h3]
      ring
    exact sub_eq_zero.1 (by_contra fun hne => (compatMetric_pos T P s m₁ _ hne).ne' (hdiff _))
  have hU_diag : ∀ s m, U s m m = ContinuousLinearMap.id ℝ T.E := by
    intro s m
    have hS1 : S s m m = 1 := by
      ext u
      have hdiff : ∀ v, compatMetric T P s m (S s m m u - u) v = 0 := fun v => by
        rw [map_sub, ContinuousLinearMap.sub_apply, hS_spec s m m, hA_diag s m]
        simp
      exact sub_eq_zero.1 (by_contra fun hne => (compatMetric_pos T P s m _ hne).ne' (hdiff _))
    change (A s m m).comp (invSqrt (S s m m)) = ContinuousLinearMap.id ℝ T.E
    rw [hA_diag s m, hS1, invSqrt_one]
    ext v; rfl
  have hU_unit : ∀ s m₁ m₂, (s, m₁, m₂) ∈ dom → IsUnit (U s m₁ m₂) := by
    intro s m₁ m₂ hmem
    have hprops := invSqrt_metric_props (compatMetric_symm T P s m₁) (compatMetric_pos T P s m₁)
      (hS_symm s m₁ m₂) (hS_pos s m₁ m₂ hmem)
    exact hmem.mul hprops.2
  have hU_complex : ∀ s m₁ m₂, (s, m₁, m₂) ∈ dom → ∀ v : T.E,
      U s m₁ m₂ ((P.J s).endo m₁ v) = (P.J s).endo m₂ (U s m₁ m₂ v) := by
    intro s m₁ m₂ hmem v
    have hq : IsUnit (qMap (S s m₁ m₂)) :=
      isUnit_qMap_of_metric_pos (compatMetric_pos T P s m₁) (hS_pos s m₁ m₂ hmem)
    have hJsq : (Jm s m₁).comp (Jm s m₁) = -1 := by
      ext w; exact (P.J s).sq m₁ w
    have hcomm := invSqrt_comm_J hq hJsq (hS_comm s m₁ m₂)
    change A s m₁ m₂ (invSqrt (S s m₁ m₂) (Jm s m₁ v)) =
      Jm s m₂ (A s m₁ m₂ (invSqrt (S s m₁ m₂) v))
    have hcv : invSqrt (S s m₁ m₂) (Jm s m₁ v) = Jm s m₁ (invSqrt (S s m₁ m₂) v) :=
      congrArg (fun L : T.E →L[ℝ] T.E => L v) hcomm
    rw [hcv]
    exact hA_complex s m₁ m₂ _
  have hU_symp : ∀ s m₁ m₂, (s, m₁, m₂) ∈ dom → ∀ v w : T.E,
      T.σ.omega m₂ (U s m₁ m₂ v) (U s m₁ m₂ w) = T.σ.omega m₁ v w := by
    intro s m₁ m₂ hmem v w
    have hmet := (invSqrt_metric_props (compatMetric_symm T P s m₁) (compatMetric_pos T P s m₁)
      (hS_symm s m₁ m₂) (hS_pos s m₁ m₂ hmem)).1
    have hisom : ∀ x y, compatMetric T P s m₂ (U s m₁ m₂ x) (U s m₁ m₂ y) =
        compatMetric T P s m₁ x y := fun x y => by
      change compatMetric T P s m₂ (A s m₁ m₂ (invSqrt (S s m₁ m₂) x))
        (A s m₁ m₂ (invSqrt (S s m₁ m₂) y)) = compatMetric T P s m₁ x y
      rw [← hS_spec, hmet]
    rw [← compatMetric_J_left T P s m₂, ← hU_complex s m₁ m₂ hmem v, hisom,
      compatMetric_J_left T P s m₁]
  -- Step 6: End-constancy
  have hU_end : ∃ R₀ : ℝ, (∀ s, R₀ ≤ s → U s = U R₀) ∧ ∀ s, s ≤ -R₀ → U s = U (-R₀) := by
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.1 P.atPlus
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.1 P.atMinus
    refine ⟨max R₁ (-R₂), fun s hs => ?_, fun s hs => ?_⟩
    · have hJeq : P.J s = P.J (max R₁ (-R₂)) := by
        rw [(hR₁ s ((le_max_left _ _).trans hs)).2, (hR₁ _ (le_max_left _ _)).2]
      funext m₁ m₂
      change (A s m₁ m₂).comp (invSqrt (S s m₁ m₂)) =
        (A (max R₁ (-R₂)) m₁ m₂).comp (invSqrt (S (max R₁ (-R₂)) m₁ m₂))
      simp only [A, Jm, S, compatMetric, hJeq]
    · have hJeq : P.J s = P.J (-max R₁ (-R₂)) := by
        have hle1 : -max R₁ (-R₂) ≤ R₂ := by
          have := le_max_right R₁ (-R₂); linarith
        rw [(hR₂ s (hs.trans hle1)).2, (hR₂ _ hle1).2]
      funext m₁ m₂
      change (A s m₁ m₂).comp (invSqrt (S s m₁ m₂)) =
        (A (-max R₁ (-R₂)) m₁ m₂).comp (invSqrt (S (-max R₁ (-R₂)) m₁ m₂))
      simp only [A, Jm, S, compatMetric, hJeq]
  -- Step 7: Smoothness in charts
  have hU_smooth : ∀ a b : T.M, ContDiffOn ℝ ∞
      (fun z : ℝ × T.E × T.E =>
        let m₁ := (extChartAt T.I a).symm z.2.1
        let m₂ := (extChartAt T.I b).symm z.2.2
        (T.toCoords b m₂).comp ((U z.1 m₁ m₂).comp (T.fromCoords a m₁)))
      {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
        (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ dom} := by
    intro a b
    set Vset : Set (ℝ × T.E × T.E) :=
      {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
        (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ dom}
    let Ahat : ℝ × T.E × T.E → (T.E →L[ℝ] T.E) := fun z =>
      let m₁ := (extChartAt T.I a).symm z.2.1
      let m₂ := (extChartAt T.I b).symm z.2.2
      (T.toCoords b m₂).comp ((A z.1 m₁ m₂).comp (T.fromCoords a m₁))
    let G1hat : ℝ × T.E × T.E → (T.E →L[ℝ] T.E →L[ℝ] ℝ) := fun z =>
      (omegaChartCLM T a z.2.1).bilinearComp (ContinuousLinearMap.id ℝ T.E)
        (jChartCLM P.J a z.1 z.2.1)
    let G2hat : ℝ × T.E × T.E → (T.E →L[ℝ] T.E →L[ℝ] ℝ) := fun z =>
      (omegaChartCLM T b z.2.2).bilinearComp (ContinuousLinearMap.id ℝ T.E)
        (jChartCLM P.J b z.1 z.2.2)
    let Shat : ℝ × T.E × T.E → (T.E →L[ℝ] T.E) := fun z =>
      aOp (G1hat z) ((G2hat z).bilinearComp (Ahat z) (Ahat z))
    have hV_sub : Vset ⊆ univ ×ˢ ((extChartAt T.I a).target ×ˢ (extChartAt T.I b).target) :=
      fun _ hz => ⟨mem_univ _, hz.1, hz.2.1⟩
    have hAhat : ContDiffOn ℝ ∞ Ahat Vset := (hA_smooth a b).mono hV_sub
    have hOm1 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E × T.E => omegaChartCLM T a z.2.1) Vset :=
      (contDiffOn_omegaChartCLM T a).comp (contDiff_fst.comp contDiff_snd).contDiffOn
        (fun _ hz => hz.1)
    have hOm2 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E × T.E => omegaChartCLM T b z.2.2) Vset :=
      (contDiffOn_omegaChartCLM T b).comp (contDiff_snd.comp contDiff_snd).contDiffOn
        (fun _ hz => hz.2.1)
    have hJ1 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E × T.E => jChartCLM P.J a z.1 z.2.1) Vset :=
      (contDiffOn_jChartCLM P.J P.smoothJ a).comp
        (contDiff_fst.prod (contDiff_fst.comp contDiff_snd)).contDiffOn
        (fun _ hz => ⟨mem_univ _, hz.1⟩)
    have hJ2 : ContDiffOn ℝ ∞ (fun z : ℝ × T.E × T.E => jChartCLM P.J b z.1 z.2.2) Vset :=
      (contDiffOn_jChartCLM P.J P.smoothJ b).comp
        (contDiff_fst.prod (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun _ hz => ⟨mem_univ _, hz.2.1⟩)
    have hG1hat : ContDiffOn ℝ ∞ G1hat Vset :=
      contDiffOn_bilinearComp T hOm1 contDiffOn_const hJ1
    have hG2hat : ContDiffOn ℝ ∞ G2hat Vset :=
      contDiffOn_bilinearComp T hOm2 contDiffOn_const hJ2
    have hG1_eq : ∀ z ∈ Vset, ∀ u v,
        G1hat z u v = compatMetric T P z.1 ((extChartAt T.I a).symm z.2.1)
          (T.fromCoords a ((extChartAt T.I a).symm z.2.1) u)
          (T.fromCoords a ((extChartAt T.I a).symm z.2.1) v) := by
      intro z hz u v
      set m₁ := (extChartAt T.I a).symm z.2.1
      have hm₁ : m₁ ∈ (extChartAt T.I a).source := (extChartAt T.I a).map_target hz.1
      have hfrom₁ : T.fromCoords a m₁ = mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm z.2.1 := by
        unfold FloerTarget.fromCoords; rw [(extChartAt T.I a).right_inv hz.1]
      change T.σ.omega m₁
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm z.2.1 u)
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm z.2.1
          (T.toCoords a m₁ ((P.J z.1).endo m₁
            (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm z.2.1 v)))) = _
      rw [← hfrom₁]
      erw [hfc a hm₁]
      rfl
    have hG2_eq : ∀ z ∈ Vset, ∀ u v,
        G2hat z u v = compatMetric T P z.1 ((extChartAt T.I b).symm z.2.2)
          (T.fromCoords b ((extChartAt T.I b).symm z.2.2) u)
          (T.fromCoords b ((extChartAt T.I b).symm z.2.2) v) := by
      intro z hz u v
      set m₂ := (extChartAt T.I b).symm z.2.2
      have hm₂ : m₂ ∈ (extChartAt T.I b).source := (extChartAt T.I b).map_target hz.2.1
      have hfrom₂ : T.fromCoords b m₂ = mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm z.2.2 := by
        unfold FloerTarget.fromCoords; rw [(extChartAt T.I b).right_inv hz.2.1]
      change T.σ.omega m₂
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm z.2.2 u)
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm z.2.2
          (T.toCoords b m₂ ((P.J z.1).endo m₂
            (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm z.2.2 v)))) = _
      rw [← hfrom₂]
      erw [hfc b hm₂]
      rfl
    have hG1_pos : ∀ z ∈ Vset, ∀ u, u ≠ 0 → 0 < G1hat z u u := by
      intro z hz u hu
      rw [hG1_eq z hz]
      set m₁ := (extChartAt T.I a).symm z.2.1
      have hm₁ : m₁ ∈ (extChartAt T.I a).source := (extChartAt T.I a).map_target hz.1
      refine compatMetric_pos T P z.1 m₁ _ fun h0 => hu ?_
      have h1 := congrArg (fun L : T.E →L[ℝ] T.E => L u) (toCoords_comp_fromCoords T a hm₁)
      change T.toCoords a m₁ (T.fromCoords a m₁ u) = u at h1
      rw [h0, map_zero] at h1
      exact h1.symm
    have hShat_eq : ∀ z ∈ Vset,
        Shat z = (T.toCoords a ((extChartAt T.I a).symm z.2.1)).comp
          ((S z.1 ((extChartAt T.I a).symm z.2.1) ((extChartAt T.I b).symm z.2.2)).comp
            (T.fromCoords a ((extChartAt T.I a).symm z.2.1))) := by
      intro z hz
      set m₁ := (extChartAt T.I a).symm z.2.1
      set m₂ := (extChartAt T.I b).symm z.2.2
      have hm₁ : m₁ ∈ (extChartAt T.I a).source := (extChartAt T.I a).map_target hz.1
      have hm₂ : m₂ ∈ (extChartAt T.I b).source := (extChartAt T.I b).map_target hz.2.1
      ext u
      have hdiff : ∀ v, G1hat z (Shat z u -
          T.toCoords a m₁ (S z.1 m₁ m₂ (T.fromCoords a m₁ u))) v = 0 := by
        intro v
        rw [map_sub, ContinuousLinearMap.sub_apply]
        have h1 : G1hat z (Shat z u) v = G2hat z (Ahat z u) (Ahat z v) :=
          apply_aOp_of_pos (hG1_pos z hz) u v
        rw [h1, hG2_eq z hz, hG1_eq z hz]
        have hfc₁ : T.fromCoords a m₁ (T.toCoords a m₁ (S z.1 m₁ m₂ (T.fromCoords a m₁ u))) =
            S z.1 m₁ m₂ (T.fromCoords a m₁ u) :=
          congrArg (fun L : T.E →L[ℝ] T.E => L _) (fromCoords_comp_toCoords T a hm₁)
        have hfc₂u : T.fromCoords b m₂ (Ahat z u) = A z.1 m₁ m₂ (T.fromCoords a m₁ u) :=
          congrArg (fun L : T.E →L[ℝ] T.E => L _) (fromCoords_comp_toCoords T b hm₂)
        have hfc₂v : T.fromCoords b m₂ (Ahat z v) = A z.1 m₁ m₂ (T.fromCoords a m₁ v) :=
          congrArg (fun L : T.E →L[ℝ] T.E => L _) (fromCoords_comp_toCoords T b hm₂)
        rw [hfc₁, hfc₂u, hfc₂v, hS_spec, sub_self]
      exact sub_eq_zero.1 (by_contra fun hne => (hG1_pos z hz _ hne).ne' (hdiff _))
    have hShat_smooth : ContDiffOn ℝ ∞ Shat Vset :=
      contDiffOn_aOp hG1hat (contDiffOn_bilinearComp T hG2hat hAhat hAhat)
        fun z hz => isInvertible_of_pos (hG1_pos z hz)
    have hShat_pos : ∀ z ∈ Vset, ∀ u, u ≠ 0 → 0 < G1hat z (Shat z u) u := by
      intro z hz u hu
      set m₁ := (extChartAt T.I a).symm z.2.1
      set m₂ := (extChartAt T.I b).symm z.2.2
      have hm₁ : m₁ ∈ (extChartAt T.I a).source := (extChartAt T.I a).map_target hz.1
      rw [hShat_eq z hz, hG1_eq z hz]
      simp only [ContinuousLinearMap.comp_apply]
      erw [hfc a hm₁]
      refine hS_pos z.1 m₁ m₂ hz.2.2 _ fun h0 => hu ?_
      have h1 := congrArg (fun L : T.E →L[ℝ] T.E => L u) (toCoords_comp_fromCoords T a hm₁)
      change T.toCoords a m₁ (T.fromCoords a m₁ u) = u at h1
      rw [h0, map_zero] at h1
      exact h1.symm
    have hinvSqrt_smooth : ContDiffOn ℝ ∞ (fun z => invSqrt (Shat z)) Vset :=
      contDiffOn_invSqrt hShat_smooth fun z hz =>
        isUnit_qMap_of_metric_pos (hG1_pos z hz) (hShat_pos z hz)
    refine (hAhat.clm_comp hinvSqrt_smooth).congr fun z hz => ?_
    set m₁ := (extChartAt T.I a).symm z.2.1
    set m₂ := (extChartAt T.I b).symm z.2.2
    have hm₁ : m₁ ∈ (extChartAt T.I a).source := (extChartAt T.I a).map_target hz.1
    have hqS : IsUnit (qMap (S z.1 m₁ m₂)) :=
      isUnit_qMap_of_metric_pos (compatMetric_pos T P z.1 m₁) (hS_pos z.1 m₁ m₂ hz.2.2)
    have hconj := invSqrt_conj hqS (fromCoords_comp_toCoords T a hm₁)
      (toCoords_comp_fromCoords T a hm₁)
    rw [hShat_eq z hz, hconj]
    ext v
    simp only [Ahat, U, ContinuousLinearMap.comp_apply]
    rw [show T.fromCoords a m₁ (T.toCoords a m₁ (invSqrt (S z.1 m₁ m₂) (T.fromCoords a m₁ v))) =
      invSqrt (S z.1 m₁ m₂) (T.fromCoords a m₁ v) from
      congrArg (fun L : T.E →L[ℝ] T.E => L _) (fromCoords_comp_toCoords T a hm₁)]
  exact ⟨{
    dom := dom
    isOpen_dom := hisOpen_dom
    diag_mem := hdiag_mem
    map := U
    map_unit := hU_unit
    map_diag := hU_diag
    map_complex := hU_complex
    map_symp := hU_symp
    end_const := hU_end
    smooth_in_charts := hU_smooth
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Local
