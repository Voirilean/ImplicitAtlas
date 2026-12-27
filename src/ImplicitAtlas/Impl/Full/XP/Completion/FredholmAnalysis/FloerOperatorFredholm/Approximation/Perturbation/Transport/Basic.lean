import ImplicitAtlas.Specs.Full.EL.FloerDerivativeTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TubularProj.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Complex-linear transport between the pull-back bundles of two Floer cylinders

We construct `FloerPullbackTransport F` for any `F : FloerCylinderInput`:
1. Embed the compact manifold `F.target.M` smoothly into `ℝ^N` with a smooth tubular retraction
   `r : thickening ε (range e) → M` satisfying `r (e m) = m`.
2. Define the global smooth real-linear transport
   `P(m₁, m₂) := dr_{e m₂} ∘ de_{m₁} : T_{m₁}M →L[ℝ] T_{m₂}M`, which satisfies `P(m, m) = id`.
3. Complexify via `T_s(m₁, m₂) := (1/2) • (P(m₁, m₂) - J_s(m₂) ∘ P(m₁, m₂) ∘ J_s(m₁))`, which is
   `J_s`-linear, equals `id` on the diagonal, is smooth in charts, and is independent of `s`
   outside a compact interval `[-R, R]`.
4. By compactness of `[-R, R]` and openness of units in `E →L[ℝ] E`, the set of pairs `(m₁, m₂)`
   where `T_s(m₁, m₂)` is invertible for all `s ∈ ℝ` contains an open neighbourhood `dom` of the
   diagonal, and the inverse family is smooth in charts.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
  (jChartCLM contDiffOn_jChartCLM mfderiv_chart_inv)

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Transport

/-! ### Smooth embedding and tubular retraction -/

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

/-! ### Smoothness of inversion in a Banach algebra -/

private def invDerivCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (y : A) : A →L[ℝ] A :=
  -((ContinuousLinearMap.mul ℝ A y).comp ((ContinuousLinearMap.mul ℝ A).flip y))

private theorem invDerivCLM_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (y h : A) :
    invDerivCLM y h = -(y * h * y) := by
  simp [invDerivCLM, mul_assoc]

private theorem contDiff_invDerivCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] :
    ContDiff ℝ ∞ (invDerivCLM (A := A)) := by
  unfold invDerivCLM
  have h1 : ContDiff ℝ ∞ (fun y : A => ContinuousLinearMap.mul ℝ A y) :=
    (ContinuousLinearMap.mul ℝ A).contDiff
  have h2 : ContDiff ℝ ∞ (fun y : A => (ContinuousLinearMap.mul ℝ A).flip y) :=
    (ContinuousLinearMap.mul ℝ A).flip.contDiff
  exact (((ContinuousLinearMap.compL ℝ A A A).contDiff.comp h1).clm_apply h2).neg

private theorem hasFDerivAt_ring_inverse {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {u : A} (hu : IsUnit u) :
    HasFDerivAt Ring.inverse (invDerivCLM (Ring.inverse u)) u := by
  obtain ⟨u, rfl⟩ := hu
  set u' : A := (↑u⁻¹ : A) with hu'
  have hinv_u : Ring.inverse (u : A) = u' := Ring.inverse_unit u
  rw [hinv_u]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hopen : IsOpen {x : A | IsUnit x} := Units.isOpen
  have hev_unit : ∀ᶠ h in 𝓝 (0 : A), IsUnit ((u : A) + h) := by
    have hcont : Continuous (fun h : A => (u : A) + h) := continuous_const.add continuous_id
    have h0 : (u : A) + 0 ∈ {x : A | IsUnit x} := by simp [u.isUnit]
    exact hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)
  let δ₁ : ℝ := (2 * (‖u'‖ + 1))⁻¹
  have hδ₁ : 0 < δ₁ := by positivity
  let M : ℝ := 2 * ‖u'‖ ^ 3 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min δ₁ (c / M)
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hc hM)
  filter_upwards [hev_unit, Metric.ball_mem_nhds (0 : A) hδ] with h hh_unit hh_ball
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  obtain ⟨v, hv⟩ := hh_unit
  have hv_inv : Ring.inverse ((u : A) + h) = (↑v⁻¹ : A) := by
    rw [← hv, Ring.inverse_unit]
  set v' : A := (↑v⁻¹ : A) with hv'
  have huv_mul : ((u : A) + h) * v' = 1 := by
    rw [← hv]
    exact v.mul_inv
  have hu'u : u' * (u : A) = 1 := u.inv_mul
  have hdiff : v' - u' = -(u' * h * v') := by
    have h1 : v' + u' * h * v' = u' := by
      calc v' + u' * h * v' = u' * (((u : A) + h) * v') := by
            rw [add_mul, mul_add, ← mul_assoc, hu'u, one_mul, mul_assoc]
        _ = u' := by rw [huv_mul, mul_one]
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h1, sub_self])
  have hh_lt1 : ‖h‖ < δ₁ := hh_ball.trans_le (min_le_left _ _)
  have hprod_le : ‖u'‖ * ‖h‖ ≤ 1 / 2 := by
    have hpos : 0 < 2 * (‖u'‖ + 1) := by positivity
    have h1 : ‖h‖ * (2 * (‖u'‖ + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hh_lt1.le hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have h2 : ‖u'‖ ≤ ‖u'‖ + 1 := by linarith
    have h3 : ‖u'‖ * ‖h‖ ≤ (‖u'‖ + 1) * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
    linarith
  have hv'_norm : ‖v'‖ ≤ 2 * ‖u'‖ := by
    have h1 : ‖v' - u'‖ ≤ (1 / 2 : ℝ) * ‖v'‖ := by
      rw [hdiff, norm_neg]
      calc ‖u' * h * v'‖ ≤ ‖u' * h‖ * ‖v'‖ := norm_mul_le _ _
        _ ≤ (‖u'‖ * ‖h‖) * ‖v'‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ‖v'‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    have h2 : ‖v'‖ ≤ ‖u'‖ + ‖v' - u'‖ := by
      have := norm_add_le u' (v' - u')
      rwa [add_sub_cancel] at this
    linarith
  have hdiff_norm : ‖v' - u'‖ ≤ 2 * ‖u'‖ ^ 2 * ‖h‖ := by
    rw [hdiff, norm_neg]
    calc ‖u' * h * v'‖ ≤ ‖u' * h‖ * ‖v'‖ := norm_mul_le _ _
      _ ≤ (‖u'‖ * ‖h‖) * (2 * ‖u'‖) :=
        mul_le_mul (norm_mul_le _ _) hv'_norm (norm_nonneg _) (by positivity)
      _ = 2 * ‖u'‖ ^ 2 * ‖h‖ := by ring
  have hrem : v' - u' - invDerivCLM u' h = -(u' * h * (v' - u')) := by
    calc v' - u' - invDerivCLM u' h
        = -(u' * h * v') - -(u' * h * u') := by rw [hdiff, invDerivCLM_apply]
      _ = -(u' * h * v' - u' * h * u') := by abel
      _ = -(u' * h * (v' - u')) := by rw [← mul_sub]
  rw [hv_inv, hinv_u, hrem, norm_neg]
  have hh_lt2 : ‖h‖ ≤ c / M := hh_ball.le.trans (min_le_right _ _)
  calc ‖u' * h * (v' - u')‖
      ≤ ‖u' * h‖ * ‖v' - u'‖ := norm_mul_le _ _
    _ ≤ (‖u'‖ * ‖h‖) * (2 * ‖u'‖ ^ 2 * ‖h‖) :=
        mul_le_mul (norm_mul_le _ _) hdiff_norm (norm_nonneg _) (by positivity)
    _ = (2 * ‖u'‖ ^ 3) * ‖h‖ * ‖h‖ := by ring
    _ ≤ M * ‖h‖ * ‖h‖ := by
        gcongr
        show 2 * ‖u'‖ ^ 3 ≤ 2 * ‖u'‖ ^ 3 + 1
        linarith
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        have := mul_le_mul_of_nonneg_left hh_lt2 hM.le
        rwa [mul_div_cancel₀ _ hM.ne'] at this

private theorem contDiffOn_ring_inverse_nat {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : ∀ n : ℕ, ContDiffOn ℝ n (Ring.inverse : A → A) {x : A | IsUnit x}
  | 0 => by
    simp only [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (hasFDerivAt_ring_inverse hx).continuousAt.continuousWithinAt
  | n + 1 => by
    have hopen : IsOpen {x : A | IsUnit x} := Units.isOpen
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun x hx => (hasFDerivAt_ring_inverse hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hih : ContDiffOn ℝ n (Ring.inverse : A → A) {x : A | IsUnit x} :=
      contDiffOn_ring_inverse_nat n
    have hcomp : ContDiffOn ℝ n (fun x : A => invDerivCLM (Ring.inverse x)) {x : A | IsUnit x} :=
      (contDiff_invDerivCLM.of_le (by exact_mod_cast le_top)).comp_contDiffOn hih
    refine hcomp.congr fun x hx => ?_
    exact (hasFDerivAt_ring_inverse hx).fderiv

private theorem contDiffAt_ring_inverse {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {u : A} (hu : IsUnit u) :
    ContDiffAt ℝ ∞ Ring.inverse u := by
  have hopen : IsOpen {x : A | IsUnit x} := Units.isOpen
  have hinf : ContDiffOn ℝ ∞ (Ring.inverse : A → A) {x : A | IsUnit x} :=
    contDiffOn_infty.2 contDiffOn_ring_inverse_nat
  exact hinf.contDiffAt (hopen.mem_nhds hu)

/-! ### Pointwise inverse of a continuous linear map -/

open Classical in
private def clmInv {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V →L[ℝ] W) : W →L[ℝ] V :=
  if h : ∃ e : V ≃L[ℝ] W, e.toContinuousLinearMap = L then (Classical.choose h).symm.toContinuousLinearMap else 0

private theorem clmInv_apply_self {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] {L : V →L[ℝ] W}
    (h : ∃ e : V ≃L[ℝ] W, e.toContinuousLinearMap = L) (v : V) :
    clmInv L (L v) = v := by
  classical
  rw [clmInv, dif_pos h]
  have he := DFunLike.congr_fun (Classical.choose_spec h) v
  change (Classical.choose h).symm (L v) = v
  rw [← he]
  exact (Classical.choose h).symm_apply_apply v

private theorem apply_clmInv_self {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] {L : V →L[ℝ] W}
    (h : ∃ e : V ≃L[ℝ] W, e.toContinuousLinearMap = L) (w : W) :
    L (clmInv L w) = w := by
  classical
  rw [clmInv, dif_pos h]
  have he := DFunLike.congr_fun (Classical.choose_spec h) ((Classical.choose h).symm w)
  change L ((Classical.choose h).symm w) = w
  rw [← he]
  exact (Classical.choose h).apply_symm_apply w

/-! ### Chart derivative helpers -/

private theorem toCoords_fromCoords (F : FloerCylinderInput) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target) (v : F.target.E) :
    F.toCoords a ((F.localChart a).symm y) (F.fromCoords a y v) = v := by
  haveI := F.target.σ.manifold
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hT : IsOpen (F.localChart a).target := isOpen_extChartAt_target a
  have hx : (F.localChart a).symm y ∈ (F.localChart a).source := (F.localChart a).map_target hy
  have hf : MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm y :=
    ((contMDiffOn_extChartAt_symm (I := F.target.I) (n := ∞) a).contMDiffAt
      (hT.mem_nhds hy)).mdifferentiableAt (by exact_mod_cast le_top)
  have hg : MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart a)
      ((F.localChart a).symm y) :=
    ((contMDiffOn_extChartAt (I := F.target.I) (x := a) (n := ∞)).contMDiffAt
      ((chartAt F.target.B a).open_source.mem_nhds (by rwa [extChartAt_source] at hx))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have h := mfderiv_comp y hg hf
  have he : ((F.localChart a) ∘ (F.localChart a).symm) =ᶠ[𝓝 y] id :=
    eventually_of_mem (hT.mem_nhds hy) (fun w hw => (F.localChart a).right_inv hw)
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

private theorem fromCoords_toCoords (F : FloerCylinderInput) (a : F.target.M) {y : F.target.E}
    (hy : y ∈ (F.localChart a).target)
    (v : TangentSpace F.target.I ((F.localChart a).symm y)) :
    F.fromCoords a y (F.toCoords a ((F.localChart a).symm y) v) = v := by
  haveI := F.target.σ.manifold
  haveI := F.target.σ.finite
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hx : (F.localChart a).symm y ∈ (F.localChart a).source := (F.localChart a).map_target hy
  have h := mfderiv_chart_inv (I := F.target.I) a hx v
  rwa [(F.localChart a).right_inv hy] at h

/-! ### Modular smoothness & invertibility helpers -/

private def realTransport (F : FloerCylinderInput) {N : ℕ}
    (e : F.target.M → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → F.target.M)
    (m₁ m₂ : F.target.M) : TangentSpace F.target.I m₁ →L[ℝ] TangentSpace F.target.I m₂ :=
  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F.target.I r (e m₂)).comp
    (mfderiv F.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e m₁)

private theorem realTransport_smooth (F : FloerCylinderInput) {N : ℕ}
    (e : F.target.M → EuclideanSpace ℝ (Fin N)) (ε : ℝ)
    (r : EuclideanSpace ℝ (Fin N) → F.target.M)
    (hε : 0 < ε)
    (he : letI := F.target.σ.manifold; ContMDiff F.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hre : ∀ x, r (e x) = x)
    (hr : letI := F.target.σ.manifold
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F.target.I ∞ r (thickening ε (range e)))
    (a b : F.target.M) :
    ContDiffOn ℝ ∞
      (fun z : F.target.E × F.target.E =>
        ((F.toCoords b ((F.localChart b).symm z.2)).comp
          ((realTransport F e r ((F.localChart a).symm z.1) ((F.localChart b).symm z.2)).comp
            (F.fromCoords a z.1)) : F.target.E →L[ℝ] F.target.E))
      ((F.localChart a).target ×ˢ (F.localChart b).target) := by
  letI := F.target.σ.manifold
  haveI := F.target.σ.finite
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hthick : IsOpen (thickening ε (range e)) := isOpen_thickening
  have he_mem : ∀ m : F.target.M, e m ∈ thickening ε (range e) := fun m =>
    self_subset_thickening hε _ (mem_range_self m)
  have hTa : IsOpen (F.localChart a).target := isOpen_extChartAt_target a
  have hSb : IsOpen (F.localChart b).source := isOpen_extChartAt_source b
  have hea : ContDiffOn ℝ ∞ (e ∘ (F.localChart a).symm) (F.localChart a).target :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := F.target.I) (n := ∞) a)).contDiffOn
  have hdea : ContDiffOn ℝ ∞ (fun y₁ => fderiv ℝ (e ∘ (F.localChart a).symm) y₁)
      (F.localChart a).target :=
    hea.fderiv_of_isOpen hTa (by simp)
  let Wb : Set (EuclideanSpace ℝ (Fin N)) :=
    thickening ε (range e) ∩ r ⁻¹' (F.localChart b).source
  have hWb_open : IsOpen Wb := hr.continuousOn.isOpen_inter_preimage hthick hSb
  have hrb : ContDiffOn ℝ ∞ ((F.localChart b) ∘ r) Wb := by
    have hcb : ContMDiffOn F.target.I 𝓘(ℝ, F.target.E) ∞ (F.localChart b)
        (F.localChart b).source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact (hcb.comp (hr.mono inter_subset_left) inter_subset_right).contDiffOn
  have hdrb : ContDiffOn ℝ ∞ (fun w => fderiv ℝ ((F.localChart b) ∘ r) w) Wb :=
    hrb.fderiv_of_isOpen hWb_open (by simp)
  have heb : ContDiffOn ℝ ∞ (e ∘ (F.localChart b).symm) (F.localChart b).target :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := F.target.I) (n := ∞) b)).contDiffOn
  have heb_maps : MapsTo (e ∘ (F.localChart b).symm) (F.localChart b).target Wb := by
    intro y₂ hy₂
    refine ⟨he_mem _, ?_⟩
    change r (e ((F.localChart b).symm y₂)) ∈ (F.localChart b).source
    rw [hre]
    exact (F.localChart b).map_target hy₂
  have hdrb_comp : ContDiffOn ℝ ∞
      (fun y₂ => fderiv ℝ ((F.localChart b) ∘ r) (e ((F.localChart b).symm y₂)))
      (F.localChart b).target :=
    hdrb.comp heb heb_maps
  have hcomb : ContDiffOn ℝ ∞
      (fun z : F.target.E × F.target.E =>
        (fderiv ℝ ((F.localChart b) ∘ r) (e ((F.localChart b).symm z.2))).comp
          (fderiv ℝ (e ∘ (F.localChart a).symm) z.1))
      ((F.localChart a).target ×ˢ (F.localChart b).target) := by
    have hL : ContDiff ℝ ∞
        (ContinuousLinearMap.compL ℝ F.target.E (EuclideanSpace ℝ (Fin N)) F.target.E) :=
      ContinuousLinearMap.contDiff _
    have hf1 : ContDiffOn ℝ ∞ (fun z : F.target.E × F.target.E => z.1)
        ((F.localChart a).target ×ˢ (F.localChart b).target) := contDiff_fst.contDiffOn
    have hf2 : ContDiffOn ℝ ∞ (fun z : F.target.E × F.target.E => z.2)
        ((F.localChart a).target ×ˢ (F.localChart b).target) := contDiff_snd.contDiffOn
    exact (hL.comp_contDiffOn (hdrb_comp.comp hf2 (fun _ hz => hz.2))).clm_apply
      (hdea.comp hf1 (fun _ hz => hz.1))
  refine hcomb.congr fun z hz => ?_
  have hd_symm : MDifferentiableAt 𝓘(ℝ, F.target.E) F.target.I (F.localChart a).symm z.1 :=
    ((contMDiffOn_extChartAt_symm (I := F.target.I) (n := ∞) a).contMDiffAt
      (hTa.mem_nhds hz.1)).mdifferentiableAt (by exact_mod_cast le_top)
  have hd_e : MDifferentiableAt F.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e
      ((F.localChart a).symm z.1) :=
    he.mdifferentiable (by exact_mod_cast le_top) _
  have h1 : (mfderiv F.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e
      ((F.localChart a).symm z.1)).comp (F.fromCoords a z.1) =
      fderiv ℝ (e ∘ (F.localChart a).symm) z.1 := by
    unfold FloerCylinderInput.fromCoords
    rw [← mfderiv_comp z.1 hd_e hd_symm, mfderiv_eq_fderiv]
  have hd_r : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F.target.I r
      (e ((F.localChart b).symm z.2)) :=
    (hr.contMDiffAt (hthick.mem_nhds (he_mem _))).mdifferentiableAt (by exact_mod_cast le_top)
  have hxb : (F.localChart b).symm z.2 ∈ (F.localChart b).source :=
    (F.localChart b).map_target hz.2
  have hd_b : MDifferentiableAt F.target.I 𝓘(ℝ, F.target.E) (F.localChart b)
      (r (e ((F.localChart b).symm z.2))) := by
    rw [hre]
    exact ((contMDiffOn_extChartAt (I := F.target.I) (x := b) (n := ∞)).contMDiffAt
      ((chartAt F.target.B b).open_source.mem_nhds (by rwa [extChartAt_source] at hxb))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have h2 : (F.toCoords b ((F.localChart b).symm z.2)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F.target.I r
        (e ((F.localChart b).symm z.2))) =
      fderiv ℝ ((F.localChart b) ∘ r) (e ((F.localChart b).symm z.2)) := by
    unfold FloerCylinderInput.toCoords
    have := mfderiv_comp (e ((F.localChart b).symm z.2)) hd_b hd_r
    rw [hre] at this
    rw [← this, mfderiv_eq_fderiv]
  simp only [realTransport, ContinuousLinearMap.comp_assoc, h1]
  rw [← ContinuousLinearMap.comp_assoc, h2]

private def complexTransport (F : FloerCylinderInput)
    (P : (m₁ m₂ : F.target.M) → TangentSpace F.target.I m₁ →L[ℝ] TangentSpace F.target.I m₂)
    (s : ℝ) (m₁ m₂ : F.target.M) :
    TangentSpace F.target.I m₁ →L[ℝ] TangentSpace F.target.I m₂ :=
  (1 / 2 : ℝ) • (P m₁ m₂ -
    ((F.path.J s).endo m₂).comp ((P m₁ m₂).comp ((F.path.J s).endo m₁)))

private theorem complexTransport_smooth (F : FloerCylinderInput)
    (P : (m₁ m₂ : F.target.M) → TangentSpace F.target.I m₁ →L[ℝ] TangentSpace F.target.I m₂)
    (hP_smooth : ∀ a b : F.target.M,
      ContDiffOn ℝ ∞
        (fun z : F.target.E × F.target.E =>
          ((F.toCoords b ((F.localChart b).symm z.2)).comp
            ((P ((F.localChart a).symm z.1) ((F.localChart b).symm z.2)).comp
              (F.fromCoords a z.1)) : F.target.E →L[ℝ] F.target.E))
        ((F.localChart a).target ×ˢ (F.localChart b).target))
    (a b : F.target.M) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × F.target.E × F.target.E =>
        ((F.toCoords b ((F.localChart b).symm z.2.2)).comp
          ((complexTransport F P z.1 ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
            (F.fromCoords a z.2.1)) : F.target.E →L[ℝ] F.target.E))
      (univ ×ˢ ((F.localChart a).target ×ˢ (F.localChart b).target)) := by
  letI := F.target.σ.manifold
  haveI := F.target.σ.finite
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hJa := contDiffOn_jChartCLM F.path.J F.path.smoothJ a
  have hJb := contDiffOn_jChartCLM F.path.J F.path.smoothJ b
  have h1 : ContDiffOn ℝ ∞
      (fun z : ℝ × F.target.E × F.target.E =>
        ((F.toCoords b ((F.localChart b).symm z.2.2)).comp
          ((P ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
            (F.fromCoords a z.2.1))))
      (univ ×ˢ ((F.localChart a).target ×ˢ (F.localChart b).target)) :=
    (hP_smooth a b).comp contDiffOn_snd (fun _ hz => hz.2)
  have h2 : ContDiffOn ℝ ∞
      (fun z : ℝ × F.target.E × F.target.E => jChartCLM F.path.J a z.1 z.2.1)
      (univ ×ˢ ((F.localChart a).target ×ˢ (F.localChart b).target)) :=
    hJa.comp (contDiffOn_fst.prod (contDiffOn_fst.comp contDiffOn_snd (fun _ _ => mem_univ _)))
      (fun _ hz => ⟨mem_univ _, hz.2.1⟩)
  have h3 : ContDiffOn ℝ ∞
      (fun z : ℝ × F.target.E × F.target.E => jChartCLM F.path.J b z.1 z.2.2)
      (univ ×ˢ ((F.localChart a).target ×ˢ (F.localChart b).target)) :=
    hJb.comp (contDiffOn_fst.prod (contDiffOn_snd.comp contDiffOn_snd (fun _ _ => mem_univ _)))
      (fun _ hz => ⟨mem_univ _, hz.2.2⟩)
  have hcomp := ((ContinuousLinearMap.compL ℝ F.target.E F.target.E F.target.E).contDiff.comp_contDiffOn h3).clm_apply
    (((ContinuousLinearMap.compL ℝ F.target.E F.target.E F.target.E).contDiff.comp_contDiffOn h1).clm_apply h2)
  have hall := (contDiffOn_const (c := (1 / 2 : ℝ))).smul (h1.sub hcomp)
  refine hall.congr fun z hz => ?_
  ext v
  simp only [complexTransport, jChartCLM, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    Function.comp_apply, map_smul, map_sub]
  congr 2
  change F.toCoords b ((F.localChart b).symm z.2.2)
      ((F.path.J z.1).endo ((F.localChart b).symm z.2.2)
        (P ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)
          ((F.path.J z.1).endo ((F.localChart a).symm z.2.1) (F.fromCoords a z.2.1 v)))) =
    F.toCoords b ((F.localChart b).symm z.2.2)
      ((F.path.J z.1).endo ((F.localChart b).symm z.2.2)
        (F.fromCoords b z.2.2 (F.toCoords b ((F.localChart b).symm z.2.2)
          (P ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)
            (F.fromCoords a z.2.1 (F.toCoords a ((F.localChart a).symm z.2.1)
              ((F.path.J z.1).endo ((F.localChart a).symm z.2.1) (F.fromCoords a z.2.1 v))))))))
  rw [fromCoords_toCoords F a hz.2.1, fromCoords_toCoords F b hz.2.2]

private theorem cle_of_chart_unit (F : FloerCylinderInput) (m m₁ m₂ : F.target.M)
    (hm₁s : m₁ ∈ (F.localChart m).source) (hm₂s : m₂ ∈ (F.localChart m).source)
    (L : TangentSpace F.target.I m₁ →L[ℝ] TangentSpace F.target.I m₂)
    (hunit : IsUnit ((F.toCoords m ((F.localChart m).symm (F.localChart m m₂))).comp
      ((L.comp (F.fromCoords m (F.localChart m m₁))) :
        F.target.E →L[ℝ] TangentSpace F.target.I ((F.localChart m).symm (F.localChart m m₂))))) :
    ∃ e : TangentSpace F.target.I m₁ ≃L[ℝ] TangentSpace F.target.I m₂,
      e.toContinuousLinearMap = L := by
  letI := F.target.σ.manifold
  haveI := F.target.σ.finite
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hy₁ : F.localChart m m₁ ∈ (F.localChart m).target := (F.localChart m).map_source hm₁s
  have hy₂ : F.localChart m m₂ ∈ (F.localChart m).target := (F.localChart m).map_source hm₂s
  obtain ⟨u, hu⟩ := hunit
  let eA : F.target.E ≃L[ℝ] F.target.E :=
    { toLinearMap := (u : F.target.E →L[ℝ] F.target.E).toLinearMap
      invFun := (↑u⁻¹ : F.target.E →L[ℝ] F.target.E)
      left_inv := fun v => DFunLike.congr_fun u.inv_mul v
      right_inv := fun v => DFunLike.congr_fun u.mul_inv v
      continuous_toFun := (u : F.target.E →L[ℝ] F.target.E).continuous
      continuous_invFun := (↑u⁻¹ : F.target.E →L[ℝ] F.target.E).continuous }
  let φ₁ : TangentSpace F.target.I m₁ ≃L[ℝ] F.target.E :=
    { toLinearMap := (F.toCoords m m₁).toLinearMap
      invFun := fun v => F.fromCoords m (F.localChart m m₁) v
      left_inv := fun v => mfderiv_chart_inv (I := F.target.I) m hm₁s v
      right_inv := fun v => by
        have h := toCoords_fromCoords F m hy₁ v
        rwa [(F.localChart m).left_inv hm₁s] at h
      continuous_toFun := (F.toCoords m m₁).continuous
      continuous_invFun := (F.fromCoords m (F.localChart m m₁)).continuous }
  let φ₂ : TangentSpace F.target.I m₂ ≃L[ℝ] F.target.E :=
    { toLinearMap := (F.toCoords m m₂).toLinearMap
      invFun := fun v => F.fromCoords m (F.localChart m m₂) v
      left_inv := fun v => mfderiv_chart_inv (I := F.target.I) m hm₂s v
      right_inv := fun v => by
        have h := toCoords_fromCoords F m hy₂ v
        rwa [(F.localChart m).left_inv hm₂s] at h
      continuous_toFun := (F.toCoords m m₂).continuous
      continuous_invFun := (F.fromCoords m (F.localChart m m₂)).continuous }
  refine ⟨φ₁.trans (eA.trans φ₂.symm), ?_⟩
  ext v
  change F.fromCoords m (F.localChart m m₂)
    ((u : F.target.E →L[ℝ] F.target.E) (F.toCoords m m₁ v)) = L v
  rw [hu]
  change F.fromCoords m (F.localChart m m₂)
    (F.toCoords m ((F.localChart m).symm (F.localChart m m₂))
      (L (F.fromCoords m (F.localChart m m₁) (F.toCoords m m₁ v)))) = L v
  have h1 : F.fromCoords m (F.localChart m m₁) (F.toCoords m m₁ v) = v :=
    mfderiv_chart_inv (I := F.target.I) m hm₁s v
  have h2 := fromCoords_toCoords F m hy₂ (L (F.fromCoords m (F.localChart m m₁) (F.toCoords m m₁ v)))
  rw [h2, h1]

private theorem eventually_isUnit_of_compact_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {R : ℝ} (A : ℝ × E × E → (E →L[ℝ] E))
    {U : Set E} (hU : IsOpen U) {y₀ : E} (hy₀ : y₀ ∈ U)
    (hA_cont : ContinuousOn A (univ ×ˢ (U ×ˢ U)))
    (hA_diag : ∀ s ∈ Icc (-R) R, A (s, y₀, y₀) = 1) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧ V ⊆ U ∧
      ∀ y₁ ∈ V, ∀ y₂ ∈ V, ∀ s ∈ Icc (-R) R, IsUnit (A (s, y₁, y₂)) := by
  let A' : (E × E) × ℝ → (E →L[ℝ] E) := fun z => A (z.2, z.1.1, z.1.2)
  have hA'_cont : ContinuousOn A' ((U ×ˢ U) ×ˢ univ) :=
    hA_cont.comp (continuous_snd.prod_mk continuous_fst).continuousOn
      (fun _ hz => ⟨mem_univ _, hz.1⟩)
  have hunit_open : IsOpen {L : E →L[ℝ] E | IsUnit L} := Units.isOpen
  have hev : ∀ᶠ q in 𝓝 (y₀, y₀), ∀ s ∈ Icc (-R) R, IsUnit (A (s, q.1, q.2)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hopen_prod : IsOpen ((U ×ˢ U) ×ˢ (univ : Set ℝ)) := (hU.prod hU).prod isOpen_univ
    have hmem : ((y₀, y₀), s) ∈ (U ×ˢ U) ×ˢ (univ : Set ℝ) := ⟨⟨hy₀, hy₀⟩, mem_univ _⟩
    have hca : ContinuousAt A' ((y₀, y₀), s) := hA'_cont.continuousAt (hopen_prod.mem_nhds hmem)
    exact hca.preimage_mem_nhds (hunit_open.mem_nhds (show A' ((y₀, y₀), s) ∈ _ by
      change IsUnit (A (s, y₀, y₀)); rw [hA_diag s hs]; exact isUnit_one))
  obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨V₁, hV₁sub, hV₁o, hyV₁⟩ := _root_.mem_nhds_iff.1 hU₁
  obtain ⟨V₂, hV₂sub, hV₂o, hyV₂⟩ := _root_.mem_nhds_iff.1 hU₂
  refine ⟨V₁ ∩ V₂ ∩ U, (hV₁o.inter hV₂o).inter hU, ⟨⟨hyV₁, hyV₂⟩, hy₀⟩, inter_subset_right,
    fun y₁ hy₁ y₂ hy₂ s hs =>
      hUsub (show (y₁, y₂) ∈ U₁ ×ˢ U₂ from ⟨hV₁sub hy₁.1.1, hV₂sub hy₂.1.2⟩) s hs⟩

private theorem diag_mem_interior_invSet (F : FloerCylinderInput)
    (T : ℝ → (m₁ m₂ : F.target.M) →
      TangentSpace F.target.I m₁ →L[ℝ] TangentSpace F.target.I m₂)
    (hT_self : ∀ s (m : F.target.M),
      T s m m = ContinuousLinearMap.id ℝ (TangentSpace F.target.I m))
    (R : ℝ) (hR0 : 0 ≤ R)
    (hT_pos : ∀ s, R ≤ s → T s = T R)
    (hT_neg : ∀ s, s ≤ -R → T s = T (-R))
    (hT_smooth : ∀ a b : F.target.M,
      ContDiffOn ℝ ∞
        (fun z : ℝ × F.target.E × F.target.E =>
          ((F.toCoords b ((F.localChart b).symm z.2.2)).comp
            ((T z.1 ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
              (F.fromCoords a z.2.1)) : F.target.E →L[ℝ] F.target.E))
        (univ ×ˢ ((F.localChart a).target ×ˢ (F.localChart b).target)))
    (m : F.target.M) :
    (m, m) ∈ interior {p : F.target.M × F.target.M |
      ∀ s : ℝ, ∃ e : TangentSpace F.target.I p.1 ≃L[ℝ] TangentSpace F.target.I p.2,
        e.toContinuousLinearMap = T s p.1 p.2} := by
  letI := F.target.σ.manifold
  haveI := F.target.σ.finite
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  haveI : CompleteSpace F.target.E := FiniteDimensional.complete ℝ F.target.E
  let y₀ : F.target.E := F.localChart m m
  have hy₀ : y₀ ∈ (F.localChart m).target := (F.localChart m).map_source (mem_extChartAt_source m)
  have hTm : IsOpen (F.localChart m).target := isOpen_extChartAt_target m
  let A : ℝ × F.target.E × F.target.E → (F.target.E →L[ℝ] F.target.E) := fun z =>
    (F.toCoords m ((F.localChart m).symm z.2.2)).comp
      ((T z.1 ((F.localChart m).symm z.2.1) ((F.localChart m).symm z.2.2)).comp
        (F.fromCoords m z.2.1))
  have hA_diag : ∀ s ∈ Icc (-R) R, A (s, y₀, y₀) = 1 := by
    intro s _
    ext v
    simp only [A, hT_self, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.one_apply]
    exact toCoords_fromCoords F m hy₀ v
  obtain ⟨V, hVo, hyV, -, hV_unit⟩ :=
    eventually_isUnit_of_compact_Icc A hTm hy₀ (hT_smooth m m).continuousOn hA_diag
  let W : Set F.target.M := (F.localChart m).source ∩ (F.localChart m) ⁻¹' V
  have hWo : IsOpen W :=
    (continuousOn_extChartAt m).isOpen_inter_preimage (isOpen_extChartAt_source m) hVo
  have hmW : m ∈ W := ⟨mem_extChartAt_source m, hyV⟩
  refine mem_interior.2 ⟨W ×ˢ W, ?_, hWo.prod hWo, ⟨hmW, hmW⟩⟩
  rintro ⟨m₁, m₂⟩ ⟨⟨hm₁s, hm₁V⟩, ⟨hm₂s, hm₂V⟩⟩ s
  have hunit_Icc : ∀ s' ∈ Icc (-R) R, IsUnit (A (s', F.localChart m m₁, F.localChart m m₂)) :=
    hV_unit _ hm₁V _ hm₂V
  have hunit_all : IsUnit (A (s, F.localChart m m₁, F.localChart m m₂)) := by
    by_cases hs1 : R ≤ s
    · have hEq : A (s, F.localChart m m₁, F.localChart m m₂) =
          A (R, F.localChart m m₁, F.localChart m m₂) := by
        simp only [A, hT_pos s hs1]
      rw [hEq]
      exact hunit_Icc R ⟨by linarith, le_rfl⟩
    · by_cases hs2 : s ≤ -R
      · have hEq : A (s, F.localChart m m₁, F.localChart m m₂) =
            A (-R, F.localChart m m₁, F.localChart m m₂) := by
          simp only [A, hT_neg s hs2]
        rw [hEq]
        exact hunit_Icc (-R) ⟨le_rfl, by linarith⟩
      · exact hunit_Icc s ⟨by linarith, by linarith⟩
  have hleft1 : (F.localChart m).symm (F.localChart m m₁) = m₁ := (F.localChart m).left_inv hm₁s
  have hleft2 : (F.localChart m).symm (F.localChart m m₂) = m₂ := (F.localChart m).left_inv hm₂s
  have hEq_clm : ((F.toCoords m ((F.localChart m).symm (F.localChart m m₂))).comp
      (((T s m₁ m₂).comp (F.fromCoords m (F.localChart m m₁))) :
        F.target.E →L[ℝ] TangentSpace F.target.I ((F.localChart m).symm (F.localChart m m₂)))) =
      A (s, F.localChart m m₁, F.localChart m m₂) := by
    ext v
    change F.toCoords m ((F.localChart m).symm (F.localChart m m₂))
        (T s m₁ m₂ (F.fromCoords m (F.localChart m m₁) v)) =
      F.toCoords m ((F.localChart m).symm (F.localChart m m₂))
        (T s ((F.localChart m).symm (F.localChart m m₁))
          ((F.localChart m).symm (F.localChart m m₂))
          (F.fromCoords m (F.localChart m m₁) v))
    rw [hleft1, hleft2]
  have hunit' : IsUnit ((F.toCoords m ((F.localChart m).symm (F.localChart m m₂))).comp
      (((T s m₁ m₂).comp (F.fromCoords m (F.localChart m m₁))) :
        F.target.E →L[ℝ] TangentSpace F.target.I ((F.localChart m).symm (F.localChart m m₂)))) := by
    rw [hEq_clm]
    exact hunit_all
  exact cle_of_chart_unit F m m₁ m₂ hm₁s hm₂s (T s m₁ m₂) hunit'

/-! ### Main construction -/

theorem proved :
    ∀ (F : FloerCylinderInput), Nonempty (FloerPullbackTransport F) := by
  intro F
  letI := F.target.σ.manifold
  haveI := F.target.σ.finite
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  haveI : Nonempty F.target.M := ⟨F.p.loop 0⟩
  haveI : CompleteSpace F.target.E := FiniteDimensional.complete ℝ F.target.E
  obtain ⟨N, e, ε, r, hε, he, hre, hr⟩ :=
    exists_smooth_embedding_retraction (M := F.target.M) F.target.I F.target.boundaryless
  have hthick : IsOpen (thickening ε (range e)) := isOpen_thickening
  have he_mem : ∀ m : F.target.M, e m ∈ thickening ε (range e) := fun m =>
    self_subset_thickening hε _ (mem_range_self m)
  let P := realTransport F e r
  have hP_self : ∀ m : F.target.M,
      P m m = ContinuousLinearMap.id ℝ (TangentSpace F.target.I m) := by
    intro m
    have hd1 : MDifferentiableAt F.target.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e m :=
      he.mdifferentiable (by exact_mod_cast le_top) m
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) F.target.I r (e m) :=
      (hr.contMDiffAt (hthick.mem_nhds (he_mem m))).mdifferentiableAt (by exact_mod_cast le_top)
    have hc := mfderiv_comp m hd2 hd1
    have hid : r ∘ e = id := funext hre
    rw [hid, mfderiv_id] at hc
    exact hc.symm
  let T := complexTransport F P
  have hT_self : ∀ s (m : F.target.M),
      T s m m = ContinuousLinearMap.id ℝ (TangentSpace F.target.I m) := by
    intro s m
    ext v
    simp only [T, complexTransport, hP_self, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      (F.path.J s).sq]
    module
  have hT_complex : ∀ s m₁ m₂ v,
      (F.path.J s).endo m₂ (T s m₁ m₂ v) = T s m₁ m₂ ((F.path.J s).endo m₁ v) := by
    intro s m₁ m₂ v
    simp only [T, complexTransport, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub, (F.path.J s).sq, map_neg]
    module
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 F.path.atPlus
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 F.path.atMinus
  let R : ℝ := max (max R₁ (-R₂)) 0
  have hJR : ∀ s, R ≤ s → F.path.J s = F.path.J R := by
    intro s hs
    have hs1 : R₁ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
    have hR1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    rw [(hR₁ s hs1).2, (hR₁ R hR1).2]
  have hJmR : ∀ s, s ≤ -R → F.path.J s = F.path.J (-R) := by
    intro s hs
    have hR2 : -R ≤ R₂ := by
      have : -R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hs2 : s ≤ R₂ := hs.trans hR2
    rw [(hR₂ s hs2).2, (hR₂ (-R) hR2).2]
  have hT_pos : ∀ s, R ≤ s → T s = T R := by
    intro s hs
    funext m₁ m₂
    simp only [T, complexTransport, hJR s hs]
  have hT_neg : ∀ s, s ≤ -R → T s = T (-R) := by
    intro s hs
    funext m₁ m₂
    simp only [T, complexTransport, hJmR s hs]
  have hP_smooth := realTransport_smooth F e ε r hε he hre hr
  have hT_smooth_full := complexTransport_smooth F P hP_smooth
  let invSet : Set (F.target.M × F.target.M) :=
    {p | ∀ s : ℝ, ∃ e : TangentSpace F.target.I p.1 ≃L[ℝ] TangentSpace F.target.I p.2,
      e.toContinuousLinearMap = T s p.1 p.2}
  let dom : Set (F.target.M × F.target.M) := interior invSet
  have hdiag : ∀ m : F.target.M, (m, m) ∈ dom :=
    diag_mem_interior_invSet F T hT_self R (le_max_right _ _) hT_pos hT_neg hT_smooth_full
  let inv : ℝ → (m₁ m₂ : F.target.M) →
      TangentSpace F.target.I m₂ →L[ℝ] TangentSpace F.target.I m₁ :=
    fun s m₁ m₂ => clmInv (T s m₁ m₂)
  refine ⟨{
    dom := dom
    isOpen_dom := isOpen_interior
    diag_mem := hdiag
    map := T
    inv := inv
    inv_map := fun s m₁ m₂ h v => clmInv_apply_self (interior_subset h s) v
    map_inv := fun s m₁ m₂ h w => apply_clmInv_self (interior_subset h s) w
    map_self := hT_self
    complex := fun s m₁ m₂ _ v => hT_complex s m₁ m₂ v
    smooth_map := fun a b => (hT_smooth_full a b).mono fun z hz => ⟨mem_univ _, hz.1, hz.2.1⟩
    smooth_inv := by
      intro a b
      let S : Set (ℝ × F.target.E × F.target.E) :=
        {z | z.2.1 ∈ (F.localChart a).target ∧ z.2.2 ∈ (F.localChart b).target ∧
          ((F.localChart a).symm z.2.1, (F.localChart b).symm z.2.2) ∈ dom}
      let A : ℝ × F.target.E × F.target.E → (F.target.E →L[ℝ] F.target.E) := fun z =>
        (F.toCoords b ((F.localChart b).symm z.2.2)).comp
          ((T z.1 ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
            (F.fromCoords a z.2.1))
      have hAS : ContDiffOn ℝ ∞ A S :=
        (hT_smooth_full a b).mono fun z hz => ⟨mem_univ _, hz.1, hz.2.1⟩
      have hunit : ∀ z ∈ S,
          ∃ u : (F.target.E →L[ℝ] F.target.E)ˣ, (u : F.target.E →L[ℝ] F.target.E) = A z ∧
            (↑u⁻¹ : F.target.E →L[ℝ] F.target.E) =
              ((F.toCoords a ((F.localChart a).symm z.2.1)).comp
                ((inv z.1 ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
                  (F.fromCoords b z.2.2))) := by
        intro z hz
        let B : F.target.E →L[ℝ] F.target.E :=
          (F.toCoords a ((F.localChart a).symm z.2.1)).comp
            ((inv z.1 ((F.localChart a).symm z.2.1) ((F.localChart b).symm z.2.2)).comp
              (F.fromCoords b z.2.2))
        have hBA : B * A z = 1 := by
          ext v
          simp only [B, A, ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.one_apply]
          rw [fromCoords_toCoords F b hz.2.1]
          rw [clmInv_apply_self (interior_subset hz.2.2 z.1)]
          exact toCoords_fromCoords F a hz.1 v
        have hAB : A z * B = 1 := by
          ext v
          simp only [B, A, ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.one_apply]
          rw [fromCoords_toCoords F a hz.1]
          rw [apply_clmInv_self (interior_subset hz.2.2 z.1)]
          exact toCoords_fromCoords F b hz.2.1 v
        exact ⟨⟨A z, B, hAB, hBA⟩, rfl, rfl⟩
      have hinv_smooth : ContDiffOn ℝ ∞ (fun z => Ring.inverse (A z)) S := by
        intro z hz
        obtain ⟨u, hu, -⟩ := hunit z hz
        exact (contDiffAt_ring_inverse ⟨u, hu⟩).comp_contDiffWithinAt z (hAS z hz)
      refine hinv_smooth.congr fun z hz => ?_
      obtain ⟨u, hu, huinv⟩ := hunit z hz
      rw [← hu, Ring.inverse_unit, huinv]
    stationary := by
      refine ⟨R, fun s hs => ⟨hT_pos s hs, ?_⟩, fun s hs => ⟨hT_neg s hs, ?_⟩⟩
      · funext m₁ m₂
        simp only [inv, hT_pos s hs]
      · funext m₁ m₂
        simp only [inv, hT_neg s hs]
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Transport
