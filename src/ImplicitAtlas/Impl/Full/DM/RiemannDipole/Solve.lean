import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Surface

/-!
# The Dirichlet principle: energy, Poincaré inequality and the weak solution

Main output: `exists_weak_solution`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace ENNReal
open MeasureTheory Metric Set Filter

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.RiemannDipole

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

theorem Smooth.diffAt {w : M → ℝ} (hw : Smooth w) (x : M) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : DifferentiableAt ℝ (coord x w) z :=
  differentiableAt_of_smooth (chartAt ℂ x).open_target (hw x) hz

theorem Smooth.gradOn {w : M → ℝ} (hw : Smooth w) (x : M) :
    ContinuousOn (grad (coord x w)) (chartAt ℂ x).target :=
  continuousOn_grad (chartAt ℂ x).open_target (hw x)

theorem Smooth.coordOn {w : M → ℝ} (hw : Smooth w) (x : M) :
    ContinuousOn (coord x w) (chartAt ℂ x).target :=
  (hw x).continuousOn

/-- A functional bounded through a linear map `T` into a Hilbert space is represented by a
limit of values of `T`. -/
theorem exists_riesz_approx {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : V →ₗ[ℝ] H) (L : V →ₗ[ℝ] ℝ) (C : ℝ) (hL : ∀ v, |L v| ≤ C * ‖T v‖) :
    ∃ (u : ℕ → V) (w0 : H), Tendsto (fun n => T (u n)) atTop (𝓝 w0) ∧
      ∀ v, ⟪w0, T v⟫_ℝ = L v := by
  have ker : LinearMap.ker T ≤ LinearMap.ker L := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have := hL w
    rw [hw, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let l0 : LinearMap.range T →ₗ[ℝ] ℝ :=
    ((LinearMap.ker T).liftQ L ker).comp
      (T.quotKerEquivRange.symm : LinearMap.range T →ₗ[ℝ] V ⧸ LinearMap.ker T)
  have l0T : ∀ w : V, l0 ⟨T w, LinearMap.mem_range_self _ w⟩ = L w := by
    intro w
    have e : T.quotKerEquivRange.symm ⟨T w, LinearMap.mem_range_self _ w⟩ =
        Submodule.Quotient.mk w := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (T.quotKerEquivRange_apply_mk w).symm
    show (LinearMap.ker T).liftQ L ker (T.quotKerEquivRange.symm _) = L w
    rw [e]
    rfl
  have l0b : ∀ y : LinearMap.range T, ‖l0 y‖ ≤ C * ‖y‖ := by
    rintro ⟨y, w, rfl⟩
    rw [l0T w, Real.norm_eq_abs]
    exact hL w
  obtain ⟨g, hg, _⟩ := Real.exists_extension_norm_eq (LinearMap.range T)
    (l0.mkContinuous C l0b)
  obtain ⟨y, hy⟩ : ∃ y : H, ∀ h : H, ⟪y, h⟫_ℝ = g h :=
    ⟨(InnerProductSpace.toDual ℝ H).symm g, fun h => InnerProductSpace.toDual_symm_apply⟩
  set K : Submodule ℝ H := (LinearMap.range T).topologicalClosure with hK
  haveI : CompleteSpace K :=
    (Submodule.isClosed_topologicalClosure (LinearMap.range T)).completeSpace_coe
  have mem : (orthogonalProjection K y : H) ∈ closure (LinearMap.range T : Set H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact (orthogonalProjection K y).2
  obtain ⟨s, hs, slim⟩ := mem_closure_iff_seq_limit.1 mem
  choose u hu using fun n => LinearMap.mem_range.1 (hs n)
  refine ⟨u, orthogonalProjection K y, slim.congr fun n => (hu n).symm, fun v => ?_⟩
  have hTK : T v ∈ K := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ v)
  have h1 := orthogonalProjection_inner_eq_zero (K := K) y (T v) hTK
  rw [inner_sub_left, sub_eq_zero] at h1
  rw [← h1, hy]
  have h2 := hg ⟨T v, LinearMap.mem_range_self _ v⟩
  rw [LinearMap.mkContinuous_apply, l0T] at h2
  exact h2

namespace Atlas

variable {p : M} (A : Atlas p)

/-- The Hilbert space receiving the gradients of smooth functions. -/
abbrev Space : Type := PiLp 2 (fun j : Fin A.n => Lp ℂ 2 (volume.restrict (A.Q j)))

theorem memℒp_grad (j : Fin A.n) {w : M → ℝ} (hw : Smooth w) :
    Memℒp (grad (coord (A.x j) w)) 2 (volume.restrict (A.Q j)) := by
  have := A.finite_Q j
  have hc : ContinuousOn (grad (coord (A.x j) w)) (closedBall (A.z j) (A.r j)) :=
    (hw.gradOn _).mono (A.closedBall_sub j)
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine Memℒp.of_bound ((hc.mono ((A.Q_sub j).trans ball_subset_closedBall)).aestronglyMeasurable
    (A.measurableSet_Q j)) C ?_
  exact (ae_restrict_iff' (A.measurableSet_Q j)).2
    (Eventually.of_forall fun z hz => hC z (ball_subset_closedBall (A.Q_sub j hz)))

theorem mem_target_of_mem_Q {j : Fin A.n} {z : ℂ} (hz : z ∈ A.Q j) :
    z ∈ (chartAt ℂ (A.x j)).target :=
  A.closedBall_sub j (ball_subset_closedBall (A.Q_sub j hz))

instance : CompleteSpace A.Space :=
  inferInstanceAs (CompleteSpace (∀ j : Fin A.n, Lp ℂ 2 (volume.restrict (A.Q j))))

/-- The gradient map into the Hilbert space. -/
def T : smoothFns M →ₗ[ℝ] A.Space where
  toFun w := (WithLp.equiv 2 _).symm fun j => (A.memℒp_grad j w.2).toLp _
  map_add' w w' := by
    refine PiLp.ext fun j => ?_
    show (A.memℒp_grad j (w + w').2).toLp _ =
      (A.memℒp_grad j w.2).toLp _ + (A.memℒp_grad j w'.2).toLp _
    rw [← Memℒp.toLp_add]
    refine Memℒp.toLp_congr _ _ ?_
    refine (ae_restrict_iff' (A.measurableSet_Q j)).2 (Eventually.of_forall fun z hz => ?_)
    exact grad_add (Smooth.diffAt w.2 _ (A.mem_target_of_mem_Q hz))
      (Smooth.diffAt w'.2 _ (A.mem_target_of_mem_Q hz))
  map_smul' c w := by
    refine PiLp.ext fun j => ?_
    show (A.memℒp_grad j (c • w).2).toLp _ = c • (A.memℒp_grad j w.2).toLp _
    rw [← Memℒp.toLp_const_smul]
    refine Memℒp.toLp_congr _ _ ?_
    refine (ae_restrict_iff' (A.measurableSet_Q j)).2 (Eventually.of_forall fun z hz => ?_)
    exact grad_const_smul c (Smooth.diffAt w.2 _ (A.mem_target_of_mem_Q hz))

theorem inner_T (w w' : smoothFns M) :
    ⟪A.T w, A.T w'⟫_ℝ = ∑ j, ∫ z in A.Q j,
      ⟪grad (coord (A.x j) w) z, grad (coord (A.x j) w') z⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪(A.memℒp_grad j w.2).toLp _, (A.memℒp_grad j w'.2).toLp _⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(A.memℒp_grad j w.2).coeFn_toLp, (A.memℒp_grad j w'.2).coeFn_toLp]
    with z h1 h2
  rw [h1, h2]

theorem integrableOn_inner_grad (x : M) {C : Set ℂ} (hC : IsCompact C)
    (hCt : C ⊆ (chartAt ℂ x).target) (w w' : smoothFns M) :
    IntegrableOn (fun z => ⟪grad (coord x w) z, grad (coord x w') z⟫_ℝ) C :=
  (((Smooth.gradOn w.2 x).mono hCt).inner
    ((Smooth.gradOn w'.2 x).mono hCt)).integrableOn_compact hC

theorem integrableOn_Q (j : Fin A.n) (w w' : smoothFns M) :
    IntegrableOn (fun z => ⟪grad (coord (A.x j) w) z, grad (coord (A.x j) w') z⟫_ℝ) (A.Q j) :=
  (integrableOn_inner_grad (A.x j) (isCompact_closedBall _ _) (A.closedBall_sub j) w w').mono_set
    ((A.Q_sub j).trans ball_subset_closedBall)

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- Any chart integral of the Dirichlet density splits along the partition of the surface. -/
theorem integral_decomp (x : M) {W C : Set ℂ} (hW : MeasurableSet W) (hC : IsCompact C)
    (hWC : W ⊆ C) (hCt : C ⊆ (chartAt ℂ x).target) (w w' : smoothFns M) :
    ∫ z in W, ⟪grad (coord x w) z, grad (coord x w') z⟫_ℝ =
      ∑ j, ∫ u in tr x (A.x j) '' A.piece x W j,
        ⟪grad (coord (A.x j) w) u, grad (coord (A.x j) w') u⟫_ℝ := by
  have hWt : W ⊆ (chartAt ℂ x).target := hWC.trans hCt
  have hi : IntegrableOn (fun z => ⟪grad (coord x w) z, grad (coord x w') z⟫_ℝ) W :=
    (integrableOn_inner_grad x hC hCt w w').mono_set hWC
  conv_lhs => rw [← A.iUnion_piece x hWt]
  rw [integral_fintype_iUnion (fun j => A.measurableSet_piece x hW j) (A.disjoint_piece x W)
    (fun j => hi.mono_set (A.piece_sub x W j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hov := A.piece_sub_ov x W j
  have e : ∀ v : smoothFns M, ∀ z ∈ A.piece x W j,
      grad (coord x v) z = grad (fun u => coord (A.x j) v (tr x (A.x j) u)) z := fun v z hz =>
    grad_congr (coord_eventuallyEq _ (hov hz))
  have e' : ∫ z in A.piece x W j, ⟪grad (coord x w) z, grad (coord x w') z⟫_ℝ =
      ∫ z in A.piece x W j, ⟪grad (fun u => coord (A.x j) w (tr x (A.x j) u)) z,
        grad (fun u => coord (A.x j) w' (tr x (A.x j) u)) z⟫_ℝ := by
    refine setIntegral_congr_fun (A.measurableSet_piece x hW j) fun z hz => ?_
    show ⟪grad (coord x w) z, grad (coord x w') z⟫_ℝ = _
    rw [e w z hz, e w' z hz]
  rw [e']
  exact integral_inner_grad_comp (A.measurableSet_piece x hW j)
    (fun z hz => (differentiableOn_tr x (A.x j)).differentiableAt
      ((isOpen_ov _ _).mem_nhds (hov hz)))
    ((injOn_tr _ _).mono hov)
    (fun z hz => Smooth.diffAt w.2 _ (tr_mem (hov hz)).1)
    (fun z hz => Smooth.diffAt w'.2 _ (tr_mem (hov hz)).1)

/-- The energy of any chart set is at most the total energy. -/
theorem energy_le (x : M) {W C : Set ℂ} (hW : MeasurableSet W) (hC : IsCompact C)
    (hWC : W ⊆ C) (hCt : C ⊆ (chartAt ℂ x).target) (w : smoothFns M) :
    ∫ z in W, ‖grad (coord x w) z‖ ^ 2 ≤ ‖A.T w‖ ^ 2 := by
  have h1 : ∫ z in W, ‖grad (coord x w) z‖ ^ 2 =
      ∫ z in W, ⟪grad (coord x w) z, grad (coord x w) z⟫_ℝ := by
    simp only [real_inner_self_eq_norm_sq]
  rw [h1, A.integral_decomp x hW hC hWC hCt w w, ← real_inner_self_eq_norm_sq, A.inner_T]
  refine Finset.sum_le_sum fun j _ => ?_
  refine setIntegral_mono_set (A.integrableOn_Q j w w)
    (Eventually.of_forall fun z => real_inner_self_nonneg)
    (HasSubset.Subset.eventuallyLE ?_)
  exact (A.mapsTo_piece x W j).image_subset

theorem energy_le_ball (i : Fin A.n) (w : smoothFns M) :
    ∫ z in ball (A.z i) (A.r i), ‖grad (coord (A.x i) w) z‖ ^ 2 ≤ ‖A.T w‖ ^ 2 :=
  A.energy_le (A.x i) measurableSet_ball (isCompact_closedBall _ _) ball_subset_closedBall
    (A.closedBall_sub i) w

/-- Pairing with a test function supported in one disc is a single chart integral. -/
theorem inner_T_ext [T2Space M] (i : Fin A.n) (w : smoothFns M) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ ball (A.z i) (A.r i)) (hs : Smooth (ext (A.x i) φ)) :
    ⟪A.T w, A.T ⟨ext (A.x i) φ, hs⟩⟫_ℝ =
      ∫ z in ball (A.z i) (A.r i), ⟪grad (coord (A.x i) w) z, grad φ z⟫_ℝ := by
  set x := A.x i with hx
  set W := ball (A.z i) (A.r i) with hWdef
  have hWt : W ⊆ (chartAt ℂ x).target := ball_subset_closedBall.trans (A.closedBall_sub i)
  have htsub : tsupport φ ⊆ (chartAt ℂ x).target := hsub.trans hWt
  have e0 : ∫ z in W, ⟪grad (coord x w) z, grad φ z⟫_ℝ =
      ∫ z in W, ⟪grad (coord x w) z, grad (coord x (ext x φ)) z⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have ev : coord x (ext x φ) =ᶠ[𝓝 z] φ := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds (hWt hz)] with u hu
      exact coord_ext x φ hu
    show ⟪grad (coord x w) z, grad φ z⟫_ℝ = _
    rw [grad_congr ev]
  rw [e0, A.integral_decomp x measurableSet_ball (isCompact_closedBall _ _)
    ball_subset_closedBall (A.closedBall_sub i) w ⟨ext x φ, hs⟩, A.inner_T]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (A.measurableSet_Q j)
    (A.mapsTo_piece x W j).image_subset fun u hu => ?_
  obtain ⟨huQ, hun⟩ := hu
  have hut : u ∈ (chartAt ℂ (A.x j)).target := A.mem_target_of_mem_Q huQ
  have hqK : (chartAt ℂ (A.x j)).symm u ∉ (chartAt ℂ x).symm '' tsupport φ := by
    rintro ⟨z, hz, e⟩
    apply hun
    have hzt : z ∈ (chartAt ℂ x).target := htsub hz
    have hsj : (chartAt ℂ (A.x j)).symm u ∈ (chartAt ℂ (A.x j)).source :=
      (chartAt ℂ (A.x j)).map_target hut
    have hball : (chartAt ℂ (A.x j)).symm u ∈ A.D j := by
      refine ⟨hsj, ?_⟩
      rw [mem_preimage, (chartAt ℂ (A.x j)).right_inv hut]
      exact A.Q_sub j huQ
    refine ⟨z, ⟨⟨hsub hz, hzt, ?_⟩, fun c => ?_⟩, ?_⟩
    · rw [mem_preimage, e]
      exact hball
    · obtain ⟨k, hk⟩ := mem_iUnion.1 c
      obtain ⟨hlt, hk⟩ := mem_iUnion.1 hk
      apply huQ.2
      refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hlt, A.Q_sub j huQ, ?_⟩⟩
      have := hk.2
      rw [mem_preimage, e] at this
      exact this
    · show chartAt ℂ (A.x j) ((chartAt ℂ x).symm z) = u
      rw [e, (chartAt ℂ (A.x j)).right_inv hut]
  have hK := (isCompact_symm_image x hc htsub).isClosed
  have ev : coord (A.x j) (ext x φ) =ᶠ[𝓝 u] fun _ => (0:ℝ) := by
    have hcont := (chartAt ℂ (A.x j)).continuousAt_symm hut
    filter_upwards [hcont.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hqK)] with v hv
    exact ext_eq_zero hv
  show ⟪grad (coord (A.x j) w) u, grad (coord (A.x j) (ext x φ)) u⟫_ℝ = 0
  rw [grad_zero_of_eventually ev, inner_zero_right]

/-! ### Poincaré inequality -/

/-- Average of a function over the `i`-th disc. -/
def avg (i : Fin A.n) (w : M → ℝ) : ℝ := ⨍ z in ball (A.z i) (A.r i), coord (A.x i) w z

theorem integrableOn_coord (i : Fin A.n) (w : smoothFns M) :
    IntegrableOn (coord (A.x i) w) (ball (A.z i) (A.r i)) :=
  (((Smooth.coordOn w.2 _).mono (A.closedBall_sub i)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem avg_sub (i : Fin A.n) (w w' : smoothFns M) :
    A.avg i ((w - w' : smoothFns M) : M → ℝ) = A.avg i w - A.avg i w' := by
  unfold avg
  rw [average_eq, average_eq, average_eq, ← smul_sub, ← integral_sub (A.integrableOn_coord i w)
    (A.integrableOn_coord i w')]
  rfl

theorem integrableOn_sq (i : Fin A.n) (w : smoothFns M) (c : ℝ) :
    IntegrableOn (fun z => (coord (A.x i) w z - c) ^ 2) (ball (A.z i) (A.r i)) :=
  (((((Smooth.coordOn w.2 _).mono (A.closedBall_sub i)).sub continuousOn_const).pow
    2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem disc_poincare (i : Fin A.n) (w : smoothFns M) :
    ∫ z in ball (A.z i) (A.r i), (coord (A.x i) w z - A.avg i w) ^ 2 ≤
      8 * A.r i ^ 2 * ‖A.T w‖ ^ 2 := by
  refine (poincare_disc (A.hr i)
    (fun z hz => Smooth.diffAt w.2 _ (A.closedBall_sub i hz))
    ((Smooth.gradOn w.2 _).mono (A.closedBall_sub i))).trans ?_
  exact mul_le_mul_of_nonneg_left (A.energy_le_ball i w) (by positivity)

/-- Averages over two overlapping discs differ by at most a multiple of the energy. -/
theorem overlap_bound (i j : Fin A.n) (h : (A.D i ∩ A.D j).Nonempty) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : smoothFns M, (A.avg i w - A.avg j w) ^ 2 ≤ K * ‖A.T w‖ ^ 2 := by
  obtain ⟨q, hqi, hqj⟩ := h
  set a := chartAt ℂ (A.x j) q with ha
  have hat : a ∈ (chartAt ℂ (A.x j)).target := (chartAt ℂ (A.x j)).map_source hqj.1
  have hsa : (chartAt ℂ (A.x j)).symm a = q := (chartAt ℂ (A.x j)).left_inv hqj.1
  have haov : a ∈ ov (A.x j) (A.x i) := ⟨hat, by rw [mem_preimage, hsa]; exact hqi.1⟩
  have htr : tr (A.x j) (A.x i) a = chartAt ℂ (A.x i) q := by
    show chartAt ℂ (A.x i) ((chartAt ℂ (A.x j)).symm a) = _
    rw [hsa]
  have hopen : IsOpen ((ov (A.x j) (A.x i) ∩ tr (A.x j) (A.x i) ⁻¹' ball (A.z i) (A.r i)) ∩
      ball (A.z j) (A.r j)) :=
    ((differentiableOn_tr (A.x j) (A.x i)).continuousOn.isOpen_inter_preimage (isOpen_ov _ _)
      isOpen_ball).inter isOpen_ball
  have hmem : a ∈ (ov (A.x j) (A.x i) ∩ tr (A.x j) (A.x i) ⁻¹' ball (A.z i) (A.r i)) ∩
      ball (A.z j) (A.r j) := ⟨⟨haov, by rw [mem_preimage, htr]; exact hqi.2⟩, hqj.2⟩
  obtain ⟨δ, δ0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
  obtain ⟨K, K0, hK⟩ := exists_change_bound (A.x j) (A.x i) (a := a) (δ := δ)
    (fun z hz => (hδ hz).1.1)
  set Δ := ball a δ with hΔ
  set V := (volume Δ).toReal with hV
  have V0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume a δ0).ne' measure_ball_lt_top.ne
  have Δj : Δ ⊆ ball (A.z j) (A.r j) := fun z hz => (hδ (ball_subset_closedBall hz)).2
  have Δov : Δ ⊆ ov (A.x j) (A.x i) := fun z hz => (hδ (ball_subset_closedBall hz)).1.1
  have Δi : MapsTo (tr (A.x j) (A.x i)) Δ (ball (A.z i) (A.r i)) := fun z hz =>
    (hδ (ball_subset_closedBall hz)).1.2
  refine ⟨(2 * (8 * A.r j ^ 2) + 2 * (K * (8 * A.r i ^ 2))) / V,
    div_nonneg (by positivity) V0.le, fun w => ?_⟩
  set mi := A.avg i w with hmi
  set mj := A.avg j w with hmj
  have : IsFiniteMeasure (volume.restrict Δ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i1 : IntegrableOn (fun z => (coord (A.x j) w z - mj) ^ 2) Δ :=
    (A.integrableOn_sq j w mj).mono_set Δj
  have hcont : ContinuousOn (coord (A.x j) w) (closedBall a δ) :=
    (Smooth.coordOn w.2 _).mono fun z hz => (hδ hz).1.1.1
  have i2 : IntegrableOn (fun z => (coord (A.x j) w z - mi) ^ 2) Δ :=
    (((hcont.sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have b1 : ∫ z in Δ, (coord (A.x j) w z - mj) ^ 2 ≤ 8 * A.r j ^ 2 * ‖A.T w‖ ^ 2 :=
    (setIntegral_mono_set (A.integrableOn_sq j w mj) (Eventually.of_forall fun _ => sq_nonneg _)
      (HasSubset.Subset.eventuallyLE Δj)).trans (A.disc_poincare j w)
  have b2 : ∫ z in Δ, (coord (A.x j) w z - mi) ^ 2 ≤
      K * (8 * A.r i ^ 2 * ‖A.T w‖ ^ 2) := by
    have e : ∫ z in Δ, (coord (A.x j) w z - mi) ^ 2 =
        ∫ z in Δ, (coord (A.x i) w (tr (A.x j) (A.x i) z) - mi) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      show (coord (A.x j) w z - mi) ^ 2 = _
      rw [coord_eq_tr w (Δov hz)]
    rw [e]
    refine (hK (fun u => (coord (A.x i) w u - mi) ^ 2) (ball (A.z i) (A.r i))
      (fun _ => sq_nonneg _) (A.integrableOn_sq i w mi) Δi).trans ?_
    exact mul_le_mul_of_nonneg_left (A.disc_poincare i w) K0
  have main : V * (mi - mj) ^ 2 ≤
      (2 * (8 * A.r j ^ 2) + 2 * (K * (8 * A.r i ^ 2))) * ‖A.T w‖ ^ 2 := by
    have c : ∫ _ in Δ, (mi - mj) ^ 2 = V * (mi - mj) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
    have le : ∫ _ in Δ, (mi - mj) ^ 2 ≤
        ∫ z in Δ, (2 * (coord (A.x j) w z - mj) ^ 2 + 2 * (coord (A.x j) w z - mi) ^ 2) := by
      refine integral_mono (integrable_const _) ((i1.const_mul 2).add (i2.const_mul 2))
        fun z => ?_
      nlinarith [sq_nonneg ((coord (A.x j) w z - mj) + (coord (A.x j) w z - mi))]
    rw [c, integral_add (i1.const_mul 2) (i2.const_mul 2), integral_mul_left,
      integral_mul_left] at le
    have h12 := add_le_add (mul_le_mul_of_nonneg_left b1 (zero_le_two : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left b2 (zero_le_two : (0:ℝ) ≤ 2))
    refine le.trans (h12.trans (le_of_eq ?_))
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ V0, mul_comm ((mi - mj) ^ 2)]
  exact main

/-- All disc averages are controlled relative to the base disc, by connectedness. -/
theorem avg_bound [ConnectedSpace M] (i : Fin A.n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : smoothFns M, (A.avg i w - A.avg A.i0 w) ^ 2 ≤ C * ‖A.T w‖ ^ 2 := by
  classical
  let Good : Fin A.n → Prop := fun i =>
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : smoothFns M, (A.avg i w - A.avg A.i0 w) ^ 2 ≤ C * ‖A.T w‖ ^ 2
  have g0 : Good A.i0 := ⟨0, le_rfl, fun w => by simp⟩
  have step : ∀ i j, Good i → (A.D i ∩ A.D j).Nonempty → Good j := by
    rintro i j ⟨C, C0, hC⟩ h
    obtain ⟨K, K0, hK⟩ := A.overlap_bound i j h
    refine ⟨2 * K + 2 * C, by positivity, fun w => ?_⟩
    have a := hK w
    have b := hC w
    have : (A.avg j w - A.avg A.i0 w) ^ 2 ≤
        2 * (A.avg i w - A.avg j w) ^ 2 + 2 * (A.avg i w - A.avg A.i0 w) ^ 2 := by
      nlinarith [sq_nonneg (A.avg j w - A.avg i w - (A.avg i w - A.avg A.i0 w))]
    nlinarith
  set U : Set M := ⋃ i, ⋃ (_ : Good i), A.D i with hU
  set V : Set M := ⋃ i, ⋃ (_ : ¬ Good i), A.D i with hV
  have Uo : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ => A.isOpen_D i
  have Vo : IsOpen V := isOpen_iUnion fun i => isOpen_iUnion fun _ => A.isOpen_D i
  have disj : ∀ q, q ∈ U → q ∈ V → False := by
    intro q h1 h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    obtain ⟨gi, hi⟩ := mem_iUnion.1 hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 h2
    obtain ⟨gj, hj⟩ := mem_iUnion.1 hj
    exact gj (step i j gi ⟨q, hi, hj⟩)
  have UV : U = Vᶜ := by
    apply Set.Subset.antisymm (fun q h1 h2 => disj q h1 h2)
    intro q hq
    obtain ⟨i, hi⟩ := A.exists_mem_D q
    by_cases g : Good i
    · exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, hi⟩⟩
    · exact absurd (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, hi⟩⟩ : q ∈ V) hq
  have Uc : IsClopen U := ⟨by rw [UV]; exact Vo.isClosed_compl, Uo⟩
  have Ue : U = univ := Uc.eq_univ
    ⟨A.x A.i0, mem_iUnion.2 ⟨A.i0, mem_iUnion.2 ⟨g0, A.x_mem_D _⟩⟩⟩
  by_contra c
  exact disj (A.x i) (Ue ▸ mem_univ _) (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨c, A.x_mem_D i⟩⟩)

/-- The global Poincaré inequality, disc by disc. -/
theorem poincare [ConnectedSpace M] (i : Fin A.n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : smoothFns M,
      ∫ z in ball (A.z i) (A.r i), (coord (A.x i) w z - A.avg A.i0 w) ^ 2 ≤
        C * ‖A.T w‖ ^ 2 := by
  obtain ⟨C, C0, hC⟩ := A.avg_bound i
  set V := (volume (ball (A.z i) (A.r i))).toReal with hV
  refine ⟨16 * A.r i ^ 2 + 2 * V * C, by positivity, fun w => ?_⟩
  have : IsFiniteMeasure (volume.restrict (ball (A.z i) (A.r i))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have i1 := A.integrableOn_sq i w (A.avg i w)
  have i2 := A.integrableOn_sq i w (A.avg A.i0 w)
  have le : ∫ z in ball (A.z i) (A.r i), (coord (A.x i) w z - A.avg A.i0 w) ^ 2 ≤
      ∫ z in ball (A.z i) (A.r i),
        (2 * (coord (A.x i) w z - A.avg i w) ^ 2 + 2 * (A.avg i w - A.avg A.i0 w) ^ 2) := by
    refine integral_mono i2 ((i1.const_mul 2).add (integrable_const _)) fun z => ?_
    nlinarith [sq_nonneg ((coord (A.x i) w z - A.avg i w) - (A.avg i w - A.avg A.i0 w))]
  rw [integral_add (i1.const_mul 2) (integrable_const _), integral_mul_left, setIntegral_const,
    smul_eq_mul, ← hV] at le
  refine le.trans ?_
  have a := A.disc_poincare i w
  have b := hC w
  have V0 : 0 ≤ V := ENNReal.toReal_nonneg
  have b' : V * (2 * (A.avg i w - A.avg A.i0 w) ^ 2) ≤ V * (2 * (C * ‖A.T w‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b zero_le_two) V0
  nlinarith

/-! ### The weak solution -/

theorem closedBall_sub_base :
    closedBall (A.z A.i0) (A.r A.i0) ⊆ (chartAt ℂ p).target := by
  have h := A.closedBall_sub A.i0
  have e : chartAt ℂ (A.x A.i0) = chartAt ℂ p := by rw [A.hx0]
  rwa [e] at h

/-- The source functional of a mean zero density and its bound by the energy. -/
theorem exists_source [ConnectedSpace M] (f : ℂ → ℝ) (hf : Continuous f)
    (hsupp : ∀ z, f z ≠ 0 → z ∈ ball (A.z A.i0) (A.r A.i0)) (h0 : ∫ z, f z = 0) :
    ∃ (L : smoothFns M →ₗ[ℝ] ℝ) (C : ℝ), (∀ w : smoothFns M, L w = ∫ z, f z * coord p w z) ∧
      ∀ w : smoothFns M, |L w| ≤ C * ‖A.T w‖ := by
  have hBt := A.closedBall_sub_base
  have f0 : ∀ z, z ∉ ball (A.z A.i0) (A.r A.i0) → f z = 0 := fun z hz => by
    by_contra c
    exact hz (hsupp z c)
  have fint : ∀ w : smoothFns M, Integrable (fun z => f z * coord p w z) := by
    intro w
    have hc : ContinuousOn (fun z => f z * coord p w z) (closedBall (A.z A.i0) (A.r A.i0)) :=
      hf.continuousOn.mul ((Smooth.coordOn w.2 p).mono hBt)
    refine (hc.integrableOn_compact (isCompact_closedBall _ _)).integrable_of_forall_not_mem_eq_zero
      fun z hz => ?_
    rw [f0 z (fun c => hz (ball_subset_closedBall c)), zero_mul]
  have hfi : Integrable f :=
    (hf.continuousOn.integrableOn_compact
      (isCompact_closedBall (A.z A.i0) (A.r A.i0))).integrable_of_forall_not_mem_eq_zero
      fun z hz => f0 z (fun c => hz (ball_subset_closedBall c))
  have hadd : ∀ w w' : smoothFns M, ∫ z, f z * coord p (w + w' : smoothFns M) z =
      (∫ z, f z * coord p w z) + ∫ z, f z * coord p w' z := by
    intro w w'
    rw [← integral_add (fint w) (fint w')]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact mul_add (f z) (coord p w z) (coord p w' z)
  have hsmul : ∀ (c : ℝ) (w : smoothFns M), ∫ z, f z * coord p (c • w : smoothFns M) z =
      c * ∫ z, f z * coord p w z := by
    intro c w
    rw [← integral_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact mul_left_comm (f z) c (coord p w z)
  obtain ⟨L, hLdef⟩ : ∃ L : smoothFns M →ₗ[ℝ] ℝ,
      ∀ w : smoothFns M, L w = ∫ z, f z * coord p w z :=
    ⟨{ toFun := fun w => ∫ z, f z * coord p w z
       map_add' := hadd
       map_smul' := hsmul }, fun _ => rfl⟩
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (A.z A.i0) (A.r A.i0)).exists_bound_of_continuousOn
    hf.continuousOn
  have Mf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf _ (mem_closedBall_self (A.hr _).le))
  obtain ⟨C0, C00, hC0⟩ := A.poincare A.i0
  have V0 : 0 ≤ (volume (ball (A.z A.i0) (A.r A.i0))).toReal := ENNReal.toReal_nonneg
  refine ⟨L, Mf * Real.sqrt ((volume (ball (A.z A.i0) (A.r A.i0))).toReal * C0), hLdef,
    fun w => ?_⟩
  set B := ball (A.z A.i0) (A.r A.i0) with hB
  set m := A.avg A.i0 w with hm
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have cp : coord (A.x A.i0) (w : M → ℝ) = coord p (w : M → ℝ) := by rw [A.hx0]
  have ui : IntegrableOn (fun z => coord p w z - m) B := by
    rw [← cp]
    exact (A.integrableOn_coord A.i0 w).sub (integrable_const m)
  have ui2 : IntegrableOn (fun z => (coord p w z - m) ^ 2) B := by
    rw [← cp]
    exact A.integrableOn_sq A.i0 w m
  have e1 : L w = ∫ z in B, f z * (coord p w z - m) := by
    have e2 : ∫ z in B, f z * (coord p w z - m) = ∫ z, f z * (coord p w z - m) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [f0 z hz, zero_mul]
    have e3 : (fun z => f z * (coord p w z - m)) = fun z => f z * coord p w z - f z * m := by
      funext z
      ring
    rw [hLdef, e2, e3, integral_sub (fint w) (hfi.mul_const m), integral_mul_right, h0, zero_mul,
      sub_zero]
  have l1 : |L w| ≤ Mf * ∫ z in B, |coord p w z - m| := by
    rw [e1, ← integral_mul_left, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (ui.abs.const_mul Mf) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
    rw [norm_mul, Real.norm_eq_abs (coord p w z - m)]
    exact mul_le_mul_of_nonneg_right (hMf z (ball_subset_closedBall hz)) (abs_nonneg _)
  have l2 : (∫ z in B, |coord p w z - m|) ^ 2 ≤ (volume B).toReal * C0 * ‖A.T w‖ ^ 2 := by
    have sq : (fun z => |coord p w z - m| ^ 2) = fun z => (coord p w z - m) ^ 2 := by
      funext z
      exact sq_abs _
    have cs := sq_integral_le (μ := volume.restrict B) ui.abs (by rw [sq]; exact ui2)
    rw [Measure.restrict_apply_univ, sq] at cs
    have pc := hC0 w
    rw [cp, ← hm] at pc
    rw [mul_assoc]
    exact cs.trans (mul_le_mul_of_nonneg_left pc V0)
  have l3 : ∫ z in B, |coord p w z - m| ≤
      Real.sqrt ((volume B).toReal * C0) * ‖A.T w‖ := by
    have := Real.le_sqrt_of_sq_le l2
    rwa [Real.sqrt_mul (mul_nonneg V0 C00), Real.sqrt_sq (norm_nonneg _)] at this
  rw [mul_assoc]
  exact l1.trans (mul_le_mul_of_nonneg_left l3 Mf0)

/-- **Dirichlet principle.** For a mean zero density `f` supported in the base disc there are
smooth functions whose gradients, and whose values up to constants, converge in `L²` on every
disc to a weak solution of `-Δv = f`. -/
theorem exists_weak_solution [T2Space M] [ConnectedSpace M] (A : Atlas p) (f : ℂ → ℝ)
    (hf : Continuous f) (hsupp : ∀ z, f z ≠ 0 → z ∈ ball (A.z A.i0) (A.r A.i0))
    (h0 : ∫ z, f z = 0) :
    ∃ (v : ℕ → M → ℝ) (a : ℕ → ℝ), (∀ n, Smooth (v n)) ∧
      (∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ∫ z in ball (A.z i) (A.r i),
          ‖grad (coord (A.x i) (v m)) z - grad (coord (A.x i) (v n)) z‖ ^ 2 < ε) ∧
      (∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ∫ z in ball (A.z i) (A.r i),
          ((coord (A.x i) (v m) z - a m) - (coord (A.x i) (v n) z - a n)) ^ 2 < ε) ∧
      (∀ i (φ : ℂ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball (A.z i) (A.r i) →
        Tendsto (fun n => ∫ z in ball (A.z i) (A.r i),
          ⟪grad (coord (A.x i) (v n)) z, grad φ z⟫_ℝ) atTop
          (𝓝 (∫ z, f z * ext (A.x i) φ ((chartAt ℂ p).symm z)))) := by
  obtain ⟨L, C, hLdef, bound⟩ := A.exists_source f hf hsupp h0
  obtain ⟨v, w0, vlim, inner_w0⟩ := exists_riesz_approx A.T L C bound
  have cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖A.T (v m - v n)‖ ^ 2 < ε := by
    intro ε ε0
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 ε0
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 vlim.cauchySeq (Real.sqrt ε) hs
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at this
    calc ‖A.T (v m - v n)‖ ^ 2 < Real.sqrt ε ^ 2 := by
          exact pow_lt_pow_left₀ this (norm_nonneg _) two_ne_zero
      _ = ε := Real.sq_sqrt ε0.le
  refine ⟨fun n => v n, fun n => A.avg A.i0 (v n), fun n => (v n).2, ?_, ?_, ?_⟩
  · intro i ε ε0
    obtain ⟨N, hN⟩ := cauchy ε ε0
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt (le_trans (le_of_eq ?_)
      (A.energy_le_ball i (v m - v n))) (hN m hm n hn)⟩
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ (chartAt ℂ (A.x i)).target :=
      A.closedBall_sub i (ball_subset_closedBall hz)
    show ‖grad (coord (A.x i) (v m)) z - grad (coord (A.x i) (v n)) z‖ ^ 2 = _
    rw [← grad_sub (Smooth.diffAt (v m).2 _ hz') (Smooth.diffAt (v n).2 _ hz')]
    rfl
  · intro i ε ε0
    obtain ⟨C, C0', hC⟩ := A.poincare i
    have ε' : 0 < ε / (C + 1) := div_pos ε0 (by linarith)
    obtain ⟨N, hN⟩ := cauchy _ ε'
    refine ⟨N, fun m hm n hn => ?_⟩
    have e : ∫ z in ball (A.z i) (A.r i), ((coord (A.x i) (v m) z - A.avg A.i0 (v m)) -
          (coord (A.x i) (v n) z - A.avg A.i0 (v n))) ^ 2 =
        ∫ z in ball (A.z i) (A.r i),
          (coord (A.x i) ((v m - v n : smoothFns M) : M → ℝ) z -
            A.avg A.i0 ((v m - v n : smoothFns M) : M → ℝ)) ^ 2 := by
      rw [A.avg_sub]
      refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
      show _ = ((coord (A.x i) (v m) z - coord (A.x i) (v n) z) -
        (A.avg A.i0 (v m) - A.avg A.i0 (v n))) ^ 2
      ring
    rw [e]
    refine lt_of_le_of_lt (hC (v m - v n)) ?_
    have h1 := hN m hm n hn
    have h2 : C * ‖A.T (v m - v n)‖ ^ 2 ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left h1.le C0'
    have h3 : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    exact lt_of_le_of_lt h2 h3
  · intro i φ hφ hc hsub
    have htsub : tsupport φ ⊆ (chartAt ℂ (A.x i)).target :=
      hsub.trans (ball_subset_closedBall.trans (A.closedBall_sub i))
    have hs : Smooth (ext (A.x i) φ) := smooth_ext _ hφ hc htsub
    have lim : Tendsto (fun n => ⟪A.T (v n), A.T ⟨ext (A.x i) φ, hs⟩⟫_ℝ) atTop
        (𝓝 (⟪w0, A.T ⟨ext (A.x i) φ, hs⟩⟫_ℝ)) := vlim.inner tendsto_const_nhds
    rw [inner_w0, hLdef] at lim
    exact lim.congr fun n => A.inner_T_ext i (v n) hφ hc hsub hs

end Atlas

/-- The form of `Atlas.exists_weak_solution` with the atlas as an explicit argument. -/
theorem exists_weak_solution [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ, ℂ) ω M] {p : M}
    (A : Atlas p) (f : ℂ → ℝ) (hf : Continuous f)
    (hsupp : ∀ z, f z ≠ 0 → z ∈ ball (A.z A.i0) (A.r A.i0)) (h0 : ∫ z, f z = 0) :
    ∃ (v : ℕ → M → ℝ) (a : ℕ → ℝ), (∀ n, Smooth (v n)) ∧
      (∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ∫ z in ball (A.z i) (A.r i),
          ‖grad (coord (A.x i) (v m)) z - grad (coord (A.x i) (v n)) z‖ ^ 2 < ε) ∧
      (∀ i, ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        ∫ z in ball (A.z i) (A.r i),
          ((coord (A.x i) (v m) z - a m) - (coord (A.x i) (v n) z - a n)) ^ 2 < ε) ∧
      (∀ i (φ : ℂ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball (A.z i) (A.r i) →
        Tendsto (fun n => ∫ z in ball (A.z i) (A.r i),
          ⟪grad (coord (A.x i) (v n)) z, grad φ z⟫_ℝ) atTop
          (𝓝 (∫ z, f z * ext (A.x i) φ ((chartAt ℂ p).symm z)))) :=
  Atlas.exists_weak_solution A f hf hsupp h0

end ImplicitAtlas.Full.DM.Impl.RiemannDipole
