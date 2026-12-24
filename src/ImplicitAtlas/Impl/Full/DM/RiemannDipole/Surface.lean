import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Planar

/-!
# Chart transitions, test functions and finite disc atlases on a Riemann surface

Public names used by the regularity and gluing argument: `ov`, `tr`, `isOpen_ov`,
`differentiableOn_tr`, `coord`, `Smooth`, `ext`, `smooth_ext`, `exists_change_bound`,
`Atlas`, `exists_atlas`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Metric Set Filter

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.RiemannDipole

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Domain of the transition from the chart at `x` to the chart at `y`. -/
def ov (x y : M) : Set ℂ := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source

/-- Transition from the chart at `x` to the chart at `y`. -/
def tr (x y : M) (z : ℂ) : ℂ := chartAt ℂ y ((chartAt ℂ x).symm z)

theorem isOpen_ov (x y : M) : IsOpen (ov x y) :=
  (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ y).open_source

theorem tr_mem {x y : M} {z : ℂ} (hz : z ∈ ov x y) : tr x y z ∈ ov y x := by
  refine ⟨(chartAt ℂ y).map_source hz.2, ?_⟩
  show (chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z)) ∈ (chartAt ℂ x).source
  rw [(chartAt ℂ y).left_inv hz.2]
  exact (chartAt ℂ x).map_target hz.1

theorem tr_tr {x y : M} {z : ℂ} (hz : z ∈ ov x y) : tr y x (tr x y z) = z := by
  show chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z))) = z
  rw [(chartAt ℂ y).left_inv hz.2]
  exact (chartAt ℂ x).right_inv hz.1

theorem injOn_tr (x y : M) : InjOn (tr x y) (ov x y) :=
  LeftInvOn.injOn (f₁' := tr y x) fun _ hz => tr_tr hz

theorem differentiableOn_tr [IsManifold 𝓘(ℂ, ℂ) ω M] (x y : M) :
    DifferentiableOn ℂ (tr x y) (ov x y) := by
  have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z => chartAt ℂ y ((chartAt ℂ x).symm z)) (ov x y) :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (H := ℂ) (x := y)).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (H := ℂ) (x := x)).mono
        inter_subset_left) (fun z hz => hz.2)
  exact h1.contDiffOn.differentiableOn le_top

theorem contDiffOn_tr [IsManifold 𝓘(ℂ, ℂ) ω M] (x y : M) :
    ContDiffOn ℝ ∞ (tr x y) (ov x y) :=
  ((differentiableOn_tr x y).contDiffOn (n := ∞) (isOpen_ov x y)).restrict_scalars ℝ

/-- A function on the surface read in the chart at `x`. -/
def coord (x : M) (w : M → ℝ) (z : ℂ) : ℝ := w ((chartAt ℂ x).symm z)

/-- Smoothness of a real function on the surface, chart by chart. -/
def Smooth (w : M → ℝ) : Prop := ∀ x : M, ContDiffOn ℝ ∞ (coord x w) (chartAt ℂ x).target

/-- The vector space of smooth functions. -/
def smoothFns (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] : Submodule ℝ (M → ℝ) where
  carrier := {w | Smooth w}
  add_mem' ha hb x := (ha x).add (hb x)
  zero_mem' _ := contDiffOn_const
  smul_mem' c _ hw x := (hw x).const_smul c

/-- Extension by zero of a test function living in the chart at `x`. -/
def ext (x : M) (φ : ℂ → ℝ) : M → ℝ :=
  (chartAt ℂ x).source.indicator fun q => φ (chartAt ℂ x q)

theorem coord_ext (x : M) (φ : ℂ → ℝ) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    coord x (ext x φ) z = φ z := by
  show (chartAt ℂ x).source.indicator (fun q => φ (chartAt ℂ x q)) ((chartAt ℂ x).symm z) = φ z
  rw [indicator_of_mem ((chartAt ℂ x).map_target hz)]
  exact congrArg φ ((chartAt ℂ x).right_inv hz)

theorem ext_eq_zero {x : M} {φ : ℂ → ℝ} {q : M} (h : q ∉ (chartAt ℂ x).symm '' tsupport φ) :
    ext x φ q = 0 := by
  by_cases hq : q ∈ (chartAt ℂ x).source
  · show (chartAt ℂ x).source.indicator (fun q => φ (chartAt ℂ x q)) q = 0
    rw [indicator_of_mem hq]
    refine image_eq_zero_of_nmem_tsupport fun hc => h ⟨_, hc, ?_⟩
    exact (chartAt ℂ x).left_inv hq
  · exact indicator_of_not_mem hq _

theorem isCompact_symm_image (x : M) {φ : ℂ → ℝ} (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (chartAt ℂ x).target) :
    IsCompact ((chartAt ℂ x).symm '' tsupport φ) :=
  IsCompact.image_of_continuousOn hc ((chartAt ℂ x).continuousOn_symm.mono hsub)

theorem smooth_ext [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M] (x : M) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (chartAt ℂ x).target) : Smooth (ext x φ) := by
  intro y z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hq : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source
  · have hz' : z ∈ ov y x := ⟨hz, hq⟩
    have ev : coord y (ext x φ) =ᶠ[𝓝 z] fun w => φ (tr y x w) := by
      filter_upwards [(isOpen_ov y x).mem_nhds hz'] with w hw
      exact indicator_of_mem (s := (chartAt ℂ x).source) hw.2 (fun q => φ (chartAt ℂ x q))
    exact (hφ.contDiffAt.comp z
      ((contDiffOn_tr y x).contDiffAt ((isOpen_ov y x).mem_nhds hz'))).congr_of_eventuallyEq ev
  · have hK := (isCompact_symm_image x hc hsub).isClosed
    have hqK : (chartAt ℂ y).symm z ∉ (chartAt ℂ x).symm '' tsupport φ := by
      rintro ⟨u, hu, e⟩
      exact hq (e ▸ (chartAt ℂ x).map_target (hsub hu))
    have ev : coord y (ext x φ) =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      have hcont := (chartAt ℂ y).continuousAt_symm hz
      filter_upwards [hcont.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hqK)] with w hw
      exact ext_eq_zero hw
    exact contDiffAt_const.congr_of_eventuallyEq ev

theorem coord_eq_tr {x y : M} (w : M → ℝ) {z : ℂ} (hz : z ∈ ov x y) :
    coord x w z = coord y w (tr x y z) := by
  show w ((chartAt ℂ x).symm z) =
    w ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z)))
  rw [(chartAt ℂ y).left_inv hz.2]

theorem coord_eventuallyEq {x y : M} (w : M → ℝ) {z : ℂ} (hz : z ∈ ov x y) :
    coord x w =ᶠ[𝓝 z] fun u => coord y w (tr x y u) := by
  filter_upwards [(isOpen_ov x y).mem_nhds hz] with u hu using coord_eq_tr w hu

/-- Integrals transform boundedly under chart transitions on compactly contained discs. -/
theorem exists_change_bound [IsManifold 𝓘(ℂ, ℂ) ω M] (x y : M) {a : ℂ} {δ : ℝ}
    (h : closedBall a δ ⊆ ov x y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : ℂ → ℝ) (t : Set ℂ), (∀ w, 0 ≤ g w) → IntegrableOn g t →
      MapsTo (tr x y) (ball a δ) t → ∫ z in ball a δ, g (tr x y z) ≤ K * ∫ w in t, g w := by
  have hS : IsCompact (tr x y '' closedBall a δ) :=
    (isCompact_closedBall a δ).image_of_continuousOn
      ((differentiableOn_tr x y).continuousOn.mono h)
  have hSsub : tr x y '' closedBall a δ ⊆ ov y x := by
    rintro _ ⟨z, hz, rfl⟩
    exact tr_mem (h hz)
  have hd : ContinuousOn (deriv (tr y x)) (ov y x) :=
    (((differentiableOn_tr y x).analyticOnNhd (isOpen_ov y x)).deriv).continuousOn
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hd.mono hSsub)
  refine ⟨C ^ 2, sq_nonneg _, fun g t g0 gi mt => ?_⟩
  have W : ball a δ ⊆ ov x y := ball_subset_closedBall.trans h
  have es : tr x y '' ball a δ = ov y x ∩ tr y x ⁻¹' ball a δ := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨tr_mem (W hz), by rw [mem_preimage, tr_tr (W hz)]; exact hz⟩
    · rintro ⟨h1, h2⟩
      exact ⟨tr y x w, h2, tr_tr h1⟩
  have so : IsOpen (tr x y '' ball a δ) := by
    rw [es]
    exact (differentiableOn_tr y x).continuousOn.isOpen_inter_preimage (isOpen_ov y x)
      isOpen_ball
  have sov : tr x y '' ball a δ ⊆ ov y x :=
    (image_subset _ ball_subset_closedBall).trans hSsub
  have back : tr y x '' (tr x y '' ball a δ) = ball a δ := by
    rw [image_image]
    exact (image_congr fun z hz => tr_tr (W hz)).trans (image_id' _)
  have key := integral_image_holomorphic (ψ := tr y x) so.measurableSet
    (fun z hz => (differentiableOn_tr y x).differentiableAt ((isOpen_ov y x).mem_nhds (sov hz)))
    ((injOn_tr y x).mono sov) (fun w => g (tr x y w))
  rw [back] at key
  rw [key]
  have st : tr x y '' ball a δ ⊆ t := mt.image_subset
  have gs : IntegrableOn (fun w => C ^ 2 * g w) (tr x y '' ball a δ) :=
    (gi.mono_set st).const_mul _
  refine le_trans (integral_mono_of_nonneg
    (Eventually.of_forall fun w => mul_nonneg (Complex.normSq_nonneg _) (g0 _)) gs ?_) ?_
  · refine (ae_restrict_iff' so.measurableSet).2 (Eventually.of_forall fun w hw => ?_)
    have e : tr x y (tr y x w) = w := tr_tr (sov hw)
    simp only [e]
    refine mul_le_mul_of_nonneg_right ?_ (g0 w)
    rw [Complex.normSq_eq_abs]
    have := hC w (image_subset _ ball_subset_closedBall hw)
    rw [Complex.norm_eq_abs] at this
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) this 2
  · rw [integral_mul_left]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_set gi (Eventually.of_forall g0) (HasSubset.Subset.eventuallyLE st))
      (sq_nonneg _)

/-- A finite cover of the surface by coordinate discs, one of them centred at `p`. -/
structure Atlas (p : M) where
  n : ℕ
  x : Fin n → M
  r : Fin n → ℝ
  i0 : Fin n
  hx0 : x i0 = p
  hr : ∀ i, 0 < r i
  hsub : ∀ i, closedBall (chartAt ℂ (x i) (x i)) (2 * r i) ⊆ (chartAt ℂ (x i)).target
  cover : ∀ q : M, ∃ i, q ∈ (chartAt ℂ (x i)).source ∧
    chartAt ℂ (x i) q ∈ ball (chartAt ℂ (x i) (x i)) (r i)

theorem exists_atlas [CompactSpace M] (p : M) : Nonempty (Atlas p) := by
  classical
  have h : ∀ q : M, ∃ r > 0, closedBall (chartAt ℂ q q) (2 * r) ⊆ (chartAt ℂ q).target := by
    intro q
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (chartAt ℂ q).open_target _ (mem_chart_target ℂ q)
    exact ⟨ε / 4, by linarith, (closedBall_subset_ball (by linarith)).trans hε⟩
  choose r r0 hr using h
  let D : M → Set M := fun q =>
    (chartAt ℂ q).source ∩ (chartAt ℂ q) ⁻¹' ball (chartAt ℂ q q) (r q)
  have Dn : ∀ q, D q ∈ 𝓝 q := fun q =>
    inter_mem ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))
      (((chartAt ℂ q).continuousAt (mem_chart_source ℂ q)).preimage_mem_nhds
        (ball_mem_nhds _ (r0 q)))
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover D (fun q _ => Dn q)
  let s : Finset M := insert p t
  refine ⟨{ n := s.card
            x := fun i => (s.equivFin.symm i).1
            r := fun i => r (s.equivFin.symm i).1
            i0 := s.equivFin ⟨p, Finset.mem_insert_self _ _⟩
            hx0 := by simp
            hr := fun i => r0 _
            hsub := fun i => hr _
            cover := fun q => ?_ }⟩
  obtain ⟨q0, hq0, hh⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  refine ⟨s.equivFin ⟨q0, Finset.mem_insert_of_mem hq0⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hh

namespace Atlas

variable {p : M} (A : Atlas p)

/-- Centre of the `i`-th disc in its chart. -/
def z (i : Fin A.n) : ℂ := chartAt ℂ (A.x i) (A.x i)

theorem closedBall_sub (i : Fin A.n) :
    closedBall (A.z i) (A.r i) ⊆ (chartAt ℂ (A.x i)).target :=
  (closedBall_subset_closedBall (by linarith [A.hr i])).trans (A.hsub i)

/-- The `i`-th disc on the surface. -/
def D (i : Fin A.n) : Set M :=
  (chartAt ℂ (A.x i)).source ∩ chartAt ℂ (A.x i) ⁻¹' ball (A.z i) (A.r i)

theorem isOpen_D (i : Fin A.n) : IsOpen (A.D i) :=
  (chartAt ℂ (A.x i)).continuousOn.isOpen_inter_preimage (chartAt ℂ (A.x i)).open_source
    isOpen_ball

theorem exists_mem_D (q : M) : ∃ i, q ∈ A.D i := A.cover q

theorem x_mem_D (i : Fin A.n) : A.x i ∈ A.D i :=
  ⟨mem_chart_source ℂ (A.x i), mem_ball_self (A.hr i)⟩

/-- Chart image of the part of the `i`-th disc not already covered by earlier discs. -/
def Q (i : Fin A.n) : Set ℂ :=
  ball (A.z i) (A.r i) \
    ⋃ j, ⋃ (_ : j < i), (ball (A.z i) (A.r i) ∩ (chartAt ℂ (A.x i)).symm ⁻¹' A.D j)

theorem Q_sub (i : Fin A.n) : A.Q i ⊆ ball (A.z i) (A.r i) := diff_subset

theorem measurableSet_Q (i : Fin A.n) : MeasurableSet (A.Q i) := by
  refine measurableSet_ball.diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_)
  exact (((chartAt ℂ (A.x i)).continuousOn_symm.mono
    (ball_subset_closedBall.trans (A.closedBall_sub i))).isOpen_inter_preimage isOpen_ball
      (A.isOpen_D j)).measurableSet

theorem finite_Q (i : Fin A.n) : IsFiniteMeasure (volume.restrict (A.Q i)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono (A.Q_sub i)).trans_lt measure_ball_lt_top⟩

/-- The part of the chart set `W` at `x` lying over the `j`-th piece of the partition. -/
def piece (x : M) (W : Set ℂ) (j : Fin A.n) : Set ℂ :=
  (W ∩ ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' A.D j)) \
    ⋃ k, ⋃ (_ : k < j), ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' A.D k)

theorem piece_sub (x : M) (W : Set ℂ) (j : Fin A.n) : A.piece x W j ⊆ W :=
  diff_subset.trans inter_subset_left

theorem piece_sub_ov (x : M) (W : Set ℂ) (j : Fin A.n) : A.piece x W j ⊆ ov x (A.x j) :=
  fun _ hz => ⟨hz.1.2.1, hz.1.2.2.1⟩

theorem measurableSet_piece (x : M) {W : Set ℂ} (hW : MeasurableSet W) (j : Fin A.n) :
    MeasurableSet (A.piece x W j) := by
  have op : ∀ k, IsOpen ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' A.D k) := fun k =>
    (chartAt ℂ x).isOpen_inter_preimage_symm (A.isOpen_D k)
  exact (hW.inter (op j).measurableSet).diff
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (op k).measurableSet)

theorem iUnion_piece (x : M) {W : Set ℂ} (hW : W ⊆ (chartAt ℂ x).target) :
    ⋃ j, A.piece x W j = W := by
  classical
  apply Set.Subset.antisymm (iUnion_subset fun j => A.piece_sub x W j)
  intro z hz
  have ne : (Finset.univ.filter fun j => (chartAt ℂ x).symm z ∈ A.D j).Nonempty := by
    obtain ⟨i, hi⟩ := A.exists_mem_D ((chartAt ℂ x).symm z)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  set j := (Finset.univ.filter fun j => (chartAt ℂ x).symm z ∈ A.D j).min' ne with hj
  have hmem : (chartAt ℂ x).symm z ∈ A.D j :=
    (Finset.mem_filter.1 (Finset.min'_mem _ ne)).2
  refine mem_iUnion.2 ⟨j, ⟨hz, hW hz, hmem⟩, fun c => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 c
  obtain ⟨hlt, hk⟩ := mem_iUnion.1 hk
  have hk' : k ∈ Finset.univ.filter fun j => (chartAt ℂ x).symm z ∈ A.D j :=
    Finset.mem_filter.2 ⟨Finset.mem_univ k, hk.2⟩
  have : j ≤ k := Finset.min'_le _ _ hk'
  exact absurd hlt (not_lt.2 this)

theorem disjoint_piece (x : M) (W : Set ℂ) : Pairwise (Function.onFun Disjoint (A.piece x W)) := by
  have key : ∀ j k : Fin A.n, j < k → Disjoint (A.piece x W j) (A.piece x W k) := by
    intro j k hjk
    refine Set.disjoint_left.2 fun z h1 h2 => h2.2 ?_
    exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hjk, h1.1.2⟩⟩
  intro j k hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key j k h
  · exact (key k j h).symm

theorem mapsTo_piece (x : M) (W : Set ℂ) (j : Fin A.n) :
    MapsTo (tr x (A.x j)) (A.piece x W j) (A.Q j) := by
  intro z hz
  have hD : (chartAt ℂ x).symm z ∈ A.D j := hz.1.2.2
  refine ⟨hD.2, fun c => hz.2 ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 c
  obtain ⟨hlt, hk⟩ := mem_iUnion.1 hk
  refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hlt, hz.1.2.1, ?_⟩⟩
  have e : (chartAt ℂ (A.x j)).symm (tr x (A.x j) z) = (chartAt ℂ x).symm z :=
    (chartAt ℂ (A.x j)).left_inv hD.1
  have := hk.2
  rw [mem_preimage, e] at this
  exact this

end Atlas
end ImplicitAtlas.Full.DM.Impl.RiemannDipole
