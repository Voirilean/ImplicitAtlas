import ImplicitAtlas.Impl.Full.GW.VerticalModel.Analysis

/-!
Card XT3_GW_VERTICAL_MODEL.

A real vector space which is realised by finitely many continuous `W^{k,p}` chart functions,
faithfully and closedly under pointwise limits, is a Banach space for the sum of the chart
norms.  Both the source and the target of the vertical operator are instances.
-/

noncomputable section

namespace ImplicitAtlas.Full.GW.Vertical.Impl

open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra

/-- A faithful and closed realisation of `M` by chart functions. -/
structure ChartFamily (M κ : Type) [AddCommGroup M] [Module ℝ M]
    (D : κ → Set PlaneCoord) (m : ℕ) (q : ℝ≥0∞) where
  isOpen : ∀ c, IsOpen (D c)
  exp : IsSobolevExponent q
  T : M →ₗ[ℝ] (κ → PlaneCoord → ℝ)
  sob : ∀ v c, IsChartSobolev (D c) m q (T v c)
  cont : ∀ v c, ContinuousOn (T v c) (D c)
  inj : ∀ v, (∀ c, Set.EqOn (T v c) 0 (D c)) → v = 0
  closed : ∀ (v : ℕ → M) (g : κ → PlaneCoord → ℝ), (∀ c, IsChartSobolev (D c) m q (g c)) →
    (∀ c, ContinuousOn (g c) (D c)) →
    (∀ c, ∀ x ∈ D c, Tendsto (fun n => T (v n) c x) atTop (𝓝 (g c x))) →
    ∃ w : M, ∀ c, Set.EqOn (T w c) (g c) (D c)

namespace ChartFamily

variable {M κ : Type} [AddCommGroup M] [Module ℝ M] [Fintype κ] {D : κ → Set PlaneCoord}
  {m : ℕ} {q : ℝ≥0∞} (F : ChartFamily M κ D m q)

/-- The sum of the chart norms. -/
def size (v : M) : ℝ := ∑ c, chartSobolevNorm (D c) m q (F.T v c)

theorem size_zero : F.size 0 = 0 := by
  unfold size
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_zero]
  exact chartNorm_zero (D c) (F.isOpen c) m q F.exp

theorem size_add (v w : M) : F.size (v + w) ≤ F.size v + F.size w := by
  unfold size
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [map_add]
  exact chartNorm_add_le (D c) (F.isOpen c) m q F.exp (F.T v c) (F.T w c) (F.sob v c)
    (F.sob w c)

theorem size_smul (r : ℝ) (v : M) : F.size (r • v) = |r| * F.size v := by
  unfold size
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [F.T.map_smul]
  exact chartNorm_smul (D c) (F.isOpen c) m q F.exp r (F.T v c) (F.sob v c)

theorem size_neg (v : M) : F.size (-v) = F.size v := by
  rw [← neg_one_smul ℝ v, F.size_smul]
  simp

theorem eq_zero_of_size (v : M) (h : F.size v = 0) : v = 0 := by
  refine F.inj v fun c => ?_
  have h0 : chartSobolevNorm (D c) m q (F.T v c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun c => chartSobolevNorm (D c) m q (F.T v c))
      fun _ _ => ENNReal.toReal_nonneg).1 h c (Finset.mem_univ c)
  have h1 := (chartNorm_eq_zero_iff (D c) (F.isOpen c) m q F.exp _ (F.sob v c)).1 h0
  exact Measure.eqOn_open_of_ae_eq h1 (F.isOpen c) (F.cont v c) continuousOn_const

/-- The norm on `M`. -/
def group : NormedAddCommGroup M :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := F.size
      map_zero' := F.size_zero
      add_le' := F.size_add
      neg' := F.size_neg
      eq_zero_of_map_eq_zero' := F.eq_zero_of_size }

/-- The real normed space structure on `M`. -/
def space : @NormedSpace ℝ M _ F.group.toSeminormedAddCommGroup :=
  letI := F.group
  { (‹Module ℝ M› : Module ℝ M) with
    norm_smul_le := fun r v => by
      show F.size (r • v) ≤ ‖r‖ * F.size v
      rw [Real.norm_eq_abs]
      exact (F.size_smul r v).le }

theorem complete (hm : ChartSobolevPointwiseCondition m 0 q) :
    @CompleteSpace M F.group.toUniformSpace := by
  letI := F.group
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_
  have dist_size : ∀ x y : M, dist x y = F.size (x - y) := fun x y => dist_eq_norm x y
  have cau : ∀ c, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
      chartSobolevNorm (D c) m q (fun x => F.T (v i) c x - F.T (v j) c x) < ε := by
    intro c ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hv ε hε
    refine ⟨N, fun i j hi hj => lt_of_le_of_lt ?_ (hN i hi j hj)⟩
    rw [dist_size]
    have e : (fun x => F.T (v i) c x - F.T (v j) c x) = F.T (v i - v j) c := by
      rw [map_sub]
      rfl
    rw [e]
    exact Finset.single_le_sum (f := fun c => chartSobolevNorm (D c) m q (F.T (v i - v j) c))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ c)
  have lim : ∀ c, ∃ g : PlaneCoord → ℝ, IsChartSobolev (D c) m q g ∧ ContinuousOn g (D c) ∧
      (∀ x ∈ D c, Tendsto (fun n => F.T (v n) c x) atTop (𝓝 (g x))) ∧
      Tendsto (fun n => chartSobolevNorm (D c) m q (fun x => F.T (v n) c x - g x)) atTop
        (𝓝 0) := fun c =>
    sobolev_cauchy_limit (F.isOpen c) F.exp hm (fun n => F.T (v n) c)
      (fun n => F.sob _ c) (fun n => F.cont _ c) (cau c)
  choose g g1 g2 g3 g4 using lim
  obtain ⟨w, hw⟩ := F.closed v g g1 g2 g3
  refine ⟨w, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have e : (fun n => ‖v n - w‖) =
      fun n => ∑ c, chartSobolevNorm (D c) m q (fun x => F.T (v n) c x - g c x) := by
    funext n
    show F.size (v n - w) = _
    unfold size
    refine Finset.sum_congr rfl fun c _ => chartSobolevNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (F.isOpen c).measurableSet] with x hx
    rw [map_sub]
    show F.T (v n) c x - F.T w c x = F.T (v n) c x - g c x
    rw [hw c hx]
  rw [e]
  simpa using tendsto_finset_sum (Finset.univ : Finset κ) fun c _ => g4 c

end ChartFamily

end ImplicitAtlas.Full.GW.Vertical.Impl
