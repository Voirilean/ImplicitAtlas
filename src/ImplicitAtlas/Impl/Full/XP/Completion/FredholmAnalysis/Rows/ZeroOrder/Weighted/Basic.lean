import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Estimates
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Glue.Basic

/-!
# Compactness of the order zero part on the weighted row

For every realization of the weighted row and every order zero part `Z` of the linearized
operator, the operator `Z.weighted` is compact (Pardon, arXiv:1309.2370v6, §B.5, §C.5).

The operator is determined by its action on representatives.  For a bounded sequence of sources
the core sections and suitably cut off end functions satisfy the hypotheses of the compactness
theorem for a punctured surface with cylindrical ends, the free constants of the bubble ends
converge along a subsequence by finite dimensionality, and far out on the ends the image is
uniformly small because the coefficient decays faster than the weight.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (SmoothOnAll period_le_strip)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (sobolev_sub endSobolev_add endSobolev_sub endSobolev_smul endNorm_add_le endNorm_smul
    endJet_memLp order_pred_one_le)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (word_restrict)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
  (cut cut_bound cut_zero cut_periodic cut_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
  (idx_mono end_mul endSobolev_mono chartSobolev_mono exists_weighted wImg wL wImg_mem
    order_one coreZ_smooth coreZ_bound puncturedCore_target weight_pos Z_smooth Z_decay
    expZ_sobolev chartNorm_ae_zero endNorm_ae_zero)
open scoped ENNReal Topology ContDiff Matrix

/-! ### Compactness through subsequences -/

theorem compact_of_subseq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y)
    (h : ∀ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq (fun n => T (x (φ n)))) : IsCompactOperator T := by
  refine ⟨closure (T '' Metric.closedBall 0 1), ?_, ?_⟩
  · refine IsSeqCompact.isCompact fun y hy => ?_
    have hz : ∀ n : ℕ, ∃ x : X, ‖x‖ ≤ 1 ∧ dist (y n) (T x) < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨z, ⟨x, hx, rfl⟩, hd⟩ :=
        Metric.mem_closure_iff.1 (hy n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨x, by simpa using hx, hd⟩
    choose x hx hd using hz
    obtain ⟨φ, hφ, hc⟩ := h x hx
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
    have h0 : Tendsto (fun n => dist (T (x (φ n))) (y (φ n))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [dist_comm]
      refine (hd (φ n)).le.trans (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right (hφ.id_le n) 1
    have hyt : Tendsto (fun n => y (φ n)) atTop (𝓝 a) := ha.congr_dist h0
    exact ⟨a, isClosed_closure.mem_of_tendsto hyt (Eventually.of_forall fun n => hy (φ n)),
      φ, hφ, hyt⟩
  · refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : X) one_pos) fun x hx => ?_
    exact subset_closure (mem_image_of_mem T hx)

/-! ### Finite pieces of an end -/

/-- The finite piece of length `T + 2` at the start of an end. -/
def piece : EndDirection → ℝ → ℝ → CylinderRegion
  | .positive, N, T => .finite N (N + (T + 2))
  | .negative, N, T => .finite (N - (T + 2)) N

theorem piece_finite (dir : EndDirection) (N T : ℝ) :
    ∃ a b, piece dir N T = CylinderRegion.finite a b := by
  cases dir <;> exact ⟨_, _, rfl⟩

theorem piece_strip (dir : EndDirection) (N T : ℝ) :
    (piece dir N T).strip ⊆ (dir.region N).strip := by
  cases dir
  · exact fun y hy => hy.1
  · exact fun y hy => hy.2

theorem piece_period (dir : EndDirection) (N T : ℝ) :
    (piece dir N T).period ⊆ (dir.region N).period := by
  cases dir
  · rintro y ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2.1⟩
  · rintro y ⟨h0, h1, h2⟩
    exact ⟨h0, h1, h2.2⟩

theorem near_period (dir : EndDirection) (N T : ℝ) :
    {y | (dir.region N).distance y ≤ T + 1} ∩ (dir.region N).period ⊆ (piece dir N T).period := by
  cases dir
  · rintro y ⟨hd, h0, h1, h2⟩
    have hd' : y 1 - N ≤ T + 1 := hd
    have h2' : N ≤ y 1 := h2
    exact ⟨h0, h1, h2', by linarith⟩
  · rintro y ⟨hd, h0, h1, h2⟩
    have hd' : N - y 1 ≤ T + 1 := hd
    have h2' : y 1 ≤ N := h2
    exact ⟨h0, h1, by linarith, h2'⟩

/-- The `L²` norms over the near part of the jet of a function on the end are controlled by its
norm on the finite piece. -/
theorem near_jet {dir : EndDirection} {N T : ℝ} {n : ℕ} (hn : 1 ≤ n) {g : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasEndWeakJet (dir.region N) n g G) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices n) :
    (eLpNorm (G ab) 2 (volume.restrict
        ({y | (dir.region N).distance y ≤ T + 1} ∩ (dir.region N).period))).toReal ≤
      endSobolevNorm (piece dir N T) n g := by
  have hm : Memℒp (G ab) 2 (volume.restrict (piece dir N T).period) :=
    (endJet_memLp hn hG hab).mono_measure
      (Measure.restrict_mono (piece_period dir N T) le_rfl)
  have hJ : HasEndWeakJet (piece dir N T) n g G := fun cd hcd =>
    ⟨word_restrict (dir.region N).isOpen_strip (CylinderRegion.isOpen_strip _)
      (piece_strip dir N T) _ _ _ (hG cd hcd).1,
      lt_of_le_of_lt (lintegral_mono_set (piece_period dir N T)) (hG cd hcd).2⟩
  refine le_trans (ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (near_period dir N T) le_rfl))) ?_
  obtain ⟨a, b, e⟩ := piece_finite dir N T
  rw [e] at hJ hm ⊢
  exact jet_le_finite hJ hab hm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Main

variable {L : LinearizedDatum ι} {k : ℕ} {δb δm : ℝ}
  (hD : L.data.Admissible k δb δm) (hdec : L.endDecay)
  (R : ComparisonRealization L.data k δb δm)

/-! ### The operator is determined by the representatives -/

include hD in
theorem tgtNorm_ae_zero (η θ : TgtTuple L.data) (hm : η - θ ∈ tgtSections L.data k δb δm)
    (h1 : ∀ a, ∀ᵐ y ∂volume.restrict (L.data.puncturedTarget a), η.1 a y = θ.1 a y)
    (h2 : ∀ e, ∀ᵐ y ∂volume.restrict (L.data.endData e).region.strip, η.2 e y = θ.2 e y) :
    tgtNorm L.data k δb δm (η - θ) = 0 := by
  have hn : 1 ≤ k - 1 := order_pred_one_le hD
  have hc : L.data.puncturedSobolevNorm (k - 1) 2 (η - θ).1 = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
    refine chartNorm_ae_zero (hD.isOpen_puncturedCore a) _ ?_
    have hsub : L.data.puncturedCore a ⊆ L.data.puncturedTarget a := fun _ hy =>
      ⟨subset_closure.trans (L.data.S.relCompact_core a).2 hy.1, hy.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h1 a)] with y hy
    show η.1 a y i - θ.1 a y i = 0
    rw [hy, sub_self]
  have he : ∀ e, endSobolevNormVec (L.data.endData e).region (k - 1)
      (tgtWeighted L.data δb δm (η - θ) e) = 0 := by
    intro e
    refine Finset.sum_eq_zero fun i _ => ?_
    refine endNorm_ae_zero (dir := (L.data.endData e).direction)
      (N := (L.data.endData e).start) hn (hm.2.1 e i).1 ?_
    filter_upwards [ae_mono (period_le_strip _ _) (h2 e)] with y hy
    have h3 : (η - θ).2 e y = η.2 e y - θ.2 e y := rfl
    show (Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
      (η - θ).2 e y) i = 0
    rw [h3, hy, sub_self, smul_zero, Pi.zero_apply]
  unfold tgtNorm
  rw [hc, zero_add]
  exact Finset.sum_eq_zero fun e _ => he e

include hD hdec in
theorem weighted_unique (Z : ZeroOrderPart L k δb δm R) (Zw : R.XsW →L[ℝ] R.XtW)
    (hZw : ∀ x s, R.relSW x s → R.relTW (Zw x) (wImg L δb δm s)) : Z.weighted = Zw := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨s, hs⟩ := R.classSW.exists_rep x
  obtain ⟨η, hη⟩ := R.classTW.exists_rep (Z.weighted x)
  have h := Z.actsOnRepresentatives.2.1 x s η hs hη
  have hd : R.relTW (Z.weighted x - Zw x) (η - wImg L δb δm s) := by
    have h' := R.classTW.rel_add _ _ _ _ hη (R.classTW.rel_smul (-1) _ _ (hZw x s hs))
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h'
  have hz : tgtNorm L.data k δb δm (η - wImg L δb δm s) = 0 :=
    tgtNorm_ae_zero hD η (wImg L δb δm s) (R.classTW.rep_mem _ _ hd) (fun a => h.1 a)
      (fun e => h.2 e)
  have h0 : ‖Z.weighted x - Zw x‖ = 0 := by rw [R.classTW.norm_rep _ _ hd, hz]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-! ### The estimate on one end -/

include hD hdec in
theorem end_bound (e : L.data.E) (w : ℝ) :
    ∃ a ν b : ι → ι → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i j, 0 < ν i j) ∧ (∀ i j, 0 ≤ b i j) ∧
      ∀ T : ℝ, ∃ M : ι → ι → ℝ, (∀ i j, 0 ≤ M i j) ∧
        ∀ (c : ι → ℝ) (ρ : PlaneCoord → ι → ℝ),
          IsEndSobolevVec (L.data.endData e).region k ρ →
          (∀ j, IsEndSobolev (L.data.endData e).region k (fun y => chi L.data e w y * c j +
            Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) *
              ρ y j)) →
          ∀ V : ℝ, (∀ j, endSobolevNorm
              (piece (L.data.endData e).direction (L.data.endData e).start T) (k - 1)
              (fun y => chi L.data e w y * c j +
                Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) *
                  ρ y j) ≤ V) →
            endSobolevNormVec (L.data.endData e).region (k - 1) (fun y =>
              Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
                ((L.ends e).Z y *ᵥ (c + Real.exp (-(L.data.endWeight δb δm e) *
                  (L.data.endData e).region.distance y) • ρ y))) ≤
              ∑ i, ∑ j, (|c j| * M i j +
                a i j * Real.exp (-(ν i j) * T) *
                  endSobolevNormVec (L.data.endData e).region k ρ + b i j * V) := by
  have hk : 1 ≤ k := order_one hD
  have hn : 1 ≤ k - 1 := order_pred_one_le hD
  have hnk : k - 1 ≤ k := Nat.sub_le k 1
  set W := L.data.endWeight δb δm e with hWdef
  have hW : 0 < W := weight_pos hD e
  set dir := (L.data.endData e).direction with hdir
  set N := (L.data.endData e).start with hN
  have hreg : (L.data.endData e).region = dir.region N := rfl
  have hU : IsOpen (dir.region N).strip := (dir.region N).isOpen_strip
  have hdist : Continuous (dir.region N).distance := (dir.region N).continuous_distance
  choose C ν hC hν hZ using fun i j => Z_decay hD hdec e i j
  have hν0 : ∀ i j, 0 < ν i j := fun i j => hW.trans (hν i j)
  obtain ⟨hes, Ke, hKe, hKeb⟩ := exp_bound dir N W k
  obtain ⟨Kc, hKc, hKcb⟩ := cut_bound (D := L.data) k
  obtain ⟨Kx, hKx, hKxb⟩ := chi_bound L.data k
  have hZs : ∀ i j, SmoothOnAll (dir.region N).strip (fun y => (L.ends e).Z y i j) :=
    fun i j => Z_smooth e i j
  have hper : ∀ y ∈ (dir.region N).strip, (dir.region N).distance (y + planeDir 0) =
      (dir.region N).distance y ∧ (L.ends e).Z (y + planeDir 0) = (L.ends e).Z y := by
    intro y hy
    have h1 := (dir.region N).distance_add_period y 1
    rw [one_smul] at h1
    exact ⟨h1, (L.ends e).periodicZ y hy⟩
  set E : ι → ι → PlaneCoord → ℝ := fun i j y =>
    Real.exp (W * (dir.region N).distance y) * (L.ends e).Z y i j with hE
  have hEs : ∀ i j, SmoothOnAll (dir.region N).strip (E i j) := fun i j m =>
    (hes m).mul (hZs i j m)
  have hEb : ∀ i j, ∀ m ≤ k, ∀ x ∈ (dir.region N).strip,
      ‖iteratedFDeriv ℝ m (E i j) x‖ ≤ 2 ^ k * Ke * C i j := by
    intro i j m hm x hx
    have hd := distance_pos dir N hx
    have h := prod_bound hU hes (hZs i j) (m := m) hx
      (A := Ke * Real.exp (W * (dir.region N).distance x))
      (B := C i j * Real.exp (-(ν i j) * (dir.region N).distance x))
      (mul_nonneg hKe (Real.exp_pos _).le) (fun l hl => hKeb l (hl.trans hm) x hx)
      (fun l hl => hZ i j l (hl.trans hm) x hx)
    refine h.trans ?_
    have h1 : Real.exp (W * (dir.region N).distance x) *
        Real.exp (-(ν i j) * (dir.region N).distance x) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      nlinarith [hν i j]
    calc (2 : ℝ) ^ m * (Ke * Real.exp (W * (dir.region N).distance x)) *
          (C i j * Real.exp (-(ν i j) * (dir.region N).distance x))
        = (2 ^ m * Ke * C i j) * (Real.exp (W * (dir.region N).distance x) *
            Real.exp (-(ν i j) * (dir.region N).distance x)) := by ring
      _ ≤ (2 ^ m * Ke * C i j) * 1 := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hKe) (hC i j))
      _ ≤ 2 ^ k * Ke * C i j := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two hm) hKe) (hC i j)
  set Bβ : ι → ι → ℝ := fun i j => 2 ^ k * Kx * (2 ^ k * Ke * C i j) with hBβ
  have hBβ0 : ∀ i j, 0 ≤ Bβ i j := fun i j =>
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hKx)
      (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hKe) (hC i j))
  set a0 : ι → ι → ℝ := fun i j => 2 ^ k * Kc * C i j with ha0
  have ha00 : ∀ i j, 0 ≤ a0 i j := fun i j =>
    mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hKc) (hC i j)
  set q : ℝ := ((chartMultiIndices (k - 1)).card : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  refine ⟨fun i j => mulConst (k - 1) * a0 i j * q, ν, fun i j => mulConst (k - 1) * Bβ i j,
    fun i j => mul_nonneg (mul_nonneg (mulConst_nonneg _) (ha00 i j)) hq0, hν0,
    fun i j => mul_nonneg (mulConst_nonneg _) (hBβ0 i j), fun T => ?_⟩
  set β : ι → ι → PlaneCoord → ℝ := fun i j y => chi L.data e T y * E i j y with hβ
  set α : ι → ι → PlaneCoord → ℝ := fun i j y => cut L.data e T y * (L.ends e).Z y i j with hα
  set A : ι → ι → PlaneCoord → ℝ := fun i j y => E i j y - β i j y * chi L.data e w y with hA
  have hβs : ∀ i j, SmoothOnAll (dir.region N).strip (β i j) := fun i j m =>
    (chi_smooth L.data e T _ m).mul (hEs i j m)
  have hβb : ∀ i j, ∀ m ≤ k - 1, ∀ x ∈ (dir.region N).strip,
      ‖iteratedFDeriv ℝ m (β i j) x‖ ≤ Bβ i j := by
    intro i j m hm x hx
    have h := prod_bound hU (chi_smooth L.data e T _) (hEs i j) (m := m) hx (A := Kx)
      (B := 2 ^ k * Ke * C i j) hKx (fun l hl => hKxb e T l (hl.trans (hm.trans hnk)) x)
      (fun l hl => hEb i j l (hl.trans (hm.trans hnk)) x hx)
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (hm.trans hnk)) hKx)
      (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hKe) (hC i j))
  have hβp : ∀ i j, ∀ y ∈ (dir.region N).strip, β i j (y + planeDir 0) = β i j y := by
    intro i j y hy
    simp only [hβ, hE]
    rw [chi_periodic L.data e T y, (hper y hy).1, (hper y hy).2]
  have hαs : ∀ i j, SmoothOnAll (dir.region N).strip (α i j) := fun i j m =>
    (cut_smooth (D := L.data) e T _ m).mul (hZs i j m)
  have hαp : ∀ i j, ∀ y ∈ (dir.region N).strip, α i j (y + planeDir 0) = α i j y := by
    intro i j y hy
    simp only [hα]
    rw [cut_periodic (D := L.data) e T y, (hper y hy).2]
  have hαb : ∀ i j, ∀ m ≤ k - 1, ∀ x ∈ (dir.region N).strip,
      ‖iteratedFDeriv ℝ m (α i j) x‖ ≤ a0 i j * Real.exp (-(ν i j) * T) := by
    intro i j m hm x hx
    by_cases hT : (dir.region N).distance x < T
    · have hO : IsOpen {y | (dir.region N).distance y < T} := isOpen_lt hdist continuous_const
      have hz : EqOn (α i j) 0 {y | (dir.region N).distance y < T} := by
        intro y hy
        have h0 : cut L.data e T y = 0 := cut_zero (D := L.data) e (le_of_lt hy)
        simp only [hα, h0, zero_mul, Pi.zero_apply]
      rw [deriv_zero_of_open hO hz hT, norm_zero]
      exact mul_nonneg (ha00 i j) (Real.exp_pos _).le
    · have h := prod_bound hU (cut_smooth (D := L.data) e T _) (hZs i j) (m := m) hx (A := Kc)
        (B := C i j * Real.exp (-(ν i j) * (dir.region N).distance x)) hKc
        (fun l hl => hKcb e T l (hl.trans (hm.trans hnk)) x)
        (fun l hl => hZ i j l (hl.trans (hm.trans hnk)) x hx)
      refine h.trans ?_
      have h1 : Real.exp (-(ν i j) * (dir.region N).distance x) ≤ Real.exp (-(ν i j) * T) := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (not_lt.1 hT) (hν0 i j).le)
      calc (2 : ℝ) ^ m * Kc * (C i j * Real.exp (-(ν i j) * (dir.region N).distance x))
          ≤ 2 ^ k * Kc * (C i j * Real.exp (-(ν i j) * T)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
              (hm.trans hnk)) hKc) (mul_le_mul_of_nonneg_left h1 (hC i j))
              (mul_nonneg (hC i j) (Real.exp_pos _).le)
              (mul_nonneg (pow_nonneg zero_le_two _) hKc)
        _ = a0 i j * Real.exp (-(ν i j) * T) := by
            simp only [ha0]
            ring
  have hχ : IsEndSobolev (dir.region N) (k - 1) (chi L.data e w) := chi_sobolev L.data hn e w
  have hAs : ∀ i j, IsEndSobolev (dir.region N) (k - 1) (A i j) := by
    intro i j
    have h1 : IsEndSobolev (dir.region N) (k - 1) (E i j) :=
      endSobolev_mono hnk (expZ_sobolev hD hdec e i j)
    have h2 := end_mul hn (hβs i j) (hBβ0 i j) (hβb i j) (hβp i j) hχ
    exact endSobolev_sub hn h1 h2
  refine ⟨fun i j => endSobolevNorm (dir.region N) (k - 1) (A i j),
    fun i j => ENNReal.toReal_nonneg, fun c ρ hρ hfd V hV => ?_⟩
  set fd : ι → PlaneCoord → ℝ := fun j y => chi L.data e w y * c j +
    Real.exp (-W * (dir.region N).distance y) * ρ y j with hfddef
  refine Finset.sum_le_sum fun i _ => ?_
  have hid : (fun y => (Real.exp (W * (dir.region N).distance y) •
        ((L.ends e).Z y *ᵥ (c + Real.exp (-W * (dir.region N).distance y) • ρ y))) i) =
      fun y => ∑ j, (c j * A i j y + α i j y * ρ y j + β i j y * fd j y) := by
    funext y
    have h1 : Real.exp (W * (dir.region N).distance y) *
        Real.exp (-W * (dir.region N).distance y) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Pi.add_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hA, hα, hβ, hE, hfddef, chi]
    linear_combination (cut L.data e T y * (L.ends e).Z y i j * ρ y j) * h1
  have hρn : ∀ j, IsEndSobolev (dir.region N) (k - 1) (fun y => ρ y j) :=
    fun j => endSobolev_mono hnk (hρ j)
  have hfdn : ∀ j, IsEndSobolev (dir.region N) (k - 1) (fd j) :=
    fun j => endSobolev_mono hnk (hfd j)
  have h1 : ∀ j, IsEndSobolev (dir.region N) (k - 1) (fun y => c j * A i j y) :=
    fun j => endSobolev_smul hn (c j) (hAs i j)
  have h2 : ∀ j, IsEndSobolev (dir.region N) (k - 1) (fun y => α i j y * ρ y j) := fun j =>
    end_mul hn (hαs i j) (mul_nonneg (ha00 i j) (Real.exp_pos _).le) (hαb i j) (hαp i j) (hρn j)
  have h3 : ∀ j, IsEndSobolev (dir.region N) (k - 1) (fun y => β i j y * fd j y) := fun j =>
    end_mul hn (hβs i j) (hBβ0 i j) (hβb i j) (hβp i j) (hfdn j)
  have h12 : ∀ j, IsEndSobolev (dir.region N) (k - 1)
      (fun y => c j * A i j y + α i j y * ρ y j) := fun j => endSobolev_add hn (h1 j) (h2 j)
  show endSobolevNorm (dir.region N) (k - 1) (fun y =>
    (Real.exp (W * (dir.region N).distance y) •
      ((L.ends e).Z y *ᵥ (c + Real.exp (-W * (dir.region N).distance y) • ρ y))) i) ≤ _
  rw [hid]
  refine (end_sum_le hn Finset.univ (fun j y => c j * A i j y + α i j y * ρ y j +
    β i j y * fd j y) (fun j _ => endSobolev_add hn (h12 j) (h3 j))).2.trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine (endNorm_add_le hn (h12 j) (h3 j)).trans (add_le_add ?_ ?_)
  · refine (endNorm_add_le hn (h1 j) (h2 j)).trans (add_le_add ?_ ?_)
    · exact (endNorm_smul hn (c j) (hAs i j)).le
    · refine (end_mul_le hn (hαs i j) (mul_nonneg (ha00 i j) (Real.exp_pos _).le)
        (hαb i j) (hρn j)).trans ?_
      have h4 : endSobolevNorm (dir.region N) (k - 1) (fun y => ρ y j) ≤
          q * endSobolevNormVec (L.data.endData e).region k ρ :=
        (end_order_le hn hnk (hρ j)).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => endSobolevNorm (dir.region N) k (fun y => ρ y j))
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)) hq0)
      refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg (mulConst_nonneg _)
        (mul_nonneg (ha00 i j) (Real.exp_pos _).le))).trans_eq ?_
      ring
  · obtain ⟨-, G, hG⟩ := hfdn j
    have hPm : MeasurableSet {y | (dir.region N).distance y ≤ T + 1} :=
      (isClosed_le hdist continuous_const).measurableSet
    refine end_mul_est hn (hβs i j) (hBβ0 i j) (hβb i j) hG _ hPm ?_ (fun cd hcd => ?_)
    · intro x _ hx m _
      have hx' : T + 1 < (dir.region N).distance x := not_le.1 hx
      have hO : IsOpen {y | T + 1 < (dir.region N).distance y} :=
        isOpen_lt continuous_const hdist
      have hz : EqOn (β i j) 0 {y | T + 1 < (dir.region N).distance y} := by
        intro y hy
        have h0 : chi L.data e T y = 0 := chi_zero L.data e (le_of_lt hy)
        simp only [hβ, h0, zero_mul, Pi.zero_apply]
      rw [deriv_zero_of_open hO hz hx', norm_zero]
    · exact (near_jet hn hG hcd).trans (hV j)

/-! ### Cauchy subsequences of the images -/

include hD hdec in
theorem subseq_cauchy (Zw : R.XsW →L[ℝ] R.XtW)
    (hZw : ∀ x s, R.relSW x s → R.relTW (Zw x) (wImg L δb δm s))
    (x : ℕ → R.XsW) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => Zw (x (φ n))) := by
  have hk : 1 ≤ k := order_one hD
  have hn : 1 ≤ k - 1 := order_pred_one_le hD
  have hnk : k - 1 ≤ k := Nat.sub_le k 1
  choose s hs using fun n => R.classSW.exists_rep (x n)
  have hsc : ∀ n, s n ∈ srcSections L.data k δb δm := fun n => R.classSW.rep_mem _ _ (hs n)
  have hsn : ∀ n, srcNorm L.data k (s n) ≤ 1 := fun n => by
    rw [← R.classSW.norm_rep _ _ (hs n)]
    exact hx n
  have hvec : ∀ (r : CylinderRegion) (m : ℕ) (f : PlaneCoord → ι → ℝ),
      0 ≤ endSobolevNormVec r m f := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hchart : ∀ (U : Set PlaneCoord) (m : ℕ) (f : PlaneCoord → ι → ℝ),
      0 ≤ chartSobolevNormVec U m 2 f := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsum : ∀ n (e : L.data.E), 0 ≤ (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e) := fun n e =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hvec _ _ _)
  have hcore : ∀ n, L.data.puncturedSobolevNorm k 2 (s n).1 ≤ 1 := fun n =>
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hsum n e)) (hsn n)
  have hend : ∀ n e, (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e) ≤ 1 := by
    intro n e
    refine le_trans ?_ (hsn n)
    refine le_trans (Finset.single_le_sum (f := fun e => (∑ i, |(s n).2.1 e i|) +
      endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e)) (fun e _ => hsum n e)
      (Finset.mem_univ e)) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hchart _ _ _)
  have hc1 : ∀ n e i, |(s n).2.1 e i| ≤ 1 := fun n e i =>
    (Finset.single_le_sum (f := fun i => |(s n).2.1 e i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_right (hvec _ _ _)).trans (hend n e))
  have hρ1 : ∀ n e, endSobolevNormVec (L.data.endData e).region k ((s n).2.2 e) ≤ 1 := fun n e =>
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hend n e)
  have hcol : ∀ e : L.data.E, ∃ w : ℝ,
      (L.data.endData e).collar = (L.data.endData e).region.collarStrip w := by
    intro e
    obtain ⟨w, -, -, -, -, hcol, -⟩ := (hD.ends e).collar_gluing
    exact ⟨w, hcol⟩
  choose w hw using hcol
  set f : ℕ → L.data.E → PlaneCoord → ι → ℝ := fun n e y =>
    chi L.data e (w e) y • (s n).2.1 e +
      Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) •
        (s n).2.2 e y with hf
  have hfi : ∀ n e i, (fun y => f n e y i) = fun y => chi L.data e (w e) y * (s n).2.1 e i +
      Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) *
        (s n).2.2 e y i := fun _ _ _ => rfl
  have hfend : ∀ e : L.data.E, ∃ Bf : ℝ, ∀ n,
      IsEndSobolevVec (L.data.endData e).region k (f n e) ∧
        endSobolevNormVec (L.data.endData e).region k (f n e) ≤ Bf := by
    intro e
    set dir := (L.data.endData e).direction
    set N := (L.data.endData e).start
    set W := L.data.endWeight δb δm e with hWdef
    have hW : 0 < W := weight_pos hD e
    obtain ⟨hes, Ke, hKe, hKeb⟩ := exp_bound dir N (-W) k
    have heb : ∀ m ≤ k, ∀ y ∈ (dir.region N).strip,
        ‖iteratedFDeriv ℝ m (fun z => Real.exp (-W * (dir.region N).distance z)) y‖ ≤ Ke := by
      intro m hm y hy
      refine (hKeb m hm y hy).trans (mul_le_of_le_one_right hKe (Real.exp_le_one_iff.2 ?_))
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg hW.le (distance_pos dir N hy).le)
    have hep : ∀ y ∈ (dir.region N).strip,
        Real.exp (-W * (dir.region N).distance (y + planeDir 0)) =
          Real.exp (-W * (dir.region N).distance y) := by
      intro y _
      have h1 := (dir.region N).distance_add_period y 1
      rw [one_smul] at h1
      rw [h1]
    have hχ : IsEndSobolev (dir.region N) k (chi L.data e (w e)) :=
      chi_sobolev L.data hk e (w e)
    refine ⟨∑ _i : ι, (endSobolevNorm (dir.region N) k (chi L.data e (w e)) +
      mulConst k * Ke), fun n => ?_⟩
    have hρ : ∀ i, IsEndSobolev (dir.region N) k (fun y => (s n).2.2 e y i) :=
      fun i => (hsc n).2.2.1 e i
    have h1 : ∀ i, IsEndSobolev (dir.region N) k
        (fun y => (s n).2.1 e i * chi L.data e (w e) y) :=
      fun i => endSobolev_smul hk _ hχ
    have h2 : ∀ i, IsEndSobolev (dir.region N) k
        (fun y => Real.exp (-W * (dir.region N).distance y) * (s n).2.2 e y i) :=
      fun i => end_mul hk hes hKe heb hep (hρ i)
    have e1 : ∀ i, (fun y => f n e y i) = fun y => (s n).2.1 e i * chi L.data e (w e) y +
        Real.exp (-W * (dir.region N).distance y) * (s n).2.2 e y i := by
      intro i
      rw [hfi]
      funext y
      rw [mul_comm ((s n).2.1 e i)]
      rfl
    refine ⟨fun i => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · rw [e1]
      exact endSobolev_add hk (h1 i) (h2 i)
    · rw [e1]
      refine (endNorm_add_le hk (h1 i) (h2 i)).trans (add_le_add ?_ ?_)
      · refine (endNorm_smul hk _ hχ).le.trans ?_
        exact mul_le_of_le_one_left ENNReal.toReal_nonneg (hc1 n e i)
      · refine (end_mul_le hk hes hKe heb (hρ i)).trans ?_
        refine mul_le_of_le_one_right (mul_nonneg (mulConst_nonneg _) hKe) ?_
        exact (Finset.single_le_sum (f := fun i => endSobolevNorm (dir.region N) k
          (fun y => (s n).2.2 e y i)) (fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_univ i)).trans (hρ1 n e)
  choose Bf hBf using hfend
  set C : ℝ := 1 + ∑ e, |Bf e| with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hfb : ∀ n e, endSobolevNormVec (L.data.endData e).region k (f n e) ≤ C := fun n e =>
    ((hBf e n).2.trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun e => |Bf e|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ e)).trans (le_add_of_nonneg_left zero_le_one))
  have hcomp : ∀ n (e : L.data.E), ∀ᵐ y ∂(volume.restrict (L.data.endData e).collar),
      (s n).1 (L.data.endData e).chartIdx ((L.data.endData e).change y) =
        ((L.data.endData e).srcFrame y).mulVec (f n e y) := by
    intro n e
    have hm : MeasurableSet (L.data.endData e).collar := by
      rw [hw e]
      exact ((L.data.endData e).region.isOpen_collarStrip (w e)).measurableSet
    filter_upwards [(hsc n).2.2.2 e, ae_restrict_mem hm] with y hy hmem
    rw [hy]
    have h1 : chi L.data e (w e) y = 1 := by
      rw [hw e] at hmem
      exact chi_one L.data e (le_of_lt hmem.2)
    have h2 : srcEndExpr L.data δb δm (s n) e y = f n e y := by
      simp only [srcEndExpr, hf, h1, one_smul]
    rw [h2]
  obtain ⟨φ, hφ, hcoreC, hendC⟩ := Glue.proved ι L.data k δb δm hD (fun n => (s n).1) f C
    (fun n => (hsc n).1) (fun n e => (hBf e n).1) hcomp (fun n => (hcore n).trans hC1) hfb
  have hcb : ∀ n, (fun e : L.data.E => (s (φ n)).2.1 e) ∈
      Metric.closedBall (0 : L.data.E → ι → ℝ) 1 := by
    intro n
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun e =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact hc1 _ _ _
  obtain ⟨cinf, -, ψ, hψ, hct⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hcb
  refine ⟨φ ∘ ψ, hφ.comp hψ, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
  choose a ν b ha hν hb hM using fun e : L.data.E => end_bound hD hdec e (w e)
  have htail : Tendsto (fun T : ℝ => ∑ e : L.data.E, ∑ i, ∑ j,
      a e i j * Real.exp (-(ν e i j) * T) * 2) atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℝ => ∑ e : L.data.E, ∑ i, ∑ j,
        a e i j * Real.exp (-(ν e i j) * T) * 2) atTop
        (𝓝 (∑ _e : L.data.E, ∑ _i : ι, ∑ _j : ι, (0 : ℝ))) := by
      refine tendsto_finset_sum _ fun e _ => tendsto_finset_sum _ fun i _ =>
        tendsto_finset_sum _ fun j _ => ?_
      have h1 : Tendsto (fun T : ℝ => Real.exp (-(ν e i j) * T)) atTop (𝓝 0) := by
        have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (hν e i j))
        refine h2.congr fun T => ?_
        simp only [Function.comp_apply, id, neg_mul]
      have h3 := (h1.const_mul (a e i j)).mul_const 2
      simpa only [mul_zero, zero_mul] using h3
    simpa only [Finset.sum_const_zero] using h
  obtain ⟨T, hT⟩ := (htail.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))).exists
  choose M hM0 hMb using fun e => hM e T
  have hKa : ∀ a : L.data.A, ∃ K : ℝ, 0 ≤ K ∧ ∀ g : PlaneCoord → ι → ℝ,
      IsChartSobolevVec (L.data.puncturedCore a) (k - 1) 2 g →
        chartSobolevNormVec (L.data.puncturedCore a) (k - 1) 2 (fun y => L.coreZ a y *ᵥ g y) ≤
          K * chartSobolevNormVec (L.data.puncturedCore a) (k - 1) 2 g := by
    intro a
    refine chartVec_mul_le (hD.isOpen_puncturedCore a) hn (M := L.coreZ a)
      (fun i j m => (coreZ_smooth hD a i j m).mono (puncturedCore_target a)) (fun i j => ?_)
    obtain ⟨K, hK, h⟩ := coreZ_bound hD a i j
    exact ⟨K, hK, fun m hm y hy => h m (hm.trans hnk) y hy⟩
  choose Ka hKa0 hKab using hKa
  set Kco : ℝ := ∑ a, Ka a with hKco
  have hKco0 : 0 ≤ Kco := Finset.sum_nonneg fun a _ => hKa0 a
  set S1 : ℝ := ∑ e : L.data.E, ∑ i, ∑ j, M e i j with hS1
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hM0 e i j
  set S2 : ℝ := ∑ e : L.data.E, ∑ i, ∑ j, b e i j with hS2
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hb e i j
  set δc : ℝ := ε / (4 * (S1 + 1)) with hδc
  set δV : ℝ := ε / (4 * (S2 + 1)) with hδV
  set δP : ℝ := ε / (4 * (Kco + 1)) with hδP
  have hδc0 : 0 < δc := div_pos hε (by linarith)
  have hδV0 : 0 < δV := div_pos hε (by linarith)
  have hδP0 : 0 < δP := div_pos hε (by linarith)
  have small : ∀ S δ : ℝ, 0 ≤ S → δ = ε / (4 * (S + 1)) → S * δ ≤ ε / 4 := by
    intro S δ hS hδ
    have h1 : (0 : ℝ) < S + 1 := by linarith
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have upward : ∀ Q : ℕ → ℕ → Prop, (∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → Q i j) →
      ∀ᶠ N : ℕ in atTop, ∀ i j, N ≤ i → N ≤ j → Q i j := by
    rintro Q ⟨N, hN⟩
    exact eventually_atTop.2 ⟨N, fun N' hN' i j hi hj => hN i j (hN'.trans hi) (hN'.trans hj)⟩
  have evP := upward (fun i j => L.data.puncturedSobolevNorm (k - 1) 2
      ((s (φ (ψ i))).1 - (s (φ (ψ j))).1) < δP) (by
    obtain ⟨N, hN⟩ := hcoreC δP hδP0
    exact ⟨N, fun i j hi hj => hN _ _ (hi.trans (hψ.id_le i)) (hj.trans (hψ.id_le j))⟩)
  have evV : ∀ e : L.data.E, ∀ᶠ N : ℕ in atTop, ∀ i j, N ≤ i → N ≤ j →
      endSobolevNormVec (piece (L.data.endData e).direction (L.data.endData e).start T) (k - 1)
        (f (φ (ψ i)) e - f (φ (ψ j)) e) < δV := by
    intro e
    refine upward _ ?_
    obtain ⟨a', b', hab⟩ := piece_finite (L.data.endData e).direction (L.data.endData e).start T
    have hsub : (CylinderRegion.finite a' b').strip ⊆ (L.data.endData e).region.strip := by
      rw [← hab]
      exact piece_strip _ _ _
    obtain ⟨N, hN⟩ := hendC e a' b' hsub δV hδV0
    refine ⟨N, fun i j hi hj => ?_⟩
    rw [hab]
    exact hN _ _ (hi.trans (hψ.id_le i)) (hj.trans (hψ.id_le j))
  have evc : ∀ᶠ N : ℕ in atTop, ∀ i j, N ≤ i → N ≤ j → ∀ (e : L.data.E) (l : ι),
      |(s (φ (ψ i))).2.1 e l - (s (φ (ψ j))).2.1 e l| < δc := by
    have h : ∀ (e : L.data.E) (l : ι), ∀ᶠ N : ℕ in atTop, ∀ i j, N ≤ i → N ≤ j →
        |(s (φ (ψ i))).2.1 e l - (s (φ (ψ j))).2.1 e l| < δc := by
      intro e l
      refine upward _ ?_
      have h1 : Tendsto (fun n => (s (φ (ψ n))).2.1 e l) atTop (𝓝 (cinf e l)) :=
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hct e) l
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h1.cauchySeq δc hδc0
      exact ⟨N, fun i j hi hj => by simpa only [Real.dist_eq] using hN i hi j hj⟩
    filter_upwards [eventually_all.2 fun e => eventually_all.2 fun l => h e l] with N hN
    exact fun i j hi hj e l => hN e l i j hi hj
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((evP.and (eventually_all.2 evV)).and evc)
  refine ⟨N0, fun i hi j hj => ?_⟩
  obtain ⟨⟨hP, hV⟩, hc⟩ := hN0 N0 le_rfl
  have hPij := hP i j hi hj
  have hVij := fun e => hV e i j hi hj
  have hcij := hc i j hi hj
  set m := φ (ψ i) with hm
  set m' := φ (ψ j) with hm'
  have hrel : R.relTW (Zw (x m) - Zw (x m')) (wImg L δb δm (s m) - wImg L δb δm (s m')) := by
    have h := R.classTW.rel_add _ _ _ _ (hZw _ _ (hs m))
      (R.classTW.rel_smul (-1) _ _ (hZw _ _ (hs m')))
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  show dist (Zw (x m)) (Zw (x m')) < ε
  rw [dist_eq_norm, R.classTW.norm_rep _ _ hrel]
  set η := wImg L δb δm (s m) - wImg L δb δm (s m') with hη
  have hcoreB : L.data.puncturedSobolevNorm (k - 1) 2 η.1 ≤ Kco * δP := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hPij.le hKco0)
    rw [hKco, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    set g : PlaneCoord → ι → ℝ := fun y => (s m).1 a y - (s m').1 a y with hg
    have e1 : η.1 a = fun y => L.coreZ a y *ᵥ g y := by
      funext y
      show L.coreZ a y *ᵥ (s m).1 a y - L.coreZ a y *ᵥ (s m').1 a y = _
      rw [hg, Matrix.mulVec_sub]
    have hgs : IsChartSobolevVec (L.data.puncturedCore a) (k - 1) 2 g := fun l =>
      sobolev_sub (hD.isOpen_puncturedCore a) (chartSobolev_mono hnk ((hsc m).1.2 a l))
        (chartSobolev_mono hnk ((hsc m').1.2 a l))
    rw [e1]
    refine (hKab a g hgs).trans (mul_le_mul_of_nonneg_left ?_ (hKa0 a))
    exact Finset.single_le_sum (f := fun a => chartSobolevNormVec (L.data.puncturedCore a)
      (k - 1) 2 (((s m).1 - (s m').1) a)) (fun _ _ => hchart _ _ _) (Finset.mem_univ a)
  have hendB : ∀ e : L.data.E, endSobolevNormVec (L.data.endData e).region (k - 1)
      (tgtWeighted L.data δb δm η e) ≤
        ∑ i, ∑ j, (δc * M e i j + a e i j * Real.exp (-(ν e i j) * T) * 2 + b e i j * δV) := by
    intro e
    set c : ι → ℝ := (s m).2.1 e - (s m').2.1 e with hcdef
    set ρ : PlaneCoord → ι → ℝ := fun y => (s m).2.2 e y - (s m').2.2 e y with hρdef
    have e1 : tgtWeighted L.data δb δm η e = fun y =>
        Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
          ((L.ends e).Z y *ᵥ (c + Real.exp (-(L.data.endWeight δb δm e) *
            (L.data.endData e).region.distance y) • ρ y)) := by
      funext y
      show Real.exp (L.data.endWeight δb δm e * (L.data.endData e).region.distance y) •
        ((L.ends e).Z y *ᵥ srcEndExpr L.data δb δm (s m) e y -
          (L.ends e).Z y *ᵥ srcEndExpr L.data δb δm (s m') e y) = _
      rw [← Matrix.mulVec_sub]
      congr 2
      simp only [srcEndExpr, hcdef, hρdef, smul_sub]
      abel
    have hρ1s : ∀ n l, IsEndSobolev (L.data.endData e).region k (fun y => (s n).2.2 e y l) :=
      fun n l => (hsc n).2.2.1 e l
    have hρs : IsEndSobolevVec (L.data.endData e).region k ρ := fun l =>
      endSobolev_sub (dir := (L.data.endData e).direction) (N := (L.data.endData e).start) hk
        (hρ1s m l) (hρ1s m' l)
    have hρb : endSobolevNormVec (L.data.endData e).region k ρ ≤ 2 := by
      have h : endSobolevNormVec (L.data.endData e).region k ρ ≤
          endSobolevNormVec (L.data.endData e).region k ((s m).2.2 e) +
            endSobolevNormVec (L.data.endData e).region k ((s m').2.2 e) := by
        unfold endSobolevNormVec
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => ?_
        have e2 : (fun y => ρ y l) =
            fun y => (s m).2.2 e y l + (-1) * (s m').2.2 e y l := by
          funext y
          rw [neg_one_mul, ← sub_eq_add_neg]
          rfl
        have h2 := endSobolev_smul (dir := (L.data.endData e).direction)
          (N := (L.data.endData e).start) hk (-1) (hρ1s m' l)
        have h3 := endNorm_add_le (dir := (L.data.endData e).direction)
          (N := (L.data.endData e).start) hk (hρ1s m l) h2
        have h4 := endNorm_smul (dir := (L.data.endData e).direction)
          (N := (L.data.endData e).start) hk (-1) (hρ1s m' l)
        rw [abs_neg, abs_one, one_mul] at h4
        rw [e2]
        exact h3.trans_eq (congrArg _ h4)
      exact h.trans (by linarith [hρ1 m e, hρ1 m' e])
    have e3 : ∀ l, (fun y => chi L.data e (w e) y * c l +
        Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) *
          ρ y l) = fun y => (f m e - f m' e) y l := by
      intro l
      funext y
      simp only [hcdef, hρdef, hf, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hfd : ∀ l, IsEndSobolev (L.data.endData e).region k (fun y =>
        chi L.data e (w e) y * c l +
          Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) *
            ρ y l) := by
      intro l
      rw [e3]
      exact endSobolev_sub (dir := (L.data.endData e).direction)
        (N := (L.data.endData e).start) hk ((hBf e m).1 l) ((hBf e m').1 l)
    have hV' : ∀ l, endSobolevNorm
        (piece (L.data.endData e).direction (L.data.endData e).start T) (k - 1)
        (fun y => chi L.data e (w e) y * c l +
          Real.exp (-(L.data.endWeight δb δm e) * (L.data.endData e).region.distance y) *
            ρ y l) ≤ δV := by
      intro l
      rw [e3]
      exact le_trans (Finset.single_le_sum (f := fun l => endSobolevNorm
        (piece (L.data.endData e).direction (L.data.endData e).start T) (k - 1)
        (fun y => (f m e - f m' e) y l)) (fun _ _ => ENNReal.toReal_nonneg)
        (Finset.mem_univ l)) (hVij e).le
    rw [e1]
    refine (hMb e c ρ hρs hfd δV hV').trans
      (Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => ?_)
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · exact mul_le_mul_of_nonneg_right (hcij e j').le (hM0 e i' j')
    · exact mul_le_mul_of_nonneg_left hρb
        (mul_nonneg (ha e i' j') (Real.exp_pos _).le)
  have htot : tgtNorm L.data k δb δm η ≤ Kco * δP + (S1 * δc +
      (∑ e : L.data.E, ∑ i, ∑ j, a e i j * Real.exp (-(ν e i j) * T) * 2) + S2 * δV) := by
    refine add_le_add hcoreB ((Finset.sum_le_sum fun e _ => hendB e).trans_eq ?_)
    rw [hS1, hS2]
    simp only [Finset.sum_add_distrib, Finset.sum_mul, mul_comm δc]
  have h1 := small Kco δP hKco0 hδP
  have h2 := small S1 δc hS10 hδc
  have h3 := small S2 δV hS20 hδV
  linarith

end Main

theorem proved :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ),
      L.data.Admissible k δb δm → L.endDecay →
      ∀ R : ComparisonRealization L.data k δb δm,
        ∀ Z : ZeroOrderPart L k δb δm R, IsCompactOperator Z.weighted := by
  intro ι _ _ L k δb δm hD hdec R Z
  obtain ⟨Zw, hZw⟩ := exists_weighted hD hdec R
  rw [weighted_unique hD hdec R Z Zw hZw]
  exact compact_of_subseq Zw (subseq_cauchy hD hdec R Zw hZw)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted
