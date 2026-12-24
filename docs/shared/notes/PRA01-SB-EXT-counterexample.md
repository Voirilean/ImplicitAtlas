# PRA01-SB-EXT: 锁定目标为假 (INVALID_STATEMENT)

## 问题
目标 `verify_PRA01_SB_EXT` 只假设差分 Cauchy:
`chartSobolevNormVec W k p (fun x => u m x - u n x) < ε`, 没有假设每个 `u n` 本身在
`W^{k,p}_loc(U)` 中。`chartSobolevNorm` 对不在 `W^{k,p}` 的函数取值 `(⊤).toReal = 0`,
所以该假设不能推出任何正则性。

## 反例
`ι = Unit`, `k = 0`, `p = 2`, `U = univ`, 常值序列 `u n x = ‖x‖⁻¹`。
- 假设平凡成立: `u m - u n = 0`。
- 结论要求的 `F`: 在环域 `1/(n+2) < ‖x‖ < 1` 上 `‖x‖⁻¹ ∈ L²`, 故 `F = ‖x‖⁻¹` a.e.,
  从而在单位球上 a.e. 相等; 但同时 `F ∈ L²(ball 0 1)`, 而 `‖x‖⁻¹ ∉ L²` (二维)。矛盾。

## 建议修法 (论文 B.1.6 本意: 空间内的 Cauchy 列)
增加前提
`(hu : ∀ n, ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U → IsChartSobolevVec W k p (u n))`。
父卡 PRA01-SB 用到本引理时, 序列本来就是 Sobolev 截面, 该前提可直接给出。

## Lean 证明 (已在远程节点编译通过)
```lean
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-! Refutation of the locked target of PRA01-SB-EXT: the Cauchy hypothesis only constrains the
differences `u m - u n`, and `chartSobolevNorm` takes the junk value `0` outside `W^{k,p}`.
Counterexample: `k = 0`, `p = 2`, `U = univ`, the constant sequence `u n = ‖x‖⁻¹`. -/

open MeasureTheory Filter Metric
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra

noncomputable section

private def sing (x : PlaneCoord) : ℝ := ‖x‖⁻¹

private theorem sing_measurable : Measurable sing := measurable_norm.inv

private theorem memL_of_jet {W : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev W 0 2 f) : Memℒp f 2 (volume.restrict W) := by
  obtain ⟨G, hG⟩ := hf
  have h := hG (0, 0) (by simp [chartMultiIndices])
  have h1 : f =ᵐ[volume.restrict W] G (0, 0) := h.1
  exact h.2.ae_eq h1.symm

private theorem jet_of_memL {W : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : Memℒp f 2 (volume.restrict W)) : IsChartSobolev W 0 2 f := by
  refine ⟨fun _ => f, fun ab hab => ?_⟩
  have h0 : ab = (0, 0) := by
    simp [chartMultiIndices] at hab
    exact Prod.ext (by omega) (by omega)
  subst h0
  exact ⟨show f =ᵐ[volume.restrict W] f from EventuallyEq.rfl, hf⟩

private theorem not_memL_sing : ¬ Memℒp sing 2 (volume.restrict (ball (0 : PlaneCoord) 1)) := by
  intro h
  have hint := h.integrable_sq
  have hfin := hint.lintegral_lt_top
  set r : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j with hr
  set A : ℕ → Set PlaneCoord := fun j => ball 0 (r j) \ closedBall 0 (r (j + 1)) with hA
  have rpos : ∀ j, 0 < r j := fun j => by simp only [hr]; positivity
  have rsucc : ∀ j, r (j + 1) = r j / 2 := fun j => by simp only [hr, pow_succ]; ring
  have ranti : ∀ i j, i ≤ j → r j ≤ r i := fun i j hij => by
    simp only [hr]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have hmeas : ∀ j, MeasurableSet (A j) := fun j => measurableSet_ball.diff measurableSet_closedBall
  have hsub : (⋃ j, A j) ⊆ ball (0 : PlaneCoord) 1 := by
    refine Set.iUnion_subset fun j x hx => ?_
    have h1 : r j ≤ 1 := by simpa [hr] using ranti 0 j (Nat.zero_le _)
    exact ball_subset_ball h1 hx.1
  have hdis : ∀ i j, i < j → Disjoint (A i) (A j) := fun i j hij => by
    refine Set.disjoint_left.2 fun x hi hj => hi.2 ?_
    exact ball_subset_closedBall (ball_subset_ball (ranti (i + 1) j hij) hj.1)
  have hpair : Pairwise (Function.onFun Disjoint A) := fun i j hij => by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hdis i j h
    · exact (hdis j i h).symm
  set V : ℝ≥0∞ := volume (ball (0 : PlaneCoord) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hdim : Module.finrank ℝ PlaneCoord = 2 := finrank_euclideanSpace_fin
  have hvol : ∀ j, volume (A j) = ENNReal.ofReal (r j ^ 2 - r (j + 1) ^ 2) * V := by
    intro j
    have hle : closedBall (0 : PlaneCoord) (r (j + 1)) ⊆ ball 0 (r j) :=
      closedBall_subset_ball (by rw [rsucc]; linarith [rpos j])
    have htop : volume (closedBall (0 : PlaneCoord) (r (j + 1))) ≠ ⊤ :=
      measure_closedBall_lt_top.ne
    simp only [hA]
    rw [measure_diff hle measurableSet_closedBall.nullMeasurableSet htop,
      Measure.addHaar_ball volume (0 : PlaneCoord) (rpos j).le,
      Measure.addHaar_closedBall volume (0 : PlaneCoord) (rpos (j + 1)).le, hdim, ← hV,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.sub_mul]
    intro _ _
    exact measure_ball_lt_top.ne
  have hlow : ∀ j, ENNReal.ofReal (3 / 4) * V ≤
      ∫⁻ x in A j, ENNReal.ofReal (sing x ^ 2) := by
    intro j
    have hb : ∀ x ∈ A j, ENNReal.ofReal ((r j)⁻¹ ^ 2) ≤ ENNReal.ofReal (sing x ^ 2) := by
      intro x hx
      have h1 : ‖x‖ < r j := by simpa using hx.1
      have h2 : r (j + 1) < ‖x‖ := by
        have := hx.2
        simpa [not_le] using this
      have hx0 : 0 < ‖x‖ := (rpos (j + 1)).trans h2
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.2 (rpos j).le) ?_ 2)
      exact inv_anti₀ hx0 h1.le
    have hc : ∫⁻ _ in A j, ENNReal.ofReal ((r j)⁻¹ ^ 2) = ENNReal.ofReal (3 / 4) * V := by
      rw [setLIntegral_const, hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have := (rpos j).ne'
      rw [rsucc]
      field_simp
      ring
    rw [← hc]
    exact setLIntegral_mono' (hmeas j) hb
  have htop : ∫⁻ x in ⋃ j, A j, ENNReal.ofReal (sing x ^ 2) = ⊤ := by
    rw [lintegral_iUnion hmeas hpair]
    refine top_le_iff.1 (le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum hlow))
    refine (ENNReal.tsum_const_eq_top_of_ne_zero (mul_ne_zero ?_ hV0)).symm
    simp
  exact absurd ((lintegral_mono_set hsub).trans_lt hfin) (by rw [htop]; simp)

/-- The negation of the locked statement, instantiated at `ι = Unit`. -/
theorem not_PRA01_SB_EXT :
    ¬ (∀ (U : Set PlaneCoord) (_ : IsOpen U) (k : ℕ) (p : ℝ≥0∞) (_ : IsSobolevExponent p)
        (u : ℕ → PlaneCoord → Unit → ℝ)
        (_ : ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U → ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
            chartSobolevNormVec W k p (fun x => u m x - u n x) < ε),
        ∃ F : PlaneCoord → Unit → ℝ, ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
          IsChartSobolevVec W k p F ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            chartSobolevNormVec W k p (fun x => u n x - F x) < ε) := by
  intro H
  have hp : IsSobolevExponent 2 := ⟨by norm_num, by simp⟩
  obtain ⟨F, hF⟩ := H Set.univ isOpen_univ 0 2 hp (fun _ x _ => sing x) (by
    intro W hW _ ε hε
    refine ⟨0, fun m n _ _ => ?_⟩
    have h0 : chartSobolevNormVec W 0 2
        (fun x => (fun _ : Unit => sing x) - fun _ : Unit => sing x) = 0 := by
      unfold chartSobolevNormVec
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (fun x => ((fun _ : Unit => sing x) - fun _ : Unit => sing x) i) =
          fun _ : PlaneCoord => (0 : ℝ) := by
        funext x
        simp
      rw [this]
      exact chartNorm_zero W hW 0 2 hp
    rw [h0]
    exact hε)
  have hrel : ∀ W : Set PlaneCoord, W ⊆ ball 0 1 → IsChartRelCompact W Set.univ := by
    intro W hWsub
    refine ⟨(isCompact_closedBall (0 : PlaneCoord) 1).of_isClosed_subset isClosed_closure ?_,
      Set.subset_univ _⟩
    exact closure_minimal (hWsub.trans ball_subset_closedBall) Metric.isClosed_ball
  have hFball : Memℒp (fun x => F x ()) 2 (volume.restrict (ball (0 : PlaneCoord) 1)) :=
    memL_of_jet ((hF _ isOpen_ball (hrel _ subset_rfl)).1 ())
  set S : ℕ → Set PlaneCoord := fun n => {x | 1 / ((n : ℝ) + 2) < ‖x‖ ∧ ‖x‖ < 1} with hS
  have hSopen : ∀ n, IsOpen (S n) := fun n =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hSsub : ∀ n, S n ⊆ ball (0 : PlaneCoord) 1 := fun n x hx => by
    simpa using hx.2
  have hae : ∀ n, ∀ᵐ x ∂volume.restrict (S n), F x () = sing x := by
    intro n
    have hfinite : IsFiniteMeasure (volume.restrict (S n)) :=
      isFiniteMeasure_restrict.2 ((measure_mono (hSsub n)).trans_lt measure_ball_lt_top).ne
    have hg : Memℒp sing 2 (volume.restrict (S n)) := by
      refine Memℒp.of_bound sing_measurable.aestronglyMeasurable ((n : ℝ) + 2) ?_
      refine (ae_restrict_iff' (hSopen n).measurableSet).2 (ae_of_all _ fun x hx => ?_)
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : (0 : ℝ) < ‖x‖ := lt_trans (by positivity) hx.1
      have h2 : ‖x‖⁻¹ ≤ (n : ℝ) + 2 := by
        have h3 := inv_anti₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2)) hx.1.le
        simpa using h3
      unfold sing
      rwa [Real.norm_of_nonneg (inv_nonneg.2 h1.le)]
    have hW := hF (S n) (hSopen n) (hrel _ (hSsub n))
    have hFS : Memℒp (fun x => F x ()) 2 (volume.restrict (S n)) := memL_of_jet (hW.1 ())
    have hdiff : IsChartSobolev (S n) 0 2 (fun x => sing x - F x ()) := jet_of_memL (hg.sub hFS)
    have hzero : chartSobolevNorm (S n) 0 2 (fun x => sing x - F x ()) = 0 := by
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) ENNReal.toReal_nonneg
      obtain ⟨N, hN⟩ := hW.2 ε hε
      have h1 := hN N le_rfl
      unfold chartSobolevNormVec at h1
      rw [Fintype.sum_unique] at h1
      rw [zero_add]
      exact h1
    filter_upwards [(chartNorm_eq_zero_iff (S n) (hSopen n) 0 2 hp _ hdiff).1 hzero] with x hx
    simp only [Pi.zero_apply, sub_eq_zero] at hx
    exact hx.symm
  have hUnion : ∀ᵐ x ∂volume.restrict (⋃ n, S n), F x () = sing x :=
    (ae_restrict_iUnion_iff S _).2 hae
  have hball : ∀ᵐ x ∂volume.restrict (ball (0 : PlaneCoord) 1), F x () = sing x := by
    have hcover : ball (0 : PlaneCoord) 1 ⊆ (⋃ n, S n) ∪ {0} := by
      intro x hx
      by_cases h0 : x = 0
      · exact Or.inr h0
      · refine Or.inl (Set.mem_iUnion.2 ?_)
        have hpos : 0 < ‖x‖ := norm_pos_iff.2 h0
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine ⟨n, lt_of_le_of_lt ?_ hn, by simpa using hx⟩
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsingle : ∀ᵐ x ∂volume.restrict ({0} : Set PlaneCoord), F x () = sing x := by
      rw [Measure.restrict_eq_zero.2 (measure_singleton _)]
      simp
    exact ae_restrict_of_ae_restrict_of_subset hcover
      ((ae_restrict_union_iff _ _ _).2 ⟨hUnion, hsingle⟩)
  exact not_memL_sing (hFball.ae_eq hball)

end
```
