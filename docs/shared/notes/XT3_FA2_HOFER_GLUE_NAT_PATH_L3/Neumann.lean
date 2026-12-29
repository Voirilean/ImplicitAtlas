import Mathlib
/-! The two-piece Neumann equation on the whole product of broken targets.
The iteration follows TripleGluingAnalytic with identity projection. -/
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open Filter Topology

private theorem neumann {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (EZ : Z →L[ℝ] Z) (hEZ : ‖EZ‖ ≤ 1 / 2)
    (v₀ : Z) : ∃ u : Z, u + EZ u = v₀ := by
  let iterEZ : ℕ → (Z →L[ℝ] Z) := Nat.rec (ContinuousLinearMap.id ℝ Z)
    (fun _ prev => (-EZ).comp prev)
  have hiter_norm : ∀ n : ℕ, ‖iterEZ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [iterEZ, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      calc ‖iterEZ (n + 1)‖ = ‖(-EZ).comp (iterEZ n)‖ := rfl
        _ ≤ ‖-EZ‖ * ‖iterEZ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖EZ‖ * ‖iterEZ n‖ := by rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul hEZ ih (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']
  have hterm_le : ∀ n : ℕ, ‖iterEZ n v₀‖ ≤ (1 / 2 : ℝ) ^ n * ‖v₀‖ := fun n =>
    (iterEZ n).le_opNorm v₀ |>.trans (mul_le_mul_of_nonneg_right (hiter_norm n) (norm_nonneg v₀))
  have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖v₀‖) :=
    (summable_geometric_two).mul_right ‖v₀‖
  have hsum_v : Summable (fun n : ℕ => iterEZ n v₀) :=
    Summable.of_norm_bounded (fun n => (1 / 2 : ℝ) ^ n * ‖v₀‖) hsum_geom hterm_le
  let u : Z := ∑' n : ℕ, iterEZ n v₀
  have hs_tendsto : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, iterEZ i v₀) atTop (𝓝 u) :=
    hsum_v.hasSum.tendsto_sum_nat
  have htel : ∀ N : ℕ, (∑ i ∈ Finset.range N, iterEZ i v₀) +
      EZ (∑ i ∈ Finset.range N, iterEZ i v₀) = v₀ - iterEZ N v₀ := by
    intro N
    induction N with
    | zero =>
      change (0 : Z) + EZ 0 = v₀ - ContinuousLinearMap.id ℝ Z v₀
      simp only [map_zero, add_zero, ContinuousLinearMap.id_apply, sub_self]
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add]
      have hstep : EZ (iterEZ N v₀) = -(iterEZ (N + 1) v₀) := by
        change EZ (iterEZ N v₀) = -((-EZ) (iterEZ N v₀))
        simp only [ContinuousLinearMap.neg_apply, neg_neg]
      calc (∑ i ∈ Finset.range N, iterEZ i v₀) + iterEZ N v₀ +
            (EZ (∑ i ∈ Finset.range N, iterEZ i v₀) + EZ (iterEZ N v₀))
          = ((∑ i ∈ Finset.range N, iterEZ i v₀) +
              EZ (∑ i ∈ Finset.range N, iterEZ i v₀)) +
            iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [hstep]; abel
        _ = (v₀ - iterEZ N v₀) + iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [ih]
        _ = v₀ - iterEZ (N + 1) v₀ := by abel
  have hterm_zero : Tendsto (fun N : ℕ => iterEZ N v₀) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hterm_le
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v₀‖))
  have hEZu : u + EZ u = v₀ :=
    tendsto_nhds_unique
      ((hs_tendsto.add ((EZ.continuous.tendsto u).comp hs_tendsto)).congr htel)
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hterm_zero)
  exact ⟨u,hEZu⟩

/-- Simultaneous solve on the two pieces. A fixed right inverse for each
base operator suffices. Both the change of the diagonal operator and the
off-diagonal error may consume one quarter of its norm budget. -/
theorem solve_pair {X Y W V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace Y] [CompleteSpace V]
    (A₀ A : X →L[ℝ] Y) (B₀ B : W →L[ℝ] V) (Q : Y →L[ℝ] X) (R : V →L[ℝ] W)
    (hq : ∀ y, A₀ (Q y) = y) (hr : ∀ v, B₀ (R v) = v)
    (E : W →L[ℝ] Y) (F : X →L[ℝ] V)
    (hA : ‖A - A₀‖ * ‖Q‖ ≤ 1/4) (hB : ‖B - B₀‖ * ‖R‖ ≤ 1/4)
    (hE : ‖E‖ * ‖R‖ ≤ 1/4) (hF : ‖F‖ * ‖Q‖ ≤ 1/4)
    (y : Y) (v : V) : ∃ x w, A x + E w = y ∧ B w + F x = v := by
  let q := Q.comp (ContinuousLinearMap.fst ℝ Y V)
  let r := R.comp (ContinuousLinearMap.snd ℝ Y V)
  let H : (Y × V) →L[ℝ] (Y × V) :=
    (((A - A₀).comp q) + E.comp r).prod (((B - B₀).comp r) + F.comp q)
  have hH : ‖H‖ ≤ 1/2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    have hq' : ‖q z‖ ≤ ‖Q‖ * ‖z‖ := (Q.le_opNorm z.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
    have hr' : ‖r z‖ ≤ ‖R‖ * ‖z‖ := (R.le_opNorm z.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    have bound {D C : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
        [NormedAddCommGroup C] [NormedSpace ℝ C] (L : D →L[ℝ] C) {a : D} {M : ℝ}
        (ha : ‖a‖ ≤ M * ‖z‖) (hL : ‖L‖ * M ≤ 1/4) : ‖L a‖ ≤ (1/4 : ℝ) * ‖z‖ := by
      refine (L.le_opNorm a).trans ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL (norm_nonneg z)
    change max ‖(A - A₀) (q z) + E (r z)‖ ‖(B - B₀) (r z) + F (q z)‖ ≤ _
    refine max_le ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
    · linarith [bound (A - A₀) hq' hA, bound E hr' hE]
    · linarith [bound (B - B₀) hr' hB, bound F hq' hF]
  obtain ⟨z,hz⟩ := neumann H hH (y,v)
  refine ⟨Q z.1,R z.2,?_,?_⟩
  · have h := congrArg Prod.fst hz
    change z.1 + (A (Q z.1) - A₀ (Q z.1) + E (R z.2)) = y at h
    rw [hq] at h
    rw [← h]; abel
  · have h := congrArg Prod.snd hz
    change z.2 + (B (R z.2) - B₀ (R z.2) + F (Q z.1)) = v at h
    rw [hr] at h
    rw [← h]; abel

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
