import ImplicitAtlas.Specs.Full.GW.AtlasFamilyTwoPaths
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.NeckBound

/-!
# Uniform Operator-Norm Bound for `w.back p` Near `p = 0` (Pardon Lemma B.7.3)

Assembles `core_back_bound` across all core disks `i : Fin g.c.m` and `neck_back_bound`
across all nodal cylinders `j : Fin g.D.N` to prove
`ImplicitAtlas.Full.GW.AtlasFamilyTwoPaths.BackBound`.
-/

noncomputable section
open scoped Topology
open Filter ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyTwoPaths

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.Basic

theorem proved : BackBound := by
  intro I g w σ hg hw _
  have hΩ_nhds : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgood_nhds := hw.2.2.2.2.2
  have hSpaces0 : w.SpacesAt 0 := (hgood_nhds.self_of_nhds).1
  -- Collect uniform bounds for each core disk `i : Fin g.c.m`
  choose C_core hC_core_pos hC_core using fun i : Fin g.c.m =>
    core_back_bound g hg w i
  -- Collect uniform bounds for each node `j : Fin g.D.N`
  choose C_neck hC_neck_pos hC_neck using fun j : Fin g.D.N =>
    neck_back_bound g hg w j
  have hneck_all : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j : Fin g.D.N,
      ∀ h : (w.f p).H, w.Return p h →
        ∀ b₀ bₚ r_tot : ℝ, g.TargetSq p (w.form p h) r_tot →
        CylSq false (g.D.k - 1) g.D.δ ((0 : g.D.P).1 j) (g.neckForm 0 (w.form 0 (w.back p h)) j) 0 b₀ →
        CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (w.form p h) j) 0 bₚ →
        b₀ ≤ C_neck j * bₚ :=
    Filter.eventually_all.mpr hC_neck
  set M : ℝ := 1 + (∑ i : Fin g.c.m, C_core i) + ∑ j : Fin g.D.N, C_neck j
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ i : Fin g.c.m, C_core i := Finset.sum_nonneg fun i _ => (hC_core_pos i).le
    have h2 : 0 ≤ ∑ j : Fin g.D.N, C_neck j := Finset.sum_nonneg fun j _ => (hC_neck_pos j).le
    dsimp only [M]; linarith
  have hC_core_le : ∀ i : Fin g.c.m, C_core i ≤ M := fun i => by
    have h1 : C_core i ≤ ∑ i' : Fin g.c.m, C_core i' :=
      Finset.single_le_sum (fun i' _ => (hC_core_pos i').le) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : Fin g.D.N, C_neck j := Finset.sum_nonneg fun j _ => (hC_neck_pos j).le
    dsimp only [M]; linarith
  have hC_neck_le : ∀ j : Fin g.D.N, C_neck j ≤ M := fun j => by
    have h1 : 0 ≤ ∑ i : Fin g.c.m, C_core i := Finset.sum_nonneg fun i _ => (hC_core_pos i).le
    have h2 : C_neck j ≤ ∑ j' : Fin g.D.N, C_neck j' :=
      Finset.single_le_sum (fun j' _ => (hC_neck_pos j').le) (Finset.mem_univ j)
    dsimp only [M]; linarith
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM_pos, ?_⟩
  filter_upwards [hΩ_nhds, hgood_nhds, hneck_all] with p hp hgp hneck
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun h => ?_
  have htgt0 : g.TargetSq 0 (w.form 0 (w.back p h)) (‖w.back p h‖ ^ 2) :=
    hSpaces0.2.2.2.1 (w.back p h)
  have htgtp : g.TargetSq p (w.form p h) (‖h‖ ^ 2) :=
    hgp.1.2.2.2.1 h
  have hret : w.Return p h := hgp.2.2.2.2 h
  rcases htgt0 with ⟨_, a₀, b₀, ha₀, hb₀, hsum0⟩
  rcases htgtp with ⟨_, aₚ, bₚ, haₚ, hbₚ, hsump⟩
  have ha_nn : ∀ i : Fin g.c.m, 0 ≤ aₚ i := fun i => by
    rcases haₚ i with ⟨_, _, _, _, heq⟩
    rw [heq]
    exact add_nonneg le_rfl
      (MeasureTheory.integral_nonneg fun _ =>
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
  have hb_nn : ∀ j : Fin g.D.N, 0 ≤ bₚ j := fun j => by
    have hcj := hbₚ j
    simp only [CylSq, Bool.false_eq_true, ↓reduceIte] at hcj
    split_ifs at hcj
    · rcases hcj with ⟨x, y, ⟨_, _, _, ⟨_, _, _, hx⟩⟩, ⟨_, _, _, ⟨_, _, _, hy⟩⟩, heq⟩
      rw [heq, hx, hy]
      exact add_nonneg
        (add_nonneg (ImplicitAtlas.Full.AN.frameNormSq_nonneg _)
          (MeasureTheory.integral_nonneg fun _ =>
            mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le))
        (add_nonneg (ImplicitAtlas.Full.AN.frameNormSq_nonneg _)
          (MeasureTheory.integral_nonneg fun _ =>
            mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le))
    · rcases hcj with ⟨_, _, _, _, ⟨_, _, _, heq⟩⟩
      rw [heq]
      exact add_nonneg (ImplicitAtlas.Full.AN.frameNormSq_nonneg _)
        (MeasureTheory.integral_nonneg fun _ =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
  have ha_le : ∑ i : Fin g.c.m, a₀ i ≤ M * ∑ i : Fin g.c.m, aₚ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hC_core i p hp h hret (a₀ i) (aₚ i) (‖h‖ ^ 2) (hgp.1.2.2.2.1 h) (ha₀ i) (haₚ i)
    exact h1.trans (mul_le_mul_of_nonneg_right (hC_core_le i) (ha_nn i))
  have hb_le : ∑ j : Fin g.D.N, b₀ j ≤ M * ∑ j : Fin g.D.N, bₚ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hneck j h hret (b₀ j) (bₚ j) (‖h‖ ^ 2) (hgp.1.2.2.2.1 h) (hb₀ j) (hbₚ j)
    exact h1.trans (mul_le_mul_of_nonneg_right (hC_neck_le j) (hb_nn j))
  have hsq : ‖w.back p h‖ ^ 2 ≤ (Real.sqrt M * ‖h‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM_pos.le, hsum0, hsump]
    linarith
  by_contra hlt
  push_neg at hlt
  nlinarith [norm_nonneg (w.back p h), mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg h)]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.Basic
