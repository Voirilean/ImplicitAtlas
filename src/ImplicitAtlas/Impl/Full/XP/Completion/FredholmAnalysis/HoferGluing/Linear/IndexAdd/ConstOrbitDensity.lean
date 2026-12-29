import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.Rotation
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Periodic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Ends

/-!
# Density of compactly supported target forms on the constant-orbit cylinder
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric Matrix
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped ENNReal ContDiff Manifold


/-- Smooth radial cutoff on `ℝ`: `1` on `|s| ≤ M`, `0` on `|s| ≥ M + 1`. -/
private def axialBump (M s : ℝ) : ℝ :=
  Real.smoothTransition (M + 1 - s) * Real.smoothTransition (M + 1 + s)

private theorem contDiff_axialBump (M : ℝ) : ContDiff ℝ ∞ (axialBump M) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private theorem axialBump_neg (M s : ℝ) : axialBump M (-s) = axialBump M s := by
  unfold axialBump; rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

private theorem axialBump_one {M s : ℝ} (h : |s| ≤ M) : axialBump M s = 1 := by
  have ⟨h1, h2⟩ := abs_le.1 h
  unfold axialBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem axialBump_zero {M s : ℝ} (h : M + 1 ≤ |s|) : axialBump M s = 0 := by
  unfold axialBump
  rcases le_abs.1 h with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (x := M + 1 - s) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := M + 1 + s) (by linarith), mul_zero]

private def tailStep (t : ℝ) : ℝ := 1 - Real.smoothTransition (1 - t)

private theorem contDiff_tailStep : ContDiff ℝ ∞ tailStep :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem one_sub_axialBump_eq_tailStep {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) :
    1 - axialBump M s = tailStep (s - M) := by
  unfold axialBump tailStep
  rw [Real.smoothTransition.one_of_one_le (x := M + 1 + s) (by linarith), mul_one]
  congr 2; ring

private theorem tailStep_zero {t : ℝ} (ht : t ≤ 0) : tailStep t = 0 := by
  unfold tailStep; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem tailStep_one {t : ℝ} (ht : 1 ≤ t) : tailStep t = 1 := by
  unfold tailStep; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have hfd : ContDiff ℝ ∞ (fun s : ℝ => fderiv ℝ f s 1) :=
    (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have heq : deriv f = fun s : ℝ => fderiv ℝ f s 1 := by
    funext s
    have h1 : HasDerivAt f (deriv f s) s := (hf.differentiable (by simp) s).hasDerivAt
    have h2 := congrArg (fun L => L (1 : ℝ)) h1.hasFDerivAt.fderiv
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul] at h2
    exact h2.symm
  rw [heq]; exact hfd

private theorem contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ r : ℕ, ContDiff ℝ ∞ (iteratedDeriv r f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | r + 1 => by
    rw [iteratedDeriv_succ]
    exact contDiff_deriv_infty (contDiff_iteratedDeriv_infty hf r)

private theorem iteratedDeriv_const_zero_fun : ∀ (r : ℕ) (x : ℝ),
    iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) x = 0
  | 0, _ => by simp [iteratedDeriv_zero]
  | r + 1, x => by
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 :=
      funext (iteratedDeriv_const_zero_fun r)
    rw [h, deriv_const]

private theorem iteratedDeriv_const_succ_fun (r : ℕ) (c x : ℝ) :
    iteratedDeriv (r + 1) (fun _ : ℝ => c) x = 0 := by
  rw [iteratedDeriv_succ']
  have h : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := funext fun _ => deriv_const _ _
  rw [h]
  exact iteratedDeriv_const_zero_fun r x

private theorem iteratedDeriv_comp_sub_const_fun (f : ℝ → ℝ) (c : ℝ) :
    ∀ (r : ℕ) (x : ℝ), iteratedDeriv r (fun s => f (s - c)) x = iteratedDeriv r f (x - c)
  | 0, _ => by simp [iteratedDeriv_zero]
  | r + 1, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have h : iteratedDeriv r (fun s => f (s - c)) = fun s => iteratedDeriv r f (s - c) :=
      funext (iteratedDeriv_comp_sub_const_fun f c r)
    rw [h]
    exact deriv_comp_sub_const (iteratedDeriv r f) c x

private theorem word_unique {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f g₁ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g₁ → chartWeakDerivWord U w f g₂ →
      g₁ =ᵐ[volume.restrict U] g₂
  | [], _, _, _, h1, h2 => h1.symm.trans h2
  | _ :: w, _, _, _, ⟨_, hm₁, hd₁⟩, ⟨_, hm₂, hd₂⟩ =>
    FloerThickening.Bridge.weak_unique hU
      (FloerThickening.Bridge.weak_congr hU hd₁ (word_unique hU w hm₁ hm₂) EventuallyEq.rfl) hd₂

private theorem word_congr_left {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List PlaneCoord) {g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord U w f' g
  | [], _, h => hf.symm.trans h
  | _ :: w, _, ⟨m, hm, hd⟩ => ⟨m, word_congr_left hf w hm, hd⟩

private theorem word_zero (U : Set PlaneCoord) :
    ∀ w : List PlaneCoord, chartWeakDerivWord U w (0 : PlaneCoord → ℝ) 0
  | [] => EventuallyEq.rfl
  | _ :: w => ⟨0, word_zero U w, locallyIntegrableOn_zero, locallyIntegrableOn_zero,
      fun φ _ => by simp⟩

private theorem iterDeriv_tailStep_bounded (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv r tailStep t| ≤ C := by
  have hcont : Continuous (iteratedDeriv r tailStep) :=
    (contDiff_iteratedDeriv_infty contDiff_tailStep r).continuous
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max B 1) 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht0 : t < 0
  · have hev : tailStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht0] with u hu; exact tailStep_zero hu.le
    rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_zero_fun]
    simp [le_max_right]
  · by_cases ht1 : 1 < t
    · have hev : tailStep =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht1] with u hu; exact tailStep_one hu.le
      rw [hev.iteratedDeriv_eq r]
      cases r with
      | zero => simp [le_max_of_le_left (le_max_right B 1)]
      | succ r' => rw [iteratedDeriv_const_succ_fun]; simp [le_max_right]
    · push_neg at ht0 ht1
      have h := hB t ⟨ht0, ht1⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left B 1).trans (le_max_left _ 0))

/-- Finite sum rule for `chartWeakDeriv`. -/
private theorem weak_finset_sum {U : Set PlaneCoord} {v : PlaneCoord} {α : Type*}
    (s : Finset α) (f g : α → PlaneCoord → ℝ)
    (h : ∀ a ∈ s, chartWeakDeriv U v (f a) (g a)) :
    chartWeakDeriv U v (fun y => ∑ a ∈ s, f a y) (fun y => ∑ a ∈ s, g a y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact FloerThickening.Bridge.weak_add (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- 1D Leibniz rule for weak derivatives of `(y ↦ ψ (y 1)) * f y` on an open set `U`. -/
theorem word_mul_axis_leibniz {U : Set PlaneCoord} (hU : IsOpen U)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivWord U (chartDirectionWord ab) f (G ab)) :
    ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivWord U (chartDirectionWord ab) (fun y => ψ (y 1) * f y)
        (fun y => ∑ j ∈ Finset.range (ab.2 + 1),
          (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y) := by
  have h_b : ∀ b : ℕ, b ≤ m →
      chartWeakDerivWord U (chartDirectionWord (0, b)) (fun y => ψ (y 1) * f y)
        (fun y => ∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * iteratedDeriv j ψ (y 1) * G (0, b - j) y) := by
    intro b hb
    induction b with
    | zero =>
      have h := hG (0, 0) (by simp [chartMultiIndices])
      change f =ᵐ[volume.restrict U] G (0, 0) at h
      change (fun y => ψ (y 1) * f y) =ᵐ[volume.restrict U] _
      filter_upwards [h] with y hy
      simp [hy]
    | succ b' ih =>
      have hword : chartDirectionWord (0, b' + 1) = planeDir 1 :: chartDirectionWord (0, b') := by
        simp [chartDirectionWord, List.replicate_succ]
      rw [hword]
      refine ⟨fun y => ∑ j ∈ Finset.range (b' + 1),
        (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (y 1) * G (0, b' - j) y, ih (by omega), ?_⟩
      have hterm : ∀ j ∈ Finset.range (b' + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (y 1) * G (0, b' - j) y)
            (fun y => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (y 1) * G (0, b' - j + 1) y +
              (Nat.choose b' j : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y) := by
        intro j hj
        have hj' : j ≤ b' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hstep := hG (0, b' - j + 1) (by simp [chartMultiIndices]; omega)
        have hwj : chartDirectionWord (0, b' - j + 1) = planeDir 1 :: chartDirectionWord (0, b' - j) := by
          simp [chartDirectionWord, List.replicate_succ]
        rw [hwj] at hstep
        obtain ⟨mid, hmid, hwd⟩ := hstep
        have hmid_eq : mid =ᵐ[volume.restrict U] G (0, b' - j) :=
          word_unique hU _ hmid
            (hG (0, b' - j) (by simp [chartMultiIndices]; omega))
        have hwd' : chartWeakDeriv U (planeDir 1) (G (0, b' - j)) (G (0, b' - j + 1)) :=
          FloerThickening.Bridge.weak_congr hU hwd hmid_eq EventuallyEq.rfl
        have hψj : ContDiff ℝ ∞ (iteratedDeriv j ψ) := contDiff_iteratedDeriv_infty hψ j
        have hcj : ContDiff ℝ ∞ (fun y : PlaneCoord => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (y 1)) :=
          contDiff_const.mul (hψj.comp (contDiff_coord 1))
        have hmul := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.weakMultiplier U hU (planeDir 1)
          (fun y => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (y 1))
          (G (0, b' - j)) (G (0, b' - j + 1))
          (fun r => (hcj.of_le (by exact_mod_cast le_top)).contDiffOn) hwd'
        have hd1 : ∀ y : PlaneCoord,
            fderiv ℝ (fun z : PlaneCoord => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (z 1)) y (planeDir 1) =
              (Nat.choose b' j : ℝ) * iteratedDeriv (j + 1) ψ (y 1) := fun y => by
          have hd_j : HasDerivAt (fun s => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ s)
              ((Nat.choose b' j : ℝ) * iteratedDeriv (j + 1) ψ (y 1)) (y 1) := by
            have h := (hψj.differentiable (by simp) (y 1)).hasDerivAt.const_mul (Nat.choose b' j : ℝ)
            rwa [← iteratedDeriv_succ] at h
          have hf' := hd_j.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          have hcomp : (fun z : PlaneCoord => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (z 1)) =
              (fun s => (Nat.choose b' j : ℝ) * iteratedDeriv j ψ s) ∘
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := rfl
          rw [hcomp, hf'.fderiv]
          simp [planeDir, EuclideanSpace.single_apply]
        refine FloerThickening.Bridge.weak_congr hU hmul EventuallyEq.rfl
          (Eventually.of_forall fun y => by dsimp only; rw [hd1 y]; ring)
      have hsum := weak_finset_sum (Finset.range (b' + 1)) _ _ hterm
      refine FloerThickening.Bridge.weak_congr hU hsum EventuallyEq.rfl
        (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Finset.sum_add_distrib]
      have hS1 : ∑ j ∈ Finset.range (b' + 1),
            (Nat.choose b' j : ℝ) * iteratedDeriv j ψ (y 1) * G (0, b' - j + 1) y =
          iteratedDeriv 0 ψ (y 1) * G (0, b' + 1) y +
          ∑ j ∈ Finset.range b',
            (Nat.choose b' (j + 1) : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < b' := Finset.mem_range.1 hj
        have heq : 1 + (b' - (j + 1)) = b' - j := by omega
        rw [heq]
      have hS2 : ∑ j ∈ Finset.range (b' + 1),
            (Nat.choose b' j : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y =
          (∑ j ∈ Finset.range b',
            (Nat.choose b' j : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y) +
          iteratedDeriv (b' + 1) ψ (y 1) * G (0, 0) y := by
        rw [Finset.sum_range_succ]
        simp [Nat.choose_self]
      have hRHS : ∑ j ∈ Finset.range (b' + 2),
            (Nat.choose (b' + 1) j : ℝ) * iteratedDeriv j ψ (y 1) * G (0, b' + 1 - j) y =
          iteratedDeriv 0 ψ (y 1) * G (0, b' + 1) y +
          (∑ j ∈ Finset.range b',
            (Nat.choose (b' + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y) +
          iteratedDeriv (b' + 1) ψ (y 1) * G (0, 0) y := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_self,
          Nat.sub_zero]
        have hmid : ∑ j ∈ Finset.range b',
              (Nat.choose (b' + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' + 1 - (j + 1)) y =
            ∑ j ∈ Finset.range b',
              (Nat.choose (b' + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y :=
          Finset.sum_congr rfl fun j _ => by simp [Nat.succ_sub_succ]
        rw [hmid]; ring
      rw [hS1, hS2, hRHS]
      have hmid_add : (∑ j ∈ Finset.range b',
            (Nat.choose b' (j + 1) : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y) +
          (∑ j ∈ Finset.range b',
            (Nat.choose b' j : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y) =
          ∑ j ∈ Finset.range b',
            (Nat.choose (b' + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) ψ (y 1) * G (0, b' - j) y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      linarith
  intro ⟨a, b⟩ hab
  have hab' : a + b ≤ m := (by simpa [chartMultiIndices] using hab : (a < m + 1 ∧ b < m + 1) ∧ a + b ≤ m).2
  induction a with
  | zero => exact h_b b (by omega)
  | succ a' ih =>
    have hword : chartDirectionWord (a' + 1, b) = planeDir 0 :: chartDirectionWord (a', b) := by
      simp [chartDirectionWord, List.replicate_succ]
    rw [hword]
    refine ⟨fun y => ∑ j ∈ Finset.range (b + 1),
      (Nat.choose b j : ℝ) * iteratedDeriv j ψ (y 1) * G (a', b - j) y,
      ih (by simp [chartMultiIndices]; omega) (by omega), ?_⟩
    have hterm : ∀ j ∈ Finset.range (b + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose b j : ℝ) * iteratedDeriv j ψ (y 1) * G (a', b - j) y)
          (fun y => (Nat.choose b j : ℝ) * iteratedDeriv j ψ (y 1) * G (a' + 1, b - j) y) := by
      intro j hj
      have hj' : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hstep := hG (a' + 1, b - j) (by simp [chartMultiIndices]; omega)
      have hwj : chartDirectionWord (a' + 1, b - j) = planeDir 0 :: chartDirectionWord (a', b - j) := by
        simp [chartDirectionWord, List.replicate_succ]
      rw [hwj] at hstep
      obtain ⟨mid, hmid, hwd⟩ := hstep
      have hmid_eq : mid =ᵐ[volume.restrict U] G (a', b - j) :=
        word_unique hU _ hmid
          (hG (a', b - j) (by simp [chartMultiIndices]; omega))
      have hwd' : chartWeakDeriv U (planeDir 0) (G (a', b - j)) (G (a' + 1, b - j)) :=
        FloerThickening.Bridge.weak_congr hU hwd hmid_eq EventuallyEq.rfl
      have hψj : ContDiff ℝ ∞ (iteratedDeriv j ψ) := contDiff_iteratedDeriv_infty hψ j
      have hcj : ContDiff ℝ ∞ (fun y : PlaneCoord => (Nat.choose b j : ℝ) * iteratedDeriv j ψ (y 1)) :=
        contDiff_const.mul (hψj.comp (contDiff_coord 1))
      have hmul := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.weakMultiplier U hU (planeDir 0)
        (fun y => (Nat.choose b j : ℝ) * iteratedDeriv j ψ (y 1))
        (G (a', b - j)) (G (a' + 1, b - j))
        (fun r => (hcj.of_le (by exact_mod_cast le_top)).contDiffOn) hwd'
      have hd0 : ∀ y : PlaneCoord,
          fderiv ℝ (fun z : PlaneCoord => (Nat.choose b j : ℝ) * iteratedDeriv j ψ (z 1)) y (planeDir 0) = 0 := fun y => by
        have hd_j := (hψj.differentiable (by simp) (y 1)).hasDerivAt.const_mul (Nat.choose b j : ℝ)
        have h := hd_j.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
        have hcomp : (fun z : PlaneCoord => (Nat.choose b j : ℝ) * iteratedDeriv j ψ (z 1)) =
            (fun s => (Nat.choose b j : ℝ) * iteratedDeriv j ψ s) ∘
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := rfl
        rw [hcomp, h.fderiv]
        simp [planeDir, EuclideanSpace.single_apply]
      refine FloerThickening.Bridge.weak_congr hU hmul EventuallyEq.rfl
        (Eventually.of_forall fun y => by dsimp only; simp [hd0 y])
    exact weak_finset_sum (Finset.range (b + 1)) _ _ hterm

/-- Uniform bound on `iteratedDeriv r (axialBump M)` over `ℝ`. -/
private theorem iterDeriv_axialBump_bounded (M : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv r (axialBump M) t| ≤ C := by
  have hcont : Continuous (iteratedDeriv r (axialBump M)) :=
    (contDiff_iteratedDeriv_infty (contDiff_axialBump M) r).continuous
  obtain ⟨B, hB⟩ := isCompact_Icc (a := -(|M| + 2)) (b := |M| + 2) |>.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max B 1) 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : |t| ≤ |M| + 2
  · have ⟨h1, h2⟩ := abs_le.1 ht
    have h := hB t ⟨h1, h2⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left B 1).trans (le_max_left _ 0))
  · push_neg at ht
    have hev : axialBump M =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | M + 1 < |s|} := isOpen_lt continuous_const continuous_abs
      have ht_mem : t ∈ {s : ℝ | M + 1 < |s|} := by
        change M + 1 < |t|; linarith [le_abs_self M]
      filter_upwards [hopen.mem_nhds ht_mem] with s hs
      exact axialBump_zero hs.le
    rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_zero_fun]
    simp [le_max_right]

/-- Multiplying a `W^{m,2}(U)` function by a smooth axial function with bounded derivatives stays in `W^{m,2}(U)`. -/
private theorem isChartSobolev_mul_axis {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψb : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv r ψ t| ≤ C)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    IsChartSobolev U m 2 (fun y => ψ (y 1) * f y) := by
  obtain ⟨G, hG⟩ := hf
  refine ⟨fun ab y => ∑ j ∈ Finset.range (ab.2 + 1),
    (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y, fun ab hab => ?_⟩
  have hab' : ab.1 + ab.2 ≤ m :=
    (by simpa [chartMultiIndices] using hab : (ab.1 < m + 1 ∧ ab.2 < m + 1) ∧ ab.1 + ab.2 ≤ m).2
  refine ⟨word_mul_axis_leibniz hU hψ (fun cd hcd => (hG cd hcd).1) ab hab, ?_⟩
  refine memℒp_finset_sum _ fun j hj => ?_
  have hj' : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  obtain ⟨C, hC0, hC⟩ := hψb j
  have hmeas : AEStronglyMeasurable (fun y : PlaneCoord =>
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y) (volume.restrict U) :=
    ((continuous_const.mul ((contDiff_iteratedDeriv_infty hψ j).continuous.comp
      (continuous_coord 1))).aestronglyMeasurable).mul (hG _ hcd).2.1
  refine ((hG _ hcd).2.norm.const_mul ((Nat.choose ab.2 j : ℝ) * C)).mono' hmeas (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hC (y 1)) (abs_nonneg _)) (Nat.cast_nonneg _)

/-- Multiplying a tail jet by a smooth bounded-derivative axial function `ψ(y 1)` produces a
`FloerTailJet` with an explicit pointwise square bound. -/
private theorem tail_mul_axis_jet {n m : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet m N f G)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j ψ s| ≤ C) :
    let Gψ : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
      ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G i (ab.1, ab.2 - j) y
    FloerTailJet m N (fun y => ψ (y 1) • f y) Gψ ∧
    (∀ i, ∀ ab ∈ chartMultiIndices m, ∀ y : PlaneCoord,
      (Gψ i ab y) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * C) ^ 2 *
        ∑ cd ∈ chartMultiIndices m, (G i cd y) ^ 2) := by
  intro Gψ
  have hjet : FloerTailJet m N (fun y => ψ (y 1) • f y) Gψ := by
    intro i ab hab
    have hleib := word_mul_axis_leibniz (FloerEndMap.isOpen_endStrip N) hψ
      (fun cd hcd => (hG i cd hcd).1) ab hab
    refine ⟨hleib, fun y => ?_, ?_⟩
    · simp only [Gψ]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
        omega
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [h1, (hG i _ hcd).2.1 y]
    · refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hj' : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hcd : (ab.1, ab.2 - j) ∈ chartMultiIndices m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
        omega
      have hc : Continuous (fun y : PlaneCoord => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)) :=
        continuous_const.mul
          (((contDiff_iteratedDeriv_infty hψ j).continuous).comp (continuous_coord 1))
      exact hc.aestronglyMeasurable.mul (hG i _ hcd).2.2
  refine ⟨hjet, fun i ab hab y => ?_⟩
  have hab' : ab.1 + ab.2 ≤ m :=
    (by simpa [chartMultiIndices] using hab : (ab.1 < m + 1 ∧ ab.2 < m + 1) ∧ ab.1 + ab.2 ≤ m).2
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (ab.2 + 1))
    (f := fun j => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G i (ab.1, ab.2 - j) y)
  rw [Finset.card_range] at hcs
  have hcard : ((ab.2 + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ab.2 + 1 ≤ m + 1)
  have hterm_sq : ∀ j ∈ Finset.range (ab.2 + 1),
      ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G i (ab.1, ab.2 - j) y) ^ 2 ≤
        ((2 : ℝ) ^ m * C) ^ 2 * (G i (ab.1, ab.2 - j) y) ^ 2 := by
    intro j hj
    have hj' : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hch : (Nat.choose ab.2 j : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : Nat.choose ab.2 j ≤ 2 ^ ab.2 := by
        rw [← Nat.sum_range_choose ab.2]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      have h2 : 2 ^ ab.2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h1.trans h2
    have hder : |iteratedDeriv j ψ (y 1)| ≤ C := hC j (by omega) (y 1)
    have habs : |(Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)| ≤ (2 : ℝ) ^ m * C := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hch hder (abs_nonneg _) (by positivity)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)) ^ 2
        = |(Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 : ℝ) ^ m * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum_le : ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, ab.2 - j) y) ^ 2 ≤
      ∑ cd ∈ chartMultiIndices m, (G i cd y) ^ 2 := by
    let emb : ℕ → ℕ × ℕ := fun j => (ab.1, ab.2 - j)
    have hinj : Set.InjOn emb (Finset.range (ab.2 + 1) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₁)
      have h2 : j₂ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₂)
      have hsub : ab.2 - j₁ = ab.2 - j₂ := congrArg Prod.snd heq
      omega
    have hsub : (Finset.range (ab.2 + 1)).image emb ⊆ chartMultiIndices m := by
      intro cd hcd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hcd
      have hj' : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp only [emb, chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    rw [← Finset.sum_image (f := fun cd => (G i cd y) ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  calc (Gψ i ab y) ^ 2
      ≤ ((ab.2 + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
          ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G i (ab.1, ab.2 - j) y) ^ 2 := hcs
    _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
          ((2 : ℝ) ^ m * C) ^ 2 * (G i (ab.1, ab.2 - j) y) ^ 2 := by
        refine mul_le_mul hcard (Finset.sum_le_sum hterm_sq)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * C) ^ 2 *
          ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, ab.2 - j) y) ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * C) ^ 2 *
          ∑ cd ∈ chartMultiIndices m, (G i cd y) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

private theorem floerTailNorm_le_of_jet {n m : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet m N f G)
    (hfin : floerTailJetPow m δ N G < ⊤) :
    floerTailNorm m δ N f ≤ (floerTailJetPow m δ N G ^ (1 / 2 : ℝ)).toReal := by
  unfold floerTailNorm
  have hle : (⨅ (H : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f H),
      floerTailJetPow m δ N H) ≤ floerTailJetPow m δ N G :=
    iInf₂_le G hG
  refine ENNReal.toReal_mono ?_ (ENNReal.rpow_le_rpow hle (by positivity))
  exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne).ne

/-- Compactly supported forms in `rs.mtq.choice.targetCarrier` are dense in `rs.Yq`. -/
theorem target_compact_dense {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (nd : NeckGluingData T p q r k δ) (rs : RotationSystem nd) :
    ∀ (y : rs.Yq) (ε : ℝ), 0 < ε →
      ∃ (y' : rs.Yq) (η' : FloerForms nd.sq.includeData.1.raw),
        rs.mtq.rel y' η' ∧ (∃ M : ℝ, ∀ z : PlaneCoord, M ≤ |z 1| → η' z = 0) ∧
        ‖y - y'‖ < ε := by
  intro y ε hε
  let X := nd.sq.includeData.1.raw
  let c := rs.mtq.choice
  obtain ⟨η, hη⟩ := rs.mtq.isRealization.exists_rep y
  have hη_mem : η ∈ c.targetCarrier := rs.mtq.isRealization.rep_mem y η hη
  have hpat_bd : ∀ j : Fin c.m, ∃ B : ℝ, ∀ z ∈ closure (c.patch j).region, |z 1| ≤ B := fun j => by
    obtain ⟨B, hB⟩ := (c.patch j).isCompact_closure.exists_bound_of_continuousOn
      (continuous_coord 1).abs.continuousOn
    exact ⟨B, fun z hz => by simpa [Real.norm_eq_abs] using hB z hz⟩
  choose Bp hBp using hpat_bd
  have hm_pos : 0 < c.m := by
    by_contra hm0
    push_neg at hm0
    have h0cov := c.covers (show (0 : PlaneCoord) ∈ {z : PlaneCoord | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ |z 1| ≤ c.cut} from
      ⟨le_rfl, zero_le_one, by simp [c.zero_le_cut]⟩)
    obtain ⟨j, _⟩ := mem_iUnion.1 h0cov
    have := j.isLt; omega
  let Bmax : ℝ := Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ Bp
  let M₀ : ℕ := Nat.ceil (max (max c.cut 0) Bmax) + 2
  have hM₀_pat : ∀ j : Fin c.m, ∀ z ∈ (c.patch j).region, |z 1| ≤ (M₀ : ℝ) := fun j z hz => by
    have h1 := hBp j z (subset_closure hz)
    have h2 : Bp j ≤ Bmax := Finset.le_sup' Bp (Finset.mem_univ j)
    have h3 : Bmax ≤ (Nat.ceil (max (max c.cut 0) Bmax) : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil _)
    have h4 : (Nat.ceil (max (max c.cut 0) Bmax) : ℝ) ≤ (M₀ : ℝ) := by
      simp only [M₀, Nat.cast_add, Nat.cast_ofNat]; linarith
    linarith
  let ηn : ℕ → FloerForms X := fun n z => axialBump ((M₀ + n : ℕ) : ℝ) (z 1) • η z
  have hηn_mem : ∀ n : ℕ, ηn n ∈ c.targetCarrier := by
    intro n
    have hbn_sm := contDiff_axialBump ((M₀ + n : ℕ) : ℝ)
    refine ⟨?_, ?_, fun dir => ⟨?_, fun b => ?_⟩⟩
    · filter_upwards [hη_mem.1] with z hz
      have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir, EuclideanSpace.single_apply]
      simp only [ηn, h1, hz]
    · filter_upwards [hη_mem.2.1] with z hz v
      simp only [ηn, ContinuousLinearMap.smul_apply, _root_.map_smul, smul_neg, hz]
    · intro P j
      have hsob := isChartSobolev_mul_axis P.isOpen_region hbn_sm
        (iterDeriv_axialBump_bounded ((M₀ + n : ℕ) : ℝ)) ((hη_mem.2.2 dir).1 P j)
      refine FloerBridge.sob_ae P.isOpen_region hsob ?_
      filter_upwards [ae_restrict_mem P.isOpen_region.measurableSet] with z _
      simp [ηn, FloerPatch.expr, _root_.map_smul]
    · have htube_eq : X.tubeExpr b (c.tube b) (fun z => ηn n z (planeDir dir)) =
          fun z => axialBump ((M₀ + n : ℕ) : ℝ) (z 1) •
            X.tubeExpr b (c.tube b) (fun z => η z (planeDir dir)) z := by
        funext z
        have h1 : axialBump ((M₀ + n : ℕ) : ℝ) (reflectAt b z 1) = axialBump ((M₀ + n : ℕ) : ℝ) (z 1) := by
          cases b with
          | true => rfl
          | false => rw [FloerBridge.reflectAt_apply_one]; simp [axialBump_neg]
        unfold FloerCylinderInput.tubeExpr
        dsimp only [ηn]
        rw [ContinuousLinearMap.smul_apply, h1, _root_.map_smul]
      rw [htube_eq]
      obtain ⟨G, hG, hfin⟩ := (hη_mem.2.2 dir).2 b
      choose Cj hCj0 hCj using fun j : Fin k => iterDeriv_axialBump_bounded ((M₀ + n : ℕ) : ℝ) j.val
      let C : ℝ := ∑ j : Fin k, Cj j
      have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => hCj0 j
      have hC : ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j (axialBump ((M₀ + n : ℕ) : ℝ)) s| ≤ C := by
        intro j hj s
        have hjk : j < k := by have hk := nd.sq.small.1; omega
        exact (hCj ⟨j, hjk⟩ s).trans
          (Finset.single_le_sum (fun l _ => hCj0 l) (Finset.mem_univ (⟨j, hjk⟩ : Fin k)))
      obtain ⟨hjet, hsq⟩ := tail_mul_axis_jet (δ := δ) hG hbn_sm hC0 hC
      let K : ℝ := ((k - 1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k - 1) * C) ^ 2
      have hK0 : 0 ≤ K := by positivity
      refine ⟨fun i ab y => ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv j (axialBump ((M₀ + n : ℕ) : ℝ)) (y 1) *
          G i (ab.1, ab.2 - j) y, hjet, ?_⟩
      unfold floerTailJetPow
      refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
      have hmono : ∫⁻ z in endPeriod c.cut,
            ENNReal.ofReal ((∑ j ∈ Finset.range (ab.2 + 1),
              (Nat.choose ab.2 j : ℝ) * iteratedDeriv j (axialBump ((M₀ + n : ℕ) : ℝ)) (z 1) *
                G i (ab.1, ab.2 - j) z) ^ 2 * Real.exp (2 * δ * z 1)) ≤
          ENNReal.ofReal K * ∑ cd ∈ chartMultiIndices (k - 1),
            ∫⁻ z in endPeriod c.cut, ENNReal.ofReal ((G i cd z) ^ 2 * Real.exp (2 * δ * z 1)) := by
        have hsum_int : ∑ cd ∈ chartMultiIndices (k - 1),
              ∫⁻ z in endPeriod c.cut, ENNReal.ofReal ((G i cd z) ^ 2 * Real.exp (2 * δ * z 1)) =
            ∫⁻ z in endPeriod c.cut, ∑ cd ∈ chartMultiIndices (k - 1),
              ENNReal.ofReal ((G i cd z) ^ 2 * Real.exp (2 * δ * z 1)) :=
          (lintegral_finset_sum' _ (fun cd hcd =>
            (ENNReal.measurable_ofReal.comp_aemeasurable
              (((hG i cd hcd).2.2.mono_measure (FloerEndMap.period_le c.cut) |>.pow 2).mul
                (Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).aestronglyMeasurable).aemeasurable))).symm
        rw [hsum_int, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun cd _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul hK0, ← Finset.sum_mul, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsq i ab hab z) (Real.exp_pos _).le)
      refine lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      have hfin' : ∑ l : Fin (c.tube b).n, ∑ cd ∈ chartMultiIndices (k - 1),
          ∫⁻ z in endPeriod c.cut, ENNReal.ofReal ((G l cd z) ^ 2 * Real.exp (2 * δ * z 1)) < ⊤ := hfin
      exact lt_of_le_of_lt
        (Finset.single_le_sum (f := fun l : Fin (c.tube b).n =>
          ∑ cd ∈ chartMultiIndices (k - 1),
            ∫⁻ z in endPeriod c.cut, ENNReal.ofReal ((G l cd z) ^ 2 * Real.exp (2 * δ * z 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i)) hfin'
  have htail_lim : ∀ (dir : Fin 2) (b : Bool),
      Tendsto (fun n : ℕ => floerTailNorm (k - 1) δ c.cut
        (X.tubeExpr b (c.tube b) (fun z => (η - ηn n) z (planeDir dir)))) atTop (𝓝 0) := by
    intro dir b
    obtain ⟨G, hG, hfin⟩ := (hη_mem.2.2 dir).2 b
    choose Cj hCj0 hCj using fun j : Fin k => iterDeriv_tailStep_bounded j.val
    let C : ℝ := ∑ j : Fin k, Cj j
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => hCj0 j
    have hC : ∀ j ≤ k - 1, ∀ t, |iteratedDeriv j tailStep t| ≤ C := by
      intro j hj t
      have hjk : j < k := by have hk := nd.sq.small.1; omega
      exact (hCj ⟨j, hjk⟩ t).trans
        (Finset.single_le_sum (fun l _ => hCj0 l) (Finset.mem_univ (⟨j, hjk⟩ : Fin k)))
    let ψn : ℕ → ℝ → ℝ := fun n s => tailStep (s - ((M₀ + n : ℕ) : ℝ))
    have hψn_sm : ∀ n, ContDiff ℝ ∞ (ψn n) := fun n =>
      contDiff_tailStep.comp (contDiff_id.sub contDiff_const)
    have hψn_der : ∀ n j s, iteratedDeriv j (ψn n) s = iteratedDeriv j tailStep (s - ((M₀ + n : ℕ) : ℝ)) :=
      fun n j s => iteratedDeriv_comp_sub_const_fun tailStep ((M₀ + n : ℕ) : ℝ) j s
    have hψn_bd : ∀ n, ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j (ψn n) s| ≤ C := fun n j hj s => by
      rw [hψn_der]; exact hC j hj _
    let K : ℝ := ((k - 1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (k - 1) * C) ^ 2
    have hK0 : 0 ≤ K := by positivity
    let Gn : ℕ → Fin (c.tube b).n → ℕ × ℕ → PlaneCoord → ℝ := fun n i ab z =>
      ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv j (ψn n) (z 1) * G i (ab.1, ab.2 - j) z
    have hGn_jet : ∀ n, FloerTailJet (k - 1) c.cut
        (X.tubeExpr b (c.tube b) (fun z => (η - ηn n) z (planeDir dir))) (Gn n) := by
      intro n
      have hres := (tail_mul_axis_jet (δ := δ) hG (hψn_sm n) hC0 (hψn_bd n)).1
      intro i ab hab
      have h := hres i ab hab
      refine ⟨?_, h.2.1, h.2.2⟩
      refine word_congr_left ?_ _ h.1
      filter_upwards [ae_restrict_mem (FloerEndMap.isOpen_endStrip c.cut).measurableSet] with z hz
      have hz0 : 0 ≤ z 1 := le_trans c.zero_le_cut hz.le
      have hrefl : axialBump ((M₀ + n : ℕ) : ℝ) (reflectAt b z 1) = axialBump ((M₀ + n : ℕ) : ℝ) (z 1) := by
        cases b with
        | true => rfl
        | false => rw [FloerBridge.reflectAt_apply_one]; simp [axialBump_neg]
      have hsub_eq : (η - ηn n) (reflectAt b z) (planeDir dir) =
          (1 - axialBump ((M₀ + n : ℕ) : ℝ) (z 1)) • η (reflectAt b z) (planeDir dir) := by
        simp only [Pi.sub_apply, ηn, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          hrefl, sub_smul, one_smul]
      show ψn n (z 1) * X.tubeExpr b (c.tube b) (fun w => η w (planeDir dir)) z i =
        X.tubeExpr b (c.tube b) (fun w => (η - ηn n) w (planeDir dir)) z i
      simp only [FloerCylinderInput.tubeExpr, hsub_eq, _root_.map_smul, Pi.smul_apply, smul_eq_mul,
        ψn, one_sub_axialBump_eq_tailStep (Nat.cast_nonneg _) hz0]
      rfl
    have hdom_int : ∀ i, IntegrableOn (fun z => K * (∑ cd ∈ chartMultiIndices (k - 1), (G i cd z) ^ 2) *
        Real.exp (2 * δ * z 1)) (endPeriod c.cut) := by
      intro i
      have hsum_eq : (fun z => K * (∑ cd ∈ chartMultiIndices (k - 1), (G i cd z) ^ 2) *
            Real.exp (2 * δ * z 1)) =
          fun z => ∑ cd ∈ chartMultiIndices (k - 1), K * ((G i cd z) ^ 2 * Real.exp (2 * δ * z 1)) := by
        funext z; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]
      refine integrable_finset_sum _ fun cd hcd => Integrable.const_mul ?_ K
      have hm : AEStronglyMeasurable (fun z => (G i cd z) ^ 2 * Real.exp (2 * δ * z 1))
          (volume.restrict (endPeriod c.cut)) :=
        ((hG i cd hcd).2.2.mono_measure (FloerEndMap.period_le c.cut) |>.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).aestronglyMeasurable
      refine ⟨hm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine lt_of_le_of_lt ?_ hfin
      unfold floerTailJetPow
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun ab => ∫⁻ z in endPeriod c.cut,
        ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1))) (fun _ _ => zero_le _) hcd
    have hterm_lim : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
        Tendsto (fun n : ℕ => ∫ z in endPeriod c.cut, (Gn n i ab z) ^ 2 * Real.exp (2 * δ * z 1))
          atTop (𝓝 0) := by
      intro i ab hab
      have h0_eq : (0 : ℝ) = ∫ _ in endPeriod c.cut, (0 : ℝ) := by simp
      rw [h0_eq]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun z => K * (∑ cd ∈ chartMultiIndices (k - 1), (G i cd z) ^ 2) * Real.exp (2 * δ * z 1))
        (fun n => (((hGn_jet n i ab hab).2.2.mono_measure (FloerEndMap.period_le c.cut) |>.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).aestronglyMeasurable))
        (hdom_int i)
        (fun n => Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          exact mul_le_mul_of_nonneg_right
            ((tail_mul_axis_jet (δ := δ) hG (hψn_sm n) hC0 (hψn_bd n)).2 i ab hab z)
            (Real.exp_pos _).le)
        (Eventually.of_forall fun z => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max (z 1) 0) + 1)] with n hn
      have hlt : z 1 - ((M₀ + n : ℕ) : ℝ) < 0 := by
        have h1 : z 1 ≤ (Nat.ceil (max (z 1) 0) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
        have h2 : (Nat.ceil (max (z 1) 0) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simp only [Nat.cast_add]; linarith
      have hder0 : ∀ j, iteratedDeriv j (ψn n) (z 1) = 0 := fun j => by
        rw [hψn_der]
        have hev : tailStep =ᶠ[𝓝 (z 1 - ((M₀ + n : ℕ) : ℝ))] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu; exact tailStep_zero hu.le
        rw [hev.iteratedDeriv_eq j, iteratedDeriv_const_zero_fun]
      have hG0 : Gn n i ab z = 0 := by
        simp only [Gn, hder0, mul_zero, zero_mul, Finset.sum_const_zero]
      simp [hG0]
    have hpow_lim : Tendsto (fun n : ℕ =>
        ∑ i : Fin (c.tube b).n, ∑ ab ∈ chartMultiIndices (k - 1),
          ∫ z in endPeriod c.cut, (Gn n i ab z) ^ 2 * Real.exp (2 * δ * z 1)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin (c.tube b).n, ∑ _ab ∈ chartMultiIndices (k - 1), (0 : ℝ) := by simp
      rw [h0]
      exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun ab hab => hterm_lim i ab hab
    have hsqrt_lim : Tendsto (fun n : ℕ =>
        Real.sqrt (∑ i : Fin (c.tube b).n, ∑ ab ∈ chartMultiIndices (k - 1),
          ∫ z in endPeriod c.cut, (Gn n i ab z) ^ 2 * Real.exp (2 * δ * z 1))) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hpow_lim
      rwa [Real.sqrt_zero] at h
    refine squeeze_zero (fun n => ENNReal.toReal_nonneg) (fun n => ?_) hsqrt_lim
    have hGn_int : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
        IntegrableOn (fun z => (Gn n i ab z) ^ 2 * Real.exp (2 * δ * z 1)) (endPeriod c.cut) := fun i ab hab =>
      (hdom_int i).mono'
        (((hGn_jet n i ab hab).2.2.mono_measure (FloerEndMap.period_le c.cut) |>.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_coord 1))).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          exact mul_le_mul_of_nonneg_right
            ((tail_mul_axis_jet (δ := δ) hG (hψn_sm n) hC0 (hψn_bd n)).2 i ab hab z)
            (Real.exp_pos _).le)
    have hmeas_ep : MeasurableSet (endPeriod c.cut) := by
      have : endPeriod c.cut = strip01 ∩ {z : PlaneCoord | c.cut ≤ z 1} := by
        ext z; simp [endPeriod, strip01, mem_Ico, and_assoc]
      rw [this]
      exact measurableSet_strip01.inter (isClosed_le continuous_const (continuous_coord 1)).measurableSet
    have hjet_eq : floerTailJetPow (k - 1) δ c.cut (Gn n) =
        ENNReal.ofReal (∑ i : Fin (c.tube b).n, ∑ ab ∈ chartMultiIndices (k - 1),
          ∫ z in endPeriod c.cut, (Gn n i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
      unfold floerTailJetPow
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun ab _ =>
        setIntegral_nonneg hmeas_ep fun z _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun ab _ =>
        setIntegral_nonneg hmeas_ep fun z _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine Finset.sum_congr rfl fun ab hab => ?_
      exact (ofReal_integral_eq_lintegral_ofReal (hGn_int i ab hab)
        (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).symm
    have hfin_n : floerTailJetPow (k - 1) δ c.cut (Gn n) < ⊤ := by
      rw [hjet_eq]; exact ENNReal.ofReal_lt_top
    refine (floerTailNorm_le_of_jet (hGn_jet n) hfin_n).trans_eq ?_
    have hsum_nn : 0 ≤ ∑ i : Fin (c.tube b).n, ∑ ab ∈ chartMultiIndices (k - 1),
        ∫ z in endPeriod c.cut, (Gn n i ab z) ^ 2 * Real.exp (2 * δ * z 1) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ab _ =>
        setIntegral_nonneg hmeas_ep fun z _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [hjet_eq, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hsum_nn, Real.sqrt_eq_rpow]
  have hnorm_lim : Tendsto (fun n : ℕ => c.targetNorm (η - ηn n)) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, c.targetNorm (η - ηn n) =
        ∑ dir : Fin 2, ∑ b : Bool, floerTailNorm (k - 1) δ c.cut
          (X.tubeExpr b (c.tube b) (fun z => (η - ηn n) z (planeDir dir))) := fun n => by
      unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
      refine Finset.sum_congr rfl fun dir _ => ?_
      have hcore0 : ∀ j : Fin c.m, chartSobolevNormVec (c.patch j).region (k - 1) 2
          ((c.patch j).expr (fun z => (η - ηn n) z (planeDir dir))) = 0 := fun j => by
        unfold chartSobolevNormVec
        refine Finset.sum_eq_zero fun i _ => ?_
        have hzero : (fun z => (c.patch j).expr (fun w => (η - ηn n) w (planeDir dir)) z i) =ᵐ[volume.restrict (c.patch j).region]
            (0 : PlaneCoord → ℝ) := by
          filter_upwards [ae_restrict_mem (c.patch j).isOpen_region.measurableSet] with z hz
          have hle : |z 1| ≤ ((M₀ + n : ℕ) : ℝ) :=
            (hM₀_pat j z hz).trans (Nat.cast_le.2 (Nat.le_add_right M₀ n))
          simp only [FloerPatch.expr, Pi.sub_apply, ηn, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.smul_apply, axialBump_one hle, one_smul, sub_self,
            ContinuousLinearMap.zero_apply, map_zero, Pi.zero_apply]
        have h0 : IsChartSobolev (c.patch j).region (k - 1) 2 (0 : PlaneCoord → ℝ) :=
          ⟨fun _ _ => 0, fun ab _ => ⟨word_zero (c.patch j).region (chartDirectionWord ab), Memℒp.zero⟩⟩
        have hinv := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (c.patch j).region
          (c.patch j).isOpen_region (k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _ hzero
          ((ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (c.patch j).region
            (c.patch j).isOpen_region (k - 1) 2 ⟨by norm_num, by norm_num⟩ _ _ hzero.symm h0).1)).2.2
        rw [hinv]
        have hpow0 : chartSobolevNormPow (c.patch j).region (k - 1) 2 (0 : PlaneCoord → ℝ) = 0 := by
          refine le_zero_iff.1 ((iInf₂_le (fun _ _ => (0 : ℝ))
            (fun ab _ => ⟨word_zero (c.patch j).region (chartDirectionWord ab), Memℒp.zero⟩)).trans ?_)
          simp only [chartJetNormPow, enorm_zero, nnnorm_zero, ENNReal.coe_zero, ENNReal.toReal_ofNat,
            ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), lintegral_zero,
            Finset.sum_const_zero, le_rfl]
        unfold chartSobolevNorm chartSobolevENorm
        rw [hpow0, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_toReal]
      change ∑ x : Fin c.m, chartSobolevNormVec (c.patch x).region (k - 1) 2
          ((c.patch x).expr fun y => ((η - ηn n) y) (planeDir dir)) +
        ∑ x : Bool, floerTailNorm (k - 1) δ c.cut
          (X.tubeExpr x (c.tube x) fun y => ((η - ηn n) y) (planeDir dir)) = _
      simp only [hcore0, Finset.sum_const_zero, zero_add]
    simp_rw [heq]
    have h0 : (0 : ℝ) = ∑ _dir : Fin 2, ∑ _b : Bool, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finset_sum _ fun dir _ => tendsto_finset_sum _ fun b _ => htail_lim dir b
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hnorm_lim ε hε)
  have hN' : c.targetNorm (η - ηn N) < ε := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
      exact Finset.sum_nonneg fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))] at h
    exact h
  obtain ⟨y', hy'⟩ := rs.mtq.isRealization.surj (ηn N) (hηn_mem N)
  refine ⟨y', ηn N, hy', ⟨((M₀ + N : ℕ) : ℝ) + 1, fun z hz => ?_⟩, ?_⟩
  · simp only [ηn, axialBump_zero hz, zero_smul]
  · have hsub_rel : rs.mtq.rel (y - y') (η - ηn N) := by
      have hneg := rs.mtq.isRealization.rel_smul (-1 : ℝ) y' (ηn N) hy'
      rw [neg_one_smul, neg_one_smul] at hneg
      have hadd := rs.mtq.isRealization.rel_add y (-y') η (-ηn N) hη hneg
      simpa [sub_eq_add_neg] using hadd
    rw [rs.mtq.isRealization.norm_rep (y - y') (η - ηn N) hsub_rel]
    exact hN'


end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
