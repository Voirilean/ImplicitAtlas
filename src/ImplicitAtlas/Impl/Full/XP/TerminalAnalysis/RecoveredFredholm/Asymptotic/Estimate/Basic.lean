import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Gradient.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Bootstrap.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Linear.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Compose.Basic

/-!
# Interior derivative estimate for the disc equation

Assembly of `gradientBound` (Gradient/Basic), `bootstrap` (Bootstrap/Basic), the composition
estimate `compose_bound_k` / `diff_bound` (Compose/Basic) and `linearEstimate` (Linear/Basic,
already in the main line) into `ImplicitAtlas.Full.EL.InteriorEstimateClaim`.

The paper's strategy (Pardon, "Implicit atlases and ..." §…) is reproduced verbatim:
on a ball of radius `ρ` where the perturbed map `w = u + ξ` stays `δ`-close to `u`,
the gradient bound turns the disc equation into a bound `‖fderiv w‖ ≤ K₁`; the bootstrap
estimate upgrades it to derivative bounds `C_b` for `w` up to order `k + 2`; the composition
`y ↦ j (w y)` then inherits bounds by the Faà-di-Bruno expansion; and the linear estimate,
fed with `B = j ∘ w` and the identity
`fderiv ξ (planeDir 0) + j (w) (fderiv ξ (planeDir 1)) = (j (u) - j (w)) (fderiv u (planeDir 1))`
(a consequence of both disc equations), yields the claimed interior estimate at `localCentre`.
-/

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate

open BootstrapAux ComposeAux ImplicitAtlas.Full.EL

noncomputable section

/-! ### Geometry of the square -/

section Geometry

theorem localCentre_coord (i : Fin 2) : localCentre i = (1 : ℝ) / 2 := by
  fin_cases i <;> norm_num [localCentre]

theorem localCentre_mem_localSquare : localCentre ∈ localSquare := by
  show localCentre 0 ∈ Set.Icc (0 : ℝ) 1 ∧ localCentre 1 ∈ Set.Icc (0 : ℝ) 1
  norm_num [localCentre_coord]

theorem convex_localSquare : Convex ℝ localSquare := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  show (a • x + b • y) 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (a • x + b • y) 1 ∈ Set.Icc (0 : ℝ) 1
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
  rw [h0, h1]
  constructor
  · constructor
    · nlinarith [mul_nonneg ha hx0.1, mul_nonneg hb hy0.1]
    · nlinarith [mul_nonneg ha hx0.1, mul_nonneg hb hy0.1, mul_le_mul_of_nonneg_left hx0.2 ha,
        mul_le_mul_of_nonneg_left hy0.2 hb]
  · constructor
    · nlinarith [mul_nonneg ha hx1.1, mul_nonneg hb hy1.1]
    · nlinarith [mul_nonneg ha hx1.1, mul_nonneg hb hy1.1, mul_le_mul_of_nonneg_left hx1.2 ha,
        mul_le_mul_of_nonneg_left hy1.2 hb]

theorem coord_le {x : PlaneCoord} (i : Fin 2) : |x i - localCentre i| ≤ ‖x - localCentre‖ := by
  have hle := abs_coord_le (x - localCentre) i
  rw [show (x - localCentre) i = x i - localCentre i by simp [PiLp.sub_apply]] at hle
  exact hle

theorem coord_mem_Ioo {x : PlaneCoord} {r : ℝ} (hr : r ≤ 1 / 4) (h : ‖x - localCentre‖ < r)
    (i : Fin 2) : x i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc := coord_le (x := x) i
  rw [localCentre_coord] at hc
  rw [abs_le] at hc
  have hq : (0 : ℝ) < 1 / 2 - 1 / 4 := by norm_num
  have hq2 : (1 : ℝ) / 2 + 1 / 4 < 1 := by norm_num
  constructor <;> linarith

theorem coord_mem_Icc {x : PlaneCoord} {r : ℝ} (hr : r ≤ 1 / 4) (h : ‖x - localCentre‖ ≤ r)
    (i : Fin 2) : x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := coord_le (x := x) i
  rw [localCentre_coord] at hc
  have h1 := le_abs_self (x i - (1 : ℝ) / 2)
  have h2 := neg_le_abs (x i - (1 : ℝ) / 2)
  have hq : (0 : ℝ) < 1 / 2 - 1 / 4 := by norm_num
  have hq2 : (1 : ℝ) / 2 + 1 / 4 < 1 := by norm_num
  constructor <;> linarith

theorem ball_subset_localSquare {r : ℝ} (hr : r ≤ 1 / 4) : ball localCentre r ⊆ localSquare := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  show x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  exact ⟨Set.Ioo_subset_Icc_self (coord_mem_Ioo hr hx 0), Set.Ioo_subset_Icc_self (coord_mem_Ioo hr hx 1)⟩

theorem closedBall_subset_localSquare {r : ℝ} (hr : r ≤ 1 / 4) :
    closedBall localCentre r ⊆ localSquare := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  show x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1
  exact ⟨coord_mem_Icc hr hx 0, coord_mem_Icc hr hx 1⟩

theorem ball_subset_interior_localSquare {r : ℝ} (hr : r ≤ 1 / 4) :
    ball localCentre r ⊆ interior localSquare := interior_maximal (ball_subset_localSquare hr) isOpen_ball

theorem localSquare_subset_closedBall : localSquare ⊆ closedBall localCentre 1 := by
  intro x hx
  obtain ⟨hx0, hx1⟩ := hx
  rw [Set.mem_Icc] at hx0 hx1
  have hL : localCentre 0 = (1 : ℝ) / 2 := localCentre_coord 0
  have hL1 : localCentre 1 = (1 : ℝ) / 2 := localCentre_coord 1
  have hq0 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have hb0 : ‖x 0 - localCentre 0‖ ≤ 1 / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hb1 : ‖x 1 - localCentre 1‖ ≤ 1 / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), one_pow,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  have e0 : ‖x 0 - localCentre 0‖ ^ 2 ≤ 1 / 4 := by
    calc ‖x 0 - localCentre 0‖ ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb0 2
      _ = 1 / 4 := by norm_num
  have e1 : ‖x 1 - localCentre 1‖ ^ 2 ≤ 1 / 4 := by
    calc ‖x 1 - localCentre 1‖ ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
      _ = 1 / 4 := by norm_num
  have hq : (1 : ℝ) / 4 + 1 / 4 = 1 / 2 := by norm_num
  have hq2 : (1 : ℝ) / 2 ≤ 1 := by norm_num
  linarith

theorem isCompact_localSquare : IsCompact localSquare := by
  have hclosed : IsClosed localSquare :=
    (((isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) 1)).preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) 1)).preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  exact (isCompact_closedBall localCentre 1).of_isClosed_subset hclosed localSquare_subset_closedBall

end Geometry

/-! ### The interior estimate -/

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem interiorEstimateClaim : InteriorEstimateClaim := by
  refine ⟨2, fun k => k + 4, fun k => le_trans (by norm_num : (2 : ℕ) ≤ 4) (Nat.le_add_left 4 k), ?_⟩
  intro n B₀ hB₀
  obtain ⟨δ, hδ, hgrad⟩ := gradientBound n B₀ hB₀
  refine ⟨δ / 2, by positivity, ?_⟩
  intro k B hB
  have hB0 : (0 : ℝ) ≤ B := le_trans hB₀.le hB
  have hB1 : (0 : ℝ) < B₀ + 1 := by linarith
  obtain ⟨ρ, hρpos, hρ4, hρδ⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ ρ ≤ δ / (4 * (B₀ + 1)) :=
    ⟨min (1 / 4) (δ / (4 * (B₀ + 1))), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hr2 : 0 < ρ / 2 := by positivity
  have hr24 : ρ / 2 ≤ 1 / 4 := by linarith
  have hr4 : 0 < ρ / 4 := by positivity
  have hr44 : ρ / 4 ≤ 1 / 4 := by linarith
  obtain ⟨K₁, hK₁pos, hK₁⟩ := hgrad ρ hρpos hρ4
  obtain ⟨C_b, hCbpos, hCb⟩ :=
    bootstrap n (ρ / 2) hr2 hr24 (k + 2) (max (B + 1) K₁) (hK₁pos.le.trans (le_max_right (B + 1) K₁))
  set Cv := max 1 (C_b + B) with hCvdef
  have hCv1 : 1 ≤ Cv := le_max_left _ _
  have hCvb : C_b ≤ Cv := by
    have : C_b ≤ C_b + B := by linarith
    exact le_trans this (le_max_right _ _)
  have hBCv : B ≤ Cv := by
    have : B ≤ C_b + B := by linarith
    exact le_trans this (le_max_right _ _)
  set F := ((k + 2 : ℕ) : ℝ) + 2 * n * Cv with hFdef
  have hF0 : 0 ≤ F := by
    have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℕ) ≤ k + 2)
    have h2 : (0 : ℝ) ≤ 2 * n * Cv := by positivity
    linarith
  have hF1 : 1 ≤ F := by
    have h1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℕ) ≤ k + 2)
    have h2 : (0 : ℝ) ≤ 2 * n * Cv := by positivity
    linarith
  have hFdef' : ((k + 2 : ℕ) : ℝ) + 2 * n * Cv ≤ F := by
    simpa only [hFdef] using le_rfl
  set Kd := ((k + 2 : ℕ) : ℝ) * B + 2 * n * B with hKddef
  have hKd0 : 0 ≤ Kd := by
    rw [hKddef]
    positivity
  have h2Kpos : (0 : ℝ) < ((2 ^ (k + 2) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by norm_num) (k + 2)
  set K := ((2 ^ (k + 2) : ℕ) : ℝ) ^ 2 * (Kd + 1) * B * F ^ (k + 2) with hKdef
  have hFpos : 0 < F := lt_of_lt_of_le zero_lt_one hF1
  have hKpos : 0 < K := by
    rw [hKdef]
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos h2Kpos) (by linarith)) (lt_of_lt_of_le hB₀ hB))
      (pow_pos hFpos _)
  obtain ⟨C_l, hC_lpos, hC_l⟩ := linearEstimate n (ρ / 4) hr4 hr44 k K hKpos.le
  refine ⟨C_l, hC_lpos, ?_⟩
  intro j u hunit hu hl₀ hlB ξ hξε hw
  set w : PlaneCoord → BallModel n := u + ξ with hwdef
  have hwu : w - u = ξ := by
    rw [hwdef]
    funext y
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  -- smoothness and range
  have hξS : ∀ x ∈ localSquare, ContDiffAt ℝ ∞ ξ x := by
    intro x hx
    have h : ContDiffAt ℝ ∞ (w - u) x := (hw.1 x hx).sub (hu.1 x hx)
    rw [hwu] at h
    exact h
  have hwρ : ContDiffOn ℝ ∞ w (ball localCentre ρ) := fun x hx =>
    (hw.1 x (closedBall_subset_localSquare hρ4 (ball_subset_closedBall hx))).contDiffWithinAt
  have huρ : ContDiffOn ℝ ∞ u (ball localCentre ρ) := fun x hx =>
    (hu.1 x (closedBall_subset_localSquare hρ4 (ball_subset_closedBall hx))).contDiffWithinAt
  have hwρ2 : ContDiffOn ℝ ∞ w (ball localCentre (ρ / 2)) := fun x hx =>
    (hw.1 x (closedBall_subset_localSquare hr24 (ball_subset_closedBall hx))).contDiffWithinAt
  have hwρ4 : ContDiffOn ℝ ∞ w (ball localCentre (ρ / 4)) := fun x hx =>
    (hw.1 x (closedBall_subset_localSquare hr44 (ball_subset_closedBall hx))).contDiffWithinAt
  have huρ4 : ContDiffOn ℝ ∞ u (ball localCentre (ρ / 4)) := fun x hx =>
    (hu.1 x (closedBall_subset_localSquare hr44 (ball_subset_closedBall hx))).contDiffWithinAt
  have hξρ4 : ContDiffOn ℝ ∞ ξ (ball localCentre (ρ / 4)) := fun x hx =>
    (hξS x (closedBall_subset_localSquare hr44 (ball_subset_closedBall hx))).contDiffWithinAt
  have hwmρ : MapsTo w (closedBall localCentre ρ) (ball 0 1) := fun y hy =>
    hw.2.1 (closedBall_subset_localSquare hρ4 hy)
  have hwmρ4 : MapsTo w (closedBall localCentre (ρ / 4)) (ball 0 1) := fun y hy =>
    hw.2.1 (closedBall_subset_localSquare hr44 hy)
  have humρ4 : MapsTo u (closedBall localCentre (ρ / 4)) (ball 0 1) := fun y hy =>
    hu.2.1 (closedBall_subset_localSquare hr44 hy)
  -- the disc equations
  have huEqρ4 : ∀ x ∈ ball localCentre (ρ / 4),
      fderiv ℝ u x (planeDir 0) + j (u x) (fderiv ℝ u x (planeDir 1)) = 0 := fun x hx =>
    hu.2.2 x (ball_subset_interior_localSquare hr44 hx)
  have hwEqρ : ∀ x ∈ ball localCentre ρ,
      fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0 := fun x hx =>
    hw.2.2 x (ball_subset_interior_localSquare hρ4 hx)
  have hwEqρ2 : ∀ x ∈ ball localCentre (ρ / 2),
      fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0 := fun x hx =>
    hw.2.2 x (ball_subset_interior_localSquare hr24 hx)
  have hwEqρ4 : ∀ x ∈ ball localCentre (ρ / 4),
      fderiv ℝ w x (planeDir 0) + j (w x) (fderiv ℝ w x (planeDir 1)) = 0 := fun x hx =>
    hw.2.2 x (ball_subset_interior_localSquare hr44 hx)
  -- bounds on u
  have hlB4 : ∀ m ≤ k + 4, (∀ z ∈ ball 0 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B) ∧
      ∀ x ∈ localSquare, ‖iteratedFDeriv ℝ m u x‖ ≤ B := fun m hm => hlB m hm
  have huB : ∀ m ≤ k + 4, ∀ y ∈ ball localCentre (ρ / 4), ‖iteratedFDeriv ℝ m u y‖ ≤ B := fun m hm y hy =>
    (hlB4 m hm).2 y (ball_subset_localSquare hr44 hy)
  -- the mean value estimate for u
  have huMVT : ∀ y ∈ closedBall localCentre ρ, ‖u y - u localCentre‖ ≤ B₀ * ‖y - localCentre‖ := by
    intro y hy
    have hd : ∀ x ∈ localSquare, DifferentiableAt ℝ u x := fun z hz =>
      (hu.1 z hz).differentiableAt (mod_cast le_top)
    have hfd : ∀ x ∈ localSquare, ‖fderiv ℝ u x‖ ≤ B₀ := by
      intro z hz
      have h1 : ‖fderiv ℝ u z‖ = ‖iteratedFDeriv ℝ 0 (fderiv ℝ u) z‖ :=
        norm_iteratedFDeriv_zero.symm
      rw [h1, norm_iteratedFDeriv_fderiv]
      exact (hl₀ 1 (by omega)).2 z hz
    exact convex_localSquare.norm_image_sub_le_of_norm_fderiv_le hd hfd localCentre_mem_localSquare
      (closedBall_subset_localSquare hρ4 hy)
  -- oscillation of w
  have hρδ' : (B₀ + 1) * ρ ≤ δ / 4 := by
    have hA : δ / (4 * (B₀ + 1)) * (4 * (B₀ + 1)) = δ := div_mul_cancel₀ δ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hρδ hB1.le
    nlinarith
  have hosc : ∀ y ∈ ball localCentre ρ, ‖w y - u localCentre‖ ≤ δ := by
    intro y hy
    have hy' : y ∈ closedBall localCentre ρ := ball_subset_closedBall hy
    have hξy : ‖ξ y‖ < δ / 2 := hξε y (ball_subset_localSquare hρ4 hy)
    have e : w y - u localCentre = (u y - u localCentre) + ξ y := by
      rw [hwdef]
      simp only [Pi.add_apply]
      abel
    rw [e]
    have hyr : ‖y - localCentre‖ < ρ := by
      have h := mem_ball.1 hy
      rw [dist_eq_norm] at h
      exact h
    have hnn : (0 : ℝ) ≤ B₀ := hB₀.le
    calc ‖(u y - u localCentre) + ξ y‖ ≤ ‖u y - u localCentre‖ + ‖ξ y‖ := norm_add_le _ _
      _ ≤ B₀ * ‖y - localCentre‖ + δ / 2 := add_le_add (huMVT y hy') (le_of_lt hξy)
      _ ≤ (B₀ + 1) * ρ + δ / 2 := by
          have hBr : B₀ * ‖y - localCentre‖ ≤ B₀ * ρ :=
            mul_le_mul_of_nonneg_left (le_of_lt hyr) hnn
          linarith
      _ ≤ δ := by
          have hδ0 : (0 : ℝ) ≤ δ := hδ.le
          linarith
  -- gradient bound on the half ball
  have hgradK : ∀ x ∈ ball localCentre (ρ / 2), ‖fderiv ℝ w x‖ ≤ K₁ :=
    hK₁ j w (u localCentre) hunit (fun m hm z hz => (hl₀ m hm).1 z hz)
      (fun x hx => hw.1 x (closedBall_subset_localSquare hρ4 hx)) hwmρ hwEqρ hosc
  -- bootstrap on the quarter ball
  have hE : (ρ / 2 / 2 : ℝ) = ρ / 4 := by ring
  have hbm : ∀ m ≤ k + 2, ∀ y ∈ ball localCentre (ρ / 4), ‖iteratedFDeriv ℝ m w y‖ ≤ C_b := by
    have h := hCb j w hunit (fun m hm z hz =>
      ((hlB4 m hm).1 z hz).trans ((by linarith : B ≤ B + 1).trans (le_max_left (B + 1) K₁)))
      (fun x hx => hw.1 x (closedBall_subset_localSquare hr24 hx))
      (fun y hy => hw.2.1 (closedBall_subset_localSquare hr24 hy)) hwEqρ2
      (fun x hx => le_trans (hgradK x hx) (le_max_right (B + 1) K₁))
    intro m hm y hy
    refine h m hm y ?_
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [hE]
    exact hy
  have hbC : ∀ m ≤ k + 2, ∀ y ∈ ball localCentre (ρ / 4), ‖iteratedFDeriv ℝ m w y‖ ≤ Cv :=
    fun m hm y hy => le_trans (hbm m hm y hy) hCvb
  -- the composition B := j ∘ w
  have hJw4 : ContDiffOn ℝ ∞ (fun y => j (w y)) (ball localCentre (ρ / 4)) := by
    have h := ContDiffOn.comp hunit.1 hwρ4 (fun y hy => hwmρ4 (ball_subset_closedBall hy))
    simpa [Function.comp_def] using h
  have hJu4 : ContDiffOn ℝ ∞ (fun y => j (u y)) (ball localCentre (ρ / 4)) := by
    have h := ContDiffOn.comp hunit.1 huρ4 (fun y hy => humρ4 (ball_subset_closedBall hy))
    simpa [Function.comp_def] using h
  have hA4 : ContDiffOn ℝ ∞ (fun y => j (u y) - j (w y)) (ball localCentre (ρ / 4)) := hJu4.sub hJw4
  have hBv4 : ContDiffOn ℝ ∞ (D [1] u) (ball localCentre (ρ / 4)) := contDiffOn_D isOpen_ball huρ4 [1]
  have hJw2 : ContDiffOn ℝ ∞ (fun y => j (w y)) (ball localCentre (ρ / 2)) := by
    have h := ContDiffOn.comp hunit.1 hwρ2
      (fun y hy => hwmρ (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
    simpa [Function.comp_def] using h
  have hBJ : ∀ x ∈ closedBall localCentre (ρ / 4), ContDiffAt ℝ ∞ (fun y => j (w y)) x := fun y hy =>
    hJw2.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hy))
  have hjB : ∀ z ∈ ball 0 1, ∀ m ≤ k + 2, ‖iteratedFDeriv ℝ m j z‖ ≤ B := fun z hz m hm =>
    (hlB4 m (by omega)).1 z hz
  have hB4 : ∀ m ≤ k + 2, ∀ x ∈ ball localCentre (ρ / 4),
      ‖iteratedFDeriv ℝ m (fun y => j (w y)) x‖ ≤ K := by
    intro m hm x hx
    refine (ComposeAux.norm_iterated_le isOpen_ball hJw4 m hx).trans ?_
    have hsum : ∑ α : Fin m → Fin 2, ‖D (List.ofFn α) (fun y => j (w y)) x‖ ≤
        ∑ α : Fin m → Fin 2, B * F ^ (m : ℕ) := by
      refine Finset.sum_le_sum fun α _ => ?_
      have h := compose_bound_k j isOpen_ball hwρ4 hunit.1
        (fun y hy => hwmρ4 (ball_subset_closedBall hy)) (List.ofFn α) hx (k + 2)
        (by rw [List.length_ofFn]; exact hm) Cv hFdef' hCv1 B hB0 hbC hjB
      rw [List.length_ofFn] at h
      exact h
    refine hsum.trans ?_
    simp only [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, nsmul_eq_mul]
    have h2m : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by
      exact_mod_cast pow_le_pow_right₀ one_le_two (by omega)
    have hFm : F ^ (m : ℕ) ≤ F ^ (k + 2) := pow_le_pow_right₀ hF1 (by omega)
    have h2K0 : (0 : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := h2Kpos.le
    have hA : ((2 ^ m : ℕ) : ℝ) * (B * F ^ (m : ℕ)) ≤
        ((2 ^ (k + 2) : ℕ) : ℝ) * (B * F ^ (k + 2)) :=
      mul_le_mul h2m (mul_le_mul_of_nonneg_left hFm hB0) (mul_nonneg hB0 (pow_nonneg hF0 _))
        h2K0
    have hB : ((2 ^ (k + 2) : ℕ) : ℝ) * (B * F ^ (k + 2)) ≤
        ((2 ^ (k + 2) : ℕ) : ℝ) * (((Kd + 1) * B) * F ^ (k + 2)) := by
      have h1 : B * F ^ (k + 2) ≤ ((Kd + 1) * B) * F ^ (k + 2) := by
        have h2 : B ≤ (Kd + 1) * B := by
          calc B = 1 * B := (one_mul B).symm
            _ ≤ (Kd + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB0
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hF0 _)
      exact mul_le_mul_of_nonneg_left h1 h2K0
    have hC : ((2 ^ (k + 2) : ℕ) : ℝ) * (((Kd + 1) * B) * F ^ (k + 2)) ≤
        ((2 ^ (k + 2) : ℕ) : ℝ) ^ 2 * (Kd + 1) * B * F ^ (k + 2) := by
      have h2K1 : (1 : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by
        have hn : (1 : ℕ) ≤ 2 ^ (k + 2) := by
          have h := pow_pos (by norm_num : (0 : ℕ) < 2) (k + 2)
          omega
        exact_mod_cast hn
      have hY : 0 ≤ ((Kd + 1) * B) * F ^ (k + 2) :=
        mul_nonneg (mul_nonneg (by linarith) hB0) (pow_nonneg hF0 _)
      have h1 : (1 : ℝ) * (((Kd + 1) * B) * F ^ (k + 2)) ≤
          ((2 ^ (k + 2) : ℕ) : ℝ) * (((Kd + 1) * B) * F ^ (k + 2)) :=
        mul_le_mul_of_nonneg_right h2K1 hY
      rw [pow_two]
      nlinarith [h1, h2K0]
    rw [hKdef]
    nlinarith [hA, hB, hC]
  -- the linearized operator
  have hgρ4 : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ ξ y (planeDir 0) + j (w y) (fderiv ℝ ξ y (planeDir 1)))
      (ball localCentre (ρ / 4)) :=
    (contDiffOn_D isOpen_ball hξρ4 [0]).add ((hJw4).clm_apply (contDiffOn_D isOpen_ball hξρ4 [1]))
  have hid : ∀ x ∈ ball localCentre (ρ / 4),
      D [0] ξ x + j (w x) (D [1] ξ x) = (j (u x) - j (w x)) (D [1] u x) := by
    intro x hx
    have hxi1 : D [1] ξ x = D [1] w x - D [1] u x := by
      have h := D_sub isOpen_ball hwρ4 huρ4 [1] hx
      rw [hwu] at h
      exact h
    have hxi0 : D [0] ξ x = D [0] w x - D [0] u x := by
      have h := D_sub isOpen_ball hwρ4 huρ4 [0] hx
      rw [hwu] at h
      exact h
    have eW : D [0] w x + j (w x) (D [1] w x) = 0 := hwEqρ4 x hx
    have eU : D [0] u x + j (u x) (D [1] u x) = 0 := huEqρ4 x hx
    rw [hxi0, hxi1, map_sub, ContinuousLinearMap.sub_apply]
    have hW : D [0] w x = -(j (w x) (D [1] w x)) := eq_neg_of_add_eq_zero_left eW
    have hU : D [0] u x = -(j (u x) (D [1] u x)) := eq_neg_of_add_eq_zero_left eU
    rw [hW, hU]
    abel
  have hE2 : EqOn (fun y => fderiv ℝ ξ y (planeDir 0) + j (w y) (fderiv ℝ ξ y (planeDir 1)))
      (fun y => (j (u y) - j (w y)) (D [1] u y)) (ball localCentre (ρ / 4)) := fun x hx => hid x hx
  have hsub' : ∀ β : List (Fin 2), ∀ y ∈ ball localCentre (ρ / 4), D β ξ y = D β w y - D β u y := by
    intro β y hy
    have h := D_sub isOpen_ball hwρ4 huρ4 β hy
    rw [hwu] at h
    exact h
  have hB5 : ∀ m ≤ k + 2, ∀ x ∈ ball localCentre (ρ / 4),
      ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ ξ y (planeDir 0) + j (w y) (fderiv ℝ ξ y (planeDir 1))) x‖ ≤
        K * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖ := by
    intro m hm x hx
    have hSx0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsingle : ∀ i ≤ m, ‖iteratedFDeriv ℝ i ξ x‖ ≤
        ∑ i' ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i' ξ x‖ := fun i hi =>
      Finset.single_le_sum (f := fun i' => ‖iteratedFDeriv ℝ i' ξ x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have hξ0 : ‖ξ x‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖ := by
      have h := hsingle 0 (Nat.zero_le _)
      rwa [norm_iteratedFDeriv_zero] at h
    refine (ComposeAux.norm_iterated_le isOpen_ball hgρ4 m hx).trans ?_
    have hstep : ∀ α : Fin m → Fin 2,
        ‖D (List.ofFn α) (fun y => fderiv ℝ ξ y (planeDir 0) + j (w y) (fderiv ℝ ξ y (planeDir 1))) x‖ ≤
          ((2 ^ m : ℕ) : ℝ) *
            (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) := by
      intro α
      have hprod : D (List.ofFn α) (fun y => (j (u y) - j (w y)) (D [1] u y)) x =
          ((splits (List.ofFn α)).map fun s => D s.1 (fun y => j (u y) - j (w y)) x (D s.2 (D [1] u) x)).sum :=
        D_clm_apply isOpen_ball hA4 hBv4 (List.ofFn α) hx
      rw [D_congr hE2 isOpen_ball (List.ofFn α) hx, hprod]
      have hlenα : (List.ofFn α).length = m := List.length_ofFn α
      have hterm : ∀ s ∈ splits (List.ofFn α),
          ‖D s.1 (fun y => j (u y) - j (w y)) x (D s.2 (D [1] u) x)‖ ≤
            Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (s.1.length : ℕ) * B := by
        intro s hs
        have hsplit := splits_length (List.ofFn α) s hs
        rw [hlenα] at hsplit
        have hak' : s.1.length ≤ k + 2 := Nat.le_trans (Nat.le_add_right _ _) (hsplit ▸ hm)
        have hlen2' : s.2.length ≤ k + 2 := Nat.le_trans (Nat.le_add_left _ _) (hsplit ▸ hm)
        have hA : ‖D s.1 (fun y => j (u y) - j (w y)) x‖ ≤
            Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (s.1.length : ℕ) := by
          have h1 : D s.1 (fun y => j (u y) - j (w y)) x =
              D s.1 (fun y => j (u y)) x - D s.1 (fun y => j (w y)) x :=
            D_sub isOpen_ball hJu4 hJw4 s.1 hx
          rw [h1, norm_sub_rev]
          have h2 := diff_bound j isOpen_ball hwρ4 huρ4 hξρ4 hunit.1
            (fun y hy => hwmρ4 (ball_subset_closedBall hy))
            (fun y hy => humρ4 (ball_subset_closedBall hy)) hsub' s.1 hx
            (k + 2) hak' Cv hFdef' hCv1 hB0 (fun m' hm' y hy => hbC m' (Nat.le_trans hm' hak') y hy)
            (fun m' hm' y hy => le_trans (huB m'
              (Nat.le_trans (Nat.le_trans hm' hak')
                (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right k 2)))) y hy) hBCv)
            (fun m' hm' => hsingle m' (hsplit ▸ Nat.le_trans hm' (Nat.le_add_right _ _))) hξ0 hSx0
            (fun z hz m' hm' => (hlB4 m' (Nat.le_trans (Nat.le_trans hm' (Nat.succ_le_succ hak'))
              (Nat.le_succ _))).1 z hz)
          rw [← hKddef] at h2
          exact h2
        have hBv : ‖D s.2 (D [1] u) x‖ ≤ B := by
          have hD : D s.2 (D [1] u) x = D (s.2 ++ [1]) u x := congrFun (D_append s.2 [1] u).symm x
          rw [hD]
          refine le_trans (norm_D_le isOpen_ball huρ4 _ hx) ?_
          rw [List.length_append, List.length_singleton]
          exact huB (s.2.length + 1) (Nat.le_trans (Nat.succ_le_succ hlen2') (Nat.le_succ _)) x hx
        calc ‖D s.1 (fun y => j (u y) - j (w y)) x (D s.2 (D [1] u) x)‖
            ≤ ‖D s.1 (fun y => j (u y) - j (w y)) x‖ * ‖D s.2 (D [1] u) x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (s.1.length : ℕ)) * B :=
              mul_le_mul hA hBv (norm_nonneg _)
                (mul_nonneg (mul_nonneg hKd0 hSx0) (pow_nonneg hF0 _))
          _ = Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (s.1.length : ℕ) * B := by
              ring
      refine (norm_sum_map_le _ _ _ fun s hs => hterm s hs).trans ?_
      have hstep2 : ((splits (List.ofFn α)).map fun s =>
            Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (s.1.length : ℕ) * B).sum ≤
          ((splits (List.ofFn α)).map fun s =>
            Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B).sum := by
        refine List.sum_le_sum fun s hs => ?_
        have hsplit := splits_length (List.ofFn α) s hs
        rw [hlenα] at hsplit
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hF1 (by exact_mod_cast Nat.le_trans (Nat.le_add_right _ _) (hsplit ▸ hm)))
          (mul_nonneg hKd0 hSx0)
      have hsum : ((splits (List.ofFn α)).map fun s =>
            Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B).sum =
          ((2 ^ m : ℕ) : ℝ) *
            (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) := by
        rw [List.map_const', List.sum_replicate, splits_card, hlenα, nsmul_eq_mul]
      exact hstep2.trans (le_of_eq hsum)
    calc ∑ α : Fin m → Fin 2, ‖D (List.ofFn α)
          (fun y => fderiv ℝ ξ y (planeDir 0) + j (w y) (fderiv ℝ ξ y (planeDir 1))) x‖ ≤
        ∑ α : Fin m → Fin 2, ((2 ^ m : ℕ) : ℝ) *
            (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) :=
          Finset.sum_le_sum fun α _ => hstep α
      _ = ((2 ^ m : ℕ) : ℝ) * (((2 ^ m : ℕ) : ℝ) *
            (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B)) := by
          simp only [Finset.sum_const, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
            Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖ := by
        have h2m : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by
          exact_mod_cast pow_le_pow_right₀ one_le_two (by omega)
        have hbb : ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤
            ((2 ^ (k + 2) : ℕ) : ℝ) * ((2 ^ (k + 2) : ℕ) : ℝ) :=
          mul_le_mul h2m h2m (by positivity) (by positivity)
        have hX0 : 0 ≤ Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) *
            F ^ (k + 2) * B :=
          mul_nonneg (mul_nonneg (mul_nonneg hKd0 hSx0) (pow_nonneg hF0 _)) hB0
        have hSxF : 0 ≤ (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B :=
          mul_nonneg (mul_nonneg hSx0 (pow_nonneg hF0 _)) hB0
        have h2 : Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B ≤
            (Kd + 1) * ((∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) := by
          have h3 : (Kd + 1) * ((∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) -
              Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B =
              (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B := by ring
          linarith [h3, hSxF]
        have hbb0 : (0 : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by positivity
        rw [hKdef, pow_two]
        calc ((2 ^ m : ℕ) : ℝ) *
                (((2 ^ m : ℕ) : ℝ) *
                  (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B)) =
            (((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)) *
              (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) := by ring
          _ ≤ (((2 ^ (k + 2) : ℕ) : ℝ) * ((2 ^ (k + 2) : ℕ) : ℝ)) *
              (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) :=
              mul_le_mul_of_nonneg_right hbb hX0
          _ = (Kd * (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B) *
                (((2 ^ (k + 2) : ℕ) : ℝ) * ((2 ^ (k + 2) : ℕ) : ℝ)) := by ring
          _ ≤ ((Kd + 1) * ((∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) * F ^ (k + 2) * B)) *
                (((2 ^ (k + 2) : ℕ) : ℝ) * ((2 ^ (k + 2) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg hbb0 hbb0)
          _ = (((2 ^ (k + 2) : ℕ) : ℝ) * ((2 ^ (k + 2) : ℕ) : ℝ)) * (Kd + 1) * B *
                F ^ (k + 2) * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖ := by ring
  -- conclusion
  have hξc : ContinuousOn ξ localSquare := fun x hx => (hξS x hx).continuousAt.continuousWithinAt
  have hξint : IntegrableOn (fun x => ‖ξ x‖ ^ 2) localSquare volume :=
    (((hξc.norm).pow 2).integrableOn_compact isCompact_localSquare)
  have hfin := hC_l (fun y => j (w y)) ξ hBJ
    (fun x hx => hξS x (closedBall_subset_localSquare hr44 hx))
    (fun x hx v => hunit.2 (w x) (hwmρ4 (ball_subset_closedBall hx)) v) hB4 hB5
  refine hfin.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (setIntegral_mono_set hξint (Filter.Eventually.of_forall fun x => (by simp :
      (0 : PlaneCoord → ℝ) x ≤ ‖ξ x‖ ^ 2))
      (HasSubset.Subset.eventuallyLE (ball_subset_localSquare hr44)))) hC_lpos.le)

end
