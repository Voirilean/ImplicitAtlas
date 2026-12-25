import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate

/-!
# The two branches of the nodes on the central fibre

On the central discs of a working cover each branch coordinate is injective with a holomorphic left
inverse built from the exact inverse of the node coordinates, hence has nonzero derivative.  Every
point of the exterior annulus `δr / 2 ≤ ‖ζ‖ < δr` of either branch lies on a central disc.

Deligne–Mumford 1969 §1; Kodaira–Spencer, Acta Math. 100 (1958).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- A function with a holomorphic local left inverse has nonzero derivative. -/
theorem deriv_ne_of_left_inverse {f h : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hh : DifferentiableAt ℂ h (f z)) (he : ∀ᶠ z' in 𝓝 z, h (f z') = z') : deriv f z ≠ 0 := by
  intro h0
  have h1 : deriv (h ∘ f) z = deriv h (f z) * deriv f z := deriv_comp z hh hf
  have h2 : deriv (h ∘ f) z = 1 := by
    have e : (h ∘ f) =ᶠ[𝓝 z] id := he
    rw [e.deriv_eq, deriv_id]
  rw [h0, mul_zero, h2] at h1
  exact one_ne_zero h1

namespace WorkingCover

variable (D : WorkingCover F b)

/-- The `X`-branch of the node `j` through the central fibre is holomorphic. -/
theorem branch_smooth_x (j : Fin D.δ) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun ζ => D.Z j b ζ 0)
      (ball (0 : ℂ) D.δrPlus) := by
  have h : ContMDiff 𝓘(ℂ, ℂ) ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
      (fun ζ : ℂ => ((b, ζ), (0 : ℂ))) :=
    (contMDiff_const.prod_mk contMDiff_id).prod_mk contMDiff_const
  refine (D.hZ j).comp h.contMDiffOn fun ζ hζ => ?_
  have hR : (0 : ℝ) < D.δrPlus := D.hδr.trans D.hδr_lt
  refine ⟨D.hbVn, mem_ball_zero_iff.1 hζ, by simpa using hR, ?_⟩
  show ζ * 0 = D.τ j b
  rw [mul_zero, D.hτb]

/-- The `Y`-branch of the node `j` through the central fibre is holomorphic. -/
theorem branch_smooth_y (j : Fin D.δ) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun ζ => D.Z j b 0 ζ)
      (ball (0 : ℂ) D.δrPlus) := by
  have h : ContMDiff 𝓘(ℂ, ℂ) ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
      (fun ζ : ℂ => ((b, (0 : ℂ)), ζ)) :=
    (contMDiff_const.prod_mk contMDiff_const).prod_mk contMDiff_id
  refine (D.hZ j).comp h.contMDiffOn fun ζ hζ => ?_
  have hR : (0 : ℝ) < D.δrPlus := D.hδr.trans D.hδr_lt
  refine ⟨D.hbVn, by simpa using hR, mem_ball_zero_iff.1 hζ, ?_⟩
  show (0 : ℂ) * ζ = D.τ j b
  rw [zero_mul, D.hτb]

theorem Yb_eq_zero {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ax i j) : D.Yb i j z = 0 :=
  (mul_eq_zero.1 (D.Xb_mul_Yb (D.Ax_sub i j hz))).resolve_left hz.2.2

theorem Xb_eq_zero {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ay i j) : D.Xb i j z = 0 :=
  (mul_eq_zero.1 (D.Xb_mul_Yb (D.Ay_sub i j hz))).resolve_right hz.2.2

/-- On the `X`-branch the disc point is recovered from its coordinate. -/
theorem left_inverse_x {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ax i j) :
    D.φ i (D.Z j b (D.Xb i j z) 0) = z ∧ D.Z j b (D.Xb i j z) 0 = D.ψ i z b := by
  have hm := D.psi_mem i (D.ball_sub hz.1)
  have e : D.Z j b (D.Xb i j z) 0 = D.ψ i z b := by
    have h := D.work_inverse_left hz.2.1
    have hY : D.Y j (D.ψ i z b) = 0 := D.Yb_eq_zero hz
    rw [hm.2.1, hY] at h
    exact h
  exact ⟨by rw [e, hm.2.2], e⟩

/-- On the `Y`-branch the disc point is recovered from its coordinate. -/
theorem left_inverse_y {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ay i j) :
    D.φ i (D.Z j b 0 (D.Yb i j z)) = z ∧ D.Z j b 0 (D.Yb i j z) = D.ψ i z b := by
  have hm := D.psi_mem i (D.ball_sub hz.1)
  have e : D.Z j b 0 (D.Yb i j z) = D.ψ i z b := by
    have h := D.work_inverse_left hz.2.1
    have hX : D.X j (D.ψ i z b) = 0 := D.Xb_eq_zero hz
    rw [hm.2.1, hX] at h
    exact h
  exact ⟨by rw [e, hm.2.2], e⟩

theorem injOn_Xb (i : Fin D.m) (j : Fin D.δ) : Set.InjOn (D.Xb i j) (D.Ax i j) := by
  intro z hz z' hz' h
  rw [← (D.left_inverse_x hz).1, h, (D.left_inverse_x hz').1]

theorem injOn_Yb (i : Fin D.m) (j : Fin D.δ) : Set.InjOn (D.Yb i j) (D.Ay i j) := by
  intro z hz z' hz' h
  rw [← (D.left_inverse_y hz).1, h, (D.left_inverse_y hz').1]

theorem deriv_Xb_ne {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ax i j) :
    deriv (D.Xb i j) z ≠ 0 := by
  have hf : DifferentiableAt ℂ (D.Xb i j) z :=
    (D.Xb_differentiableOn i j).differentiableAt ((D.isOpen_Dom i j).mem_nhds (D.Ax_sub i j hz))
  have e := (D.left_inverse_x hz).2
  have hx : D.Xb i j z ∈ ball (0 : ℂ) D.δrPlus :=
    mem_ball_zero_iff.2 ((D.work_bound hz.2.1).1.trans D.hδr_lt)
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun ζ => D.Z j b ζ 0) (D.Xb i j z) :=
    (D.branch_smooth_x j).contMDiffAt (isOpen_ball.mem_nhds hx)
  have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (D.φ i)
      (D.Z j b (D.Xb i j z) 0) := by
    rw [e]
    exact (D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds (D.psi_mem i (D.ball_sub hz.1)).1)
  have h3 : DifferentiableAt ℂ (fun ζ => D.φ i (D.Z j b ζ 0)) (D.Xb i j z) :=
    (contMDiffAt_iff_contDiffAt.1 (h2.comp (D.Xb i j z) h1)).differentiableAt le_top
  refine deriv_ne_of_left_inverse hf h3 ?_
  filter_upwards [(D.isOpen_Ax i j).mem_nhds hz] with z' hz'
  exact (D.left_inverse_x hz').1

theorem deriv_Yb_ne {i : Fin D.m} {j : Fin D.δ} {z : ℂ} (hz : z ∈ D.Ay i j) :
    deriv (D.Yb i j) z ≠ 0 := by
  have hf : DifferentiableAt ℂ (D.Yb i j) z :=
    (D.Yb_differentiableOn i j).differentiableAt ((D.isOpen_Dom i j).mem_nhds (D.Ay_sub i j hz))
  have e := (D.left_inverse_y hz).2
  have hx : D.Yb i j z ∈ ball (0 : ℂ) D.δrPlus :=
    mem_ball_zero_iff.2 ((D.work_bound hz.2.1).2.trans D.hδr_lt)
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun ζ => D.Z j b 0 ζ) (D.Yb i j z) :=
    (D.branch_smooth_y j).contMDiffAt (isOpen_ball.mem_nhds hx)
  have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (D.φ i)
      (D.Z j b 0 (D.Yb i j z)) := by
    rw [e]
    exact (D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds (D.psi_mem i (D.ball_sub hz.1)).1)
  have h3 : DifferentiableAt ℂ (fun ζ => D.φ i (D.Z j b 0 ζ)) (D.Yb i j z) :=
    (contMDiffAt_iff_contDiffAt.1 (h2.comp (D.Yb i j z) h1)).differentiableAt le_top
  refine deriv_ne_of_left_inverse hf h3 ?_
  filter_upwards [(D.isOpen_Ay i j).mem_nhds hz] with z' hz'
  exact (D.left_inverse_y hz').1

/-- A branch point of the central fibre in the exterior annulus lies outside all inner discs. -/
theorem not_inner {j : Fin D.δ} {y : F.T} (hy : y ∈ D.O j)
    (h : D.δr / 2 ≤ ‖D.X j y‖ ∨ D.δr / 2 ≤ ‖D.Y j y‖) (j' : Fin D.δ) :
    ¬ (y ∈ D.O j' ∧ ‖D.X j' y‖ < D.δr / 2 ∧ ‖D.Y j' y‖ < D.δr / 2) := by
  rintro ⟨hO, hX, hY⟩
  by_cases hj : j' = j
  · subst hj
    rcases h with h | h <;> linarith
  · exact Set.disjoint_left.1 (D.hdisj j' j hj) (D.O_subset j' hO) (D.O_subset j hy)

/-- Every point of the exterior annulus of the `X`-branch lies on a central disc. -/
theorem exists_branch_x (j : Fin D.δ) (ζ : ℂ) (h1 : D.δr / 2 ≤ ‖ζ‖) (h2 : ‖ζ‖ < D.δr) :
    ∃ i z, z ∈ D.Ax i j ∧ D.Xb i j z = ζ ∧ D.ψ i z b = D.Z j b ζ 0 := by
  have hr := D.hδr
  obtain ⟨hO, hp, hX, hY⟩ := D.work_inverse j b D.hbVn ζ 0 h2 (by simpa using hr)
    (by rw [mul_zero, D.hτb])
  have hζ : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  obtain ⟨i, z, hz, e⟩ := D.exists_exterior_disc _ hp
    (D.not_inner hO (Or.inl (by rw [hX]; exact h1)))
  have hXb : D.Xb i j z = ζ := by
    show D.X j (D.ψ i z b) = ζ
    rw [e, hX]
  refine ⟨i, z, ⟨hz, by rw [e]; exact hO, ?_⟩, hXb, e⟩
  rw [show D.X j (D.ψ i z b) = ζ from hXb]
  exact hζ

/-- Every point of the exterior annulus of the `Y`-branch lies on a central disc. -/
theorem exists_branch_y (j : Fin D.δ) (ζ : ℂ) (h1 : D.δr / 2 ≤ ‖ζ‖) (h2 : ‖ζ‖ < D.δr) :
    ∃ i z, z ∈ D.Ay i j ∧ D.Yb i j z = ζ ∧ D.ψ i z b = D.Z j b 0 ζ := by
  have hr := D.hδr
  obtain ⟨hO, hp, hX, hY⟩ := D.work_inverse j b D.hbVn 0 ζ (by simpa using hr) h2
    (by rw [zero_mul, D.hτb])
  have hζ : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  obtain ⟨i, z, hz, e⟩ := D.exists_exterior_disc _ hp
    (D.not_inner hO (Or.inr (by rw [hY]; exact h1)))
  have hYb : D.Yb i j z = ζ := by
    show D.Y j (D.ψ i z b) = ζ
    rw [e, hY]
  refine ⟨i, z, ⟨hz, by rw [e]; exact hO, ?_⟩, hYb, e⟩
  rw [show D.Y j (D.ψ i z b) = ζ from hYb]
  exact hζ

end WorkingCover

/-- Branch transitions are injective with nonzero derivative, and the exterior annuli of both
branches of every node are covered by the central discs. -/
theorem branch_facts (D : WorkingCover F b) :
    (∀ i j, Set.InjOn (D.Xb i j) (D.Ax i j) ∧ Set.InjOn (D.Yb i j) (D.Ay i j)) ∧
    (∀ i j, ∀ z ∈ D.Ax i j, deriv (D.Xb i j) z ≠ 0 ∧ D.Yb i j z = 0) ∧
    (∀ i j, ∀ z ∈ D.Ay i j, deriv (D.Yb i j) z ≠ 0 ∧ D.Xb i j z = 0) ∧
    (∀ (j : Fin D.δ) (ζ : ℂ), D.δr / 2 ≤ ‖ζ‖ → ‖ζ‖ < D.δr →
      (∃ i z, z ∈ D.Ax i j ∧ D.Xb i j z = ζ ∧ D.ψ i z b = D.Z j b ζ 0) ∧
      (∃ i z, z ∈ D.Ay i j ∧ D.Yb i j z = ζ ∧ D.ψ i z b = D.Z j b 0 ζ)) ∧
    (∀ j, (∃ i, (D.Ax i j).Nonempty) ∧ (∃ i, (D.Ay i j).Nonempty)) := by
  refine ⟨fun i j => ⟨D.injOn_Xb i j, D.injOn_Yb i j⟩,
    fun _ _ _ hz => ⟨D.deriv_Xb_ne hz, D.Yb_eq_zero hz⟩,
    fun _ _ _ hz => ⟨D.deriv_Yb_ne hz, D.Xb_eq_zero hz⟩,
    fun j ζ h1 h2 => ⟨D.exists_branch_x j ζ h1 h2, D.exists_branch_y j ζ h1 h2⟩, fun j => ?_⟩
  have hr := D.hδr
  have hn : ‖((D.δr / 2 : ℝ) : ℂ)‖ = D.δr / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ D.δr / 2)]
  obtain ⟨i, z, hz, -⟩ := D.exists_branch_x j _ hn.ge (by rw [hn]; linarith)
  obtain ⟨i', z', hz', -⟩ := D.exists_branch_y j _ hn.ge (by rw [hn]; linarith)
  exact ⟨⟨i, z, hz⟩, ⟨i', z', hz'⟩⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

end
