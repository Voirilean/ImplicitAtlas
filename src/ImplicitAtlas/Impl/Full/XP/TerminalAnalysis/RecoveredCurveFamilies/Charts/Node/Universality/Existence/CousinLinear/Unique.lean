import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Lift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic

/-!
# Uniqueness for the nodal linear Cousin problem

An admissible solution of the homogeneous problem vanishes on all its domains.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

namespace NodalLinear

namespace NodalCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : NodalCover F b)

/-- A central disc has injective derivative along the fibre. -/
theorem chart_fibre_inj (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (a : ℂ)
    (h : (show TotalModel g n from mfderiv (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
      𝓘(ℂ, TotalModel g n) (fun p : ℂ × F.B => D.ψ i p.1 p.2) (z, b)
        (a, (0 : BaseModel g n))) = 0) :
    a = 0 := by
  have hψ := (D.mdifferentiableAt_psi i hz).hasMFDerivAt
  have hW : D.ψ i z b ∈ D.W i := (D.psi_mem i hz).1
  have hφ : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.φ i) (D.ψ i z b) :=
    ((D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds hW)).mdifferentiableAt le_top
  have h1 := hφ.hasMFDerivAt.comp (z, b) hψ
  have h2 : (D.φ i ∘ fun p : ℂ × F.B => D.ψ i p.1 p.2) =ᶠ[𝓝 (z, b)] Prod.fst := by
    filter_upwards [(Metric.isOpen_ball.prod D.hV).mem_nhds (Set.mk_mem_prod hz D.hbV)]
      with p hp
    exact ((D.hW i).2.2.2.2.1 p.1 hp.1 p.2 hp.2).2.2
  have h3 := (h1.congr_of_eventuallyEq h2.symm).mfderiv
  rw [mfderiv_fst] at h3
  have h4 := DFunLike.congr_fun h3 ((a, (0 : BaseModel g n)) : ℂ × BaseModel g n)
  refine h4.trans ?_
  refine (congrArg (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.φ i) (D.ψ i z b)) h).trans ?_
  exact map_zero _

end NodalCover

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- The homogeneous nodal Cousin problem has only the zero solution. -/
theorem injective (D : NodalCover F b) (hst : stableRange g n) (hks : KSInjective F b)
    (x : Sol D) (hadm : D.Adm x) (hh : D.Hom x) : D.ZeroSol x := by
  have hv : x.v = 0 := base_zero D hks x hadm hh
  obtain ⟨ξ, h1, h2, h3, h4, h5⟩ := lift D x hadm hh
  have hξ : ∀ z, ξ z = 0 := by
    refine ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic.vertical_field_zero_nodal
      g n hst F b ξ h1 h2 ?_ ?_
    · intro z
      rw [h3 z, hv]
    · intro i z hz
      rw [h4 i z hz, hv]
      exact map_zero _
  have hw : ∀ i, ∀ z' ∈ Metric.ball (0 : ℂ) D.r, x.w i z' = 0 := by
    intro i z' hz'
    have hz1 := D.ball_sub hz'
    obtain ⟨z, hz⟩ := (F.geom.norm b).onto ⟨D.ψ i z' b, (D.psi_mem i hz1).2.1⟩
    have h := h5 i z' hz' z (congrArg Subtype.val hz)
    rw [hξ, hv] at h
    exact neg_eq_zero.1 (D.chart_fibre_inj i hz1 _ h)
  refine ⟨hv, hw, fun j ζ hζ => ?_⟩
  by_cases hζ0 : ζ = 0
  · subst hζ0
    exact ⟨(hadm.2.1 j).2, (hadm.2.2 j).2⟩
  have hζn : ‖ζ‖ < D.δr := mem_ball_zero_iff.1 hζ
  have h0n : ‖(0 : ℂ)‖ < D.δr := by rw [norm_zero]; exact D.hδr
  constructor
  · obtain ⟨y, hyO, hyp, hX, -⟩ := D.hsurj j b D.hbVn ζ 0 hζn h0n (by rw [mul_zero, D.hτb])
    have hs : y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
      by_contra hns
      exact hζ0 (hX.symm.trans ((D.hns j y hyO).1 hns).1)
    obtain ⟨i, z, hz, hψ⟩ := D.exists_disc hyp hs
    have hA : z ∈ D.Ax i j := ⟨hz, by rw [hψ]; exact hyO, by rw [hψ, hX]; exact hζ0⟩
    have h := hh.2.1 i j z hA
    have hK : D.KSx i j x.v z = 0 := by simp [NodalCover.KSx, hv]
    have hXb : D.Xb i j z = ζ := by
      show D.X j (D.ψ i z b) = ζ
      rw [hψ, hX]
    unfold NodalCover.δx at h
    rw [hK, zero_add, hw i z hz, sub_zero, hXb, div_eq_zero_iff] at h
    exact h.resolve_right (D.Xb_deriv_ne hA)
  · obtain ⟨y, hyO, hyp, -, hY⟩ := D.hsurj j b D.hbVn 0 ζ h0n hζn (by rw [zero_mul, D.hτb])
    have hs : y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
      by_contra hns
      exact hζ0 (hY.symm.trans ((D.hns j y hyO).1 hns).2)
    obtain ⟨i, z, hz, hψ⟩ := D.exists_disc hyp hs
    have hA : z ∈ D.Ay i j := ⟨hz, by rw [hψ]; exact hyO, by rw [hψ, hY]; exact hζ0⟩
    have h := hh.2.2.1 i j z hA
    have hK : D.KSy i j x.v z = 0 := by simp [NodalCover.KSy, hv]
    have hYb : D.Yb i j z = ζ := by
      show D.Y j (D.ψ i z b) = ζ
      rw [hψ, hY]
    unfold NodalCover.δy at h
    rw [hK, zero_add, hw i z hz, sub_zero, hYb, div_eq_zero_iff] at h
    exact h.resolve_right (D.Yb_deriv_ne hA)

end NodalLinear

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

end
