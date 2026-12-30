import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSetup
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeEnds

/-! The node coordinates on the added sphere are reciprocal. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open RiemannSphere
theorem at_inf : chartAt ℂ s0 = chartInf := by
  classical
  change (if s0 = OnePoint.infty then chartInf else chart0) = _
  exact if_pos rfl

theorem at_zero : chartAt ℂ s1 = chart0 := by
  classical
  change (if s1 = OnePoint.infty then chartInf else chart0) = _
  exact if_neg s01.symm

theorem charts_all (t : Bool) (z : ℂ) : z ∈ (chartAt ℂ (pole t)).target := by
  cases t
  · simp [pole,at_inf,chartInf,chart0,PartialHomeomorph.trans_target]
  rw [show pole true = s1 from rfl,at_zero]
  exact trivial

variable {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
variable {m : ℕ} (S : Setup N m)

variable [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℂ,ℂ) ω N]

theorem plus_target (x : N) {z : ℂ} (h : z ∈ (nodeChart S x).target) :
    z ∈ (nodeChart (plus S) (Sum.inl x)).target := by
  rw [nodeChart_target_iff,left_val]
  rw [nodeChart_target_iff] at h
  exact ⟨h.1,(plus_old S _).mpr h.2⟩

theorem pole_target (t : Bool) (z : ℂ) :
    z ∈ (nodeChart (plus S) (Sum.inr (pole t))).target := by
  rw [nodeChart_target_iff,right_val]
  exact ⟨charts_all t _,plus_new S _⟩

theorem node_inf (z : ℂ) :
    (nodeChart (plus S) (Sum.inr s0)).symm z = Sum.inr (inv (OnePoint.some z)) := by
  rw [right_nodeChart,at_inf,show chartInf s0 = 0 from rfl,add_zero]
  rfl

theorem node_zero (z : ℂ) :
    (nodeChart (plus S) (Sum.inr s1)).symm z = Sum.inr (OnePoint.some z) := by
  rw [right_nodeChart,at_zero,show chart0 s1 = 0 from rfl,add_zero]
  rfl

theorem poles_apart {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    inv (OnePoint.some u) ≠ OnePoint.some v := by
  rw [inv_coe]
  split_ifs with h
  · exact OnePoint.infty_ne_coe v
  intro e
  have he : u * v = 1 := by rw [← OnePoint.coe_injective e,mul_inv_cancel₀ h]
  have hl : ‖u * v‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv.le (norm_nonneg u)) (by rwa [mul_one])
  rw [he,norm_one] at hl
  exact lt_irrefl _ hl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

