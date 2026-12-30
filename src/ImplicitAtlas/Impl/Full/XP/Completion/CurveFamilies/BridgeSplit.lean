import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeNeck
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeGrow

/-! Keep the Schiffer and other neck coordinates. Only the chosen edge splits. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


def split (p : C.T) : Fin (C.δ+1) → ℂ :=
  Fin.snoc (α := fun _ => ℂ)
    (fun j => if j = e then fst C e p else C.σ (C.proj p) j) (snd C e p)

theorem split_last (p : C.T) : split C e p (Fin.last C.δ) = snd C e p := by simp [split]

theorem split_edge (p : C.T) : split C e p e.castSucc = fst C e p := by simp [split]

theorem split_old (p : C.T) (j : Fin C.δ) (hj : j ≠ e) :
    split C e p j.castSucc = C.σ (C.proj p) j := by simp [split,hj]

theorem split_nonzero (p : C.T) (hp : p ∈ patch C e)
    (h : (C.obj (C.proj p)).val.curve.nodes = ∅) (j : Fin (C.δ+1)) : split C e p j ≠ 0 := by
  have hh := nonzero C e _ h
  rw [product C e hp,mul_ne_zero_iff] at hh
  induction j using Fin.lastCases with
  | last => rw [split_last];exact hh.2
  | cast j =>
    by_cases he : j = e
    · subst j
      rw [split_edge]
      exact hh.1
    rw [split_old C e _ _ he]
    exact nonzero C j _ h

theorem split_zero : split C e (origin C e).val = 0 := by
  funext j
  induction j using Fin.lastCases with
  | last => rw [split_last,snd,origin_zero];rfl
  | cast j =>
    by_cases he : j = e
    · subst j
      rw [split_edge,fst,origin_zero]
      rfl
    rw [split_old C e _ _ he,show C.proj (origin C e).val = C.b0 from (origin C e).property,C.σ_b0]
    rfl

theorem split_cont : ContinuousAt (split C e) (origin C e).val := by
  have hc := (C.hol_Bk e (origin_in C e)).continuousAt
  apply continuousAt_pi.mpr
  intro j
  induction j using Fin.lastCases with
  | last => simp only [split_last];exact hc.snd.fst
  | cast j =>
    by_cases he : j = e
    · subst j
      simp only [split_edge]
      exact hc.fst
    simp only [split_old C e _ _ he]
    exact ((continuous_apply j).comp (C.contMDiff_σ.continuous.comp C.hol_proj.continuous)).continuousAt

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

