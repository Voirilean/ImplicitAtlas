import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeMatch

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


theorem image_neck (p : C.T) (hp : p ∈ patch C e)
    (h : C.σ (C.proj p) e ≠ 0) :
    C.ν (C.proj p) ((C.Q (C.proj p)).h ⟨e,h⟩ (fst C e p)) = p := by
  let d := C.Bk e p
  have hd : d ∈ (C.G.b e).source := (C.G.b e).map_target hp
  have hx : (show C.G.T from p) = C.G.b e d := ((C.G.b e).right_inv hp).symm
  have hpr := (C.proj_eq_iff p (C.proj p)).1 rfl
  rw [hx,C.G.proj_b e _ hd,Prod.mk.injEq] at hpr
  have he := product C e hp
  have hf : fst C e p ≠ 0 := (mul_ne_zero_iff.mp (he ▸ h : fst C e p * snd C e p ≠ 0)).1
  have hs : C.σ (C.proj p) e / fst C e p = snd C e p := by
    rw [he,mul_comm,mul_div_cancel_right₀ _ hf]
  rw [C.G.b_source] at hd
  have hn : Ann.neck C.ρ (C.σ (C.proj p) e) (fst C e p) :=
    ⟨hf,hd.1,by rw [hs];exact hd.2.1⟩
  obtain ⟨hz₁,hz₂⟩ := (Ann.neck_iff C.H.pos).mp hn
  have hh := (C.Q (C.proj p)).nu_neck C.H C.G (C.hσ _) ⟨e,h⟩ hz₁ hz₂
  have hz : (fun j : {j : Fin C.δ // j ≠ e} => C.σ (C.proj p) j.val) = d.2.2.2 := by
    funext j
    rw [← hpr.2]
    exact Subtype.val_injective.extend_apply _ _ j
  refine hh.trans (Eq.trans ?_ hx.symm)
  apply congrArg (C.G.b e)
  change (fst C e p,C.σ (C.proj p) e / fst C e p,(C.t (C.proj p)).val,
      fun j : {j : Fin C.δ // j ≠ e} => C.σ (C.proj p) j.val) = d
  rw [hs,← hpr.1,hz]
  rfl


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

