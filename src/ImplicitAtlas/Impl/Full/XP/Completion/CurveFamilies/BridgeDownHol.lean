import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeCast

/-! Holomorphy of the map back to the old normalization. -/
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

variable {t : C.S.B} {σ : Fin C.δ → ℂ} {τ : Fin (C.δ+1) → ℂ}
  (Q : Nrm C.S C.br C.ρ t σ) (R : Nrm (plus C.S) (ends C e) C.ρ t τ)
  (hσ : ∀ i, σ i ≠ 0) (hτ : ∀ i, τ i ≠ 0)


variable (hρ : C.ρ < 1)
  (hb : ∀ j, ‖τ j‖ < C.ρ ^ 2 / 4)
  (he : σ e = τ e.castSucc * τ (Fin.last C.δ))
  (ho : ∀ i : Fin C.δ, i ≠ e → τ i.castSucc = σ i)

open Ann

open RiemannSphere

theorem scale_hol (a z : ℂ) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun w => a * w) z :=
  contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.mul contDiffAt_id)

theorem affine_hol (z : ℂ) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω chart0 (OnePoint.some z) := by
  have h : OnePoint.some z ∈ chart0.source := ⟨z,rfl⟩
  rw [← at_zero] at h ⊢
  exact (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (x := s1)).contMDiffAt
    ((chartAt ℂ s1).open_source.mem_nhds h)

include hτ hb he in
theorem lower_hol :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (lower C e Q hσ (τ := τ)) R.f.source := by
  rintro (x|s) hx
  · apply ContMDiffAt.contMDiffWithinAt
    apply (embed_transfer C.S t (lower C e Q hσ (τ := τ)) x).2
    exact Q.f_hol.contMDiffAt (Q.f.open_source.mem_nhds ((same_outer C e Q R hσ hτ x).mp hx))
  apply ContMDiffAt.contMDiffWithinAt
  apply (sphere_transfer C.S t (lower C e Q hσ (τ := τ)) s).2
  obtain ⟨z,rfl,hz⟩ := core_of_sphere C e R hτ s hx
  have hz' := sphere_mem C e Q hσ hτ hb he hz
  have ht := (Q.h_hol ⟨e,hσ e⟩).contMDiffAt ((Q.h _).open_source.mem_nhds hz')
  have hf := ht.comp z (scale_hol (τ e.castSucc) z)
  have hh := hf.comp (OnePoint.some z) (affine_hol z)
  exact hh

include hτ hρ hb he ho in
theorem collapse_hol (j : {i // τ i ≠ 0}) :
    ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (collapse C e Q hσ (τ := τ) j.val) (R.h j).source := by
  rintro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rcases j with ⟨j,hj⟩
  have hn : neck C.ρ (τ j) z := (patch_iff' C e R hτ j z).mp hz
  change ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (collapse C e Q hσ (τ := τ) j) z
  clear hz hj
  induction j using Fin.lastCases with
  | last =>
    rw [show collapse C e Q hσ (τ := τ) (Fin.last C.δ) = _ from
      funext (collapse_last C e Q hσ (τ := τ))]
    have hm := lower_right C e Q hσ hτ hρ hb he hn
    exact ((Q.h_hol ⟨e,hσ e⟩).contMDiffAt ((Q.h _).open_source.mem_nhds hm)).comp z
      (scale_hol _ _)
  | cast j =>
    rw [show collapse C e Q hσ (τ := τ) j.castSucc = _ from
      funext (collapse_old C e Q hσ (τ := τ) j)]
    have hm := lower_left C e Q hσ hρ hb he ho j hn
    exact (Q.h_hol ⟨j,hσ j⟩).contMDiffAt ((Q.h _).open_source.mem_nhds hm)

include hτ hρ hb he ho in
theorem down_hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (down C e Q R hσ) :=
  Sew.hol (discs C e hρ) R _ _ (down_left C e Q hσ (τ := τ)) (down_right C e Q hσ he ho)
    (lower_hol C e Q R hσ hτ hb he) (collapse_hol C e Q R hσ hτ hρ hb he ho)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

