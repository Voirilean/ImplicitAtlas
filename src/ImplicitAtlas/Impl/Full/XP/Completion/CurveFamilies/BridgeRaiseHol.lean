import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeRaise
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeDownHol

/-! The three formulas for the expanded neck are holomorphic on an open cover. -/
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

theorem affine_inv (z : ℂ) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω RiemannSphere.chart0.symm z := by
  have h : z ∈ RiemannSphere.chart0.target := trivial
  rw [← at_zero] at h ⊢
  exact (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (x := s1)).contMDiffAt
    ((chartAt ℂ s1).open_target.mem_nhds h)

theorem div_hol (u v : ℂ) : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun z => z / v) u :=
  contMDiffAt_iff_contDiffAt.mpr (by simp only [div_eq_mul_inv];exact contDiffAt_id.mul contDiffAt_const)

theorem middle_case {z : ℂ} (h : ¬ ‖τ e.castSucc / z‖ < C.ρ)
    (h' : ¬ ‖z / τ e.castSucc‖ < C.ρ) : core C.ρ (z / τ e.castSucc) := by
  have hh := half_lt_self C.H.pos
  exact ⟨lt_of_lt_of_le hh (le_of_not_gt h'),by rw [inv_div];exact lt_of_lt_of_le hh (le_of_not_gt h)⟩

theorem middle_hol {z : ℂ} (h : core C.ρ (z / τ e.castSucc)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (raiseNeck C e R hτ) z := by
  have ht := div_hol z (τ e.castSucc)
  have hs := (sphere_hol C.S t _).comp _ (affine_inv (z / τ e.castSucc))
  have hf := R.f_hol.contMDiffAt (R.f.open_source.mem_nhds (sphere_of_core C e R hτ h))
  have hs₂ := hs.comp (f := fun w : ℂ => w / τ e.castSucc) z ht
  have hq := hf.comp (f := (sphere C.S t ∘ RiemannSphere.chart0.symm) ∘
    (fun w : ℂ => w / τ e.castSucc)) z hs₂
  apply hq.congr_of_eventuallyEq
  have ha := ht.continuousAt.norm
  have hb' := (ht.continuousAt.inv₀ (core_ne C.H.pos h)).norm
  filter_upwards [ha (Ioi_mem_nhds h.1),hb' (Ioi_mem_nhds h.2)] with w hw hw'
  exact raise_core C e R hτ (z := w) ⟨hw,hw'⟩

include hρ he in
theorem raised_hol {z : ℂ} (hz : neck C.ρ (σ e) z) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (raiseNeck C e R hτ) z := by
  by_cases h : ‖τ e.castSucc / z‖ < C.ρ
  · have hm := (patch_iff' C e R hτ _ _).mpr (show neck C.ρ (τ e.castSucc) z from
      ⟨hz.1,hz.2.1,h⟩)
    apply ((R.h_hol ⟨e.castSucc,hτ _⟩).contMDiffAt ((R.h _).open_source.mem_nhds hm)).congr_of_eventuallyEq
    have hcont : ContinuousAt (fun w : ℂ => ‖τ e.castSucc / w‖) z :=
      (continuousAt_const.div continuousAt_id hz.1).norm
    filter_upwards [hcont (Iio_mem_nhds h)] with w hw
    exact raise_left C e R hτ (z := w) hw
  by_cases h' : ‖z / τ e.castSucc‖ < C.ρ
  · have ht := hτ e.castSucc
    have hm : neck C.ρ (τ (Fin.last C.δ)) (z / τ e.castSucc) := by
      refine ⟨div_ne_zero hz.1 ht,h',?_⟩
      rw [div_div_eq_mul_div,mul_comm,← he]
      exact hz.2.2
    have hx := (patch_iff' C e R hτ _ _).mpr hm
    have hf := (R.h_hol ⟨Fin.last C.δ,hτ _⟩).contMDiffAt ((R.h _).open_source.mem_nhds hx)
    have hd := div_hol z (τ e.castSucc)
    apply (hf.comp z hd).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.norm (Iio_mem_nhds h'),eventually_ne_nhds hz.1] with w hw hw'
    exact raise_right C e R hτ hρ hw' hw
  exact middle_hol C e R hτ (middle_case C e h h')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

