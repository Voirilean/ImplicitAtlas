import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverViews
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDiscRim

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  {p : M → RiemannSphere} {d : ℕ}

theorem schiffer_lifts (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet)
    (l : Fin C.m) :
    ∃ u : Fin d → ℂ → M,
      disc_sheets p (2*C.ρ) (pane C b i (.inl l)) 1 Finset.univ u ∧
      on_rim p C.ρ (2*C.ρ) (pane C b i (.inl l)) 1 Finset.univ u := by
  have hl : ∀ k, (Sum.inl l : Site C) ≠ Sum.inr (Sum.inl k) := by simp
  obtain ⟨u,hu⟩ := regular_sheets hT (show 0 < 2*C.ρ by linarith [C.H.pos])
    (pane_cont C b i hb hl) (pane_inj C b i hb hl) (by
      rintro z hz ⟨k,hk⟩
      exact Sum.inl_ne_inr (pane_mark C b i hb hl hz hk.symm).1)
  exact ⟨u,hu,disc_rim hp hf (fun _ hz => pane_hol C b i hb he _ hz) hu⟩

theorem mark_lifts [CompactSpace M] (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet)
    (l : Fin r) :
    ∃ (P : Equiv.Perm (Fin d)) (L : Finset (Fin d)) (u : Fin d → ℂ → M),
      disc_sheets p (2*C.ρ) (pane C b i (.inr (.inr l))) P L u ∧
      (∀ k ∈ L, ∀ z ∈ cap (degreeAt P k) (2*C.ρ),
        ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u k) z) ∧
      on_rim p C.ρ (2*C.ρ) (pane C b i (.inr (.inr l))) P L u := by
  have hl : ∀ k, (Sum.inr (Sum.inr l) : Site C) ≠ Sum.inr (Sum.inl k) := by simp
  obtain ⟨P,L,u,hu,hh⟩ := ramified_sheets hp hf hT (show 0 < 2*C.ρ by linarith [C.H.pos])
    (fun _ hz => mark_pane_hol C b i hb he l hz) (pane_inj C b i hb hl) (by
      rintro z hz ⟨k,hk⟩
      have h := pane_mark C b i hb hl (z := z) (mem_ball_zero_iff.mpr hz.2) hk.symm
      exact (norm_pos_iff.mp hz.1) h.2)
  exact ⟨P,L,u,hu,hh,disc_rim hp hf (fun _ hz => pane_hol C b i hb he _ hz) hu⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
