import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDiscSheets

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {M X : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {d : ℕ} {p : M → X} {r R : ℝ} {v : ℂ → X} {P : Equiv.Perm (Fin d)}
    {L : Finset (Fin d)} {u : Fin d → ℂ → M}

variable [T2Space M] [TopologicalSpace X] [ChartedSpace ℂ X]

theorem disc_rim
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hv : ∀ z ∈ ringDomain (r/2) R, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω v z)
    (hu : disc_sheets p R v P L u) : on_rim p r R v P L u := by
  obtain ⟨hc,he,hi,hd,hcov⟩ := hu
  have hs : ∀ l, collar (degreeAt P l) (r/2) R ⊆ cap (degreeAt P l) R :=
    fun _ _ h => mem_ball_zero_iff.mpr h.2.2
  refine ⟨?_,?_,fun l hl => (hi l hl).mono (hs l),fun l hl k hk h =>
    (hd l hl k hk h).mono (image_mono (hs l)) (image_mono (hs k)),
    fun w _ hw => hcov w (mem_ball_zero_iff.mpr hw)⟩
  · intro l hl z _ hz
    have hm : z ∈ cap (degreeAt P l) R := mem_ball_zero_iff.mpr hz
    exact ⟨(hc l hl).continuousAt (cap_open.mem_nhds hm),he l hl z hm⟩
  intro l hl z hz
  obtain ⟨c,hcs,hcu,_,hh,_⟩ := pow_chart (q := v) (e := degreeAt P l) hp hf
    (collar_open _ _ _) ((hi l hl).mono (hs l)) ((hc l hl).mono (hs l))
    (fun _ h => hv _ h.2) (fun _ h => he l hl _ (hs l h))
  rw [hcs,hcu] at hh
  exact hh z hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
