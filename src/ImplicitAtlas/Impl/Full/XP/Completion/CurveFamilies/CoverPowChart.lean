import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverEmbedded
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CapFull

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open Metric

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] [T2Space M]
  [ChartedSpace ℂ M] [ChartedSpace ℂ X] {p : M → X} {q : ℂ → X}

theorem pow_chart {s : ℂ → M} {U : Set ℂ} {e : ℕ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (ho : IsOpen U) (hi : InjOn s U) (hc : ContinuousOn s U)
    (hq : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q (z ^ e))
    (he : ∀ z ∈ U, p (s z) = q (z ^ e)) :
    ∃ c : PartialHomeomorph ℂ M, c.source = U ∧ (c : ℂ → M) = s ∧
      c.target = s '' U ∧
      (∀ z ∈ c.source, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c z) ∧
      (∀ x ∈ c.target, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c.symm x) := by
  have hh : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s z := by
    intro z hz
    apply surface_sheet (F := p) ho hz hc hi (hf _) (hp _)
    have hw : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun w : ℂ => w^e) z :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.pow e)
    apply ((hq z hz).comp z hw).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw'
    exact he w hw'
  obtain ⟨c,hcU,hcs⟩ := sheet_chart ho hi hh
  have hhol : ∀ z ∈ c.source, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c z := by
    rw [hcU,hcs]
    exact hh
  refine ⟨c,hcU,hcs,?_,hhol,fun x hx => sheet_inverse c hx (hhol _ (c.map_target hx))⟩
  rw [← hcs,← hcU]
  exact c.image_source_eq_target.symm

theorem lifted_annuli {d : ℕ} {B : Set X} {a b : ℝ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (ha : 0 ≤ a) (hb : a < b)
    (hq : ∀ z ∈ ringDomain a b, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q z)
    (hi : InjOn q (ringDomain a b)) (hm : MapsTo q (ringDomain a b) B) :
    ∃ (P : Equiv.Perm (Fin d)) (t : Finset (Fin d)) (c : Fin d → PartialHomeomorph ℂ M),
      (∀ i, (c i).source = rootDomain (degreeAt P i) (ringDomain a b)) ∧
      (∀ i z, z ∈ (c i).source → p (c i z) = q (z ^ degreeAt P i)) ∧
      (∀ i z, z ∈ (c i).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i) z) ∧
      (∀ i z, z ∈ (c i).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i).symm z) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (c i).target (c j).target) ∧
      p ⁻¹' (q '' ringDomain a b) = ⋃ i ∈ t, (c i).target := by
  have hc : ContinuousOn q (ringDomain a b) :=
    fun z hz => (hq z hz).continuousAt.continuousWithinAt
  obtain ⟨P,t,u,hu,hui,he,hd,hcov⟩ := embedded_cover hT ha hb hc hi hm
  choose c hcs hcu hct hhol hinv using fun i => pow_chart hp hf
    (rootDomain_open (ringDomain_open a b)) (hui i) (hu i)
    (fun z hz => hq _ hz.2) (he i)
  refine ⟨P,t,c,hcs,?_,hhol,hinv,?_,?_⟩
  · intro i z hz
    rw [hcu]
    exact he _ _ ((hcs i) ▸ hz)
  · intro i hi j hj hne
    rw [hct,hct]
    exact hd i hi j hj hne
  simpa only [hct] using hcov

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
