import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverChooseMap

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M M' N X X' J : Type} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace ℂ M] [ChartedSpace ℂ M'] [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X'] [ChartedSpace ℂ X']
  [T2Space M] [T2Space M'] [IsManifold 𝓘(ℂ,ℂ) ω N] {d : ℕ}
  {p : M → X} {p' : M' → X'} {f : N → X} {f' : N → X'}
  {B : Set X} {B' : Set X'} {V W : J → Set N} {s : Finset N} {U : Set N}
  {u : J → Fin d → N → M} {u' : J → Fin d → N → M'}

def patches (p : M → X) (f : N → X) (W : J → Set N) (u : J → Fin d → N → M) : Prop :=
  (∀ j i, ContinuousOn (u j i) (W j)) ∧
  (∀ j i y, y ∈ W j → p (u j i y) = f y) ∧
  (∀ j y, y ∈ W j → ∀ x, p x = f y → ∃ i, u j i y = x)

omit [ChartedSpace ℂ M] [ChartedSpace ℂ N] [ChartedSpace ℂ X] [T2Space M]
  [IsManifold 𝓘(ℂ,ℂ) ω N] in
theorem make_patches
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hW : ∀ j, W j ⊆ U ∧ radial (W j)) (hf : ContinuousOn f U) (hr : MapsTo f U B) :
    ∃ u : J → Fin d → N → M, patches p f W u := by
  choose u hu he h_inj hs using fun j =>
    branches hT (hW j).2 (hf.mono (hW j).1) (hr.mono_left (hW j).1)
  exact ⟨u,hu,he,hs⟩

theorem patch_match [Nonempty M']
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hT' : ∀ x : B', ∃ T : Trivialization (Fin d) (restricted p' B'), x ∈ T.baseSet)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hp' : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p') (hfin' : ∀ x, (p' ⁻¹' {x}).Finite)
    (hi : InjOn f U) (hf : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f y) (hr : MapsTo f U B)
    (hi' : InjOn f' U) (hf' : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f' y) (hr' : MapsTo f' U B')
    (hV : ∀ j, IsOpen (V j) ∧ V j ⊆ W j ∧ W j ⊆ U)
    (hs : ∀ j k, samples (V j ∩ V k) (W j ∩ W k) s)
    (hu : patches p f W u) (hu' : patches p' f' W u') (ht : table s u = table s u') :
    ∃ g : M → M', (∀ j i y, y ∈ V j → g (u j i y) = u' j i y) ∧
      ∀ y ∈ ⋃ j, V j, ∀ x, p x = f y →
        p' (g x) = f' y ∧ ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g x := by
  have hh := transition_of_table hs hT hT' hu.1 hu'.1 hu.2.1 hu'.2.1
    (fun j => hr.mono_left (hV j).2.2) (fun j => hr'.mono_left (hV j).2.2) ht
  have HV : ∀ j, V j ⊆ U := fun j => (hV j).2.1.trans (hV j).2.2
  obtain ⟨g,hg⟩ := choose_map HV hi
    (fun j i y h => hu.2.1 j i y ((hV j).2.1 h)) hh
  refine ⟨g,hg,?_⟩
  intro y hy x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  have h := (hV j).2.1 hj
  obtain ⟨l,rfl⟩ := hu.2.2 j y h x hx
  refine ⟨by rw [hg j l y hj];exact hu'.2.1 j l y h,?_⟩
  exact switch_at hp hfin hp' hfin' (hV j).1 ((hu.1 j l).mono (hV j).2.1)
    (fun z hz => hu.2.1 j l z ((hV j).2.1 hz)) (hi.mono (HV j))
    (fun z hz => hf z (HV j hz)) ((hu'.1 j l).mono (hV j).2.1)
    (fun z hz => hu'.2.1 j l z ((hV j).2.1 hz)) (hi'.mono (HV j))
    (fun z hz => hf' z (HV j hz)) (hg j l) hj

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
