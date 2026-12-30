import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverExtension

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {N J M X : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace M] [ChartedSpace ℂ M]
  {d : ℕ} {r : ℝ} {B : J → N} {R : J → ℝ}
  {P : J → Equiv.Perm (Fin d)} {L : J → Finset (Fin d)}
  {p : M → X} {f : N → X} {v : J → ℂ → X} {a : J → Fin d → ℂ → M}
variable {M' X' : Type} [TopologicalSpace M'] [ChartedSpace ℂ M']
  {p' : M' → X'} {f' : N → X'} {v' : J → ℂ → X'} {a' : J → Fin d → ℂ → M'}
  {g : M → M'}
variable {F : Type} {V W : F → Set N} {u : F → Fin d → N → M}
  {u' : F → Fin d → N → M'} {label : Ports L → F × Fin d}
  {s : Finset N} {D : Set X} {D' : Set X'}

def respects (B : J → N) (r : ℝ) (R : J → ℝ) (P : J → Equiv.Perm (Fin d))
    (L : J → Finset (Fin d)) (V : F → Set N) (u : F → Fin d → N → M)
    (u' : F → Fin d → N → M') (a : J → Fin d → ℂ → M)
    (a' : J → Fin d → ℂ → M') (G : M → M') : Prop :=
  (∀ j i y, y ∈ V j → y ∈ shade B r → G (u j i y) = u' j i y) ∧
  ∀ k : Ports L, ∀ z ∈ rimSet P L r R k, G (endpoint L a k z) = endpoint L a' k z

omit [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace M'] [ChartedSpace ℂ M'] in
theorem inverse_on {G : M → M'} {G' : M' → M}
    (ht : ∀ x ∈ exterior B r f p,
      x ∈ lower B r f p ∨ ∃ k : Ports L, ∃ z ∈ rimSet P L r R k, endpoint L a k z = x)
    (hc : shade B r ⊆ ⋃ j, V j) (hV : ∀ j, V j ⊆ W j)
    (hu : ∀ j y, y ∈ W j → ∀ x, p x = f y → ∃ i, u j i y = x)
    (hG : respects B r R P L V u u' a a' G)
    (hG' : respects B r R P L V u' u a' a G') :
    LeftInvOn G' G (exterior B r f p) := by
  intro x hx
  rcases ht _ hx with ⟨y,hy,he⟩|⟨k,z,hz,rfl⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (hc hy)
    obtain ⟨l,rfl⟩ := hu j y (hV j hj) x he.symm
    rw [hG.1 j l y hj hy,hG'.1 j l y hj hy]
  rw [hG.2 k z hz,hG'.2 k z hz]

variable [TopologicalSpace X] [TopologicalSpace X'] [ChartedSpace ℂ X] [ChartedSpace ℂ X']
  [T2Space M] [T2Space M'] [IsManifold 𝓘(ℂ,ℂ) ω N]

theorem compare_one [Nonempty M']
    (hr : 0 < r) (hb : buffered B r) (hR : ∀ j, r ≤ R j) (hR' : ∀ j, R j ≤ 2*r)
    (hi : InjOn f (openRegion B r))
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = f ((window (B j)).symm z))
    (ha : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (a j))
    (hv' : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v' j z = f' ((window (B j)).symm z))
    (ha' : ∀ j, on_rim p' r (R j) (v' j) (P j) (L j) (a' j))
    (hi' : InjOn f' (openRegion B r))
    (hV : ∀ j, IsOpen (V j) ∧ V j ⊆ W j ∧ W j ⊆ openRegion B r)
    (hc : shade B r ⊆ ⋃ j, V j)
    (hs : ∀ j k, samples (V j ∩ V k) (W j ∩ W k) s)
    (hT : ∀ x : D, ∃ T : Trivialization (Fin d) (restricted p D), x ∈ T.baseSet)
    (hT' : ∀ x : D', ∃ T : Trivialization (Fin d) (restricted p' D'), x ∈ T.baseSet)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hp' : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p') (hfin' : ∀ x, (p' ⁻¹' {x}).Finite)
    (hf : ∀ y ∈ openRegion B r, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f y)
    (hf' : ∀ y ∈ openRegion B r, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f' y)
    (hD : MapsTo f (openRegion B r) D) (hD' : MapsTo f' (openRegion B r) D')
    (hu : patches p f W u) (hu' : patches p' f' W u')
    (hl : recorded B r P L V u a label) (hl' : recorded B r P L V u' a' label)
    (ht : table s u = table s u')
    (ho : IsOpen (lower B r f p)) :
    ∃ G : M → M', respects B r R P L V u u' a a' G ∧
      MapsTo G (exterior B r f p) (exterior B r f' p') ∧
      ∀ x ∈ exterior B r f p, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G x := by
  obtain ⟨g,hg,hg'⟩ :=
    patch_match hT hT' hp hfin hp' hfin' hi hf hD hi' hf' hD' hV hs hu hu' ht
  have hm := strip_match hr hb hR hR' hv ha hv' ha' hT' hD' hc hl hl' hg hg'
  obtain ⟨G,hG,hG',hGM,hGh⟩ := extend_hol hr hb hR hR' hi hv ha hv' ha' ho
    (fun y hy => hg' y (hc hy)) hm
  refine ⟨G,⟨?_,hG'⟩,hGM,hGh⟩
  intro j l y hy hs'
  have h : u j l y ∈ lower B r f p := ⟨y,hs',(hu.2.1 j l y ((hV j).2.1 hy)).symm⟩
  exact (hG _ h).trans (hg j l y hy)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
