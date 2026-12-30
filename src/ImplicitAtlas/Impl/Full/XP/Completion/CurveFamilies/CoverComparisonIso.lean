import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverComparison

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
variable [TopologicalSpace X] [TopologicalSpace X'] [ChartedSpace ℂ X] [ChartedSpace ℂ X']
  [T2Space M] [T2Space M'] [IsManifold 𝓘(ℂ,ℂ) ω N]

/-- The finite transition table and the marked sheets at a single
sample in each lifted collar determine the exterior with all its collars. -/
theorem compare_iso [Nonempty M] [Nonempty M']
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
    (ho : IsOpen (lower B r f p)) (ho' : IsOpen (lower B r f' p'))
    (he : IsOpen (exterior B r f p)) (he' : IsOpen (exterior B r f' p')) :
    ∃ G : PartialHomeomorph M M',
      G.source = exterior B r f p ∧ G.target = exterior B r f' p' ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G G.source ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G.symm G.target ∧
      respects B r R P L V u u' a a' G ∧ respects B r R P L V u' u a' a G.symm := by
  obtain ⟨G,hG,hGM,hGh⟩ := compare_one hr hb hR hR' hi hv ha hv' ha' hi' hV hc hs hT hT'
    hp hfin hp' hfin' hf hf' hD hD' hu hu' hl hl' ht ho
  obtain ⟨G',hG',hGM',hGh'⟩ := compare_one hr hb hR hR' hi' hv' ha' hv ha hi hV hc hs hT' hT
    hp' hfin' hp hfin hf' hf hD' hD hu' hu hl' hl ht.symm ho'
  have hl₁ := inverse_on (fun _ h => decompose_exterior hr hR hv ha h) hc
    (fun j => (hV j).2.1) hu.2.2 hG hG'
  have hl₂ := inverse_on (fun _ h => decompose_exterior hr hR hv' ha' h) hc
    (fun j => (hV j).2.1) hu'.2.2 hG' hG
  refine ⟨{ toFun := G
            invFun := G'
            source := exterior B r f p
            target := exterior B r f' p'
            map_source' := hGM
            map_target' := hGM'
            left_inv' := fun _ h => hl₁ h
            right_inv' := fun _ h => hl₂ h
            open_source := he
            open_target := he'
            continuousOn_toFun := fun _ h => (hGh _ h).continuousAt.continuousWithinAt
            continuousOn_invFun := fun _ h => (hGh' _ h).continuousAt.continuousWithinAt },
    rfl,rfl,fun _ h => (hGh _ h).contMDiffWithinAt,
    fun _ h => (hGh' _ h).contMDiffWithinAt,hG,hG'⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
