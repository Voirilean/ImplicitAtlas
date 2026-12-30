import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPowChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverOpposite

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff

variable {M X : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  [TopologicalSpace X] [ChartedSpace ℂ X] {p : M → X} {B : Set X}
  {d : ℕ} {s : ℂ} {r : ℝ}

theorem lifted_neck
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hs : s ≠ 0) (hr : 0 < r) (hsmall : ‖s‖ / r < r)
    (q : Bool → ℂ → X)
    (hhol : ∀ z ∈ ringDomain (‖s‖ / r) r, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (q true) z)
    (hinj : InjOn (q true) (ringDomain (‖s‖ / r) r))
    (hm : MapsTo (q true) (ringDomain (‖s‖ / r) r) B)
    (hrec : ∀ z ∈ ringDomain (‖s‖ / r) r, q false z = q true (s / z)) :
    ∃ (P : Equiv.Perm (Fin d)) (L : Finset (Fin d)),
      ∀ t : Fin d → ℂ, (∀ i, (t i) ^ degreeAt P i = s) →
      ∃ c : Fin d → Bool → PartialHomeomorph ℂ M,
        (∀ i b, (c i b).source = neckDomain s r (degreeAt P i)) ∧
        (∀ i b z, z ∈ (c i b).source → p (c i b z) = q b (z ^ degreeAt P i)) ∧
        (∀ i b z, z ∈ (c i b).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i b) z) ∧
        (∀ i b y, y ∈ (c i b).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i b).symm y) ∧
        (∀ i, (c i false).target = (c i true).target) ∧
        (∀ i z, c i false z = c i true (t i / z)) ∧
        (∀ i y, y ∈ (c i true).target → (c i true).symm y * (c i false).symm y = t i) ∧
        (∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (c i true).target (c j true).target) ∧
        p ⁻¹' (q true '' ringDomain (‖s‖ / r) r) = ⋃ i ∈ L, (c i true).target := by
  obtain ⟨P,L,u,hu,hp',hhol',hinv,hd,hcov⟩ := lifted_annuli hp hf hT
    (div_nonneg (norm_nonneg _) hr.le) hsmall hhol hinj hm
  refine ⟨P,L,?_⟩
  intro t ht
  choose v hvs hvt hv hvi hvh hvhi using fun i =>
    neck_opposite (u i) hs hr (degreeAt_pos P i) (ht i) (hu i) (hhol' i) (hinv i)
  let c (i : Fin d) (b : Bool) := if b then u i else v i
  refine ⟨c,?_,?_,?_,?_,hvt,hv,?_,hd,hcov⟩
  · intro i b
    cases b
    · exact (hvs i).trans (hu i)
    exact hu i
  · intro i b z hz
    cases b
    · have hZ : z ∈ neckDomain s r (degreeAt P i) := by
        rw [neckDomain,← hu i,← hvs i];exact hz
      have hx : t i / z ∈ (u i).source := (hu i).symm ▸ neck_swap hs hr (degreeAt_pos P i) (ht i) hZ
      change p (v i z) = q false _
      rw [hv,hp' _ _ hx,div_pow,ht,hrec _ hZ.2]
    exact hp' i z hz
  · intro i b
    cases b
    · exact hvh i
    exact hhol' i
  · intro i b
    cases b
    · exact hvhi i
    exact hinv i
  intro i y hy
  have hz : (u i).symm y ∈ neckDomain s r (degreeAt P i) := by
    rw [neckDomain,← hu i];exact (u i).map_target hy
  change (u i).symm y * (v i).symm y = _
  rw [hvi,mul_div_cancel₀ _ hz.1]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
