import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackCollarCollapse

open VFC
/-!
# The open collars of the track retract onto its two ends

McDuff–Wehrheim (arXiv:1508.01560), Lemma 7.2.11 and (8.2.3).  With the collapse
`f : T ∖ K → T ∖ K` of `track_collar_collapse` (time pushed to `0` or `1` on the two disjoint collar
branches, identity on the ends), the track minus the compact kernel `K = {δ ≤ time ≤ 1-δ}` is
homotopy equivalent to the track minus the open part `U = {0 < time < 1}`, i.e. to the two ends:
the inclusion `i : T ∖ U → T ∖ K` has the homotopy inverse `r = f` (corestricted), with
`r ∘ i = id` on the nose and `i ∘ r = f ≃ id`.  The chain-level consequences and the signs are
treated by later cards.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem track_collar_retraction :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P →
    ∀ ε : ℝ, 0 < ε → ε < 1/2 → (∀ t ≤ ε, P t = p) → (∀ t ≥ 1-ε, P t = q) →
    ∀ δ : ℝ, 0 < δ → δ < ε →
      let U : Set ↥(track s P) := {x | x.val.1 ∈ Set.Ioo (0 : ℝ) 1}
      let K : Set ↥(track s P) := {x | x.val.1 ∈ Set.Icc δ (1-δ)}
      ∃ (i : C(↥(Uᶜ : Set ↥(track s P)), ↥(Kᶜ : Set ↥(track s P))))
        (r : C(↥(Kᶜ : Set ↥(track s P)), ↥(Uᶜ : Set ↥(track s P)))),
        (∀ y, (i y).val = y.val) ∧
        ContinuousMap.Homotopic (r.comp i) (ContinuousMap.id _) ∧
        ContinuousMap.Homotopic (i.comp r) (ContinuousMap.id _) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s d hd W p q hp hq c₀ c₁ hc₀ hc₁ P hP ε hε0 hε1
    hp' hq' δ hδ hδε
  obtain ⟨f, hf1, hf2, hf3⟩ := track_collar_collapse oB oE hor s d hd W p q hp hq c₀ c₁ hc₀ hc₁ P hP
    ε hε0 hε1 hp' hq' δ hδ hδε
  intro U K
  have hUK : ∀ y : ↥(track s P), y ∉ U → y ∉ K := by
    intro y hy hK
    apply hy
    obtain ⟨h1, h2⟩ := hK
    exact ⟨by linarith, by linarith⟩
  let i : C(↥(Uᶜ : Set ↥(track s P)), ↥(Kᶜ : Set ↥(track s P))) :=
    ⟨fun y => ⟨y.val, hUK y.val y.property⟩, continuous_subtype_val.subtype_mk _⟩
  let rr : C(↥(Kᶜ : Set ↥(track s P)), ↥(Uᶜ : Set ↥(track s P))) :=
    ⟨fun x => ⟨(f x).val, hf1 x⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  refine ⟨i, rr, fun y => rfl, ?_, ?_⟩
  · have h : rr.comp i = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun y => Subtype.ext ?_
      change (f (i y)).val = y.val
      rw [hf2 (i y) y.property]
      rfl
    rw [h]
  · have h : i.comp rr = f := ContinuousMap.ext fun x => Subtype.ext rfl
    rw [h]
    exact hf3

end XT3PertGen
end
