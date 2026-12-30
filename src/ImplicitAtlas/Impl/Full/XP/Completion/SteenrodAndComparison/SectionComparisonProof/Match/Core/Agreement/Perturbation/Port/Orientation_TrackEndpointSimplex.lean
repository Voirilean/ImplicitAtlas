import VirtualFundamentalClass.Specs.RelativeOrientation

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

-- As in ZeroSphereCycles, pass from the convex real simplex to the NNReal model.
private theorem endpoint_delta_preconnected (n : ℕ) : PreconnectedSpace (DeltaQ n) := by
  let f : ↥(stdSimplex ℝ (Fin (n+1))) → DeltaQ n := fun x =>
    ⟨fun i => Real.toNNReal (x.val i), by
      change ∑ i : Fin (n+1), Real.toNNReal (x.val i) = 1
      apply NNReal.eq
      rw [NNReal.coe_sum, NNReal.coe_one]
      exact (Finset.sum_congr rfl (fun i _ => Real.coe_toNNReal _ (x.property.1 i))).trans x.property.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_real_toNNReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have he (w : DeltaQ n) : ∃ x, f x = w := by
    refine ⟨⟨fun i => (w.val i : ℝ), fun i => (w.val i).property, ?_⟩, ?_⟩
    · rw [← NNReal.coe_sum, show (∑ i : Fin (n+1), w.val i) = 1 from w.property, NNReal.coe_one]
    · apply Subtype.ext
      funext i
      exact Real.toNNReal_coe
  haveI : PreconnectedSpace ↥(stdSimplex ℝ (Fin (n+1))) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex _ _).isPreconnected
  constructor
  rw [← Set.range_eq_univ.mpr (show Function.Surjective f from he)]
  exact isPreconnected_range hf

theorem track_endpoint_simplex :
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
    (_hp : localized s p W.val) (_hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P →
    ∀ (j₀ : C(↥(zeros (s+p)), ↥(track s P))) (j₁ : C(↥(zeros (s+q)), ↥(track s P))),
    (∀ x, (j₀ x).val = (0, x.val)) → (∀ x, (j₁ x).val = (1, x.val)) →
    ∀ σ : C(DeltaQ d, ↥(track s P)),
      (∀ u, (σ u).val.1 ∉ Set.Ioo (0 : ℝ) 1) →
      (∃ τ : C(DeltaQ d, ↥(zeros (s+p))), σ = j₀.comp τ) ∨
      (∃ τ : C(DeltaQ d, ↥(zeros (s+q))), σ = j₁.comp τ) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d _ W p q _ _ c₀ c₁ _ _ P hP
  intro j₀ j₁ hj₀ hj₁ σ hσ
  let t := fun u : DeltaQ d => (σ u).val.1
  have ht : Continuous t := (continuous_subtype_val.comp σ.continuous).fst
  have hb (u : DeltaQ d) : t u = 0 ∨ t u = 1 := by
    have hu : t u ∈ Set.Icc (0 : ℝ) 1 := (σ u).property.1
    by_cases h : t u = 0
    · exact Or.inl h
    · exact Or.inr (le_antisymm hu.2 (not_lt.mp fun h' => hσ u ⟨lt_of_le_of_ne hu.1 (Ne.symm h), h'⟩))
  have hside : (∀ u, t u = 0) ∨ (∀ u, t u = 1) := by
    haveI : PreconnectedSpace (DeltaQ d) := endpoint_delta_preconnected d
    by_cases hz : ∀ u, t u = 0
    · exact Or.inl hz
    right
    push_neg at hz
    obtain ⟨v, hv⟩ := hz
    intro u
    apply (hb u).resolve_left
    intro hu
    have hv' := (hb v).resolve_left hv
    obtain ⟨w, hw⟩ := intermediate_value_univ u v ht
      (show (1 / 2 : ℝ) ∈ Set.Icc (t u) (t v) by rw [hu, hv']; norm_num)
    exact hσ w (show t w ∈ Set.Ioo (0 : ℝ) 1 by rw [hw]; norm_num)
  obtain ⟨h₀, h₁⟩ := ends s p q W.val P hP
  have hy : Continuous (fun u => (σ u).val.2) :=
    (continuous_subtype_val.comp σ.continuous).snd
  rcases hside with h | h
  · left
    have hmem (u : DeltaQ d) : (σ u).val.2 ∈ zeros (s+p) := by
      have hz : (σ u).val.2 ∈ zeros (s + P (t u)) := (σ u).property.2
      rwa [h u, h₀] at hz
    let τ : C(DeltaQ d, ↥(zeros (s+p))) :=
      ⟨fun u => ⟨(σ u).val.2, hmem u⟩, hy.subtype_mk hmem⟩
    refine ⟨τ, ContinuousMap.ext fun u => Subtype.ext ?_⟩
    change (σ u).val = (j₀ (τ u)).val
    rw [hj₀]
    exact Prod.ext (h u) rfl
  · right
    have hmem (u : DeltaQ d) : (σ u).val.2 ∈ zeros (s+q) := by
      have hz : (σ u).val.2 ∈ zeros (s + P (t u)) := (σ u).property.2
      rwa [h u, h₁] at hz
    let τ : C(DeltaQ d, ↥(zeros (s+q))) :=
      ⟨fun u => ⟨(σ u).val.2, hmem u⟩, hy.subtype_mk hmem⟩
    refine ⟨τ, ContinuousMap.ext fun u => Subtype.ext ?_⟩
    change (σ u).val = (j₁ (τ u)).val
    rw [hj₁]
    exact Prod.ext (h u) rfl

end XT3PertGen
end
