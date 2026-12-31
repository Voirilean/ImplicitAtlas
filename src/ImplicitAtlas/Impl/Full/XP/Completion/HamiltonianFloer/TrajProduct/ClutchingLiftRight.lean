import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

set_option synthInstance.maxHeartbeats 200000

/-!
# Lifting Right Contractions through `clutchCurve` (`ClutchingLiftRight`)

Lifts `ContractsOne` and `Contraction` on the right factor `B₁ → B₂` through `clutchCurve X`,
yielding `clutchMapRight`, `contractsOne_clutchRight`, and `contraction_clutchRight`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftRight

theorem contMDiffAt_complex_iff'' {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (f : X → Y) (x : X) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x ↔ ContinuousAt f x ∧
      ContDiffAt ℂ ω (chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  rw [contMDiffAt_iff]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    ModelWithCorners.range_eq_univ, Set.range_id, contDiffWithinAt_univ, id_eq,
    Function.comp_apply]

theorem contMDiffAt_sum_map_inl' {M₁ M₂ N₁ N₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    [TopologicalSpace N₁] [ChartedSpace ℂ N₁] [TopologicalSpace N₂] [ChartedSpace ℂ N₂]
    {f : M₁ → N₁} {g : M₂ → N₂} {a : M₁}
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f a) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.map f g) (Sum.inl a) := by
  have hinl : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inl : N₁ → N₁ ⊕ N₂) (f a) :=
    contMDiff_inl_complex (f a)
  have h1 := (contMDiffAt_complex_iff'' ((Sum.inl : N₁ → N₁ ⊕ N₂) ∘ f) a).mp (hinl.comp a hf)
  rw [contMDiffAt_complex_iff'']
  refine ⟨?_, ?_⟩
  · rw [ContinuousAt, ← (Topology.IsOpenEmbedding.inl (X := M₁) (Y := M₂)).map_nhds_eq,
      Filter.tendsto_map'_iff]
    exact h1.1
  · have e1 : chartAt ℂ (Sum.inl a : M₁ ⊕ M₂) (Sum.inl a) = chartAt ℂ a a := by
      rw [show chartAt ℂ (Sum.inl a : M₁ ⊕ M₂) =
        (chartAt ℂ a).lift_openEmbedding Topology.IsOpenEmbedding.inl from rfl,
        PartialHomeomorph.lift_openEmbedding_apply]
    rw [e1]; exact h1.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

theorem contMDiffAt_sum_map_inr' {M₁ M₂ N₁ N₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    [TopologicalSpace N₁] [ChartedSpace ℂ N₁] [TopologicalSpace N₂] [ChartedSpace ℂ N₂]
    {f : M₁ → N₁} {g : M₂ → N₂} {b : M₂}
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g b) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.map f g) (Sum.inr b) := by
  have hinr : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sum.inr : N₂ → N₁ ⊕ N₂) (g b) :=
    contMDiff_inr_complex (g b)
  have h1 := (contMDiffAt_complex_iff'' ((Sum.inr : N₂ → N₁ ⊕ N₂) ∘ g) b).mp (hinr.comp b hg)
  rw [contMDiffAt_complex_iff'']
  refine ⟨?_, ?_⟩
  · rw [ContinuousAt, ← (Topology.IsOpenEmbedding.inr (X := M₁) (Y := M₂)).map_nhds_eq,
      Filter.tendsto_map'_iff]
    exact h1.1
  · have e1 : chartAt ℂ (Sum.inr b : M₁ ⊕ M₂) (Sum.inr b) = chartAt ℂ b b := by
      rw [show chartAt ℂ (Sum.inr b : M₁ ⊕ M₂) =
        (chartAt ℂ b).lift_openEmbedding Topology.IsOpenEmbedding.inr from rfl,
        PartialHomeomorph.lift_openEmbedding_apply]
    rw [e1]; exact h1.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

theorem isOpen_cc_compl {N : Type*} [TopologicalSpace N] (K : ConnectedComponents N) :
    IsOpen ({x : N | ConnectedComponents.mk x = K}ᶜ) := by
  obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe K
  have heq : {x : N | ConnectedComponents.mk x = ConnectedComponents.mk x₀} = connectedComponent x₀ := by
    ext x; exact ConnectedComponents.coe_eq_coe'
  rw [heq]; exact isClosed_connectedComponent.isOpen_compl

variable {r_a r_b : ℕ}

def clutchMapRight (X : MarkedCurve 0 (2 + r_a)) {B₁ B₂ : MarkedCurve 0 (2 + r_b)}
    (p : B₁.curve.C → B₂.curve.C) (hp0 : p (B₁.mark ⟨0, by omega⟩) = B₂.mark ⟨0, by omega⟩) :
    ClutchC X B₁ → ClutchC X B₂ :=
  Quotient.lift
    (Sum.elim (fun a => clutchInl X B₂ (X.curve.ν a)) (fun b => clutchInr X B₂ (p (B₁.curve.ν b))))
    (by
      rintro (a | b) (a' | b') h
      · change X.curve.ν a = X.curve.ν a' at h; exact congrArg (clutchInl X B₂) h
      · change X.curve.ν a = X.mark ⟨1, by omega⟩ ∧ B₁.curve.ν b' = B₁.mark ⟨0, by omega⟩ at h
        change clutchInl X B₂ (X.curve.ν a) = clutchInr X B₂ (p (B₁.curve.ν b'))
        rw [h.1, h.2, hp0]; exact (clutchInl_eq_clutchInr_iff X B₂).mpr ⟨rfl, rfl⟩
      · change B₁.curve.ν b = B₁.mark ⟨0, by omega⟩ ∧ X.curve.ν a' = X.mark ⟨1, by omega⟩ at h
        change clutchInr X B₂ (p (B₁.curve.ν b)) = clutchInl X B₂ (X.curve.ν a')
        rw [h.1, h.2, hp0]; exact ((clutchInl_eq_clutchInr_iff X B₂).mpr ⟨rfl, rfl⟩).symm
      · change B₁.curve.ν b = B₁.curve.ν b' at h; exact congrArg (clutchInr X B₂ ∘ p) h)

theorem clutchMapRight_inl (X : MarkedCurve 0 (2 + r_a)) {B₁ B₂ : MarkedCurve 0 (2 + r_b)}
    (p : B₁.curve.C → B₂.curve.C) (hp0 : p (B₁.mark ⟨0, by omega⟩) = B₂.mark ⟨0, by omega⟩)
    (c : X.curve.C) :
    clutchMapRight X p hp0 (clutchInl X B₁ c) = clutchInl X B₂ c := by
  obtain ⟨a, rfl⟩ := X.curve.ν_surjective c; rw [clutchInl_ν]; rfl

theorem clutchMapRight_inr (X : MarkedCurve 0 (2 + r_a)) {B₁ B₂ : MarkedCurve 0 (2 + r_b)}
    (p : B₁.curve.C → B₂.curve.C) (hp0 : p (B₁.mark ⟨0, by omega⟩) = B₂.mark ⟨0, by omega⟩)
    (c : B₁.curve.C) :
    clutchMapRight X p hp0 (clutchInr X B₁ c) = clutchInr X B₂ (p c) := by
  obtain ⟨b, rfl⟩ := B₁.curve.ν_surjective c; rw [clutchInr_ν]; rfl

theorem contractsOne_clutchRight (X : MarkedCurve 0 (2 + r_a)) {B₁ B₂ : MarkedCurve 0 (2 + r_b)}
    {p : B₁.curve.C → B₂.curve.C} (hp : ContractsOne B₁ B₂ p) :
    ContractsOne (clutchCurve X B₁) (clutchCurve X B₂)
      (clutchMapRight X p (hp.2.1 ⟨0, by omega⟩)) := by
  have hp0 : p (B₁.mark ⟨0, by omega⟩) = B₂.mark ⟨0, by omega⟩ := hp.2.1 ⟨0, by omega⟩
  have hcont : Continuous (clutchMapRight X p hp0) :=
    continuous_quot_lift _ ((continuous_clutchInl X B₂ |>.comp X.curve.isQuotientMap.continuous).sum_elim
      (continuous_clutchInr X B₂ |>.comp (hp.1.continuous.comp B₁.curve.isQuotientMap.continuous)))
  have hsurj : Function.Surjective (clutchMapRight X p hp0) := fun q => by
    obtain ⟨a | b, rfl⟩ := Quotient.exists_rep q
    · exact ⟨clutchInl X B₁ (X.curve.ν a), by rw [clutchMapRight_inl, clutchInl_ν]⟩
    · obtain ⟨c, hc⟩ := hp.1.surjective (B₂.curve.ν b)
      exact ⟨clutchInr X B₁ c, by rw [clutchMapRight_inr, hc, clutchInr_ν]⟩
  have hquot : Topology.IsQuotientMap (clutchMapRight X p hp0) := by
    rw [Topology.isQuotientMap_iff]
    refine ⟨hsurj, fun U => ⟨fun hU => hU.preimage hcont, fun hU => ?_⟩⟩
    rw [isOpen_coinduced, isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have h1 : (Sum.inl ⁻¹' (Quotient.mk (clutchSetoid X B₂) ⁻¹' U)) =
          (clutchInl X B₁ ∘ X.curve.ν) ⁻¹' (clutchMapRight X p hp0 ⁻¹' U) := by
        ext a; simp only [Set.mem_preimage, Function.comp_apply]
        rw [clutchMapRight_inl, clutchInl_ν]
      change IsOpen (Sum.inl ⁻¹' (Quotient.mk (clutchSetoid X B₂) ⁻¹' U))
      rw [h1]
      exact hU.preimage ((continuous_clutchInl X B₁).comp X.curve.isQuotientMap.continuous)
    · have h2 : IsOpen (clutchInr X B₂ ⁻¹' U) := by
        rw [← hp.1.isOpen_preimage]
        have h3 : p ⁻¹' (clutchInr X B₂ ⁻¹' U) = clutchInr X B₁ ⁻¹' (clutchMapRight X p hp0 ⁻¹' U) := by
          ext c; simp only [Set.mem_preimage, clutchMapRight_inr]
        rw [h3]; exact hU.preimage (continuous_clutchInr X B₁)
      have h4 : (Sum.inr ⁻¹' (Quotient.mk (clutchSetoid X B₂) ⁻¹' U)) =
          B₂.curve.ν ⁻¹' (clutchInr X B₂ ⁻¹' U) := by
        ext b; simp only [Set.mem_preimage, clutchInr_ν]
      change IsOpen (Sum.inr ⁻¹' (Quotient.mk (clutchSetoid X B₂) ⁻¹' U))
      rw [h4]; exact h2.preimage B₂.curve.isQuotientMap.continuous
  have hmarks : ∀ i, clutchMapRight X p hp0 (clutchMark X B₁ i) = clutchMark X B₂ i := fun i => by
    unfold clutchMark
    split_ifs
    · exact clutchMapRight_inl X p hp0 _
    · rw [clutchMapRight_inr, hp.2.1]
    · exact clutchMapRight_inl X p hp0 _
    · rw [clutchMapRight_inr, hp.2.1]
  obtain ⟨K, hKu, hfib, f, j, hf, hj, hfj, hjf⟩ := hp.2.2
  let K' := clutchCompEquiv X B₁ (Sum.inr K)
  let E : Set B₁.curve.N := {x | ConnectedComponents.mk x = K}
  let E' : Set (X.curve.N ⊕ B₁.curve.N) := {z | ConnectedComponents.mk z = K'}
  have hE'_eq : E' = Sum.inr '' E := by
    ext (a | b)
    · simp only [E', K', Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false,
        exists_false, iff_false]
      intro h
      have h' : clutchCompEquiv X B₁ (Sum.inl (ConnectedComponents.mk a)) =
          clutchCompEquiv X B₁ (Sum.inr K) := h
      exact Sum.inl_ne_inr ((clutchCompEquiv X B₁).injective h')
    · simp only [E', E, K', Set.mem_setOf_eq, Set.mem_image, Sum.inr.injEq, exists_eq_right]
      change clutchCompEquiv X B₁ (Sum.inr (ConnectedComponents.mk b)) =
        clutchCompEquiv X B₁ (Sum.inr K) ↔ _
      rw [(clutchCompEquiv X B₁).injective.eq_iff, Sum.inr.injEq]
  have hspec : specialOn (clutchCurve X B₁) K' ⊆ Sum.inr '' specialOn B₁ K := by
    intro z hz
    have hzE : z ∈ Sum.inr '' E := hE'_eq ▸ hz.1
    obtain ⟨b, hb, rfl⟩ := hzE
    refine ⟨b, ⟨hb, ?_⟩, rfl⟩
    rcases hz.2 with ⟨a' | b', hne, hν⟩ | ⟨i, hi⟩
    · have hrel : B₁.curve.ν b = B₁.mark ⟨0, by omega⟩ ∧ X.curve.ν a' = X.mark ⟨1, by omega⟩ :=
        Quotient.exact hν
      exact Or.inr ⟨⟨0, by omega⟩, hrel.1.symm⟩
    · exact Or.inl ⟨b', fun h => hne (congrArg Sum.inr h), Quotient.exact hν⟩
    · change clutchMark X B₁ i = Quotient.mk _ (Sum.inr b) at hi
      unfold clutchMark at hi
      split_ifs at hi with h0 h1 ha
      · rw [← clutchInr_ν] at hi
        exact Or.inr ⟨⟨0, by omega⟩, ((clutchInl_eq_clutchInr_iff X B₁).mp hi).2.symm⟩
      · rw [← clutchInr_ν] at hi; exact Or.inr ⟨⟨1, by omega⟩, clutchInr_injective X B₁ hi⟩
      · rw [← clutchInr_ν] at hi
        exact Or.inr ⟨⟨0, by omega⟩, ((clutchInl_eq_clutchInr_iff X B₁).mp hi).2.symm⟩
      · rw [← clutchInr_ν] at hi
        exact Or.inr ⟨⟨i.val - r_a, by omega⟩, clutchInr_injective X B₁ hi⟩
  have hKu' : unstableRational (clutchCurve X B₁) K' :=
    ⟨clutchComponentGenus_zero X B₁ K', (hKu.2.1.image Sum.inr).subset hspec,
      (Set.ncard_le_ncard hspec (hKu.2.1.image Sum.inr)).trans
        ((Set.ncard_image_of_injective _ Sum.inr_injective).trans_le hKu.2.2)⟩
  have hmem_E' : ∀ u : ClutchC X B₁, u ∈ (clutchCurve X B₁).curve.ν '' E' ↔
      (∃ a, u = clutchInl X B₁ (X.curve.ν a) ∧ X.curve.ν a = X.mark ⟨1, by omega⟩ ∧
        B₁.mark ⟨0, by omega⟩ ∈ B₁.curve.ν '' E) ∨
      (∃ b, u = clutchInr X B₁ (B₁.curve.ν b) ∧ B₁.curve.ν b ∈ B₁.curve.ν '' E) := by
    intro u; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hE'_eq] at hz; obtain ⟨b, hb, rfl⟩ := hz
      exact Or.inr ⟨b, (clutchInr_ν X B₁ b).symm, ⟨b, hb, rfl⟩⟩
    · rintro (⟨a, rfl, ha, b, hb, hb0⟩ | ⟨b, rfl, b', hb', hb'eq⟩)
      · refine ⟨Sum.inr b, hE'_eq.symm ▸ ⟨b, hb, rfl⟩, ?_⟩
        change Quotient.mk _ (Sum.inr b) = _
        rw [← clutchInr_ν, hb0, ha]; exact ((clutchInl_eq_clutchInr_iff X B₁).mpr ⟨rfl, rfl⟩).symm
      · refine ⟨Sum.inr b', hE'_eq.symm ▸ ⟨b', hb', rfl⟩, ?_⟩
        change Quotient.mk _ (Sum.inr b') = _
        rw [← clutchInr_ν, hb'eq]
  refine ⟨hquot, hmarks, K', hKu', ?_, Sum.map id f, Sum.map id j, ?_, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨a₁ | b₁, rfl⟩ := Quotient.exists_rep u <;> obtain ⟨a₂ | b₂, rfl⟩ := Quotient.exists_rep v
    · rw [← clutchInl_ν, ← clutchInl_ν, clutchMapRight_inl, clutchMapRight_inl]
      constructor
      · intro h; exact Or.inl (congrArg (clutchInl X B₁) (clutchInl_injective X B₂ h))
      · rintro (h | ⟨hu, hv⟩)
        · exact congrArg (clutchInl X B₂) (clutchInl_injective X B₁ h)
        · change _ ∈ (clutchCurve X B₁).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have ha₁ : X.curve.ν a₁ = X.mark ⟨1, by omega⟩ := by
            rcases hu with ⟨a, ha, ha1, _⟩ | ⟨b, hb, _⟩
            · rw [clutchInl_injective X B₁ ha]; exact ha1
            · exact ((clutchInl_eq_clutchInr_iff X B₁).mp hb).1
          have ha₂ : X.curve.ν a₂ = X.mark ⟨1, by omega⟩ := by
            rcases hv with ⟨a, ha, ha2, _⟩ | ⟨b, hb, _⟩
            · rw [clutchInl_injective X B₁ ha]; exact ha2
            · exact ((clutchInl_eq_clutchInr_iff X B₁).mp hb).1
          rw [ha₁, ha₂]
    · rw [← clutchInl_ν, ← clutchInr_ν, clutchMapRight_inl, clutchMapRight_inr,
        clutchInl_eq_clutchInr_iff, clutchInl_eq_clutchInr_iff, ← hp0, hfib]
      constructor
      · rintro ⟨ha₁, hb₂ | ⟨hb₂E, h0E⟩⟩
        · exact Or.inl ⟨ha₁, hb₂⟩
        · exact Or.inr ⟨(hmem_E' _).mpr (Or.inl ⟨a₁, rfl, ha₁, h0E⟩),
            (hmem_E' _).mpr (Or.inr ⟨b₂, rfl, hb₂E⟩)⟩
      · rintro (⟨ha₁, hb₂⟩ | ⟨hu, hv⟩)
        · exact ⟨ha₁, Or.inl hb₂⟩
        · change _ ∈ (clutchCurve X B₁).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have ha₁ : X.curve.ν a₁ = X.mark ⟨1, by omega⟩ ∧ B₁.mark ⟨0, by omega⟩ ∈ B₁.curve.ν '' E := by
            rcases hu with ⟨a, ha, ha1, h0E⟩ | ⟨b, hb, hbE⟩
            · rw [clutchInl_injective X B₁ ha]; exact ⟨ha1, h0E⟩
            · have h' := (clutchInl_eq_clutchInr_iff X B₁).mp hb
              exact ⟨h'.1, h'.2 ▸ hbE⟩
          have hb₂ : B₁.curve.ν b₂ ∈ B₁.curve.ν '' E := by
            rcases hv with ⟨a, ha, _, h0E⟩ | ⟨b, hb, hbE⟩
            · rw [((clutchInl_eq_clutchInr_iff X B₁).mp ha.symm).2]; exact h0E
            · rw [clutchInr_injective X B₁ hb]; exact hbE
          exact ⟨ha₁.1, Or.inr ⟨hb₂, ha₁.2⟩⟩
    · rw [← clutchInr_ν, ← clutchInl_ν, clutchMapRight_inr, clutchMapRight_inl]
      constructor
      · intro h
        have h' := (clutchInl_eq_clutchInr_iff X B₂).mp h.symm
        rw [← hp0, hfib] at h'
        rcases h'.2 with hb₁ | ⟨hb₁E, h0E⟩
        · exact Or.inl ((clutchInl_eq_clutchInr_iff X B₁).mpr ⟨h'.1, hb₁⟩).symm
        · exact Or.inr ⟨(hmem_E' _).mpr (Or.inr ⟨b₁, rfl, hb₁E⟩),
            (hmem_E' _).mpr (Or.inl ⟨a₂, rfl, h'.1, h0E⟩)⟩
      · rintro (h | ⟨hu, hv⟩)
        · have h' := (clutchInl_eq_clutchInr_iff X B₁).mp h.symm
          exact ((clutchInl_eq_clutchInr_iff X B₂).mpr ⟨h'.1, h'.2 ▸ hp0⟩).symm
        · change _ ∈ (clutchCurve X B₁).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have ha₂ : X.curve.ν a₂ = X.mark ⟨1, by omega⟩ ∧ B₁.mark ⟨0, by omega⟩ ∈ B₁.curve.ν '' E := by
            rcases hv with ⟨a, ha, ha2, h0E⟩ | ⟨b, hb, hbE⟩
            · rw [clutchInl_injective X B₁ ha]; exact ⟨ha2, h0E⟩
            · have h' := (clutchInl_eq_clutchInr_iff X B₁).mp hb; exact ⟨h'.1, h'.2 ▸ hbE⟩
          have hb₁ : B₁.curve.ν b₁ ∈ B₁.curve.ν '' E := by
            rcases hu with ⟨a, ha, _, h0E⟩ | ⟨b, hb, hbE⟩
            · rw [((clutchInl_eq_clutchInr_iff X B₁).mp ha.symm).2]; exact h0E
            · rw [clutchInr_injective X B₁ hb]; exact hbE
          exact ((clutchInl_eq_clutchInr_iff X B₂).mpr
            ⟨ha₂.1, ((hfib _ _).mpr (Or.inr ⟨hb₁, ha₂.2⟩)).trans hp0⟩).symm
    · rw [← clutchInr_ν, ← clutchInr_ν, clutchMapRight_inr, clutchMapRight_inr]
      constructor
      · intro h
        rcases (hfib _ _).mp (clutchInr_injective X B₂ h) with heq | ⟨h1, h2⟩
        · exact Or.inl (congrArg (clutchInr X B₁) heq)
        · exact Or.inr ⟨(hmem_E' _).mpr (Or.inr ⟨b₁, rfl, h1⟩),
            (hmem_E' _).mpr (Or.inr ⟨b₂, rfl, h2⟩)⟩
      · rintro (h | ⟨hu, hv⟩)
        · exact congrArg (clutchInr X B₂ ∘ p) (clutchInr_injective X B₁ h)
        · change _ ∈ (clutchCurve X B₁).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have hb₁ : B₁.curve.ν b₁ ∈ B₁.curve.ν '' E := by
            rcases hu with ⟨a, ha, _, h0E⟩ | ⟨b, hb, hbE⟩
            · rw [((clutchInl_eq_clutchInr_iff X B₁).mp ha.symm).2]; exact h0E
            · rw [clutchInr_injective X B₁ hb]; exact hbE
          have hb₂ : B₁.curve.ν b₂ ∈ B₁.curve.ν '' E := by
            rcases hv with ⟨a, ha, _, h0E⟩ | ⟨b, hb, hbE⟩
            · rw [((clutchInl_eq_clutchInr_iff X B₁).mp ha.symm).2]; exact h0E
            · rw [clutchInr_injective X B₁ hb]; exact hbE
          exact congrArg (clutchInr X B₂) ((hfib _ _).mpr (Or.inr ⟨hb₁, hb₂⟩))
  · rintro (a | b) hz
    · exact (contMDiffAt_sum_map_inl' (contMDiff_id a)).contMDiffWithinAt
    · have hb : b ∈ Eᶜ := fun h => hz (show Sum.inr b ∈ E' from hE'_eq.symm ▸ ⟨b, h, rfl⟩)
      exact (contMDiffAt_sum_map_inr' (hf.contMDiffAt ((isOpen_cc_compl K).mem_nhds hb))).contMDiffWithinAt
  · exact contMDiff_sum_elim_complex contMDiff_inl_complex (contMDiff_inr_complex.comp hj)
  · rintro (a | b)
    · exact ⟨fun h => by
        change Sum.inl a ∈ E' at h; rw [hE'_eq] at h
        rcases h with ⟨_, _, h'⟩; exact Sum.inr_ne_inl h', rfl⟩
    · exact ⟨fun h => by
        change Sum.inr (j b) ∈ E' at h; rw [hE'_eq] at h
        rcases h with ⟨b', hb', h'⟩; exact (hfj b).1 (Sum.inr.inj h' ▸ hb'),
        congrArg Sum.inr (hfj b).2⟩
  · rintro (a | b) hz
    · exact ⟨rfl, by
        change Quotient.mk _ (Sum.inl a) = clutchMapRight X p hp0 (Quotient.mk _ (Sum.inl a))
        rw [← clutchInl_ν X B₁ a, clutchMapRight_inl, clutchInl_ν]⟩
    · have hb : b ∈ Eᶜ := fun h => hz (show Sum.inr b ∈ E' from hE'_eq.symm ▸ ⟨b, h, rfl⟩)
      exact ⟨congrArg Sum.inr (hjf b hb).1, by
        change Quotient.mk _ (Sum.inr (f b)) = clutchMapRight X p hp0 (Quotient.mk _ (Sum.inr b))
        rw [← clutchInr_ν, (hjf b hb).2]; rfl⟩

theorem contraction_clutchRight (X : MarkedCurve 0 (2 + r_a)) {B₁ B₂ : MarkedCurve 0 (2 + r_b)}
    {p : B₁.curve.C → B₂.curve.C} (hp : Contraction B₁ B₂ p) :
    Contraction (clutchCurve X B₁) (clutchCurve X B₂)
      (clutchMapRight X p (hp.marks ⟨0, by omega⟩)) := by
  induction hp with
  | iso e =>
    have heq : clutchMapRight X e.hom (e.hom_mark ⟨0, by omega⟩) =
        (clutchIso (MarkedCurve.Iso.refl X) e).hom := by
      funext q; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep q
      · rw [← clutchInl_ν, clutchMapRight_inl, clutchIso_hom_inl]; rfl
      · rw [← clutchInr_ν, clutchMapRight_inr, clutchIso_hom_inr]
    rw [heq]; exact Contraction.iso (clutchIso (MarkedCurve.Iso.refl X) e)
  | @step A B D p q hp1 hp2 ih =>
    have h0 : (q ∘ p) (A.mark ⟨0, by omega⟩) = D.mark ⟨0, by omega⟩ := by
      simp [hp1.2.1, hp2.marks]
    have hcomp : clutchMapRight X (q ∘ p) h0 =
        clutchMapRight X q (hp2.marks ⟨0, by omega⟩) ∘
          clutchMapRight X p (hp1.2.1 ⟨0, by omega⟩) := by
      funext q'; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep q'
      · rw [← clutchInl_ν]; simp [clutchMapRight_inl]
      · rw [← clutchInr_ν]; simp [clutchMapRight_inr]
    rw [hcomp]
    exact Contraction.step (contractsOne_clutchRight X hp1) ih

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftRight
end
