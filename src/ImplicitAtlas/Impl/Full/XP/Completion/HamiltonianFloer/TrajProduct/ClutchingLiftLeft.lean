import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftRight

set_option synthInstance.maxHeartbeats 200000

/-!
# Lifting Left Contractions through `clutchCurve` (`ClutchingLiftLeft`)

Lifts `ContractsOne` and `Contraction` on the left factor `A₁ → A₂` through `clutchCurve _ Y`,
yielding `clutchMapLeft`, `contractsOne_clutchLeft`, and `contraction_clutchLeft`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftRight

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftLeft

variable {r_a r_b : ℕ}

def clutchMapLeft {A₁ A₂ : MarkedCurve 0 (2 + r_a)} (Y : MarkedCurve 0 (2 + r_b))
    (p : A₁.curve.C → A₂.curve.C) (hp1 : p (A₁.mark ⟨1, by omega⟩) = A₂.mark ⟨1, by omega⟩) :
    ClutchC A₁ Y → ClutchC A₂ Y :=
  Quotient.lift
    (Sum.elim (fun a => clutchInl A₂ Y (p (A₁.curve.ν a))) (fun b => clutchInr A₂ Y (Y.curve.ν b)))
    (by
      rintro (a | b) (a' | b') h
      · change A₁.curve.ν a = A₁.curve.ν a' at h; exact congrArg (clutchInl A₂ Y ∘ p) h
      · change A₁.curve.ν a = A₁.mark ⟨1, by omega⟩ ∧ Y.curve.ν b' = Y.mark ⟨0, by omega⟩ at h
        change clutchInl A₂ Y (p (A₁.curve.ν a)) = clutchInr A₂ Y (Y.curve.ν b')
        rw [h.1, h.2, hp1]; exact (clutchInl_eq_clutchInr_iff A₂ Y).mpr ⟨rfl, rfl⟩
      · change Y.curve.ν b = Y.mark ⟨0, by omega⟩ ∧ A₁.curve.ν a' = A₁.mark ⟨1, by omega⟩ at h
        change clutchInr A₂ Y (Y.curve.ν b) = clutchInl A₂ Y (p (A₁.curve.ν a'))
        rw [h.1, h.2, hp1]; exact ((clutchInl_eq_clutchInr_iff A₂ Y).mpr ⟨rfl, rfl⟩).symm
      · change Y.curve.ν b = Y.curve.ν b' at h; exact congrArg (clutchInr A₂ Y) h)

theorem clutchMapLeft_inl {A₁ A₂ : MarkedCurve 0 (2 + r_a)} (Y : MarkedCurve 0 (2 + r_b))
    (p : A₁.curve.C → A₂.curve.C) (hp1 : p (A₁.mark ⟨1, by omega⟩) = A₂.mark ⟨1, by omega⟩)
    (c : A₁.curve.C) :
    clutchMapLeft Y p hp1 (clutchInl A₁ Y c) = clutchInl A₂ Y (p c) := by
  obtain ⟨a, rfl⟩ := A₁.curve.ν_surjective c; rw [clutchInl_ν]; rfl

theorem clutchMapLeft_inr {A₁ A₂ : MarkedCurve 0 (2 + r_a)} (Y : MarkedCurve 0 (2 + r_b))
    (p : A₁.curve.C → A₂.curve.C) (hp1 : p (A₁.mark ⟨1, by omega⟩) = A₂.mark ⟨1, by omega⟩)
    (c : Y.curve.C) :
    clutchMapLeft Y p hp1 (clutchInr A₁ Y c) = clutchInr A₂ Y c := by
  obtain ⟨b, rfl⟩ := Y.curve.ν_surjective c; rw [clutchInr_ν]; rfl

theorem contractsOne_clutchLeft {A₁ A₂ : MarkedCurve 0 (2 + r_a)} (Y : MarkedCurve 0 (2 + r_b))
    {p : A₁.curve.C → A₂.curve.C} (hp : ContractsOne A₁ A₂ p) :
    ContractsOne (clutchCurve A₁ Y) (clutchCurve A₂ Y)
      (clutchMapLeft Y p (hp.2.1 ⟨1, by omega⟩)) := by
  have hp1 : p (A₁.mark ⟨1, by omega⟩) = A₂.mark ⟨1, by omega⟩ := hp.2.1 ⟨1, by omega⟩
  have hcont : Continuous (clutchMapLeft Y p hp1) :=
    continuous_quot_lift _ ((continuous_clutchInl A₂ Y |>.comp (hp.1.continuous.comp A₁.curve.isQuotientMap.continuous)).sum_elim
      (continuous_clutchInr A₂ Y |>.comp Y.curve.isQuotientMap.continuous))
  have hsurj : Function.Surjective (clutchMapLeft Y p hp1) := fun q => by
    obtain ⟨a | b, rfl⟩ := Quotient.exists_rep q
    · obtain ⟨c, hc⟩ := hp.1.surjective (A₂.curve.ν a)
      exact ⟨clutchInl A₁ Y c, by rw [clutchMapLeft_inl, hc, clutchInl_ν]⟩
    · exact ⟨clutchInr A₁ Y (Y.curve.ν b), by rw [clutchMapLeft_inr, clutchInr_ν]⟩
  have hquot : Topology.IsQuotientMap (clutchMapLeft Y p hp1) := by
    rw [Topology.isQuotientMap_iff]
    refine ⟨hsurj, fun U => ⟨fun hU => hU.preimage hcont, fun hU => ?_⟩⟩
    rw [isOpen_coinduced, isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have h2 : IsOpen (clutchInl A₂ Y ⁻¹' U) := by
        rw [← hp.1.isOpen_preimage]
        have h3 : p ⁻¹' (clutchInl A₂ Y ⁻¹' U) = clutchInl A₁ Y ⁻¹' (clutchMapLeft Y p hp1 ⁻¹' U) := by
          ext c; simp only [Set.mem_preimage, clutchMapLeft_inl]
        rw [h3]; exact hU.preimage (continuous_clutchInl A₁ Y)
      have h4 : (Sum.inl ⁻¹' (Quotient.mk (clutchSetoid A₂ Y) ⁻¹' U)) =
          A₂.curve.ν ⁻¹' (clutchInl A₂ Y ⁻¹' U) := by
        ext a; simp only [Set.mem_preimage, clutchInl_ν]
      change IsOpen (Sum.inl ⁻¹' (Quotient.mk (clutchSetoid A₂ Y) ⁻¹' U))
      rw [h4]; exact h2.preimage A₂.curve.isQuotientMap.continuous
    · have h1 : (Sum.inr ⁻¹' (Quotient.mk (clutchSetoid A₂ Y) ⁻¹' U)) =
          (clutchInr A₁ Y ∘ Y.curve.ν) ⁻¹' (clutchMapLeft Y p hp1 ⁻¹' U) := by
        ext b; simp only [Set.mem_preimage, Function.comp_apply]
        rw [clutchMapLeft_inr, clutchInr_ν]
      change IsOpen (Sum.inr ⁻¹' (Quotient.mk (clutchSetoid A₂ Y) ⁻¹' U))
      rw [h1]
      exact hU.preimage ((continuous_clutchInr A₁ Y).comp Y.curve.isQuotientMap.continuous)
  have hmarks : ∀ i, clutchMapLeft Y p hp1 (clutchMark A₁ Y i) = clutchMark A₂ Y i := fun i => by
    unfold clutchMark
    split_ifs
    · rw [clutchMapLeft_inl, hp.2.1]
    · exact clutchMapLeft_inr Y p hp1 _
    · rw [clutchMapLeft_inl, hp.2.1]
    · exact clutchMapLeft_inr Y p hp1 _
  obtain ⟨K, hKu, hfib, f, j, hf, hj, hfj, hjf⟩ := hp.2.2
  let K' := clutchCompEquiv A₁ Y (Sum.inl K)
  let E : Set A₁.curve.N := {x | ConnectedComponents.mk x = K}
  let E' : Set (A₁.curve.N ⊕ Y.curve.N) := {z | ConnectedComponents.mk z = K'}
  have hE'_eq : E' = Sum.inl '' E := by
    ext (a | b)
    · simp only [E', E, K', Set.mem_setOf_eq, Set.mem_image, Sum.inl.injEq, exists_eq_right]
      change clutchCompEquiv A₁ Y (Sum.inl (ConnectedComponents.mk a)) =
        clutchCompEquiv A₁ Y (Sum.inl K) ↔ _
      rw [(clutchCompEquiv A₁ Y).injective.eq_iff, Sum.inl.injEq]
    · simp only [E', K', Set.mem_setOf_eq, Set.mem_image, reduceCtorEq, and_false,
        exists_false, iff_false]
      intro h
      have h' : clutchCompEquiv A₁ Y (Sum.inr (ConnectedComponents.mk b)) =
          clutchCompEquiv A₁ Y (Sum.inl K) := h
      exact Sum.inr_ne_inl ((clutchCompEquiv A₁ Y).injective h')
  have hspec : specialOn (clutchCurve A₁ Y) K' ⊆ Sum.inl '' specialOn A₁ K := by
    intro z hz
    have hzE : z ∈ Sum.inl '' E := hE'_eq ▸ hz.1
    obtain ⟨a, ha, rfl⟩ := hzE
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rcases hz.2 with ⟨a' | b', hne, hν⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨a', fun h => hne (congrArg Sum.inl h), Quotient.exact hν⟩
    · have hrel : A₁.curve.ν a = A₁.mark ⟨1, by omega⟩ ∧ Y.curve.ν b' = Y.mark ⟨0, by omega⟩ :=
        Quotient.exact hν
      exact Or.inr ⟨⟨1, by omega⟩, hrel.1.symm⟩
    · change clutchMark A₁ Y i = Quotient.mk _ (Sum.inl a) at hi
      unfold clutchMark at hi
      split_ifs at hi with h0 h1 ha'
      · rw [← clutchInl_ν] at hi; exact Or.inr ⟨⟨0, by omega⟩, clutchInl_injective A₁ Y hi⟩
      · rw [← clutchInl_ν] at hi
        exact Or.inr ⟨⟨1, by omega⟩, ((clutchInl_eq_clutchInr_iff A₁ Y).mp hi.symm).1.symm⟩
      · rw [← clutchInl_ν] at hi; exact Or.inr ⟨⟨i.val, ha'⟩, clutchInl_injective A₁ Y hi⟩
      · rw [← clutchInl_ν] at hi
        exact Or.inr ⟨⟨1, by omega⟩, ((clutchInl_eq_clutchInr_iff A₁ Y).mp hi.symm).1.symm⟩
  have hKu' : unstableRational (clutchCurve A₁ Y) K' :=
    ⟨clutchComponentGenus_zero A₁ Y K', (hKu.2.1.image Sum.inl).subset hspec,
      (Set.ncard_le_ncard hspec (hKu.2.1.image Sum.inl)).trans
        ((Set.ncard_image_of_injective _ Sum.inl_injective).trans_le hKu.2.2)⟩
  have hmem_E' : ∀ u : ClutchC A₁ Y, u ∈ (clutchCurve A₁ Y).curve.ν '' E' ↔
      (∃ a, u = clutchInl A₁ Y (A₁.curve.ν a) ∧ A₁.curve.ν a ∈ A₁.curve.ν '' E) ∨
      (∃ b, u = clutchInr A₁ Y (Y.curve.ν b) ∧ Y.curve.ν b = Y.mark ⟨0, by omega⟩ ∧
        A₁.mark ⟨1, by omega⟩ ∈ A₁.curve.ν '' E) := by
    intro u; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hE'_eq] at hz; obtain ⟨a, ha, rfl⟩ := hz
      exact Or.inl ⟨a, (clutchInl_ν A₁ Y a).symm, ⟨a, ha, rfl⟩⟩
    · rintro (⟨a, rfl, a', ha', ha'eq⟩ | ⟨b, rfl, hb, a, ha, ha1⟩)
      · refine ⟨Sum.inl a', hE'_eq.symm ▸ ⟨a', ha', rfl⟩, ?_⟩
        change Quotient.mk _ (Sum.inl a') = _
        rw [← clutchInl_ν, ha'eq]
      · refine ⟨Sum.inl a, hE'_eq.symm ▸ ⟨a, ha, rfl⟩, ?_⟩
        change Quotient.mk _ (Sum.inl a) = _
        rw [← clutchInl_ν, ha1, hb]; exact (clutchInl_eq_clutchInr_iff A₁ Y).mpr ⟨rfl, rfl⟩
  refine ⟨hquot, hmarks, K', hKu', ?_, Sum.map f id, Sum.map j id, ?_, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨a₁ | b₁, rfl⟩ := Quotient.exists_rep u <;> obtain ⟨a₂ | b₂, rfl⟩ := Quotient.exists_rep v
    · rw [← clutchInl_ν, ← clutchInl_ν, clutchMapLeft_inl, clutchMapLeft_inl]
      constructor
      · intro h
        rcases (hfib _ _).mp (clutchInl_injective A₂ Y h) with heq | ⟨h1, h2⟩
        · exact Or.inl (congrArg (clutchInl A₁ Y) heq)
        · exact Or.inr ⟨(hmem_E' _).mpr (Or.inl ⟨a₁, rfl, h1⟩),
            (hmem_E' _).mpr (Or.inl ⟨a₂, rfl, h2⟩)⟩
      · rintro (h | ⟨hu, hv⟩)
        · exact congrArg (clutchInl A₂ Y ∘ p) (clutchInl_injective A₁ Y h)
        · change _ ∈ (clutchCurve A₁ Y).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have ha₁ : A₁.curve.ν a₁ ∈ A₁.curve.ν '' E := by
            rcases hu with ⟨a, ha, haE⟩ | ⟨b, hb, _, h1E⟩
            · rw [clutchInl_injective A₁ Y ha]; exact haE
            · rw [((clutchInl_eq_clutchInr_iff A₁ Y).mp hb).1]; exact h1E
          have ha₂ : A₁.curve.ν a₂ ∈ A₁.curve.ν '' E := by
            rcases hv with ⟨a, ha, haE⟩ | ⟨b, hb, _, h1E⟩
            · rw [clutchInl_injective A₁ Y ha]; exact haE
            · rw [((clutchInl_eq_clutchInr_iff A₁ Y).mp hb).1]; exact h1E
          exact congrArg (clutchInl A₂ Y) ((hfib _ _).mpr (Or.inr ⟨ha₁, ha₂⟩))
    · rw [← clutchInl_ν, ← clutchInr_ν, clutchMapLeft_inl, clutchMapLeft_inr,
        clutchInl_eq_clutchInr_iff, clutchInl_eq_clutchInr_iff, ← hp1, hfib]
      constructor
      · rintro ⟨ha₁ | ⟨ha₁E, h1E⟩, hb₂⟩
        · exact Or.inl ⟨ha₁, hb₂⟩
        · exact Or.inr ⟨(hmem_E' _).mpr (Or.inl ⟨a₁, rfl, ha₁E⟩),
            (hmem_E' _).mpr (Or.inr ⟨b₂, rfl, hb₂, h1E⟩)⟩
      · rintro (⟨ha₁, hb₂⟩ | ⟨hu, hv⟩)
        · exact ⟨Or.inl ha₁, hb₂⟩
        · change _ ∈ (clutchCurve A₁ Y).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have hb₂ : Y.curve.ν b₂ = Y.mark ⟨0, by omega⟩ ∧ A₁.mark ⟨1, by omega⟩ ∈ A₁.curve.ν '' E := by
            rcases hv with ⟨a, ha, haE⟩ | ⟨b, hb, hb0, h1E⟩
            · have h' := (clutchInl_eq_clutchInr_iff A₁ Y).mp ha.symm; exact ⟨h'.2, h'.1 ▸ haE⟩
            · rw [clutchInr_injective A₁ Y hb]; exact ⟨hb0, h1E⟩
          have ha₁ : A₁.curve.ν a₁ ∈ A₁.curve.ν '' E := by
            rcases hu with ⟨a, ha, haE⟩ | ⟨b, hb, _, h1E⟩
            · rw [clutchInl_injective A₁ Y ha]; exact haE
            · rw [((clutchInl_eq_clutchInr_iff A₁ Y).mp hb).1]; exact h1E
          exact ⟨Or.inr ⟨ha₁, hb₂.2⟩, hb₂.1⟩
    · rw [← clutchInr_ν, ← clutchInl_ν, clutchMapLeft_inr, clutchMapLeft_inl]
      constructor
      · intro h
        have h' := (clutchInl_eq_clutchInr_iff A₂ Y).mp h.symm
        rw [← hp1, hfib] at h'
        rcases h'.1 with ha₂ | ⟨ha₂E, h1E⟩
        · exact Or.inl ((clutchInl_eq_clutchInr_iff A₁ Y).mpr ⟨ha₂, h'.2⟩).symm
        · exact Or.inr ⟨(hmem_E' _).mpr (Or.inr ⟨b₁, rfl, h'.2, h1E⟩),
            (hmem_E' _).mpr (Or.inl ⟨a₂, rfl, ha₂E⟩)⟩
      · rintro (h | ⟨hu, hv⟩)
        · have h' := (clutchInl_eq_clutchInr_iff A₁ Y).mp h.symm
          exact ((clutchInl_eq_clutchInr_iff A₂ Y).mpr ⟨h'.1 ▸ hp1, h'.2⟩).symm
        · change _ ∈ (clutchCurve A₁ Y).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have hb₁ : Y.curve.ν b₁ = Y.mark ⟨0, by omega⟩ ∧ A₁.mark ⟨1, by omega⟩ ∈ A₁.curve.ν '' E := by
            rcases hu with ⟨a, ha, haE⟩ | ⟨b, hb, hb0, h1E⟩
            · have h' := (clutchInl_eq_clutchInr_iff A₁ Y).mp ha.symm; exact ⟨h'.2, h'.1 ▸ haE⟩
            · rw [clutchInr_injective A₁ Y hb]; exact ⟨hb0, h1E⟩
          have ha₂ : A₁.curve.ν a₂ ∈ A₁.curve.ν '' E := by
            rcases hv with ⟨a, ha, haE⟩ | ⟨b, hb, _, h1E⟩
            · rw [clutchInl_injective A₁ Y ha]; exact haE
            · rw [((clutchInl_eq_clutchInr_iff A₁ Y).mp hb).1]; exact h1E
          exact ((clutchInl_eq_clutchInr_iff A₂ Y).mpr
            ⟨((hfib _ _).mpr (Or.inr ⟨ha₂, hb₁.2⟩)).trans hp1, hb₁.1⟩).symm
    · rw [← clutchInr_ν, ← clutchInr_ν, clutchMapLeft_inr, clutchMapLeft_inr]
      constructor
      · intro h; exact Or.inl (congrArg (clutchInr A₁ Y) (clutchInr_injective A₂ Y h))
      · rintro (h | ⟨hu, hv⟩)
        · exact congrArg (clutchInr A₂ Y) (clutchInr_injective A₁ Y h)
        · change _ ∈ (clutchCurve A₁ Y).curve.ν '' E' at hu hv
          rw [hmem_E'] at hu hv
          have hb₁ : Y.curve.ν b₁ = Y.mark ⟨0, by omega⟩ := by
            rcases hu with ⟨a, ha, _⟩ | ⟨b, hb, hb0, _⟩
            · exact ((clutchInl_eq_clutchInr_iff A₁ Y).mp ha.symm).2
            · rw [clutchInr_injective A₁ Y hb]; exact hb0
          have hb₂ : Y.curve.ν b₂ = Y.mark ⟨0, by omega⟩ := by
            rcases hv with ⟨a, ha, _⟩ | ⟨b, hb, hb0, _⟩
            · exact ((clutchInl_eq_clutchInr_iff A₁ Y).mp ha.symm).2
            · rw [clutchInr_injective A₁ Y hb]; exact hb0
          rw [hb₁, hb₂]
  · rintro (a | b) hz
    · have ha : a ∈ Eᶜ := fun h => hz (show Sum.inl a ∈ E' from hE'_eq.symm ▸ ⟨a, h, rfl⟩)
      exact (contMDiffAt_sum_map_inl' (hf.contMDiffAt ((isOpen_cc_compl K).mem_nhds ha))).contMDiffWithinAt
    · exact (contMDiffAt_sum_map_inr' (contMDiff_id b)).contMDiffWithinAt
  · exact contMDiff_sum_elim_complex (contMDiff_inl_complex.comp hj) contMDiff_inr_complex
  · rintro (a | b)
    · exact ⟨fun h => by
        change Sum.inl (j a) ∈ E' at h; rw [hE'_eq] at h
        rcases h with ⟨a', ha', h'⟩; exact (hfj a).1 (Sum.inl.inj h' ▸ ha'),
        congrArg Sum.inl (hfj a).2⟩
    · exact ⟨fun h => by
        change Sum.inr b ∈ E' at h; rw [hE'_eq] at h
        rcases h with ⟨_, _, h'⟩; exact Sum.inl_ne_inr h', rfl⟩
  · rintro (a | b) hz
    · have ha : a ∈ Eᶜ := fun h => hz (show Sum.inl a ∈ E' from hE'_eq.symm ▸ ⟨a, h, rfl⟩)
      exact ⟨congrArg Sum.inl (hjf a ha).1, by
        change Quotient.mk _ (Sum.inl (f a)) = clutchMapLeft Y p hp1 (Quotient.mk _ (Sum.inl a))
        rw [← clutchInl_ν, (hjf a ha).2]; rfl⟩
    · exact ⟨rfl, by
        change Quotient.mk _ (Sum.inr b) = clutchMapLeft Y p hp1 (Quotient.mk _ (Sum.inr b))
        rw [← clutchInr_ν A₁ Y b, clutchMapLeft_inr, clutchInr_ν]⟩

theorem contraction_clutchLeft {A₁ A₂ : MarkedCurve 0 (2 + r_a)} (Y : MarkedCurve 0 (2 + r_b))
    {p : A₁.curve.C → A₂.curve.C} (hp : Contraction A₁ A₂ p) :
    Contraction (clutchCurve A₁ Y) (clutchCurve A₂ Y)
      (clutchMapLeft Y p (hp.marks ⟨1, by omega⟩)) := by
  induction hp with
  | iso e =>
    have heq : clutchMapLeft Y e.hom (e.hom_mark ⟨1, by omega⟩) =
        (clutchIso e (MarkedCurve.Iso.refl Y)).hom := by
      funext q; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep q
      · rw [← clutchInl_ν, clutchMapLeft_inl, clutchIso_hom_inl]
      · rw [← clutchInr_ν, clutchMapLeft_inr, clutchIso_hom_inr]; rfl
    rw [heq]; exact Contraction.iso (clutchIso e (MarkedCurve.Iso.refl Y))
  | @step A B D p q hp1 hp2 ih =>
    have h1 : (q ∘ p) (A.mark ⟨1, by omega⟩) = D.mark ⟨1, by omega⟩ := by
      simp [hp1.2.1, hp2.marks]
    have hcomp : clutchMapLeft Y (q ∘ p) h1 =
        clutchMapLeft Y q (hp2.marks ⟨1, by omega⟩) ∘
          clutchMapLeft Y p (hp1.2.1 ⟨1, by omega⟩) := by
      funext q'; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep q'
      · rw [← clutchInl_ν]; simp [clutchMapLeft_inl]
      · rw [← clutchInr_ν]; simp [clutchMapLeft_inr]
    rw [hcomp]
    exact Contraction.step (contractsOne_clutchLeft Y hp1) ih

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftLeft
end
