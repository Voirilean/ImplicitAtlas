import VirtualFundamentalClass.Specs.RelativeOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackEndpointSimplex

open VFC
/-!
# The boundary chain of an interior relative cycle splits into the two ends

McDuff–Wehrheim (arXiv:1508.01560), (8.2.3), p. 143.  Let `b` be a chain of the track `T` such that
`∂ b` is a chain on the complement of `U = {0 < time < 1}`, i.e. on the two ends (`cycleOver`).
Every standard simplex is connected, so by `track_endpoint_simplex` each singular simplex of `T ∖ U`
has time identically `0` or identically `1`, hence factors through exactly one of the end
inclusions `j₀`, `j₁`.  Collecting the simplices of `∂ b` according to their end gives chains `z₀`, `z₁`
of the zero sets with `∂ b = j₁ z₁ - j₀ z₀` (the initial end carries the sign `-`).  Nothing is claimed
about `z₀`, `z₁` representing prescribed fundamental classes (later cards).
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen
namespace TrackBoundarySplit

/-- `onChains` is the linear map induced by composition of singular simplices. -/
def pushLin {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) (f : C(X, Y)) :
    (C(DeltaQ k, X) →₀ ℚ) →ₗ[ℚ] (C(DeltaQ k, Y) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (fun τ : C(DeltaQ k, X) => f.comp τ)

theorem onChains_eq_pushLin {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ)
    (f : C(X, Y)) (z : (CQ X).X k) : onChains k f z = pushLin k f z := rfl

theorem pushLin_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ)
    (f : C(X, Y)) (σ : C(DeltaQ k, X)) (a : ℚ) :
    pushLin k f (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
  change Finsupp.mapDomain _ (Finsupp.single σ a) = _
  exact Finsupp.mapDomain_single

end TrackBoundarySplit

open TrackBoundarySplit in
theorem track_boundary_split :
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
    ∀ (j₀ : C(↥(zeros (s+p)), ↥(track s P))) (j₁ : C(↥(zeros (s+q)), ↥(track s P))),
    (∀ x, (j₀ x).val = (0, x.val)) → (∀ x, (j₁ x).val = (1, x.val)) →
    ∀ b : (CQ ↥(track s P)).X (d+1),
      cycleOver {x : ↥(track s P) | x.val.1 ∈ Set.Ioo (0 : ℝ) 1} b →
      ∃ (z₀ : (CQ ↥(zeros (s+p))).X d) (z₁ : (CQ ↥(zeros (s+q))).X d),
        (CQ ↥(track s P)).d (d+1) d b = onChains d j₁ z₁ - onChains d j₀ z₀ := by
  classical
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor s d hd W p q hp hq c₀ c₁ hc₀ hc₁ P hP
    j₀ j₁ hj₀ hj₁ b hb
  obtain ⟨u, hu⟩ := hb d rfl
  let A : Set ↥(track s P) := {x | x.val.1 ∈ Set.Ioo (0 : ℝ) 1}
  let ι : C(↥(Aᶜ : Set ↥(track s P)), ↥(track s P)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hside : ∀ ρ : C(DeltaQ d, ↥(Aᶜ : Set ↥(track s P))),
      (∃ τ : C(DeltaQ d, ↥(zeros (s+p))), ι.comp ρ = j₀.comp τ) ∨
      (∃ τ : C(DeltaQ d, ↥(zeros (s+q))), ι.comp ρ = j₁.comp τ) := fun ρ =>
    track_endpoint_simplex oB oE hor s d hd W p q hp hq c₀ c₁ hc₀ hc₁ P hP j₀ j₁ hj₀ hj₁
      (ι.comp ρ) (fun v => (ρ v).property)
  let c0 : C(DeltaQ d, ↥(Aᶜ : Set ↥(track s P))) → ℚ → (C(DeltaQ d, ↥(zeros (s+p))) →₀ ℚ) :=
    fun ρ a =>
      if h : ∃ τ : C(DeltaQ d, ↥(zeros (s+p))), ι.comp ρ = j₀.comp τ then
        Finsupp.single h.choose (-a) else 0
  let c1 : C(DeltaQ d, ↥(Aᶜ : Set ↥(track s P))) → ℚ → (C(DeltaQ d, ↥(zeros (s+q))) →₀ ℚ) :=
    fun ρ a =>
      if h : ∃ τ : C(DeltaQ d, ↥(zeros (s+p))), ι.comp ρ = j₀.comp τ then 0 else
        if h' : ∃ τ : C(DeltaQ d, ↥(zeros (s+q))), ι.comp ρ = j₁.comp τ then
          Finsupp.single h'.choose a else 0
  have key : ∀ (ρ : C(DeltaQ d, ↥(Aᶜ : Set ↥(track s P)))) (a : ℚ),
      pushLin d ι (Finsupp.single ρ a) = pushLin d j₁ (c1 ρ a) - pushLin d j₀ (c0 ρ a) := by
    intro ρ a
    rw [pushLin_single]
    by_cases h : ∃ τ : C(DeltaQ d, ↥(zeros (s+p))), ι.comp ρ = j₀.comp τ
    · have e0 : c0 ρ a = Finsupp.single h.choose (-a) := dif_pos h
      have e1 : c1 ρ a = 0 := dif_pos h
      rw [e0, e1, map_zero, pushLin_single, Finsupp.single_neg, zero_sub, neg_neg,
        ← h.choose_spec]
    · have h' := (hside ρ).resolve_left h
      have e0 : c0 ρ a = 0 := dif_neg h
      have e1 : c1 ρ a = Finsupp.single h'.choose a := by
        change (if h : ∃ τ : C(DeltaQ d, ↥(zeros (s+p))), ι.comp ρ = j₀.comp τ then 0 else
          if h' : ∃ τ : C(DeltaQ d, ↥(zeros (s+q))), ι.comp ρ = j₁.comp τ then
            Finsupp.single h'.choose a else 0) = _
        rw [dif_neg h, dif_pos h']
      rw [e0, e1, map_zero, pushLin_single, sub_zero, ← h'.choose_spec]
  let u' : C(DeltaQ d, ↥(Aᶜ : Set ↥(track s P))) →₀ ℚ := u
  refine ⟨u'.sum c0, u'.sum c1, ?_⟩
  rw [hu, onChains_eq_pushLin, onChains_eq_pushLin, onChains_eq_pushLin, map_finsupp_sum,
    map_finsupp_sum, ← Finsupp.sum_sub]
  conv_lhs => rw [show u = (u'.sum Finsupp.single : _) from (Finsupp.sum_single u').symm]
  rw [map_finsupp_sum]
  exact Finsupp.sum_congr fun ρ _ => key ρ (u' ρ)

end XT3PertGen
end
