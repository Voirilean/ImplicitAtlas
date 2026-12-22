/-
FA01 · auxiliary API for `ImplicitAtlas.Specs.Full.FA.FlowIndex` (not needed by the target).
Only trivial unfolding / functoriality lemmas; the paper's claims recorded as `Prop`s in the
Specs file are left for later PROOF cards.
-/
import ImplicitAtlas.Specs.Full.FA.FlowIndex

noncomputable section
namespace ImplicitAtlas.Full.FA

/-! ### Facets -/

theorem IsFacet.refl {Z : SemiBase} {n : ℕ} (σ : Z.cell n) : IsFacet σ σ := by
  show ∃ (f : Fin (n + 1) → Fin (n + 1)) (hf : StrictMono f), σ = Z.face σ f hf
  exact ⟨id, strictMono_id, (Z.face_id σ).symm⟩

theorem IsFacet.trans {Z : SemiBase} {n k m : ℕ} {σ' : Z.cell k} {σ : Z.cell m} {σ'' : Z.cell n}
    (h1 : IsFacet σ' σ) (h2 : IsFacet σ'' σ') : IsFacet σ'' σ := by
  obtain ⟨g, hg, rfl⟩ := h1
  obtain ⟨f, hf, rfl⟩ := h2
  show ∃ (f' : Fin (n + 1) → Fin (m + 1)) (hf' : StrictMono f'), Z.face (Z.face σ g hg) f hf = Z.face σ f' hf'
  exact ⟨g ∘ f, hg.comp hf, Z.face_comp σ g hg f hf⟩

theorem IsPositiveCodimFacet.trans {Z : SemiBase} {n k m : ℕ} {σ' : Z.cell k} {σ : Z.cell m}
    {σ'' : Z.cell n} (h1 : IsPositiveCodimFacet σ' σ) (h2 : IsPositiveCodimFacet σ'' σ') :
    IsPositiveCodimFacet σ'' σ :=
  ⟨Nat.lt_trans h2.1 h1.1, IsFacet.trans h1.2 h2.2⟩

/-! ### The first clause of `precedes` is "facet of positive codimension" -/

theorem precedes_facet_clause {Z : SemiBase} {P : Generators Z} (s t : FlowTriple P) :
    (s.n < t.n ∧ ∃ (f : Fin (s.n+1) → Fin (t.n+1)) (hf : StrictMono f),
      s.σ = Z.face t.σ f hf) ↔ IsPositiveCodimFacet s.σ t.σ :=
  Iff.rfl

/-! ### Pullback of generators unfolds definitionally -/

theorem Generators.pullback_gen {Y Z : SemiBase} (f : SemiBase.Hom Y Z) (P : Generators Z)
    (y : Y.cell 0) : (Generators.pullback f P).gen y = P.gen (f.app y) := rfl

theorem Generators.pullback_grade {Y Z : SemiBase} (f : SemiBase.Hom Y Z) (P : Generators Z)
    (y : Y.cell 0) (x : P.gen (f.app y)) :
    (Generators.pullback f P).grade y x = P.grade (f.app y) x := rfl

theorem Generators.pullback_action {Y Z : SemiBase} (f : SemiBase.Hom Y Z) (P : Generators Z)
    (y : Y.cell 0) (x : P.gen (f.app y)) :
    (Generators.pullback f P).action y x = P.action (f.app y) x := rfl

/-! ### Base change preserves dimension and simplex -/

theorem FlowTriple.along_n {Y Z : SemiBase} (f : SemiBase.Hom Y Z) {P : Generators Z}
    (t : FlowTriple (Generators.pullback f P)) : (t.along f).n = t.n := rfl

theorem FlowTriple.along_σ {Y Z : SemiBase} (f : SemiBase.Hom Y Z) {P : Generators Z}
    (t : FlowTriple (Generators.pullback f P)) : (t.along f).σ = f.app t.σ := rfl

theorem FlowTriple.along_underlying {Y Z : SemiBase} (f : SemiBase.Hom Y Z) {P : Generators Z}
    (t : FlowTriple (Generators.pullback f P)) :
    (t.along f).underlying = ⟨t.n, f.app t.σ⟩ := rfl

/-- A facet of positive codimension stays one under a base change (the converse needs `f` injective
on cells, which a morphism of semisimplicial sets need not be). -/
theorem IsPositiveCodimFacet.along {Y Z : SemiBase} (f : SemiBase.Hom Y Z) {n m : ℕ}
    {σ' : Y.cell n} {σ : Y.cell m} (h : IsPositiveCodimFacet σ' σ) :
    IsPositiveCodimFacet (f.app σ') (f.app σ) := by
  obtain ⟨hlt, u, hu, rfl⟩ := h
  exact ⟨hlt, u, hu, f.comm σ u hu⟩

end ImplicitAtlas.Full.FA
end
