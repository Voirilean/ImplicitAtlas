import ImplicitAtlas.Specs.Full.FA.FModuleCompose

/-! # Actual executions and the number of operations in (7.1.6) -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P} (W : FModule C P)

/-- A sequence from a decomposition to the top always exists. -/
theorem exists_evaluation (a : FlowFactors t) :
    ∃ p q f, W.Evaluation a p q f := by
  induction a using (measure (fun x : FlowFactors t => x.codim)).wf.induction with
  | h a ih =>
    by_cases hz : a.codim = 0
    · rw [(codim_eq_zero_iff a).mp hz]
      exact ⟨0, 0, _, .top⟩
    obtain ⟨b, c, hc⟩ := a.exists_elementary hz
    have dec := c.codim_elementary hc
    obtain ⟨p, q, f, tail⟩ := ih b (show b.codim < a.codim by omega)
    rcases hc with hp | hf
    · exact ⟨p + 1, q, _, .prod c hp tail⟩
    · exact ⟨p, q + 1, _, .face c hf tail⟩

/-- Any full execution, with arbitrary choices of elementary coarsenings,
has the indicated counts and yields the canonical morphism. -/
theorem evaluation_result {a : FlowFactors t} {p q : ℕ} {f : W.tensorFactors a ⟶ W.obj t}
    (e : W.Evaluation a p q f) :
    p + 1 = a.m ∧ q + a.ell = t.n ∧ f = W.compose a := by
  induction e with
  | top =>
    exact ⟨rfl, Nat.zero_add _, (W.compose_top t).symm⟩
  | prod c h _ ih =>
    obtain ⟨hp, hq, rfl⟩ := ih
    have hm := h.1
    have he := h.2
    exact ⟨by omega, by omega, W.elemStep_compose c (Or.inl h)⟩
  | face c h _ ih =>
    obtain ⟨hp, hq, rfl⟩ := ih
    have hm := h.1
    have he := h.2
    exact ⟨by omega, by omega, W.elemStep_compose c (Or.inr h)⟩

/-- Pardon (7.1.6), including both exact counts and order independence. -/
theorem evaluation_iff {a : FlowFactors t} {p q : ℕ} {f : W.tensorFactors a ⟶ W.obj t} :
    W.Evaluation a p q f ↔ p = a.m - 1 ∧ q = t.n - a.ell ∧ f = W.compose a := by
  constructor
  · intro e
    obtain ⟨hp, hq, hf⟩ := W.evaluation_result e
    exact ⟨by omega, by omega, hf⟩
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨p', q', f', e⟩ := W.exists_evaluation a
    obtain ⟨hp, hq, hf⟩ := W.evaluation_result e
    rw [← hp, ← hq, ← hf, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact e

/-- Every family of maps out of the tensor words respecting all elementary
steps is obtained from its value on the top word. -/
theorem compose_desc {Y : C} (f : ∀ a : FlowFactors t, W.tensorFactors a ⟶ Y)
    (op : ∀ {a b : FlowFactors t} (c : Coarsens a b) (h : c.IsProd ∨ c.IsFace),
      W.elemStep c h ≫ f b = f a) (g : W.obj t ⟶ Y)
    (ht : W.topEvaluation t ≫ g = f (top t)) (a : FlowFactors t) :
    W.compose a ≫ g = f a := by
  induction a using (measure (fun x : FlowFactors t => x.codim)).wf.induction with
  | h a ih =>
    by_cases hz : a.codim = 0
    · rw [(codim_eq_zero_iff a).mp hz, W.compose_top]
      exact ht
    obtain ⟨b, c, hc⟩ := a.exists_elementary hz
    have dec := c.codim_elementary hc
    rw [← W.elemStep_compose c hc, Category.assoc,
      ih b (show b.codim < a.codim by omega), op c hc]

end ImplicitAtlas.Full.FA.FModule
end
