import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat
import ImplicitAtlas.Impl.Full.FA.FlowFactorsFaceLift.Order

/-! Pardon, Definitions 7.1.4 and 7.1.7: order preservation on decompositions. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

open Join

section Interval
variable {l r l' r' : ℕ}

/-- Identify the terminal index of the left interval with the initial index of the right. -/
private def glue (f : Fin (l+1) → Fin (l'+1)) (g : Fin (r+1) → Fin (r'+1)) :=
  paste (fun i => incl r' (f i)) (fun i => shift l' (g i))

variable {f : Fin (l+1) → Fin (l'+1)} {g : Fin (r+1) → Fin (r'+1)}

private theorem seam (hf : f (Fin.last l) = Fin.last l') (hg : g 0 = 0) :
    incl r' (f (Fin.last l)) = shift l' (g 0) := by
  rw [hf, hg]
  exact Fin.ext rfl

private theorem glue_incl (f : Fin (l+1) → Fin (l'+1)) (g : Fin (r+1) → Fin (r'+1))
    (i : Fin (l+1)) : glue f g (incl r i) = incl r' (f i) :=
  pasteL _ _ _ i rfl

private theorem glue_shift (hf : f (Fin.last l) = Fin.last l') (hg : g 0 = 0)
    (i : Fin (r+1)) : glue f g (shift l i) = shift l' (g i) :=
  pasteR _ _ (seam hf hg) _ i rfl

private theorem glue_strict (hf : f (Fin.last l) = Fin.last l') (hg : g 0 = 0)
    (sf : StrictMono f) (sg : StrictMono g) : StrictMono (glue f g) :=
  ordered _ _ (seam hf hg) (· < ·)
    (fun _ _ h => sf h)
    (fun _ _ h => Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp (sg h)) _)) lt_trans

private theorem sides (i : Fin (l+r+1)) :
    (∃ j : Fin (l+1), i = incl r j) ∨ (∃ j : Fin (r+1), i = shift l j) := by
  by_cases h : i.val ≤ l
  · exact .inl ⟨⟨i.val, by omega⟩, rfl⟩
  · exact .inr ⟨⟨i.val-l, by omega⟩, Fin.ext (by simp [shift]; omega)⟩

end Interval

/-- Glue the breakpoint subsequences contravariantly and the vertex subchains
covariantly. The two embeddings agree at the common endpoint in each case. -/
theorem concat_mono {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {t : FlowTriple P}
    {k : Fin (t.n + 1)} {q : P.gen (Z.vertexAt t.σ k)}
    {hl : 0 < k.val ∨ P.action _ t.p < P.action _ q}
    {hr : k.val < t.n ∨ P.action _ q < P.action _ t.q}
    {a a' : FlowFactors (t.left k q hl)} {b b' : FlowFactors (t.right k q hr)}
    (ha : a ≤ a') (hb : b ≤ b') :
    concat t k q hl hr a b ≤ concat t k q hl hr a' b' := by
  obtain ⟨c⟩ := (le_def _ _).mp ha
  obtain ⟨d⟩ := (le_def _ _).mp hb
  have hc : c.ιj (Fin.last a.ell) = Fin.last a'.ell :=
    a'.j_mono.injective ((c.j_comp _).trans (a.j_last.trans a'.j_last.symm))
  have hd : d.ιj 0 = 0 :=
    b'.j_mono.injective ((d.j_comp _).trans (b.j_first.trans b'.j_first.symm))
  apply (le_def _ _).mpr
  refine ⟨{
    ιa := glue c.ιa d.ιa
    ιa_mono := glue_strict c.ιa_last d.ιa_first c.ιa_mono d.ιa_mono
    ιa_first := ?_
    ιa_last := ?_
    ιj := glue c.ιj d.ιj
    ιj_mono := glue_strict hc hd c.ιj_mono d.ιj_mono
    j_comp := ?_
    a_comp := ?_
    label_comp := ?_
  }⟩
  · exact (glue_incl c.ιa d.ιa 0).trans (congrArg (incl b.m) c.ιa_first)
  · exact (glue_shift c.ιa_last d.ιa_first (Fin.last _)).trans
      (congrArg (shift a.m) d.ιa_last)
  · intro i
    change chain t k q hl hr a' b' (glue c.ιj d.ιj i) = chain t k q hl hr a b i
    rcases sides (l := a.ell) (r := b.ell) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [glue_incl, chainL t k q hl hr a' b' _ (c.ιj j) rfl,
        chainL t k q hl hr a b _ j rfl, c.j_comp]
    · rw [glue_shift hc hd, chainR t k q hl hr a' b' _ (d.ιj j) rfl,
        chainR t k q hl hr a b _ j rfl, d.j_comp]
  · intro i
    change cuts t k q hl hr a' b' i =
      glue c.ιj d.ιj (cuts t k q hl hr a b (glue c.ιa d.ιa i))
    rcases sides (l := a'.m) (r := b'.m) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [glue_incl, cutsL t k q hl hr a' b' _ j rfl,
        cutsL t k q hl hr a b _ (c.ιa j) rfl, glue_incl, c.a_comp]
    · rw [glue_shift c.ιa_last d.ιa_first, cutsR t k q hl hr a' b' _ j rfl,
        cutsR t k q hl hr a b _ (d.ιa j) rfl, glue_shift hc hd, d.a_comp]
  · intro i
    refine (lab_total t k q hl hr a' b' i).trans
      (Eq.trans ?_ (lab_total t k q hl hr a b (glue c.ιa d.ιa i)).symm)
    rcases sides (l := a'.m) (r := b'.m) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [glue_incl, tagsL t k q hl hr a' b' _ j rfl, tagsL t k q hl hr a b _ (c.ιa j) rfl]
      exact c.label_comp j
    · rw [glue_shift c.ιa_last d.ιa_first, tagsR t k q hl hr a' b' _ j rfl,
        tagsR t k q hl hr a b _ (d.ιa j) rfl]
      exact d.label_comp j

/-- The interior face lift is already known to reflect as well as preserve order. -/
theorem insertVertex_mono {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {t : FlowTriple P}
    {k : Fin (t.n + 1)} {h0 : 0 < k.val} {hn : k.val < t.n}
    {a a' : FlowFactors (t.omit k h0 hn)} (h : a ≤ a') :
    insertVertex t k h0 hn a ≤ insertVertex t k h0 hn a' :=
  (insertVertex_le_iff t k h0 hn a a').mpr h

end ImplicitAtlas.Full.FA.FlowFactors
end
