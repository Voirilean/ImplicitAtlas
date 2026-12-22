import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef

/-! Pardon §7.1, (7.1.2)–(7.1.6). Lift a factorization along an interior face. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z}
variable (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
variable (a : FlowFactors (t.omit k h0 hn))

theorem omit_vertexAt (x : Fin ((t.omit k h0 hn).n + 1)) :
    Z.vertexAt (t.omit k h0 hn).σ x = Z.vertexAt t.σ ((omitPos k h0 hn).emb x) :=
  Z.face_comp t.σ (omitPos k h0 hn).emb (omitPos k h0 hn).strict
    (fun _ : Fin 1 => x) (strictMono_fin_one _)

/-- Insert the vertex in the ambient simplex, keeping the selected subchain
and the breakpoints unchanged in their original order. -/
def insertVertex : FlowFactors t where
  m := a.m
  ell := a.ell
  j := (omitPos k h0 hn).emb ∘ a.j
  j_mono := (omitPos k h0 hn).strict.comp a.j_mono
  j_first := by
    rw [Function.comp_apply, a.j_first]
    exact (omitPos_first_eq k h0 hn).symm
  j_last := by
    rw [Function.comp_apply, a.j_last]
    exact (omitPos_last_eq k h0 hn).symm
  a := a.a
  a_mono := a.a_mono
  a_first := a.a_first
  a_last := a.a_last
  label i := cast (congrArg P.gen (omit_vertexAt t k h0 hn (a.j (a.a i)))) (a.label i)
  label_first :=
    (total_cast (omit_vertexAt t k h0 hn _) (a.label 0)).trans
      (a.label_first.trans (t.omit_p_total k h0 hn))
  label_last :=
    (total_cast (omit_vertexAt t k h0 hn _) (a.label (Fin.last a.m))).trans
      (a.label_last.trans (t.omit_q_total k h0 hn))
  admissible i := by
    dsimp only [Function.comp_apply]
    rw [action_cast P (omit_vertexAt t k h0 hn (a.j (a.a i.castSucc))),
      action_cast P (omit_vertexAt t k h0 hn (a.j (a.a i.succ)))]
    exact a.admissible i

theorem insertVertex_size :
    (insertVertex t k h0 hn a).m = a.m ∧ (insertVertex t k h0 hn a).ell = a.ell :=
  ⟨rfl, rfl⟩

theorem insertVertex_avoids (x : Fin (a.ell + 1)) :
    (insertVertex t k h0 hn a).j x ≠ k := by
  exact Fin.succAbove_ne k _

theorem insertVertex_label (i : Fin (a.m + 1)) :
    (⟨_, (insertVertex t k h0 hn a).label i⟩ : P.total) = ⟨_, a.label i⟩ :=
  total_cast (omit_vertexAt t k h0 hn (a.j (a.a i))) (a.label i)

/-- Restricting the lifted chain to any factor gives exactly the old triple,
including the case of coincident breakpoints. -/
theorem insertVertex_factor_eq (i : Fin a.m) :
    (insertVertex t k h0 hn a).factor i = a.factor i := by
  apply FlowTriple.ext_total
  · exact congrArg (fun σ : Z.cell (a.pos i).m => (⟨_, σ⟩ : Σ n, Z.cell n))
      (Z.face_comp t.σ (omitPos k h0 hn).emb (omitPos k h0 hn).strict
        (a.pos i).emb (a.pos i).strict).symm
  · exact ((insertVertex t k h0 hn a).factor_p_total i).trans
      ((insertVertex_label t k h0 hn a i.castSucc).trans (a.factor_p_total i).symm)
  · exact ((insertVertex t k h0 hn a).factor_q_total i).trans
      ((insertVertex_label t k h0 hn a i.succ).trans (a.factor_q_total i).symm)

theorem insertVertex_factor (i : Fin (insertVertex t k h0 hn a).m) :
    ∃ j : Fin a.m, i.val = j.val ∧ (insertVertex t k h0 hn a).factor i = a.factor j :=
  ⟨i, rfl, insertVertex_factor_eq t k h0 hn a i⟩

/-- Apply to non-initiality in Definition 7.1.6 or support in Definition 7.1.7. -/
theorem insertVertex_all (S : FlowTriple P → Prop) (h : ∀ i, S (a.factor i)) :
    ∀ i, S ((insertVertex t k h0 hn a).factor i) := by
  intro i
  rw [insertVertex_factor_eq]
  exact h i

end ImplicitAtlas.Full.FA.FlowFactors
end
