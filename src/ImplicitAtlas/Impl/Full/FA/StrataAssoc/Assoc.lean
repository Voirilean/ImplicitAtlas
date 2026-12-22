import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat

/-! Pardon, Definitions 7.1.4 and 7.1.7. The three rows of a choice,
with the common initial entry suppressed, determine the whole choice. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors
open Join
variable {Z : SemiBase} {P : Generators Z} {T A B : FlowTriple P}

private structure Rows (X : Type*) where
  dim : ℕ
  len : ℕ
  vertices : List ℕ
  cuts : List ℕ
  tags : List X

private def rows (u : FlowFactors T) : Rows P.total where
  dim := T.n
  len := u.ell
  vertices := List.ofFn (fun i : Fin u.ell => (u.j i.succ).val)
  cuts := List.ofFn (fun i : Fin u.m => (u.a i.succ).val)
  tags := List.ofFn (fun i : Fin u.m => (⟨_, u.label i.succ⟩ : P.total))

private theorem rows_injective : Function.Injective (rows (T := T)) := by
  intro u v h
  have hl := congrArg Rows.len h
  have hj := congrArg Rows.vertices h
  have ha := congrArg Rows.cuts h
  have hp := congrArg Rows.tags h
  have hm : u.m = v.m := by
    simpa only [rows, List.length_ofFn] using congrArg List.length ha
  rcases u with ⟨m, l, j, _, j0, _, a, _, a0, _, p, p0, _, _⟩
  rcases v with ⟨m', l', j', _, j0', _, a', _, a0', _, p', p0', _, _⟩
  change m = m' at hm
  change l = l' at hl
  subst m' l'
  simp only [rows, List.ofFn_inj] at hj ha hp
  have ej : j = j' := by
    funext i
    cases i using Fin.cases with
    | zero => exact j0.trans j0'.symm
    | succ k => exact Fin.ext (congrFun hj k)
  subst j'
  have ea : a = a' := by
    funext i
    cases i using Fin.cases with
    | zero => exact a0.trans a0'.symm
    | succ k => exact Fin.ext (congrFun ha k)
  subst a'
  have ep : p = p' := by
    funext i
    have e : (⟨_, p i⟩ : P.total) = ⟨_, p' i⟩ := by
      cases i using Fin.cases with
      | zero => exact p0.trans p0'.symm
      | succ k => exact congrFun hp k
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
  subst p'
  rfl

private def glue {X : Type*} (a b : Rows X) : Rows X where
  dim := a.dim + b.dim
  len := a.len + b.len
  vertices := a.vertices ++ b.vertices.map (a.dim + ·)
  cuts := a.cuts ++ b.cuts.map (a.len + ·)
  tags := a.tags ++ b.tags

private theorem glue_assoc {X : Type*} (a b c : Rows X) :
    glue (glue a b) c = glue a (glue b c) := by
  simp [glue, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

private def product (d : ProdDatum T A B) (a : FlowFactors A) (b : FlowFactors B) :
    FlowFactors T :=
  concat T d.k d.q d.hl d.hr (cast (congrArg FlowFactors d.left_eq.symm) a)
    (cast (congrArg FlowFactors d.right_eq.symm) b)

private theorem rows_product (d : ProdDatum T A B) (a : FlowFactors A) (b : FlowFactors B) :
    rows (product d a b) = glue (rows a) (rows b) := by
  rcases d with ⟨k,q,hl,hr,rfl,rfl⟩
  let c := concat T k q hl hr a b
  have hdim : T.n = k.val + (T.n - k.val) := by omega
  have hj : List.ofFn (fun i : Fin (a.ell+b.ell) => (c.j i.succ).val) =
      (rows a).vertices ++ (rows b).vertices.map (k.val + ·) := by
    unfold rows
    dsimp only
    rw [List.ofFn_add, List.map_ofFn]
    apply congrArg₂ List.append
    · apply congrArg List.ofFn
      funext i
      exact congrArg Fin.val (chainL T k q hl hr a b (i.castAdd _).succ i.succ rfl)
    · apply congrArg List.ofFn
      funext i
      exact congrArg Fin.val (chainR T k q hl hr a b (i.natAdd a.ell).succ i.succ rfl)
  have ha : List.ofFn (fun i : Fin (a.m+b.m) => (c.a i.succ).val) =
      (rows a).cuts ++ (rows b).cuts.map (a.ell + ·) := by
    unfold rows
    dsimp only
    rw [List.ofFn_add, List.map_ofFn]
    apply congrArg₂ List.append
    · apply congrArg List.ofFn
      funext i
      exact congrArg Fin.val (cutsL T k q hl hr a b (i.castAdd _).succ i.succ rfl)
    · apply congrArg List.ofFn
      funext i
      exact congrArg Fin.val (cutsR T k q hl hr a b (i.natAdd a.m).succ i.succ rfl)
  have hp : List.ofFn (fun i : Fin (a.m+b.m) => (⟨_, c.label i.succ⟩ : P.total)) =
      (rows a).tags ++ (rows b).tags := by
    rw [List.ofFn_add]
    apply congrArg₂ List.append
    · apply congrArg List.ofFn
      funext i
      exact (lab_total T k q hl hr a b _).trans
        (tagsL T k q hl hr a b (i.castAdd _).succ i.succ rfl)
    · apply congrArg List.ofFn
      funext i
      exact (lab_total T k q hl hr a b _).trans
        (tagsR T k q hl hr a b (i.natAdd a.m).succ i.succ rfl)
  exact congrArg₂ (fun dim vs => Rows.mk dim (a.ell+b.ell) vs
    (rows c).cuts (rows c).tags) hdim hj |>.trans
      (congrArg₂ (Rows.mk _ _ _) ha hp)

end ImplicitAtlas.Full.FA.FlowFactors
namespace ImplicitAtlas.Full.FA
universe w w'

/-- Associativity of (7.1.1) on the choices (7.1.3)–(7.1.5). -/
theorem FlowFactors.concat_assoc {Z : SemiBase.{w}} {P : Generators.{w', w} Z} {T T1 T2 A B D : FlowTriple P}
    (d1 : ProdDatum T1 A B) (d2 : ProdDatum T T1 D) (d3 : ProdDatum T2 B D)
    (d4 : ProdDatum T A T2) (α : FlowFactors A) (β : FlowFactors B) (δ : FlowFactors D) :
    FlowFactors.concat T d2.k d2.q d2.hl d2.hr
      (cast (congrArg FlowFactors d2.left_eq.symm)
        (FlowFactors.concat T1 d1.k d1.q d1.hl d1.hr
          (cast (congrArg FlowFactors d1.left_eq.symm) α)
          (cast (congrArg FlowFactors d1.right_eq.symm) β)))
      (cast (congrArg FlowFactors d2.right_eq.symm) δ) =
    FlowFactors.concat T d4.k d4.q d4.hl d4.hr
      (cast (congrArg FlowFactors d4.left_eq.symm) α)
      (cast (congrArg FlowFactors d4.right_eq.symm)
        (FlowFactors.concat T2 d3.k d3.q d3.hl d3.hr
          (cast (congrArg FlowFactors d3.left_eq.symm) β)
          (cast (congrArg FlowFactors d3.right_eq.symm) δ))) :=
  by
    apply FlowFactors.rows_injective
    change FlowFactors.rows (FlowFactors.product d2 (FlowFactors.product d1 α β) δ) =
      FlowFactors.rows (FlowFactors.product d4 α (FlowFactors.product d3 β δ))
    simp only [FlowFactors.rows_product, FlowFactors.glue_assoc]

end ImplicitAtlas.Full.FA
end
