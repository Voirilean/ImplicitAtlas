import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Compose
import ImplicitAtlas.Specs.Full.FA.FlowCategory

/-!
Transport lemmas used to pull back an equivariant flow category diagram (Pardon Def. 7.2.1):
all of them say that the data of an F-module space, of its stratifications and of the group action
only depends on the triple up to equality, and that the product and inner face operations on the
choices (7.1.3)–(7.1.5) commute with pullback.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

open CategoryTheory MonoidalCategory FlowFactors

/-! ### Choices with the same underlying data -/

section Same

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-- Two choices (7.1.3)–(7.1.5), possibly for differently presented triples, carry the same
combinatorial data. -/
structure SameData {t t' : FlowTriple P} (u : FlowFactors t) (v : FlowFactors t') : Prop where
  m : u.m = v.m
  ell : u.ell = v.ell
  j : ∀ i i', i.val = i'.val → (u.j i).val = (v.j i').val
  a : ∀ i i', i.val = i'.val → (u.a i).val = (v.a i').val
  label : ∀ i i', i.val = i'.val → (⟨_, u.label i⟩ : P.total) = ⟨_, v.label i'⟩

theorem SameData.eq {t : FlowTriple P} {u v : FlowFactors t} (h : SameData u v) : u = v := by
  obtain ⟨hm, hell, hj, ha, hl⟩ := h
  obtain ⟨m, ell, j, _, _, _, a, _, _, _, label, _, _, _⟩ := u
  obtain ⟨m', ell', j', _, _, _, a', _, _, _, label', _, _, _⟩ := v
  change m = m' at hm
  change ell = ell' at hell
  subst hm hell
  have ej : j = j' := funext fun i => Fin.ext (hj i i rfl)
  subst ej
  have ea : a = a' := funext fun i => Fin.ext (ha i i rfl)
  subst ea
  have el : label = label' := funext fun i => eq_of_heq (Sigma.mk.inj_iff.1 (hl i i rfl)).2
  subst el
  rfl

theorem sameData_refl {t : FlowTriple P} (u : FlowFactors t) : SameData u u := by
  refine ⟨rfl, rfl, fun i i' h => ?_, fun i i' h => ?_, fun i i' h => ?_⟩ <;>
    (obtain rfl := Fin.ext h; rfl)

theorem sameData_cast {t t' : FlowTriple P} (h : t = t') (u : FlowFactors t) :
    SameData (cast (congrArg FlowFactors h) u) u := by
  subst h
  exact sameData_refl u

end Same

section Pull

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

theorem sameData_along_label {t : FlowTriple (Generators.pullback f P)} (u : FlowFactors t)
    (i : Fin (u.m + 1)) :
    (⟨_, (alongF f u).label i⟩ : P.total) =
      Generators.pullbackTotal f ⟨_, u.label i⟩ :=
  total_castVertexAt f t.σ _ _

theorem along_insertVertex (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n) (u : FlowFactors (t.omit k h0 hn))
    (v : FlowFactors ((t.along f).omit k h0 hn)) (huv : SameData (alongF f u) v) :
    alongF f (insertVertex t k h0 hn u) = insertVertex (t.along f) k h0 hn v := by
  apply SameData.eq
  have hm : u.m = v.m := huv.m
  have hell : u.ell = v.ell := huv.ell
  refine ⟨hm, hell, fun i i' h => ?_, fun i i' h => huv.a i i' h, fun i i' h => ?_⟩
  · show ((omitPos k h0 hn).emb (u.j i)).val = ((omitPos k h0 hn).emb (v.j i')).val
    have e : u.j i = v.j i' := Fin.ext (huv.j i i' h)
    exact congrArg (fun x => ((omitPos k h0 hn).emb x).val) e
  · refine (total_castVertexAt f t.σ _ _).trans ?_
    refine (congrArg (Generators.pullbackTotal f) (insertVertex_label t k h0 hn u i)).trans ?_
    refine (sameData_along_label f u i).symm.trans ?_
    exact (huv.label i i' h).trans (insertVertex_label (t.along f) k h0 hn v i').symm

theorem along_concat (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
      (Generators.pullback f P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
      (Generators.pullback f P).action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))
    (a' : FlowFactors ((t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)))
    (b' : FlowFactors ((t.along f).right k (castVertexAt f t.σ k q)
      (right_cond_along f t k q hr)))
    (ha : SameData (alongF f a) a') (hb : SameData (alongF f b) b') :
    alongF f (concat t k q hl hr a b) =
      concat (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
        (right_cond_along f t k q hr) a' b' := by
  obtain ⟨am, aell, aj, aa, al⟩ := ha
  obtain ⟨bm, bell, bj, ba, bl⟩ := hb
  change a.m = a'.m at am
  change a.ell = a'.ell at aell
  change b.m = b'.m at bm
  change b.ell = b'.ell at bell
  apply SameData.eq
  have cm : (concat t k q hl hr a b).m = a.m + b.m := rfl
  have cell : (concat t k q hl hr a b).ell = a.ell + b.ell := rfl
  refine ⟨?_, ?_, fun i i' h => ?_, fun i i' h => ?_, fun i i' h => ?_⟩
  · show a.m + b.m = a'.m + b'.m
    rw [am, bm]
  · show a.ell + b.ell = a'.ell + b'.ell
    rw [aell, bell]
  · change Fin (a.ell + b.ell + 1) at i
    change Fin (a'.ell + b'.ell + 1) at i'
    show (Join.chain t k q hl hr a b i).val = (Join.chain (t.along f) k _ _ _ a' b' i').val
    have hi := i.isLt
    have hi' := i'.isLt
    by_cases c : i.val ≤ a.ell
    · let j : Fin (a.ell + 1) := ⟨i.val, by omega⟩
      let j' : Fin (a'.ell + 1) := ⟨i'.val, by omega⟩
      rw [Join.chainL t k q hl hr a b i j rfl,
        Join.chainL (t.along f) k _ _ _ a' b' i' j' rfl]
      exact aj j j' h
    · let j : Fin (b.ell + 1) := ⟨i.val - a.ell, by omega⟩
      let j' : Fin (b'.ell + 1) := ⟨i'.val - a'.ell, by omega⟩
      rw [Join.chainR t k q hl hr a b i j (by simp only [j]; omega),
        Join.chainR (t.along f) k _ _ _ a' b' i' j' (by simp only [j']; omega)]
      have e := bj j j' (by simp only [j, j']; omega)
      exact congrArg (fun x => k.val + x) e
  · change Fin (a.m + b.m + 1) at i
    change Fin (a'.m + b'.m + 1) at i'
    show (Join.cuts t k q hl hr a b i).val = (Join.cuts (t.along f) k _ _ _ a' b' i').val
    have hi := i.isLt
    have hi' := i'.isLt
    by_cases c : i.val ≤ a.m
    · let j : Fin (a.m + 1) := ⟨i.val, by omega⟩
      let j' : Fin (a'.m + 1) := ⟨i'.val, by omega⟩
      rw [Join.cutsL t k q hl hr a b i j rfl,
        Join.cutsL (t.along f) k _ _ _ a' b' i' j' rfl]
      exact aa j j' h
    · let j : Fin (b.m + 1) := ⟨i.val - a.m, by omega⟩
      let j' : Fin (b'.m + 1) := ⟨i'.val - a'.m, by omega⟩
      rw [Join.cutsR t k q hl hr a b i j (by simp only [j]; omega),
        Join.cutsR (t.along f) k _ _ _ a' b' i' j' (by simp only [j']; omega)]
      have e := ba j j' (by simp only [j, j']; omega)
      show a.ell + (b.a j).val = a'.ell + (b'.a j').val
      rw [aell]
      exact congrArg (fun x => a'.ell + x) e
  · change Fin (a.m + b.m + 1) at i
    change Fin (a'.m + b'.m + 1) at i'
    refine (sameData_along_label f (concat t k q hl hr a b) i).trans ?_
    refine (congrArg (Generators.pullbackTotal f) (Join.lab_total t k q hl hr a b i)).trans ?_
    refine Eq.trans ?_ (Join.lab_total (t.along f) k _ _ _ a' b' i').symm
    have hi := i.isLt
    have hi' := i'.isLt
    by_cases c : i.val ≤ a.m
    · let j : Fin (a.m + 1) := ⟨i.val, by omega⟩
      let j' : Fin (a'.m + 1) := ⟨i'.val, by omega⟩
      rw [Join.tagsL t k q hl hr a b i j rfl,
        Join.tagsL (t.along f) k _ _ _ a' b' i' j' rfl]
      exact (sameData_along_label f a j).symm.trans (al j j' h)
    · let j : Fin (b.m + 1) := ⟨i.val - a.m, by omega⟩
      let j' : Fin (b'.m + 1) := ⟨i'.val - a'.m, by omega⟩
      rw [Join.tagsR t k q hl hr a b i j (by simp only [j]; omega),
        Join.tagsR (t.along f) k _ _ _ a' b' i' j' (by simp only [j']; omega)]
      exact (sameData_along_label f b j).symm.trans (bl j j' (by simp only [j, j']; omega))

end Pull

/-! ### Dependence on the triple only up to equality -/

section Action

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

theorem act_total (ρ : GeneratorAction Z P H) (g : H) {a b : P.total} (h : a = b) :
    (⟨a.1, ρ.act a.1 g a.2⟩ : P.total) = ⟨b.1, ρ.act b.1 g b.2⟩ := by
  subst h
  rfl

theorem triple_omit (ρ : GeneratorAction Z P H) (g : H) (T : FlowTriple P) (k : Fin (T.n + 1))
    (h0 : 0 < k.val) (hn : k.val < T.n) :
    (ρ.triple g T).omit k h0 hn = ρ.triple g (T.omit k h0 hn) := by
  apply FlowTriple.ext_total
  · rfl
  · exact ((ρ.triple g T).omit_p_total k h0 hn).trans
      (act_total ρ g (T.omit_p_total k h0 hn)).symm
  · exact ((ρ.triple g T).omit_q_total k h0 hn).trans
      (act_total ρ g (T.omit_q_total k h0 hn)).symm

theorem act_left_cond (ρ : GeneratorAction Z P H) (g : H) (T : FlowTriple P) (k : Fin (T.n + 1))
    (q : P.gen (Z.vertexAt T.σ k)) (hl : 0 < k.val ∨ P.action _ T.p < P.action _ q) :
    0 < k.val ∨ P.action _ (ρ.triple g T).p < P.action _ (ρ.act _ g q) := by
  rcases hl with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    show P.action _ (ρ.act _ g T.p) < _
    rw [ρ.action_act _ g T.p, ρ.action_act _ g q]
    linarith

theorem act_right_cond (ρ : GeneratorAction Z P H) (g : H) (T : FlowTriple P) (k : Fin (T.n + 1))
    (q : P.gen (Z.vertexAt T.σ k)) (hr : k.val < T.n ∨ P.action _ q < P.action _ T.q) :
    k.val < T.n ∨ P.action _ (ρ.act _ g q) < P.action _ (ρ.triple g T).q := by
  rcases hr with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    show _ < P.action _ (ρ.act _ g T.q)
    rw [ρ.action_act _ g T.q, ρ.action_act _ g q]
    linarith

theorem triple_left (ρ : GeneratorAction Z P H) (g : H) (T : FlowTriple P) (k : Fin (T.n + 1))
    (q : P.gen (Z.vertexAt T.σ k)) (hl : 0 < k.val ∨ P.action _ T.p < P.action _ q) :
    (ρ.triple g T).left k (ρ.act _ g q) (act_left_cond ρ g T k q hl) =
      ρ.triple g (T.left k q hl) := by
  apply FlowTriple.ext_total
  · rfl
  · exact ((ρ.triple g T).left_p_total k _ _).trans
      (act_total ρ g (T.left_p_total k q hl)).symm
  · exact ((ρ.triple g T).left_q_total k _ _).trans
      (act_total ρ g (T.left_q_total k q hl)).symm

theorem triple_right (ρ : GeneratorAction Z P H) (g : H) (T : FlowTriple P) (k : Fin (T.n + 1))
    (q : P.gen (Z.vertexAt T.σ k)) (hr : k.val < T.n ∨ P.action _ q < P.action _ T.q) :
    (ρ.triple g T).right k (ρ.act _ g q) (act_right_cond ρ g T k q hr) =
      ρ.triple g (T.right k q hr) := by
  apply FlowTriple.ext_total
  · rfl
  · exact ((ρ.triple g T).right_p_total k _ _).trans
      (act_total ρ g (T.right_p_total k q hr)).symm
  · exact ((ρ.triple g T).right_q_total k _ _).trans
      (act_total ρ g (T.right_q_total k q hr)).symm

end Action

section Congr

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable (E : EquivariantFlowCategoryDiagram Z P H)

theorem act_congr (g : H) {T T' : FlowTriple P} (h : T = T') (x : E.X.obj T) (x' : E.X.obj T')
    (hx : HEq x x') : HEq (E.act g T x) (E.act g T' x') := by
  subst h
  cases hx
  rfl

theorem level_congr {T T' : FlowTriple P} (h : T = T') (x : E.X.obj T) (x' : E.X.obj T')
    (hx : HEq x x') :
    HEq ((E.stratification T).level x) ((E.stratification T').level x') := by
  subst h
  cases hx
  rfl

theorem strataAct_congr (g : H) {T T' : FlowTriple P} (h : T = T') (s : E.X.Strata T)
    (s' : E.X.Strata T') (hs : HEq s s') : HEq (E.strataAct g s) (E.strataAct g s') := by
  subst h
  cases hs
  rfl

theorem strata_cast_le (W : FModule TopCat P) {T T' : FlowTriple P} (h : T = T')
    (a b : W.Strata T) (hab : a ≤ b) :
    cast (congrArg (fun T : FlowTriple P => W.Strata T) h) a ≤
      cast (congrArg (fun T : FlowTriple P => W.Strata T) h) b := by
  subst h
  exact hab

theorem level_cast_val {T T' : FlowTriple P} (h : T = T') (x : E.X.obj T) :
    SameData ((E.stratification T').level
        (eqToHom (congrArg E.X.obj h) x)).1 ((E.stratification T).level x).1 := by
  subst h
  exact sameData_refl _

theorem faceMap_heq {T X T' X' : FlowTriple P} (hT : T = T') (hX : X = X')
    (d : FaceDatum T X) (d' : FaceDatum T' X') (hk : d.k.val = d'.k.val) (x : E.X.obj X)
    (x' : E.X.obj X') (hx : HEq x x') :
    HEq (E.X.toFModuleData.faceMap d x) (E.X.toFModuleData.faceMap d' x') := by
  subst hT hX
  cases hx
  have e : d = d' := by
    obtain ⟨k, h0, hn, _⟩ := d
    obtain ⟨k', h0', hn', _⟩ := d'
    have : k = k' := Fin.ext hk
    subst this
    rfl
  subst e
  rfl

theorem prodMap_heq {T A B T' A' B' : FlowTriple P} (hT : T = T') (hA : A = A') (hB : B = B')
    (d : ProdDatum T A B) (d' : ProdDatum T' A' B') (x : E.X.obj A) (x' : E.X.obj A')
    (hx : HEq x x') (y : E.X.obj B) (y' : E.X.obj B') (hy : HEq y y') :
    HEq (E.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (E.X.obj A) (E.X.obj B)).symm (x, y)))
      (E.X.toFModuleData.prodMap d'
        ((TopCat.tensorHomeo (E.X.obj A') (E.X.obj B')).symm (x', y'))) := by
  subst hT hA hB
  cases hx
  cases hy
  rw [ProdDatum.eq_of d d']

end Congr

theorem tensorHom_eqToHom_apply {A B A' B' : TopCat.{0}} (h₁ : A = A') (h₂ : B = B') (x : A)
    (y : B) :
    (eqToHom h₁ ⊗ eqToHom h₂) ((TopCat.tensorHomeo A B).symm (x, y)) =
      (TopCat.tensorHomeo A' B').symm (eqToHom h₁ x, eqToHom h₂ y) := by
  subst h₁ h₂
  simp

end ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

end
