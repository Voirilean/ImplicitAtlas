import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat
import ImplicitAtlas.Specs.Full.FA.FlowFactorsFaceLift
import ImplicitAtlas.Specs.Full.FA.FModuleDef

/-!
# Products commute with interior face insertions (Pardon, Def. 7.1.4 (iii))

Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6), §7.1,
pp. 53–54, Definition 7.1.4(iii) and Definition 7.1.7 (the set `S_W(σ,p,q)` of decompositions is
itself an F-module poset).  For decompositions `α` of the left factor `A'` and `β` of the right
factor `B`, resp. `α` of `A` and `β` of `B'`, the product `concat` of (7.1.1) and the lift
`insertVertex` of an interior face (7.1.2) commute **on the nose**:

* `FlowFactors.concat_insertVertex_left`  (face in the left factor; breakpoint relations
  `e'.k = e.k`, `d'.k + 1 = d.k`);
* `FlowFactors.concat_insertVertex_right` (face in the right factor; `d'.k = d.k`,
  `e'.k = d.k + e.k`).

The triples occurring in the statements agree only propositionally (`ProdDatum.left_eq`, …,
`FaceDatum.omit_eq`), so the statements carry the corresponding `cast`s.  The proof compares the
numerical data of the two decompositions (`ext_data`: lengths, the values of the chain `j` and of
the breakpoints `a`, and the total generators of the labels), after computing these data for the
product and for the face lift through arbitrary casts (`concatC_*`, `insertC_*`).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA
namespace FlowFactors.ProdFaceAux

universe w w'
variable {Z : SemiBase.{w}} {P : Generators.{w', w} Z}

/-- Extensionality of decompositions through their numerical data: the two lengths, the values of
the chain `j` and of the breakpoints `a`, and the total generators of the labels. -/
theorem ext_data {t : FlowTriple P} (u v : FlowFactors t) (hm : u.m = v.m) (he : u.ell = v.ell)
    (hj : ∀ (i : Fin (u.ell + 1)) (i' : Fin (v.ell + 1)), i.val = i'.val →
      (u.j i).val = (v.j i').val)
    (ha : ∀ (i : Fin (u.m + 1)) (i' : Fin (v.m + 1)), i.val = i'.val →
      (u.a i).val = (v.a i').val)
    (hl : ∀ (i : Fin (u.m + 1)) (i' : Fin (v.m + 1)), i.val = i'.val →
      (⟨_, u.label i⟩ : P.total) = ⟨_, v.label i'⟩) : u = v := by
  cases u with | mk m ell j jm jf jl a am af al lab lf ll adm => ?_
  cases v with | mk m' ell' j' jm' jf' jl' a' am' af' al' lab' lf' ll' adm' => ?_
  dsimp only at hm he hj ha hl
  subst hm he
  have hjj : j = j' := funext fun i => Fin.ext (hj i i rfl)
  have haa : a = a' := funext fun i => Fin.ext (ha i i rfl)
  subst hjj haa
  have hll : lab = lab' := funext fun i => eq_of_heq (Sigma.mk.inj_iff.1 (hl i i rfl)).2
  subst hll
  rfl

section Casts
variable {s s' : FlowTriple P} (h : s = s') (x : FlowFactors s)

theorem cast_m : (cast (congrArg FlowFactors h) x).m = x.m := by subst h; rfl

theorem cast_ell : (cast (congrArg FlowFactors h) x).ell = x.ell := by subst h; rfl

theorem cast_j (i : Fin ((cast (congrArg FlowFactors h) x).ell + 1)) (i' : Fin (x.ell + 1))
    (hi : i.val = i'.val) : ((cast (congrArg FlowFactors h) x).j i).val = (x.j i').val := by
  subst h
  have : i = i' := Fin.ext hi
  subst this
  rfl

theorem cast_a (i : Fin ((cast (congrArg FlowFactors h) x).m + 1)) (i' : Fin (x.m + 1))
    (hi : i.val = i'.val) : ((cast (congrArg FlowFactors h) x).a i).val = (x.a i').val := by
  subst h
  have : i = i' := Fin.ext hi
  subst this
  rfl

theorem cast_label (i : Fin ((cast (congrArg FlowFactors h) x).m + 1)) (i' : Fin (x.m + 1))
    (hi : i.val = i'.val) :
    (⟨_, (cast (congrArg FlowFactors h) x).label i⟩ : P.total) = ⟨_, x.label i'⟩ := by
  subst h
  have : i = i' := Fin.ext hi
  subst this
  rfl

end Casts

section ConcatC
variable (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    {A B : FlowTriple P} (hA : t.left k q hl = A) (hB : t.right k q hr = B)
    (x : FlowFactors A) (y : FlowFactors B)

local notation "CC" => concat t k q hl hr (cast (congrArg FlowFactors hA.symm) x)
  (cast (congrArg FlowFactors hB.symm) y)

theorem concatC_m : (CC).m = x.m + y.m := by
  rw [(concat_size t k q hl hr _ _).1, cast_m hA.symm x, cast_m hB.symm y]

theorem concatC_ell : (CC).ell = x.ell + y.ell := by
  rw [(concat_size t k q hl hr _ _).2, cast_ell hA.symm x, cast_ell hB.symm y]

theorem concatC_j_left (i : Fin ((CC).ell + 1)) (i' : Fin (x.ell + 1)) (hi : i.val = i'.val) :
    ((CC).j i).val = (x.j i').val := by
  have e : i'.val < (cast (congrArg FlowFactors hA.symm) x).ell + 1 := by
    rw [cast_ell hA.symm x]; exact i'.isLt
  have h1 : ((CC).j i).val =
      ((cast (congrArg FlowFactors hA.symm) x).j ⟨i'.val, e⟩).val := by
    show (Join.chain t k q hl hr _ _ i).val = _
    rw [Join.chainL t k q hl hr _ _ i ⟨i'.val, e⟩ hi]
    rfl
  rw [h1]
  exact cast_j hA.symm x _ i' rfl

theorem concatC_j_right (i : Fin ((CC).ell + 1)) (i' : Fin (y.ell + 1))
    (hi : i.val = x.ell + i'.val) : ((CC).j i).val = k.val + (y.j i').val := by
  have e : i'.val < (cast (congrArg FlowFactors hB.symm) y).ell + 1 := by
    rw [cast_ell hB.symm y]; exact i'.isLt
  have hi' : i.val = (cast (congrArg FlowFactors hA.symm) x).ell + i'.val := by
    rw [cast_ell hA.symm x]; exact hi
  have h1 : ((CC).j i).val =
      k.val + ((cast (congrArg FlowFactors hB.symm) y).j ⟨i'.val, e⟩).val := by
    show (Join.chain t k q hl hr _ _ i).val = _
    rw [Join.chainR t k q hl hr _ _ i ⟨i'.val, e⟩ hi']
    rfl
  rw [h1, cast_j hB.symm y _ i' rfl]

theorem concatC_a_left (i : Fin ((CC).m + 1)) (i' : Fin (x.m + 1)) (hi : i.val = i'.val) :
    ((CC).a i).val = (x.a i').val := by
  have e : i'.val < (cast (congrArg FlowFactors hA.symm) x).m + 1 := by
    rw [cast_m hA.symm x]; exact i'.isLt
  have h1 : ((CC).a i).val =
      ((cast (congrArg FlowFactors hA.symm) x).a ⟨i'.val, e⟩).val := by
    show (Join.cuts t k q hl hr _ _ i).val = _
    rw [Join.cutsL t k q hl hr _ _ i ⟨i'.val, e⟩ hi]
    rfl
  rw [h1]
  exact cast_a hA.symm x _ i' rfl

theorem concatC_a_right (i : Fin ((CC).m + 1)) (i' : Fin (y.m + 1))
    (hi : i.val = x.m + i'.val) : ((CC).a i).val = x.ell + (y.a i').val := by
  have e : i'.val < (cast (congrArg FlowFactors hB.symm) y).m + 1 := by
    rw [cast_m hB.symm y]; exact i'.isLt
  have hi' : i.val = (cast (congrArg FlowFactors hA.symm) x).m + i'.val := by
    rw [cast_m hA.symm x]; exact hi
  have h1 : ((CC).a i).val =
      (cast (congrArg FlowFactors hA.symm) x).ell +
        ((cast (congrArg FlowFactors hB.symm) y).a ⟨i'.val, e⟩).val := by
    show (Join.cuts t k q hl hr _ _ i).val = _
    rw [Join.cutsR t k q hl hr _ _ i ⟨i'.val, e⟩ hi']
    rfl
  rw [h1, cast_a hB.symm y _ i' rfl, cast_ell hA.symm x]

theorem concatC_label_left (i : Fin ((CC).m + 1)) (i' : Fin (x.m + 1)) (hi : i.val = i'.val) :
    (⟨_, (CC).label i⟩ : P.total) = ⟨_, x.label i'⟩ := by
  have e : i'.val < (cast (congrArg FlowFactors hA.symm) x).m + 1 := by
    rw [cast_m hA.symm x]; exact i'.isLt
  have h1 : (⟨_, (CC).label i⟩ : P.total) =
      ⟨_, (cast (congrArg FlowFactors hA.symm) x).label ⟨i'.val, e⟩⟩ :=
    (Join.lab_total t k q hl hr _ _ i).trans (Join.tagsL t k q hl hr _ _ i ⟨i'.val, e⟩ hi)
  exact h1.trans (cast_label hA.symm x _ i' rfl)

theorem concatC_label_right (i : Fin ((CC).m + 1)) (i' : Fin (y.m + 1))
    (hi : i.val = x.m + i'.val) :
    (⟨_, (CC).label i⟩ : P.total) = ⟨_, y.label i'⟩ := by
  have e : i'.val < (cast (congrArg FlowFactors hB.symm) y).m + 1 := by
    rw [cast_m hB.symm y]; exact i'.isLt
  have hi' : i.val = (cast (congrArg FlowFactors hA.symm) x).m + i'.val := by
    rw [cast_m hA.symm x]; exact hi
  have h1 : (⟨_, (CC).label i⟩ : P.total) =
      ⟨_, (cast (congrArg FlowFactors hB.symm) y).label ⟨i'.val, e⟩⟩ :=
    (Join.lab_total t k q hl hr _ _ i).trans (Join.tagsR t k q hl hr _ _ i ⟨i'.val, e⟩ hi')
  exact h1.trans (cast_label hB.symm y _ i' rfl)

end ConcatC

section InsertC
variable (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    {X : FlowTriple P} (hX : t.omit k h0 hn = X) (x : FlowFactors X)

local notation "IV" => insertVertex t k h0 hn (cast (congrArg FlowFactors hX.symm) x)

theorem insertVertex_j_val (a : FlowFactors (t.omit k h0 hn)) (i : Fin (a.ell + 1)) :
    ((insertVertex t k h0 hn a).j i).val =
      if (a.j i).val < k.val then (a.j i).val else (a.j i).val + 1 := by
  have hlt : (a.j i).val < t.n := by
    have h := (a.j i).isLt
    have h' : (t.omit k h0 hn).n = t.n - 1 := rfl
    omega
  exact succAbove_val k ⟨(a.j i).val, hlt⟩

theorem insertC_m : (IV).m = x.m := by
  rw [(insertVertex_size t k h0 hn _).1, cast_m hX.symm x]

theorem insertC_ell : (IV).ell = x.ell := by
  rw [(insertVertex_size t k h0 hn _).2, cast_ell hX.symm x]

theorem insertC_j (i : Fin ((IV).ell + 1)) (i' : Fin (x.ell + 1)) (hi : i.val = i'.val) :
    (((IV).j i).val = (x.j i').val ∧ (x.j i').val < k.val) ∨
    (((IV).j i).val = (x.j i').val + 1 ∧ k.val ≤ (x.j i').val) := by
  rw [insertVertex_j_val t k h0 hn (cast (congrArg FlowFactors hX.symm) x) i,
    cast_j hX.symm x i i' hi]
  split_ifs with hlt
  · exact Or.inl ⟨rfl, hlt⟩
  · exact Or.inr ⟨rfl, not_lt.mp hlt⟩

theorem insertC_a (i : Fin ((IV).m + 1)) (i' : Fin (x.m + 1)) (hi : i.val = i'.val) :
    ((IV).a i).val = (x.a i').val :=
  cast_a hX.symm x i i' hi

theorem insertC_label (i : Fin ((IV).m + 1)) (i' : Fin (x.m + 1)) (hi : i.val = i'.val) :
    (⟨_, (IV).label i⟩ : P.total) = ⟨_, x.label i'⟩ :=
  (insertVertex_label t k h0 hn (cast (congrArg FlowFactors hX.symm) x) i).trans
    (cast_label hX.symm x i i' hi)

end InsertC

end FlowFactors.ProdFaceAux

open FlowFactors.ProdFaceAux

universe w w'
variable {Z : SemiBase.{w}} {P : Generators.{w', w} Z}

section LeftCore
variable {T A B A' T' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum A A') (d' : ProdDatum T' A' B) (e' : FaceDatum T T')
    (α : FlowFactors A') (β : FlowFactors B)

local notation "XL" => FlowFactors.insertVertex A e.k e.h0 e.hn
  (cast (congrArg FlowFactors e.omit_eq.symm) α)
local notation "LF" => FlowFactors.concat T d.k d.q d.hl d.hr
  (cast (congrArg FlowFactors d.left_eq.symm) XL) (cast (congrArg FlowFactors d.right_eq.symm) β)
local notation "CP" => FlowFactors.concat T' d'.k d'.q d'.hl d'.hr
  (cast (congrArg FlowFactors d'.left_eq.symm) α) (cast (congrArg FlowFactors d'.right_eq.symm) β)
local notation "RF" => FlowFactors.insertVertex T e'.k e'.h0 e'.hn
  (cast (congrArg FlowFactors e'.omit_eq.symm) CP)

theorem concat_insertVertex_left_core (h1 : e'.k.val = e.k.val) (h2 : d'.k.val + 1 = d.k.val) :
    (LF) = (RF) := by
  have hAn : d.k.val = A.n := congrArg FlowTriple.n d.left_eq
  have hek : e.k.val < d.k.val := by have := e.hn; omega
  have em1 := concatC_m T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β
  have em2 := insertC_m A e.k e.h0 e.hn e.omit_eq α
  have em3 := insertC_m T e'.k e'.h0 e'.hn e'.omit_eq (CP)
  have em4 := concatC_m T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β
  have el1 := concatC_ell T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β
  have el2 := insertC_ell A e.k e.h0 e.hn e.omit_eq α
  have el3 := insertC_ell T e'.k e'.h0 e'.hn e'.omit_eq (CP)
  have el4 := concatC_ell T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β
  refine ext_data _ _ ?_ ?_ ?_ ?_ ?_
  · omega
  · omega
  · intro i i' hi
    have hiL := i.isLt
    rcases le_or_lt i.val α.ell with hc | hc
    · obtain ⟨ia, hia⟩ : ∃ ia : Fin (α.ell + 1), ia.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ib, hib⟩ : ∃ ib : Fin ((XL).ell + 1), ib.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CP).ell + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_j_left T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β i ib (by omega)
      have f2 := insertC_j A e.k e.h0 e.hn e.omit_eq α ib ia (by omega)
      have f3 := insertC_j T e'.k e'.h0 e'.hn e'.omit_eq (CP) i' ic (by omega)
      have f4 := concatC_j_left T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic ia
        (by omega)
      omega
    · obtain ⟨iβ, hiβ⟩ : ∃ iβ : Fin (β.ell + 1), iβ.val = i.val - α.ell :=
        ⟨⟨i.val - α.ell, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CP).ell + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_j_right T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β i iβ (by omega)
      have f3 := insertC_j T e'.k e'.h0 e'.hn e'.omit_eq (CP) i' ic (by omega)
      have f4 := concatC_j_right T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic iβ
        (by omega)
      omega
  · intro i i' hi
    have hiL := i.isLt
    rcases le_or_lt i.val α.m with hc | hc
    · obtain ⟨ia, hia⟩ : ∃ ia : Fin (α.m + 1), ia.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ib, hib⟩ : ∃ ib : Fin ((XL).m + 1), ib.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CP).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_a_left T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β i ib (by omega)
      have f2 := insertC_a A e.k e.h0 e.hn e.omit_eq α ib ia (by omega)
      have f3 := insertC_a T e'.k e'.h0 e'.hn e'.omit_eq (CP) i' ic (by omega)
      have f4 := concatC_a_left T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic ia
        (by omega)
      omega
    · obtain ⟨iβ, hiβ⟩ : ∃ iβ : Fin (β.m + 1), iβ.val = i.val - α.m :=
        ⟨⟨i.val - α.m, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CP).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_a_right T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β i iβ (by omega)
      have f3 := insertC_a T e'.k e'.h0 e'.hn e'.omit_eq (CP) i' ic (by omega)
      have f4 := concatC_a_right T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic iβ
        (by omega)
      omega
  · intro i i' hi
    have hiL := i.isLt
    rcases le_or_lt i.val α.m with hc | hc
    · obtain ⟨ia, hia⟩ : ∃ ia : Fin (α.m + 1), ia.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ib, hib⟩ : ∃ ib : Fin ((XL).m + 1), ib.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CP).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      exact (concatC_label_left T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β i ib
          (by omega)).trans
        ((insertC_label A e.k e.h0 e.hn e.omit_eq α ib ia (by omega)).trans
        ((concatC_label_left T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic ia
          (by omega)).symm.trans
        (insertC_label T e'.k e'.h0 e'.hn e'.omit_eq (CP) i' ic (by omega)).symm))
    · obtain ⟨iβ, hiβ⟩ : ∃ iβ : Fin (β.m + 1), iβ.val = i.val - α.m :=
        ⟨⟨i.val - α.m, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CP).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      exact (concatC_label_right T d.k d.q d.hl d.hr d.left_eq d.right_eq (XL) β i iβ
          (by omega)).trans
        ((concatC_label_right T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic iβ
          (by omega)).symm.trans
        (insertC_label T e'.k e'.h0 e'.hn e'.omit_eq (CP) i' ic (by omega)).symm)

end LeftCore

section RightCore
variable {T A B B' T' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum B B') (d' : ProdDatum T' A B') (e' : FaceDatum T T')
    (α : FlowFactors A) (β : FlowFactors B')

local notation "YR" => FlowFactors.insertVertex B e.k e.h0 e.hn
  (cast (congrArg FlowFactors e.omit_eq.symm) β)
local notation "LR" => FlowFactors.concat T d.k d.q d.hl d.hr
  (cast (congrArg FlowFactors d.left_eq.symm) α) (cast (congrArg FlowFactors d.right_eq.symm) YR)
local notation "CR" => FlowFactors.concat T' d'.k d'.q d'.hl d'.hr
  (cast (congrArg FlowFactors d'.left_eq.symm) α) (cast (congrArg FlowFactors d'.right_eq.symm) β)
local notation "RR" => FlowFactors.insertVertex T e'.k e'.h0 e'.hn
  (cast (congrArg FlowFactors e'.omit_eq.symm) CR)

theorem concat_insertVertex_right_core (h1 : d'.k.val = d.k.val)
    (h2 : e'.k.val = d.k.val + e.k.val) : (LR) = (RR) := by
  have hAn : d.k.val = A.n := congrArg FlowTriple.n d.left_eq
  have hpos := e.h0
  have em1 := concatC_m T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR)
  have em2 := insertC_m B e.k e.h0 e.hn e.omit_eq β
  have em3 := insertC_m T e'.k e'.h0 e'.hn e'.omit_eq (CR)
  have em4 := concatC_m T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β
  have el1 := concatC_ell T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR)
  have el2 := insertC_ell B e.k e.h0 e.hn e.omit_eq β
  have el3 := insertC_ell T e'.k e'.h0 e'.hn e'.omit_eq (CR)
  have el4 := concatC_ell T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β
  refine ext_data _ _ ?_ ?_ ?_ ?_ ?_
  · omega
  · omega
  · intro i i' hi
    have hiL := i.isLt
    rcases le_or_lt i.val α.ell with hc | hc
    · obtain ⟨ia, hia⟩ : ∃ ia : Fin (α.ell + 1), ia.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CR).ell + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_j_left T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR) i ia (by omega)
      have f3 := insertC_j T e'.k e'.h0 e'.hn e'.omit_eq (CR) i' ic (by omega)
      have f4 := concatC_j_left T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic ia
        (by omega)
      have hlt := (α.j ia).isLt
      omega
    · obtain ⟨iβ, hiβ⟩ : ∃ iβ : Fin (β.ell + 1), iβ.val = i.val - α.ell :=
        ⟨⟨i.val - α.ell, by omega⟩, rfl⟩
      obtain ⟨iy, hiy⟩ : ∃ iy : Fin ((YR).ell + 1), iy.val = i.val - α.ell :=
        ⟨⟨i.val - α.ell, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CR).ell + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_j_right T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR) i iy (by omega)
      have f2 := insertC_j B e.k e.h0 e.hn e.omit_eq β iy iβ (by omega)
      have f3 := insertC_j T e'.k e'.h0 e'.hn e'.omit_eq (CR) i' ic (by omega)
      have f4 := concatC_j_right T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic iβ
        (by omega)
      omega
  · intro i i' hi
    have hiL := i.isLt
    rcases le_or_lt i.val α.m with hc | hc
    · obtain ⟨ia, hia⟩ : ∃ ia : Fin (α.m + 1), ia.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CR).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_a_left T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR) i ia (by omega)
      have f3 := insertC_a T e'.k e'.h0 e'.hn e'.omit_eq (CR) i' ic (by omega)
      have f4 := concatC_a_left T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic ia
        (by omega)
      omega
    · obtain ⟨iβ, hiβ⟩ : ∃ iβ : Fin (β.m + 1), iβ.val = i.val - α.m :=
        ⟨⟨i.val - α.m, by omega⟩, rfl⟩
      obtain ⟨iy, hiy⟩ : ∃ iy : Fin ((YR).m + 1), iy.val = i.val - α.m :=
        ⟨⟨i.val - α.m, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CR).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      have f1 := concatC_a_right T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR) i iy (by omega)
      have f2 := insertC_a B e.k e.h0 e.hn e.omit_eq β iy iβ (by omega)
      have f3 := insertC_a T e'.k e'.h0 e'.hn e'.omit_eq (CR) i' ic (by omega)
      have f4 := concatC_a_right T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic iβ
        (by omega)
      omega
  · intro i i' hi
    have hiL := i.isLt
    rcases le_or_lt i.val α.m with hc | hc
    · obtain ⟨ia, hia⟩ : ∃ ia : Fin (α.m + 1), ia.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CR).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      exact (concatC_label_left T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR) i ia
          (by omega)).trans
        ((concatC_label_left T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic ia
          (by omega)).symm.trans
        (insertC_label T e'.k e'.h0 e'.hn e'.omit_eq (CR) i' ic (by omega)).symm)
    · obtain ⟨iβ, hiβ⟩ : ∃ iβ : Fin (β.m + 1), iβ.val = i.val - α.m :=
        ⟨⟨i.val - α.m, by omega⟩, rfl⟩
      obtain ⟨iy, hiy⟩ : ∃ iy : Fin ((YR).m + 1), iy.val = i.val - α.m :=
        ⟨⟨i.val - α.m, by omega⟩, rfl⟩
      obtain ⟨ic, hic⟩ : ∃ ic : Fin ((CR).m + 1), ic.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
      exact (concatC_label_right T d.k d.q d.hl d.hr d.left_eq d.right_eq α (YR) i iy
          (by omega)).trans
        ((insertC_label B e.k e.h0 e.hn e.omit_eq β iy iβ (by omega)).trans
        ((concatC_label_right T' d'.k d'.q d'.hl d'.hr d'.left_eq d'.right_eq α β ic iβ
          (by omega)).symm.trans
        (insertC_label T e'.k e'.h0 e'.hn e'.omit_eq (CR) i' ic (by omega)).symm))

end RightCore

/-- Def. 7.1.4(iii), left factor: the product of decompositions commutes with the insertion of a
vertex in the left factor. -/
theorem FlowFactors.concat_insertVertex_left {Z : SemiBase.{w}} {P : Generators.{w', w} Z}
    {T A B A' T' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum A A') (d' : ProdDatum T' A' B) (e' : FaceDatum T T')
    (h1 : e'.k.val = e.k.val) (h2 : d'.k.val + 1 = d.k.val)
    (α : FlowFactors A') (β : FlowFactors B) :
    FlowFactors.concat T d.k d.q d.hl d.hr
      (cast (congrArg FlowFactors d.left_eq.symm)
        (FlowFactors.insertVertex A e.k e.h0 e.hn (cast (congrArg FlowFactors e.omit_eq.symm) α)))
      (cast (congrArg FlowFactors d.right_eq.symm) β) =
    FlowFactors.insertVertex T e'.k e'.h0 e'.hn
      (cast (congrArg FlowFactors e'.omit_eq.symm)
        (FlowFactors.concat T' d'.k d'.q d'.hl d'.hr
          (cast (congrArg FlowFactors d'.left_eq.symm) α)
          (cast (congrArg FlowFactors d'.right_eq.symm) β))) :=
  concat_insertVertex_left_core d e d' e' α β h1 h2

/-- Def. 7.1.4(iii), right factor: the product of decompositions commutes with the insertion of a
vertex in the right factor. -/
theorem FlowFactors.concat_insertVertex_right {Z : SemiBase.{w}} {P : Generators.{w', w} Z}
    {T A B B' T' : FlowTriple P}
    (d : ProdDatum T A B) (e : FaceDatum B B') (d' : ProdDatum T' A B') (e' : FaceDatum T T')
    (h1 : d'.k.val = d.k.val) (h2 : e'.k.val = d.k.val + e.k.val)
    (α : FlowFactors A) (β : FlowFactors B') :
    FlowFactors.concat T d.k d.q d.hl d.hr
      (cast (congrArg FlowFactors d.left_eq.symm) α)
      (cast (congrArg FlowFactors d.right_eq.symm)
        (FlowFactors.insertVertex B e.k e.h0 e.hn (cast (congrArg FlowFactors e.omit_eq.symm) β))) =
    FlowFactors.insertVertex T e'.k e'.h0 e'.hn
      (cast (congrArg FlowFactors e'.omit_eq.symm)
        (FlowFactors.concat T' d'.k d'.q d'.hl d'.hr
          (cast (congrArg FlowFactors d'.left_eq.symm) α)
          (cast (congrArg FlowFactors d'.right_eq.symm) β))) :=
  concat_insertVertex_right_core d e d' e' α β h1 h2

end ImplicitAtlas.Full.FA
end
