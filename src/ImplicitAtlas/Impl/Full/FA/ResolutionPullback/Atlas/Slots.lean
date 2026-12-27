import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Main

/-!
Factor positions under pullback and translation (Pardon, arXiv:1309.2370v6, (7.2.1) and
Definition 7.2.4): the position maps used to pull back an implicit atlas along `f : Y• → Z•`,
the fact that a choice (7.1.3)–(7.1.5) is determined by its factor positions, and the
compatibility of positions with the face and product operations.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

open FlowFactors ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

section General

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

theorem factorPos_emb_of_eq {n : ℕ} {a b : FactorPos n} (h : a = b) (k : Fin (a.m + 1))
    (l : Fin (b.m + 1)) (hkl : k.val = l.val) : a.emb k = b.emb l := by
  subst h
  rw [Fin.ext hkl]

/-- A choice (7.1.3)–(7.1.5) is determined by `ℓ` and its factor positions. -/
theorem factors_eq_of_slot {t : FlowTriple P} (u v : FlowFactors t) (hm : u.m = v.m)
    (hell : u.ell = v.ell)
    (h : ∀ (i : Fin u.m) (i' : Fin v.m), i.val = i'.val → u.slot i = v.slot i') : u = v := by
  have hpos : ∀ (i : Fin u.m) (i' : Fin v.m), i.val = i'.val → u.pos i = v.pos i' :=
    fun i i' hi => congrArg CornerSlot.pos (h i i' hi)
  have hstep : ∀ (i : Fin u.m) (i' : Fin v.m), i.val = i'.val →
      (u.a i.succ).val - (u.a i.castSucc).val = (v.a i'.succ).val - (v.a i'.castSucc).val :=
    fun i i' hi => congrArg FactorPos.m (hpos i i' hi)
  have ha : ∀ (n : ℕ) (hn : n < u.m + 1) (hn' : n < v.m + 1),
      (u.a ⟨n, hn⟩).val = (v.a ⟨n, hn'⟩).val := by
    intro n
    induction n with
    | zero =>
        intro hn hn'
        have e1 : u.a ⟨0, hn⟩ = 0 := u.a_first
        have e2 : v.a ⟨0, hn'⟩ = 0 := v.a_first
        rw [e1, e2]
        rfl
    | succ n ih =>
        intro hn hn'
        have h1 : n < u.m := by omega
        have h2 : n < v.m := by omega
        have s := hstep ⟨n, h1⟩ ⟨n, h2⟩ rfl
        have m1 := Fin.le_def.1 (u.a_mono (Fin.castSucc_le_succ ⟨n, h1⟩))
        have m2 := Fin.le_def.1 (v.a_mono (Fin.castSucc_le_succ ⟨n, h2⟩))
        have b := ih (by omega) (by omega)
        change (u.a (Fin.succ ⟨n, h1⟩)).val = (v.a (Fin.succ ⟨n, h2⟩)).val
        change (u.a (Fin.castSucc ⟨n, h1⟩)).val = (v.a (Fin.castSucc ⟨n, h2⟩)).val at b
        omega
  have hj : ∀ (n : ℕ) (hn : n < u.m + 1) (x : ℕ) (hx : x < u.ell + 1) (hx' : x < v.ell + 1),
      x ≤ (u.a ⟨n, hn⟩).val → (u.j ⟨x, hx⟩).val = (v.j ⟨x, hx'⟩).val := by
    intro n
    induction n with
    | zero =>
        intro hn x hx hx' hle
        have e1 : u.a ⟨0, hn⟩ = 0 := u.a_first
        rw [e1] at hle
        obtain rfl : x = 0 := Nat.le_zero.1 hle
        have j1 : u.j ⟨0, hx⟩ = 0 := u.j_first
        have j2 : v.j ⟨0, hx'⟩ = 0 := v.j_first
        rw [j1, j2]
    | succ n ih =>
        intro hn x hx hx' hle
        by_cases c : x ≤ (u.a ⟨n, by omega⟩).val
        · exact ih (by omega) x hx hx' c
        have h1 : n < u.m := by omega
        have h2 : n < v.m := by omega
        have b : (u.a (Fin.castSucc ⟨n, h1⟩)).val = (v.a (Fin.castSucc ⟨n, h2⟩)).val :=
          ha n (by omega) (by omega)
        change x ≤ (u.a (Fin.succ ⟨n, h1⟩)).val at hle
        change ¬ x ≤ (u.a (Fin.castSucc ⟨n, h1⟩)).val at c
        have m1 := Fin.le_def.1 (u.a_mono (Fin.castSucc_le_succ ⟨n, h1⟩))
        have hk : x - (u.a (Fin.castSucc ⟨n, h1⟩)).val < (u.pos ⟨n, h1⟩).m + 1 := by
          show _ < (u.a (Fin.succ ⟨n, h1⟩)).val - (u.a (Fin.castSucc ⟨n, h1⟩)).val + 1
          omega
        have hk' : x - (u.a (Fin.castSucc ⟨n, h1⟩)).val < (v.pos ⟨n, h2⟩).m + 1 := by
          rw [← hpos ⟨n, h1⟩ ⟨n, h2⟩ rfl]
          exact hk
        have e := factorPos_emb_of_eq (hpos ⟨n, h1⟩ ⟨n, h2⟩ rfl) ⟨_, hk⟩ ⟨_, hk'⟩ rfl
        have e1 : (u.pos ⟨n, h1⟩).emb ⟨_, hk⟩ = u.j ⟨x, hx⟩ := by
          show u.j _ = u.j _
          exact congrArg u.j (Fin.ext (by
            show (u.a (Fin.castSucc ⟨n, h1⟩)).val + (x - (u.a (Fin.castSucc ⟨n, h1⟩)).val) = x
            omega))
        have e2 : (v.pos ⟨n, h2⟩).emb ⟨_, hk'⟩ = v.j ⟨x, hx'⟩ := by
          show v.j _ = v.j _
          exact congrArg v.j (Fin.ext (by
            show (v.a (Fin.castSucc ⟨n, h2⟩)).val + (x - (u.a (Fin.castSucc ⟨n, h1⟩)).val) = x
            omega))
        rw [e1, e2] at e
        exact congrArg Fin.val e
  have hlast : (u.a ⟨u.m, by omega⟩).val = u.ell := by
    have e : u.a ⟨u.m, by omega⟩ = Fin.last u.ell := u.a_last
    rw [e]
    rfl
  apply SameData.eq
  refine ⟨hm, hell, fun i i' hi => ?_, fun i i' hi => ?_, fun i i' hi => ?_⟩
  · obtain ⟨x, hx⟩ := i
    obtain ⟨x', hx'⟩ := i'
    change x = x' at hi
    subst hi
    exact hj u.m (by omega) x hx hx' (by rw [hlast]; omega)
  · obtain ⟨x, hx⟩ := i
    obtain ⟨x', hx'⟩ := i'
    change x = x' at hi
    subst hi
    exact ha x hx hx'
  · obtain ⟨x, hx⟩ := i
    obtain ⟨x', hx'⟩ := i'
    change x = x' at hi
    subst hi
    by_cases c : x < u.m
    · have c' : x < v.m := by omega
      exact congrArg CornerSlot.p (h ⟨x, c⟩ ⟨x, c'⟩ rfl)
    · have e1 : (⟨x, hx⟩ : Fin (u.m + 1)) = Fin.last u.m := Fin.ext (by
        show x = u.m
        omega)
      have e2 : (⟨x, hx'⟩ : Fin (v.m + 1)) = Fin.last v.m := Fin.ext (by
        show x = v.m
        omega)
      rw [e1, e2]
      exact u.label_last.trans v.label_last.symm

/-! ### Positions with the same data -/

/-- Two factor positions, possibly for differently presented triples, carry the same data. -/
def SlotSame {t t' : FlowTriple P} (x : CornerSlot t) (x' : CornerSlot t') : Prop :=
  x'.pos.m = x.pos.m ∧
    (∀ (k : Fin (x'.pos.m + 1)) (l : Fin (x.pos.m + 1)), k.val = l.val →
      (x'.pos.emb k).val = (x.pos.emb l).val) ∧
    x'.p = x.p ∧ x'.q = x.q

theorem SlotSame.refl {t : FlowTriple P} (x : CornerSlot t) : SlotSame x x :=
  ⟨rfl, fun k l h => by rw [Fin.ext h], rfl, rfl⟩

theorem SlotSame.symm {t t' : FlowTriple P} {x : CornerSlot t} {x' : CornerSlot t'}
    (h : SlotSame x x') : SlotSame x' x :=
  ⟨h.1.symm, fun k l hkl => (h.2.1 ⟨l.val, by have := l.isLt; have := h.1; omega⟩
    ⟨k.val, by have := k.isLt; have := h.1; omega⟩ hkl.symm).symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem SlotSame.trans {t t' t'' : FlowTriple P} {x : CornerSlot t} {x' : CornerSlot t'}
    {x'' : CornerSlot t''} (h : SlotSame x x') (h' : SlotSame x' x'') : SlotSame x x'' :=
  ⟨h'.1.trans h.1, fun k l hkl =>
    (h'.2.1 k ⟨l.val, by have := l.isLt; have := h.1; omega⟩ hkl).trans (h.2.1 _ l rfl),
    h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem SlotSame.eq {t : FlowTriple P} {x x' : CornerSlot t} (h : SlotSame x x') : x = x' :=
  CornerSlot.ext (factorPos_ext h.1.symm fun k l hkl => Fin.ext (h.2.1 l k hkl.symm).symm)
    h.2.2.1.symm h.2.2.2.symm

theorem SlotSame.heq {t t' : FlowTriple P} (ht : t = t') {x : CornerSlot t} {x' : CornerSlot t'}
    (h : SlotSame x x') : HEq x x' := by
  subst ht
  exact heq_of_eq h.eq

theorem sameData_slot {t t' : FlowTriple P} {u : FlowFactors t} {v : FlowFactors t'}
    (h : SameData u v) (i : Fin u.m) (i' : Fin v.m) (hi : i.val = i'.val) :
    SlotSame (u.slot i) (v.slot i') := by
  have h1 : (u.a i.castSucc).val = (v.a i'.castSucc).val := h.a _ _ hi
  have h2 : (u.a i.succ).val = (v.a i'.succ).val := h.a _ _ (by simp [hi])
  refine ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · show (v.a i'.succ).val - (v.a i'.castSucc).val = (u.a i.succ).val - (u.a i.castSucc).val
    omega
  · refine (h.j _ _ ?_).symm
    show (u.a i.castSucc).val + l.val = (v.a i'.castSucc).val + k.val
    omega
  · exact (h.label _ _ (by simp [hi])).symm
  · exact (h.label _ _ (by simp [hi])).symm

theorem sameData_symm {t t' : FlowTriple P} {u : FlowFactors t} {v : FlowFactors t'}
    (h : SameData u v) : SameData v u :=
  ⟨h.m.symm, h.ell.symm, fun i i' hi => (h.j i' i hi.symm).symm,
    fun i i' hi => (h.a i' i hi.symm).symm, fun i i' hi => (h.label i' i hi.symm).symm⟩

theorem sameData_of_heq_strata (W : FModule TopCat P) {T T' : FlowTriple P} (hT : T = T')
    (a : W.Strata T) (b : W.Strata T') (hab : HEq a b) : SameData a.1 b.1 := by
  subst hT
  obtain rfl := eq_of_heq hab
  exact sameData_refl _

/-! ### Positions under faces and products -/

theorem ofFace_m {T X : FlowTriple P} (d : FaceDatum T X) (x : CornerSlot X) :
    (x.ofFace d).pos.m = x.pos.m := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  rfl

theorem ofFace_p {T X : FlowTriple P} (d : FaceDatum T X) (x : CornerSlot X) :
    (x.ofFace d).p = x.p := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  rfl

theorem ofFace_q {T X : FlowTriple P} (d : FaceDatum T X) (x : CornerSlot X) :
    (x.ofFace d).q = x.q := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  rfl

theorem ofFace_emb {T X : FlowTriple P} (d : FaceDatum T X) (x : CornerSlot X)
    (i : Fin ((x.ofFace d).pos.m + 1)) (i' : Fin (x.pos.m + 1)) (hi : i.val = i'.val) :
    ((x.ofFace d).pos.emb i).val =
      if (x.pos.emb i').val < d.k.val then (x.pos.emb i').val else (x.pos.emb i').val + 1 := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  obtain rfl : i = i' := Fin.ext hi
  show (k.succAbove ⟨(x.pos.emb i).val, _⟩).val = _
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.1 h1) h2
  · exact absurd (Fin.lt_def.2 h2) h1
  · rfl

theorem ofLeft_m {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot A) :
    (x.ofLeft d).pos.m = x.pos.m := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem ofLeft_p {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot A) :
    (x.ofLeft d).p = x.p := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem ofLeft_q {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot A) :
    (x.ofLeft d).q = x.q := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem ofLeft_emb {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot A)
    (i : Fin ((x.ofLeft d).pos.m + 1)) (i' : Fin (x.pos.m + 1)) (hi : i.val = i'.val) :
    ((x.ofLeft d).pos.emb i).val = (x.pos.emb i').val := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  obtain rfl : i = i' := Fin.ext hi
  rfl

theorem ofRight_m {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot B) :
    (x.ofRight d).pos.m = x.pos.m := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem ofRight_p {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot B) :
    (x.ofRight d).p = x.p := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem ofRight_q {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot B) :
    (x.ofRight d).q = x.q := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem ofRight_emb {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot B)
    (i : Fin ((x.ofRight d).pos.m + 1)) (i' : Fin (x.pos.m + 1)) (hi : i.val = i'.val) :
    ((x.ofRight d).pos.emb i).val = d.k.val + (x.pos.emb i').val := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  obtain rfl : i = i' := Fin.ext hi
  rfl

/-! ### Translation of positions by an action on the generators -/

/-- `x'` is obtained from `x` by applying `act` to its two generators, keeping the indices. -/
def TransSlot (act : ∀ z : Z.cell 0, P.gen z → P.gen z) {t t' : FlowTriple P} (x : CornerSlot t)
    (x' : CornerSlot t') : Prop :=
  x'.pos.m = x.pos.m ∧
    (∀ (k : Fin (x'.pos.m + 1)) (l : Fin (x.pos.m + 1)), k.val = l.val →
      (x'.pos.emb k).val = (x.pos.emb l).val) ∧
    x'.p = ⟨x.p.1, act x.p.1 x.p.2⟩ ∧ x'.q = ⟨x.q.1, act x.q.1 x.q.2⟩

/-- The same relation for decompositions, factor by factor. -/
def TransStratum (act : ∀ z : Z.cell 0, P.gen z → P.gen z) {t t' : FlowTriple P}
    (u : FlowFactors t) (u' : FlowFactors t') : Prop :=
  u'.m = u.m ∧ u'.ell = u.ell ∧
    ∀ (i : Fin u.m) (j : Fin u'.m), i.val = j.val → TransSlot act (u.slot i) (u'.slot j)

variable {act : ∀ z : Z.cell 0, P.gen z → P.gen z}

theorem TransSlot.congr {t t' s s' : FlowTriple P} {x : CornerSlot t} {x' : CornerSlot t'}
    {y : CornerSlot s} {y' : CornerSlot s'} (h : TransSlot act x x') (hx : SlotSame x y)
    (hx' : SlotSame x' y') : TransSlot act y y' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ep : (⟨y.p.1, act y.p.1 y.p.2⟩ : P.total) = ⟨x.p.1, act x.p.1 x.p.2⟩ :=
    congrArg (fun w : P.total => (⟨w.1, act w.1 w.2⟩ : P.total)) hx.2.2.1
  have eq : (⟨y.q.1, act y.q.1 y.q.2⟩ : P.total) = ⟨x.q.1, act x.q.1 x.q.2⟩ :=
    congrArg (fun w : P.total => (⟨w.1, act w.1 w.2⟩ : P.total)) hx.2.2.2
  refine ⟨(hx'.1.trans h1).trans hx.1.symm, fun k l hkl => ?_,
    hx'.2.2.1.trans (h3.trans ep.symm), hx'.2.2.2.trans (h4.trans eq.symm)⟩
  have hk : k.val < x'.pos.m + 1 := by have := k.isLt; have := hx'.1; omega
  have hl : l.val < x.pos.m + 1 := by have := l.isLt; have := hx.1; omega
  exact (hx'.2.1 k ⟨k.val, hk⟩ rfl).trans
    ((h2 ⟨k.val, hk⟩ ⟨l.val, hl⟩ hkl).trans (hx.2.1 l ⟨l.val, hl⟩ rfl).symm)

theorem TransSlot.unique {t t' : FlowTriple P} {x : CornerSlot t} {y y' : CornerSlot t'}
    (h : TransSlot act x y) (h' : TransSlot act x y') : y = y' := by
  refine SlotSame.eq ⟨h'.1.trans h.1.symm, fun k l hkl => ?_, h'.2.2.1.trans h.2.2.1.symm,
    h'.2.2.2.trans h.2.2.2.symm⟩
  have hk : k.val < x.pos.m + 1 := by have := k.isLt; have := h'.1; omega
  exact (h'.2.1 k ⟨k.val, hk⟩ rfl).trans (h.2.1 l ⟨k.val, hk⟩ hkl.symm).symm

theorem TransStratum.unique {t t' : FlowTriple P} {u : FlowFactors t} {v v' : FlowFactors t'}
    (h : TransStratum act u v) (h' : TransStratum act u v') : v = v' := by
  refine factors_eq_of_slot v v' (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
    fun i i' hi => ?_
  have hu : i.val < u.m := by have := i.isLt; have := h.1; omega
  exact (h.2.2 ⟨i.val, hu⟩ i rfl).unique (h'.2.2 ⟨i.val, hu⟩ i' hi)

theorem TransStratum.congr {t t' s' : FlowTriple P} {u : FlowFactors t} {v : FlowFactors t'}
    {w : FlowFactors s'} (h : TransStratum act u v) (hw : SameData v w) :
    TransStratum act u w := by
  refine ⟨hw.m.symm.trans h.1, hw.ell.symm.trans h.2.1, fun i j hij => ?_⟩
  have hv : j.val < v.m := by have := j.isLt; have := hw.m; omega
  exact (h.2.2 i ⟨j.val, hv⟩ hij).congr (SlotSame.refl _) (sameData_slot hw ⟨j.val, hv⟩ j rfl)

theorem TransSlot.ofFace {T X T' X' : FlowTriple P} (d : FaceDatum T X) (d' : FaceDatum T' X')
    (hk : d'.k.val = d.k.val) {x : CornerSlot X} {x' : CornerSlot X'} (h : TransSlot act x x') :
    TransSlot act (x.ofFace d) (x'.ofFace d') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · rw [ofFace_m, ofFace_m, h1]
  · have hk1 : k.val < x'.pos.m + 1 := by have := k.isLt; have := ofFace_m d' x'; omega
    have hl1 : l.val < x.pos.m + 1 := by have := l.isLt; have := ofFace_m d x; omega
    rw [ofFace_emb d' x' k ⟨_, hk1⟩ rfl, ofFace_emb d x l ⟨_, hl1⟩ rfl,
      h2 ⟨_, hk1⟩ ⟨_, hl1⟩ hkl, hk]
  · rw [ofFace_p, ofFace_p, h3]
  · rw [ofFace_q, ofFace_q, h4]

theorem TransSlot.ofLeft {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B)
    (d' : ProdDatum T' A' B') {x : CornerSlot A} {x' : CornerSlot A'} (h : TransSlot act x x') :
    TransSlot act (x.ofLeft d) (x'.ofLeft d') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · rw [ofLeft_m, ofLeft_m, h1]
  · have hk1 : k.val < x'.pos.m + 1 := by have := k.isLt; have := ofLeft_m d' x'; omega
    have hl1 : l.val < x.pos.m + 1 := by have := l.isLt; have := ofLeft_m d x; omega
    rw [ofLeft_emb d' x' k ⟨_, hk1⟩ rfl, ofLeft_emb d x l ⟨_, hl1⟩ rfl,
      h2 ⟨_, hk1⟩ ⟨_, hl1⟩ hkl]
  · rw [ofLeft_p, ofLeft_p, h3]
  · rw [ofLeft_q, ofLeft_q, h4]

theorem TransSlot.ofRight {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B)
    (d' : ProdDatum T' A' B') (hk : d'.k.val = d.k.val) {x : CornerSlot B} {x' : CornerSlot B'}
    (h : TransSlot act x x') : TransSlot act (x.ofRight d) (x'.ofRight d') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · rw [ofRight_m, ofRight_m, h1]
  · have hk1 : k.val < x'.pos.m + 1 := by have := k.isLt; have := ofRight_m d' x'; omega
    have hl1 : l.val < x.pos.m + 1 := by have := l.isLt; have := ofRight_m d x; omega
    rw [ofRight_emb d' x' k ⟨_, hk1⟩ rfl, ofRight_emb d x l ⟨_, hl1⟩ rfl,
      h2 ⟨_, hk1⟩ ⟨_, hl1⟩ hkl, hk]
  · rw [ofRight_p, ofRight_p, h3]
  · rw [ofRight_q, ofRight_q, h4]

variable (W : FModule TopCat.{0} P)

theorem faceStratum_data {T X : FlowTriple P} (d : FaceDatum T X) (s : W.Strata X) :
    (faceStratum W d s).1.m = s.1.m ∧ (faceStratum W d s).1.ell = s.1.ell ∧
      ∀ (i : Fin (faceStratum W d s).1.m) (j : Fin s.1.m), i.val = j.val →
        (faceStratum W d s).1.slot i = (s.1.slot j).ofFace d := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  refine ⟨rfl, rfl, fun i j h => ?_⟩
  obtain rfl : i = j := Fin.ext h
  exact slot_insertVertex T k h0 hn s.1 i

theorem prodStratum_data {T A B : FlowTriple P} (d : ProdDatum T A B) (a : W.Strata A)
    (b : W.Strata B) :
    (prodStratum W d a b).1.m = a.1.m + b.1.m ∧
      (prodStratum W d a b).1.ell = a.1.ell + b.1.ell ∧
      (∀ (i : Fin (prodStratum W d a b).1.m) (j : Fin a.1.m), i.val = j.val →
        (prodStratum W d a b).1.slot i = (a.1.slot j).ofLeft d) ∧
      ∀ (i : Fin (prodStratum W d a b).1.m) (j : Fin b.1.m), i.val = a.1.m + j.val →
        (prodStratum W d a b).1.slot i = (b.1.slot j).ofRight d := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact ⟨rfl, rfl, fun i j h => slot_concat_left T k q hl hr a.1 b.1 i j h,
    fun i j h => slot_concat_right T k q hl hr a.1 b.1 i j h⟩

variable {W}

theorem TransStratum.face {T X T' X' : FlowTriple P} (d : FaceDatum T X) (d' : FaceDatum T' X')
    (hk : d'.k.val = d.k.val) {s : W.Strata X} {s' : W.Strata X'}
    (h : TransStratum act s.1 s'.1) :
    TransStratum act (faceStratum W d s).1 (faceStratum W d' s').1 := by
  obtain ⟨a1, a2, a3⟩ := faceStratum_data W d s
  obtain ⟨b1, b2, b3⟩ := faceStratum_data W d' s'
  refine ⟨(b1.trans h.1).trans a1.symm, (b2.trans h.2.1).trans a2.symm, fun i j hij => ?_⟩
  have hi : i.val < s.1.m := by have := i.isLt; omega
  have hj : j.val < s'.1.m := by have := j.isLt; omega
  rw [a3 i ⟨_, hi⟩ rfl, b3 j ⟨_, hj⟩ rfl]
  exact (h.2.2 ⟨_, hi⟩ ⟨_, hj⟩ hij).ofFace d d' hk

theorem TransStratum.prod {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B)
    (d' : ProdDatum T' A' B') (hk : d'.k.val = d.k.val) {a : W.Strata A} {b : W.Strata B}
    {a' : W.Strata A'} {b' : W.Strata B'} (ha : TransStratum act a.1 a'.1)
    (hb : TransStratum act b.1 b'.1) :
    TransStratum act (prodStratum W d a b).1 (prodStratum W d' a' b').1 := by
  obtain ⟨u1, u2, u3, u4⟩ := prodStratum_data W d a b
  obtain ⟨v1, v2, v3, v4⟩ := prodStratum_data W d' a' b'
  have am := ha.1
  have bm := hb.1
  refine ⟨by omega, ?_, fun i j hij => ?_⟩
  · have := ha.2.1
    have := hb.2.1
    omega
  by_cases c : i.val < a.1.m
  · have hj : j.val < a'.1.m := by omega
    rw [u3 i ⟨_, c⟩ rfl, v3 j ⟨_, hj⟩ rfl]
    exact (ha.2.2 ⟨_, c⟩ ⟨_, hj⟩ hij).ofLeft d d'
  · have hi : i.val - a.1.m < b.1.m := by have := i.isLt; omega
    have hj : j.val - a'.1.m < b'.1.m := by have := j.isLt; omega
    rw [u4 i ⟨_, hi⟩ (by simp only; omega), v4 j ⟨_, hj⟩ (by simp only; omega)]
    exact (hb.2.2 ⟨_, hi⟩ ⟨_, hj⟩ (by simp only; omega)).ofRight d d' hk

end General

/-! ### Positions under pullback -/

section Pull

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- The position over `Z` of a factor position over `Y`. -/
def toSlot {t : FlowTriple (Generators.pullback f P)} (x : CornerSlot t) :
    CornerSlot (t.along f) where
  pos := x.pos
  p := Generators.pullbackTotal f x.p
  q := Generators.pullbackTotal f x.q
  hp := (congrArg (fun z => f.app z) x.hp).trans
    ((f.vertexAt_comm (x.pos.face t.σ) 0).trans
      (congrArg Z.vertex (FactorPos.face_comm f x.pos t.σ)))
  hq := (congrArg (fun z => f.app z) x.hq).trans
    ((f.vertexAt_comm (x.pos.face t.σ) (Fin.last x.pos.m)).trans
      (congrArg Z.lastVertex (FactorPos.face_comm f x.pos t.σ)))
  allowed := x.allowed

theorem vertex_eq_of_hp {n : ℕ} (σ : Y.cell n) (pos : FactorPos n) (i : Fin (pos.m + 1))
    (z : Z.cell 0) (h : z = Z.vertexAt (pos.face (f.app σ)) i) :
    z = f.app (Y.vertexAt (pos.face σ) i) :=
  h.trans ((congrArg (fun w => Z.vertexAt w i) (FactorPos.face_comm f pos σ)).symm.trans
    (f.vertexAt_comm _ i).symm)

/-- The position over `Y` of a factor position over `Z` of the image triple. -/
def ofSlot {t : FlowTriple (Generators.pullback f P)} (y : CornerSlot (t.along f)) :
    CornerSlot t where
  pos := y.pos
  p := ⟨Y.vertex (y.pos.face t.σ),
    cast (congrArg P.gen (vertex_eq_of_hp f t.σ y.pos 0 y.p.1 y.hp)) y.p.2⟩
  q := ⟨Y.lastVertex (y.pos.face t.σ),
    cast (congrArg P.gen (vertex_eq_of_hp f t.σ y.pos (Fin.last _) y.q.1 y.hq))
      y.q.2⟩
  hp := rfl
  hq := rfl
  allowed := by
    rcases y.allowed with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have e1 := action_cast P (vertex_eq_of_hp f t.σ y.pos 0 y.p.1 y.hp) y.p.2
      have e2 := action_cast P (vertex_eq_of_hp f t.σ y.pos (Fin.last _) y.q.1 y.hq) y.q.2
      exact lt_of_eq_of_lt e1 (lt_of_lt_of_eq h e2.symm)

/-- Factor positions of `(σ,p,q)` over `Y` are those of the image triple (Definition 7.2.4). -/
def slotEquiv (t : FlowTriple (Generators.pullback f P)) :
    CornerSlot t ≃ CornerSlot (t.along f) where
  toFun := toSlot f
  invFun := ofSlot f
  left_inv x := by
    refine CornerSlot.ext rfl ?_ ?_
    · exact Sigma.ext x.hp.symm (cast_heq _ _)
    · exact Sigma.ext x.hq.symm (cast_heq _ _)
  right_inv y := by
    refine CornerSlot.ext rfl ?_ ?_
    · exact Sigma.ext (vertex_eq_of_hp f t.σ y.pos 0 y.p.1 y.hp).symm (cast_heq _ _)
    · exact Sigma.ext (vertex_eq_of_hp f t.σ y.pos (Fin.last _) y.q.1 y.hq).symm
        (cast_heq _ _)

theorem toSlot_triple {t : FlowTriple (Generators.pullback f P)} (x : CornerSlot t) :
    (toSlot f x).triple = x.triple.along f := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk x.pos.m) (FactorPos.face_comm f x.pos t.σ).symm
  · exact (CornerSlot.triple_p_total _).trans
      ((congrArg (Generators.pullbackTotal f) (CornerSlot.triple_p_total x)).symm.trans
        (FlowTriple.along_p_total f x.triple).symm)
  · exact (CornerSlot.triple_q_total _).trans
      ((congrArg (Generators.pullbackTotal f) (CornerSlot.triple_q_total x)).symm.trans
        (FlowTriple.along_q_total f x.triple).symm)

theorem isPullbackSlot_toSlot {t : FlowTriple (Generators.pullback f P)} (x : CornerSlot t) :
    IsPullbackSlot f x (toSlot f x) :=
  ⟨rfl, fun k l h => by
    obtain rfl : k = l := Fin.ext h
    rfl, rfl, rfl⟩

theorem eq_toSlot_of_isPullbackSlot {t : FlowTriple (Generators.pullback f P)}
    {x : CornerSlot t} {x' : CornerSlot (t.along f)} (h : IsPullbackSlot f x x') :
    x' = toSlot f x :=
  CornerSlot.ext (factorPos_ext h.1 fun k l hkl => Fin.ext (h.2.1 k l hkl)) h.2.2.1 h.2.2.2

theorem slot_alongF {t : FlowTriple (Generators.pullback f P)} (u : FlowFactors t)
    (i : Fin u.m) : (alongF f u).slot i = toSlot f (u.slot i) :=
  CornerSlot.ext rfl (total_castVertexAt f t.σ _ _) (total_castVertexAt f t.σ _ _)

/-- A decomposition of the image triple which is the pullback of `u` is `alongF f u`. -/
theorem eq_alongF_of_isPullbackStratum {t : FlowTriple (Generators.pullback f P)}
    (u : FlowFactors t) (u' : FlowFactors (t.along f)) (h : IsPullbackStratum f u u') :
    u' = alongF f u := by
  refine factors_eq_of_slot u' (alongF f u) h.1 h.2.1 fun i i' hi => ?_
  have hu : i'.val < u.m := i'.isLt
  rw [slot_alongF]
  exact eq_toSlot_of_isPullbackSlot f (h.2.2 i' i hi.symm)

theorem occursAbove_toSlot (W : FModule TopCat.{0} P) {t : FlowTriple (Generators.pullback f P)}
    (x : CornerSlot t) (s : (W.pullback f).Strata t) :
    x.OccursAbove (W.pullback f) s ↔ (toSlot f x).OccursAbove W (strataIso f W t s) := by
  constructor
  · rintro ⟨u, hu, i, rfl⟩
    exact ⟨strataIso f W t u, (strataIso f W t).monotone hu, i, slot_alongF f u.1 i⟩
  · rintro ⟨v, hv, i, hi⟩
    obtain ⟨u, rfl⟩ := (strataIso f W t).surjective v
    exact ⟨u, (strataIso f W t).le_iff_le.1 hv, i,
      (slotEquiv f t).injective ((slot_alongF f u.1 i).symm.trans hi)⟩

/-- A translation relation seen on the images over `Z` holds over `Y`. -/
theorem transSlot_reflect {actZ : ∀ z : Z.cell 0, P.gen z → P.gen z}
    {actY : ∀ y : Y.cell 0, (Generators.pullback f P).gen y → (Generators.pullback f P).gen y}
    (hact : ∀ y p, actY y p = actZ (f.app y) p) {t t' : FlowTriple (Generators.pullback f P)}
    (hn : t'.n = t.n) (hσ : HEq t'.σ t.σ) {x : CornerSlot t} {x' : CornerSlot t'}
    (h : TransSlot actZ (toSlot f x) (toSlot f x')) : TransSlot actY x x' := by
  obtain ⟨n, σ, p, q, al⟩ := t
  obtain ⟨n', σ', p', q', al'⟩ := t'
  change n' = n at hn
  subst hn
  change HEq σ' σ at hσ
  obtain rfl := eq_of_heq hσ
  obtain ⟨h1, h2, h3, h4⟩ := h
  have epos : x'.pos = x.pos := factorPos_ext h1 fun k l hkl => Fin.ext (h2 k l hkl)
  have key : ∀ (a b : (Generators.pullback f P).total), a.1 = b.1 →
      Generators.pullbackTotal f b = ⟨f.app a.1, actZ (f.app a.1) a.2⟩ →
      b = ⟨a.1, actY a.1 a.2⟩ := by
    rintro ⟨y, a⟩ ⟨y', b⟩ hy hb
    change y = y' at hy
    subst hy
    have e : b = actZ (f.app y) a := eq_of_heq (Sigma.mk.inj_iff.1 hb).2
    rw [e, hact]
  refine ⟨h1, h2, key _ _ ?_ h3, key _ _ ?_ h4⟩
  · exact x.hp.trans ((congrArg (fun w : FactorPos n' => Y.vertex (w.face σ')) epos).symm.trans
      x'.hp.symm)
  · exact x.hq.trans ((congrArg (fun w : FactorPos n' => Y.lastVertex (w.face σ')) epos).symm.trans
      x'.hq.symm)

end Pull

end ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

end
