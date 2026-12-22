import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowCategory
import ImplicitAtlas.Specs.Full.FA.PosetOfStrata

/-!
Factor positions `([i₀ … i_m], p', q')` of Pardon (7.2.1) and the tautological maps between them
induced by the inner faces (7.1.2) and the products (7.1.1), on the level of positions and of the
strata posets `S_X(σ,p,q)` of Definition 7.1.7.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-- A factor position of the triple `t = (σ,p,q)`: indices `i₀ < ⋯ < i_m` and generators
`p' ∈ P_{σ(i₀)}`, `q' ∈ P_{σ(i_m)}` such that `(σ|[i₀…i_m], p', q')` is an admissible triple. -/
structure CornerSlot (t : FlowTriple P) where
  /-- The increasing sequence `i₀ < ⋯ < i_m`. -/
  pos : FactorPos t.n
  /-- `p' ∈ P_{σ(i₀)}`, recorded in the total set of generators. -/
  p : P.total
  /-- `q' ∈ P_{σ(i_m)}`, recorded in the total set of generators. -/
  q : P.total
  hp : p.1 = Z.vertex (pos.face t.σ)
  hq : q.1 = Z.lastVertex (pos.face t.σ)
  allowed : 0 < pos.m ∨ P.action p.1 p.2 < P.action q.1 q.2

theorem factorPos_ext {n : ℕ} {a b : FactorPos n} (hm : a.m = b.m)
    (h : ∀ (k : Fin (a.m + 1)) (l : Fin (b.m + 1)), k.val = l.val → a.emb k = b.emb l) : a = b := by
  obtain ⟨m, e, se⟩ := a
  obtain ⟨m', e', se'⟩ := b
  change m = m' at hm
  subst hm
  have : e = e' := funext fun k => h k k rfl
  subst this
  rfl

namespace CornerSlot

variable {t : FlowTriple P}

/-- The triple `(σ|[i₀…i_m], p', q')` at a factor position. -/
def triple (x : CornerSlot t) : FlowTriple P :=
  FlowTriple.ofTotal (x.pos.face t.σ) x.p x.q x.hp x.hq x.allowed

theorem triple_p_total (x : CornerSlot t) :
    (⟨Z.vertex x.triple.σ, x.triple.p⟩ : P.total) = x.p :=
  (FlowFactors.total_cast x.hp x.p.2).trans (Sigma.eta x.p)

theorem triple_q_total (x : CornerSlot t) :
    (⟨Z.lastVertex x.triple.σ, x.triple.q⟩ : P.total) = x.q :=
  (FlowFactors.total_cast x.hq x.q.2).trans (Sigma.eta x.q)

theorem ext {x y : CornerSlot t} (h : x.pos = y.pos) (hp : x.p = y.p) (hq : x.q = y.q) :
    x = y := by
  obtain ⟨a, b, c, _, _, _⟩ := x
  obtain ⟨a', b', c', _, _, _⟩ := y
  change a = a' at h
  change b = b' at hp
  change c = c' at hq
  subst h hp hq
  rfl

/-- A position in the face `σ|[0…k̂…n]` is a position in `σ`. -/
def face (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (x : CornerSlot (t.omit k h0 hn)) : CornerSlot t where
  pos := ⟨x.pos.m, (omitPos k h0 hn).emb ∘ x.pos.emb, (omitPos k h0 hn).strict.comp x.pos.strict⟩
  p := x.p
  q := x.q
  hp := x.hp.trans (congrArg Z.vertex (Z.face_comp t.σ (omitPos k h0 hn).emb
    (omitPos k h0 hn).strict x.pos.emb x.pos.strict))
  hq := x.hq.trans (congrArg Z.lastVertex (Z.face_comp t.σ (omitPos k h0 hn).emb
    (omitPos k h0 hn).strict x.pos.emb x.pos.strict))
  allowed := x.allowed

/-- A position in the left face `σ|[0…k]` is a position in `σ`. -/
def left (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (x : CornerSlot (t.left k q hl)) :
    CornerSlot t where
  pos := ⟨x.pos.m, (leftPos k).emb ∘ x.pos.emb, (leftPos k).strict.comp x.pos.strict⟩
  p := x.p
  q := x.q
  hp := x.hp.trans (congrArg Z.vertex (Z.face_comp t.σ (leftPos k).emb
    (leftPos k).strict x.pos.emb x.pos.strict))
  hq := x.hq.trans (congrArg Z.lastVertex (Z.face_comp t.σ (leftPos k).emb
    (leftPos k).strict x.pos.emb x.pos.strict))
  allowed := x.allowed

/-- A position in the right face `σ|[k…n]` is a position in `σ`. -/
def right (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (x : CornerSlot (t.right k q hr)) :
    CornerSlot t where
  pos := ⟨x.pos.m, (rightPos k).emb ∘ x.pos.emb, (rightPos k).strict.comp x.pos.strict⟩
  p := x.p
  q := x.q
  hp := x.hp.trans (congrArg Z.vertex (Z.face_comp t.σ (rightPos k).emb
    (rightPos k).strict x.pos.emb x.pos.strict))
  hq := x.hq.trans (congrArg Z.lastVertex (Z.face_comp t.σ (rightPos k).emb
    (rightPos k).strict x.pos.emb x.pos.strict))
  allowed := x.allowed

theorem triple_face (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (x : CornerSlot (t.omit k h0 hn)) : (x.face t k h0 hn).triple = x.triple := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk x.pos.m) (Z.face_comp t.σ (omitPos k h0 hn).emb
      (omitPos k h0 hn).strict x.pos.emb x.pos.strict).symm
  · exact (triple_p_total _).trans (triple_p_total x).symm
  · exact (triple_q_total _).trans (triple_q_total x).symm

theorem triple_left (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (x : CornerSlot (t.left k q hl)) :
    (x.left t k q hl).triple = x.triple := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk x.pos.m) (Z.face_comp t.σ (leftPos k).emb
      (leftPos k).strict x.pos.emb x.pos.strict).symm
  · exact (triple_p_total _).trans (triple_p_total x).symm
  · exact (triple_q_total _).trans (triple_q_total x).symm

theorem triple_right (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (x : CornerSlot (t.right k q hr)) :
    (x.right t k q hr).triple = x.triple := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk x.pos.m) (Z.face_comp t.σ (rightPos k).emb
      (rightPos k).strict x.pos.emb x.pos.strict).symm
  · exact (triple_p_total _).trans (triple_p_total x).symm
  · exact (triple_q_total _).trans (triple_q_total x).symm

/-- The position in `σ` of a position in the domain of a face datum. -/
def ofFace {T X : FlowTriple P} (d : FaceDatum T X) (x : CornerSlot X) : CornerSlot T := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact x.face T k h0 hn

/-- The position in `σ` of a position in the left factor of a product datum. -/
def ofLeft {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot A) : CornerSlot T := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact x.left T k q hl

/-- The position in `σ` of a position in the right factor of a product datum. -/
def ofRight {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot B) : CornerSlot T := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact x.right T k q hr

theorem triple_ofFace {T X : FlowTriple P} (d : FaceDatum T X) (x : CornerSlot X) :
    (x.ofFace d).triple = x.triple := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact triple_face T k h0 hn x

theorem triple_ofLeft {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot A) :
    (x.ofLeft d).triple = x.triple := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact triple_left T k q hl x

theorem triple_ofRight {T A B : FlowTriple P} (d : ProdDatum T A B) (x : CornerSlot B) :
    (x.ofRight d).triple = x.triple := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact triple_right T k q hr x

end CornerSlot

namespace FlowFactors

/-- The position of the `i`-th factor of a decomposition (7.1.3)–(7.1.5). -/
def slot {t : FlowTriple P} (u : FlowFactors t) (i : Fin u.m) : CornerSlot t where
  pos := u.pos i
  p := ⟨_, u.label i.castSucc⟩
  q := ⟨_, u.label i.succ⟩
  hp := u.factor_hp i
  hq := u.factor_hq i
  allowed := u.factor_allowed i

theorem slot_triple {t : FlowTriple P} (u : FlowFactors t) (i : Fin u.m) :
    (u.slot i).triple = u.factor i := rfl

theorem slot_insertVertex (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (u : FlowFactors (t.omit k h0 hn)) (i : Fin u.m) :
    (insertVertex t k h0 hn u).slot i = (u.slot i).face t k h0 hn := by
  refine CornerSlot.ext rfl ?_ ?_
  · exact insertVertex_label t k h0 hn u i.castSucc
  · exact insertVertex_label t k h0 hn u i.succ

theorem slot_concat_left (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))
    (i : Fin (concat t k q hl hr a b).m) (j : Fin a.m) (h : i.val = j.val) :
    (concat t k q hl hr a b).slot i = (a.slot j).left t k q hl := by
  have e : i.succ.val = j.succ.val := by simp [h]
  have h0 : (concat t k q hl hr a b).a i.castSucc = Join.incl b.ell (a.a j.castSucc) :=
    Join.cutsL t k q hl hr a b i.castSucc j.castSucc h
  have h1 : (concat t k q hl hr a b).a i.succ = Join.incl b.ell (a.a j.succ) :=
    Join.cutsL t k q hl hr a b i.succ j.succ e
  refine CornerSlot.ext (factorPos_ext ?_ ?_) ?_ ?_
  · show ((concat t k q hl hr a b).a i.succ).val - ((concat t k q hl hr a b).a i.castSucc).val
      = (a.a j.succ).val - (a.a j.castSucc).val
    rw [h0, h1]
    rfl
  · intro x y hxy
    refine Join.chainL t k q hl hr a b _ _ ?_
    show ((concat t k q hl hr a b).a i.castSucc).val + x.val = (a.a j.castSucc).val + y.val
    rw [h0, hxy]
    rfl
  · exact (Join.lab_total t k q hl hr a b i.castSucc).trans
      (Join.tagsL t k q hl hr a b i.castSucc j.castSucc h)
  · exact (Join.lab_total t k q hl hr a b i.succ).trans
      (Join.tagsL t k q hl hr a b i.succ j.succ e)

theorem slot_concat_right (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))
    (i : Fin (concat t k q hl hr a b).m) (j : Fin b.m) (h : i.val = a.m + j.val) :
    (concat t k q hl hr a b).slot i = (b.slot j).right t k q hr := by
  have e : i.succ.val = a.m + j.succ.val := by simp [h, Nat.add_assoc]
  have h0 : (concat t k q hl hr a b).a i.castSucc = Join.shift a.ell (b.a j.castSucc) :=
    Join.cutsR t k q hl hr a b i.castSucc j.castSucc h
  have h1 : (concat t k q hl hr a b).a i.succ = Join.shift a.ell (b.a j.succ) :=
    Join.cutsR t k q hl hr a b i.succ j.succ e
  refine CornerSlot.ext (factorPos_ext ?_ ?_) ?_ ?_
  · show ((concat t k q hl hr a b).a i.succ).val - ((concat t k q hl hr a b).a i.castSucc).val
      = (b.a j.succ).val - (b.a j.castSucc).val
    rw [h0, h1]
    show a.ell + (b.a j.succ).val - (a.ell + (b.a j.castSucc).val) = _
    omega
  · intro x y hxy
    refine Join.chainR t k q hl hr a b _ _ ?_
    show ((concat t k q hl hr a b).a i.castSucc).val + x.val
      = a.ell + ((b.a j.castSucc).val + y.val)
    rw [h0, hxy]
    show a.ell + (b.a j.castSucc).val + y.val = _
    omega
  · exact (Join.lab_total t k q hl hr a b i.castSucc).trans
      (Join.tagsR t k q hl hr a b i.castSucc j.castSucc h)
  · exact (Join.lab_total t k q hl hr a b i.succ).trans
      (Join.tagsR t k q hl hr a b i.succ j.succ e)

end FlowFactors

/-! ### The induced maps of the strata posets -/

section Strata

variable (W : FModule TopCat.{0} P)

/-- The inner face map (7.1.2) on the strata posets, for a face datum. -/
def faceStratum {T X : FlowTriple P} (d : FaceDatum T X) (s : FModule.Strata W X) :
    FModule.Strata W T := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact FModule.Strata.innerFace W T k h0 hn s

/-- The product map (7.1.1) on the strata posets, for a product datum. -/
def prodStratum {T A B : FlowTriple P} (d : ProdDatum T A B) (a : FModule.Strata W A)
    (b : FModule.Strata W B) : FModule.Strata W T := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact FModule.Strata.product W T k q hl hr a b

theorem faceStratum_mono {T X : FlowTriple P} (d : FaceDatum T X) {s s' : FModule.Strata W X}
    (h : s ≤ s') : faceStratum W d s ≤ faceStratum W d s' := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact FlowFactors.insertVertex_mono h

theorem prodStratum_mono {T A B : FlowTriple P} (d : ProdDatum T A B)
    {a a' : FModule.Strata W A} {b b' : FModule.Strata W B} (ha : a ≤ a') (hb : b ≤ b') :
    prodStratum W d a b ≤ prodStratum W d a' b' := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact FlowFactors.concat_mono ha hb

/-- The position `x` occurs as a factor of some `u ∈ S_X(σ,p,q)` with `s ≼ u`
(the condition in (7.2.1)). -/
def CornerSlot.OccursAbove {t : FlowTriple P} (x : CornerSlot t) (s : FModule.Strata W t) : Prop :=
  ∃ u : FModule.Strata W t, s ≤ u ∧ ∃ i : Fin u.1.m, u.1.slot i = x

variable {W}

theorem CornerSlot.OccursAbove.anti {t : FlowTriple P} {x : CornerSlot t}
    {s s' : FModule.Strata W t} (h : s ≤ s') (hx : x.OccursAbove W s') : x.OccursAbove W s := by
  obtain ⟨u, hu, hi⟩ := hx
  exact ⟨u, le_trans h hu, hi⟩

theorem CornerSlot.OccursAbove.ofFace {T X : FlowTriple P} (d : FaceDatum T X) {x : CornerSlot X}
    {s : FModule.Strata W X} (hx : x.OccursAbove W s) :
    (x.ofFace d).OccursAbove W (faceStratum W d s) := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  obtain ⟨u, hu, i, rfl⟩ := hx
  exact ⟨FModule.Strata.innerFace W T k h0 hn u, FlowFactors.insertVertex_mono hu, i,
    FlowFactors.slot_insertVertex T k h0 hn u.1 i⟩

theorem CornerSlot.OccursAbove.ofLeft {T A B : FlowTriple P} (d : ProdDatum T A B)
    {x : CornerSlot A} {a : FModule.Strata W A} (b : FModule.Strata W B)
    (hx : x.OccursAbove W a) : (x.ofLeft d).OccursAbove W (prodStratum W d a b) := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  obtain ⟨u, hu, i, rfl⟩ := hx
  have hi : i.val < u.1.m + b.1.m := by have := i.isLt; omega
  exact ⟨FModule.Strata.product W T k q hl hr u b, FlowFactors.concat_mono hu le_rfl,
    ⟨i.val, hi⟩, FlowFactors.slot_concat_left T k q hl hr u.1 b.1 ⟨i.val, hi⟩ i rfl⟩

theorem CornerSlot.OccursAbove.ofRight {T A B : FlowTriple P} (d : ProdDatum T A B)
    {y : CornerSlot B} (a : FModule.Strata W A) {b : FModule.Strata W B}
    (hy : y.OccursAbove W b) : (y.ofRight d).OccursAbove W (prodStratum W d a b) := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  obtain ⟨u, hu, i, rfl⟩ := hy
  have hi : a.1.m + i.val < a.1.m + u.1.m := by have := i.isLt; omega
  exact ⟨FModule.Strata.product W T k q hl hr a u, FlowFactors.concat_mono le_rfl hu,
    ⟨a.1.m + i.val, hi⟩,
    FlowFactors.slot_concat_right T k q hl hr a.1 u.1 ⟨a.1.m + i.val, hi⟩ i rfl⟩

end Strata

end ImplicitAtlas.Full.FA
end
