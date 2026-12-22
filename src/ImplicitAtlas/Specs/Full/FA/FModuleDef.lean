/-
FA02A · Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6),
Definition 7.1.4 (pp. 53–54): F-modules.

* `FlowTriple.left/right/omit`: the triples `(σ|[0…k],p,q)`, `(σ|[k…n],q,r)`, `(σ|[0…k̂…n],p,r)`
  indexing the domains of the product maps (7.1.1) and the face maps (7.1.2); they strictly
  precede `(σ,p,r)` (`left_precedes`, `right_precedes`, `omit_precedes`, the content of (7.1.3)).
* iterated restrictions `left_left`, …, `omit_right` (equalities of triples): proved in
  `Impl/Full/FA/FModuleDef/IteratedRestrictions.lean`.
* `FModule`: objects `W(σ,p,q)`, product maps `prod` (7.1.1), face maps `face` (7.1.2), and the
  three compatibility laws (associativity, commutation of two faces, commutation of a product with
  a face in either factor).  Independence of the order in (7.1.6) is *not* a field (FA02D).
* `FModule.Hom`, the category `FModule C P`, the zero module, pullback `f*W` with
  `(f*W)(σ,p,q) = W(f(σ),p,q)` and its functoriality on morphisms (`pullbackFunctor`).  The
  isomorphisms `pullback_id`, `pullback_comp` are proved in
  `Impl/Full/FA/FModuleDef/PullbackFunctoriality.lean`.

No `sorry`, no `axiom`.  See `notes/FA02A.tex`.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowIndex
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

universe v u

section Triples

variable {Z : SemiBase} {P : Generators Z}

/-- Extensionality for triples, through the underlying simplex and the total generators. -/
theorem FlowTriple.ext_total {s t : FlowTriple P}
    (hσ : (⟨s.n, s.σ⟩ : Σ n, Z.cell n) = ⟨t.n, t.σ⟩)
    (hp : (⟨_, s.p⟩ : P.total) = ⟨_, t.p⟩) (hq : (⟨_, s.q⟩ : P.total) = ⟨_, t.q⟩) : s = t := by
  cases s with | mk n σ p q a => ?_
  cases t with | mk n' σ' p' q' a' => ?_
  dsimp only at hσ hp hq
  obtain ⟨rfl, hσ'⟩ := Sigma.mk.inj_iff.1 hσ
  obtain rfl := eq_of_heq hσ'
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hp).2
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hq).2
  rfl

theorem succAbove_val {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    (k.succAbove i).val = if i.val < k.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  by_cases h : Fin.castSucc i < k
  · have h' : i.val < k.val := Fin.lt_def.1 h
    rw [if_pos h, if_pos h']; rfl
  · have h' : ¬ i.val < k.val := fun h' => h (Fin.lt_def.2 h')
    rw [if_neg h, if_neg h']; rfl

/-- The face `[0 … k]` of an `n`-simplex. -/
def leftPos {n : ℕ} (k : Fin (n + 1)) : FactorPos n where
  m := k.val
  emb i := ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩
  strict a b h := h

/-- The face `[k … n]` of an `n`-simplex. -/
def rightPos {n : ℕ} (k : Fin (n + 1)) : FactorPos n where
  m := n - k.val
  emb i := ⟨k.val + i.val, by have := i.isLt; have := k.isLt; omega⟩
  strict a b h := by
    have := Fin.lt_def.1 h
    show k.val + a.val < k.val + b.val
    omega

/-- The face `[0 … k̂ … n]` of an `n`-simplex omitting the interior vertex `k`. -/
def omitPos {n : ℕ} (k : Fin (n + 1)) (h0 : 0 < k.val) (hn : k.val < n) : FactorPos n where
  m := n - 1
  emb i := k.succAbove ⟨i.val, by have := i.isLt; omega⟩
  strict a b h := Fin.strictMono_succAbove k (Fin.mk_lt_mk.2 (Fin.lt_def.1 h))

theorem leftPos_first_eq {n : ℕ} (k : Fin (n + 1)) : (0 : Fin (n + 1)) = (leftPos k).first :=
  Fin.ext (by simp [leftPos, FactorPos.first])

theorem leftPos_last_eq {n : ℕ} (k : Fin (n + 1)) : k = (leftPos k).last := Fin.ext rfl

theorem rightPos_first_eq {n : ℕ} (k : Fin (n + 1)) : k = (rightPos k).first :=
  Fin.ext (by simp [rightPos, FactorPos.first])

theorem rightPos_last_eq {n : ℕ} (k : Fin (n + 1)) : Fin.last n = (rightPos k).last := by
  have := k.isLt
  exact Fin.ext (by simp [rightPos, FactorPos.last]; omega)

theorem omitPos_first_eq {n : ℕ} (k : Fin (n + 1)) (h0 : 0 < k.val) (hn : k.val < n) :
    (0 : Fin (n + 1)) = (omitPos k h0 hn).first := by
  apply Fin.ext
  simp only [omitPos, FactorPos.first]
  rw [succAbove_val]
  simp only [Fin.val_zero]
  split_ifs <;> omega

theorem omitPos_last_eq {n : ℕ} (k : Fin (n + 1)) (h0 : 0 < k.val) (hn : k.val < n) :
    Fin.last n = (omitPos k h0 hn).last := by
  apply Fin.ext
  have := k.isLt
  simp only [omitPos, FactorPos.last]
  rw [succAbove_val]
  simp only [Fin.val_last]
  split_ifs <;> omega

/-- The triple on the face of `t` at the position `pos`, with prescribed end generators (given in
the total set of generators, so that no cast occurs in statements). -/
def FlowTriple.sub (t : FlowTriple P) (pos : FactorPos t.n) (p q : P.total)
    (hp : p.1 = Z.vertexAt t.σ pos.first) (hq : q.1 = Z.vertexAt t.σ pos.last)
    (h : 0 < pos.m ∨ P.action p.1 p.2 < P.action q.1 q.2) : FlowTriple P :=
  FlowTriple.ofTotal (pos.face t.σ) p q
    (hp.trans (Z.vertex_face t.σ pos.emb pos.strict).symm)
    (hq.trans (Z.lastVertex_face t.σ pos.emb pos.strict).symm) h

theorem FlowTriple.sub_p_total (t : FlowTriple P) (pos : FactorPos t.n) (p q : P.total)
    (hp : p.1 = Z.vertexAt t.σ pos.first) (hq : q.1 = Z.vertexAt t.σ pos.last)
    (h : 0 < pos.m ∨ P.action p.1 p.2 < P.action q.1 q.2) :
    (⟨_, (t.sub pos p q hp hq h).p⟩ : P.total) = p := by
  unfold FlowTriple.sub FlowTriple.ofTotal
  exact (FlowFactors.total_cast (hp.trans (Z.vertex_face t.σ pos.emb pos.strict).symm) p.2).trans
    (Sigma.eta p)

theorem FlowTriple.sub_q_total (t : FlowTriple P) (pos : FactorPos t.n) (p q : P.total)
    (hp : p.1 = Z.vertexAt t.σ pos.first) (hq : q.1 = Z.vertexAt t.σ pos.last)
    (h : 0 < pos.m ∨ P.action p.1 p.2 < P.action q.1 q.2) :
    (⟨_, (t.sub pos p q hp hq h).q⟩ : P.total) = q := by
  unfold FlowTriple.sub FlowTriple.ofTotal
  exact (FlowFactors.total_cast (hq.trans (Z.lastVertex_face t.σ pos.emb pos.strict).symm)
    q.2).trans (Sigma.eta q)

/-- `(σ|[0…k], p, q)`. -/
def FlowTriple.left (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) : FlowTriple P :=
  t.sub (leftPos k) ⟨_, t.p⟩ ⟨_, q⟩
    (congrArg (Z.vertexAt t.σ) (leftPos_first_eq k))
    (congrArg (Z.vertexAt t.σ) (leftPos_last_eq k)) hl

/-- `(σ|[k…n], q, r)`. -/
def FlowTriple.right (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) : FlowTriple P :=
  t.sub (rightPos k) ⟨_, q⟩ ⟨_, t.q⟩
    (congrArg (Z.vertexAt t.σ) (rightPos_first_eq k))
    (congrArg (Z.vertexAt t.σ) (rightPos_last_eq k))
    (by
      rcases hr with h | h
      · left; show 0 < t.n - k.val; omega
      · exact Or.inr h)

/-- `(σ|[0…k̂…n], p, q)` for `0 < k < n`. -/
def FlowTriple.omit (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) :
    FlowTriple P :=
  t.sub (omitPos k h0 hn) ⟨_, t.p⟩ ⟨_, t.q⟩
    (congrArg (Z.vertexAt t.σ) (omitPos_first_eq k h0 hn))
    (congrArg (Z.vertexAt t.σ) (omitPos_last_eq k h0 hn))
    (Or.inl (by show 0 < t.n - 1; omega))

theorem FlowTriple.left_n (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) : (t.left k q hl).n = k.val := rfl

theorem FlowTriple.right_n (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) : (t.right k q hr).n = t.n - k.val := rfl

theorem FlowTriple.omit_n (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) : (t.omit k h0 hn).n = t.n - 1 := rfl

theorem face_sigma_of_full {n m : ℕ} (σ : Z.cell m) (f : Fin (n + 1) → Fin (m + 1))
    (hf : StrictMono f) (hnm : n = m) (hv : ∀ i, (f i).val = i.val) :
    (⟨n, Z.face σ f hf⟩ : Σ n, Z.cell n) = ⟨m, σ⟩ := by
  subst hnm
  have : f = id := funext fun i => Fin.ext (hv i)
  subst this
  rw [Z.face_id]

theorem FlowTriple.left_p_total (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) :
    (⟨_, (t.left k q hl).p⟩ : P.total) = ⟨_, t.p⟩ := FlowTriple.sub_p_total _ _ _ _ _ _ _

theorem FlowTriple.left_q_total (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) :
    (⟨_, (t.left k q hl).q⟩ : P.total) = ⟨_, q⟩ := FlowTriple.sub_q_total _ _ _ _ _ _ _

theorem FlowTriple.right_p_total (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    (⟨_, (t.right k q hr).p⟩ : P.total) = ⟨_, q⟩ := FlowTriple.sub_p_total _ _ _ _ _ _ _

theorem FlowTriple.right_q_total (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    (⟨_, (t.right k q hr).q⟩ : P.total) = ⟨_, t.q⟩ := FlowTriple.sub_q_total _ _ _ _ _ _ _

theorem FlowTriple.omit_p_total (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) : (⟨_, (t.omit k h0 hn).p⟩ : P.total) = ⟨_, t.p⟩ :=
  FlowTriple.sub_p_total _ _ _ _ _ _ _

theorem FlowTriple.omit_q_total (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) : (⟨_, (t.omit k h0 hn).q⟩ : P.total) = ⟨_, t.q⟩ :=
  FlowTriple.sub_q_total _ _ _ _ _ _ _

theorem total_action {a b : P.total} (h : a = b) : P.action a.1 a.2 = P.action b.1 b.2 := by
  subst h; rfl

/-- Pardon p. 53: the triple `(σ|[0…k], p, q)` strictly precedes `(σ, p, r)`.  If `k = n` this is
clause (ii) of Def. 7.1.3, using `a(q) < a(r)` from the right-hand validity condition. -/
theorem FlowTriple.left_precedes (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) : precedes (t.left k q hl) t := by
  by_cases hk : k.val < t.n
  · exact Or.inl ⟨hk, (leftPos k).emb, (leftPos k).strict, rfl⟩
  · have hkn : k.val = t.n := by have := k.isLt; omega
    have hq : P.action _ q < P.action _ t.q := hr.resolve_left hk
    refine Or.inr ⟨face_sigma_of_full t.σ (leftPos k).emb (leftPos k).strict hkn (fun i => rfl),
      ?_, ?_, Or.inr ?_⟩
    · exact le_of_eq (total_action (t.left_p_total k q hl)).symm
    · exact (le_of_eq (total_action (t.left_q_total k q hl))).trans hq.le
    · exact lt_of_eq_of_lt (total_action (t.left_q_total k q hl)) hq

/-- Pardon p. 53: the triple `(σ|[k…n], q, r)` strictly precedes `(σ, p, r)`.  If `k = 0` this is
clause (ii) of Def. 7.1.3, using `a(p) < a(q)` from the left-hand validity condition. -/
theorem FlowTriple.right_precedes (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) : precedes (t.right k q hr) t := by
  by_cases hk : 0 < k.val
  · have := k.isLt
    exact Or.inl ⟨by show t.n - k.val < t.n; omega, (rightPos k).emb, (rightPos k).strict, rfl⟩
  · have hk0 : k.val = 0 := by omega
    have hp : P.action _ t.p < P.action _ q := hl.resolve_left hk
    refine Or.inr ⟨face_sigma_of_full t.σ (rightPos k).emb (rightPos k).strict
      (by show t.n - k.val = t.n; omega) (fun i => by show k.val + i.val = i.val; omega),
      ?_, ?_, Or.inl ?_⟩
    · exact hp.le.trans (le_of_eq (total_action (t.right_p_total k q hr)).symm)
    · exact le_of_eq (total_action (t.right_q_total k q hr))
    · exact lt_of_lt_of_eq hp (total_action (t.right_p_total k q hr)).symm

/-- The triple `(σ|[0…k̂…n], p, q)` strictly precedes `(σ, p, q)`. -/
theorem FlowTriple.omit_precedes (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) : precedes (t.omit k h0 hn) t :=
  Or.inl ⟨by show t.n - 1 < t.n; omega, (omitPos k h0 hn).emb, (omitPos k h0 hn).strict, rfl⟩



end Triples

section FModuleSec

variable {Z : SemiBase} {P : Generators Z}

/-- A product decomposition `T = A ⊗ B`: the data (`k`, `q`) of one product map (7.1.1) with its two
domain triples `A = (σ|[0…k], p, q)`, `B = (σ|[k…n], q, r)`.  The equalities are proofs, so that
the coherence laws below can name the triples in any (propositionally equal) form. -/
structure ProdDatum (T A B : FlowTriple P) where
  k : Fin (T.n + 1)
  q : P.gen (Z.vertexAt T.σ k)
  hl : 0 < k.val ∨ P.action _ T.p < P.action _ q
  hr : k.val < T.n ∨ P.action _ q < P.action _ T.q
  left_eq : T.left k q hl = A
  right_eq : T.right k q hr = B

/-- A face decomposition: the data (`k`) of one face map (7.1.2) with its domain triple
`X = (σ|[0…k̂…n], p, q)`. -/
structure FaceDatum (T X : FlowTriple P) where
  k : Fin (T.n + 1)
  h0 : 0 < k.val
  hn : k.val < T.n
  omit_eq : T.omit k h0 hn = X

/-- The raw data of an F-module: the objects `W(σ,p,q)`, the product maps (7.1.1) and the face
maps (7.1.2). -/
structure FModuleData (C : Type u) [Category.{v} C] [MonoidalCategory C] (P : Generators Z) where
  obj : FlowTriple P → C
  prod : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
      obj (t.left k q hl) ⊗ obj (t.right k q hr) ⟶ obj t
  face : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
      obj (t.omit k h0 hn) ⟶ obj t

namespace FModuleData
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModuleData C P)

/-- The product map of a product decomposition, transported along the triple equalities. -/
def prodMap {T A B : FlowTriple P} (d : ProdDatum T A B) : W.obj A ⊗ W.obj B ⟶ W.obj T :=
  (eqToHom (congrArg W.obj d.left_eq.symm) ⊗ eqToHom (congrArg W.obj d.right_eq.symm)) ≫
    W.prod T d.k d.q d.hl d.hr

/-- The face map of a face decomposition, transported along the triple equality. -/
def faceMap {T X : FlowTriple P} (d : FaceDatum T X) : W.obj X ⟶ W.obj T :=
  eqToHom (congrArg W.obj d.omit_eq.symm) ≫ W.face T d.k d.h0 d.hn

end FModuleData

/-- **Definition 7.1.4** (F-module).  Product maps (7.1.1), face maps (7.1.2), and the three
compatibility laws (the commutation identities to which independence of the order in (7.1.6)
reduces): associativity of products, commutation of two faces, commutation of a product with a
face inside either factor.  The position constraints in the hypotheses record which vertex is
being removed (the data `k` of a decomposition fix the position). -/
structure FModule (C : Type u) [Category.{v} C] [MonoidalCategory C] (P : Generators Z)
    extends FModuleData C P where
  /-- (i) associativity of the product maps, for `0 ≤ k ≤ l ≤ n`. -/
  assoc : ∀ {T T1 T2 A B D : FlowTriple P} (d1 : ProdDatum T1 A B) (d2 : ProdDatum T T1 D)
      (d3 : ProdDatum T2 B D) (d4 : ProdDatum T A T2),
      (toFModuleData.prodMap d1 ▷ obj D) ≫ toFModuleData.prodMap d2 =
        (α_ (obj A) (obj B) (obj D)).hom ≫ (obj A ◁ toFModuleData.prodMap d3) ≫
          toFModuleData.prodMap d4
  /-- (ii) two face maps `0 < k < l < n` commute (after removing `k`, the vertex `l` is `l - 1`). -/
  face_face : ∀ {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
      (c : FaceDatum X V) (d : FaceDatum Y V),
      a.k.val < b.k.val → c.k.val = b.k.val - 1 → d.k.val = a.k.val →
      toFModuleData.faceMap c ≫ toFModuleData.faceMap a =
        toFModuleData.faceMap d ≫ toFModuleData.faceMap b
  /-- (iii-a) a product commutes with a face map inside the left factor. -/
  prod_face_left : ∀ {T A B A' T' : FlowTriple P} (d : ProdDatum T A B) (e : FaceDatum A A')
      (d' : ProdDatum T' A' B) (e' : FaceDatum T T'),
      e'.k.val = e.k.val → d'.k.val + 1 = d.k.val →
      (toFModuleData.faceMap e ▷ obj B) ≫ toFModuleData.prodMap d =
        toFModuleData.prodMap d' ≫ toFModuleData.faceMap e'
  /-- (iii-b) a product commutes with a face map inside the right factor. -/
  prod_face_right : ∀ {T A B B' T' : FlowTriple P} (d : ProdDatum T A B) (e : FaceDatum B B')
      (d' : ProdDatum T' A B') (e' : FaceDatum T T'),
      d'.k.val = d.k.val → e'.k.val = d.k.val + e.k.val →
      (obj A ◁ toFModuleData.faceMap e) ≫ toFModuleData.prodMap d =
        toFModuleData.prodMap d' ≫ toFModuleData.faceMap e'


namespace FModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of F-modules: a family of morphisms `W(σ,p,q) → W'(σ,p,q)` commuting with the
product maps (7.1.1) and the face maps (7.1.2). -/
@[ext]
structure Hom (W W' : FModule C P) where
  app : ∀ t : FlowTriple P, W.obj t ⟶ W'.obj t
  comm_prod : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
      (app (t.left k q hl) ⊗ app (t.right k q hr)) ≫ W'.prod t k q hl hr =
        W.prod t k q hl hr ≫ app t
  comm_face : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
      app (t.omit k h0 hn) ≫ W'.face t k h0 hn = W.face t k h0 hn ≫ app t

/-- The identity morphism of an F-module. -/
def Hom.id (W : FModule C P) : Hom W W where
  app t := 𝟙 _
  comm_prod t k q hl hr := by simp
  comm_face t k h0 hn := by simp

/-- Composition of morphisms of F-modules. -/
def Hom.comp {W W' W'' : FModule C P} (f : Hom W W') (g : Hom W' W'') : Hom W W'' where
  app t := f.app t ≫ g.app t
  comm_prod t k q hl hr := by
    rw [tensor_comp, Category.assoc, g.comm_prod, ← Category.assoc, f.comm_prod, Category.assoc]
  comm_face t k h0 hn := by
    rw [Category.assoc, g.comm_face, ← Category.assoc, f.comm_face, Category.assoc]

/-- The category of F-modules in `C`. -/
instance : Category (FModule C P) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (funext fun t => by simp [Hom.id, Hom.comp])
  comp_id f := Hom.ext (funext fun t => by simp [Hom.id, Hom.comp])
  assoc f g h := Hom.ext (funext fun t => by simp [Hom.comp])

@[simp] theorem id_app (W : FModule C P) (t : FlowTriple P) : (𝟙 W : W ⟶ W).app t = 𝟙 _ := rfl

@[simp] theorem comp_app {W W' W'' : FModule C P} (f : W ⟶ W') (g : W' ⟶ W'') (t : FlowTriple P) :
    (f ≫ g).app t = f.app t ≫ g.app t := rfl

@[ext] theorem hom_ext {W W' : FModule C P} {f g : W ⟶ W'} (h : ∀ t, f.app t = g.app t) : f = g :=
  Hom.ext (funext h)

end FModule

section Zero
open Limits

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasInitial C] [AbsorbingInitial C]

def isInitial_tensor_left {I : C} (hI : IsInitial I) (Y : C) : IsInitial (I ⊗ Y) :=
  IsInitial.ofIso (Classical.choice (AbsorbingInitial.initial_tensor Y))
    (tensorIso (hI.uniqueUpToIso initialIsInitial).symm (Iso.refl Y))

/-- The zero F-module: every `W(σ,p,q)` is the initial object, the structure maps are determined by
the universal property.  This shows that Definition 7.1.4 is satisfiable for any monoidal category
with an absorbing initial object. -/
def FModule.zero : FModule C P where
  obj _ := ⊥_ C
  prod _ _ _ _ _ := (Classical.choice (AbsorbingInitial.initial_tensor (⊥_ C))).to (⊥_ C)
  face _ _ _ _ := 𝟙 (⊥_ C)
  assoc _ _ _ _ :=
    (isInitial_tensor_left C (Classical.choice (AbsorbingInitial.initial_tensor (⊥_ C)))
      (⊥_ C)).hom_ext _ _
  face_face _ _ _ _ _ _ _ := initialIsInitial.hom_ext _ _
  prod_face_left _ _ _ _ _ _ :=
    (Classical.choice (AbsorbingInitial.initial_tensor (⊥_ C))).hom_ext _ _
  prod_face_right _ _ _ _ _ _ :=
    (Classical.choice (AbsorbingInitial.initial_tensor (⊥_ C))).hom_ext _ _

end Zero

end FModuleSec

section Pullback

variable {Y Z : SemiBase} {P : Generators Z} (f : SemiBase.Hom Y Z)

theorem SemiBase.Hom.vertexAt_comm {n : ℕ} (σ : Y.cell n) (k : Fin (n + 1)) :
    f.app (Y.vertexAt σ k) = Z.vertexAt (f.app σ) k :=
  f.comm σ (fun _ => k) (strictMono_fin_one _)

/-- Transport of a generator over the vertex `f(σ(k))` to the vertex `(f σ)(k)`. -/
def castVertexAt {n : ℕ} (σ : Y.cell n) (k : Fin (n + 1)) (x : P.gen (f.app (Y.vertexAt σ k))) :
    P.gen (Z.vertexAt (f.app σ) k) :=
  cast (congrArg P.gen (f.vertexAt_comm σ k)) x

theorem action_castVertexAt {n : ℕ} (σ : Y.cell n) (k : Fin (n + 1))
    (x : P.gen (f.app (Y.vertexAt σ k))) :
    P.action _ (castVertexAt f σ k x) = P.action _ x :=
  action_cast P (f.vertexAt_comm σ k) x

/-- The map of total generator sets induced by `f`. -/
def Generators.pullbackTotal : (Generators.pullback f P).total → P.total :=
  fun x => ⟨f.app x.1, x.2⟩

theorem FlowTriple.along_p_total (t : FlowTriple (Generators.pullback f P)) :
    (⟨_, (t.along f).p⟩ : P.total) = ⟨f.app (Y.vertex t.σ), t.p⟩ :=
  FlowFactors.total_cast (f.vertexAt_comm t.σ 0) t.p

theorem FlowTriple.along_q_total (t : FlowTriple (Generators.pullback f P)) :
    (⟨_, (t.along f).q⟩ : P.total) = ⟨f.app (Y.lastVertex t.σ), t.q⟩ :=
  FlowFactors.total_cast (f.vertexAt_comm t.σ (Fin.last t.n)) t.q

theorem FlowTriple.along_p_action (t : FlowTriple (Generators.pullback f P)) :
    P.action _ (t.along f).p = P.action (f.app (Y.vertex t.σ)) t.p :=
  total_action (FlowTriple.along_p_total f t)

theorem FlowTriple.along_q_action (t : FlowTriple (Generators.pullback f P)) :
    P.action _ (t.along f).q = P.action (f.app (Y.lastVertex t.σ)) t.q :=
  total_action (FlowTriple.along_q_total f t)

theorem left_cond_along (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
      (Generators.pullback f P).action _ q) :
    0 < k.val ∨ P.action _ (t.along f).p < P.action _ (castVertexAt f t.σ k q) := by
  rcases hl with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [action_castVertexAt, FlowTriple.along_p_action]; exact h)

theorem right_cond_along (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
      (Generators.pullback f P).action _ t.q) :
    k.val < t.n ∨ P.action _ (castVertexAt f t.σ k q) < P.action _ (t.along f).q := by
  rcases hr with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [action_castVertexAt, FlowTriple.along_q_action]; exact h)

theorem FlowTriple.along_left (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
      (Generators.pullback f P).action _ q) :
    (t.left k q hl).along f =
      (t.along f).left k (castVertexAt f t.σ k q) (left_cond_along f t k q hl) := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk k.val) (FactorPos.face_comm f (leftPos k) t.σ)
  · exact (FlowTriple.along_p_total f (t.left k q hl)).trans
      ((congrArg (Generators.pullbackTotal f) (t.left_p_total k q hl)).trans
        ((FlowTriple.along_p_total f t).symm.trans
          (FlowTriple.left_p_total (t.along f) k _ (left_cond_along f t k q hl)).symm))
  · exact (FlowTriple.along_q_total f (t.left k q hl)).trans
      ((congrArg (Generators.pullbackTotal f) (t.left_q_total k q hl)).trans
        ((FlowFactors.total_cast (f.vertexAt_comm t.σ k) q).symm.trans
          (FlowTriple.left_q_total (t.along f) k _ (left_cond_along f t k q hl)).symm))

theorem FlowTriple.along_right (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
    (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
      (Generators.pullback f P).action _ t.q) :
    (t.right k q hr).along f =
      (t.along f).right k (castVertexAt f t.σ k q) (right_cond_along f t k q hr) := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk (t.n - k.val)) (FactorPos.face_comm f (rightPos k) t.σ)
  · exact (FlowTriple.along_p_total f (t.right k q hr)).trans
      ((congrArg (Generators.pullbackTotal f) (t.right_p_total k q hr)).trans
        ((FlowFactors.total_cast (f.vertexAt_comm t.σ k) q).symm.trans
          (FlowTriple.right_p_total (t.along f) k _ (right_cond_along f t k q hr)).symm))
  · exact (FlowTriple.along_q_total f (t.right k q hr)).trans
      ((congrArg (Generators.pullbackTotal f) (t.right_q_total k q hr)).trans
        ((FlowTriple.along_q_total f t).symm.trans
          (FlowTriple.right_q_total (t.along f) k _ (right_cond_along f t k q hr)).symm))

theorem FlowTriple.along_omit (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n) :
    (t.omit k h0 hn).along f = (t.along f).omit k h0 hn := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk (t.n - 1)) (FactorPos.face_comm f (omitPos k h0 hn) t.σ)
  · exact (FlowTriple.along_p_total f (t.omit k h0 hn)).trans
      ((congrArg (Generators.pullbackTotal f) (t.omit_p_total k h0 hn)).trans
        ((FlowTriple.along_p_total f t).symm.trans
          (FlowTriple.omit_p_total (t.along f) k h0 hn).symm))
  · exact (FlowTriple.along_q_total f (t.omit k h0 hn)).trans
      ((congrArg (Generators.pullbackTotal f) (t.omit_q_total k h0 hn)).trans
        ((FlowTriple.along_q_total f t).symm.trans
          (FlowTriple.omit_q_total (t.along f) k h0 hn).symm))


/-- A product decomposition over the pullback gives one over the base. -/
def ProdDatum.along {T A B : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A B) :
    ProdDatum (T.along f) (A.along f) (B.along f) where
  k := d.k
  q := castVertexAt f T.σ d.k d.q
  hl := left_cond_along f T d.k d.q d.hl
  hr := right_cond_along f T d.k d.q d.hr
  left_eq := (FlowTriple.along_left f T d.k d.q d.hl).symm.trans
    (congrArg (FlowTriple.along f) d.left_eq)
  right_eq := (FlowTriple.along_right f T d.k d.q d.hr).symm.trans
    (congrArg (FlowTriple.along f) d.right_eq)

/-- A face decomposition over the pullback gives one over the base. -/
def FaceDatum.along {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X) :
    FaceDatum (T.along f) (X.along f) where
  k := d.k
  h0 := d.h0
  hn := d.hn
  omit_eq := (FlowTriple.along_omit f T d.k d.h0 d.hn).symm.trans
    (congrArg (FlowTriple.along f) d.omit_eq)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The data of the pullback F-module `(f*W)(σ,p,q) := W(f(σ),p,q)`. -/
def FModuleData.pullback (W : FModuleData C P) : FModuleData C (Generators.pullback f P) where
  obj t := W.obj (t.along f)
  prod t k q hl hr :=
    (eqToHom (congrArg W.obj (FlowTriple.along_left f t k q hl)) ⊗
      eqToHom (congrArg W.obj (FlowTriple.along_right f t k q hr))) ≫
    W.prod (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
      (right_cond_along f t k q hr)
  face t k h0 hn :=
    eqToHom (congrArg W.obj (FlowTriple.along_omit f t k h0 hn)) ≫ W.face (t.along f) k h0 hn

theorem FModuleData.pullback_prodMap (W : FModuleData C P)
    {T A B : FlowTriple (Generators.pullback f P)} (d : ProdDatum T A B) :
    (W.pullback f).prodMap d = W.prodMap (d.along f) := by
  rcases d with ⟨k, q, hl, hr, rfl, rfl⟩
  simp only [FModuleData.prodMap, FModuleData.pullback, ProdDatum.along, eqToHom_refl,
    tensor_id, Category.id_comp]

theorem FModuleData.pullback_faceMap (W : FModuleData C P)
    {T X : FlowTriple (Generators.pullback f P)} (d : FaceDatum T X) :
    (W.pullback f).faceMap d = W.faceMap (d.along f) := by
  rcases d with ⟨k, h0, hn, rfl⟩
  simp only [FModuleData.faceMap, FModuleData.pullback, FaceDatum.along, eqToHom_refl,
    Category.id_comp]

/-- **The pullback F-module** `f*W` of Definition 7.1.4: `(f*W)(σ,p,q) := W(f(σ),p,q)`, an
F-`(f*P/Y•)`-module.  The coherence laws are those of `W` at the images of the decompositions. -/
def FModule.pullback (W : FModule C P) : FModule C (Generators.pullback f P) where
  toFModuleData := W.toFModuleData.pullback f
  assoc d1 d2 d3 d4 := by
    simp only [FModuleData.pullback_prodMap]
    exact W.assoc (d1.along f) (d2.along f) (d3.along f) (d4.along f)
  face_face a b c d h1 h2 h3 := by
    simp only [FModuleData.pullback_faceMap]
    exact W.face_face (a.along f) (b.along f) (c.along f) (d.along f) h1 h2 h3
  prod_face_left d e d' e' h1 h2 := by
    simp only [FModuleData.pullback_prodMap, FModuleData.pullback_faceMap]
    exact W.prod_face_left (d.along f) (e.along f) (d'.along f) (e'.along f) h1 h2
  prod_face_right d e d' e' h1 h2 := by
    simp only [FModuleData.pullback_prodMap, FModuleData.pullback_faceMap]
    exact W.prod_face_right (d.along f) (e.along f) (d'.along f) (e'.along f) h1 h2

/-- `(f*W)(σ,p,q) = W(f(σ),p,q)` holds by definition. -/
theorem FModule.pullback_obj (W : FModule C P) (t : FlowTriple (Generators.pullback f P)) :
    (W.pullback f).obj t = W.obj (t.along f) := rfl


theorem FModule.eqToHom_app_naturality {W W' : FModule C P} (φ : W ⟶ W') {s t : FlowTriple P}
    (h : s = t) :
    eqToHom (congrArg W.obj h) ≫ φ.app t = φ.app s ≫ eqToHom (congrArg W'.obj h) := by
  subst h; simp

/-- The pullback of a morphism of F-modules. -/
def FModule.pullbackHom {W W' : FModule C P} (φ : W ⟶ W') : W.pullback f ⟶ W'.pullback f where
  app t := φ.app (t.along f)
  comm_prod t k q hl hr := by
    dsimp only [FModule.pullback, FModuleData.pullback]
    have n1 := FModule.eqToHom_app_naturality φ (FlowTriple.along_left f t k q hl)
    have n2 := FModule.eqToHom_app_naturality φ (FlowTriple.along_right f t k q hr)
    rw [← Category.assoc, ← tensor_comp, ← n1, ← n2, tensor_comp, Category.assoc, φ.comm_prod]
    simp only [Category.assoc]
  comm_face t k h0 hn := by
    dsimp only [FModule.pullback, FModuleData.pullback]
    have n3 := FModule.eqToHom_app_naturality φ (FlowTriple.along_omit f t k h0 hn)
    rw [← Category.assoc, ← n3, Category.assoc, φ.comm_face]
    simp only [Category.assoc]

/-- Pullback along `f` as a functor of F-module categories. -/
def FModule.pullbackFunctor : FModule C P ⥤ FModule C (Generators.pullback f P) where
  obj W := W.pullback f
  map φ := FModule.pullbackHom f φ
  map_id W := FModule.hom_ext fun t => rfl
  map_comp φ ψ := FModule.hom_ext fun t => rfl

end Pullback


end ImplicitAtlas.Full.FA
end
