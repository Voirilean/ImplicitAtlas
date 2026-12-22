import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowIndex

/-
FA02 · Core.  Pardon, "Implicit atlases and integral virtual fundamental classes"
(arXiv:1309.2370v6), §7.1, pp. 53–54: the combinatorial data (7.1.3)–(7.1.5) of a choice of
`j`, `a`, `p_i` (`FlowFactors`), its factor triples (the factors on the left of (7.1.6)),
`codim`, the trivial decomposition `s_top`, the "obtained by applying product/face maps" order
(`Coarsens`, `FlowFactors.Le`), and the bridge to the position-based `Decomposition` of FA01.
Also the hypothesis on the coefficient category of Def. 7.1.4 (`AbsorbingInitial`).
Definitions only.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

/-- Transport of the action along an equality of vertices. -/
theorem action_cast {Z : SemiBase} (P : Generators Z) {A B : Z.cell 0} (h : A = B) (x : P.gen A) :
    P.action B (cast (congrArg P.gen h) x) = P.action A x := by
  subst h; rfl

/-- A triple from an `n`-simplex and two generators of the total set whose base vertices are
*propositionally* the end vertices of the simplex (so no cast appears in statements). -/
def FlowTriple.ofTotal {Z : SemiBase} {P : Generators Z} {n : ℕ} (σ : Z.cell n)
    (p q : P.total) (hp : p.1 = Z.vertex σ) (hq : q.1 = Z.lastVertex σ)
    (h : 0 < n ∨ P.action p.1 p.2 < P.action q.1 q.2) : FlowTriple P where
  n := n
  σ := σ
  p := cast (congrArg P.gen hp) p.2
  q := cast (congrArg P.gen hq) q.2
  allowed := by
    rw [action_cast P hp, action_cast P hq]
    exact h

variable {Z : SemiBase} {P : Generators Z}

structure FlowFactors (t : FlowTriple P) where
  m : ℕ
  ell : ℕ
  j : Fin (ell + 1) → Fin (t.n + 1)
  j_mono : StrictMono j
  j_first : j 0 = 0
  j_last : j (Fin.last ell) = Fin.last t.n
  a : Fin (m + 1) → Fin (ell + 1)
  a_mono : Monotone a
  a_first : a 0 = 0
  a_last : a (Fin.last m) = Fin.last ell
  label : ∀ i : Fin (m + 1), P.gen (Z.vertexAt t.σ (j (a i)))
  label_first : (⟨_, label 0⟩ : P.total) = ⟨Z.vertex t.σ, t.p⟩
  label_last : (⟨_, label (Fin.last m)⟩ : P.total) = ⟨Z.lastVertex t.σ, t.q⟩
  admissible : ∀ i : Fin m, a i.castSucc < a i.succ ∨
    P.action _ (label i.castSucc) < P.action _ (label i.succ)

namespace FlowFactors
variable {t : FlowTriple P} (u : FlowFactors t)

def codim : ℕ := (u.m - 1) + (t.n - u.ell)

def pos (i : Fin u.m) : FactorPos t.n where
  m := (u.a i.succ).val - (u.a i.castSucc).val
  emb k := u.j ⟨(u.a i.castSucc).val + k.val, by
    have h1 : (u.a i.castSucc) ≤ (u.a i.succ) := u.a_mono (Fin.castSucc_le_succ i)
    have h2 := Fin.le_def.1 h1
    have h3 := (u.a i.succ).isLt
    have h4 := k.isLt
    omega⟩
  strict := by
    intro k k' hk
    apply u.j_mono
    rw [Fin.mk_lt_mk]
    have := Fin.lt_def.1 hk
    omega

theorem pos_first (i : Fin u.m) : (u.pos i).emb 0 = u.j (u.a i.castSucc) := by
  show u.j _ = _
  congr 1

theorem pos_last (i : Fin u.m) :
    (u.pos i).emb (Fin.last (u.pos i).m) = u.j (u.a i.succ) := by
  show u.j _ = _
  congr 1
  apply Fin.ext
  have h1 : (u.a i.castSucc) ≤ (u.a i.succ) := u.a_mono (Fin.castSucc_le_succ i)
  have h2 := Fin.le_def.1 h1
  show _ + ((u.a i.succ).val - (u.a i.castSucc).val) = _
  omega


theorem factor_hp (i : Fin u.m) :
    Z.vertexAt t.σ (u.j (u.a i.castSucc)) = Z.vertex ((u.pos i).face t.σ) :=
  (congrArg (Z.vertexAt t.σ) (u.pos_first i).symm).trans (Z.vertex_face t.σ _ _).symm

theorem factor_hq (i : Fin u.m) :
    Z.vertexAt t.σ (u.j (u.a i.succ)) = Z.lastVertex ((u.pos i).face t.σ) :=
  (congrArg (Z.vertexAt t.σ) (u.pos_last i).symm).trans (Z.lastVertex_face t.σ _ _).symm

theorem factor_allowed (i : Fin u.m) :
    0 < (u.pos i).m ∨ P.action _ (u.label i.castSucc) < P.action _ (u.label i.succ) := by
  rcases u.admissible i with h | h
  · left
    have := Fin.lt_def.1 h
    show 0 < (u.a i.succ).val - (u.a i.castSucc).val
    omega
  · exact Or.inr h

/-- The `i`-th factor `(σ|[j_{a_i} … j_{a_{i+1}}], p_i, p_{i+1})` of (7.1.6). -/
def factor (i : Fin u.m) : FlowTriple P :=
  FlowTriple.ofTotal ((u.pos i).face t.σ) ⟨_, u.label i.castSucc⟩ ⟨_, u.label i.succ⟩
    (u.factor_hp i) (u.factor_hq i) (u.factor_allowed i)

end FlowFactors

/-- The trivial decomposition `s_top`: `ℓ = n`, `m = 1`, the only factor is `t` itself. -/
def FlowFactors.top (t : FlowTriple P) : FlowFactors t where
  m := 1
  ell := t.n
  j := id
  j_mono := strictMono_id
  j_first := rfl
  j_last := rfl
  a := Fin.cases (motive := fun _ => Fin (t.n + 1)) 0 (fun _ => Fin.last t.n)
  a_mono := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Fin.le_def]
  a_first := rfl
  a_last := rfl
  label := Fin.cases
    (motive := fun i => P.gen (Z.vertexAt t.σ
      (id (Fin.cases (motive := fun _ => Fin (t.n + 1)) 0 (fun _ => Fin.last t.n) i))))
    t.p (fun _ => t.q)
  label_first := rfl
  label_last := rfl
  admissible := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases t.allowed with h | h
    · left
      show (0 : Fin (t.n + 1)) < Fin.last t.n
      rw [Fin.lt_def]
      exact h
    · right
      exact h


namespace FlowFactors
variable {t : FlowTriple P}

theorem factor_n (u : FlowFactors t) (i : Fin u.m) : (u.factor i).n = (u.pos i).m := rfl

theorem factor_σ (u : FlowFactors t) (i : Fin u.m) :
    (u.factor i).σ = (u.pos i).face t.σ := rfl

theorem total_cast {A B : Z.cell 0} (h : A = B) (x : P.gen A) :
    (⟨B, cast (congrArg P.gen h) x⟩ : P.total) = ⟨A, x⟩ := by
  subst h; rfl

theorem factor_p_total (u : FlowFactors t) (i : Fin u.m) :
    (⟨Z.vertex (u.factor i).σ, (u.factor i).p⟩ : P.total) = ⟨_, u.label i.castSucc⟩ :=
  total_cast (u.factor_hp i) _

theorem factor_q_total (u : FlowFactors t) (i : Fin u.m) :
    (⟨Z.lastVertex (u.factor i).σ, (u.factor i).q⟩ : P.total) = ⟨_, u.label i.succ⟩ :=
  total_cast (u.factor_hq i) _

/-- **Coarsening.**  `Coarsens u u'` records that `u'` is obtained from `u` by applying product
maps (removing breakpoints `a_i`, `0 < i < m`) and face maps (inserting vertices into the chain
`j`, always strictly inside a factor): the breakpoints of `u'` form a subsequence `ιa` of those of
`u` with the same generators, and the chain of `u` is a subchain `ιj` of that of `u'` through which
the breakpoint positions are transported.  This is the partial order of Def. 7.1.7 ("induced by
formally applying product/face maps"); `u_top` is the maximum. -/
structure Coarsens (u u' : FlowFactors t) where
  ιa : Fin (u'.m + 1) → Fin (u.m + 1)
  ιa_mono : StrictMono ιa
  ιa_first : ιa 0 = 0
  ιa_last : ιa (Fin.last u'.m) = Fin.last u.m
  ιj : Fin (u.ell + 1) → Fin (u'.ell + 1)
  ιj_mono : StrictMono ιj
  j_comp : ∀ k, u'.j (ιj k) = u.j k
  a_comp : ∀ k, u'.a k = ιj (u.a (ιa k))
  label_comp : ∀ k, (⟨_, u'.label k⟩ : P.total) = ⟨_, u.label (ιa k)⟩

/-- `u ≤ u'` iff `u'` is obtained from `u` by applying product/face maps. -/
def Le (u u' : FlowFactors t) : Prop := Nonempty (Coarsens u u')

/-- Each factor of a decomposition is a factor *position* of the underlying simplex; this is the
bridge to the position-based encoding `Decomposition` of FA01. -/
def toDecomposition (u : FlowFactors t) : Decomposition t where
  m := u.m
  fac := u.factor
  pos := u.pos
  face_eq _ := rfl
  pos_first hm := by
    rw [u.pos_first]
    have : (⟨0, hm⟩ : Fin u.m).castSucc = 0 := rfl
    rw [this, u.a_first, u.j_first]
  pos_last hm := by
    have e : (⟨u.m - 1, by omega⟩ : Fin u.m).succ = Fin.last u.m := by
      apply Fin.ext
      simp
      omega
    rw [u.pos_last, e, u.a_last, u.j_last]
  pos_chain i h := by
    rw [u.pos_last, u.pos_first]
    rfl
  gen_first hm := (u.factor_p_total ⟨0, hm⟩).trans u.label_first
  gen_last hm := by
    have e : (⟨u.m - 1, by omega⟩ : Fin u.m).succ = Fin.last u.m := by
      apply Fin.ext
      simp
      omega
    refine (u.factor_q_total ⟨u.m - 1, by omega⟩).trans ?_
    have h := u.label_last
    rw [← e] at h
    exact h
  gen_chain i h := (u.factor_q_total i).trans (u.factor_p_total ⟨i.val + 1, h⟩).symm

end FlowFactors

/-! ## The coefficient category of Def. 7.1.4 -/

universe v u

open CategoryTheory MonoidalCategory Limits in
/-- `X` is (isomorphic to) the initial object `0` — the meaning of "`X = 0`" in Def. 7.1.4 and of
"`W(σ,p,q) ≠ 0`" in Def. 7.1.6 (empty space, empty poset, zero complex). -/
def IsInitialObj {C : Type u} [Category.{v} C] (X : C) : Prop := Nonempty (IsInitial X)

open CategoryTheory MonoidalCategory Limits in
/-- Def. 7.1.4: a monoidal category with an initial object `0` such that `X ⊗ 0 = 0 = 0 ⊗ X`
for all `X` (equalities read as "is initial"). -/
class AbsorbingInitial (C : Type u) [Category.{v} C] [MonoidalCategory C] [HasInitial C] : Prop where
  tensor_initial : ∀ X : C, IsInitialObj (C := C) (X ⊗ (⊥_ C))
  initial_tensor : ∀ X : C, IsInitialObj (C := C) ((⊥_ C) ⊗ X)

end ImplicitAtlas.Full.FA
end
