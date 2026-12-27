import ImplicitAtlas.Impl.Full.FA.SystemLift.Terms

/-!
# `d μ(F) = 0`

If `d F s = μ(F) s` for all factors and faces `s` of `t`, then `d μ(F) t = 0`.  The terms of
`d μ(F)` cancel in three groups: two breaks performed in either order (associativity), a break and
an omitted vertex (the two product–face laws), and two omitted vertices (the face–face law).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.SystemLift

open CategoryTheory MonoidalCategory
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]

/-! ### Signs and sums -/

theorem flowSign_eq (k : ℕ) (g : ℤ) :
    flowSign k g = ((Int.negOnePow ((k : ℤ) + g) : ℤˣ) : ℤ) := by
  unfold flowSign
  split_ifs with h
  · rw [Int.negOnePow_even _ (Int.even_iff.2 h)]; rfl
  · rw [Int.negOnePow_odd _ (Int.odd_iff.2 (by omega))]; rfl

theorem eps_succ (t : FlowTriple P) (k : ℕ) : eps t (k + 1) = - eps t k := by
  unfold eps flowSign
  push_cast
  split_ifs <;> omega

theorem sum_shift {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → ℕ → M)
    (h1 : ∀ k a, k < a → g k a = 0) (h2 : ∀ k a, n < k → g k a = 0) :
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), g (a + b) a =
      ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), g k a := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : ∑ k ∈ Finset.range (n + 1), g k a = ∑ k ∈ Finset.range (a + (n + 1)), g k a := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    exact h2 _ _ (by simp at hk; omega)
  have e2 : ∑ k ∈ Finset.range a, g k a = 0 :=
    Finset.sum_eq_zero fun k hk => h1 _ _ (Finset.mem_range.1 hk)
  rw [e1, Finset.sum_range_add (fun k => g k a) a (n + 1), e2, zero_add]

theorem sum_succ_shift {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) (h0 : f 0 = 0)
    (htop : f (n + 1) = 0) :
    ∑ b ∈ Finset.range (n + 1), f (b + 1) = ∑ k ∈ Finset.range (n + 1), f k := by
  have e1 := Finset.sum_range_succ' f (n + 1)
  have e2 := Finset.sum_range_succ f (n + 1)
  rw [h0, add_zero] at e1
  rw [htop, add_zero] at e2
  rw [← e1, e2]

variable (M : FModule (SuperComplex R) P) (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))

/-! ### Degree bookkeeping -/

theorem cst_cst (K : SuperComplex R) {i j l : ℤ} (h1 : i = j) (h2 : j = l) (v : K.X i) :
    cst K h2 (cst K h1 v) = cst K (h1.trans h2) v := by
  subst h1 h2
  simp only [cst_rfl]

theorem P2_cst_left {T A B : FlowTriple P} (d : ProdDatum T A B) {i i' j n n' : ℤ} (hi : i = i')
    (hn : n = n') (h : i + j = n) (h' : i' + j = n') (a : (M.obj A).X i) (b : (M.obj B).X j) :
    P2 M d i' j n' h' (cst _ hi a) b = cst _ hn (P2 M d i j n h a b) := by
  subst hi hn
  simp only [cst_rfl]

theorem P2_cst_right {T A B : FlowTriple P} (d : ProdDatum T A B) {i j j' n n' : ℤ} (hj : j = j')
    (hn : n = n') (h : i + j = n) (h' : i + j' = n') (a : (M.obj A).X i) (b : (M.obj B).X j) :
    P2 M d i j' n' h' a (cst _ hj b) = cst _ hn (P2 M d i j n h a b) := by
  subst hj hn
  simp only [cst_rfl]

/-- The product term of a product datum. -/
def QQ {T A B : FlowTriple P} (d : ProdDatum T A B) : (M.obj T).X (deg T + 1) :=
  P2 M d (deg A) (deg B) (deg T + 1) (degProd d) (F A) (F B)

theorem QQ_congr {T A B A' B' : FlowTriple P} (d : ProdDatum T A B) (d' : ProdDatum T A' B')
    (hk : d.k = d'.k) (hq : HEq d.q d'.q) : QQ M F d = QQ M F d' := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  obtain ⟨k', q', hl', hr', rfl, rfl⟩ := d'
  cases hk
  cases hq
  rfl

/-- The face term of a face datum. -/
def RR {T X : FlowTriple P} (e : FaceDatum T X) (n : ℤ) (h : deg X = n) : (M.obj T).X n :=
  F1 M e n (cst _ h (F X))

theorem RR_congr {T X X' : FlowTriple P} (e : FaceDatum T X) (e' : FaceDatum T X')
    (hk : e.k = e'.k) (n : ℤ) (h : deg X = n) (h' : deg X' = n) :
    RR M F e n h = RR M F e' n h' := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  obtain ⟨k', h0', hn', rfl⟩ := e'
  cases hk
  rfl

theorem pTerm_eq {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    pTerm M F t k x = QQ M F (prodData h) := dif_pos h

theorem pTerm_neg {t : FlowTriple P} {k : ℕ} {x : P.total} (h : ¬ Valid t k x) :
    pTerm M F t k x = 0 := dif_neg h

theorem fTerm_eq {t : FlowTriple P} {j : ℕ} (h : 0 < j ∧ j < t.n) :
    fTerm M F t j = RR M F (faceData h) (deg t + 1) (degFace (faceData h)) := dif_pos h

theorem fTerm_neg {t : FlowTriple P} {j : ℕ} (h : ¬ (0 < j ∧ j < t.n)) : fTerm M F t j = 0 :=
  dif_neg h

/-! ### The six kinds of terms of `d μ` -/

def PPl (t : FlowTriple P) (k : ℕ) (x : P.total) (a : ℕ) (y : P.total) :
    (M.obj t).X (deg t + 1 + 1) :=
  if h : Valid t k x then
    P2 M (prodData h) (deg (lft t k x) + 1) (deg (rgt t k x)) (deg t + 1 + 1)
      (by have := degProd (prodData h); omega) (pTerm M F (lft t k x) a y) (F (rgt t k x))
  else 0

def PPr (t : FlowTriple P) (k : ℕ) (x : P.total) (b : ℕ) (y : P.total) :
    (M.obj t).X (deg t + 1 + 1) :=
  if h : Valid t k x then
    P2 M (prodData h) (deg (lft t k x)) (deg (rgt t k x) + 1) (deg t + 1 + 1)
      (by have := degProd (prodData h); omega) (F (lft t k x)) (pTerm M F (rgt t k x) b y)
  else 0

def FPl (t : FlowTriple P) (k : ℕ) (x : P.total) (i : ℕ) : (M.obj t).X (deg t + 1 + 1) :=
  if h : Valid t k x then
    P2 M (prodData h) (deg (lft t k x) + 1) (deg (rgt t k x)) (deg t + 1 + 1)
      (by have := degProd (prodData h); omega) (fTerm M F (lft t k x) i) (F (rgt t k x))
  else 0

def FPr (t : FlowTriple P) (k : ℕ) (x : P.total) (i : ℕ) : (M.obj t).X (deg t + 1 + 1) :=
  if h : Valid t k x then
    P2 M (prodData h) (deg (lft t k x)) (deg (rgt t k x) + 1) (deg t + 1 + 1)
      (by have := degProd (prodData h); omega) (F (lft t k x)) (fTerm M F (rgt t k x) i)
  else 0

def FPf (t : FlowTriple P) (j b : ℕ) (y : P.total) : (M.obj t).X (deg t + 1 + 1) :=
  if h : 0 < j ∧ j < t.n then
    F1 M (faceData h) (deg t + 1 + 1)
      (cst _ (by have := degFace (faceData h); omega) (pTerm M F (omt t j) b y))
  else 0

def FFf (t : FlowTriple P) (j i : ℕ) : (M.obj t).X (deg t + 1 + 1) :=
  if h : 0 < j ∧ j < t.n then
    F1 M (faceData h) (deg t + 1 + 1)
      (cst _ (by have := degFace (faceData h); omega) (fTerm M F (omt t j) i))
  else 0

/-! ### Identities between the terms -/

theorem PPr_eq_PPl (t : FlowTriple P) (a : ℕ) (y : P.total) (b : ℕ) (x : P.total) :
    PPr M F t a y b x = PPl M F t (a + b) x a y := by
  have hab : a + b - a = b := by omega
  by_cases hyz : Valid t a y ∧ Valid (rgt t a y) b x
  · obtain ⟨hy, hz⟩ := hyz
    have hz' : Valid (rgt t a y) (a + b - a) x := by rw [hab]; exact hz
    obtain ⟨h, h'⟩ := (valid_prod_prod (t := t) (k := a + b) (x := x) a y).2 ⟨by omega, hy, hz'⟩
    have eA : lft (lft t (a + b) x) a y = lft t a y := lft_lft h h'
    have eB : rgt (lft t (a + b) x) a y = lft (rgt t a y) b x := by rw [rgt_lft h h', hab]
    have eD : rgt (rgt t a y) b x = rgt t (a + b) x := by
      have := rgt_rgt h h'
      rwa [hab] at this
    let d1 : ProdDatum (lft t (a + b) x) (lft t a y) (lft (rgt t a y) b x) :=
      ⟨(prodData h').k, (prodData h').q, (prodData h').hl, (prodData h').hr,
        (prodData h').left_eq.trans eA, (prodData h').right_eq.trans eB⟩
    let d3 : ProdDatum (rgt t a y) (lft (rgt t a y) b x) (rgt t (a + b) x) :=
      ⟨(prodData hz).k, (prodData hz).q, (prodData hz).hl, (prodData hz).hr,
        (prodData hz).left_eq, (prodData hz).right_eq.trans eD⟩
    have e1 : pTerm M F (lft t (a + b) x) a y = QQ M F d1 := by
      rw [pTerm_eq M F h']
      exact QQ_congr M F _ _ rfl HEq.rfl
    have e3 : pTerm M F (rgt t a y) b x = QQ M F d3 := by
      rw [pTerm_eq M F hz]
      exact QQ_congr M F _ _ rfl HEq.rfl
    rw [PPr, PPl, dif_pos hy, dif_pos h, e1, e3]
    symm
    exact assoc_P2 M d1 (prodData h) d3 (prodData hy) _ _ _ _ _ _ (degProd d1) (degProd d3) _ _
      _ _ _
  · have hr : PPr M F t a y b x = 0 := by
      unfold PPr
      split_ifs with hy
      · rw [pTerm_neg M F (fun hz => hyz ⟨hy, hz⟩), map_zero]
      · rfl
    have hl : PPl M F t (a + b) x a y = 0 := by
      unfold PPl
      split_ifs with h
      · rw [pTerm_neg M F (fun h' => ?_), map_zero, LinearMap.zero_apply]
        obtain ⟨_, hy, hz⟩ := (valid_prod_prod a y).1 ⟨h, h'⟩
        rw [hab] at hz
        exact hyz ⟨hy, hz⟩
      · rfl
    rw [hr, hl]

theorem valid_of_omt_lt {t : FlowTriple P} {k i : ℕ} {x : P.total} (hi : 0 < i ∧ i < t.n)
    (hik : i < k) (h : Valid (omt t i) (k - 1) x) : Valid t k x := by
  obtain ⟨h1, h2, _, h4⟩ := (valid_omt hi _ _).1 h
  have := hi.2
  rw [if_neg (by omega), show k - 1 + 1 = k by omega] at h2
  refine ⟨by omega, h2, Or.inl (by omega), ?_⟩
  rcases h4 with h4 | h4
  · exact Or.inl (by omega)
  · exact Or.inr h4

theorem valid_of_omt_gt {t : FlowTriple P} {k j : ℕ} {x : P.total} (hj : 0 < j ∧ j < t.n)
    (hkj : k < j) (h : Valid (omt t j) k x) : Valid t k x := by
  obtain ⟨_, h2, h3, _⟩ := (valid_omt hj _ _).1 h
  have := hj.2
  rw [if_pos hkj] at h2
  exact ⟨by omega, h2, h3, Or.inl (by omega)⟩

theorem FPl_zero (t : FlowTriple P) (k : ℕ) (x : P.total) (i : ℕ) (hi : ¬ (0 < i ∧ i < k)) :
    FPl M F t k x i = 0 := by
  unfold FPl
  split_ifs with h
  · rw [fTerm_neg M F (by rwa [lft_n h]), map_zero, LinearMap.zero_apply]
  · rfl

theorem FPr_zero (t : FlowTriple P) (k : ℕ) (x : P.total) : FPr M F t k x 0 = 0 := by
  unfold FPr
  split_ifs with h
  · rw [fTerm_neg M F (fun hh => Nat.lt_irrefl 0 hh.1), map_zero]
  · rfl

theorem FPf_eq_FPl (t : FlowTriple P) (k : ℕ) (x : P.total) (i : ℕ) (h0 : 0 < i) (hik : i < k) :
    FPf M F t i (k - 1) x = FPl M F t k x i := by
  by_cases h : Valid t k x
  · have hk := h.le
    have hi : 0 < i ∧ i < t.n := ⟨h0, by omega⟩
    have hz := valid_omt_of_lt h h0 hik
    have hi' : 0 < i ∧ i < (lft t k x).n := ⟨h0, by rw [lft_n h]; exact hik⟩
    obtain ⟨eA, eB⟩ := omt_lft_triples h h0 hik
    let d' : ProdDatum (omt t i) (omt (lft t k x) i) (rgt t k x) :=
      ⟨(prodData hz).k, (prodData hz).q, (prodData hz).hl, (prodData hz).hr,
        (prodData hz).left_eq.trans eA, (prodData hz).right_eq.trans eB⟩
    have e1 : pTerm M F (omt t i) (k - 1) x = QQ M F d' := by
      rw [pTerm_eq M F hz]
      exact QQ_congr M F _ _ rfl HEq.rfl
    have hX : deg (omt (lft t k x) i) = deg (lft t k x) + 1 := degFace (faceData hi')
    have hT : deg (omt t i) + 1 = deg t + 1 + 1 := by
      have := degFace (faceData hi); omega
    have hn : deg (omt (lft t k x) i) + deg (rgt t k x) = deg (omt t i) + 1 := degProd d'
    have hm : deg (lft t k x) + 1 + deg (rgt t k x) = deg t + 1 + 1 := by
      have := degProd (prodData h); omega
    rw [FPf, FPl, dif_pos hi, dif_pos h, e1, fTerm_eq M F hi', RR,
      face_left_P2 M (prodData h) (faceData hi') d' (faceData hi) rfl
        (by show k - 1 + 1 = k; omega),
      P2_cst_left M d' hX hT hn hm]
    rfl
  · have hl : FPl M F t k x i = 0 := by unfold FPl; rw [dif_neg h]
    rw [hl]
    unfold FPf
    split_ifs with hi
    · rw [pTerm_neg M F (fun hz => h (valid_of_omt_lt hi hik hz)), map_zero, map_zero]
    · rfl

theorem FPf_eq_FPr (t : FlowTriple P) (k : ℕ) (x : P.total) (i : ℕ) (h0 : 0 < i) :
    FPf M F t (k + i) k x = FPr M F t k x i := by
  by_cases h : Valid t k x ∧ i < t.n - k
  · obtain ⟨h, hin⟩ := h
    have hk := h.le
    have hj : 0 < k + i ∧ k + i < t.n := ⟨by omega, by omega⟩
    have hz := valid_omt_of_gt h (j := k + i) (by omega) hj.2
    have hi' : 0 < i ∧ i < (rgt t k x).n := ⟨h0, by rw [rgt_n h]; exact hin⟩
    obtain ⟨eA, eB⟩ := omt_rgt_triples h h0 hin
    let d' : ProdDatum (omt t (k + i)) (lft t k x) (omt (rgt t k x) i) :=
      ⟨(prodData hz).k, (prodData hz).q, (prodData hz).hl, (prodData hz).hr,
        (prodData hz).left_eq.trans eA, (prodData hz).right_eq.trans eB⟩
    have e1 : pTerm M F (omt t (k + i)) k x = QQ M F d' := by
      rw [pTerm_eq M F hz]
      exact QQ_congr M F _ _ rfl HEq.rfl
    have hX : deg (omt (rgt t k x) i) = deg (rgt t k x) + 1 := degFace (faceData hi')
    have hT : deg (omt t (k + i)) + 1 = deg t + 1 + 1 := by
      have := degFace (faceData hj); omega
    have hn : deg (lft t k x) + deg (omt (rgt t k x) i) = deg (omt t (k + i)) + 1 := degProd d'
    have hm : deg (lft t k x) + (deg (rgt t k x) + 1) = deg t + 1 + 1 := by
      have := degProd (prodData h); omega
    rw [FPf, FPr, dif_pos hj, dif_pos h, e1, fTerm_eq M F hi', RR,
      face_right_P2 M (prodData h) (faceData hi') d' (faceData hj) rfl rfl,
      P2_cst_right M d' hX hT hn hm]
    rfl
  · have hr : FPr M F t k x i = 0 := by
      unfold FPr
      split_ifs with hv
      · rw [fTerm_neg M F (fun hh => h ⟨hv, by rw [rgt_n hv] at hh; exact hh.2⟩), map_zero]
      · rfl
    rw [hr]
    unfold FPf
    split_ifs with hj
    · have : ¬ Valid (omt t (k + i)) k x := by
        intro hz
        have := hj.2
        exact h ⟨valid_of_omt_gt hj (by omega) hz, by omega⟩
      rw [pTerm_neg M F this, map_zero, map_zero]
    · rfl

theorem FFf_eq (t : FlowTriple P) (j i : ℕ) (hji : j ≤ i) :
    FFf M F t j i = FFf M F t (i + 1) j := by
  by_cases h : 0 < j ∧ i + 1 < t.n
  · obtain ⟨h0, hn⟩ := h
    have hj : 0 < j ∧ j < t.n := ⟨h0, by omega⟩
    have hb : 0 < i + 1 ∧ i + 1 < t.n := ⟨by omega, hn⟩
    have hc : 0 < i ∧ i < (omt t j).n := ⟨by omega, by rw [omt_n hj]; omega⟩
    have hd : 0 < j ∧ j < (omt t (i + 1)).n := ⟨h0, by rw [omt_n hb]; omega⟩
    have eV : omt (omt t (i + 1)) j = omt (omt t j) i :=
      omt_omt_triples h0 (show j < i + 1 by omega) hn
    let d : FaceDatum (omt t (i + 1)) (omt (omt t j) i) :=
      ⟨(faceData hd).k, (faceData hd).h0, (faceData hd).hn, (faceData hd).omit_eq.trans eV⟩
    have hV1 : deg (omt (omt t j) i) = deg (omt t j) + 1 := degFace (faceData hc)
    have hV2 : deg (omt (omt t j) i) = deg (omt t (i + 1)) + 1 := degFace d
    have h1 := degFace (faceData hj)
    have h2 := degFace (faceData hb)
    have hV : deg (omt (omt t j) i) = deg t + 1 + 1 := by omega
    have e2 : fTerm M F (omt t (i + 1)) j = RR M F d (deg (omt t (i + 1)) + 1) hV2 := by
      rw [fTerm_eq M F hd]
      exact RR_congr M F (faceData hd) d rfl _ _ _
    have key := face_face_F1 M (faceData hj) (faceData hb) (faceData hc) d
      (show j < i + 1 by omega) (show i = i + 1 - 1 by omega) rfl (deg t + 1 + 1)
      (cst _ hV (F (omt (omt t j) i)))
    rw [FFf, FFf, dif_pos hj, dif_pos hb, fTerm_eq M F hc, e2, RR, RR,
      ← F1_cst M (faceData hc) (show deg (omt t j) + 1 = deg t + 1 + 1 by omega),
      ← F1_cst M d (show deg (omt t (i + 1)) + 1 = deg t + 1 + 1 by omega), cst_cst, cst_cst]
    exact key
  · have h1 : FFf M F t j i = 0 := by
      unfold FFf
      split_ifs with hj
      · rw [fTerm_neg M F (fun hh => h ⟨hj.1, by rw [omt_n hj] at hh; omega⟩), map_zero,
          map_zero]
      · rfl
    have h2 : FFf M F t (i + 1) j = 0 := by
      unfold FFf
      split_ifs with hb
      · rw [fTerm_neg M F (fun hh => h ⟨hh.1, hb.2⟩), map_zero, map_zero]
      · rfl
    rw [h1, h2]

/-! ### A finite set of generators containing all breaks which occur -/

section Sums

variable (hfin : ∀ s, Finite (FModule.Strata M s))

def brF (s : FlowTriple P) : Finset P.total := (Br_finite M hfin s).toFinset

theorem mem_brF {s : FlowTriple P} {x : P.total} : x ∈ brF M hfin s ↔ x ∈ Br M s :=
  Set.Finite.mem_toFinset _

def gens (t : FlowTriple P) : Finset P.total :=
  brF M hfin t ∪
    (brF M hfin t).biUnion (fun x => (Finset.range (t.n + 1)).biUnion fun k =>
      brF M hfin (lft t k x) ∪ brF M hfin (rgt t k x)) ∪
    (Finset.range (t.n + 1)).biUnion fun j => brF M hfin (omt t j)

theorem mem_gens_self {t : FlowTriple P} {x : P.total} (h : x ∈ Br M t) : x ∈ gens M hfin t :=
  Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_brF M hfin).2 h))

theorem mem_gens_prod {t : FlowTriple P} {x y : P.total} {k : ℕ} (hx : x ∈ Br M t)
    (hk : k ≤ t.n) (hy : y ∈ Br M (lft t k x) ∨ y ∈ Br M (rgt t k x)) : y ∈ gens M hfin t := by
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  refine Finset.mem_biUnion.2 ⟨x, (mem_brF M hfin).2 hx, Finset.mem_biUnion.2
    ⟨k, Finset.mem_range.2 (by omega), ?_⟩⟩
  rcases hy with hy | hy
  · exact Finset.mem_union_left _ ((mem_brF M hfin).2 hy)
  · exact Finset.mem_union_right _ ((mem_brF M hfin).2 hy)

theorem mem_gens_face {t : FlowTriple P} {y : P.total} {j : ℕ} (hj : j ≤ t.n)
    (hy : y ∈ Br M (omt t j)) : y ∈ gens M hfin t :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨j, Finset.mem_range.2 (by omega), (mem_brF M hfin).2 hy⟩)

theorem supp_of_pTerm {s : FlowTriple P} {k : ℕ} {x : P.total} (h : pTerm M F s k x ≠ 0) :
    M.Supp s := by
  obtain ⟨hv, h1, h2⟩ := pTerm_ne M F h
  exact FModule.Supp.of_prodDatum M (prodData hv) (supp_of_ne M h1) (supp_of_ne M h2)

theorem supp_of_fTerm {s : FlowTriple P} {j : ℕ} (h : fTerm M F s j ≠ 0) : M.Supp s := by
  obtain ⟨hv, h1⟩ := fTerm_ne M F h
  exact FModule.Supp.of_faceDatum M (faceData hv) (supp_of_ne M h1)

theorem PPl_mem {t : FlowTriple P} {k a : ℕ} {x y : P.total} (h : PPl M F t k x a y ≠ 0) :
    x ∈ gens M hfin t ∧ y ∈ gens M hfin t := by
  unfold PPl at h
  split_ifs at h with hv
  swap; · exact absurd rfl h
  have h1 : pTerm M F (lft t k x) a y ≠ 0 := fun h0 => h (by rw [h0, map_zero,
    LinearMap.zero_apply])
  have h2 : F (rgt t k x) ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  have hx : x ∈ Br M t := ⟨k, hv, supp_of_pTerm M F h1, supp_of_ne M h2⟩
  exact ⟨mem_gens_self M hfin hx,
    mem_gens_prod M hfin hx hv.le (Or.inl (pTerm_ne_mem_Br M F h1))⟩

theorem PPr_mem {t : FlowTriple P} {k b : ℕ} {x y : P.total} (h : PPr M F t k x b y ≠ 0) :
    x ∈ gens M hfin t ∧ y ∈ gens M hfin t := by
  unfold PPr at h
  split_ifs at h with hv
  swap; · exact absurd rfl h
  have h1 : F (lft t k x) ≠ 0 := fun h0 => h (by rw [h0, map_zero, LinearMap.zero_apply])
  have h2 : pTerm M F (rgt t k x) b y ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  have hx : x ∈ Br M t := ⟨k, hv, supp_of_ne M h1, supp_of_pTerm M F h2⟩
  exact ⟨mem_gens_self M hfin hx,
    mem_gens_prod M hfin hx hv.le (Or.inr (pTerm_ne_mem_Br M F h2))⟩

theorem FPf_mem {t : FlowTriple P} {j b : ℕ} {y : P.total} (h : FPf M F t j b y ≠ 0) :
    y ∈ gens M hfin t := by
  unfold FPf at h
  split_ifs at h with hj
  swap; · exact absurd rfl h
  have h1 : pTerm M F (omt t j) b y ≠ 0 := fun h0 => h (by rw [h0, map_zero, map_zero])
  exact mem_gens_face M hfin hj.2.le (pTerm_ne_mem_Br M F h1)

theorem sum_gens {V : Type} [AddCommGroup V] [Module R V] {W : Type} [AddCommGroup W]
    [Module R W] (f : V →ₗ[R] W) (g : P.total → V) (hg : (Function.support g).Finite)
    (S : Finset P.total) (hS : ∀ y, f (g y) ≠ 0 → y ∈ S) :
    f (∑ᶠ y, g y) = ∑ y ∈ S, f (g y) := by
  rw [show f (∑ᶠ y, g y) = ∑ᶠ y, f (g y) from f.toAddMonoidHom.map_finsum hg]
  exact finsum_eq_sum_of_support_subset _ fun y hy => hS y hy

/-- `μ(F) s` may be summed up to any bound on the dimension of `s`. -/
theorem bdry_extend (s : FlowTriple P) (n : ℕ) (hs : s.n ≤ n) :
    bdry M F s = (∑ k ∈ Finset.range (n + 1), eps s k • ∑ᶠ x : P.total, pTerm M F s k x) -
      ∑ j ∈ Finset.range (n + 1), eps s j • fTerm M F s j := by
  unfold bdry
  congr 1
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    have : ∀ x, pTerm M F s k x = 0 := fun x =>
      pTerm_neg M F (fun h => by have := h.le; simp at hk; omega)
    simp [this]
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [fTerm_neg M F (fun h => by have := h.2; simp at hj; omega), smul_zero]

/-! ### Expansion of the differentials of the terms -/

variable (t : FlowTriple P)
  (hL : ∀ k x, Valid t k x → M.Supp (lft t k x) → M.Supp (rgt t k x) →
    dd1 _ _ (F (lft t k x)) = bdry M F (lft t k x) ∧
      dd1 _ _ (F (rgt t k x)) = bdry M F (rgt t k x))
  (hO : ∀ j, 0 < j ∧ j < t.n → M.Supp (omt t j) →
    dd1 _ _ (F (omt t j)) = bdry M F (omt t j))

include hL in
theorem d_pTerm (k : ℕ) (x : P.total) :
    dd1 (M.obj t) (deg t + 1) (pTerm M F t k x) =
      ((∑ a ∈ Finset.range (t.n + 1), eps t a • ∑ y ∈ gens M hfin t, PPl M F t k x a y) -
        ∑ i ∈ Finset.range (t.n + 1), eps t i • FPl M F t k x i) +
      (-(∑ b ∈ Finset.range (t.n + 1), eps t (k + b) • ∑ y ∈ gens M hfin t, PPr M F t k x b y) +
        ∑ i ∈ Finset.range (t.n + 1), eps t (k + i) • FPr M F t k x i) := by
  by_cases h : Valid t k x
  swap
  · have z1 : ∀ a y, PPl M F t k x a y = 0 := fun a y => dif_neg h
    have z2 : ∀ a y, PPr M F t k x a y = 0 := fun a y => dif_neg h
    have z3 : ∀ i, FPl M F t k x i = 0 := fun i => dif_neg h
    have z4 : ∀ i, FPr M F t k x i = 0 := fun i => dif_neg h
    rw [pTerm_neg M F h, map_zero]
    simp [z1, z2, z3, z4]
  have hk := h.le
  have hd := degProd (prodData h)
  rw [pTerm_eq M F h, QQ, dd1_P2 M (prodData h) _ _ _ _ _ _
    (show deg (lft t k x) + 1 + deg (rgt t k x) = deg t + 1 + 1 by omega)
    (show deg (lft t k x) + (deg (rgt t k x) + 1) = deg t + 1 + 1 by omega)]
  have c1 : P2 M (prodData h) (deg (lft t k x) + 1) (deg (rgt t k x)) (deg t + 1 + 1)
        (by omega) (dd1 _ _ (F (lft t k x))) (F (rgt t k x)) =
      P2 M (prodData h) (deg (lft t k x) + 1) (deg (rgt t k x)) (deg t + 1 + 1)
        (by omega) (bdry M F (lft t k x)) (F (rgt t k x)) := by
    by_cases hR : F (rgt t k x) = 0
    · rw [hR, map_zero, map_zero]
    by_cases hLs : M.Supp (lft t k x)
    · rw [(hL k x h hLs (supp_of_ne M hR)).1]
    · rw [eq_zero_of_not_supp M hLs (F (lft t k x)), map_zero,
        eq_zero_of_not_supp M hLs (bdry M F (lft t k x))]
  have c2 : P2 M (prodData h) (deg (lft t k x)) (deg (rgt t k x) + 1) (deg t + 1 + 1)
        (by omega) (F (lft t k x)) (dd1 _ _ (F (rgt t k x))) =
      P2 M (prodData h) (deg (lft t k x)) (deg (rgt t k x) + 1) (deg t + 1 + 1)
        (by omega) (F (lft t k x)) (bdry M F (rgt t k x)) := by
    by_cases hLF : F (lft t k x) = 0
    · rw [hLF, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    by_cases hRs : M.Supp (rgt t k x)
    · rw [(hL k x h (supp_of_ne M hLF) hRs).2]
    · rw [eq_zero_of_not_supp M hRs (F (rgt t k x)), map_zero,
        eq_zero_of_not_supp M hRs (bdry M F (rgt t k x))]
  rw [c1, c2]
  congr 1
  · rw [bdry_extend M F (lft t k x) t.n (by rw [lft_n h]; exact hk)]
    have he : ∀ a, eps (lft t k x) a = eps t a := fun a => by unfold eps; rw [pT_lft h]
    rw [map_sub, LinearMap.sub_apply, map_sum, map_sum, LinearMap.sum_apply,
      LinearMap.sum_apply]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_zsmul, LinearMap.smul_apply, he]
      congr 1
      have := sum_gens ((P2 M (prodData h) (deg (lft t k x) + 1) (deg (rgt t k x))
        (deg t + 1 + 1) (by omega)).flip (F (rgt t k x)))
        (fun y => pTerm M F (lft t k x) a y) (pTerm_support M F hfin _ _) (gens M hfin t)
        (fun y hy => (PPl_mem M F hfin (t := t) (k := k) (a := a) (x := x) (y := y)
          (by rw [PPl, dif_pos h]; exact hy)).2)
      simp only [LinearMap.flip_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y _ => by rw [PPl, dif_pos h]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, LinearMap.smul_apply, he, FPl, dif_pos h]
  · rw [bdry_extend M F (rgt t k x) t.n (by rw [rgt_n h]; omega)]
    have he : ∀ b, ((Int.negOnePow (deg (lft t k x)) : ℤˣ) : ℤ) * eps (rgt t k x) b =
        - eps t (k + b) := by
      intro b
      have hdeg : deg (lft t k x) = -(grd x - grd (pT t) + (k : ℤ) - 1) := by
        rw [deg_eq, qT_lft h, pT_lft h, lft_n h]
      unfold eps
      rw [pT_rgt h, flowSign_eq, flowSign_eq, ← Units.val_mul, ← Int.negOnePow_add,
        ← Units.val_neg, ← Int.negOnePow_succ]
      congr 1
      rw [Int.negOnePow_eq_iff, hdeg]
      exact ⟨-(k : ℤ), by push_cast; ring⟩
    rw [map_sub, smul_sub, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_zsmul, smul_smul, he, neg_smul]
      congr 2
      have := sum_gens (P2 M (prodData h) (deg (lft t k x)) (deg (rgt t k x) + 1)
        (deg t + 1 + 1) (by omega) (F (lft t k x)))
        (fun y => pTerm M F (rgt t k x) b y) (pTerm_support M F hfin _ _) (gens M hfin t)
        (fun y hy => (PPr_mem M F hfin (t := t) (k := k) (b := b) (x := x) (y := y)
          (by rw [PPr, dif_pos h]; exact hy)).2)
      rw [this]
      exact Finset.sum_congr rfl fun y _ => by rw [PPr, dif_pos h]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, smul_smul, he, neg_smul, neg_neg, FPr, dif_pos h]

include hO in
theorem d_fTerm (j : ℕ) :
    dd1 (M.obj t) (deg t + 1) (fTerm M F t j) =
      (∑ b ∈ Finset.range (t.n + 1), eps t b • ∑ y ∈ gens M hfin t, FPf M F t j b y) -
        ∑ i ∈ Finset.range (t.n + 1), eps t i • FFf M F t j i := by
  by_cases h : 0 < j ∧ j < t.n
  swap
  · have z1 : ∀ b y, FPf M F t j b y = 0 := fun b y => dif_neg h
    have z2 : ∀ i, FFf M F t j i = 0 := fun i => dif_neg h
    rw [fTerm_neg M F h, map_zero]
    simp [z1, z2]
  have hd := degFace (faceData h)
  have hT : deg (omt t j) + 1 = deg t + 1 + 1 := by omega
  have c : dd1 _ _ (F (omt t j)) = bdry M F (omt t j) := by
    by_cases hs : M.Supp (omt t j)
    · exact hO j h hs
    · rw [eq_zero_of_not_supp M hs (F (omt t j)), map_zero,
        eq_zero_of_not_supp M hs (bdry M F (omt t j))]
  have he : ∀ a, eps (omt t j) a = eps t a := fun a => by unfold eps; rw [pT_omt h]
  let f : (M.obj (omt t j)).X (deg (omt t j) + 1) →ₗ[R] (M.obj t).X (deg t + 1 + 1) :=
    (F1 M (faceData h) (deg t + 1 + 1)).comp (cst _ hT)
  have e : dd1 (M.obj t) (deg t + 1) (fTerm M F t j) = f (bdry M F (omt t j)) := by
    rw [fTerm_eq M F h, RR, dd1_F1, dd1_cst, c]
    rfl
  rw [e, bdry_extend M F (omt t j) t.n (by rw [omt_n h]; omega), map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_zsmul, he]
    congr 1
    have hFPf : ∀ y, FPf M F t j b y = f (pTerm M F (omt t j) b y) := fun y => by
      rw [FPf, dif_pos h]; rfl
    rw [sum_gens f (fun y => pTerm M F (omt t j) b y) (pTerm_support M F hfin _ _)
      (gens M hfin t) (fun y hy => FPf_mem M F hfin (t := t) (j := j) (b := b) (y := y)
        (by rw [hFPf]; exact hy))]
    exact Finset.sum_congr rfl fun y _ => (hFPf y).symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, he, FFf, dif_pos h]
    rfl

/-! ### The three cancellations -/

theorem sum_PP :
    ∑ k ∈ Finset.range (t.n + 1), ∑ x ∈ gens M hfin t,
        eps t k • ∑ a ∈ Finset.range (t.n + 1), eps t a • ∑ y ∈ gens M hfin t, PPl M F t k x a y =
      ∑ k ∈ Finset.range (t.n + 1), ∑ x ∈ gens M hfin t,
        eps t k • ∑ b ∈ Finset.range (t.n + 1), eps t (k + b) •
          ∑ y ∈ gens M hfin t, PPr M F t k x b y := by
  let g : ℕ → ℕ → (M.obj t).X (deg t + 1 + 1) := fun k a =>
    (eps t k * eps t a) • ∑ x ∈ gens M hfin t, ∑ y ∈ gens M hfin t, PPl M F t k x a y
  have lhs : ∀ k, (∑ x ∈ gens M hfin t, eps t k • ∑ a ∈ Finset.range (t.n + 1),
      eps t a • ∑ y ∈ gens M hfin t, PPl M F t k x a y) =
      ∑ a ∈ Finset.range (t.n + 1), g k a := by
    intro k
    rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [g, mul_smul, Finset.smul_sum]
  have rhs : ∀ a, (∑ y ∈ gens M hfin t, eps t a • ∑ b ∈ Finset.range (t.n + 1),
      eps t (a + b) • ∑ x ∈ gens M hfin t, PPr M F t a y b x) =
      ∑ b ∈ Finset.range (t.n + 1), g (a + b) a := by
    intro a
    rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [g]
    rw [mul_comm, mul_smul, ← Finset.smul_sum, Finset.sum_comm]
    simp only [PPr_eq_PPl]
  simp only [lhs, rhs]
  refine (sum_shift t.n g (fun k a hka => ?_) (fun k a hk => ?_)).symm
  · have : ∀ x y, PPl M F t k x a y = 0 := by
      intro x y
      unfold PPl
      split_ifs with h
      · rw [pTerm_neg M F (fun h' => by have := h'.le; rw [lft_n h] at this; omega), map_zero,
          LinearMap.zero_apply]
      · rfl
    simp [g, this]
  · have : ∀ x y, PPl M F t k x a y = 0 := fun x y =>
      dif_neg (fun h => by have := h.le; omega)
    simp [g, this]

theorem sum_PF :
    ∑ j ∈ Finset.range (t.n + 1), ∑ b ∈ Finset.range (t.n + 1),
        (eps t j * eps t b) • ∑ y ∈ gens M hfin t, FPf M F t j b y =
      (∑ k ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
          (eps t k * eps t (k + i)) • ∑ x ∈ gens M hfin t, FPr M F t k x i) -
        ∑ k ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
          (eps t k * eps t i) • ∑ x ∈ gens M hfin t, FPl M F t k x i := by
  let h : ℕ → ℕ → (M.obj t).X (deg t + 1 + 1) := fun j b =>
    (eps t j * eps t b) • ∑ y ∈ gens M hfin t, FPf M F t j b y
  have split : ∀ j b, h j b = (if b < j then h j b else 0) + (if j ≤ b then h j b else 0) := by
    intro j b
    by_cases hbj : b < j
    · rw [if_pos hbj, if_neg (by omega), add_zero]
    · rw [if_neg hbj, if_pos (by omega), zero_add]
  have hjn : ∀ j b, t.n ≤ j → h j b = 0 := by
    intro j b hj
    have : ∀ y, FPf M F t j b y = 0 := fun y => dif_neg (by omega)
    simp [h, this]
  have low : ∑ j ∈ Finset.range (t.n + 1), ∑ b ∈ Finset.range (t.n + 1),
      (if b < j then h j b else 0) =
      ∑ k ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
        (eps t k * eps t (k + i)) • ∑ x ∈ gens M hfin t, FPr M F t k x i := by
    rw [← sum_shift t.n (fun j b => if b < j then h j b else 0)
      (fun j b hjb => if_neg (by omega))
      (fun j b hj => by simp only [hjn j b (by omega), ite_self])]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      simp only [add_zero, lt_irrefl, if_false, FPr_zero, Finset.sum_const_zero, smul_zero]
    · rw [if_pos (by omega)]
      simp only [h]
      rw [mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun y _ => FPf_eq_FPr M F t k y i hi
  have high : ∑ j ∈ Finset.range (t.n + 1), ∑ b ∈ Finset.range (t.n + 1),
      (if j ≤ b then h j b else 0) =
      - ∑ k ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
        (eps t k * eps t i) • ∑ x ∈ gens M hfin t, FPl M F t k x i := by
    rw [Finset.sum_comm (f := fun k i =>
      (eps t k * eps t i) • ∑ x ∈ gens M hfin t, FPl M F t k x i), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let f : ℕ → (M.obj t).X (deg t + 1 + 1) := fun k =>
      (eps t k * eps t j) • ∑ x ∈ gens M hfin t, FPl M F t k x j
    have f0 : f 0 = 0 := by
      have : ∀ x, FPl M F t 0 x j = 0 := fun x => FPl_zero M F t 0 x j (by omega)
      simp [f, this]
    have ftop : f (t.n + 1) = 0 := by
      have : ∀ x, FPl M F t (t.n + 1) x j = 0 := fun x =>
        dif_neg (fun hv => by have := hv.le; omega)
      simp [f, this]
    rw [← sum_succ_shift t.n f f0 ftop, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hjb : j ≤ b
    · rw [if_pos hjb]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · have z1 : ∀ y, FPf M F t j b y = 0 := fun y => dif_neg (by omega)
        have z2 : ∀ x, FPl M F t (b + 1) x j = 0 := fun x => FPl_zero M F t _ x j (by omega)
        simp [h, f, z1, z2]
      · have e : ∑ y ∈ gens M hfin t, FPf M F t j b y =
            ∑ x ∈ gens M hfin t, FPl M F t (b + 1) x j :=
          Finset.sum_congr rfl fun y _ => by
            have := FPf_eq_FPl M F t (b + 1) y j hj (by omega)
            simpa using this
        simp only [h, f, e, eps_succ, mul_neg, neg_smul, neg_neg, mul_comm]
    · rw [if_neg hjb]
      have z : ∀ x, FPl M F t (b + 1) x j = 0 := fun x => FPl_zero M F t _ x j (by omega)
      simp [f, z]
  calc ∑ j ∈ Finset.range (t.n + 1), ∑ b ∈ Finset.range (t.n + 1), h j b
      = ∑ j ∈ Finset.range (t.n + 1), ∑ b ∈ Finset.range (t.n + 1),
          ((if b < j then h j b else 0) + (if j ≤ b then h j b else 0)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => split j b
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [low, high, ← sub_eq_add_neg]

theorem sum_FF :
    ∑ j ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
      (eps t j * eps t i) • FFf M F t j i = 0 := by
  let h : ℕ → ℕ → (M.obj t).X (deg t + 1 + 1) := fun j i => (eps t j * eps t i) • FFf M F t j i
  have split : ∀ j i, h j i = (if i < j then h j i else 0) + (if j ≤ i then h j i else 0) := by
    intro j i
    by_cases hij : i < j
    · rw [if_pos hij, if_neg (by omega), add_zero]
    · rw [if_neg hij, if_pos (by omega), zero_add]
  have high : ∑ j ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
      (if j ≤ i then h j i else 0) =
      - ∑ j ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
        (if i < j then h j i else 0) := by
    rw [Finset.sum_comm (f := fun j i => if i < j then h j i else 0), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let f : ℕ → (M.obj t).X (deg t + 1 + 1) := fun m => if j < m then h m j else 0
    have f0 : f 0 = 0 := if_neg (by omega)
    have ftop : f (t.n + 1) = 0 := by
      have : FFf M F t (t.n + 1) j = 0 := dif_neg (by omega)
      simp [f, h, this]
    rw [← sum_succ_shift t.n f f0 ftop, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hji : j ≤ i
    · rw [if_pos hji]
      simp only [f, if_pos (show j < i + 1 by omega), h]
      rw [FFf_eq M F t j i hji, eps_succ, neg_mul, neg_smul, neg_neg, mul_comm]
    · rw [if_neg hji]
      simp only [f, if_neg (show ¬ j < i + 1 by omega), neg_zero]
  calc ∑ j ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1), h j i
      = ∑ j ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
          ((if i < j then h j i else 0) + (if j ≤ i then h j i else 0)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => split j i
    _ = 0 := by
        simp only [Finset.sum_add_distrib]
        rw [high, add_neg_cancel]

include hfin hL hO in
/-- `d μ(F) = 0` at `t`. -/
theorem d_bdry : dd1 (M.obj t) (deg t + 1) (bdry M F t) = 0 := by
  have e0 : bdry M F t =
      (∑ k ∈ Finset.range (t.n + 1), eps t k • ∑ x ∈ gens M hfin t, pTerm M F t k x) -
        ∑ j ∈ Finset.range (t.n + 1), eps t j • fTerm M F t j := by
    unfold bdry
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact finsum_eq_sum_of_support_subset _ fun x hx =>
      mem_gens_self M hfin (pTerm_ne_mem_Br M F hx)
  have e1 : dd1 (M.obj t) (deg t + 1) (bdry M F t) =
      (∑ k ∈ Finset.range (t.n + 1), ∑ x ∈ gens M hfin t,
        eps t k • dd1 (M.obj t) (deg t + 1) (pTerm M F t k x)) -
      ∑ j ∈ Finset.range (t.n + 1), eps t j • dd1 (M.obj t) (deg t + 1) (fTerm M F t j) := by
    rw [e0, map_sub, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, map_sum, Finset.smul_sum]
    · exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul]
  rw [e1]
  simp only [d_pTerm M F hfin t hL, d_fTerm M F hfin t hO]
  have hPP := sum_PP M F hfin t
  have hPF := sum_PF M F hfin t
  have hFF := sum_FF M F t
  have A : ∑ k ∈ Finset.range (t.n + 1), ∑ x ∈ gens M hfin t,
      eps t k • ∑ i ∈ Finset.range (t.n + 1), eps t i • FPl M F t k x i =
      ∑ k ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
        (eps t k * eps t i) • ∑ x ∈ gens M hfin t, FPl M F t k x i := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, Finset.smul_sum (r := eps t i)]
  have B : ∑ k ∈ Finset.range (t.n + 1), ∑ x ∈ gens M hfin t,
      eps t k • ∑ i ∈ Finset.range (t.n + 1), eps t (k + i) • FPr M F t k x i =
      ∑ k ∈ Finset.range (t.n + 1), ∑ i ∈ Finset.range (t.n + 1),
        (eps t k * eps t (k + i)) • ∑ x ∈ gens M hfin t, FPr M F t k x i := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul, Finset.smul_sum (r := eps t (k + i))]
  have C : ∑ j ∈ Finset.range (t.n + 1),
      eps t j • ∑ b ∈ Finset.range (t.n + 1), eps t b • ∑ y ∈ gens M hfin t, FPf M F t j b y =
      ∑ j ∈ Finset.range (t.n + 1), ∑ b ∈ Finset.range (t.n + 1),
        (eps t j * eps t b) • ∑ y ∈ gens M hfin t, FPf M F t j b y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_smul]
  have D : ∑ j ∈ Finset.range (t.n + 1),
      eps t j • ∑ i ∈ Finset.range (t.n + 1), eps t i • FFf M F t j i = 0 := by
    rw [← hFF]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
  simp only [smul_add, smul_sub, smul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [hPP, A, B, C, D, hPF]
  abel

end Sums

end ImplicitAtlas.Full.FA.SystemLift
