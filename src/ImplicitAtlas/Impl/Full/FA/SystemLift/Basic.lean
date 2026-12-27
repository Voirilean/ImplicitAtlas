import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Specs.Full.FA.FreeResolutionModule
import ImplicitAtlas.Impl.Full.FA.FModuleDef.IteratedRestrictions

/-!
# Sub-triples of a flow triple, indexed by natural numbers and total generators

Pardon §7.4/§7.5.  The product decompositions of `(σ, p, q)` are indexed by a vertex `k : ℕ`
and a generator `x` in the total set of generators, so that the indices of a sub-triple and of
the triple itself can be compared without casts.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.SystemLift

open CategoryTheory
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-- The degree of the chain `λ_t`. -/
abbrev deg (t : FlowTriple P) : ℤ := FreeResolution.cochainDegree t

theorem hdeg : FreeResolution.Homogeneous P (deg (P := P)) := FreeResolution.cochainDegree_homogeneous

/-- The action of a total generator. -/
def act (x : P.total) : ℝ := P.action x.1 x.2

/-- The grading of a total generator. -/
def grd (x : P.total) : ℤ := P.grade x.1 x.2

/-- The first generator of a triple. -/
def pT (t : FlowTriple P) : P.total := ⟨_, t.p⟩

/-- The last generator of a triple. -/
def qT (t : FlowTriple P) : P.total := ⟨_, t.q⟩

theorem deg_eq (t : FlowTriple P) : deg t = -(grd (qT t) - grd (pT t) + (t.n : ℤ) - 1) := rfl

theorem vertexAt_face {n m : ℕ} (σ : Z.cell m) (f : Fin (n + 1) → Fin (m + 1)) (hf : StrictMono f)
    (i : Fin (n + 1)) : Z.vertexAt (Z.face σ f hf) i = Z.vertexAt σ (f i) := by
  show Z.face (Z.face σ f hf) (fun _ => i) (strictMono_fin_one _)
    = Z.face σ (fun _ => f i) (strictMono_fin_one _)
  rw [Z.face_comp]
  rfl

/-- The `k`-th vertex of the simplex of `t` (the first vertex out of range). -/
def vx (t : FlowTriple P) (k : ℕ) : Z.cell 0 :=
  if h : k < t.n + 1 then Z.vertexAt t.σ ⟨k, h⟩ else Z.vertex t.σ

theorem vx_of_lt (t : FlowTriple P) {k : ℕ} (h : k < t.n + 1) : vx t k = Z.vertexAt t.σ ⟨k, h⟩ :=
  dif_pos h

/-- `x` is a generator at which `t` can be broken at the vertex `k`. -/
structure Valid (t : FlowTriple P) (k : ℕ) (x : P.total) : Prop where
  le : k ≤ t.n
  vert : x.1 = vx t k
  left : 0 < k ∨ act (pT t) < act x
  right : k < t.n ∨ act x < act (qT t)

/-- The generator of `x` at the vertex `k`. -/
def genV {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    P.gen (Z.vertexAt t.σ ⟨k, Nat.lt_succ_of_le h.le⟩) :=
  cast (congrArg P.gen (h.vert.trans (vx_of_lt t _))) x.2

theorem genV_total {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    (⟨_, genV h⟩ : P.total) = x :=
  (FlowFactors.total_cast (h.vert.trans (vx_of_lt t (Nat.lt_succ_of_le h.le))) x.2).trans
    (Sigma.eta x)

theorem act_genV {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    P.action _ (genV h) = act x := total_action (genV_total h)

theorem Valid.hl {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    0 < k ∨ P.action _ t.p < P.action _ (genV h) := by
  rw [act_genV h]; exact h.left

theorem Valid.hr {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    k < t.n ∨ P.action _ (genV h) < P.action _ t.q := by
  rw [act_genV h]; exact h.right

/-- The left factor `(σ|[0…k], p, x)` (the triple itself if `(k, x)` is not valid). -/
def lft (t : FlowTriple P) (k : ℕ) (x : P.total) : FlowTriple P :=
  if h : Valid t k x then t.left ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hl else t

/-- The right factor `(σ|[k…n], x, q)` (the triple itself if `(k, x)` is not valid). -/
def rgt (t : FlowTriple P) (k : ℕ) (x : P.total) : FlowTriple P :=
  if h : Valid t k x then t.right ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hr else t

/-- The inner face `(σ|[0…ĵ…n], p, q)` (the triple itself if `j` is not inner). -/
def omt (t : FlowTriple P) (j : ℕ) : FlowTriple P :=
  if h : 0 < j ∧ j < t.n then t.omit ⟨j, Nat.lt_succ_of_lt h.2⟩ h.1 h.2 else t

section

variable {t : FlowTriple P} {k : ℕ} {x : P.total}

theorem lft_eq (h : Valid t k x) :
    lft t k x = t.left ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hl := dif_pos h

theorem rgt_eq (h : Valid t k x) :
    rgt t k x = t.right ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hr := dif_pos h

theorem omt_eq {j : ℕ} (h : 0 < j ∧ j < t.n) :
    omt t j = t.omit ⟨j, Nat.lt_succ_of_lt h.2⟩ h.1 h.2 := dif_pos h

theorem lft_n (h : Valid t k x) : (lft t k x).n = k := by rw [lft_eq h]; rfl

theorem rgt_n (h : Valid t k x) : (rgt t k x).n = t.n - k := by rw [rgt_eq h]; rfl

theorem omt_n {j : ℕ} (h : 0 < j ∧ j < t.n) : (omt t j).n = t.n - 1 := by rw [omt_eq h]; rfl

theorem pT_lft (h : Valid t k x) : pT (lft t k x) = pT t := by
  rw [lft_eq h]; exact FlowTriple.left_p_total _ _ _ _

theorem qT_lft (h : Valid t k x) : qT (lft t k x) = x := by
  rw [lft_eq h]; exact (FlowTriple.left_q_total _ _ _ _).trans (genV_total h)

theorem pT_rgt (h : Valid t k x) : pT (rgt t k x) = x := by
  rw [rgt_eq h]; exact (FlowTriple.right_p_total _ _ _ _).trans (genV_total h)

theorem qT_rgt (h : Valid t k x) : qT (rgt t k x) = qT t := by
  rw [rgt_eq h]; exact FlowTriple.right_q_total _ _ _ _

theorem pT_omt {j : ℕ} (h : 0 < j ∧ j < t.n) : pT (omt t j) = pT t := by
  rw [omt_eq h]; exact FlowTriple.omit_p_total _ _ _ _

theorem qT_omt {j : ℕ} (h : 0 < j ∧ j < t.n) : qT (omt t j) = qT t := by
  rw [omt_eq h]; exact FlowTriple.omit_q_total _ _ _ _

theorem vx_lft (h : Valid t k x) {a : ℕ} (ha : a ≤ k) : vx (lft t k x) a = vx t a := by
  have h1 := h.le
  rw [lft_eq h]
  rw [vx_of_lt _ (show a < (t.left ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hl).n + 1 by
      show a < k + 1; omega), vx_of_lt t (by omega)]
  exact (vertexAt_face _ _ _ _).trans (congrArg _ (Fin.ext rfl))

theorem vx_rgt (h : Valid t k x) {b : ℕ} (hb : b ≤ t.n - k) :
    vx (rgt t k x) b = vx t (k + b) := by
  have h1 := h.le
  rw [rgt_eq h]
  rw [vx_of_lt _ (show b < (t.right ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hr).n + 1 by
      show b < t.n - k + 1; omega), vx_of_lt t (by omega)]
  exact (vertexAt_face _ _ _ _).trans (congrArg _ (Fin.ext rfl))

theorem vx_omt {j : ℕ} (h : 0 < j ∧ j < t.n) {b : ℕ} (hb : b ≤ t.n - 1) :
    vx (omt t j) b = vx t (if b < j then b else b + 1) := by
  have h1 := h.2
  rw [omt_eq h]
  rw [vx_of_lt _ (show b < (t.omit ⟨j, Nat.lt_succ_of_lt h.2⟩ h.1 h.2).n + 1 by
      show b < t.n - 1 + 1; omega), vx_of_lt t (by split_ifs <;> omega)]
  refine (vertexAt_face _ _ _ _).trans (congrArg _ (Fin.ext ?_))
  simp only [omitPos, succAbove_val]

theorem valid_lft (h : Valid t k x) (a : ℕ) (y : P.total) :
    Valid (lft t k x) a y ↔ a ≤ k ∧ y.1 = vx t a ∧ (0 < a ∨ act (pT t) < act y) ∧
      (a < k ∨ act y < act x) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [lft_n h] at h1 h4
    rw [pT_lft h] at h3
    rw [qT_lft h] at h4
    rw [vx_lft h h1] at h2
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lft_n h]; exact h1
    · rw [vx_lft h h1]; exact h2
    · rw [pT_lft h]; exact h3
    · rw [lft_n h, qT_lft h]; exact h4

theorem valid_rgt (h : Valid t k x) (b : ℕ) (y : P.total) :
    Valid (rgt t k x) b y ↔ b ≤ t.n - k ∧ y.1 = vx t (k + b) ∧ (0 < b ∨ act x < act y) ∧
      (b < t.n - k ∨ act y < act (qT t)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [rgt_n h] at h1 h4
    rw [pT_rgt h] at h3
    rw [qT_rgt h] at h4
    rw [vx_rgt h h1] at h2
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rgt_n h]; exact h1
    · rw [vx_rgt h h1]; exact h2
    · rw [pT_rgt h]; exact h3
    · rw [rgt_n h, qT_rgt h]; exact h4

theorem valid_omt {j : ℕ} (h : 0 < j ∧ j < t.n) (b : ℕ) (y : P.total) :
    Valid (omt t j) b y ↔ b ≤ t.n - 1 ∧ y.1 = vx t (if b < j then b else b + 1) ∧
      (0 < b ∨ act (pT t) < act y) ∧ (b < t.n - 1 ∨ act y < act (qT t)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [omt_n h] at h1 h4
    rw [pT_omt h] at h3
    rw [qT_omt h] at h4
    rw [vx_omt h h1] at h2
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [omt_n h]; exact h1
    · rw [vx_omt h h1]; exact h2
    · rw [pT_omt h]; exact h3
    · rw [omt_n h, qT_omt h]; exact h4

/-- Two successive breaks can be performed in either order. -/
theorem valid_prod_prod (a : ℕ) (y : P.total) :
    (Valid t k x ∧ Valid (lft t k x) a y) ↔
      a ≤ k ∧ Valid t a y ∧ Valid (rgt t a y) (k - a) x := by
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨h1, h2, h3, h4⟩ := (valid_lft h a y).1 h'
    have hk := h.le
    have hy : Valid t a y := by
      refine ⟨by omega, h2, h3, ?_⟩
      rcases lt_or_eq_of_le h1 with hlt | heq
      · exact Or.inl (by omega)
      · rcases h4 with h4 | h4
        · omega
        rcases h.right with hr | hr
        · exact Or.inl (by omega)
        · exact Or.inr (h4.trans hr)
    refine ⟨h1, hy, (valid_rgt hy _ _).2 ⟨by omega, ?_, ?_, ?_⟩⟩
    · rw [show a + (k - a) = k by omega]; exact h.vert
    · rcases h4 with h4 | h4
      · exact Or.inl (by omega)
      · exact Or.inr h4
    · rcases h.right with hr | hr
      · exact Or.inl (by omega)
      · exact Or.inr hr
  · rintro ⟨h1, hy, h'⟩
    obtain ⟨h2, h3, h4, h5⟩ := (valid_rgt hy _ _).1 h'
    have ha := hy.le
    rw [show a + (k - a) = k by omega] at h3
    have h : Valid t k x := by
      refine ⟨by omega, h3, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · right
          have ha0 : a = 0 := by omega
          rcases hy.left with hl | hl
          · omega
          rcases h4 with h4 | h4
          · omega
          exact hl.trans h4
        · exact Or.inl h0
      · rcases h5 with h5 | h5
        · exact Or.inl (by omega)
        · exact Or.inr h5
    refine ⟨h, (valid_lft h a y).2 ⟨h1, hy.vert, hy.left, ?_⟩⟩
    rcases h4 with h4 | h4
    · exact Or.inl (by omega)
    · exact Or.inr h4

/-! ### The triple identities -/

theorem lft_lft (h : Valid t k x) {a : ℕ} {y : P.total} (h' : Valid (lft t k x) a y) :
    lft (lft t k x) a y = lft t a y := by
  obtain ⟨h1, hy, _⟩ := (valid_prod_prod a y).1 ⟨h, h'⟩
  have hu := lft_eq h
  revert h'
  rw [hu]
  intro h'
  rw [lft_eq h', lft_eq hy]
  exact FlowTriple.left_left t ⟨k, Nat.lt_succ_of_le h.le⟩ ⟨a, Nat.lt_succ_of_le hy.le⟩
    (genV h) h.hl (genV hy) hy.hl ⟨a, Nat.lt_succ_of_le h'.le⟩ rfl (genV h')
    ((genV_total h').trans (genV_total hy).symm) h'.hl

theorem rgt_lft (h : Valid t k x) {a : ℕ} {y : P.total} (h' : Valid (lft t k x) a y) :
    rgt (lft t k x) a y = lft (rgt t a y) (k - a) x := by
  obtain ⟨h1, hy, hz⟩ := (valid_prod_prod a y).1 ⟨h, h'⟩
  obtain ⟨_, _, hm, _⟩ := (valid_rgt hy _ _).1 hz
  have hak : (⟨a, Nat.lt_succ_of_le hy.le⟩ : Fin (t.n + 1)) ≤ ⟨k, Nat.lt_succ_of_le h.le⟩ := h1
  have hm' : 0 < k - a ∨ P.action _ (genV hy) < P.action _ (genV h) := by
    rw [act_genV hy, act_genV h]; exact hm
  have e1 : rgt (lft t k x) a y = t.mid ⟨a, Nat.lt_succ_of_le hy.le⟩
      ⟨k, Nat.lt_succ_of_le h.le⟩ hak (genV hy) (genV h) hm' := by
    have hu := lft_eq h
    revert h'
    rw [hu]
    intro h'
    rw [rgt_eq h']
    exact FlowTriple.right_left t ⟨a, Nat.lt_succ_of_le hy.le⟩ ⟨k, Nat.lt_succ_of_le h.le⟩ hak
      (genV hy) (genV h) h.hl hm' ⟨a, Nat.lt_succ_of_le h'.le⟩ rfl (genV h')
      ((genV_total h').trans (genV_total hy).symm) h'.hr
  have e2 : lft (rgt t a y) (k - a) x = t.mid ⟨a, Nat.lt_succ_of_le hy.le⟩
      ⟨k, Nat.lt_succ_of_le h.le⟩ hak (genV hy) (genV h) hm' := by
    have hu := rgt_eq hy
    revert hz
    rw [hu]
    intro hz
    rw [lft_eq hz]
    exact FlowTriple.left_right t ⟨a, Nat.lt_succ_of_le hy.le⟩ ⟨k, Nat.lt_succ_of_le h.le⟩ hak
      (genV hy) (genV h) hy.hr hm' ⟨k - a, Nat.lt_succ_of_le hz.le⟩ rfl (genV hz)
      ((genV_total hz).trans (genV_total h).symm) hz.hl
  rw [e1, e2]

theorem rgt_rgt (h : Valid t k x) {a : ℕ} {y : P.total} (h' : Valid (lft t k x) a y) :
    rgt (rgt t a y) (k - a) x = rgt t k x := by
  obtain ⟨h1, hy, hz⟩ := (valid_prod_prod a y).1 ⟨h, h'⟩
  have hak : (⟨a, Nat.lt_succ_of_le hy.le⟩ : Fin (t.n + 1)) ≤ ⟨k, Nat.lt_succ_of_le h.le⟩ := h1
  have hu := rgt_eq hy
  revert hz
  rw [hu]
  intro hz
  rw [rgt_eq hz, rgt_eq h]
  exact FlowTriple.right_right t ⟨a, Nat.lt_succ_of_le hy.le⟩ ⟨k, Nat.lt_succ_of_le h.le⟩ hak
    (genV hy) (genV h) hy.hr h.hr ⟨k - a, Nat.lt_succ_of_le hz.le⟩ rfl (genV hz)
    ((genV_total hz).trans (genV_total h).symm) hz.hr

/-- Breaking the face `ĵ` (`j < k`) at `k - 1`. -/
theorem valid_omt_of_lt (h : Valid t k x) {j : ℕ} (h0 : 0 < j) (hj : j < k) :
    Valid (omt t j) (k - 1) x := by
  have hk := h.le
  refine (valid_omt ⟨h0, by omega⟩ _ _).2 ⟨by omega, ?_, Or.inl (by omega), ?_⟩
  · rw [if_neg (by omega), show k - 1 + 1 = k by omega]; exact h.vert
  · rcases h.right with hr | hr
    · exact Or.inl (by omega)
    · exact Or.inr hr

theorem omt_lft_triples (h : Valid t k x) {j : ℕ} (h0 : 0 < j) (hj : j < k) :
    lft (omt t j) (k - 1) x = omt (lft t k x) j ∧ rgt (omt t j) (k - 1) x = rgt t k x := by
  have hk := h.le
  have hjn : 0 < j ∧ j < t.n := ⟨h0, by omega⟩
  have hz := valid_omt_of_lt h h0 hj
  have hu := omt_eq hjn
  revert hz
  rw [hu]
  intro hz
  have hj2 : 0 < j ∧ j < (t.left ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hl).n := ⟨h0, hj⟩
  constructor
  · rw [lft_eq hz, lft_eq h, omt_eq hj2]
    exact FlowTriple.left_omit t ⟨j, by omega⟩ ⟨k, Nat.lt_succ_of_le h.le⟩ hj h0 hjn.2
      (genV h) h.hl ⟨k - 1, Nat.lt_succ_of_le hz.le⟩ (by show k - 1 + 1 = k; omega) (genV hz)
      ((genV_total hz).trans (genV_total h).symm) hz.hl ⟨j, by
        show j < k + 1; omega⟩ rfl h0 hj
  · rw [rgt_eq hz, rgt_eq h]
    exact FlowTriple.right_omit_of_lt t ⟨j, by omega⟩ ⟨k, Nat.lt_succ_of_le h.le⟩ hj h0 hjn.2
      (genV h) h.hr ⟨k - 1, Nat.lt_succ_of_le hz.le⟩ (by show k - 1 + 1 = k; omega) (genV hz)
      ((genV_total hz).trans (genV_total h).symm) hz.hr

/-- Breaking the face `ĵ` (`j > k`) at `k`. -/
theorem valid_omt_of_gt (h : Valid t k x) {j : ℕ} (hj : k < j) (hn : j < t.n) :
    Valid (omt t j) k x := by
  refine (valid_omt ⟨by omega, hn⟩ _ _).2 ⟨by omega, ?_, h.left, Or.inl (by omega)⟩
  rw [if_pos hj]; exact h.vert

theorem omt_rgt_triples (h : Valid t k x) {i : ℕ} (h0 : 0 < i) (hi : i < t.n - k) :
    lft (omt t (k + i)) k x = lft t k x ∧ rgt (omt t (k + i)) k x = omt (rgt t k x) i := by
  have hk := h.le
  have hjn : 0 < k + i ∧ k + i < t.n := ⟨by omega, by omega⟩
  have hz := valid_omt_of_gt h (j := k + i) (by omega) hjn.2
  have hu := omt_eq hjn
  revert hz
  rw [hu]
  intro hz
  have hi2 : 0 < i ∧ i < (t.right ⟨k, Nat.lt_succ_of_le h.le⟩ (genV h) h.hr).n := ⟨h0, hi⟩
  constructor
  · rw [lft_eq hz, lft_eq h]
    exact FlowTriple.left_omit_of_gt t ⟨k + i, by omega⟩ ⟨k, Nat.lt_succ_of_le h.le⟩
      (by show k < k + i; omega) hjn.1 hjn.2 (genV h) h.hl ⟨k, Nat.lt_succ_of_le hz.le⟩ rfl
      (genV hz) ((genV_total hz).trans (genV_total h).symm) hz.hl
  · rw [rgt_eq hz, rgt_eq h, omt_eq hi2]
    exact (FlowTriple.omit_right t ⟨k, Nat.lt_succ_of_le h.le⟩ ⟨k + i, by omega⟩
      (by show k < k + i; omega) hjn.1 hjn.2 (genV h) h.hr ⟨i, by
        show i < t.n - k + 1; omega⟩ rfl h0 hi ⟨k, Nat.lt_succ_of_le hz.le⟩ rfl (genV hz)
      ((genV_total hz).trans (genV_total h).symm) hz.hr).symm

theorem omt_omt_triples {a b : ℕ} (h0 : 0 < a) (hab : a < b) (hb : b < t.n) :
    omt (omt t b) a = omt (omt t a) (b - 1) := by
  have hbn : 0 < b ∧ b < t.n := ⟨by omega, hb⟩
  have han : 0 < a ∧ a < t.n := ⟨h0, by omega⟩
  have h1 : 0 < a ∧ a < (t.omit ⟨b, Nat.lt_succ_of_lt hbn.2⟩ hbn.1 hbn.2).n :=
    ⟨h0, by show a < t.n - 1; omega⟩
  have h2 : 0 < b - 1 ∧ b - 1 < (t.omit ⟨a, Nat.lt_succ_of_lt han.2⟩ han.1 han.2).n :=
    ⟨by omega, by show b - 1 < t.n - 1; omega⟩
  rw [omt_eq hbn, omt_eq han, omt_eq h1, omt_eq h2]
  exact FlowTriple.omit_omit t ⟨a, Nat.lt_succ_of_lt han.2⟩ ⟨b, Nat.lt_succ_of_lt hbn.2⟩ hab
    han.1 han.2 hbn.1 hbn.2 ⟨a, Nat.lt_succ_of_lt h1.2⟩ rfl h1.1 h1.2
    ⟨b - 1, Nat.lt_succ_of_lt h2.2⟩ rfl h2.1 h2.2

end

end ImplicitAtlas.Full.FA.SystemLift
