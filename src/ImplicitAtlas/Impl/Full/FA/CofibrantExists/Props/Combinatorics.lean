import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Order
import ImplicitAtlas.Impl.Full.FA.StrataProdFace.ProdFace
import ImplicitAtlas.Impl.Full.FA.StrataPosetMaps.Monotone
import ImplicitAtlas.Impl.Full.FA.CoarseningOrder
import ImplicitAtlas.Impl.Full.FA.FModuleDiagram.Arrows

/-!
Pardon, Definition 7.1.7 and Lemmas 7.4.3-7.4.4: the combinatorics of the strata below a
decomposition. Below `c`, a decomposition is the same as a family of decompositions of the
factors of `c`; below the strata of codimension one (faces and products) every family occurs.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.FlowFactors.ProdFaceAux

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

/-- The vertex and generator at the `i`-th breakpoint. -/
def bp (u : FlowFactors t) (i : Fin (u.m + 1)) : Fin (t.n + 1) × P.total :=
  (u.j (u.a i), ⟨_, u.label i⟩)

/-- The action of the generator at the `i`-th breakpoint. -/
def lact (u : FlowFactors t) (i : Fin (u.m + 1)) : ℝ := P.action _ (u.label i)

theorem lact_eq {u u' : FlowFactors t} {i : Fin (u.m + 1)} {i' : Fin (u'.m + 1)}
    (h : bp u i = bp u' i') : lact u i = lact u' i' :=
  congrArg (fun z : Fin (t.n + 1) × P.total => P.action z.2.1 z.2.2) h

theorem lact_lt (u : FlowFactors t) {i i' : Fin (u.m + 1)} (h : i < i') (ha : u.a i = u.a i') :
    lact u i < lact u i' := by
  have key : ∀ n (hn : n ≤ i'.val), i.val < n →
      lact u i < lact u ⟨n, lt_of_le_of_lt hn i'.isLt⟩ := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ n ih =>
      intro hn hin
      have hn' : n < u.m := by have := i'.isLt; omega
      have step : lact u ⟨n, by omega⟩ < lact u ⟨n + 1, by omega⟩ := by
        rcases u.admissible ⟨n, hn'⟩ with h1 | h1
        · exfalso
          change u.a ⟨n, by omega⟩ < u.a ⟨n + 1, by omega⟩ at h1
          have h2 : u.a i ≤ u.a ⟨n, by omega⟩ :=
            u.a_mono (Fin.le_def.mpr (by show i.val ≤ n; omega))
          have h3 : u.a ⟨n + 1, by omega⟩ ≤ u.a i' :=
            u.a_mono (Fin.le_def.mpr (by show n + 1 ≤ i'.val; omega))
          rw [← ha] at h3
          exact absurd (lt_of_lt_of_le h1 (le_trans h3 h2)) (lt_irrefl _)
        · exact h1
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hin) with e | e
      · have e' : (⟨n, by omega⟩ : Fin (u.m + 1)) = i := Fin.ext e.symm
        rwa [e'] at step
      · exact lt_trans (ih (by omega) e) step
  exact key i'.val le_rfl h

theorem lact_le (u : FlowFactors t) {i i' : Fin (u.m + 1)} (h : i ≤ i') (ha : u.a i = u.a i') :
    lact u i ≤ lact u i' := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact (lact_lt u h' ha).le
  · rw [h']

theorem bp_inj (u : FlowFactors t) {i i' : Fin (u.m + 1)} (h : bp u i = bp u i') : i = i' := by
  have hv : u.a i = u.a i' := u.j_mono.injective (congrArg Prod.fst h)
  have hl : lact u i = lact u i' := lact_eq h
  rcases lt_trichotomy i i' with h1 | h1 | h1
  · exact absurd hl (ne_of_lt (lact_lt u h1 hv))
  · exact h1
  · exact absurd hl.symm (ne_of_lt (lact_lt u h1 hv.symm))

theorem bp_zero (u : FlowFactors t) : bp u 0 = (0, ⟨Z.vertex t.σ, t.p⟩) :=
  Prod.ext (show u.j (u.a 0) = 0 by rw [u.a_first, u.j_first]) u.label_first

theorem bp_last (u : FlowFactors t) :
    bp u (Fin.last u.m) = (Fin.last t.n, ⟨Z.lastVertex t.σ, t.q⟩) :=
  Prod.ext (show u.j (u.a (Fin.last u.m)) = Fin.last t.n by rw [u.a_last, u.j_last]) u.label_last

/-- A coarsening is determined by the inclusions of chain vertices and of breakpoints. -/
theorem le_of_sets {u u' : FlowFactors t} (hv : ∀ k, ∃ k', u'.j k' = u.j k)
    (hb : ∀ i', ∃ i, bp u i = bp u' i') : u ≤ u' := by
  choose ιj hj using hv
  choose ιa ha using hb
  have hjm : StrictMono ιj := by
    intro x y h
    apply u'.j_mono.lt_iff_lt.mp
    rw [hj, hj]
    exact u.j_mono h
  have ham : StrictMono ιa := by
    intro x y h
    have vx : u.j (u.a (ιa x)) = u'.j (u'.a x) := congrArg Prod.fst (ha x)
    have vy : u.j (u.a (ιa y)) = u'.j (u'.a y) := congrArg Prod.fst (ha y)
    have hle : u'.j (u'.a x) ≤ u'.j (u'.a y) := u'.j_mono.monotone (u'.a_mono h.le)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h2 : u.a (ιa x) < u.a (ιa y) := by
        apply u.j_mono.lt_iff_lt.mp
        rw [vx, vy]
        exact hlt
      exact u.a_mono.reflect_lt h2
    · have hax : u'.a x = u'.a y := u'.j_mono.injective heq
      have hact := lact_lt u' h hax
      have h2 : u.a (ιa x) = u.a (ιa y) := u.j_mono.injective (by rw [vx, vy, heq])
      by_contra hn
      rcases lt_or_eq_of_le (not_lt.mp hn) with h' | h'
      · have h3 := lact_lt u h' h2.symm
        rw [lact_eq (ha y), lact_eq (ha x)] at h3
        exact lt_asymm h3 hact
      · have h3 : bp u' y = bp u' x := by rw [← ha y, ← ha x, h']
        exact (ne_of_lt h) (bp_inj u' h3).symm
  refine (le_def _ _).mpr ⟨⟨ιa, ham, ?_, ?_, ιj, hjm, hj, ?_, ?_⟩⟩
  · apply bp_inj u
    rw [ha, bp_zero, bp_zero]
  · apply bp_inj u
    rw [ha, bp_last, bp_last]
  · intro k
    apply u'.j_mono.injective
    rw [hj]
    exact (congrArg Prod.fst (ha k)).symm
  · intro k
    exact (congrArg Prod.snd (ha k)).symm

theorem bp_coarsen {w w' : FlowFactors t} (d : Coarsens w w') (r : Fin (w'.m + 1)) :
    bp w (d.ιa r) = bp w' r := by
  refine Prod.ext ?_ (d.label_comp r).symm
  show w.j (w.a (d.ιa r)) = w'.j (w'.a r)
  rw [d.a_comp, d.j_comp]

theorem exists_between (f : ℕ → ℕ) (h0 : f 0 = 0) {n x : ℕ} (hn : 0 < n) (hx : x ≤ f n) :
    ∃ i, i < n ∧ f i ≤ x ∧ x ≤ f (i + 1) := by
  classical
  have hex : ∃ i, x ≤ f (i + 1) := ⟨n - 1, by rwa [show n - 1 + 1 = n by omega]⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have h1 : Nat.find hex ≤ n - 1 :=
      Nat.find_min' hex (by rwa [show n - 1 + 1 = n by omega])
    omega
  · cases e : Nat.find hex with
    | zero => rw [h0]; exact Nat.zero_le _
    | succ k =>
      have h1 := Nat.find_min hex (show k < Nat.find hex by omega)
      omega

/-! ## The blocks of a coarsening -/

section Blocks

variable {c w : FlowFactors t} (e : Coarsens w c)

/-- The decomposition of the `i`-th factor of `c` cut out of `w`. -/
def word (i : Fin c.m) : FlowFactors (c.factor i) := (e.intervalBlock i).word

/-- The chain position in `w` of the `i`-th breakpoint of `c`. -/
def chainCut (i : Fin (c.m + 1)) : Fin (w.ell + 1) := w.a (e.ιa i)

theorem chainCut_mono : Monotone (chainCut e) :=
  w.a_mono.comp e.ιa_mono.monotone

theorem ιj_chainCut (i : Fin (c.m + 1)) : e.ιj (chainCut e i) = c.a i := (e.a_comp i).symm

theorem pos_emb_val (i : Fin c.m) (v : Fin ((c.pos i).m + 1)) :
    ∃ s : Fin (c.ell + 1), s.val = (c.a i.castSucc).val + v.val ∧ (c.pos i).emb v = c.j s := by
  refine ⟨⟨(c.a i.castSucc).val + v.val, ?_⟩, rfl, rfl⟩
  have h1 := Fin.le_def.mp (c.a_mono (Fin.castSucc_le_succ i))
  have h2 := (c.a i.succ).isLt
  have h3 := v.isLt
  have h4 : (c.pos i).m = (c.a i.succ).val - (c.a i.castSucc).val := rfl
  omega

/-- A vertex of a block is the corresponding vertex of `w`. -/
theorem word_j (i : Fin c.m) (k : Fin ((word e i).ell + 1)) (r : Fin (w.ell + 1))
    (hr : r.val = (chainCut e i.castSucc).val + k.val) :
    (c.pos i).emb ((word e i).j k) = w.j r := by
  have h1 := (e.intervalBlock i).vertices k r hr
  obtain ⟨s, hs, h2⟩ := pos_emb_val i ((word e i).j k)
  rw [h2, ← e.j_comp r]
  congr 1
  apply Fin.ext
  rw [hs]
  exact h1

theorem word_ell (i : Fin c.m) :
    (word e i).ell = (chainCut e i.succ).val - (chainCut e i.castSucc).val :=
  (e.intervalBlock i).length

theorem word_vertex (i : Fin c.m) (k : Fin ((word e i).ell + 1)) :
    ∃ r : Fin (w.ell + 1), (chainCut e i.castSucc).val ≤ r.val ∧
      r.val ≤ (chainCut e i.succ).val ∧ w.j r = (c.pos i).emb ((word e i).j k) := by
  have h1 := Fin.le_def.mp (chainCut_mono e (Fin.castSucc_le_succ i))
  have h2 := (chainCut e i.succ).isLt
  have h3 := k.isLt
  have h4 := word_ell e i
  refine ⟨⟨(chainCut e i.castSucc).val + k.val, by omega⟩, by simp, by simp; omega, ?_⟩
  exact (word_j e i k _ rfl).symm

theorem vertex_word (i : Fin c.m) (v : Fin ((c.pos i).m + 1)) (r : Fin (w.ell + 1))
    (h : w.j r = (c.pos i).emb v) : ∃ k, (word e i).j k = v := by
  obtain ⟨s, hs, h2⟩ := pos_emb_val i v
  have h3 : e.ιj r = s := by
    apply c.j_mono.injective
    rw [e.j_comp, h, h2]
  have hv : v.val ≤ (c.a i.succ).val - (c.a i.castSucc).val := Nat.le_of_lt_succ v.isLt
  have hac := Fin.le_def.mp (c.a_mono (Fin.castSucc_le_succ i))
  have h4 : chainCut e i.castSucc ≤ r := by
    apply e.ιj_mono.le_iff_le.mp
    rw [ιj_chainCut, h3, Fin.le_def, hs]
    exact Nat.le_add_right _ _
  have h5 : r ≤ chainCut e i.succ := by
    apply e.ιj_mono.le_iff_le.mp
    rw [ιj_chainCut, h3, Fin.le_def, hs]
    omega
  have h6 := Fin.le_def.mp h4
  have h7 := Fin.le_def.mp h5
  have h8 := word_ell e i
  refine ⟨⟨r.val - (chainCut e i.castSucc).val, by omega⟩, ?_⟩
  apply (c.pos i).strict.injective
  rw [← h]
  exact word_j e i _ r (by simp; omega)

/-- The breakpoint of `c.factor i` placed in `t`. -/
def shift (i : Fin c.m) (x : Fin ((c.factor i).n + 1) × P.total) : Fin (t.n + 1) × P.total :=
  ((c.pos i).emb x.1, x.2)

theorem shift_inj (i : Fin c.m) : Function.Injective (shift (c := c) i) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext ((c.pos i).strict.injective h1) h2

theorem cut_succ (i : Fin c.m) : e.cut i.val = (e.ιa i.castSucc).val ∧
    e.cut (i.val + 1) = (e.ιa i.succ).val :=
  ⟨e.cut_at i.castSucc, e.cut_at i.succ⟩

theorem bp_word (i : Fin c.m) (k : Fin ((word e i).m + 1)) (r : Fin (w.m + 1))
    (hr : r.val = e.cut i.val + k.val) : bp w r = shift i (bp (word e i) k) := by
  have h1 := (e.intervalBlock i).breaks k r hr
  have h2 := (e.intervalBlock i).labels k r hr
  refine Prod.ext ?_ h2.symm
  show w.j (w.a r) = (c.pos i).emb ((word e i).j ((word e i).a k))
  exact (word_j e i _ _ h1.symm).symm

theorem word_m (i : Fin c.m) : (word e i).m = e.cut (i.val + 1) - e.cut i.val :=
  (e.intervalBlock i).size

theorem cut_le_m (i : ℕ) (hi : i < c.m) : e.cut (i + 1) ≤ w.m := by
  have h := (cut_succ e ⟨i, hi⟩).2
  have h2 := (e.ιa (⟨i, hi⟩ : Fin c.m).succ).isLt
  change e.cut (i + 1) = _ at h
  omega

theorem bp_block (i : Fin c.m) (k : Fin ((word e i).m + 1)) :
    ∃ r : Fin (w.m + 1), e.cut i.val ≤ r.val ∧ r.val ≤ e.cut (i.val + 1) ∧
      bp w r = shift i (bp (word e i) k) := by
  have h1 := cut_le_m e i.val i.isLt
  have h2 := word_m e i
  have h3 := e.cut_succ_le i.val
  have h4 := k.isLt
  refine ⟨⟨e.cut i.val + k.val, by omega⟩, by simp, by simp; omega, ?_⟩
  exact bp_word e i k _ rfl

theorem block_bp (i : Fin c.m) (r : Fin (w.m + 1)) (h1 : e.cut i.val ≤ r.val)
    (h2 : r.val ≤ e.cut (i.val + 1)) : ∃ k, bp w r = shift i (bp (word e i) k) := by
  have h3 := word_m e i
  refine ⟨⟨r.val - e.cut i.val, by omega⟩, bp_word e i _ r (by simp; omega)⟩

theorem cover_bp (r : Fin (w.m + 1)) :
    ∃ i : Fin c.m, e.cut i.val ≤ r.val ∧ r.val ≤ e.cut (i.val + 1) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_between e.cut e.cut_zero (m_pos c) (x := r.val)
    (by rw [e.cut_end]; exact Nat.le_of_lt_succ r.isLt)
  exact ⟨⟨i, hi⟩, h1, h2⟩

theorem cover_j (s : Fin (w.ell + 1)) : ∃ i : Fin c.m,
    (chainCut e i.castSucc).val ≤ s.val ∧ s.val ≤ (chainCut e i.succ).val := by
  let f : ℕ → ℕ := fun k => if h : k < c.m + 1 then (chainCut e ⟨k, h⟩).val else w.ell
  have hf : ∀ k : Fin (c.m + 1), f k.val = (chainCut e k).val := fun k => by
    simp only [f, dif_pos k.isLt]
  have h0 : f 0 = 0 := by
    have h := hf 0
    simp only [Fin.val_zero] at h
    rw [h, chainCut, e.ιa_first, w.a_first]
    rfl
  have hn : f c.m = w.ell := by
    have h := hf (Fin.last c.m)
    simp only [Fin.val_last] at h
    rw [h, chainCut, e.ιa_last, w.a_last]
    rfl
  obtain ⟨i, hi, h1, h2⟩ := exists_between f h0 (m_pos c) (x := s.val)
    (by rw [hn]; exact Nat.le_of_lt_succ s.isLt)
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · have h := hf (⟨i, hi⟩ : Fin c.m).castSucc
    change f i = _ at h
    omega
  · have h := hf (⟨i, hi⟩ : Fin c.m).succ
    change f (i + 1) = _ at h
    omega

end Blocks

/-! ## Order under a decomposition -/

section Order

variable {c w w' : FlowFactors t}

theorem word_mono (d : Coarsens w w') (e' : Coarsens w' c) (i : Fin c.m) :
    word (d.trans e') i ≤ word e' i := by
  apply le_of_sets
  · intro k
    obtain ⟨r, _, _, hr⟩ := word_vertex (d.trans e') i k
    exact vertex_word e' i _ (d.ιj r) (by rw [d.j_comp, hr])
  · intro k'
    obtain ⟨r, h1, h2, hr⟩ := bp_block e' i k'
    have hc1 := (cut_succ (d.trans e') i).1
    have hc2 := (cut_succ (d.trans e') i).2
    have hd1 := (cut_succ e' i).1
    have hd2 := (cut_succ e' i).2
    have l1 : d.ιa (e'.ιa i.castSucc) ≤ d.ιa r :=
      d.ιa_mono.monotone (Fin.le_def.mpr (by omega))
    have l2 : d.ιa r ≤ d.ιa (e'.ιa i.succ) :=
      d.ιa_mono.monotone (Fin.le_def.mpr (by omega))
    obtain ⟨k, hk⟩ := block_bp (d.trans e') i (d.ιa r)
      (by rw [hc1]; exact Fin.le_def.mp l1) (by rw [hc2]; exact Fin.le_def.mp l2)
    refine ⟨k, shift_inj i ?_⟩
    rw [← hk, ← hr, bp_coarsen]

theorem le_of_word (e : Coarsens w c) (e' : Coarsens w' c) (h : ∀ i, word e i ≤ word e' i) :
    w ≤ w' := by
  apply le_of_sets
  · intro s
    obtain ⟨i, h1, h2⟩ := cover_j e s
    obtain ⟨d⟩ := (le_def _ _).mp (h i)
    have h3 := word_ell e i
    obtain ⟨k, hk⟩ : ∃ k : Fin ((word e i).ell + 1),
        s.val = (chainCut e i.castSucc).val + k.val :=
      ⟨⟨s.val - (chainCut e i.castSucc).val, by omega⟩, by simp; omega⟩
    obtain ⟨r, _, _, hr⟩ := word_vertex e' i (d.ιj k)
    exact ⟨r, by rw [hr, d.j_comp, word_j e i k s hk]⟩
  · intro r'
    obtain ⟨i, h1, h2⟩ := cover_bp e' r'
    obtain ⟨d⟩ := (le_def _ _).mp (h i)
    obtain ⟨k', hk'⟩ := block_bp e' i r' h1 h2
    obtain ⟨r, _, _, hr⟩ := bp_block e i (d.ιa k')
    exact ⟨r, by rw [hr, hk', bp_coarsen]⟩

end Order

/-! ## Recognising the blocks of a glued decomposition -/

section Glue

variable {c w : FlowFactors t} (e : Coarsens w c)

theorem shared_vertex {i i' : Fin c.m} (h : i < i') (v : Fin ((c.pos i).m + 1))
    (v' : Fin ((c.pos i').m + 1)) (hv : (c.pos i).emb v = (c.pos i').emb v') :
    v = Fin.last _ ∧ v' = 0 := by
  obtain ⟨s, hs, h1⟩ := pos_emb_val i v
  obtain ⟨s', hs', h2⟩ := pos_emb_val i' v'
  have h3 : s = s' := c.j_mono.injective (by rw [← h1, ← h2, hv])
  have h4 := Fin.le_def.mp (c.a_mono (show i.succ ≤ i'.castSucc from
    Fin.le_def.mpr (by simp; exact h)))
  have h5 := Fin.le_def.mp (c.a_mono (Fin.castSucc_le_succ i))
  have h6 : (c.pos i).m = (c.a i.succ).val - (c.a i.castSucc).val := rfl
  have h7 := v.isLt
  have h8 : s.val = s'.val := by rw [h3]
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · simp only [Fin.val_last]; omega
  · simp only [Fin.val_zero]; omega

theorem word_bp_zero (i : Fin c.m) (y : FlowFactors (c.factor i)) :
    shift i (bp y 0) = bp c i.castSucc := by
  rw [bp_zero]
  refine Prod.ext ?_ (c.factor_p_total i)
  exact c.pos_first i

theorem word_bp_last (i : Fin c.m) (y : FlowFactors (c.factor i)) :
    shift i (bp y (Fin.last _)) = bp c i.succ := by
  rw [bp_last]
  refine Prod.ext ?_ (c.factor_q_total i)
  exact c.pos_last i

/-- A breakpoint of `w` which comes from the `i`-th block lies in the `i`-th range. -/
theorem range_of_shift (i : Fin c.m) (y : FlowFactors (c.factor i)) (k : Fin (y.m + 1))
    (r : Fin (w.m + 1)) (h : bp w r = shift i (bp y k)) :
    e.cut i.val ≤ r.val ∧ r.val ≤ e.cut (i.val + 1) := by
  have hc1 := (cut_succ e i).1
  have hc2 := (cut_succ e i).2
  have b0 : bp w (e.ιa i.castSucc) = shift i (bp y 0) := by
    rw [bp_coarsen, word_bp_zero]
  have b1 : bp w (e.ιa i.succ) = shift i (bp y (Fin.last _)) := by
    rw [bp_coarsen, word_bp_last]
  have vr : w.j (w.a r) = (c.pos i).emb (y.j (y.a k)) := congrArg Prod.fst h
  have v0 : w.j (w.a (e.ιa i.castSucc)) = (c.pos i).emb (y.j (y.a 0)) := congrArg Prod.fst b0
  have v1 : w.j (w.a (e.ιa i.succ)) = (c.pos i).emb (y.j (y.a (Fin.last _))) :=
    congrArg Prod.fst b1
  have ar : lact w r = lact y k := congrArg (fun z : Fin (t.n + 1) × P.total =>
    P.action z.2.1 z.2.2) h
  have a0 : lact w (e.ιa i.castSucc) = lact y 0 := congrArg (fun z : Fin (t.n + 1) × P.total =>
    P.action z.2.1 z.2.2) b0
  have a1 : lact w (e.ιa i.succ) = lact y (Fin.last _) :=
    congrArg (fun z : Fin (t.n + 1) × P.total => P.action z.2.1 z.2.2) b1
  constructor
  · rw [hc1]
    by_contra hn
    have hlt : r < e.ιa i.castSucc := Fin.lt_def.mpr (by omega)
    have m1 : w.a r ≤ w.a (e.ιa i.castSucc) := w.a_mono hlt.le
    have m2 : y.j (y.a 0) ≤ y.j (y.a k) := y.j_mono.monotone (y.a_mono (Fin.zero_le _))
    have m3 : w.j (w.a (e.ιa i.castSucc)) ≤ w.j (w.a r) := by
      rw [v0, vr]
      exact (c.pos i).strict.monotone m2
    have m4 : w.a r = w.a (e.ιa i.castSucc) := le_antisymm m1 (w.j_mono.le_iff_le.mp m3)
    have m5 : y.a 0 = y.a k := by
      apply y.j_mono.injective
      apply (c.pos i).strict.injective
      rw [← v0, ← vr, m4]
    have m6 := lact_le y (Fin.zero_le k) m5
    have m7 := lact_lt w hlt m4
    rw [ar, a0] at m7
    exact absurd m6 (not_le.mpr m7)
  · rw [hc2]
    by_contra hn
    have hlt : e.ιa i.succ < r := Fin.lt_def.mpr (by omega)
    have m1 : w.a (e.ιa i.succ) ≤ w.a r := w.a_mono hlt.le
    have m2 : y.j (y.a k) ≤ y.j (y.a (Fin.last _)) :=
      y.j_mono.monotone (y.a_mono (Fin.le_last _))
    have m3 : w.j (w.a r) ≤ w.j (w.a (e.ιa i.succ)) := by
      rw [v1, vr]
      exact (c.pos i).strict.monotone m2
    have m4 : w.a (e.ιa i.succ) = w.a r := le_antisymm m1 (w.j_mono.le_iff_le.mp m3)
    have m5 : y.a k = y.a (Fin.last _) := by
      apply y.j_mono.injective
      apply (c.pos i).strict.injective
      rw [← v1, ← vr, m4]
    have m6 := lact_le y (Fin.le_last k) m5
    have m7 := lact_lt w hlt m4
    rw [ar, a1] at m7
    exact absurd m6 (not_le.mpr m7)

/-- If the chain and breakpoints of `w` are the unions of those of the `y i`, then the
`y i` are the blocks of `w`. -/
theorem word_eq_of_sets (y : ∀ i : Fin c.m, FlowFactors (c.factor i))
    (vg : ∀ i k, ∃ r, w.j r = (c.pos i).emb ((y i).j k))
    (vg' : ∀ r, ∃ i k, w.j r = (c.pos i).emb ((y i).j k))
    (bg : ∀ i k, ∃ r, bp w r = shift i (bp (y i) k))
    (bg' : ∀ r, ∃ i k, bp w r = shift i (bp (y i) k)) (i : Fin c.m) : word e i = y i := by
  have vsub : ∀ i' k', ∀ v : Fin ((c.pos i).m + 1),
      (c.pos i).emb v = (c.pos i').emb ((y i').j k') → ∃ k, (y i).j k = v := by
    intro i' k' v h
    rcases lt_trichotomy i i' with h' | h' | h'
    · obtain ⟨h1, _⟩ := shared_vertex h' _ _ h
      exact ⟨Fin.last _, (y i).j_last.trans h1.symm⟩
    · subst h'
      exact ⟨k', ((c.pos i).strict.injective h).symm⟩
    · obtain ⟨_, h1⟩ := shared_vertex h' _ _ h.symm
      exact ⟨0, (y i).j_first.trans h1.symm⟩
  apply le_antisymm
  · apply le_of_sets
    · intro k
      obtain ⟨r, _, _, hr⟩ := word_vertex e i k
      obtain ⟨i', k', h⟩ := vg' r
      exact vsub i' k' _ (hr.symm.trans h)
    · intro k
      obtain ⟨r, hr⟩ := bg i k
      obtain ⟨h1, h2⟩ := range_of_shift e i (y i) k r hr
      obtain ⟨k₂, hk⟩ := block_bp e i r h1 h2
      exact ⟨k₂, shift_inj i (hk.symm.trans hr)⟩
  · apply le_of_sets
    · intro k
      obtain ⟨r, hr⟩ := vg i k
      exact vertex_word e i _ r hr
    · intro k
      obtain ⟨r, h1, h2, hr⟩ := bp_block e i k
      obtain ⟨i', k', h⟩ := bg' r
      have h' : shift i (bp (word e i) k) = shift i' (bp (y i') k') := hr.symm.trans h
      obtain ⟨h3, h4⟩ := range_of_shift e i' (y i') k' r h
      rcases lt_trichotomy i i' with hi | hi | hi
      · have hle : e.cut (i.val + 1) ≤ e.cut i'.val :=
          monotone_nat_of_le_succ e.cut_succ_le (show i.val + 1 ≤ i'.val from hi)
        have hr' : r = e.ιa i.succ := by
          apply Fin.ext
          rw [← (cut_succ e i).2]
          omega
        refine ⟨Fin.last _, shift_inj i ?_⟩
        rw [word_bp_last, ← hr, hr', bp_coarsen]
      · subst hi
        exact ⟨k', (shift_inj i h').symm⟩
      · have hle : e.cut (i'.val + 1) ≤ e.cut i.val :=
          monotone_nat_of_le_succ e.cut_succ_le (show i'.val + 1 ≤ i.val from hi)
        have hr' : r = e.ιa i.castSucc := by
          apply Fin.ext
          rw [← (cut_succ e i).1]
          omega
        refine ⟨0, shift_inj i ?_⟩
        rw [word_bp_zero, ← hr, hr', bp_coarsen]

end Glue

/-! ## Faces and products -/

/-- Every family of decompositions of the factors of `c` is realised below `c`. -/
def Gluable (c : FlowFactors t) : Prop :=
  ∀ y : ∀ i : Fin c.m, FlowFactors (c.factor i), ∃ (w : FlowFactors t) (e : Coarsens w c),
    ∀ i, word e i = y i

section Face

variable (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)

/-- The codimension-one stratum which omits the vertex `k`. -/
def faceStratum : FlowFactors t := insertVertex t k h0 hn (FlowFactors.top (t.omit k h0 hn))

theorem faceStratum_factor (i : Fin (faceStratum k h0 hn).m) :
    (faceStratum k h0 hn).factor i = t.omit k h0 hn :=
  (insertVertex_factor_eq t k h0 hn (FlowFactors.top (t.omit k h0 hn)) i).trans
    (FlowFactors.top_factor _ _)

theorem faceStratum_pos (i : Fin (faceStratum k h0 hn).m)
    (v : Fin (((faceStratum k h0 hn).pos i).m + 1)) :
    (((faceStratum k h0 hn).pos i).emb v).val =
      if v.val < k.val then v.val else v.val + 1 := by
  obtain ⟨s, hs, h1⟩ := pos_emb_val i v
  have hi : i.val = 0 := by
    have h : (faceStratum k h0 hn).m = 1 := rfl
    have := i.isLt
    omega
  have h2 : ((faceStratum k h0 hn).a i.castSucc).val = 0 := by
    have e : i.castSucc = 0 := Fin.ext hi
    rw [e, (faceStratum k h0 hn).a_first]
    rfl
  rw [h2, Nat.zero_add] at hs
  rw [h1]
  refine (ProdFaceAux.insertVertex_j_val t k h0 hn (FlowFactors.top (t.omit k h0 hn)) s).trans ?_
  show (if s.val < k.val then s.val else s.val + 1) = _
  rw [hs]

theorem faceStratum_gluable : Gluable (faceStratum k h0 hn) := by
  intro y
  have hm : (faceStratum k h0 hn).m = 1 := rfl
  let i0 : Fin (faceStratum k h0 hn).m := ⟨0, by omega⟩
  have hX : t.omit k h0 hn = (faceStratum k h0 hn).factor i0 :=
    (faceStratum_factor k h0 hn i0).symm
  let y' : FlowFactors (t.omit k h0 hn) := cast (congrArg FlowFactors hX.symm) (y i0)
  let w := insertVertex t k h0 hn y'
  have hw : w ≤ faceStratum k h0 hn :=
    insertVertex_mono (FlowFactors.le_top y')
  obtain ⟨e⟩ := (le_def _ _).mp hw
  refine ⟨w, e, ?_⟩
  have hell : w.ell = (y i0).ell := insertC_ell t k h0 hn hX (y i0)
  have hmm : w.m = (y i0).m := insertC_m t k h0 hn hX (y i0)
  have vert : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i0).ell + 1)), r.val = r'.val →
      w.j r = ((faceStratum k h0 hn).pos i0).emb ((y i0).j r') := by
    intro r r' h
    apply Fin.ext
    rw [faceStratum_pos]
    rcases insertC_j t k h0 hn hX (y i0) r r' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h2]; exact h1
    · rw [if_neg (not_lt.mpr h2)]; exact h1
  have brk : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i0).m + 1)), r.val = r'.val →
      bp w r = shift i0 (bp (y i0) r') := by
    intro r r' h
    refine Prod.ext ?_ (insertC_label t k h0 hn hX (y i0) r r' h)
    exact vert _ _ (insertC_a t k h0 hn hX (y i0) r r' h)
  have hi : ∀ i : Fin (faceStratum k h0 hn).m, i = i0 := fun i =>
    Fin.ext (by have := i.isLt; show i.val = 0; omega)
  intro i
  refine word_eq_of_sets e y ?_ ?_ ?_ ?_ i
  · intro i k'
    obtain rfl := hi i
    exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, vert _ _ rfl⟩
  · intro r
    exact ⟨i0, ⟨r.val, by have := r.isLt; omega⟩, vert _ _ rfl⟩
  · intro i k'
    obtain rfl := hi i
    exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, brk _ _ rfl⟩
  · intro r
    exact ⟨i0, ⟨r.val, by have := r.isLt; omega⟩, brk _ _ rfl⟩

end Face

section Product

variable (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)

/-- The codimension-one stratum which breaks at the vertex `k` with the generator `q`. -/
def prodStratum : FlowFactors t :=
  concat t k q hl hr (FlowFactors.top (t.left k q hl)) (FlowFactors.top (t.right k q hr))

theorem prodStratum_m : (prodStratum k q hl hr).m = 2 := rfl

theorem prodStratum_j (s : Fin ((prodStratum k q hl hr).ell + 1)) :
    ((prodStratum k q hl hr).j s).val = s.val := by
  have hA : (FlowFactors.top (t.left k q hl)).ell = k.val := rfl
  have hB : (FlowFactors.top (t.right k q hr)).ell = t.n - k.val := rfl
  have hs := s.isLt
  have hell : (prodStratum k q hl hr).ell = k.val + (t.n - k.val) := rfl
  by_cases h : s.val ≤ k.val
  · have := concatC_j_left t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
      (FlowFactors.top (t.right k q hr)) s ⟨s.val, by omega⟩ rfl
    exact this
  · have := concatC_j_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
      (FlowFactors.top (t.right k q hr)) s ⟨s.val - k.val, by omega⟩ (by simp; omega)
    refine this.trans ?_
    show k.val + (s.val - k.val) = s.val
    omega

theorem prodStratum_pos (i : Fin (prodStratum k q hl hr).m)
    (v : Fin (((prodStratum k q hl hr).pos i).m + 1)) :
    (((prodStratum k q hl hr).pos i).emb v).val =
      ((prodStratum k q hl hr).a i.castSucc).val + v.val := by
  obtain ⟨s, hs, h1⟩ := pos_emb_val i v
  rw [h1, prodStratum_j, hs]

theorem prodStratum_gluable : Gluable (prodStratum k q hl hr) := by
  intro y
  have hm : (prodStratum k q hl hr).m = 2 := rfl
  let i0 : Fin (prodStratum k q hl hr).m := ⟨0, by omega⟩
  let i1 : Fin (prodStratum k q hl hr).m := ⟨1, by omega⟩
  have hA : t.left k q hl = (prodStratum k q hl hr).factor i0 :=
    ((concat_factor_left t k q hl hr (FlowFactors.top _) (FlowFactors.top _) i0 ⟨0, Nat.one_pos⟩
      rfl).trans (FlowFactors.top_factor _ _)).symm
  have hB : t.right k q hr = (prodStratum k q hl hr).factor i1 :=
    ((concat_factor_right t k q hl hr (FlowFactors.top _) (FlowFactors.top _) i1 ⟨0, Nat.one_pos⟩
      rfl).trans (FlowFactors.top_factor _ _)).symm
  let y0 : FlowFactors (t.left k q hl) := cast (congrArg FlowFactors hA.symm) (y i0)
  let y1 : FlowFactors (t.right k q hr) := cast (congrArg FlowFactors hB.symm) (y i1)
  let w := concat t k q hl hr y0 y1
  have hw : w ≤ prodStratum k q hl hr :=
    concat_mono (FlowFactors.le_top y0) (FlowFactors.le_top y1)
  obtain ⟨e⟩ := (le_def _ _).mp hw
  refine ⟨w, e, ?_⟩
  have hell : w.ell = (y i0).ell + (y i1).ell := concatC_ell t k q hl hr hA hB (y i0) (y i1)
  have hmm : w.m = (y i0).m + (y i1).m := concatC_m t k q hl hr hA hB (y i0) (y i1)
  have ha0 : ((prodStratum k q hl hr).a i0.castSucc).val = 0 := by
    have e0 : i0.castSucc = 0 := rfl
    rw [e0, (prodStratum k q hl hr).a_first]
    rfl
  have ha1 : ((prodStratum k q hl hr).a i1.castSucc).val = k.val := by
    have := concatC_a_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
      (FlowFactors.top (t.right k q hr)) i1.castSucc 0 rfl
    refine this.trans ?_
    rw [(FlowFactors.top (t.right k q hr)).a_first]
    rfl
  have vert0 : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i0).ell + 1)), r.val = r'.val →
      w.j r = ((prodStratum k q hl hr).pos i0).emb ((y i0).j r') := by
    intro r r' h
    apply Fin.ext
    rw [prodStratum_pos, ha0, Nat.zero_add]
    exact concatC_j_left t k q hl hr hA hB (y i0) (y i1) r r' h
  have vert1 : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i1).ell + 1)),
      r.val = (y i0).ell + r'.val →
      w.j r = ((prodStratum k q hl hr).pos i1).emb ((y i1).j r') := by
    intro r r' h
    apply Fin.ext
    rw [prodStratum_pos, ha1]
    exact concatC_j_right t k q hl hr hA hB (y i0) (y i1) r r' h
  have brk0 : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i0).m + 1)), r.val = r'.val →
      bp w r = shift i0 (bp (y i0) r') := by
    intro r r' h
    refine Prod.ext ?_ (concatC_label_left t k q hl hr hA hB (y i0) (y i1) r r' h)
    exact vert0 _ _ (concatC_a_left t k q hl hr hA hB (y i0) (y i1) r r' h)
  have brk1 : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i1).m + 1)), r.val = (y i0).m + r'.val →
      bp w r = shift i1 (bp (y i1) r') := by
    intro r r' h
    refine Prod.ext ?_ (concatC_label_right t k q hl hr hA hB (y i0) (y i1) r r' h)
    exact vert1 _ _ (concatC_a_right t k q hl hr hA hB (y i0) (y i1) r r' h)
  have hi : ∀ i : Fin (prodStratum k q hl hr).m, i = i0 ∨ i = i1 := fun i => by
    have h2 := i.isLt
    rcases Nat.eq_zero_or_pos i.val with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (show i.val = 1 by omega))
  intro i
  refine word_eq_of_sets e y ?_ ?_ ?_ ?_ i
  · intro i k'
    rcases hi i with rfl | rfl
    · exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, vert0 _ _ rfl⟩
    · exact ⟨⟨(y i0).ell + k'.val, by have := k'.isLt; omega⟩, vert1 _ _ rfl⟩
  · intro r
    have := r.isLt
    by_cases h : r.val ≤ (y i0).ell
    · exact ⟨i0, ⟨r.val, by omega⟩, vert0 _ _ rfl⟩
    · exact ⟨i1, ⟨r.val - (y i0).ell, by omega⟩, vert1 _ _ (by simp; omega)⟩
  · intro i k'
    rcases hi i with rfl | rfl
    · exact ⟨⟨k'.val, by have := k'.isLt; omega⟩, brk0 _ _ rfl⟩
    · exact ⟨⟨(y i0).m + k'.val, by have := k'.isLt; omega⟩, brk1 _ _ rfl⟩
  · intro r
    have := r.isLt
    by_cases h : r.val ≤ (y i0).m
    · exact ⟨i0, ⟨r.val, by omega⟩, brk0 _ _ rfl⟩
    · exact ⟨i1, ⟨r.val - (y i0).m, by omega⟩, brk1 _ _ (by simp; omega)⟩

end Product

/-- Every decomposition other than the trivial one lies below a face or product stratum. -/
theorem exists_stratum (x : FlowFactors t) (hx : x ≠ FlowFactors.top t) :
    ∃ c : FlowFactors t, x ≤ c ∧ c.codim ≠ 0 ∧ (c.m = 1 ∨ c.m = 2) ∧ Gluable c := by
  have hc : x.codim ≠ 0 := fun h => hx ((codim_eq_zero_iff x).mp h)
  have hell := FlowFactors.ell_le x
  rcases lt_or_eq_of_le hell with h | h
  · -- a chain vertex is missing
    obtain ⟨k, hk⟩ : ∃ k : Fin (t.n + 1), ∀ s, x.j s ≠ k := by
      by_contra hall
      push_neg at hall
      have hsurj : Function.Surjective x.j := hall
      have := Fintype.card_le_of_surjective x.j hsurj
      simp at this
      omega
    have h0 : 0 < k.val := by
      rcases Nat.eq_zero_or_pos k.val with e | e
      · exact absurd (x.j_first.trans (Fin.ext e.symm)) (hk 0)
      · exact e
    have hn : k.val < t.n := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with e | e
      · exact e
      · exact absurd (x.j_last.trans (Fin.ext (by simp [e]))) (hk (Fin.last _))
    refine ⟨faceStratum k h0 hn, ?_, ?_, Or.inl rfl, faceStratum_gluable k h0 hn⟩
    · apply le_of_sets
      · intro s
        have hne := hk s
        obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hne
        have hv' : v.val < t.n := by
          have := v.isLt
          omega
        refine ⟨⟨v.val, by show v.val < t.n - 1 + 1; omega⟩, ?_⟩
        rw [← hv]
        rfl
      · intro i'
        have hm : (faceStratum k h0 hn).m = 1 := rfl
        have hi' := i'.isLt
        rcases Nat.eq_zero_or_pos i'.val with e | e
        · obtain rfl : i' = 0 := Fin.ext e
          exact ⟨0, (bp_zero x).trans (bp_zero _).symm⟩
        · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
          exact ⟨Fin.last _, (bp_last x).trans (bp_last _).symm⟩
    · intro h2
      have h3 : (faceStratum k h0 hn).ell = t.n - 1 := rfl
      have h4 : (faceStratum k h0 hn).m = 1 := rfl
      unfold FlowFactors.codim at h2
      omega
  · -- the chain is full, so there is a breakpoint
    have hm : 1 < x.m := by
      have h1 := m_pos x
      unfold FlowFactors.codim at hc
      omega
    let i1 : Fin (x.m + 1) := ⟨1, by omega⟩
    let k : Fin (t.n + 1) := x.j (x.a i1)
    let q : P.gen (Z.vertexAt t.σ k) := x.label i1
    have hl : 0 < k.val ∨ P.action _ t.p < P.action _ q := by
      rcases Nat.eq_zero_or_pos k.val with e | e
      · right
        have ha : x.a 0 = x.a i1 := by
          apply x.j_mono.injective
          rw [x.a_first, x.j_first]
          exact (Fin.ext e : k = 0).symm
        have := lact_lt x (i := 0) (i' := i1) (Fin.lt_def.mpr (by simp [i1])) ha
        have h0 : lact x 0 = P.action _ t.p :=
          congrArg (fun z : P.total => P.action z.1 z.2) x.label_first
        rw [h0] at this
        exact this
      · exact Or.inl e
    have hr : k.val < t.n ∨ P.action _ q < P.action _ t.q := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with e | e
      · exact Or.inl e
      · right
        have ha : x.a i1 = x.a (Fin.last x.m) := by
          apply x.j_mono.injective
          rw [x.a_last, x.j_last]
          exact Fin.ext (by simpa using e)
        have := lact_lt x (i := i1) (i' := Fin.last x.m)
          (Fin.lt_def.mpr (by simp [i1]; omega)) ha
        have h0 : lact x (Fin.last x.m) = P.action _ t.q :=
          congrArg (fun z : P.total => P.action z.1 z.2) x.label_last
        rw [h0] at this
        exact this
    refine ⟨prodStratum k q hl hr, ?_, ?_, Or.inr rfl, prodStratum_gluable k q hl hr⟩
    · apply le_of_sets
      · intro s
        have hs : (x.j s).val < (prodStratum k q hl hr).ell + 1 := by
          show (x.j s).val < k.val + (t.n - k.val) + 1
          have := (x.j s).isLt
          have := k.isLt
          omega
        exact ⟨⟨(x.j s).val, hs⟩, Fin.ext (prodStratum_j k q hl hr _)⟩
      · intro i'
        have hm2 : (prodStratum k q hl hr).m = 2 := rfl
        have hi' := i'.isLt
        rcases Nat.eq_zero_or_pos i'.val with e | e
        · obtain rfl : i' = 0 := Fin.ext e
          exact ⟨0, (bp_zero x).trans (bp_zero _).symm⟩
        rcases lt_or_eq_of_le (show i'.val ≤ 2 by omega) with e' | e'
        · have e1 : i' = ⟨1, by omega⟩ := Fin.ext (by show i'.val = 1; omega)
          refine ⟨i1, ?_⟩
          rw [e1]
          have hA : (prodStratum k q hl hr).m = 1 + 1 := rfl
          have h1 := concatC_a_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
            (FlowFactors.top (t.right k q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
          have h2 := concatC_label_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
            (FlowFactors.top (t.right k q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
          have h3 : ((prodStratum k q hl hr).a ⟨1, show 1 < 3 by omega⟩).val = k.val := by
            refine h1.trans ?_
            rw [(FlowFactors.top (t.right k q hr)).a_first]
            rfl
          refine Prod.ext ?_ ?_
          · exact Fin.ext ((prodStratum_j k q hl hr _).trans h3).symm
          · exact (h2.trans (((FlowFactors.top (t.right k q hr)).label_first).trans
              (t.right_p_total k q hr))).symm
        · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
          exact ⟨Fin.last _, (bp_last x).trans (bp_last _).symm⟩
    · intro h2
      unfold FlowFactors.codim at h2
      have h4 : (prodStratum k q hl hr).m = 2 := rfl
      omega

end ImplicitAtlas.Full.FA.CofibrantExists
end
