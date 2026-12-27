/-
XT3_FLOER_AUG_PROD_INPUT support: the product of strata reflects the order.

Pardon, arXiv:1309.2370v6, Definition 7.1.7.  The order on the decompositions of (7.1.6) is
"obtained by applying product and face maps".  Two decompositions concatenated at the same
generator `(k, q)` are compared factor by factor, because a breakpoint of a decomposition is
determined by its position in the chain together with its generator, so the junction breakpoint
of the coarser concatenation comes from the junction breakpoint of the finer one.
-/
import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat
import ImplicitAtlas.Impl.Full.FA.CornerAtlas.Slots

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdInput

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors ImplicitAtlas.Full.FA.FlowFactors.Join

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {t : FlowTriple P}

/-- Breakpoints over the same chain position have strictly increasing action. -/
theorem action_lt_of_cut_eq (u : FlowFactors t) {i i' : Fin (u.m + 1)} (h : i < i')
    (e : u.a i = u.a i') : P.action _ (u.label i) < P.action _ (u.label i') := by
  have key : ∀ (n : ℕ) (hn : n < u.m + 1), i.val < n → u.a i = u.a ⟨n, hn⟩ →
      P.action _ (u.label i) < P.action _ (u.label ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _ h0; omega
    | succ n ih =>
      intro hn hin en1
      have hn' : n < u.m + 1 := by omega
      have hnm : n < u.m := by omega
      have h1 : u.a i ≤ u.a ⟨n, hn'⟩ := u.a_mono (Fin.le_def.mpr (show i.val ≤ n by omega))
      have h2 : u.a ⟨n, hn'⟩ ≤ u.a ⟨n + 1, hn⟩ :=
        u.a_mono (Fin.le_def.mpr (show n ≤ n + 1 by omega))
      have en : u.a i = u.a ⟨n, hn'⟩ := le_antisymm h1 (h2.trans en1.ge)
      have step : P.action _ (u.label ⟨n, hn'⟩) < P.action _ (u.label ⟨n + 1, hn⟩) := by
        rcases u.admissible ⟨n, hnm⟩ with c | c
        · exact absurd (en.symm.trans en1) (ne_of_lt c)
        · exact c
      rcases Nat.lt_or_ge i.val n with hi | hi
      · exact (ih hn' hi en).trans step
      · have hi' : i = ⟨n, hn'⟩ := Fin.ext (show i.val = n by omega)
        rw [hi']
        exact step
  exact key i'.val i'.isLt h e

/-- A breakpoint is determined by its chain position and its generator. -/
theorem breakpoint_unique (u : FlowFactors t) {i i' : Fin (u.m + 1)}
    (hl : (⟨_, u.label i⟩ : P.total) = ⟨_, u.label i'⟩) (e : u.a i = u.a i') : i = i' := by
  have h := congrArg (fun x : P.total => P.action x.1 x.2) hl
  rcases lt_trichotomy i i' with c | c | c
  · exact absurd h (ne_of_lt (action_lt_of_cut_eq u c e))
  · exact c
  · exact absurd h.symm (ne_of_lt (action_lt_of_cut_eq u c e.symm))

set_option maxHeartbeats 8000000 in
-- the breakpoint and chain indices of `concat` are unfolded in dependent types
/-- Concatenation at a fixed generator reflects the order. -/
theorem le_of_concat_le (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    {a a' : FlowFactors (t.left k q hl)} {b b' : FlowFactors (t.right k q hr)}
    (h : concat t k q hl hr a b ≤ concat t k q hl hr a' b') : a ≤ a' ∧ b ≤ b' := by
  obtain ⟨c⟩ := (le_def _ _).mp h
  have bl : a.ell < a.ell + b.ell + 1 := by omega
  have bl' : a'.ell < a'.ell + b'.ell + 1 := by omega
  have bm : a.m < a.m + b.m + 1 := by omega
  have bm' : a'.m < a'.m + b'.m + 1 := by omega
  -- the junction of the chains
  have hJ : (concat t k q hl hr a b).j ⟨a.ell, bl⟩ =
      (concat t k q hl hr a' b').j ⟨a'.ell, bl'⟩ := by
    have e1 : (concat t k q hl hr a b).j ⟨a.ell, bl⟩ = (leftPos k).emb (a.j (Fin.last a.ell)) :=
      chainL t k q hl hr a b ⟨a.ell, bl⟩ (Fin.last a.ell) rfl
    have e2 : (concat t k q hl hr a' b').j ⟨a'.ell, bl'⟩ =
        (leftPos k).emb (a'.j (Fin.last a'.ell)) :=
      chainL t k q hl hr a' b' ⟨a'.ell, bl'⟩ (Fin.last a'.ell) rfl
    rw [e1, e2, a.j_last, a'.j_last]
  have hι : c.ιj ⟨a.ell, bl⟩ = ⟨a'.ell, bl'⟩ :=
    (concat t k q hl hr a' b').j_mono.injective ((c.j_comp _).trans hJ)
  -- the junction breakpoint
  have hcut : (concat t k q hl hr a' b').a ⟨a'.m, bm'⟩ = ⟨a'.ell, bl'⟩ := by
    have e1 : (concat t k q hl hr a' b').a ⟨a'.m, bm'⟩ = incl b'.ell (a'.a (Fin.last a'.m)) :=
      cutsL t k q hl hr a' b' ⟨a'.m, bm'⟩ (Fin.last a'.m) rfl
    rw [e1, a'.a_last]
    rfl
  have hcut0 : (concat t k q hl hr a b).a ⟨a.m, bm⟩ = ⟨a.ell, bl⟩ := by
    have e1 : (concat t k q hl hr a b).a ⟨a.m, bm⟩ = incl b.ell (a.a (Fin.last a.m)) :=
      cutsL t k q hl hr a b ⟨a.m, bm⟩ (Fin.last a.m) rfl
    rw [e1, a.a_last]
    rfl
  have hcut1 : (concat t k q hl hr a b).a (c.ιa ⟨a'.m, bm'⟩) = ⟨a.ell, bl⟩ :=
    c.ιj_mono.injective (((c.a_comp ⟨a'.m, bm'⟩).symm.trans hcut).trans hι.symm)
  have htag : ∀ (x y : FlowFactors (t.left k q hl)) (z : FlowFactors (t.right k q hr))
      (w : FlowFactors (t.right k q hr)) (i : Fin (x.m + z.m + 1)) (j : Fin (x.m + 1)),
      i.val = j.val → (⟨_, (concat t k q hl hr x z).label i⟩ : P.total) = ⟨_, x.label j⟩ :=
    fun x _ z _ i j e => (lab_total t k q hl hr x z i).trans (tagsL t k q hl hr x z i j e)
  have htagR : ∀ (x : FlowFactors (t.left k q hl)) (z : FlowFactors (t.right k q hr))
      (i : Fin (x.m + z.m + 1)) (j : Fin (z.m + 1)),
      i.val = x.m + j.val → (⟨_, (concat t k q hl hr x z).label i⟩ : P.total) = ⟨_, z.label j⟩ :=
    fun x z i j e => (lab_total t k q hl hr x z i).trans (tagsR t k q hl hr x z i j e)
  have hιa : c.ιa ⟨a'.m, bm'⟩ = ⟨a.m, bm⟩ := by
    refine breakpoint_unique (concat t k q hl hr a b) ?_ (hcut1.trans hcut0.symm)
    refine (c.label_comp ⟨a'.m, bm'⟩).symm.trans ?_
    refine (htag a' a b' b ⟨a'.m, bm'⟩ (Fin.last a'.m) rfl).trans ?_
    refine Eq.trans ?_ (htag a a b b ⟨a.m, bm⟩ (Fin.last a.m) rfl).symm
    exact (a'.label_last.trans (t.left_q_total k q hl)).trans
      (a.label_last.trans (t.left_q_total k q hl)).symm
  -- bounds for the two halves
  have A1 : ∀ (i : ℕ) (hi : i < a'.m + 1),
      (c.ιa ⟨i, show i < a'.m + b'.m + 1 by omega⟩).val ≤ a.m := by
    intro i hi
    have hle : (⟨i, show i < a'.m + b'.m + 1 by omega⟩ : Fin (a'.m + b'.m + 1)) ≤ ⟨a'.m, bm'⟩ :=
      Fin.le_def.mpr (show i ≤ a'.m by omega)
    have := Fin.le_def.mp (c.ιa_mono.monotone hle)
    exact this.trans (congrArg Fin.val hιa).le
  have A2 : ∀ (x : ℕ) (hx : x < a.ell + 1),
      (c.ιj ⟨x, show x < a.ell + b.ell + 1 by omega⟩).val ≤ a'.ell := by
    intro x hx
    have hle : (⟨x, show x < a.ell + b.ell + 1 by omega⟩ : Fin (a.ell + b.ell + 1)) ≤
        ⟨a.ell, bl⟩ := Fin.le_def.mpr (show x ≤ a.ell by omega)
    have := Fin.le_def.mp (c.ιj_mono.monotone hle)
    exact this.trans (congrArg Fin.val hι).le
  have B1 : ∀ (i : ℕ) (hi : i < b'.m + 1),
      a.m ≤ (c.ιa ⟨a'.m + i, show a'.m + i < a'.m + b'.m + 1 by omega⟩).val := by
    intro i hi
    have hle : (⟨a'.m, bm'⟩ : Fin (a'.m + b'.m + 1)) ≤
        ⟨a'.m + i, show a'.m + i < a'.m + b'.m + 1 by omega⟩ :=
      Fin.le_def.mpr (show a'.m ≤ a'.m + i by omega)
    have := Fin.le_def.mp (c.ιa_mono.monotone hle)
    exact (congrArg Fin.val hιa).ge.trans this
  have B2 : ∀ (x : ℕ) (hx : x < b.ell + 1),
      a'.ell ≤ (c.ιj ⟨a.ell + x, show a.ell + x < a.ell + b.ell + 1 by omega⟩).val := by
    intro x hx
    have hle : (⟨a.ell, bl⟩ : Fin (a.ell + b.ell + 1)) ≤
        ⟨a.ell + x, show a.ell + x < a.ell + b.ell + 1 by omega⟩ :=
      Fin.le_def.mpr (show a.ell ≤ a.ell + x by omega)
    have := Fin.le_def.mp (c.ιj_mono.monotone hle)
    exact (congrArg Fin.val hι).ge.trans this
  have U1 : ∀ i : Fin (a'.m + b'.m + 1), (c.ιa i).val < a.m + b.m + 1 := fun i => (c.ιa i).isLt
  have U2 : ∀ x : Fin (a.ell + b.ell + 1), (c.ιj x).val < a'.ell + b'.ell + 1 :=
    fun x => (c.ιj x).isLt
  have m1 : (concat t k q hl hr a b).m = a.m + b.m := rfl
  have m2 : (concat t k q hl hr a' b').m = a'.m + b'.m := rfl
  have l1 : (concat t k q hl hr a b).ell = a.ell + b.ell := rfl
  have l2 : (concat t k q hl hr a' b').ell = a'.ell + b'.ell := rfl
  constructor
  · refine (le_def _ _).mpr ⟨{
      ιa := fun i => ⟨(c.ιa ⟨i.val, by omega⟩).val, Nat.lt_succ_of_le (A1 i.val i.isLt)⟩
      ιa_mono := fun i i' hi => by
        exact Fin.lt_def.mpr (Fin.lt_def.mp (c.ιa_mono (Fin.lt_def.mpr (Fin.lt_def.mp hi))))
      ιa_first := by
        apply Fin.ext
        exact (congrArg Fin.val c.ιa_first :)
      ιa_last := by
        apply Fin.ext
        exact (congrArg Fin.val hιa :)
      ιj := fun x => ⟨(c.ιj ⟨x.val, by omega⟩).val, Nat.lt_succ_of_le (A2 x.val x.isLt)⟩
      ιj_mono := fun x x' hx => by
        exact Fin.lt_def.mpr (Fin.lt_def.mp (c.ιj_mono (Fin.lt_def.mpr (Fin.lt_def.mp hx))))
      j_comp := fun x => ?_
      a_comp := fun i => ?_
      label_comp := fun i => ?_ }⟩
    · have bx : x.val < a.ell + b.ell + 1 := by omega
      have e1 : (concat t k q hl hr a' b').j (c.ιj ⟨x.val, bx⟩) =
          (leftPos k).emb (a'.j ⟨(c.ιj ⟨x.val, bx⟩).val, Nat.lt_succ_of_le (A2 x.val x.isLt)⟩) :=
        chainL t k q hl hr a' b' _ _ rfl
      have e2 : (concat t k q hl hr a b).j ⟨x.val, bx⟩ = (leftPos k).emb (a.j x) :=
        chainL t k q hl hr a b _ x rfl
      exact (leftPos k).strict.injective (e1.symm.trans ((c.j_comp _).trans e2))
    · have bi : i.val < a'.m + b'.m + 1 := by omega
      obtain ⟨v, hv⟩ : ∃ v : Fin (a.m + 1), v.val = (c.ιa ⟨i.val, bi⟩).val :=
        ⟨⟨_, Nat.lt_succ_of_le (A1 i.val i.isLt)⟩, rfl⟩
      have e1 : (concat t k q hl hr a' b').a ⟨i.val, bi⟩ = incl b'.ell (a'.a i) :=
        cutsL t k q hl hr a' b' _ i rfl
      have e2 : (concat t k q hl hr a b).a (c.ιa ⟨i.val, bi⟩) = incl b.ell (a.a v) :=
        cutsL t k q hl hr a b _ v hv.symm
      have h3 := (e1.symm.trans (c.a_comp ⟨i.val, bi⟩)).trans (congrArg c.ιj e2)
      have h4 : (a'.a i).val = (c.ιj (incl b.ell (a.a v))).val := congrArg Fin.val h3
      have hv' : (⟨(c.ιa ⟨i.val, bi⟩).val, Nat.lt_succ_of_le (A1 i.val i.isLt)⟩ : Fin (a.m + 1)) =
          v := Fin.ext hv.symm
      refine Fin.ext ?_
      dsimp only
      rw [hv']
      exact h4
    · have bi : i.val < a'.m + b'.m + 1 := by omega
      exact ((htag a' a b' b ⟨i.val, bi⟩ i rfl).symm.trans (c.label_comp ⟨i.val, bi⟩)).trans
        (htag a a b b (c.ιa ⟨i.val, bi⟩)
          ⟨(c.ιa ⟨i.val, bi⟩).val, Nat.lt_succ_of_le (A1 i.val i.isLt)⟩ rfl)
  · refine (le_def _ _).mpr ⟨{
      ιa := fun i => ⟨(c.ιa ⟨a'.m + i.val, by omega⟩).val - a.m, by
        have := U1 ⟨a'.m + i.val, by omega⟩
        omega⟩
      ιa_mono := fun i i' hi => by
        have h1 := Fin.lt_def.mp (c.ιa_mono (show (⟨a'.m + i.val, by omega⟩ :
          Fin (a'.m + b'.m + 1)) < ⟨a'.m + i'.val, by omega⟩ from
          Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hi) _)))
        have h2 := B1 i.val i.isLt
        refine Fin.lt_def.mpr ?_
        dsimp only
        omega
      ιa_first := Fin.ext (by
        have h1 : (c.ιa ⟨a'.m + 0, by omega⟩).val = a.m := congrArg Fin.val hιa
        show (c.ιa ⟨a'.m + 0, _⟩).val - a.m = 0
        omega)
      ιa_last := Fin.ext (by
        have h1 : (c.ιa ⟨a'.m + b'.m, by omega⟩).val = a.m + b.m := congrArg Fin.val c.ιa_last
        show (c.ιa ⟨a'.m + b'.m, _⟩).val - a.m = b.m
        omega)
      ιj := fun x => ⟨(c.ιj ⟨a.ell + x.val, by omega⟩).val - a'.ell, by
        have := U2 ⟨a.ell + x.val, by omega⟩
        omega⟩
      ιj_mono := fun x x' hx => by
        have h1 := Fin.lt_def.mp (c.ιj_mono (show (⟨a.ell + x.val, by omega⟩ :
          Fin (a.ell + b.ell + 1)) < ⟨a.ell + x'.val, by omega⟩ from
          Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hx) _)))
        have h2 := B2 x.val x.isLt
        refine Fin.lt_def.mpr ?_
        dsimp only
        omega
      j_comp := fun x => ?_
      a_comp := fun i => ?_
      label_comp := fun i => ?_ }⟩
    · have bx : a.ell + x.val < a.ell + b.ell + 1 := by omega
      have h2 := B2 x.val x.isLt
      have h3 := U2 ⟨a.ell + x.val, bx⟩
      obtain ⟨w, hw⟩ : ∃ w : Fin (b'.ell + 1),
          w.val = (c.ιj ⟨a.ell + x.val, bx⟩).val - a'.ell := ⟨⟨_, by omega⟩, rfl⟩
      have e1 : (concat t k q hl hr a' b').j (c.ιj ⟨a.ell + x.val, bx⟩) =
          (rightPos k).emb (b'.j w) :=
        chainR t k q hl hr a' b' _ w (by omega)
      have e2 : (concat t k q hl hr a b).j ⟨a.ell + x.val, bx⟩ = (rightPos k).emb (b.j x) :=
        chainR t k q hl hr a b _ x rfl
      have h4 := (rightPos k).strict.injective (e1.symm.trans ((c.j_comp _).trans e2))
      have hw' : (⟨(c.ιj ⟨a.ell + x.val, bx⟩).val - a'.ell, by omega⟩ : Fin (b'.ell + 1)) = w :=
        Fin.ext hw.symm
      exact (congrArg b'.j hw').trans h4
    · have bi : a'.m + i.val < a'.m + b'.m + 1 := by omega
      have h2 := B1 i.val i.isLt
      have h3 := U1 ⟨a'.m + i.val, bi⟩
      obtain ⟨v, hv⟩ : ∃ v : Fin (b.m + 1),
          v.val = (c.ιa ⟨a'.m + i.val, bi⟩).val - a.m := ⟨⟨_, by omega⟩, rfl⟩
      have e1 : (concat t k q hl hr a' b').a ⟨a'.m + i.val, bi⟩ = shift a'.ell (b'.a i) :=
        cutsR t k q hl hr a' b' _ i rfl
      have e2 : (concat t k q hl hr a b).a (c.ιa ⟨a'.m + i.val, bi⟩) = shift a.ell (b.a v) :=
        cutsR t k q hl hr a b _ v (by omega)
      have h4 := congrArg Fin.val
        ((e1.symm.trans (c.a_comp ⟨a'.m + i.val, bi⟩)).trans (congrArg c.ιj e2))
      have h5 : a'.ell + (b'.a i).val = (c.ιj (shift a.ell (b.a v))).val := h4
      have hv' : (⟨(c.ιa ⟨a'.m + i.val, bi⟩).val - a.m, by omega⟩ : Fin (b.m + 1)) = v :=
        Fin.ext hv.symm
      refine Fin.ext ?_
      dsimp only
      rw [hv']
      show (b'.a i).val = (c.ιj (shift a.ell (b.a v))).val - a'.ell
      omega
    · have bi : a'.m + i.val < a'.m + b'.m + 1 := by omega
      have h2 := B1 i.val i.isLt
      have h3 := U1 ⟨a'.m + i.val, bi⟩
      have bv : (c.ιa ⟨a'.m + i.val, bi⟩).val - a.m < b.m + 1 := by omega
      exact ((htagR a' b' ⟨a'.m + i.val, bi⟩ i rfl).symm.trans
          (c.label_comp ⟨a'.m + i.val, bi⟩)).trans
        (htagR a b (c.ιa ⟨a'.m + i.val, bi⟩) ⟨_, bv⟩
          (show (c.ιa ⟨a'.m + i.val, bi⟩).val = a.m + ((c.ιa ⟨a'.m + i.val, bi⟩).val - a.m)
            by omega))

/-- The product map (7.1.1) on the strata posets reflects the order. -/
theorem le_of_prodStratum_le {W : FModule TopCat P} {T A B : FlowTriple P} (d : ProdDatum T A B)
    {a a' : FModule.Strata W A} {b b' : FModule.Strata W B}
    (h : prodStratum W d a b ≤ prodStratum W d a' b') : a ≤ a' ∧ b ≤ b' := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact le_of_concat_le k q hl hr h

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdInput

end
