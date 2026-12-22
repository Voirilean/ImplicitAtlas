import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsFaceLift
import ImplicitAtlas.Impl.Full.FA.CoarseningOrder

/-!
# Def. 7.1.4(ii) on decompositions: two interior faces commute

Pardon, §7.1 (pp. 53–54), Definition 7.1.4(ii) and Definition 7.1.7.  Inserting two interior
vertices into a decomposition `v ∈ S_W(V)` of the double face `V` of `T` in either of the two
possible orders gives the same decomposition of `T` (an on-the-nose equality of `FlowFactors T`).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA
namespace FlowFactors

variable {Z : SemiBase} {P : Generators Z}

/-- Two decompositions of the same triple with the same data (lengths, vertices, breakpoints and
labels in the total set of generators) are equal. -/
theorem ext_data {t : FlowTriple P} {u u' : FlowFactors t} (hm : u.m = u'.m) (he : u.ell = u'.ell)
    (hj : ∀ k : Fin (u.ell + 1), (u.j k).val = (u'.j (Fin.cast (by rw [he]) k)).val)
    (ha : ∀ i : Fin (u.m + 1), (u.a i).val = (u'.a (Fin.cast (by rw [hm]) i)).val)
    (hl : ∀ i : Fin (u.m + 1),
      (⟨_, u.label i⟩ : P.total) = ⟨_, u'.label (Fin.cast (by rw [hm]) i)⟩) :
    u = u' := by
  let c : Coarsens u u' :=
    { ιa := fun k => Fin.cast (by rw [hm]) k
      ιa_mono := fun x y h => h
      ιa_first := Fin.ext rfl
      ιa_last := Fin.ext (by simp [hm])
      ιj := fun k => Fin.cast (by rw [he]) k
      ιj_mono := fun x y h => h
      j_comp := fun k => Fin.ext (hj k).symm
      a_comp := fun k => Fin.ext (ha (Fin.cast (by rw [hm]) k)).symm
      label_comp := fun k => (hl (Fin.cast (by rw [hm]) k)).symm }
  exact c.eq_of_lengths hm he

section Cast

variable {t t' : FlowTriple P} (h : t = t') (u : FlowFactors t)

theorem cast_m : (cast (congrArg FlowFactors h) u).m = u.m := by subst h; rfl

theorem cast_ell : (cast (congrArg FlowFactors h) u).ell = u.ell := by subst h; rfl

theorem cast_j_val (x : Fin ((cast (congrArg FlowFactors h) u).ell + 1)) :
    ((cast (congrArg FlowFactors h) u).j x).val =
      (u.j (Fin.cast (by rw [cast_ell h u]) x)).val := by
  subst h; rfl

theorem cast_a_val (i : Fin ((cast (congrArg FlowFactors h) u).m + 1)) :
    ((cast (congrArg FlowFactors h) u).a i).val =
      (u.a (Fin.cast (by rw [cast_m h u]) i)).val := by
  subst h; rfl

theorem cast_label_total (i : Fin ((cast (congrArg FlowFactors h) u).m + 1)) :
    (⟨_, (cast (congrArg FlowFactors h) u).label i⟩ : P.total) =
      ⟨_, u.label (Fin.cast (by rw [cast_m h u]) i)⟩ := by
  subst h; rfl

end Cast

section Insert

/-- The skipping map of `Fin.succAbove` on natural numbers. -/
def skip (k y : ℕ) : ℕ := if y < k then y else y + 1

variable (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
  (a : FlowFactors (t.omit k h0 hn))

@[simp] theorem insertVertex_m : (insertVertex t k h0 hn a).m = a.m := rfl

@[simp] theorem insertVertex_ell : (insertVertex t k h0 hn a).ell = a.ell := rfl

theorem insertVertex_j_val (x : Fin (a.ell + 1)) :
    ((insertVertex t k h0 hn a).j x).val = skip k.val (a.j x).val := by
  show (k.succAbove ⟨(a.j x).val, _⟩).val = _
  rw [succAbove_val]
  rfl

theorem insertVertex_a_val (i : Fin (a.m + 1)) :
    ((insertVertex t k h0 hn a).a i).val = (a.a i).val := rfl

end Insert

theorem label_total_congr (v : FlowFactors t) {y y' : Fin (v.m + 1)} (h : y.val = y'.val) :
    (⟨_, v.label y⟩ : P.total) = ⟨_, v.label y'⟩ := by
  rw [Fin.ext h]

theorem skip_comm (ka kb kc kd w : ℕ) (h1 : ka < kb) (h2 : kc = kb - 1) (h3 : kd = ka)
    (h0 : 0 < kb) : skip ka (skip kc w) = skip kb (skip kd w) := by
  unfold skip
  split_ifs <;> omega

/-- The two double insertions agree once the inner decompositions `v`, `v'` of the two descriptions
of the double face carry the same data. -/
theorem insertVertex_insertVertex_core {T : FlowTriple P}
    (ka : Fin (T.n + 1)) (h0a : 0 < ka.val) (hna : ka.val < T.n)
    (kb : Fin (T.n + 1)) (h0b : 0 < kb.val) (hnb : kb.val < T.n)
    (kc : Fin ((T.omit ka h0a hna).n + 1)) (h0c : 0 < kc.val)
    (hnc : kc.val < (T.omit ka h0a hna).n)
    (kd : Fin ((T.omit kb h0b hnb).n + 1)) (h0d : 0 < kd.val)
    (hnd : kd.val < (T.omit kb h0b hnb).n)
    (h1 : ka.val < kb.val) (h2 : kc.val = kb.val - 1) (h3 : kd.val = ka.val)
    (v : FlowFactors ((T.omit ka h0a hna).omit kc h0c hnc))
    (v' : FlowFactors ((T.omit kb h0b hnb).omit kd h0d hnd))
    (hm : v.m = v'.m) (he : v.ell = v'.ell)
    (hj : ∀ x : Fin (v.ell + 1), (v.j x).val = (v'.j (Fin.cast (by rw [he]) x)).val)
    (ha : ∀ i : Fin (v.m + 1), (v.a i).val = (v'.a (Fin.cast (by rw [hm]) i)).val)
    (hl : ∀ i : Fin (v.m + 1),
      (⟨_, v.label i⟩ : P.total) = ⟨_, v'.label (Fin.cast (by rw [hm]) i)⟩) :
    insertVertex T ka h0a hna (insertVertex (T.omit ka h0a hna) kc h0c hnc v) =
      insertVertex T kb h0b hnb (insertVertex (T.omit kb h0b hnb) kd h0d hnd v') := by
  refine ext_data hm he (fun x => ?_) (fun i => ?_) (fun i => ?_)
  · have hx := hj x
    simp only [insertVertex_j_val]
    rw [hx]
    exact skip_comm ka.val kb.val kc.val kd.val _ h1 h2 h3 h0b
  · simp only [insertVertex_a_val]
    exact ha i
  · exact (insertVertex_label T ka h0a hna _ i).trans
      ((insertVertex_label (T.omit ka h0a hna) kc h0c hnc v i).trans
        ((hl i).trans
          ((insertVertex_label (T.omit kb h0b hnb) kd h0d hnd v' (Fin.cast (by simp only [insertVertex_m]; exact congrArg (· + 1) hm) i)).symm.trans
            (insertVertex_label T kb h0b hnb _ (Fin.cast (by simp only [insertVertex_m]; exact congrArg (· + 1) hm) i)).symm)))

/-- **Pardon Def. 7.1.4(ii), on decompositions.**  Inserting two interior vertices into a
decomposition `v` of the double face `V` of `T` in either of the two orders gives the same
decomposition of `T` (an on-the-nose equality of `FlowFactors T`); the position hypotheses are
those of the face-commutation axiom: `a.k < b.k`, `c.k = b.k - 1`, `d.k = a.k`. -/
theorem insertVertex_insertVertex {T X Y V : FlowTriple P}
    (a : FaceDatum T X) (b : FaceDatum T Y) (c : FaceDatum X V) (d : FaceDatum Y V)
    (h1 : a.k.val < b.k.val) (h2 : c.k.val = b.k.val - 1) (h3 : d.k.val = a.k.val)
    (v : FlowFactors V) :
    FlowFactors.insertVertex T a.k a.h0 a.hn
      (cast (congrArg FlowFactors a.omit_eq.symm)
        (FlowFactors.insertVertex X c.k c.h0 c.hn (cast (congrArg FlowFactors c.omit_eq.symm) v))) =
    FlowFactors.insertVertex T b.k b.h0 b.hn
      (cast (congrArg FlowFactors b.omit_eq.symm)
        (FlowFactors.insertVertex Y d.k d.h0 d.hn (cast (congrArg FlowFactors d.omit_eq.symm) v))) := by
  obtain ⟨ka, h0a, hna, rfl⟩ := a
  obtain ⟨kb, h0b, hnb, rfl⟩ := b
  obtain ⟨kc, h0c, hnc, rfl⟩ := c
  exact insertVertex_insertVertex_core ka h0a hna kb h0b hnb kc h0c hnc d.k d.h0 d.hn h1 h2 h3
    v (cast (congrArg FlowFactors d.omit_eq.symm) v) (cast_m d.omit_eq.symm v).symm
    (cast_ell d.omit_eq.symm v).symm
    (fun x => (cast_j_val d.omit_eq.symm v (Fin.cast (by rw [cast_ell d.omit_eq.symm v]) x)).symm)
    (fun i => (cast_a_val d.omit_eq.symm v (Fin.cast (by rw [cast_m d.omit_eq.symm v]) i)).symm)
    (fun i =>
      (cast_label_total d.omit_eq.symm v (Fin.cast (by rw [cast_m d.omit_eq.symm v]) i)).symm)

end FlowFactors
end ImplicitAtlas.Full.FA
end
