import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Stratum
import ImplicitAtlas.Impl.Full.FA.FlowFactorsFaceLift.Order
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main

/-! The strata below a face stratum of `T` are the face strata of the strata of `X`, and a
proper one lies below a second codimension one stratum of `T`. -/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryFace

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.CofibrantExists
open ImplicitAtlas.Full.FA.FlowFactors.ProdFaceAux

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} (W : FModule TopCat.{0} P)

/-- A decomposition below the face at `k` omits the vertex `k`. -/
theorem omits_of_le_face {t : FlowTriple P} (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) {x : FlowFactors t} (h : x ≤ CofibrantExists.faceStratum k h0 hn) :
    ∀ s, x.j s ≠ k := by
  intro s hs
  obtain ⟨e⟩ := (le_def _ _).mp h
  have h1 := e.j_comp s
  have h2 : (CofibrantExists.faceStratum k h0 hn).j (e.ιj s) ≠ k := by
    have h3 : (CofibrantExists.faceStratum k h0 hn).j (e.ιj s) =
        k.succAbove ⟨(e.ιj s).val, by
          have := (e.ιj s).isLt
          change (e.ιj s).val < t.n - 1 + 1 at this
          omega⟩ := rfl
    rw [h3]
    exact Fin.succAbove_ne _ _
  exact h2 (h1.trans hs)

/-- Every decomposition coarsened by a stratum has supported factors. -/
theorem supp_of_le {c : FlowTriple P} {u : FlowFactors c} (x : FModule.Strata W c)
    (h : x.1 ≤ u) (i : Fin u.m) : W.Supp (u.factor i) := by
  obtain ⟨e⟩ := (le_def _ _).mp h
  refine FModule.Supp.of_factors W _ (word e i) rfl (fun j => ?_)
  change W.Supp ((e.intervalBlock i).word.factor j)
  rw [(e.intervalBlock i).factors j]
  exact x.2 _

/-- The face map on strata preserves and reflects the order. -/
theorem faceStratum_le_iff {T X : FlowTriple P} (d : FaceDatum T X) (b b' : FModule.Strata W X) :
    ImplicitAtlas.Full.FA.faceStratum W d b ≤ ImplicitAtlas.Full.FA.faceStratum W d b' ↔ b ≤ b' := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact insertVertex_le_iff T k h0 hn b.1 b'.1

/-- Every stratum of `T` below the face stratum is the face of a stratum of `X`. -/
theorem exists_faceStratum_eq {T X : FlowTriple P} (d : FaceDatum T X) (hX : W.Supp X)
    (a : FModule.Strata W T)
    (ha : a ≤ ImplicitAtlas.Full.FA.faceStratum W d (FModule.Strata.top W X hX)) :
    ∃ b : FModule.Strata W X, ImplicitAtlas.Full.FA.faceStratum W d b = a := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  have ha' : a.1 ≤ CofibrantExists.faceStratum (t := T) k h0 hn := ha
  obtain ⟨e⟩ := (le_def _ _).mp ha'
  let y := fun i => word e i
  have hm : (CofibrantExists.faceStratum (t := T) k h0 hn).m = 1 := rfl
  let i0 : Fin (CofibrantExists.faceStratum (t := T) k h0 hn).m := ⟨0, by omega⟩
  have hXf : T.omit k h0 hn = (CofibrantExists.faceStratum (t := T) k h0 hn).factor i0 :=
    (faceStratum_factor k h0 hn i0).symm
  let y' : FlowFactors (T.omit k h0 hn) := cast (congrArg FlowFactors hXf.symm) (y i0)
  let w := insertVertex T k h0 hn y'
  have hw : w ≤ CofibrantExists.faceStratum (t := T) k h0 hn :=
    insertVertex_mono (FlowFactors.le_top y')
  obtain ⟨e'⟩ := (le_def _ _).mp hw
  have hell : w.ell = (y i0).ell := insertC_ell T k h0 hn hXf (y i0)
  have hmm : w.m = (y i0).m := insertC_m T k h0 hn hXf (y i0)
  have vert : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i0).ell + 1)), r.val = r'.val →
      w.j r = ((CofibrantExists.faceStratum (t := T) k h0 hn).pos i0).emb ((y i0).j r') := by
    intro r r' h
    apply Fin.ext
    rw [faceStratum_pos]
    rcases insertC_j T k h0 hn hXf (y i0) r r' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h2]; exact h1
    · rw [if_neg (not_lt.mpr h2)]; exact h1
  have brk : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i0).m + 1)), r.val = r'.val →
      bp w r = shift i0 (bp (y i0) r') := by
    intro r r' h
    refine Prod.ext ?_ (insertC_label T k h0 hn hXf (y i0) r r' h)
    exact vert _ _ (insertC_a T k h0 hn hXf (y i0) r r' h)
  have hi : ∀ i : Fin (CofibrantExists.faceStratum (t := T) k h0 hn).m, i = i0 := fun i =>
    Fin.ext (by have := i.isLt; show i.val = 0; omega)
  have hwords : ∀ i, word e' i = word e i := by
    intro i
    refine word_eq_of_sets e' y ?_ ?_ ?_ ?_ i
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
  have haw : a.1 = w :=
    le_antisymm (le_of_word e e' fun i => (hwords i).ge) (le_of_word e' e fun i => (hwords i).le)
  have hsupp : ∀ i, W.Supp (w.factor i) := by
    rw [← haw]
    exact a.2
  refine ⟨⟨y', fun j => (insertVertex_factor_eq T k h0 hn y' j) ▸ hsupp j⟩, ?_⟩
  exact Subtype.ext haw.symm

/-- A proper stratum below the face stratum lies below another codimension one stratum. -/
theorem exists_codim_one_not_le {T X : FlowTriple P} (d : FaceDatum T X) (hX : W.Supp X)
    (a : FModule.Strata W T)
    (ha : a ≤ ImplicitAtlas.Full.FA.faceStratum W d (FModule.Strata.top W X hX))
    (hne : a ≠ ImplicitAtlas.Full.FA.faceStratum W d (FModule.Strata.top W X hX)) :
    ∃ v : FModule.Strata W T, v.codim = 1 ∧ a ≤ v ∧
      ¬ v ≤ ImplicitAtlas.Full.FA.faceStratum W d (FModule.Strata.top W X hX) := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  have ha' : a.1 ≤ CofibrantExists.faceStratum (t := T) k h0 hn := ha
  have hak := omits_of_le_face k h0 hn ha'
  by_cases hex : ∃ k' : Fin (T.n + 1), k' ≠ k ∧ ∀ s, a.1.j s ≠ k'
  · obtain ⟨k', hk', hk⟩ := hex
    have h0' : 0 < k'.val := by
      rcases Nat.eq_zero_or_pos k'.val with e | e
      · exact absurd (a.1.j_first.trans (Fin.ext e.symm)) (hk 0)
      · exact e
    have hn' : k'.val < T.n := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k'.isLt) with e | e
      · exact e
      · exact absurd (a.1.j_last.trans (Fin.ext (by simp [e]))) (hk (Fin.last _))
    have hle : a.1 ≤ CofibrantExists.faceStratum (t := T) k' h0' hn' := by
      apply le_of_sets
      · intro s
        obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq (hk s)
        have hv' : v.val < T.n := by
          have := v.isLt
          omega
        refine ⟨⟨v.val, by show v.val < T.n - 1 + 1; omega⟩, ?_⟩
        rw [← hv]
        rfl
      · intro i'
        have hm : (CofibrantExists.faceStratum (t := T) k' h0' hn').m = 1 := rfl
        have hi' := i'.isLt
        rcases Nat.eq_zero_or_pos i'.val with e | e
        · obtain rfl : i' = 0 := Fin.ext e
          exact ⟨0, (bp_zero a.1).trans (bp_zero _).symm⟩
        · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
          exact ⟨Fin.last _, (bp_last a.1).trans (bp_last _).symm⟩
    have hsupp : W.Supp (T.omit k' h0' hn') := by
      have hm : (CofibrantExists.faceStratum (t := T) k' h0' hn').m = 1 := rfl
      have h := supp_of_le W a hle ⟨0, by omega⟩
      rwa [faceStratum_factor] at h
    let v := ImplicitAtlas.Full.FA.faceStratum W (⟨k', h0', hn', rfl⟩ : FaceDatum T (T.omit k' h0' hn'))
      (FModule.Strata.top W _ hsupp)
    refine ⟨v, ?_, hle, fun hv => ?_⟩
    · have h1 : (FModule.Strata.top W _ hsupp).codim = 0 :=
        (FModule.Strata.codim_eq_zero_iff W _ hsupp _).mpr rfl
      show (FModule.Strata.innerFace W T k' h0' hn' (FModule.Strata.top W _ hsupp)).codim = 1
      rw [FModule.Strata.codim_innerFace, h1]
    · have hv' : CofibrantExists.faceStratum (t := T) k' h0' hn' ≤
          CofibrantExists.faceStratum (t := T) k h0 hn := hv
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (Ne.symm hk')
      have hu' : u.val < T.n - 1 + 1 := by
        have := u.isLt
        omega
      exact omits_of_le_face k h0 hn hv' ⟨u.val, hu'⟩ hu
  · push_neg at hex
    have hm : 1 < a.1.m := by
      by_contra hm
      have hm1 : a.1.m = 1 := by
        have := m_pos a.1
        omega
      refine hne (le_antisymm ha ?_)
      show CofibrantExists.faceStratum (t := T) k h0 hn ≤ a.1
      apply le_of_sets
      · intro s
        have hs : (CofibrantExists.faceStratum (t := T) k h0 hn).j s ≠ k :=
          omits_of_le_face k h0 hn le_rfl s
        obtain ⟨r, hr⟩ := hex _ hs
        exact ⟨r, hr⟩
      · intro i'
        have hf : (CofibrantExists.faceStratum (t := T) k h0 hn).m = 1 := rfl
        have hi' := i'.isLt
        rcases Nat.eq_zero_or_pos i'.val with e | e
        · obtain rfl : i' = 0 := Fin.ext e
          exact ⟨0, (bp_zero _).trans (bp_zero a.1).symm⟩
        · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
          exact ⟨Fin.last _, (bp_last _).trans (bp_last a.1).symm⟩
    let i1 : Fin (a.1.m + 1) := ⟨1, by omega⟩
    let k1 : Fin (T.n + 1) := a.1.j (a.1.a i1)
    let q : P.gen (Z.vertexAt T.σ k1) := a.1.label i1
    have hl : 0 < k1.val ∨ P.action _ T.p < P.action _ q := by
      rcases Nat.eq_zero_or_pos k1.val with e | e
      · right
        have h : a.1.a 0 = a.1.a i1 := by
          apply a.1.j_mono.injective
          rw [a.1.a_first, a.1.j_first]
          exact (Fin.ext e : k1 = 0).symm
        have := lact_lt a.1 (i := 0) (i' := i1) (Fin.lt_def.mpr (by simp [i1])) h
        have h00 : lact a.1 0 = P.action _ T.p :=
          congrArg (fun z : P.total => P.action z.1 z.2) a.1.label_first
        rw [h00] at this
        exact this
      · exact Or.inl e
    have hr : k1.val < T.n ∨ P.action _ q < P.action _ T.q := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k1.isLt) with e | e
      · exact Or.inl e
      · right
        have h : a.1.a i1 = a.1.a (Fin.last a.1.m) := by
          apply a.1.j_mono.injective
          rw [a.1.a_last, a.1.j_last]
          exact Fin.ext (by simpa using e)
        have := lact_lt a.1 (i := i1) (i' := Fin.last a.1.m)
          (Fin.lt_def.mpr (by simp [i1]; omega)) h
        have h00 : lact a.1 (Fin.last a.1.m) = P.action _ T.q :=
          congrArg (fun z : P.total => P.action z.1 z.2) a.1.label_last
        rw [h00] at this
        exact this
    have hle : a.1 ≤ CofibrantExists.prodStratum (t := T) k1 q hl hr := by
      apply le_of_sets
      · intro s
        have hs : (a.1.j s).val < (CofibrantExists.prodStratum k1 q hl hr).ell + 1 := by
          show (a.1.j s).val < k1.val + (T.n - k1.val) + 1
          have := (a.1.j s).isLt
          have := k1.isLt
          omega
        exact ⟨⟨(a.1.j s).val, hs⟩, Fin.ext (CofibrantExists.prodStratum_j k1 q hl hr _)⟩
      · intro i'
        have hm2 : (CofibrantExists.prodStratum k1 q hl hr).m = 2 := rfl
        have hi' := i'.isLt
        rcases Nat.eq_zero_or_pos i'.val with e | e
        · obtain rfl : i' = 0 := Fin.ext e
          exact ⟨0, (bp_zero a.1).trans (bp_zero _).symm⟩
        rcases lt_or_eq_of_le (show i'.val ≤ 2 by omega) with e' | e'
        · have e1 : i' = ⟨1, by omega⟩ := Fin.ext (by show i'.val = 1; omega)
          refine ⟨i1, ?_⟩
          rw [e1]
          have h1 := ProdFaceAux.concatC_a_right T k1 q hl hr rfl rfl
            (FlowFactors.top (T.left k1 q hl))
            (FlowFactors.top (T.right k1 q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
          have h2 := ProdFaceAux.concatC_label_right T k1 q hl hr rfl rfl
            (FlowFactors.top (T.left k1 q hl))
            (FlowFactors.top (T.right k1 q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
          have h3 : ((CofibrantExists.prodStratum k1 q hl hr).a ⟨1, show 1 < 3 by omega⟩).val =
              k1.val := by
            refine h1.trans ?_
            rw [(FlowFactors.top (T.right k1 q hr)).a_first]
            rfl
          refine Prod.ext ?_ ?_
          · exact Fin.ext ((CofibrantExists.prodStratum_j k1 q hl hr _).trans h3).symm
          · exact (h2.trans (((FlowFactors.top (T.right k1 q hr)).label_first).trans
              (T.right_p_total k1 q hr))).symm
        · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
          exact ⟨Fin.last _, (bp_last a.1).trans (bp_last _).symm⟩
    have hm2 : (CofibrantExists.prodStratum (t := T) k1 q hl hr).m = 2 := rfl
    have hA : W.Supp (T.left k1 q hl) := by
      have h := supp_of_le W a hle ⟨0, by rw [hm2]; decide⟩
      exact ((concat_factor_left T k1 q hl hr (FlowFactors.top _) (FlowFactors.top _)
        ⟨0, by change 0 < 2; decide⟩ ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor _ _)) ▸ h
    have hB : W.Supp (T.right k1 q hr) := by
      have h := supp_of_le W a hle ⟨1, by rw [hm2]; decide⟩
      exact ((concat_factor_right T k1 q hl hr (FlowFactors.top _) (FlowFactors.top _)
        ⟨1, by change 1 < 2; decide⟩ ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor _ _)) ▸ h
    let v := ImplicitAtlas.Full.FA.prodStratum W
      (⟨k1, q, hl, hr, rfl, rfl⟩ : ProdDatum T (T.left k1 q hl) (T.right k1 q hr))
      (FModule.Strata.top W _ hA) (FModule.Strata.top W _ hB)
    refine ⟨v, ?_, hle, fun hv => ?_⟩
    · have h1 : (FModule.Strata.top W _ hA).codim = 0 :=
        (FModule.Strata.codim_eq_zero_iff W _ hA _).mpr rfl
      have h2 : (FModule.Strata.top W _ hB).codim = 0 :=
        (FModule.Strata.codim_eq_zero_iff W _ hB _).mpr rfl
      show (FModule.Strata.product W T k1 q hl hr (FModule.Strata.top W _ hA)
        (FModule.Strata.top W _ hB)).codim = 1
      rw [FModule.Strata.codim_product, h1, h2]
    · have hv' : CofibrantExists.prodStratum (t := T) k1 q hl hr ≤
          CofibrantExists.faceStratum (t := T) k h0 hn := hv
      have hs : k.val < (CofibrantExists.prodStratum (t := T) k1 q hl hr).ell + 1 := by
        show k.val < k1.val + (T.n - k1.val) + 1
        have := k.isLt
        have := k1.isLt
        omega
      exact omits_of_le_face k h0 hn hv' ⟨k.val, hs⟩
        (Fin.ext (CofibrantExists.prodStratum_j k1 q hl hr _))

end ImplicitAtlas.Full.FA.AugBoundaryFace
end
