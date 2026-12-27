import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Combinatorics
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Main

/-! Every proper decomposition lies below a codimension one choice. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.CofibrantExists ImplicitAtlas.Full.FA.CofibrantExists.Solve

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {t : FlowTriple P}

theorem exists_codim_one (x : FlowFactors t) (hx : x ≠ FlowFactors.top t) :
    (∃ (X Y : FlowTriple P) (d : ProdDatum t X Y), x ≤ LiftData.Pc d) ∨
    (∃ (X : FlowTriple P) (e : FaceDatum t X), x ≤ LiftData.Fc e) := by
  have hc : x.codim ≠ 0 := fun h => hx ((codim_eq_zero_iff x).mp h)
  have hell := FlowFactors.ell_le x
  rcases lt_or_eq_of_le hell with h | h
  · obtain ⟨k, hk⟩ : ∃ k : Fin (t.n + 1), ∀ s, x.j s ≠ k := by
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
    refine Or.inr ⟨t.omit k h0 hn, ⟨k, h0, hn, rfl⟩, ?_⟩
    show x ≤ CofibrantExists.faceStratum k h0 hn
    apply le_of_sets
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
      have hm : (CofibrantExists.faceStratum k h0 hn).m = 1 := rfl
      have hi' := i'.isLt
      rcases Nat.eq_zero_or_pos i'.val with e | e
      · obtain rfl : i' = 0 := Fin.ext e
        exact ⟨0, (bp_zero x).trans (bp_zero _).symm⟩
      · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
        exact ⟨Fin.last _, (bp_last x).trans (bp_last _).symm⟩
  · have hm : 1 < x.m := by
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
    refine Or.inl ⟨t.left k q hl, t.right k q hr, ⟨k, q, hl, hr, rfl, rfl⟩, ?_⟩
    show x ≤ CofibrantExists.prodStratum k q hl hr
    apply le_of_sets
    · intro s
      have hs : (x.j s).val < (CofibrantExists.prodStratum k q hl hr).ell + 1 := by
        show (x.j s).val < k.val + (t.n - k.val) + 1
        have := (x.j s).isLt
        have := k.isLt
        omega
      exact ⟨⟨(x.j s).val, hs⟩, Fin.ext (CofibrantExists.prodStratum_j k q hl hr _)⟩
    · intro i'
      have hm2 : (CofibrantExists.prodStratum k q hl hr).m = 2 := rfl
      have hi' := i'.isLt
      rcases Nat.eq_zero_or_pos i'.val with e | e
      · obtain rfl : i' = 0 := Fin.ext e
        exact ⟨0, (bp_zero x).trans (bp_zero _).symm⟩
      rcases lt_or_eq_of_le (show i'.val ≤ 2 by omega) with e' | e'
      · have e1 : i' = ⟨1, by omega⟩ := Fin.ext (by show i'.val = 1; omega)
        refine ⟨i1, ?_⟩
        rw [e1]
        have hA : (CofibrantExists.prodStratum k q hl hr).m = 1 + 1 := rfl
        have h1 := ProdFaceAux.concatC_a_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
          (FlowFactors.top (t.right k q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
        have h2 := ProdFaceAux.concatC_label_right t k q hl hr rfl rfl
          (FlowFactors.top (t.left k q hl))
          (FlowFactors.top (t.right k q hr)) ⟨1, show 1 < 3 by omega⟩ 0 rfl
        have h3 : ((CofibrantExists.prodStratum k q hl hr).a ⟨1, show 1 < 3 by omega⟩).val = k.val := by
          refine h1.trans ?_
          rw [(FlowFactors.top (t.right k q hr)).a_first]
          rfl
        refine Prod.ext ?_ ?_
        · exact Fin.ext ((CofibrantExists.prodStratum_j k q hl hr _).trans h3).symm
        · exact (h2.trans (((FlowFactors.top (t.right k q hr)).label_first).trans
            (t.right_p_total k q hr))).symm
      · obtain rfl : i' = Fin.last _ := Fin.ext (by simp; omega)
        exact ⟨Fin.last _, (bp_last x).trans (bp_last _).symm⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
end
