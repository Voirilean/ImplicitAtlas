import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Slots

/-!
The identities of the strata posets `S_X(σ,p,q)` under faces and products (Pardon,
arXiv:1309.2370v6, Definition 7.1.4), proved factor by factor, and their compatibility with a
translation of the generators.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

open FlowFactors

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

theorem faceDatum_n {T X : FlowTriple P} (d : FaceDatum T X) : X.n = T.n - 1 := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  rfl

theorem prodDatum_left_n {T A B : FlowTriple P} (d : ProdDatum T A B) : A.n = d.k.val := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem prodDatum_right_n {T A B : FlowTriple P} (d : ProdDatum T A B) :
    B.n = T.n - d.k.val := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

/-- The index shift of the inner face omitting `k`. -/
def faceShift (k v : ℕ) : ℕ := if v < k then v else v + 1

theorem ofFace_shift {T X : FlowTriple P} (d : FaceDatum T X) (x : CornerSlot X)
    (i : Fin ((x.ofFace d).pos.m + 1)) (i' : Fin (x.pos.m + 1)) (hi : i.val = i'.val) :
    ((x.ofFace d).pos.emb i).val = faceShift d.k.val (x.pos.emb i').val :=
  ofFace_emb d x i i' hi

variable (W : FModule TopCat.{0} P)

/-- Two inner face maps commute. -/
theorem faceStratum_faceStratum {T X Y V : FlowTriple P} (a : FaceDatum T X) (b : FaceDatum T Y)
    (c : FaceDatum X V) (e : FaceDatum Y V) (h1 : a.k.val < b.k.val)
    (h2 : c.k.val = b.k.val - 1) (h3 : e.k.val = a.k.val) (s : W.Strata V) :
    faceStratum W a (faceStratum W c s) = faceStratum W b (faceStratum W e s) := by
  obtain ⟨a1, a2, a3⟩ := faceStratum_data W a (faceStratum W c s)
  obtain ⟨b1, b2, b3⟩ := faceStratum_data W b (faceStratum W e s)
  obtain ⟨c1, c2, c3⟩ := faceStratum_data W c s
  obtain ⟨e1, e2, e3⟩ := faceStratum_data W e s
  apply Subtype.ext
  refine factors_eq_of_slot _ _ (by omega) (by omega) fun i i' hi => ?_
  have hj : i.val < s.1.m := by have := i.isLt; omega
  have hc : i.val < (faceStratum W c s).1.m := by omega
  have he : i.val < (faceStratum W e s).1.m := by omega
  rw [a3 i ⟨_, hc⟩ rfl, b3 i' ⟨_, he⟩ hi.symm, c3 ⟨_, hc⟩ ⟨_, hj⟩ rfl,
    e3 ⟨_, he⟩ ⟨_, hj⟩ rfl]
  refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
  · simp only [ofFace_m]
  · have hl : l.val < (s.1.slot ⟨_, hj⟩).pos.m + 1 := by
      have := l.isLt
      simp only [ofFace_m] at this
      exact this
    have hk : k.val < (s.1.slot ⟨_, hj⟩).pos.m + 1 := by omega
    have hk' : k.val < ((s.1.slot ⟨_, hj⟩).ofFace e).pos.m + 1 := by
      simpa only [ofFace_m] using hk
    have hl' : l.val < ((s.1.slot ⟨_, hj⟩).ofFace c).pos.m + 1 := by
      simpa only [ofFace_m] using hl
    rw [ofFace_shift b _ k ⟨_, hk'⟩ rfl, ofFace_shift e _ ⟨_, hk'⟩ ⟨_, hk⟩ rfl,
      ofFace_shift a _ l ⟨_, hl'⟩ rfl, ofFace_shift c _ ⟨_, hl'⟩ ⟨_, hk⟩ hkl.symm]
    unfold faceShift
    split_ifs <;> omega
  · simp only [ofFace_p]
  · simp only [ofFace_q]

/-- A face in the left factor commutes with the product. -/
theorem prodStratum_faceStratum_left {T A₁ B A₁' T' : FlowTriple P} (d : ProdDatum T A₁ B)
    (e : FaceDatum A₁ A₁') (d' : ProdDatum T' A₁' B) (e' : FaceDatum T T')
    (h1 : e'.k.val = e.k.val) (h2 : d'.k.val + 1 = d.k.val) (sA : W.Strata A₁')
    (sB : W.Strata B) :
    prodStratum W d (faceStratum W e sA) sB = faceStratum W e' (prodStratum W d' sA sB) := by
  obtain ⟨a1, a2, a3, a4⟩ := prodStratum_data W d (faceStratum W e sA) sB
  obtain ⟨b1, b2, b3⟩ := faceStratum_data W e' (prodStratum W d' sA sB)
  obtain ⟨c1, c2, c3⟩ := faceStratum_data W e sA
  obtain ⟨f1, f2, f3, f4⟩ := prodStratum_data W d' sA sB
  have hek : e.k.val < d.k.val := by
    have h := prodDatum_left_n d
    obtain ⟨k, _, hn, _⟩ := e
    change k.val < d.k.val
    omega
  apply Subtype.ext
  refine factors_eq_of_slot _ _ (by omega) (by omega) fun i i' hi => ?_
  have hp : i'.val < (prodStratum W d' sA sB).1.m := by have := i'.isLt; omega
  rw [b3 i' ⟨_, hp⟩ rfl]
  by_cases hc : i.val < sA.1.m
  · have h1' : i.val < (faceStratum W e sA).1.m := by omega
    rw [a3 i ⟨_, h1'⟩ rfl, c3 ⟨_, h1'⟩ ⟨_, hc⟩ rfl, f3 ⟨_, hp⟩ ⟨_, hc⟩ hi.symm]
    generalize sA.1.slot ⟨_, hc⟩ = x
    refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
    · simp only [ofFace_m, ofLeft_m]
    · have hk : k.val < x.pos.m + 1 := by
        have := k.isLt
        simp only [ofFace_m, ofLeft_m] at this
        omega
      have hkd : k.val < (x.ofLeft d').pos.m + 1 := by simpa only [ofLeft_m] using hk
      have hle : l.val < (x.ofFace e).pos.m + 1 := by
        have := l.isLt
        simp only [ofLeft_m] at this
        exact this
      rw [ofFace_shift e' (x.ofLeft d') k ⟨k.val, hkd⟩ rfl,
        ofLeft_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
        ofLeft_emb d (x.ofFace e) l ⟨l.val, hle⟩ rfl,
        ofFace_shift e x ⟨l.val, hle⟩ ⟨k.val, hk⟩ hkl.symm, h1]
    · simp only [ofFace_p, ofLeft_p]
    · simp only [ofFace_q, ofLeft_q]
  · have hj : i.val - sA.1.m < sB.1.m := by have := i.isLt; omega
    rw [a4 i ⟨_, hj⟩ (by simp only; omega), f4 ⟨_, hp⟩ ⟨_, hj⟩ (by simp only; omega)]
    generalize sB.1.slot ⟨_, hj⟩ = x
    refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
    · simp only [ofFace_m, ofRight_m]
    · have hk : k.val < x.pos.m + 1 := by
        have := k.isLt
        simp only [ofFace_m, ofRight_m] at this
        omega
      have hkd : k.val < (x.ofRight d').pos.m + 1 := by simpa only [ofRight_m] using hk
      rw [ofFace_shift e' (x.ofRight d') k ⟨k.val, hkd⟩ rfl,
        ofRight_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
        ofRight_emb d x l ⟨k.val, hk⟩ hkl.symm, h1]
      unfold faceShift
      split_ifs <;> omega
    · simp only [ofFace_p, ofRight_p]
    · simp only [ofFace_q, ofRight_q]

/-- A face in the right factor commutes with the product. -/
theorem prodStratum_faceStratum_right {T A₁ B B' T' : FlowTriple P} (d : ProdDatum T A₁ B)
    (e : FaceDatum B B') (d' : ProdDatum T' A₁ B') (e' : FaceDatum T T')
    (h1 : d'.k.val = d.k.val) (h2 : e'.k.val = d.k.val + e.k.val) (sA : W.Strata A₁)
    (sB : W.Strata B') :
    prodStratum W d sA (faceStratum W e sB) = faceStratum W e' (prodStratum W d' sA sB) := by
  obtain ⟨a1, a2, a3, a4⟩ := prodStratum_data W d sA (faceStratum W e sB)
  obtain ⟨b1, b2, b3⟩ := faceStratum_data W e' (prodStratum W d' sA sB)
  obtain ⟨c1, c2, c3⟩ := faceStratum_data W e sB
  obtain ⟨f1, f2, f3, f4⟩ := prodStratum_data W d' sA sB
  have he0 : 0 < e.k.val := e.h0
  have hAn : A₁.n = d.k.val := prodDatum_left_n d
  apply Subtype.ext
  refine factors_eq_of_slot _ _ (by omega) (by omega) fun i i' hi => ?_
  have hp : i'.val < (prodStratum W d' sA sB).1.m := by have := i'.isLt; omega
  rw [b3 i' ⟨_, hp⟩ rfl]
  by_cases hc : i.val < sA.1.m
  · rw [a3 i ⟨_, hc⟩ rfl, f3 ⟨_, hp⟩ ⟨_, hc⟩ hi.symm]
    generalize sA.1.slot ⟨_, hc⟩ = x
    refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
    · simp only [ofFace_m, ofLeft_m]
    · have hk : k.val < x.pos.m + 1 := by
        have := k.isLt
        simp only [ofFace_m, ofLeft_m] at this
        omega
      have hkd : k.val < (x.ofLeft d').pos.m + 1 := by simpa only [ofLeft_m] using hk
      have hb : (x.pos.emb ⟨k.val, hk⟩).val < A₁.n + 1 := (x.pos.emb ⟨k.val, hk⟩).isLt
      rw [ofFace_shift e' (x.ofLeft d') k ⟨k.val, hkd⟩ rfl,
        ofLeft_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
        ofLeft_emb d x l ⟨k.val, hk⟩ hkl.symm]
      unfold faceShift
      split_ifs <;> omega
    · simp only [ofFace_p, ofLeft_p]
    · simp only [ofFace_q, ofLeft_q]
  · have hj : i.val - sA.1.m < sB.1.m := by have := i.isLt; omega
    have hj' : i.val - sA.1.m < (faceStratum W e sB).1.m := by omega
    rw [a4 i ⟨_, hj'⟩ (by simp only; omega), c3 ⟨_, hj'⟩ ⟨_, hj⟩ rfl,
      f4 ⟨_, hp⟩ ⟨_, hj⟩ (by simp only; omega)]
    generalize sB.1.slot ⟨_, hj⟩ = x
    refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
    · simp only [ofFace_m, ofRight_m]
    · have hk : k.val < x.pos.m + 1 := by
        have := k.isLt
        simp only [ofFace_m, ofRight_m] at this
        omega
      have hkd : k.val < (x.ofRight d').pos.m + 1 := by simpa only [ofRight_m] using hk
      have hle : l.val < (x.ofFace e).pos.m + 1 := by
        have := l.isLt
        simp only [ofRight_m] at this
        exact this
      rw [ofFace_shift e' (x.ofRight d') k ⟨k.val, hkd⟩ rfl,
        ofRight_emb d' x ⟨k.val, hkd⟩ ⟨k.val, hk⟩ rfl,
        ofRight_emb d (x.ofFace e) l ⟨l.val, hle⟩ rfl,
        ofFace_shift e x ⟨l.val, hle⟩ ⟨k.val, hk⟩ hkl.symm, h1, h2]
      unfold faceShift
      split_ifs <;> omega
    · simp only [ofFace_p, ofRight_p]
    · simp only [ofFace_q, ofRight_q]

/-- The products are associative. -/
theorem prodStratum_assoc {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
    (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂) (sA : W.Strata A₁)
    (sB : W.Strata B) (sC : W.Strata C) :
    prodStratum W d₂ (prodStratum W d₁ sA sB) sC =
      prodStratum W d₄ sA (prodStratum W d₃ sB sC) := by
  obtain ⟨a1, a2, a3, a4⟩ := prodStratum_data W d₂ (prodStratum W d₁ sA sB) sC
  obtain ⟨b1, b2, b3, b4⟩ := prodStratum_data W d₄ sA (prodStratum W d₃ sB sC)
  obtain ⟨c1, c2, c3, c4⟩ := prodStratum_data W d₁ sA sB
  obtain ⟨f1, f2, f3, f4⟩ := prodStratum_data W d₃ sB sC
  have k14 : d₁.k.val = d₄.k.val :=
    (prodDatum_left_n d₁).symm.trans (prodDatum_left_n d₄)
  have k2 : d₂.k.val = d₄.k.val + d₃.k.val := by
    have h1 : B.n = T₁.n - d₁.k.val := prodDatum_right_n d₁
    have h2 : B.n = d₃.k.val := prodDatum_left_n d₃
    have h3 : T₁.n = d₂.k.val := prodDatum_left_n d₂
    have h4 := d₁.k.isLt
    omega
  apply Subtype.ext
  refine factors_eq_of_slot _ _ (by omega) (by omega) fun i i' hi => ?_
  by_cases hA : i.val < sA.1.m
  · have h1 : i.val < (prodStratum W d₁ sA sB).1.m := by omega
    rw [a3 i ⟨_, h1⟩ rfl, c3 ⟨_, h1⟩ ⟨_, hA⟩ rfl, b3 i' ⟨_, hA⟩ hi.symm]
    generalize sA.1.slot ⟨_, hA⟩ = x
    refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
    · simp only [ofLeft_m]
    · have hk : k.val < x.pos.m + 1 := by
        have := k.isLt
        simp only [ofLeft_m] at this
        omega
      have hk' : l.val < (x.ofLeft d₁).pos.m + 1 := by
        have := l.isLt
        simp only [ofLeft_m] at this ⊢
        exact this
      rw [ofLeft_emb d₄ x k ⟨_, hk⟩ rfl, ofLeft_emb d₂ (x.ofLeft d₁) l ⟨_, hk'⟩ rfl,
        ofLeft_emb d₁ x ⟨_, hk'⟩ ⟨_, hk⟩ hkl.symm]
    · simp only [ofLeft_p]
    · simp only [ofLeft_q]
  by_cases hB : i.val < sA.1.m + sB.1.m
  · have h1 : i.val < (prodStratum W d₁ sA sB).1.m := by omega
    have hj : i.val - sA.1.m < sB.1.m := by omega
    have h3 : i.val - sA.1.m < (prodStratum W d₃ sB sC).1.m := by omega
    rw [a3 i ⟨_, h1⟩ rfl, c4 ⟨_, h1⟩ ⟨_, hj⟩ (by simp only; omega),
      b4 i' ⟨_, h3⟩ (by simp only; omega), f3 ⟨_, h3⟩ ⟨_, hj⟩ rfl]
    generalize sB.1.slot ⟨_, hj⟩ = x
    refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
    · simp only [ofLeft_m, ofRight_m]
    · have hk : k.val < x.pos.m + 1 := by
        have := k.isLt
        simp only [ofLeft_m, ofRight_m] at this
        omega
      have hk' : k.val < (x.ofLeft d₃).pos.m + 1 := by simpa only [ofLeft_m] using hk
      have hl' : l.val < (x.ofRight d₁).pos.m + 1 := by
        have := l.isLt
        simp only [ofLeft_m, ofRight_m] at this ⊢
        exact this
      rw [ofRight_emb d₄ (x.ofLeft d₃) k ⟨_, hk'⟩ rfl, ofLeft_emb d₃ x ⟨_, hk'⟩ ⟨_, hk⟩ rfl,
        ofLeft_emb d₂ (x.ofRight d₁) l ⟨_, hl'⟩ rfl,
        ofRight_emb d₁ x ⟨_, hl'⟩ ⟨_, hk⟩ hkl.symm, k14]
    · simp only [ofLeft_p, ofRight_p]
    · simp only [ofLeft_q, ofRight_q]
  · have hj : i.val - (sA.1.m + sB.1.m) < sC.1.m := by have := i.isLt; omega
    have h3 : i.val - sA.1.m < (prodStratum W d₃ sB sC).1.m := by have := i.isLt; omega
    rw [a4 i ⟨_, hj⟩ (by simp only; omega), b4 i' ⟨_, h3⟩ (by simp only; omega),
      f4 ⟨_, h3⟩ ⟨_, hj⟩ (by simp only; omega)]
    generalize sC.1.slot ⟨_, hj⟩ = x
    refine SlotSame.eq ⟨?_, fun k l hkl => ?_, ?_, ?_⟩
    · simp only [ofRight_m]
    · have hk : k.val < x.pos.m + 1 := by
        have := k.isLt
        simp only [ofRight_m] at this
        omega
      have hk' : k.val < (x.ofRight d₃).pos.m + 1 := by simpa only [ofRight_m] using hk
      rw [ofRight_emb d₄ (x.ofRight d₃) k ⟨_, hk'⟩ rfl, ofRight_emb d₃ x ⟨_, hk'⟩ ⟨_, hk⟩ rfl,
        ofRight_emb d₂ x l ⟨_, hk⟩ hkl.symm, k2]
      omega
    · simp only [ofRight_p]
    · simp only [ofRight_q]

/-! ### Translations of the generators -/

variable {W}

/-- An action which translates decompositions commutes with the inner face maps. -/
theorem translate_faceStratum {act : ∀ z : Z.cell 0, P.gen z → P.gen z}
    {T X T' X' : FlowTriple P} (d : FaceDatum T X) (d' : FaceDatum T' X')
    (hk : d'.k.val = d.k.val) (τX : W.Strata X → W.Strata X') (τT : W.Strata T → W.Strata T')
    (hX : ∀ s, TransStratum act s.1 (τX s).1) (hT : ∀ s, TransStratum act s.1 (τT s).1)
    (s : W.Strata X) : τT (faceStratum W d s) = faceStratum W d' (τX s) :=
  Subtype.ext ((hT _).unique ((hX s).face d d' hk))

/-- An action which translates decompositions commutes with the products. -/
theorem translate_prodStratum {act : ∀ z : Z.cell 0, P.gen z → P.gen z}
    {T A B T' A' B' : FlowTriple P} (d : ProdDatum T A B) (d' : ProdDatum T' A' B')
    (hk : d'.k.val = d.k.val) (τA : W.Strata A → W.Strata A') (τB : W.Strata B → W.Strata B')
    (τT : W.Strata T → W.Strata T') (hA : ∀ s, TransStratum act s.1 (τA s).1)
    (hB : ∀ s, TransStratum act s.1 (τB s).1) (hT : ∀ s, TransStratum act s.1 (τT s).1)
    (a : W.Strata A) (b : W.Strata B) :
    τT (prodStratum W d a b) = prodStratum W d' (τA a) (τB b) :=
  Subtype.ext ((hT _).unique ((hA a).prod d d' hk (hB b)))

end ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

end
