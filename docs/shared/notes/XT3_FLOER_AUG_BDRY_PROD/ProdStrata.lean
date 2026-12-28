/-
Every stratum below a product stratum is a product stratum, the order on product strata is the
product order, and a saturated chain of pairs is a lattice path flag.  (XT3_FLOER_AUG_BDRY_PROD)
-/
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Combinatorics
import ImplicitAtlas.Impl.Full.FA.CornerAtlas.Slots
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.EZCoeff

open CategoryTheory
open scoped Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.FlowFactors.ProdFaceAux
open ImplicitAtlas.Full.FA.CofibrantExists
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000

section Words

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

theorem flowCast_le {s s' : FlowTriple P} (hs : s = s') (h : FlowFactors s = FlowFactors s')
    (a b : FlowFactors s) : cast h a ≤ cast h b ↔ a ≤ b := by
  subst hs
  rfl

variable (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)

/-- The index of the left factor of the product stratum. -/
def leftIdx : Fin (CofibrantExists.prodStratum k q hl hr).m := ⟨0, Nat.succ_pos 1⟩

/-- The index of the right factor of the product stratum. -/
def rightIdx : Fin (CofibrantExists.prodStratum k q hl hr).m := ⟨1, Nat.lt_succ_self 1⟩

theorem left_eq_factor :
    t.left k q hl = (CofibrantExists.prodStratum k q hl hr).factor (leftIdx k q hl hr) :=
  ((concat_factor_left t k q hl hr (FlowFactors.top _) (FlowFactors.top _) (leftIdx k q hl hr)
    ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor _ _)).symm

theorem right_eq_factor :
    t.right k q hr = (CofibrantExists.prodStratum k q hl hr).factor (rightIdx k q hl hr) :=
  ((concat_factor_right t k q hl hr (FlowFactors.top _) (FlowFactors.top _) (rightIdx k q hl hr)
    ⟨0, Nat.one_pos⟩ rfl).trans (FlowFactors.top_factor _ _)).symm

theorem idx_cases (i : Fin (CofibrantExists.prodStratum k q hl hr).m) :
    i = leftIdx k q hl hr ∨ i = rightIdx k q hl hr := by
  have h2 : i.val < 2 := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val = 1 by omega))

/-- The blocks of the glued decomposition are the pieces it was glued from. -/
theorem words_glue
    (y : ∀ i : Fin (CofibrantExists.prodStratum k q hl hr).m,
      FlowFactors ((CofibrantExists.prodStratum k q hl hr).factor i))
    (e : Coarsens (concat t k q hl hr
        (cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm) (y (leftIdx k q hl hr)))
        (cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm) (y (rightIdx k q hl hr))))
      (CofibrantExists.prodStratum k q hl hr)) :
    ∀ i, word e i = y i := by
  let i0 := leftIdx k q hl hr
  let i1 := rightIdx k q hl hr
  have hA : t.left k q hl = (CofibrantExists.prodStratum k q hl hr).factor i0 :=
    left_eq_factor k q hl hr
  have hB : t.right k q hr = (CofibrantExists.prodStratum k q hl hr).factor i1 :=
    right_eq_factor k q hl hr
  let w := concat t k q hl hr (cast (congrArg FlowFactors hA.symm) (y i0))
    (cast (congrArg FlowFactors hB.symm) (y i1))
  have hell : w.ell = (y i0).ell + (y i1).ell := concatC_ell t k q hl hr hA hB (y i0) (y i1)
  have hmm : w.m = (y i0).m + (y i1).m := concatC_m t k q hl hr hA hB (y i0) (y i1)
  have ha0 : ((CofibrantExists.prodStratum k q hl hr).a i0.castSucc).val = 0 := by
    have e0 : i0.castSucc = 0 := rfl
    rw [e0, (CofibrantExists.prodStratum k q hl hr).a_first]
    rfl
  have ha1 : ((CofibrantExists.prodStratum k q hl hr).a i1.castSucc).val = k.val := by
    have := concatC_a_right t k q hl hr rfl rfl (FlowFactors.top (t.left k q hl))
      (FlowFactors.top (t.right k q hr)) i1.castSucc 0 rfl
    refine this.trans ?_
    rw [(FlowFactors.top (t.right k q hr)).a_first]
    rfl
  have vert0 : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i0).ell + 1)), r.val = r'.val →
      w.j r = ((CofibrantExists.prodStratum k q hl hr).pos i0).emb ((y i0).j r') := by
    intro r r' h
    apply Fin.ext
    rw [prodStratum_pos, ha0, Nat.zero_add]
    exact concatC_j_left t k q hl hr hA hB (y i0) (y i1) r r' h
  have vert1 : ∀ (r : Fin (w.ell + 1)) (r' : Fin ((y i1).ell + 1)),
      r.val = (y i0).ell + r'.val →
      w.j r = ((CofibrantExists.prodStratum k q hl hr).pos i1).emb ((y i1).j r') := by
    intro r r' h
    apply Fin.ext
    rw [prodStratum_pos, ha1]
    exact concatC_j_right t k q hl hr hA hB (y i0) (y i1) r r' h
  have brk0 : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i0).m + 1)), r.val = r'.val →
      bp w r = CofibrantExists.shift i0 (bp (y i0) r') := by
    intro r r' h
    refine Prod.ext ?_ (concatC_label_left t k q hl hr hA hB (y i0) (y i1) r r' h)
    exact vert0 _ _ (concatC_a_left t k q hl hr hA hB (y i0) (y i1) r r' h)
  have brk1 : ∀ (r : Fin (w.m + 1)) (r' : Fin ((y i1).m + 1)), r.val = (y i0).m + r'.val →
      bp w r = CofibrantExists.shift i1 (bp (y i1) r') := by
    intro r r' h
    refine Prod.ext ?_ (concatC_label_right t k q hl hr hA hB (y i0) (y i1) r r' h)
    exact vert1 _ _ (concatC_a_right t k q hl hr hA hB (y i0) (y i1) r r' h)
  have hi : ∀ i : Fin (CofibrantExists.prodStratum k q hl hr).m, i = i0 ∨ i = i1 :=
    idx_cases k q hl hr
  have hell' : (concat t k q hl hr
      (cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm) (y (leftIdx k q hl hr)))
      (cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm) (y (rightIdx k q hl hr)))).ell =
      (y i0).ell + (y i1).ell := hell
  have hmm' : (concat t k q hl hr
      (cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm) (y (leftIdx k q hl hr)))
      (cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm) (y (rightIdx k q hl hr)))).m =
      (y i0).m + (y i1).m := hmm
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

/-- The family of pieces over the two factors. -/
def fam (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    ∀ i : Fin (CofibrantExists.prodStratum k q hl hr).m,
      FlowFactors ((CofibrantExists.prodStratum k q hl hr).factor i) := fun i =>
  if h : i = leftIdx k q hl hr then
    cast (congrArg FlowFactors (h ▸ left_eq_factor k q hl hr)) a
  else
    cast (congrArg FlowFactors
      (((idx_cases k q hl hr i).resolve_left h) ▸ right_eq_factor k q hl hr)) b

theorem fam_left (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm)
      (fam k q hl hr a b (leftIdx k q hl hr)) = a := by
  unfold fam
  rw [dif_pos rfl, cast_cast, cast_eq]

theorem fam_right (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)) :
    cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm)
      (fam k q hl hr a b (rightIdx k q hl hr)) = b := by
  have hne : rightIdx k q hl hr ≠ leftIdx k q hl hr := fun h =>
    absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 0)
  unfold fam
  rw [dif_neg hne, cast_cast, cast_eq]

theorem words_concat (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))
    (e : Coarsens (concat t k q hl hr a b) (CofibrantExists.prodStratum k q hl hr)) :
    ∀ i, word e i = fam k q hl hr a b i := by
  have h := words_glue k q hl hr (fam k q hl hr a b)
  rw [fam_left, fam_right] at h
  exact h e

/-- A decomposition below the product stratum is glued from decompositions of the factors. -/
theorem exists_concat_of_le (u : FlowFactors t)
    (h : u ≤ CofibrantExists.prodStratum k q hl hr) :
    ∃ (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr)),
      u = concat t k q hl hr a b := by
  obtain ⟨e⟩ := (le_def _ _).mp h
  set a := cast (congrArg FlowFactors (left_eq_factor k q hl hr).symm)
    (word e (leftIdx k q hl hr)) with ha
  set b := cast (congrArg FlowFactors (right_eq_factor k q hl hr).symm)
    (word e (rightIdx k q hl hr)) with hb
  have hw : concat t k q hl hr a b ≤ CofibrantExists.prodStratum k q hl hr :=
    concat_mono (FlowFactors.le_top a) (FlowFactors.le_top b)
  obtain ⟨e'⟩ := (le_def _ _).mp hw
  have hy := words_concat k q hl hr a b e'
  have hf : ∀ i, fam k q hl hr a b i = word e i := by
    intro i
    unfold fam
    rcases idx_cases k q hl hr i with rfl | rfl
    · rw [dif_pos rfl, ha, cast_cast, cast_eq]
    · have hne : rightIdx k q hl hr ≠ leftIdx k q hl hr := fun h =>
        absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 0)
      rw [dif_neg hne, hb, cast_cast, cast_eq]
  refine ⟨a, b, le_antisymm ?_ ?_⟩
  · exact le_of_word e e' fun i => le_of_eq (by rw [hy, hf])
  · exact le_of_word e' e fun i => le_of_eq (by rw [hy, hf])

theorem le_of_concat_le (a a' : FlowFactors (t.left k q hl)) (b b' : FlowFactors (t.right k q hr))
    (h : concat t k q hl hr a b ≤ concat t k q hl hr a' b') : a ≤ a' ∧ b ≤ b' := by
  have hw : concat t k q hl hr a' b' ≤ CofibrantExists.prodStratum k q hl hr :=
    concat_mono (FlowFactors.le_top a') (FlowFactors.le_top b')
  obtain ⟨e'⟩ := (le_def _ _).mp hw
  obtain ⟨d⟩ := (le_def _ _).mp h
  have h1 := words_concat k q hl hr a b (d.trans e')
  have h2 := words_concat k q hl hr a' b' e'
  have m0 := word_mono d e' (leftIdx k q hl hr)
  have m1 := word_mono d e' (rightIdx k q hl hr)
  rw [h1, h2] at m0 m1
  have hne : rightIdx k q hl hr ≠ leftIdx k q hl hr := fun h =>
    absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 0)
  unfold fam at m0 m1
  rw [dif_pos rfl, dif_pos rfl] at m0
  rw [dif_neg hne, dif_neg hne] at m1
  exact ⟨(flowCast_le (left_eq_factor k q hl hr) _ a a').mp m0,
    (flowCast_le (right_eq_factor k q hl hr) _ b b').mp m1⟩

end Words

/-! ## Strata -/

section Strata

variable {Z : SemiBase} {P : Generators Z} (W : FModule TopCat.{0} P) {T A B : FlowTriple P}

theorem exists_prodStratum_of_le (d : ProdDatum T A B) (s : FModule.Strata W T)
    (hA : W.Supp A) (hB : W.Supp B)
    (h : s ≤ ImplicitAtlas.Full.FA.prodStratum W d (FModule.Strata.top W A hA)
      (FModule.Strata.top W B hB)) :
    ∃ (a : FModule.Strata W A) (b : FModule.Strata W B),
      s = ImplicitAtlas.Full.FA.prodStratum W d a b := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  have h' : s.1 ≤ CofibrantExists.prodStratum k q hl hr := h
  obtain ⟨a, b, e⟩ := exists_concat_of_le k q hl hr s.1 h'
  have hs := s.2
  rw [e] at hs
  have hm := (concat_size T k q hl hr a b).1
  have ha : ∀ j : Fin a.m, W.Supp (a.factor j) := fun j => by
    have := hs ⟨j.val, by have := j.isLt; omega⟩
    rwa [concat_factor_left T k q hl hr a b _ j rfl] at this
  have hb : ∀ j : Fin b.m, W.Supp (b.factor j) := fun j => by
    have := hs ⟨a.m + j.val, by have := j.isLt; omega⟩
    rwa [concat_factor_right T k q hl hr a b _ j rfl] at this
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext e⟩

theorem le_of_prodStratum_le (d : ProdDatum T A B) (a a' : FModule.Strata W A)
    (b b' : FModule.Strata W B)
    (h : ImplicitAtlas.Full.FA.prodStratum W d a b ≤
      ImplicitAtlas.Full.FA.prodStratum W d a' b') : a ≤ a' ∧ b ≤ b' := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact le_of_concat_le k q hl hr a.1 a'.1 b.1 b'.1 h

end Strata

/-! ## Saturated chains of pairs -/

section Lattice

variable {S U : Type} [PartialOrder S] [PartialOrder U]

theorem eq_of_rank_eq (r : S → ℕ) (hr : StrictAnti r) {n : ℕ} (α : Fin n → S) (hα : Monotone α)
    (k k' : Fin n) (h : r (α k) = r (α k')) : α k = α k' := by
  rcases le_total k k' with hk | hk
  · rcases eq_or_lt_of_le (hα hk) with e | e
    · exact e
    · exact absurd h (ne_of_gt (hr e))
  · rcases eq_or_lt_of_le (hα hk) with e | e
    · exact e.symm
    · exact absurd h (ne_of_lt (hr e))

/-- A chain of pairs along which the total rank drops by exactly one at each step, ending in rank
zero, is the flag of a lattice path over two flags. -/
theorem exists_lattice (rS : S → ℕ) (rU : U → ℕ) (hS : StrictAnti rS) (hU : StrictAnti rU)
    {p q : ℕ} (α : Fin (p + q + 1) → S) (β : Fin (p + q + 1) → U) (hα : Monotone α)
    (hβ : Monotone β) (hsum : ∀ k, rS (α k) + rU (β k) + k.val = p + q)
    (hne : ∀ k : Fin (p + q), α k.castSucc ≠ α k.succ ∨ β k.castSucc ≠ β k.succ)
    (hp : rS (α 0) = p) (hq : rU (β 0) = q) :
    ∃ (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag U q),
      ∀ k, σ (π.pos k).1 = α k ∧ τ (π.pos k).2 = β k := by
  have leS : ∀ k, rS (α k) ≤ p := fun k => hp ▸ hS.antitone (hα (Fin.zero_le k))
  have leU : ∀ k, rU (β k) ≤ q := fun k => hq ▸ hU.antitone (hβ (Fin.zero_le k))
  have zS : rS (α (Fin.last (p + q))) = 0 ∧ rU (β (Fin.last (p + q))) = 0 := by
    have := hsum (Fin.last (p + q))
    simp only [Fin.val_last] at this
    omega
  have step : ∀ k : Fin (p + q),
      (rS (α k.succ) + 1 = rS (α k.castSucc) ∧ rU (β k.succ) = rU (β k.castSucc)) ∨
      (rS (α k.succ) = rS (α k.castSucc) ∧ rU (β k.succ) + 1 = rU (β k.castSucc)) := by
    intro k
    have h1 := hsum k.succ
    have h2 := hsum k.castSucc
    simp only [Fin.val_succ, Fin.coe_castSucc] at h1 h2
    have m1 := hS.antitone (hα (Fin.castSucc_le_succ k))
    have m2 := hU.antitone (hβ (Fin.castSucc_le_succ k))
    omega
  let π : LatticePath p q :=
    { pos := fun k => (⟨p - rS (α k), by omega⟩, ⟨q - rU (β k), by omega⟩)
      start := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · simp [hp]
        · simp [hq]
      stop := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · simp [zS.1]
        · simp [zS.2]
      step := by
        intro k
        have := step k
        have a1 := leS k.succ
        have a2 := leS k.castSucc
        have b1 := leU k.succ
        have b2 := leU k.castSucc
        dsimp only
        omega }
  have v1 : ∀ k, ((π.pos k).1 : ℕ) = p - rS (α k) := fun _ => rfl
  have v2 : ∀ k, ((π.pos k).2 : ℕ) = q - rU (β k) := fun _ => rfl
  let i1 : Fin (p + 1) → Fin (p + q + 1) := fun i => Classical.choose (path_surj_fst π i)
  let i2 : Fin (q + 1) → Fin (p + q + 1) := fun i => Classical.choose (path_surj_snd π i)
  have s1 : ∀ i, rS (α (i1 i)) + i.val = p := by
    intro i
    have h : (π.pos (i1 i)).1 = i := Classical.choose_spec (path_surj_fst π i)
    have := congrArg Fin.val h
    rw [v1] at this
    have := leS (i1 i)
    omega
  have s2 : ∀ i, rU (β (i2 i)) + i.val = q := by
    intro i
    have h : (π.pos (i2 i)).2 = i := Classical.choose_spec (path_surj_snd π i)
    have := congrArg Fin.val h
    rw [v2] at this
    have := leU (i2 i)
    omega
  have m1 : StrictMono (fun i => α (i1 i)) := by
    intro i i' hii
    have h1 := s1 i
    have h2 := s1 i'
    have hlt : i.val < i'.val := hii
    refine lt_of_le_of_ne (hα ?_) fun e => ?_
    · by_contra hc
      have := hS.antitone (hα (le_of_not_le hc))
      omega
    · have e' : α (i1 i) = α (i1 i') := e
      rw [e'] at h1
      omega
  have m2 : StrictMono (fun i => β (i2 i)) := by
    intro i i' hii
    have h1 := s2 i
    have h2 := s2 i'
    have hlt : i.val < i'.val := hii
    refine lt_of_le_of_ne (hβ ?_) fun e => ?_
    · by_contra hc
      have := hU.antitone (hβ (le_of_not_le hc))
      omega
    · have e' : β (i2 i) = β (i2 i') := e
      rw [e'] at h1
      omega
  refine ⟨π, OrderEmbedding.ofStrictMono _ m1, OrderEmbedding.ofStrictMono _ m2, fun k => ?_⟩
  constructor
  · refine eq_of_rank_eq rS hS α hα _ _ ?_
    have h1 := s1 (π.pos k).1
    have h2 := v1 k
    have h3 := leS k
    omega
  · refine eq_of_rank_eq rU hU β hβ _ _ ?_
    have h1 := s2 (π.pos k).2
    have h2 := v2 k
    have h3 := leU k
    omega

end Lattice

end ImplicitAtlas.Full.FA.AugBoundaryProd
end
