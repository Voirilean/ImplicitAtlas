import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Specs.Full.SA.SectionEuler
open CategoryTheory TopologicalSpace Opposite Bundle
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
section Coeff

variable (R : Type) [CommRing R] (N K : ℕ)

abbrev modelHom := ModuleCat.of R (modelOrientation R K →ₗ[R] modelOrientation R N)

def modelPair {Z : Type} [TopologicalSpace Z] (U : Opens Z) :
    (locallyConstantOpen Z (modelHom R N K)).obj U →ₗ[R]
      (locallyConstantOpen Z (modelOrientation R K)).obj U →ₗ[R]
        (locallyConstantOpen Z (modelOrientation R N)).obj U :=
  show locallyConstantSections (modelHom R N K) U →ₗ[R]
    locallyConstantSections (modelOrientation R K) U →ₗ[R]
      locallyConstantSections (modelOrientation R N) U from
  LinearMap.mk₂ R
    (fun a b => ⟨fun z => a.1 z (b.1 z), by
      have ha : IsLocallyConstant a.1 := a.2
      have hb : IsLocallyConstant b.1 := b.2
      rw [IsLocallyConstant.iff_eventually_eq] at ha hb
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro z
      filter_upwards [ha z, hb z] with y hy hy'
      rw [hy, hy']⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun a b c => Subtype.ext (funext fun z => map_add (a.1 z) (b.1 z) (c.1 z)))
    (fun d a b => Subtype.ext (funext fun z => map_smul (a.1 z) d (b.1 z)))

end Coeff
section
variable {X R : Type} [TopologicalSpace X] [CommRing R] {H : HA.OpenModule R X} {m : ℕ}
theorem alt_ext {V : HA.OpenCechCover X} [LinearOrder V.ι]
    {c d : HA.CechCochains H V m} (hc : c ∈ HA.cechAlt H V m)
    (hd : d ∈ HA.cechAlt H V m) (he : ∀ t, StrictMono t → c t = d t) : c = d := by
  funext t
  by_cases ht : Function.Injective t
  · have hs : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have h1 := hc.2 (Tuple.sort t) t
    rw [he _ hs, hd.2] at h1
    have h2 := congrArg (fun y => ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) • y) h1
    simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h2
    exact h2.symm
  · rw [hc.1 t ht, hd.1 t ht]

end
variable {n : ℕ}
section HalfSpaceSplit

abbrev FaceLabel (n : ℕ) := Option (Fin n × Bool)

def labelRank (k : Fin (n+1)) : FaceLabel n → Fin (n+1)
  | none => k
  | some (i, _) => k.succAbove i

def positiveLabel : FaceLabel n → Prop
  | none => True
  | some (_, b) => b = true

theorem rank_none (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) : t k = none := by
  have h := ht k
  cases e : t k with
  | none => rfl
  | some v =>
    rw [e] at h
    exact (Fin.succAbove_ne k v.1 h).elim

theorem rank_some (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) (i : Fin n) :
    ∃ b, t (k.succAbove i) = some (i,b) := by
  have h := ht (k.succAbove i)
  cases e : t (k.succAbove i) with
  | none =>
    rw [e] at h
    exact (Fin.succAbove_ne k i h.symm).elim
  | some v =>
    rw [e] at h
    have h' : v.1 = i := Fin.succAbove_right_injective (p := k) h
    exact ⟨v.2, congrArg some (Prod.ext h' rfl)⟩

open scoped Classical in
theorem rank_det (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) :
    (halfSpaceMatrix n t).det = if ∀ i, positiveLabel (t i) then (-1 : ℤ)^k.val else 0 := by
  split
  next hall =>
    have e : (halfSpaceMatrix n t).submatrix Fin.succ k.succAbove = 1 := by
      ext i j
      obtain ⟨b, h⟩ := rank_some k t ht j
      have hb := hall (k.succAbove j)
      rw [h] at hb
      change b = true at hb
      change (if t (k.succAbove j) = some (i,true) then (1 : ℤ) else 0) = _
      rw [h, hb, Matrix.one_apply]
      simp [eq_comm]
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single k]
    · have hk : halfSpaceMatrix n t 0 k = 1 := if_pos (rank_none k t ht)
      rw [e, Matrix.det_one, hk, mul_one, mul_one]
    · intro i _ hi
      have hz : halfSpaceMatrix n t 0 i = 0 := by
        refine if_neg ?_
        intro hi'
        have h := ht i
        rw [hi'] at h
        exact hi h.symm
      rw [hz, mul_zero, zero_mul]
    · simp
  next h =>
    push_neg at h
    obtain ⟨i, hi⟩ := h
    cases e : t i with
    | none => rw [e] at hi; exact (hi trivial).elim
    | some v =>
      refine Matrix.det_eq_zero_of_row_eq_zero v.1.succ fun j => ?_
      refine if_neg ?_
      intro hj
      have h₁ := ht i
      have h₂ := ht j
      rw [e] at h₁
      rw [hj] at h₂
      have hij : i = j := h₁.symm.trans h₂
      rw [hij,hj] at hi
      exact hi rfl


variable {p q : ℕ}

def leftLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel p
  | none => none
  | some (i,b) => if h : i.val < p then some (⟨i.val,h⟩,b) else none

def rightLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel q
  | none => none
  | some (i,b) => if h : i.val < p then none else some (⟨i.val-p,by omega⟩,b)

def middle (p q : ℕ) : Fin (p+q+1) := ⟨p, by omega⟩

theorem rank_val (k : Fin (n+1)) (i : Fin n) (b : Bool) :
    (labelRank k (some (i,b))).val = if i.val < k.val then i.val else i.val+1 := by
  change (if i.val < k.val then i.castSucc else i.succ).val = _
  split <;> rfl

theorem rank_left (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) (i : Fin (p+1)) :
    labelRank (Fin.last p) (leftLabel p q (t (frontFace (show p+q=p+q from rfl) i))) = i := by
  have h := ht (frontFace (show p+q=p+q from rfl) i)
  cases e : t (frontFace (show p+q=p+q from rfl) i) with
  | none =>
    rw [e] at h
    have hh := congrArg Fin.val h
    exact Fin.ext hh
  | some v =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    rw [rank_val] at hh
    change (if v.1.val < p then v.1.val else v.1.val + 1) = i.val at hh
    simp only [leftLabel]
    split
    · rw [rank_val]
      simp only [Fin.val_last]
      split_ifs at *
      omega
    · change p = i.val
      split_ifs at hh
      omega

theorem rank_right (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) (i : Fin (q+1)) :
    labelRank 0 (rightLabel p q (t (backFace (show p+q=p+q from rfl) i))) = i := by
  have h := ht (backFace (show p+q=p+q from rfl) i)
  cases e : t (backFace (show p+q=p+q from rfl) i) with
  | none =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change p = p + i.val at hh
    exact (Nat.add_left_cancel (show p + 0 = p + i.val by simpa using hh))
  | some v =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    rw [rank_val] at hh
    change (if v.1.val < p then v.1.val else v.1.val + 1) = p + i.val at hh
    simp only [rightLabel]
    split
    · change 0 = i.val
      split_ifs at hh
      omega
    · rw [rank_val]
      simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
      split_ifs at hh
      omega


theorem split_det (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) :
    (halfSpaceMatrix (p+q) t).det =
      (halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det *
      (halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det := by
  classical
  have hL : ∀ i, labelRank (Fin.last p)
      ((leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl)) i) = i := rank_left t ht
  have hR : ∀ i, labelRank 0
      ((rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl)) i) = i := rank_right t ht
  rw [rank_det _ _ ht, rank_det _ _ hL, rank_det _ _ hR]
  by_cases h : ∀ i, positiveLabel (t i)
  · rw [if_pos h, if_pos, if_pos]
    · simp [middle]
    · intro i
      simp only [Function.comp_apply]
      specialize h (backFace (show p+q=p+q from rfl) i)
      cases e : t (backFace (show p+q=p+q from rfl) i) with
      | none => trivial
      | some v =>
        rw [e] at h
        simp only [rightLabel]
        split <;> [trivial; exact h]
    · intro i
      simp only [Function.comp_apply]
      specialize h (frontFace (show p+q=p+q from rfl) i)
      cases e : t (frontFace (show p+q=p+q from rfl) i) with
      | none => trivial
      | some v =>
        rw [e] at h
        simp only [leftLabel]
        split <;> [exact h; trivial]
  rw [if_neg h]
  push_neg at h
  obtain ⟨i, hi⟩ := h
  have hh := ht i
  cases e : t i with
  | none =>
    rw [e] at hi
    exact (hi trivial).elim
  | some v =>
    rw [e] at hi hh
    have hr := congrArg Fin.val hh
    rw [rank_val] at hr
    change (if v.1.val < p then v.1.val else v.1.val + 1) = i.val at hr
    by_cases hv : v.1.val < p
    · rw [if_neg, zero_mul]
      intro h
      have he : i.val ≤ p := by split_ifs at hr; omega
      let j : Fin (p+1) := ⟨i.val, by omega⟩
      specialize h j
      change positiveLabel (leftLabel p q (t i)) at h
      rw [e] at h
      simp only [leftLabel, dif_pos hv] at h
      exact hi h
    · have hz : ¬ ∀ i, positiveLabel
          ((rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl)) i) := by
        intro h
        have he : p ≤ i.val := by split_ifs at hr; omega
        let j : Fin (q+1) := ⟨i.val-p, by omega⟩
        specialize h j
        have hj : backFace (show p+q=p+q from rfl) j = i :=
          Fin.ext (Nat.add_sub_of_le he)
        simp only [Function.comp_apply, hj, e, rightLabel, dif_neg hv] at h
        exact hi h
      rw [if_neg hz, mul_zero]


def labelBool : FaceLabel n → Bool
  | none => false
  | some (_,b) => b

def labelCode (k : Fin (n+1)) (x : FaceLabel n) : ℕ :=
  2*(labelRank k x).val + if labelBool x then 1 else 0

theorem labelCode_injective (k : Fin (n+1)) : Function.Injective (labelCode k) := by
  intro x y e
  have he : labelRank k x = labelRank k y := by
    apply Fin.ext
    unfold labelCode at e
    split_ifs at e <;> omega
  have hb : labelBool x = labelBool y := by
    unfold labelCode at e
    rw [he] at e
    cases hx : labelBool x <;> cases hy : labelBool y <;> simp_all
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v => exact (Fin.succAbove_ne k v.1 he.symm).elim
  | some u =>
    cases y with
    | none => exact (Fin.succAbove_ne k u.1 he).elim
    | some v =>
      refine congrArg some (Prod.ext ?_ hb)
      exact Fin.succAbove_right_injective (p := k) he

def labelOrder (k : Fin (n+1)) : LinearOrder (FaceLabel n) :=
  LinearOrder.lift' _ (labelCode_injective k)

theorem label_rank_order (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : StrictMono (fun i => labelCode k (t i)))
    (hopp : ∀ i j a, t i = some (a,false) → t j = some (a,true) → False) :
    ∀ i, labelRank k (t i) = i := by
  have h : StrictMono (fun i => labelRank k (t i)) := by
    intro i j hij
    have he := ht hij
    change labelCode k (t i) < labelCode k (t j) at he
    unfold labelCode at he
    have hle : labelRank k (t i) ≤ labelRank k (t j) := by
      rw [Fin.le_def]
      split_ifs at he <;> omega
    refine lt_of_le_of_ne hle ?_
    intro h
    change labelRank k (t i) = labelRank k (t j) at h
    rw [h] at he
    have hb : labelBool (t i) = false ∧ labelBool (t j) = true := by
      cases hi : labelBool (t i) <;> cases hj : labelBool (t j) <;> simp_all
    obtain ⟨a, ha⟩ : ∃ a, t j = some (a,true) := by
      cases e : t j with
      | none => simp [e, labelBool] at hb
      | some v =>
        rw [e] at hb
        exact ⟨v.1, congrArg some (Prod.ext rfl hb.2)⟩
    rw [ha] at h
    cases e : t i with
    | none =>
      rw [e] at h
      exact Fin.succAbove_ne k a h.symm
    | some v =>
      rw [e] at h hb
      have h' : v.1 = a := Fin.succAbove_right_injective (p := k) h
      exact hopp i j a (e.trans (congrArg some (Prod.ext h' hb.1))) ha
  have hl := h.id_le
  have hr : StrictMono (fun i : Fin (n+1) => (labelRank k (t i.rev)).rev) :=
    fun _ _ hij => Fin.rev_lt_rev.mpr (h (Fin.rev_lt_rev.mpr hij))
  intro i
  have h₁ := hl i
  have h₂ := hr.id_le i.rev
  change i ≤ labelRank k (t i) at h₁
  change i.rev ≤ (labelRank k (t i.rev.rev)).rev at h₂
  rw [Fin.rev_rev, Fin.rev_le_rev] at h₂
  exact le_antisymm h₂ h₁


theorem patch_det (p q : ℕ) (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : StrictMono (fun i => labelCode (middle p q) (t i)))
    (x : HA.cechPatch (halfSpaceCover (p+q)).cover t) :
    (halfSpaceMatrix (p+q) t).det =
      (halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det *
      (halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det := by
  apply split_det
  refine label_rank_order _ _ ht ?_
  intro i j a hi hj
  have h₁ : x.val ∈ (halfSpaceCover (p+q)).cover.set (t i) := x.2 i
  have h₂ : x.val ∈ (halfSpaceCover (p+q)).cover.set (t j) := x.2 j
  rw [hi] at h₁
  rw [hj] at h₂
  exact lt_asymm (show x.val a < 0 from h₁) (show 0 < x.val a from h₂)

theorem ordered_model_pair {R : Type} [CommRing R] (p q : ℕ)
    (a : modelOrientation R q →ₗ[R] modelOrientation R (p+q)) (b : modelOrientation R q)
    (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : StrictMono (fun i => labelCode (middle p q) (t i)))
    (x : HA.cechPatch (halfSpaceCover (p+q)).cover t) :
    (halfSpaceCochain R (p+q) (a b) t).1 x =
    ((halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det • a)
      ((halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det • b) := by
  change (halfSpaceMatrix (p+q) t).det • a b = _
  rw [patch_det p q t ht x, LinearMap.smul_apply, map_zsmul, mul_smul]

variable (R : Type) [CommRing R] (p q : ℕ)

def firstHalf (a : modelHom R (p+q) q) :
    HA.CechCochains (locallyConstantOpen (VFC.Rn (p+q)) (modelHom R (p+q) q))
      (halfSpaceCover (p+q)).cover p :=
  fun t => ⟨fun _ => (halfSpaceMatrix p (leftLabel p q ∘ t)).det • a, IsLocallyConstant.const _⟩

def secondHalf (b : modelOrientation R q) :
    HA.CechCochains (locallyConstantOpen (VFC.Rn (p+q)) (modelOrientation R q))
      (halfSpaceCover (p+q)).cover q :=
  fun t => ⟨fun _ => (halfSpaceMatrix q (rightLabel p q ∘ t)).det • b, IsLocallyConstant.const _⟩

/-- Exact ordered-product calculation on the split Euclidean model,
including the two cases of an empty coordinate block. -/
theorem split_cup (a : modelOrientation R q →ₗ[R] modelOrientation R (p+q))
    (b : modelOrientation R q) :
    letI : LinearOrder (halfSpaceCover (p+q)).cover.ι := labelOrder (middle p q)
    Data.cupAlt (modelPair R (p+q) q) (halfSpaceCover (p+q)).cover
      (show p+q=p+q from rfl) (firstHalf R p q a) (secondHalf R p q b) =
    halfSpaceCochain R (p+q) (a b) := by
  letI : LinearOrder (halfSpaceCover (p+q)).cover.ι := labelOrder (middle p q)
  refine alt_ext (Data.cupAlt_mem _ _ _ _ _) (halfSpaceCochain_mem R (p+q) (a b)).1.1 ?_
  intro t ht
  rw [Data.cupAlt_strictMono _ _ _ _ _ t ht]
  exact Subtype.ext (funext fun x => (ordered_model_pair p q a b t ht x).symm)

end HalfSpaceSplit

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

