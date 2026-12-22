import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowIndex
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.FModuleDef

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory

/-
FA02A (proofs) · Pardon, arXiv:1309.2370v6, p. 53: the iterated-restriction identities for the
triples `(σ|[0…k],p,q)`, `(σ|[k…n],q,r)`, `(σ|[0…k̂…n],p,r)` of `FModuleDef.lean`.  They are the
triple equalities behind the associativity, face–face and product–face laws of an F-module.
-/

section IteratedRestrictions

variable {Z : SemiBase} {P : Generators Z}

/-! ### Iterated restrictions of triples (Pardon p. 53, the identities behind the commutation laws)

All identities are equalities of triples; generators of the inner triples are given in the
inner vertex sets and compared through the total generator set, so no cast appears. -/

/-- The face `[k … l]` of an `n`-simplex. -/
def slicePos {n : ℕ} (k l : Fin (n + 1)) (hkl : k ≤ l) : FactorPos n where
  m := l.val - k.val
  emb i := ⟨k.val + i.val, by have := i.isLt; have := l.isLt; omega⟩
  strict a b h := by
    have := Fin.lt_def.1 h
    show k.val + a.val < k.val + b.val
    omega

theorem slicePos_first_eq {n : ℕ} (k l : Fin (n + 1)) (hkl : k ≤ l) : k = (slicePos k l hkl).first :=
  Fin.ext (by simp [slicePos, FactorPos.first])

theorem slicePos_last_eq {n : ℕ} (k l : Fin (n + 1)) (hkl : k ≤ l) : l = (slicePos k l hkl).last := by
  have := Fin.le_def.1 hkl
  exact Fin.ext (by simp [slicePos, FactorPos.last]; omega)

/-- `(σ|[k…l], q, q')`. -/
def FlowTriple.mid (t : FlowTriple P) (k l : Fin (t.n + 1)) (hkl : k ≤ l)
    (q : P.gen (Z.vertexAt t.σ k)) (q' : P.gen (Z.vertexAt t.σ l))
    (h : 0 < l.val - k.val ∨ P.action _ q < P.action _ q') : FlowTriple P :=
  t.sub (slicePos k l hkl) ⟨_, q⟩ ⟨_, q'⟩
    (congrArg (Z.vertexAt t.σ) (slicePos_first_eq k l hkl))
    (congrArg (Z.vertexAt t.σ) (slicePos_last_eq k l hkl)) h

theorem FlowTriple.mid_p_total (t : FlowTriple P) (k l : Fin (t.n + 1)) (hkl : k ≤ l)
    (q : P.gen (Z.vertexAt t.σ k)) (q' : P.gen (Z.vertexAt t.σ l))
    (h : 0 < l.val - k.val ∨ P.action _ q < P.action _ q') :
    (⟨_, (t.mid k l hkl q q' h).p⟩ : P.total) = ⟨_, q⟩ := FlowTriple.sub_p_total _ _ _ _ _ _ _

theorem FlowTriple.mid_q_total (t : FlowTriple P) (k l : Fin (t.n + 1)) (hkl : k ≤ l)
    (q : P.gen (Z.vertexAt t.σ k)) (q' : P.gen (Z.vertexAt t.σ l))
    (h : 0 < l.val - k.val ∨ P.action _ q < P.action _ q') :
    (⟨_, (t.mid k l hkl q q' h).q⟩ : P.total) = ⟨_, q'⟩ := FlowTriple.sub_q_total _ _ _ _ _ _ _

theorem face_sigma_congr {m₁ m₂ n : ℕ} (σ : Z.cell n) (e₁ : Fin (m₁ + 1) → Fin (n + 1))
    (h₁ : StrictMono e₁) (e₂ : Fin (m₂ + 1) → Fin (n + 1)) (h₂ : StrictMono e₂) (hm : m₁ = m₂)
    (he : ∀ i : Fin (m₁ + 1), (e₁ i).val = (e₂ ⟨i.val, by have := i.isLt; omega⟩).val) :
    (⟨m₁, Z.face σ e₁ h₁⟩ : Σ n, Z.cell n) = ⟨m₂, Z.face σ e₂ h₂⟩ := by
  subst hm
  have : e₁ = e₂ := funext fun i => Fin.ext (he i)
  subst this
  rfl

theorem face_comp_sigma_congr {j k m₂ n : ℕ} (σ : Z.cell n) (e : Fin (k + 1) → Fin (n + 1))
    (he : StrictMono e) (e' : Fin (j + 1) → Fin (k + 1)) (he' : StrictMono e')
    (e₂ : Fin (m₂ + 1) → Fin (n + 1)) (h₂ : StrictMono e₂) (hm : j = m₂)
    (hv : ∀ i : Fin (j + 1), (e (e' i)).val = (e₂ ⟨i.val, by have := i.isLt; omega⟩).val) :
    (⟨j, Z.face (Z.face σ e he) e' he'⟩ : Σ n, Z.cell n) = ⟨m₂, Z.face σ e₂ h₂⟩ := by
  rw [Z.face_comp]
  exact face_sigma_congr σ (e ∘ e') (he.comp he') e₂ h₂ hm hv

theorem face_comp_sigma_congr₂ {j j₂ k k₂ n : ℕ} (σ : Z.cell n) (e : Fin (k + 1) → Fin (n + 1))
    (he : StrictMono e) (e' : Fin (j + 1) → Fin (k + 1)) (he' : StrictMono e')
    (f : Fin (k₂ + 1) → Fin (n + 1)) (hf : StrictMono f) (f' : Fin (j₂ + 1) → Fin (k₂ + 1))
    (hf' : StrictMono f') (hm : j = j₂)
    (hv : ∀ i : Fin (j + 1), (e (e' i)).val = (f (f' ⟨i.val, by have := i.isLt; omega⟩)).val) :
    (⟨j, Z.face (Z.face σ e he) e' he'⟩ : Σ n, Z.cell n) =
      ⟨j₂, Z.face (Z.face σ f hf) f' hf'⟩ := by
  rw [Z.face_comp, Z.face_comp]
  exact face_sigma_congr σ (e ∘ e') (he.comp he') (f ∘ f') (hf.comp hf') hm hv

theorem FlowTriple.left_left (t : FlowTriple P) (l k : Fin (t.n + 1))
    (q' : P.gen (Z.vertexAt t.σ l)) (hL : 0 < l.val ∨ P.action _ t.p < P.action _ q')
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (k₁ : Fin ((t.left l q' hL).n + 1)) (hk₁ : k₁.val = k.val)
    (q₁ : P.gen (Z.vertexAt (t.left l q' hL).σ k₁)) (hq₁ : (⟨_, q₁⟩ : P.total) = ⟨_, q⟩)
    (hl₁ : 0 < k₁.val ∨ P.action _ (t.left l q' hL).p < P.action _ q₁) :
    (t.left l q' hL).left k₁ q₁ hl₁ = t.left k q hl := by
  apply FlowTriple.ext_total
  · exact face_comp_sigma_congr t.σ (leftPos l).emb (leftPos l).strict (leftPos k₁).emb
      (leftPos k₁).strict (leftPos k).emb (leftPos k).strict hk₁ (fun i => rfl)
  · exact ((FlowTriple.left_p_total _ _ _ _).trans (FlowTriple.left_p_total t l q' hL)).trans
      (FlowTriple.left_p_total t k q hl).symm
  · exact (FlowTriple.left_q_total _ _ _ _).trans
      (hq₁.trans (FlowTriple.left_q_total t k q hl).symm)

theorem FlowTriple.right_left (t : FlowTriple P) (k l : Fin (t.n + 1)) (hkl : k ≤ l)
    (q : P.gen (Z.vertexAt t.σ k)) (q' : P.gen (Z.vertexAt t.σ l))
    (hL : 0 < l.val ∨ P.action _ t.p < P.action _ q')
    (hm : 0 < l.val - k.val ∨ P.action _ q < P.action _ q')
    (k₁ : Fin ((t.left l q' hL).n + 1)) (hk₁ : k₁.val = k.val)
    (q₁ : P.gen (Z.vertexAt (t.left l q' hL).σ k₁)) (hq₁ : (⟨_, q₁⟩ : P.total) = ⟨_, q⟩)
    (hr₁ : k₁.val < (t.left l q' hL).n ∨ P.action _ q₁ < P.action _ (t.left l q' hL).q) :
    (t.left l q' hL).right k₁ q₁ hr₁ = t.mid k l hkl q q' hm := by
  apply FlowTriple.ext_total
  · exact face_comp_sigma_congr t.σ (leftPos l).emb (leftPos l).strict (rightPos k₁).emb
      (rightPos k₁).strict (slicePos k l hkl).emb (slicePos k l hkl).strict
      (by show l.val - k₁.val = l.val - k.val; omega)
      (fun i => by show k₁.val + i.val = k.val + i.val; omega)
  · exact ((FlowTriple.right_p_total _ _ _ _).trans hq₁).trans
      (FlowTriple.mid_p_total t k l hkl q q' hm).symm
  · exact ((FlowTriple.right_q_total _ _ _ _).trans (FlowTriple.left_q_total t l q' hL)).trans
      (FlowTriple.mid_q_total t k l hkl q q' hm).symm

theorem FlowTriple.left_right (t : FlowTriple P) (k l : Fin (t.n + 1)) (hkl : k ≤ l)
    (q : P.gen (Z.vertexAt t.σ k)) (q' : P.gen (Z.vertexAt t.σ l))
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (hm : 0 < l.val - k.val ∨ P.action _ q < P.action _ q')
    (j : Fin ((t.right k q hr).n + 1)) (hj : j.val = l.val - k.val)
    (q₂ : P.gen (Z.vertexAt (t.right k q hr).σ j)) (hq₂ : (⟨_, q₂⟩ : P.total) = ⟨_, q'⟩)
    (hl₂ : 0 < j.val ∨ P.action _ (t.right k q hr).p < P.action _ q₂) :
    (t.right k q hr).left j q₂ hl₂ = t.mid k l hkl q q' hm := by
  apply FlowTriple.ext_total
  · exact face_comp_sigma_congr t.σ (rightPos k).emb (rightPos k).strict (leftPos j).emb
      (leftPos j).strict (slicePos k l hkl).emb (slicePos k l hkl).strict hj (fun i => rfl)
  · exact ((FlowTriple.left_p_total _ _ _ _).trans (FlowTriple.right_p_total t k q hr)).trans
      (FlowTriple.mid_p_total t k l hkl q q' hm).symm
  · exact ((FlowTriple.left_q_total _ _ _ _).trans hq₂).trans
      (FlowTriple.mid_q_total t k l hkl q q' hm).symm

theorem FlowTriple.right_right (t : FlowTriple P) (k l : Fin (t.n + 1)) (hkl : k ≤ l)
    (q : P.gen (Z.vertexAt t.σ k)) (q' : P.gen (Z.vertexAt t.σ l))
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (hr' : l.val < t.n ∨ P.action _ q' < P.action _ t.q)
    (j : Fin ((t.right k q hr).n + 1)) (hj : j.val = l.val - k.val)
    (q₂ : P.gen (Z.vertexAt (t.right k q hr).σ j)) (hq₂ : (⟨_, q₂⟩ : P.total) = ⟨_, q'⟩)
    (hr₂ : j.val < (t.right k q hr).n ∨ P.action _ q₂ < P.action _ (t.right k q hr).q) :
    (t.right k q hr).right j q₂ hr₂ = t.right l q' hr' := by
  apply FlowTriple.ext_total
  · have := Fin.le_def.1 hkl
    have := l.isLt
    exact face_comp_sigma_congr t.σ (rightPos k).emb (rightPos k).strict (rightPos j).emb
      (rightPos j).strict (rightPos l).emb (rightPos l).strict
      (by show (t.n - k.val) - j.val = t.n - l.val; omega)
      (fun i => by show k.val + (j.val + i.val) = l.val + i.val; omega)
  · exact ((FlowTriple.right_p_total _ _ _ _).trans hq₂).trans
      (FlowTriple.right_p_total t l q' hr').symm
  · exact ((FlowTriple.right_q_total _ _ _ _).trans (FlowTriple.right_q_total t k q hr)).trans
      (FlowTriple.right_q_total t l q' hr').symm


theorem FlowTriple.omit_omit (t : FlowTriple P) (k l : Fin (t.n + 1)) (hkl : k.val < l.val)
    (h0k : 0 < k.val) (hnk : k.val < t.n) (h0l : 0 < l.val) (hnl : l.val < t.n)
    (k₁ : Fin ((t.omit l h0l hnl).n + 1)) (hk₁ : k₁.val = k.val) (h0₁ : 0 < k₁.val)
    (hn₁ : k₁.val < (t.omit l h0l hnl).n)
    (l₁ : Fin ((t.omit k h0k hnk).n + 1)) (hl₁ : l₁.val = l.val - 1) (h0₂ : 0 < l₁.val)
    (hn₂ : l₁.val < (t.omit k h0k hnk).n) :
    (t.omit l h0l hnl).omit k₁ h0₁ hn₁ = (t.omit k h0k hnk).omit l₁ h0₂ hn₂ := by
  apply FlowTriple.ext_total
  · exact face_comp_sigma_congr₂ t.σ (omitPos l h0l hnl).emb (omitPos l h0l hnl).strict
      (omitPos k₁ h0₁ hn₁).emb (omitPos k₁ h0₁ hn₁).strict (omitPos k h0k hnk).emb
      (omitPos k h0k hnk).strict (omitPos l₁ h0₂ hn₂).emb (omitPos l₁ h0₂ hn₂).strict rfl
      (fun i => by
        simp only [omitPos, succAbove_val, Fin.val_mk]
        have := i.isLt
        split_ifs <;> omega)
  · exact ((FlowTriple.omit_p_total _ _ _ _).trans (FlowTriple.omit_p_total t l h0l hnl)).trans
      ((FlowTriple.omit_p_total _ _ _ _).trans (FlowTriple.omit_p_total t k h0k hnk)).symm
  · exact ((FlowTriple.omit_q_total _ _ _ _).trans (FlowTriple.omit_q_total t l h0l hnl)).trans
      ((FlowTriple.omit_q_total _ _ _ _).trans (FlowTriple.omit_q_total t k h0k hnk)).symm

/-- `σ|[0…ĵ…n]|[0…k−1] = σ|[0…k]|[0…ĵ…k]` for `0 < j < k`. -/
theorem FlowTriple.left_omit (t : FlowTriple P) (j k : Fin (t.n + 1)) (hjk : j.val < k.val)
    (h0 : 0 < j.val) (hn : j.val < t.n)
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (k₁ : Fin ((t.omit j h0 hn).n + 1)) (hk₁ : k₁.val + 1 = k.val)
    (q₁ : P.gen (Z.vertexAt (t.omit j h0 hn).σ k₁)) (hq₁ : (⟨_, q₁⟩ : P.total) = ⟨_, q⟩)
    (hl₁ : 0 < k₁.val ∨ P.action _ (t.omit j h0 hn).p < P.action _ q₁)
    (j₁ : Fin ((t.left k q hl).n + 1)) (hj₁ : j₁.val = j.val) (h0₁ : 0 < j₁.val)
    (hn₁ : j₁.val < (t.left k q hl).n) :
    (t.omit j h0 hn).left k₁ q₁ hl₁ = (t.left k q hl).omit j₁ h0₁ hn₁ := by
  apply FlowTriple.ext_total
  · exact face_comp_sigma_congr₂ t.σ (omitPos j h0 hn).emb (omitPos j h0 hn).strict
      (leftPos k₁).emb (leftPos k₁).strict (leftPos k).emb (leftPos k).strict
      (omitPos j₁ h0₁ hn₁).emb (omitPos j₁ h0₁ hn₁).strict
      (by show k₁.val = k.val - 1; omega)
      (fun i => by
        simp only [omitPos, leftPos, succAbove_val, Fin.val_mk]
        have := i.isLt
        split_ifs <;> omega)
  · exact ((FlowTriple.left_p_total _ _ _ _).trans (FlowTriple.omit_p_total t j h0 hn)).trans
      ((FlowTriple.omit_p_total _ _ _ _).trans (FlowTriple.left_p_total t k q hl)).symm
  · exact ((FlowTriple.left_q_total _ _ _ _).trans hq₁).trans
      ((FlowTriple.omit_q_total _ _ _ _).trans
        (FlowTriple.left_q_total t k q hl)).symm


/-- `σ|[0…ĵ…n]|[k−1…n−1] = σ|[k…n]` for `0 < j < k`. -/
theorem FlowTriple.right_omit_of_lt (t : FlowTriple P) (j k : Fin (t.n + 1))
    (hjk : j.val < k.val) (h0 : 0 < j.val) (hn : j.val < t.n)
    (q : P.gen (Z.vertexAt t.σ k)) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (k₁ : Fin ((t.omit j h0 hn).n + 1)) (hk₁ : k₁.val + 1 = k.val)
    (q₁ : P.gen (Z.vertexAt (t.omit j h0 hn).σ k₁)) (hq₁ : (⟨_, q₁⟩ : P.total) = ⟨_, q⟩)
    (hr₁ : k₁.val < (t.omit j h0 hn).n ∨ P.action _ q₁ < P.action _ (t.omit j h0 hn).q) :
    (t.omit j h0 hn).right k₁ q₁ hr₁ = t.right k q hr := by
  apply FlowTriple.ext_total
  · have := k.isLt
    exact face_comp_sigma_congr t.σ (omitPos j h0 hn).emb (omitPos j h0 hn).strict
      (rightPos k₁).emb (rightPos k₁).strict (rightPos k).emb (rightPos k).strict
      (by show (t.n - 1) - k₁.val = t.n - k.val; omega)
      (fun i => by
        simp only [omitPos, rightPos, succAbove_val, Fin.val_mk]
        have := i.isLt
        split_ifs <;> omega)
  · exact ((FlowTriple.right_p_total _ _ _ _).trans hq₁).trans
      (FlowTriple.right_p_total t k q hr).symm
  · exact ((FlowTriple.right_q_total _ _ _ _).trans (FlowTriple.omit_q_total t j h0 hn)).trans
      (FlowTriple.right_q_total t k q hr).symm

/-- `σ|[0…ĵ…n]|[0…k] = σ|[0…k]` for `k < j < n`. -/
theorem FlowTriple.left_omit_of_gt (t : FlowTriple P) (j k : Fin (t.n + 1))
    (hkj : k.val < j.val) (h0 : 0 < j.val) (hn : j.val < t.n)
    (q : P.gen (Z.vertexAt t.σ k)) (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (k₁ : Fin ((t.omit j h0 hn).n + 1)) (hk₁ : k₁.val = k.val)
    (q₁ : P.gen (Z.vertexAt (t.omit j h0 hn).σ k₁)) (hq₁ : (⟨_, q₁⟩ : P.total) = ⟨_, q⟩)
    (hl₁ : 0 < k₁.val ∨ P.action _ (t.omit j h0 hn).p < P.action _ q₁) :
    (t.omit j h0 hn).left k₁ q₁ hl₁ = t.left k q hl := by
  apply FlowTriple.ext_total
  · exact face_comp_sigma_congr t.σ (omitPos j h0 hn).emb (omitPos j h0 hn).strict
      (leftPos k₁).emb (leftPos k₁).strict (leftPos k).emb (leftPos k).strict hk₁
      (fun i => by
        simp only [omitPos, leftPos, succAbove_val, Fin.val_mk]
        have h1 : i.val < k₁.val + 1 := i.isLt
        split_ifs <;> omega)
  · exact ((FlowTriple.left_p_total _ _ _ _).trans (FlowTriple.omit_p_total t j h0 hn)).trans
      (FlowTriple.left_p_total t k q hl).symm
  · exact ((FlowTriple.left_q_total _ _ _ _).trans hq₁).trans
      (FlowTriple.left_q_total t k q hl).symm

/-- `σ|[k…n]|[0…ĵ₁…n−k] = σ|[0…ĵ…n]|[k…n−1]` for `k < j`, `j = k + j₁`, `0 < j₁ < n − k`. -/
theorem FlowTriple.omit_right (t : FlowTriple P) (k j : Fin (t.n + 1)) (hkj : k.val < j.val)
    (h0 : 0 < j.val) (hn : j.val < t.n)
    (q : P.gen (Z.vertexAt t.σ k)) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (j₁ : Fin ((t.right k q hr).n + 1)) (hj₁ : j.val = k.val + j₁.val) (h0₁ : 0 < j₁.val)
    (hn₁ : j₁.val < (t.right k q hr).n)
    (k₁ : Fin ((t.omit j h0 hn).n + 1)) (hk₁ : k₁.val = k.val)
    (q₁ : P.gen (Z.vertexAt (t.omit j h0 hn).σ k₁)) (hq₁ : (⟨_, q₁⟩ : P.total) = ⟨_, q⟩)
    (hr₁ : k₁.val < (t.omit j h0 hn).n ∨ P.action _ q₁ < P.action _ (t.omit j h0 hn).q) :
    (t.right k q hr).omit j₁ h0₁ hn₁ = (t.omit j h0 hn).right k₁ q₁ hr₁ := by
  apply FlowTriple.ext_total
  · have := k.isLt
    exact face_comp_sigma_congr₂ t.σ (rightPos k).emb (rightPos k).strict
      (omitPos j₁ h0₁ hn₁).emb (omitPos j₁ h0₁ hn₁).strict (omitPos j h0 hn).emb
      (omitPos j h0 hn).strict (rightPos k₁).emb (rightPos k₁).strict
      (by show (t.n - k.val) - 1 = (t.n - 1) - k₁.val; omega)
      (fun i => by
        simp only [omitPos, rightPos, succAbove_val, Fin.val_mk]
        have := i.isLt
        split_ifs <;> omega)
  · exact ((FlowTriple.omit_p_total _ _ _ _).trans (FlowTriple.right_p_total t k q hr)).trans
      ((FlowTriple.right_p_total _ _ _ _).trans hq₁).symm
  · exact ((FlowTriple.omit_q_total _ _ _ _).trans (FlowTriple.right_q_total t k q hr)).trans
      ((FlowTriple.right_q_total _ _ _ _).trans (FlowTriple.omit_q_total t j h0 hn)).symm


end IteratedRestrictions

end ImplicitAtlas.Full.FA
end
