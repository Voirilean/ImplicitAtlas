import ImplicitAtlas.Impl.Full.FA.FModuleStep.Slots
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Witness

/-! # Positions of the four steps of the product-face square (support for FA02DM)
Pardon §7.1, (7.1.1), (7.1.2), (7.1.6).  For the common coarsening `w` of a product `c₁ : u → v₁`
and a face map `c₂ : u → v₂`, the positions of the four elementary steps (`c₁` and `d₂` are
products, `c₂` and `d₁` are faces) are related as follows: the product slot of `d₂` is that of
`c₁`; the gap of `d₁` is that of `c₂`; the face slot of `d₁` is the face slot of `c₂` shifted by
the merged pair; the local cut of the product of `d₂` is that of `c₁` plus one when the new
vertex lies in the left merged factor; and the local index of `d₁` is that of `c₂` plus the cut
when the new vertex lies in the right merged factor.  Only the combinatorial data is used. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.ProdFaceDiamond
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {u v₁ v₂ : FlowFactors t}

/-- The breakpoint positions of a decomposition as a function on `ℕ`. -/
def Vn (v : FlowFactors t) (k : ℕ) : ℕ := if hk : k < v.m + 1 then (v.a ⟨k, hk⟩).val else 0

theorem Vn_fin (v : FlowFactors t) (k : Fin (v.m + 1)) : (v.a k).val = Vn v k.val := by
  simp [Vn]

theorem Vn_mono (v : FlowFactors t) {k k' : ℕ} (h : k ≤ k') (hk' : k' < v.m + 1) :
    Vn v k ≤ Vn v k' := by
  have hk : k < v.m + 1 := by omega
  simp only [Vn, dif_pos hk, dif_pos hk']
  exact Fin.le_def.mp (v.a_mono (Fin.le_def.mpr h))

/-- The breakpoints of `v₂` in terms of those of `u` and the gap of the inserted vertex. -/
theorem face_Vn (c : Coarsens u v₂) (h : c.IsFace) (g : ℕ)
    (skip : ∀ x : Fin (u.ell + 1), (c.ιj x).val = if x.val < g then x.val else x.val + 1)
    {k : ℕ} (hk : k < v₂.m + 1) :
    Vn v₂ k = if Vn u k < g then Vn u k else Vn u k + 1 := by
  have hku : k < u.m + 1 := by have := h.1; omega
  have e := c.a_comp ⟨k, hk⟩
  have e1 : c.ιa ⟨k, hk⟩ = ⟨k, hku⟩ := Fin.ext (face_ιa_val c h _)
  rw [e1] at e
  have := congrArg Fin.val e
  rw [skip] at this
  simp only [Vn, dif_pos hk, dif_pos hku]
  exact this

theorem factor_n_val (v : FlowFactors t) (i : Fin v.m) :
    (v.factor i).n = Vn v (i.val + 1) - Vn v i.val := by
  show (v.a i.succ).val - (v.a i.castSucc).val = _
  rw [Vn_fin v i.succ, Vn_fin v i.castSucc]
  rfl

section Arith

theorem arith_slot {s s' A B : ℕ}
    (a1 : A = if s' + 1 ≤ s then s' + 1 else s' + 1 + 1)
    (a2 : B = if s + 1 ≤ s then s + 1 else s + 1 + 1)
    (b1 : B = if s + 1 ≤ s' then s + 1 else s + 1 + 1)
    (b2 : A = if s' + 1 ≤ s' then s' + 1 else s' + 1 + 1) : s' = s := by
  split_ifs at a1 a2 b1 b2 <;> omega

theorem arith_gap {g g' : ℕ}
    (k1 : (if g < g' then g else g + 1) = if g < g then g else g + 1)
    (k2 : (if g' < g' then g' else g' + 1) = if g' < g then g' else g' + 1) : g' = g := by
  split_ifs at k1 k2 <;> omega

theorem arith_rel (X : ℕ → ℕ) {M s t i g ι0 ι1 : ℕ}
    (mono : ∀ a b, a ≤ b → b < M → X a ≤ X b)
    (hM0 : ι0 < M) (hM1 : ι1 < M) (hiM : i + 1 < M)
    (sk0 : ι0 = if t ≤ s then t else t + 1) (sk1 : ι1 = if t + 1 ≤ s then t + 1 else t + 1 + 1)
    (lo₁ : X ι0 < g) (hi₁ : g < X ι1) (lo₂ : X i < g) (hi₂ : g < X (i + 1)) :
    (i ≤ s → t = i) ∧ (s < i → t + 1 = i) := by
  have A : ι0 ≤ i := by
    by_contra hc
    have := mono (i + 1) ι0 (by omega) hM0
    omega
  have B : i < ι1 := by
    by_contra hc
    have := mono ι1 i (by omega) (by omega)
    omega
  split_ifs at sk0 sk1 <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> omega

theorem arith_idx {s t i ι : ℕ} (h1 : i ≤ s → t = i) (h2 : s < i → t + 1 = i)
    (hne : i ≠ s + 1) (sk : ι = if t ≤ s then t else t + 1) : ι = i := by
  split_ifs at sk <;> omega

theorem arith_idx_R {s t i ι : ℕ} (h2 : s < i → t + 1 = i) (hi : i = s + 1)
    (sk : ι = if t ≤ s then t else t + 1) : ι = s := by
  split_ifs at sk <;> omega

theorem arith_KL {g Xs Xs1 Ys Ys1 : ℕ} (hX : Xs ≤ Xs1)
    (fs : Ys = if Xs < g then Xs else Xs + 1) (fs1 : Ys1 = if Xs1 < g then Xs1 else Xs1 + 1)
    (lo : Ys < g) (hi : g < Ys1) : Xs1 - Xs + 1 = Ys1 - Ys := by
  split_ifs at fs fs1 <;> omega

theorem arith_KR {g Xs Xs1 Ys Ys1 : ℕ} (hX : Xs ≤ Xs1) (hY : Ys ≤ Ys1)
    (fs : Ys = if Xs < g then Xs else Xs + 1) (fs1 : Ys1 = if Xs1 < g then Xs1 else Xs1 + 1)
    (lo : Ys1 < g) : Xs1 - Xs = Ys1 - Ys ∧ g - Ys = (Ys1 - Ys) + (g - Ys1) := by
  split_ifs at fs fs1 <;> refine ⟨?_, ?_⟩ <;> omega

theorem arith_KO {g Xs Xs1 Ys Ys1 : ℕ} (hX : Xs ≤ Xs1) (hY : Ys ≤ Ys1)
    (fs : Ys = if Xs < g then Xs else Xs + 1) (fs1 : Ys1 = if Xs1 < g then Xs1 else Xs1 + 1)
    (h : g < Ys ∨ Ys1 < g) : Ys1 - Ys = Xs1 - Xs := by
  split_ifs at fs fs1 <;> omega

end Arith

section Relations
variable (c₁ : Coarsens u v₁) (h₁ : c₁.IsProd) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace)
  (p₁ : c₁.ProductPosition h₁) (p₂ : c₂.FacePosition h₂)
  (q₁ : (prodFaceD₁ c₁ h₁ c₂ h₂).FacePosition (prodFaceD₁_isFace c₁ h₁ c₂ h₂))
  (q₂ : (prodFaceD₂ c₁ c₂ h₂).ProductPosition (prodFaceD₂_isProd c₁ h₁ c₂ h₂))
include p₁ p₂ q₁ q₂

/-- The breakpoints of `w`: those of `v₂` at the positions kept by the product `c₁`. -/
theorem w_a_val (k : Fin (v₁.m + 1)) :
    ((prodFaceW c₁ c₂ h₂).a k).val = Vn v₂ (c₁.ιa k).val :=
  Vn_fin v₂ (wIa c₁ c₂ h₂ k)

/-- The product slot of `d₂` is the product slot of `c₁`. -/
theorem slot₂_val : q₂.slot.val = p₁.slot.val := by
  have hs₁ : p₁.slot.val < v₁.m := p₁.slot.isLt
  have hs₂ : q₂.slot.val < v₁.m := q₂.slot.isLt
  have i₁ : p₁.slot.val + 1 < v₁.m + 1 := by omega
  have i₂ : q₂.slot.val + 1 < v₁.m + 1 := by omega
  have a1 : (c₁.ιa ⟨q₂.slot.val + 1, i₂⟩).val =
      if q₂.slot.val + 1 ≤ p₁.slot.val then q₂.slot.val + 1 else q₂.slot.val + 1 + 1 :=
    p₁.skip ⟨q₂.slot.val + 1, i₂⟩
  have a2 : (c₁.ιa ⟨p₁.slot.val + 1, i₁⟩).val =
      if p₁.slot.val + 1 ≤ p₁.slot.val then p₁.slot.val + 1 else p₁.slot.val + 1 + 1 :=
    p₁.skip ⟨p₁.slot.val + 1, i₁⟩
  have b1 : (c₁.ιa ⟨p₁.slot.val + 1, i₁⟩).val =
      if p₁.slot.val + 1 ≤ q₂.slot.val then p₁.slot.val + 1 else p₁.slot.val + 1 + 1 :=
    q₂.skip ⟨p₁.slot.val + 1, i₁⟩
  have b2 : (c₁.ιa ⟨q₂.slot.val + 1, i₂⟩).val =
      if q₂.slot.val + 1 ≤ q₂.slot.val then q₂.slot.val + 1 else q₂.slot.val + 1 + 1 :=
    q₂.skip ⟨q₂.slot.val + 1, i₂⟩
  exact arith_slot a1 a2 b1 b2

/-- The vertex inserted by `d₁` is the vertex inserted by `c₂`. -/
theorem gap_eq : q₁.gap = p₂.gap := by
  have e1 : v₂.ell = u.ell + 1 := h₂.2
  have e2 : v₁.ell = u.ell := h₁.2
  have bnd1 : q₁.gap < v₂.ell := q₁.bound
  have bnd2 : p₂.gap < v₂.ell := p₂.bound
  have key : ∀ x : Fin (v₁.ell + 1),
      (if x.val < q₁.gap then x.val else x.val + 1) =
        if x.val < p₂.gap then x.val else x.val + 1 :=
    fun x => (q₁.skip x).symm.trans (p₂.skip (x.cast (congrArg Nat.succ h₁.2)))
  exact arith_gap (key ⟨p₂.gap, by omega⟩) (key ⟨q₁.gap, by omega⟩)

theorem face_bounds : Vn v₂ p₂.slot.val < p₂.gap ∧ p₂.gap < Vn v₂ (p₂.slot.val + 1) :=
  ⟨lt_of_eq_of_lt (Vn_fin v₂ p₂.slot.castSucc).symm p₂.lo,
    lt_of_lt_of_eq p₂.hi (Vn_fin v₂ p₂.slot.succ)⟩

/-- The face slot of `d₁` in terms of that of `c₂` and the product slot of `c₁`. -/
theorem slot₁_rel :
    (p₂.slot.val ≤ p₁.slot.val → q₁.slot.val = p₂.slot.val) ∧
      (p₁.slot.val < p₂.slot.val → q₁.slot.val + 1 = p₂.slot.val) := by
  have g1 := gap_eq c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have lo₁ : Vn v₂ (c₁.ιa q₁.slot.castSucc).val < p₂.gap := by
    rw [← g1]
    exact lt_of_eq_of_lt (w_a_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ q₁.slot.castSucc).symm q₁.lo
  have hi₁ : p₂.gap < Vn v₂ (c₁.ιa q₁.slot.succ).val := by
    rw [← g1]
    exact lt_of_lt_of_eq q₁.hi (w_a_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ q₁.slot.succ)
  obtain ⟨lo₂, hi₂⟩ := face_bounds c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have sk0 : (c₁.ιa q₁.slot.castSucc).val =
      if q₁.slot.val ≤ p₁.slot.val then q₁.slot.val else q₁.slot.val + 1 :=
    p₁.skip q₁.slot.castSucc
  have sk1 : (c₁.ιa q₁.slot.succ).val =
      if q₁.slot.val + 1 ≤ p₁.slot.val then q₁.slot.val + 1 else q₁.slot.val + 1 + 1 :=
    p₁.skip q₁.slot.succ
  have bd0 : (c₁.ιa q₁.slot.castSucc).val < v₂.m + 1 := (wIa c₁ c₂ h₂ q₁.slot.castSucc).isLt
  have bd1 : (c₁.ιa q₁.slot.succ).val < v₂.m + 1 := (wIa c₁ c₂ h₂ q₁.slot.succ).isLt
  have bi : p₂.slot.val + 1 < v₂.m + 1 := Nat.succ_lt_succ p₂.slot.isLt
  exact arith_rel (Vn v₂) (fun a b h hb => Vn_mono v₂ h hb) bd0 bd1 bi sk0 sk1 lo₁ hi₁ lo₂ hi₂

/-- The local index of the face of `d₁`, in terms of the breakpoints of `v₂`. -/
theorem qk₁_eq : q₁.datum.k.val = p₂.gap - Vn v₂ (c₁.ιa q₁.slot.castSucc).val := by
  have g1 := gap_eq c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have := q₁.index
  rw [w_a_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂, g1] at this
  exact this

theorem pk₂_eq : p₂.datum.k.val = p₂.gap - Vn v₂ p₂.slot.val := by
  have := p₂.index
  rw [Vn_fin] at this
  exact this

/-- Away from the merged pair, the local index of the face of `d₁` is that of `c₂`. -/
theorem k₁_same (hne : p₂.slot.val ≠ p₁.slot.val + 1) : q₁.datum.k.val = p₂.datum.k.val := by
  have r := slot₁_rel c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have sk0 : (c₁.ιa q₁.slot.castSucc).val =
      if q₁.slot.val ≤ p₁.slot.val then q₁.slot.val else q₁.slot.val + 1 :=
    p₁.skip q₁.slot.castSucc
  have hidx := arith_idx r.1 r.2 hne sk0
  rw [qk₁_eq c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂, hidx, pk₂_eq c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂]

theorem cuts_basic :
    p₁.datum.k.val = Vn u (p₁.slot.val + 1) - Vn u p₁.slot.val ∧
    q₂.datum.k.val = Vn v₂ (p₁.slot.val + 1) - Vn v₂ p₁.slot.val ∧
    Vn v₂ p₁.slot.val =
      (if Vn u p₁.slot.val < p₂.gap then Vn u p₁.slot.val else Vn u p₁.slot.val + 1) ∧
    Vn v₂ (p₁.slot.val + 1) =
      (if Vn u (p₁.slot.val + 1) < p₂.gap then Vn u (p₁.slot.val + 1)
        else Vn u (p₁.slot.val + 1) + 1) ∧
    Vn u p₁.slot.val ≤ Vn u (p₁.slot.val + 1) ∧ Vn v₂ p₁.slot.val ≤ Vn v₂ (p₁.slot.val + 1) := by
  have hs₁ : p₁.slot.val < v₁.m := p₁.slot.isLt
  have e1 : v₁.m + 1 = u.m := h₁.1
  have e2 : v₂.m = u.m := h₂.1
  have cut₁ : p₁.datum.k.val = Vn u (p₁.slot.val + 1) - Vn u p₁.slot.val :=
    p₁.cut.trans (factor_n_val u _)
  have cut₂ : q₂.datum.k.val = Vn v₂ (q₂.slot.val + 1) - Vn v₂ q₂.slot.val :=
    q₂.cut.trans (factor_n_val v₂ _)
  rw [slot₂_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂] at cut₂
  refine ⟨cut₁, cut₂, ?_, ?_, ?_, ?_⟩
  · exact face_Vn c₂ h₂ p₂.gap p₂.skip (by omega)
  · exact face_Vn c₂ h₂ p₂.gap p₂.skip (by omega)
  · exact Vn_mono u (Nat.le_succ _) (by omega)
  · exact Vn_mono v₂ (Nat.le_succ _) (by omega)

theorem cuts_left (h : p₂.slot.val = p₁.slot.val) : p₁.datum.k.val + 1 = q₂.datum.k.val := by
  obtain ⟨c1, c2, f0, f1, hX, hY⟩ := cuts_basic c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  obtain ⟨lo, hi⟩ := face_bounds c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  rw [h] at lo hi
  rw [c1, c2]
  exact arith_KL hX f0 f1 lo hi

theorem cuts_right (h : p₂.slot.val = p₁.slot.val + 1) :
    p₁.datum.k.val = q₂.datum.k.val ∧ q₁.datum.k.val = q₂.datum.k.val + p₂.datum.k.val := by
  obtain ⟨c1, c2, f0, f1, hX, hY⟩ := cuts_basic c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  obtain ⟨lo, hi⟩ := face_bounds c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  rw [h] at lo hi
  have r := slot₁_rel c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have sk0 : (c₁.ιa q₁.slot.castSucc).val =
      if q₁.slot.val ≤ p₁.slot.val then q₁.slot.val else q₁.slot.val + 1 :=
    p₁.skip q₁.slot.castSucc
  have hidx := arith_idx_R r.2 h sk0
  have kk := arith_KR hX hY f0 f1 lo
  rw [qk₁_eq c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂, hidx, pk₂_eq c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂, h, c1, c2]
  exact kk

theorem cuts_other (h1 : p₂.slot.val ≠ p₁.slot.val) (h2 : p₂.slot.val ≠ p₁.slot.val + 1) :
    q₂.datum.k.val = p₁.datum.k.val := by
  obtain ⟨c1, c2, f0, f1, hX, hY⟩ := cuts_basic c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  obtain ⟨lo, hi⟩ := face_bounds c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have hs₁ : p₁.slot.val < v₁.m := p₁.slot.isLt
  have e1 : v₁.m + 1 = u.m := h₁.1
  have e2 : v₂.m = u.m := h₂.1
  have hi₀ : p₂.slot.val < v₂.m := p₂.slot.isLt
  rw [c1, c2]
  refine arith_KO hX hY f0 f1 ?_
  rcases Nat.lt_or_gt_of_ne h1 with hl | hg
  · left
    have := Vn_mono v₂ (show p₂.slot.val + 1 ≤ p₁.slot.val by omega) (by omega)
    omega
  · right
    have := Vn_mono v₂ (show p₁.slot.val + 1 ≤ p₂.slot.val by omega) (by omega)
    omega

/-- The label of the middle vertex is the same for the two products. -/
theorem mid_eq : (⟨_, p₁.datum.q⟩ : P.total) = ⟨_, q₂.datum.q⟩ := by
  have hs := slot₂_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂
  have e : c₂.ιa ((q₂.slot.succ.cast (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1).castSucc) =
      (p₁.slot.succ.cast h₁.1).castSucc :=
    Fin.ext (by rw [face_ιa_val c₂ h₂]; simp [hs])
  refine p₁.middle.trans ?_
  refine (congrArg (fun r => (⟨_, u.label r⟩ : P.total)) e.symm).trans ?_
  exact (c₂.label_comp _).symm.trans q₂.middle.symm

end Relations

end ImplicitAtlas.Full.FA.ProdFaceDiamond
end
