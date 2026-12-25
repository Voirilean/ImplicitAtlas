import Mathlib
import ImplicitAtlas.Specs.Full.DR.LocalDual
import ImplicitAtlas.Impl.Full.SA.DerivedVirtualClass.Comparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

/-!
# Pardon, Lemma A.9.12: the comparison `α` from (A.9.13) to rigid Čech cochains

Every rigid cover is `thickCover a` of a thickening `a`, and at a fixed stage the pullback along
"point ↦ piece containing it" is a homotopy equivalence: a section of this label map is a left
inverse, and the other composite is homotopic to the identity by the prism operator.  Passing to
the filtered colimits gives that `α` is a quasi-isomorphism.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.Alpha

open ImplicitAtlas.Full.SA

/-! ## The prism identity on tuples -/

section Prism
variable {α M : Type*} [AddCommGroup M] (τ : α → α)

def dF (a : ℕ) (f : ℕ → α) : ℕ → α := fun j => if j < a then f j else f (j + 1)

def pF (k : ℕ) (f : ℕ → α) : ℕ → α := fun j => if j ≤ k then f j else τ (f (j - 1))

def qF (k : ℕ) (f : ℕ → α) : ℕ → α := fun j => if j < k then f j else τ (f j)

theorem dF_pF_lt {a k : ℕ} (h : a < k) (f : ℕ → α) :
    dF a (pF τ k f) = pF τ (k - 1) (dF a f) := by
  funext j
  simp only [dF, pF]
  by_cases h1 : j < a
  · rw [if_pos h1, if_pos (by omega : j ≤ k), if_pos (by omega : j ≤ k - 1), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : j + 1 ≤ k
    · rw [if_pos h2, if_pos (by omega : j ≤ k - 1), if_neg h1]
    · rw [if_neg h2, if_neg (by omega : ¬ j ≤ k - 1), if_neg (by omega : ¬ j - 1 < a),
        show j - 1 + 1 = j by omega, show j + 1 - 1 = j by omega]

theorem dF_pF_gt {a k : ℕ} (h : k + 1 < a) (f : ℕ → α) :
    dF a (pF τ k f) = pF τ k (dF (a - 1) f) := by
  funext j
  simp only [dF, pF]
  by_cases h1 : j < a
  · rw [if_pos h1]
    by_cases h2 : j ≤ k
    · rw [if_pos h2, if_pos h2, if_pos (by omega : j < a - 1)]
    · rw [if_neg h2, if_neg h2, if_pos (by omega : j - 1 < a - 1)]
  · rw [if_neg h1, if_neg (by omega : ¬ j + 1 ≤ k), if_neg (by omega : ¬ j ≤ k),
      if_neg (by omega : ¬ j - 1 < a - 1), show j - 1 + 1 = j by omega,
      show j + 1 - 1 = j by omega]

theorem dF_pF_self (k : ℕ) (f : ℕ → α) : dF k (pF τ k f) = qF τ k f := by
  funext j
  simp only [dF, pF, qF]
  by_cases h1 : j < k
  · rw [if_pos h1, if_pos h1, if_pos (by omega : j ≤ k)]
  · rw [if_neg h1, if_neg h1, if_neg (by omega : ¬ j + 1 ≤ k), show j + 1 - 1 = j by omega]

theorem dF_pF_succ (k : ℕ) (f : ℕ → α) : dF (k + 1) (pF τ k f) = qF τ (k + 1) f := by
  funext j
  simp only [dF, pF, qF]
  by_cases h1 : j < k + 1
  · rw [if_pos h1, if_pos h1, if_pos (by omega : j ≤ k)]
  · rw [if_neg h1, if_neg h1, if_neg (by omega : ¬ j + 1 ≤ k), show j + 1 - 1 = j by omega]

theorem sum_lower (u : ℕ → ℕ → M) (p : ℕ) :
    (∑ k ∈ Finset.range (p + 1), ∑ a ∈ Finset.range k, u a (k - 1)) =
      ∑ b ∈ Finset.range (p + 1), ∑ k ∈ Finset.Ico b p, u b k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 - 1⟩) (fun y _ => ⟨y.2 + 1, y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h ⊢
    omega
  · rintro ⟨b, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h ⊢
    omega
  · rintro ⟨k, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    have : k - 1 + 1 = k := by omega
    simp [this]
  · rintro ⟨b, k⟩ _
    simp
  · rintro ⟨k, a⟩ _
    rfl

theorem sum_upper (u : ℕ → ℕ → M) (p : ℕ) :
    (∑ k ∈ Finset.range (p + 1), ∑ a ∈ Finset.Ico (k + 2) (p + 2), u (a - 1) k) =
      ∑ b ∈ Finset.range (p + 1), ∑ k ∈ Finset.range b, u b k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2 - 1, x.1⟩) (fun y _ => ⟨y.2, y.1 + 1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h ⊢
    omega
  · rintro ⟨b, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h ⊢
    omega
  · rintro ⟨k, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at h
    have : a - 1 + 1 = a := by omega
    simp [this]
  · rintro ⟨b, k⟩ _
    simp
  · rintro ⟨k, a⟩ _
    rfl

theorem prism (E : (ℕ → α) → M) (p : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.range (p + 1), ∑ a ∈ Finset.range (p + 2),
        ((-1 : ℤ) ^ (k + a)) • E (dF a (pF τ k f))) +
      (∑ b ∈ Finset.range (p + 1), ∑ k ∈ Finset.range p,
        ((-1 : ℤ) ^ (b + k)) • E (pF τ k (dF b f))) =
      E (qF τ 0 f) - E (qF τ (p + 1) f) := by
  set u : ℕ → ℕ → M := fun b k => ((-1 : ℤ) ^ (b + k)) • E (pF τ k (dF b f)) with hu
  have hsplit : ∀ k ∈ Finset.range (p + 1),
      (∑ a ∈ Finset.range (p + 2), ((-1 : ℤ) ^ (k + a)) • E (dF a (pF τ k f))) =
        -(∑ a ∈ Finset.range k, u a (k - 1)) +
          (E (qF τ k f) - E (qF τ (k + 1) f)) -
          (∑ a ∈ Finset.Ico (k + 2) (p + 2), u (a - 1) k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_range_add_sum_Ico _ (show k + 2 ≤ p + 2 by omega),
      Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 : (∑ a ∈ Finset.range k, ((-1 : ℤ) ^ (k + a)) • E (dF a (pF τ k f))) =
        -(∑ a ∈ Finset.range k, u a (k - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [dF_pF_lt τ ha, hu]
      dsimp only
      rw [show k + a = a + (k - 1) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    have e2 : (∑ a ∈ Finset.Ico (k + 2) (p + 2), ((-1 : ℤ) ^ (k + a)) • E (dF a (pF τ k f))) =
        -(∑ a ∈ Finset.Ico (k + 2) (p + 2), u (a - 1) k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ico] at ha
      rw [dF_pF_gt τ (by omega : k + 1 < a), hu]
      dsimp only
      rw [show k + a = a - 1 + k + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    rw [e1, e2, dF_pF_self, dF_pF_succ, Even.neg_one_pow ⟨k, rfl⟩,
      Odd.neg_one_pow (show Odd (k + (k + 1)) from ⟨k, by ring⟩), one_smul, neg_smul, one_smul]
    abel
  have htel : (∑ k ∈ Finset.range (p + 1), (E (qF τ k f) - E (qF τ (k + 1) f))) =
      E (qF τ 0 f) - E (qF τ (p + 1) f) :=
    Finset.sum_range_sub' (fun k => E (qF τ k f)) (p + 1)
  have hrest : (∑ b ∈ Finset.range (p + 1), ∑ k ∈ Finset.range p, u b k) =
      (∑ b ∈ Finset.range (p + 1), ∑ k ∈ Finset.range b, u b k) +
        ∑ b ∈ Finset.range (p + 1), ∑ k ∈ Finset.Ico b p, u b k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [Finset.sum_range_add_sum_Ico _ (by omega : b ≤ p)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, htel, sum_lower, sum_upper, hrest]
  abel

end Prism

/-! ## Signs -/

theorem pullSign_comp {I I' J : Type} [LinearOrder I] [LinearOrder I'] [LinearOrder J]
    (e : I' → I) (he : StrictMono e) (g : I → J) (S : Finset I') :
    pullSign g (S.image e) = pullSign (g ∘ e) S := by
  unfold pullSign inversions
  congr 1
  symm
  refine Finset.card_bij (fun ab _ => (e ab.1, e ab.2)) ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab ⊢
    exact ⟨⟨Finset.mem_image_of_mem e hab.1.1, Finset.mem_image_of_mem e hab.1.2⟩,
      he hab.2.1, hab.2.2⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he.injective h.1) (he.injective h.2)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hb
    obtain ⟨⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩, h1, h2⟩ := hb
    refine ⟨(x, y), ?_, Prod.ext ex ey⟩
    simp only [Finset.mem_filter, Finset.mem_product, Function.comp]
    rw [ex, ey]
    exact ⟨⟨hx, hy⟩, he.lt_iff_lt.mp (ex ▸ ey ▸ h1), h2⟩

theorem pullSign_strictMono {I J : Type} [LinearOrder I] [LinearOrder J] {g : I → J}
    (hg : StrictMono g) (S : Finset I) : pullSign g S = 1 := by
  unfold pullSign inversions
  rw [Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
  rintro ab _ ⟨h1, h2⟩
  exact lt_asymm (hg h1) h2

theorem image_orderEmb {J : Type} [LinearOrder J] (s : Finset J) {k : ℕ} (h : s.card = k) :
    Finset.univ.image (s.orderEmbOfFin h) = s := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

/-! ## The prism operator on a face system -/

section Cochain
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {J : Type} [LinearOrder J]
  (G : HA.KComplex R X) (φ : Finset J → KSet X)
  (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1)

local instance decSubset (s t : Set X) : Decidable (s ⊆ t) := Classical.dec _

/-- A cochain read on an arbitrary tuple of labels, restricted to `K`. -/
def ev {p : ℕ} {i : ℤ} (c : (faceSys G φ hφ).Column p i) (t : Fin (p + 1) → J) (K : KSet X) :
    (G.obj K).X i :=
  if h : (Finset.univ.image t).card = p + 1 ∧ K.1 ⊆ (φ (Finset.univ.image t)).1 then
    pullSign t Finset.univ • (G.res _ K h.2).f i (c ⟨Finset.univ.image t, h.1⟩)
  else 0

theorem ev_add {p : ℕ} {i : ℤ} (c c' : (faceSys G φ hφ).Column p i) (t : Fin (p + 1) → J)
    (K : KSet X) : ev G φ hφ (c + c') t K = ev G φ hφ c t K + ev G φ hφ c' t K := by
  unfold ev
  split_ifs with h
  · rw [Pi.add_apply, map_add, smul_add]
  · rw [add_zero]

theorem ev_smul {p : ℕ} {i : ℤ} (r : R) (c : (faceSys G φ hφ).Column p i) (t : Fin (p + 1) → J)
    (K : KSet X) : ev G φ hφ (r • c) t K = r • ev G φ hφ c t K := by
  unfold ev
  split_ifs with h
  · rw [Pi.smul_apply, map_smul]
    exact smul_comm _ _ _
  · rw [smul_zero]

theorem res_ev {p : ℕ} {i : ℤ} (c : (faceSys G φ hφ).Column p i) (t : Fin (p + 1) → J)
    (K L : KSet X) (h : L.1 ⊆ K.1) (hK : K.1 ⊆ (φ (Finset.univ.image t)).1) :
    (G.res K L h).f i (ev G φ hφ c t K) = ev G φ hφ c t L := by
  unfold ev
  by_cases hc : (Finset.univ.image t).card = p + 1
  · rw [dif_pos ⟨hc, hK⟩, dif_pos ⟨hc, h.trans hK⟩, map_zsmul]
    congr 1
    have e := congrArg (fun f => (f.f i) (c ⟨_, hc⟩)) (G.res_comp _ K L hK h)
    simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using e
  · rw [dif_neg (fun q => hc q.1), dif_neg (fun q => hc q.1), map_zero]

/-- The internal differential of a column, without sign. -/
def dCol {p : ℕ} (i j : ℤ) (c : (faceSys G φ hφ).Column p i) : (faceSys G φ hφ).Column p j :=
  fun T => (G.obj (φ T.val)).d i j (c T)

theorem d_ev {p : ℕ} (i j : ℤ) (c : (faceSys G φ hφ).Column p i) (t : Fin (p + 1) → J)
    (K : KSet X) : (G.obj K).d i j (ev G φ hφ c t K) = ev G φ hφ (dCol G φ hφ i j c) t K := by
  unfold ev
  split_ifs with h
  · rw [map_zsmul]
    congr 1
    exact congrArg (fun f => f (c ⟨_, h.1⟩)) ((G.res _ K h.2).comm i j)
  · rw [map_zero]

theorem ev_horizontal {p : ℕ} {i : ℤ} (c : (faceSys G φ hφ).Column p i)
    (t : Fin (p + 2) → J) (K : KSet X) (hK : K.1 ⊆ (φ (Finset.univ.image t)).1) :
    ev G φ hφ ((faceSys G φ hφ).horizontal p i c) t K =
      ∑ a : Fin (p + 2), ((-1 : ℤ) ^ (a : ℕ)) • ev G φ hφ c (t ∘ a.succAbove) K := by
  have hS : ∀ S : Finset (Fin (p + 2)), K.1 ⊆ (φ (S.image t)).1 := fun S =>
    hK.trans (hφ _ _ (Finset.image_subset_image (Finset.subset_univ S)))
  let D : PullDatum t (faceSys G (fun _ : Finset (Fin (p + 2)) => K) (fun _ _ _ => subset_rfl))
      (faceSys G φ hφ) :=
    { app := fun S => G.res (φ (S.image t)) K (hS S)
      naturality := fun S T h => by
        dsimp only [faceSys]
        rw [G.res_comp, G.res_comp] }
  have e := congrFun (D.column_horizontal p i c) ⟨Finset.univ, by simp⟩
  rw [PullDatum.column_apply, FaceSystem.horizontal_apply] at e
  have hl : ev G φ hφ ((faceSys G φ hφ).horizontal p i c) t K =
      if h : (Finset.univ.image t).card = p + 1 + 1 then
        pullSign t Finset.univ • (D.app Finset.univ).f i
          ((faceSys G φ hφ).horizontal p i c ⟨Finset.univ.image t, h⟩)
      else 0 := by
    unfold ev
    by_cases h : (Finset.univ.image t).card = p + 1 + 1
    · rw [dif_pos ⟨h, hK⟩, dif_pos h]
      rfl
    · rw [dif_neg (fun q => h q.1), dif_neg h]
  rw [hl, e]
  refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ (fun a => ?_)
  obtain ⟨a, ha⟩ := a
  change _ = ((-1 : ℤ) ^ (a : ℕ)) • ev G φ hφ c (t ∘ a.succAbove) K
  have hcard : (Finset.univ.filter (fun b => b < a)).card = (a : ℕ) := by
    rw [show Finset.univ.filter (fun b => b < a) = Finset.Iio a by ext; simp, Fin.card_Iio]
  have hsign : ∀ m : (G.obj K).X i, ((-1 : R) ^ (a : ℕ)) • m = ((-1 : ℤ) ^ (a : ℕ)) • m := by
    intro m
    rw [← Int.cast_smul_eq_zsmul R]
    push_cast
    rfl
  have hcol : ∀ (U : Finset (Fin (p + 2))) (hU : U.card = p + 1),
      Finset.univ.image a.succAbove = U →
      D.column p i c ⟨U, hU⟩ = ev G φ hφ c (t ∘ a.succAbove) K := by
    intro U hU hUa
    subst hUa
    have himg : (Finset.univ.image a.succAbove).image t =
        Finset.univ.image (t ∘ a.succAbove) := Finset.image_image
    have hsg : pullSign t (Finset.univ.image a.succAbove) =
        pullSign (t ∘ a.succAbove) Finset.univ := by
      convert pullSign_comp a.succAbove (Fin.strictMono_succAbove a) t Finset.univ
    rw [PullDatum.column_apply]
    unfold ev
    have hgen : ∀ (V : Finset J) (hV : V = Finset.univ.image (t ∘ a.succAbove))
        (hVK : K.1 ⊆ (φ V).1),
        (if h : V.card = p + 1 then
          pullSign t (Finset.univ.image a.succAbove) • (G.res (φ V) K hVK).f i (c ⟨V, h⟩)
        else 0) =
        if h : (Finset.univ.image (t ∘ a.succAbove)).card = p + 1 ∧
            K.1 ⊆ (φ (Finset.univ.image (t ∘ a.succAbove))).1 then
          pullSign (t ∘ a.succAbove) Finset.univ • (G.res _ K h.2).f i
            (c ⟨Finset.univ.image (t ∘ a.succAbove), h.1⟩)
        else 0 := by
      intro V hV hVK
      subst hV
      simp only [hsg]
      by_cases h : (Finset.univ.image (t ∘ a.succAbove)).card = p + 1
      · rw [dif_pos h, dif_pos ⟨h, hVK⟩]
      · rw [dif_neg h, dif_neg (fun q => h q.1)]
    exact hgen _ himg (hS _)
  have hmap : ∀ (U : Finset (Fin (p + 2))) (h : U ⊆ Finset.univ) (m : (G.obj K).X i),
      ((faceSys G (fun _ : Finset (Fin (p + 2)) => K) (fun _ _ _ => subset_rfl)).map U
        Finset.univ h).f i m = m := by
    intro U h m
    change (G.res K K _).f i m = m
    rw [G.res_id]
    rfl
  dsimp only
  rw [hmap, hcard]
  refine (hsign _).trans (congrArg _ (hcol _ _ ?_))
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  exact Fin.exists_succAbove_eq_iff

/-- The increasing enumeration of a simplex, extended constantly. -/
def tup {p : ℕ} (T : {T : Finset J // T.card = p + 1}) : ℕ → J :=
  fun j => T.val.orderEmbOfFin T.property ⟨min j p, by omega⟩

theorem tup_mem {p : ℕ} (T : {T : Finset J // T.card = p + 1}) (j : ℕ) : tup T j ∈ T.val :=
  Finset.orderEmbOfFin_mem _ _ _

theorem tup_fin {p : ℕ} (T : {T : Finset J // T.card = p + 1}) :
    (fun j : Fin (p + 1) => tup T j) = T.val.orderEmbOfFin T.property := by
  funext j
  unfold tup
  congr 1
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.mp j.2))

variable (τ : J → J)
  (hτ : ∀ T U : Finset J, U ⊆ T ∪ T.image τ → (φ T).1 ⊆ (φ U).1)

/-- The prism operator. -/
def H (p : ℕ) (i : ℤ) : (faceSys G φ hφ).Column (p + 1) i →ₗ[R] (faceSys G φ hφ).Column p i where
  toFun c T := ∑ k ∈ Finset.range (p + 1),
    ((-1 : ℤ) ^ k) • ev G φ hφ c (fun j : Fin (p + 2) => pF τ k (tup T) j) (φ T.val)
  map_add' c c' := by
    funext T
    simp only [ev_add, smul_add, Finset.sum_add_distrib]
    rfl
  map_smul' r c := by
    funext T
    simp only [ev_smul, RingHom.id_apply]
    change _ = r • ∑ k ∈ Finset.range (p + 1),
      ((-1 : ℤ) ^ k) • ev G φ hφ c (fun j : Fin (p + 2) => pF τ k (tup T) j) (φ T.val)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem H_apply (p : ℕ) (i : ℤ) (c : (faceSys G φ hφ).Column (p + 1) i)
    (T : {T : Finset J // T.card = p + 1}) :
    H G φ hφ τ p i c T = ∑ k ∈ Finset.range (p + 1),
      ((-1 : ℤ) ^ k) • ev G φ hφ c (fun j : Fin (p + 2) => pF τ k (tup T) j) (φ T.val) := rfl

include hτ in
theorem face_pF {p m : ℕ} (T : {T : Finset J // T.card = p + 1}) (k : ℕ) (f : ℕ → J)
    (hf : ∀ j, f j ∈ T.val) :
    (φ T.val).1 ⊆ (φ (Finset.univ.image (fun j : Fin m => pF τ k f j))).1 := by
  refine hτ _ _ fun x hx => ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  unfold pF
  split_ifs
  · exact Finset.mem_union_left _ (hf _)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem τ (hf _))

/-- The pull datum of the label map `τ`. -/
def Dτ : PullDatum τ (faceSys G φ hφ) (faceSys G φ hφ) :=
  faceDatum G φ hφ φ hφ τ (fun S => hτ S _ Finset.subset_union_right)

include hτ in
theorem column_identity (n : ℕ) (i : ℤ) (c : (faceSys G φ hφ).Column n i)
    (T : {T : Finset J // T.card = n + 1}) :
    (show (G.obj (φ T.val)).X i from H G φ hφ τ n i ((faceSys G φ hφ).horizontal n i c) T) +
      (∑ b ∈ Finset.range (n + 1), ∑ k ∈ Finset.range n,
        ((-1 : ℤ) ^ (b + k)) •
          ev G φ hφ c (fun j : Fin (n + 1) => pF τ k (dF b (tup T)) j) (φ T.val)) =
      (Dτ G φ hφ τ hτ).column n i c T - c T := by
  set E : (ℕ → J) → (G.obj (φ T.val)).X i :=
    fun g => ev G φ hφ c (fun j : Fin (n + 1) => g j) (φ T.val) with hE
  have h1 : H G φ hφ τ n i ((faceSys G φ hφ).horizontal n i c) T =
      ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 2),
        ((-1 : ℤ) ^ (k + a)) • E (dF a (pF τ k (tup T))) := by
    rw [H_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ev_horizontal G φ hφ c _ _ (face_pF φ τ hτ T k _ (tup_mem T)), Finset.smul_sum,
      ← Fin.sum_univ_eq_sum_range
        (fun a => ((-1 : ℤ) ^ (k + a)) • E (dF a (pF τ k (tup T)))) (n + 2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, ← pow_add]
    congr 1
    change ev G φ hφ c _ _ = ev G φ hφ c _ _
    congr 1
    funext j
    simp only [Function.comp, dF, Fin.succAbove]
    by_cases h : (j : ℕ) < (a : ℕ)
    · rw [if_pos (show j.castSucc < a from h), if_pos h]
      rfl
    · rw [if_neg (show ¬ j.castSucc < a from h), if_neg h]
      rfl
  have h0 : E (qF τ 0 (tup T)) = (Dτ G φ hφ τ hτ).column n i c T := by
    have hf : (fun j : Fin (n + 1) => qF τ 0 (tup T) j) =
        τ ∘ T.val.orderEmbOfFin T.property := by
      funext j
      unfold qF
      rw [if_neg (Nat.not_lt_zero _)]
      exact congrArg τ (congrFun (tup_fin T) j)
    have himg : Finset.univ.image (τ ∘ T.val.orderEmbOfFin T.property) = T.val.image τ := by
      rw [← Finset.image_image, image_orderEmb]
    have hsg : pullSign (τ ∘ T.val.orderEmbOfFin T.property) Finset.univ = pullSign τ T.val := by
      rw [← pullSign_comp _ (T.val.orderEmbOfFin T.property).strictMono τ Finset.univ,
        image_orderEmb]
    have hsub : (φ T.val).1 ⊆ (φ (T.val.image τ)).1 := hτ _ _ Finset.subset_union_right
    have hgen : ∀ (V : Finset J) (hV : V = T.val.image τ) (hVK : (φ T.val).1 ⊆ (φ V).1),
        (if h : V.card = n + 1 ∧ (φ T.val).1 ⊆ (φ V).1 then
          pullSign τ T.val • (G.res _ (φ T.val) h.2).f i (c ⟨V, h.1⟩)
        else 0) =
        (Dτ G φ hφ τ hτ).column n i c T := by
      intro V hV hVK
      subst hV
      rw [PullDatum.column_apply]
      by_cases h : (T.val.image τ).card = n + 1
      · rw [dif_pos h, dif_pos ⟨h, hVK⟩]
        rfl
      · rw [dif_neg h, dif_neg (fun q => h q.1)]
    rw [hE]
    dsimp only
    rw [hf]
    unfold ev
    rw [hsg]
    exact hgen _ himg (himg ▸ hsub)
  have h2 : E (qF τ (n + 1) (tup T)) = c T := by
    have hf : (fun j : Fin (n + 1) => qF τ (n + 1) (tup T) j) =
        T.val.orderEmbOfFin T.property := by
      funext j
      unfold qF
      rw [if_pos j.2]
      exact congrFun (tup_fin T) j
    have hgen : ∀ (V : Finset J) (hV : V = T.val) (hVc : V.card = n + 1)
        (hVK : (φ T.val).1 ⊆ (φ V).1),
        (G.res (φ V) (φ T.val) hVK).f i (c ⟨V, hVc⟩) = c T := by
      intro V hV hVc hVK
      subst hV
      rw [G.res_id]
      rfl
    have himg : Finset.univ.image (T.val.orderEmbOfFin T.property) = T.val :=
      image_orderEmb _ _
    rw [hE]
    dsimp only
    rw [hf]
    unfold ev
    rw [dif_pos ⟨himg.symm ▸ T.property, himg.symm ▸ subset_rfl⟩,
      pullSign_strictMono (T.val.orderEmbOfFin T.property).strictMono, one_smul]
    exact hgen _ himg _ _
  rw [h1, ← h0, ← h2]
  exact prism τ E n (tup T)

include hτ in
theorem horizontal_H (m : ℕ) (i : ℤ) (c : (faceSys G φ hφ).Column (m + 1) i)
    (T : {T : Finset J // T.card = m + 1 + 1}) :
    (faceSys G φ hφ).horizontal m i (H G φ hφ τ m i c) T =
      ∑ b ∈ Finset.range (m + 1 + 1), ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℤ) ^ (b + k)) •
          ev G φ hφ c (fun j : Fin (m + 1 + 1) => pF τ k (dF b (tup T)) j) (φ T.val) := by
  rw [FaceSystem.horizontal_apply,
    ← Fin.sum_univ_eq_sum_range (fun b => ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℤ) ^ (b + k)) •
        ev G φ hφ c (fun j : Fin (m + 1 + 1) => pF τ k (dF b (tup T)) j) (φ T.val)) (m + 1 + 1)]
  symm
  refine Fintype.sum_equiv (T.val.orderIsoOfFin T.property).toEquiv _ _ (fun b => ?_)
  set e := T.val.orderEmbOfFin T.property with he
  have hb : (((T.val.orderIsoOfFin T.property).toEquiv b : ↥T.val) : J) = e b := rfl
  have hmem : e b ∈ T.val := Finset.orderEmbOfFin_mem _ _ _
  have hcard : (T.val.filter (fun x => x < e b)).card = (b : ℕ) := by
    have h : T.val.filter (fun x => x < e b) = (Finset.Iio b).image e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
      constructor
      · rintro ⟨hx, hlt⟩
        rw [← image_orderEmb T.val T.property] at hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨y, e.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem _ _ _, e.lt_iff_lt.mpr hy⟩
    rw [h, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]
  have herase : (T.val.erase (e b)).card = m + 1 := by
    rw [Finset.card_erase_of_mem hmem, T.property]
    rfl
  have henum : e ∘ b.succAbove = (T.val.erase (e b)).orderEmbOfFin herase := by
    refine Finset.orderEmbOfFin_unique herase (fun x => ?_)
      (e.strictMono.comp (Fin.strictMono_succAbove b))
    exact Finset.mem_erase.mpr ⟨fun q => Fin.succAbove_ne b x (e.injective q),
      Finset.orderEmbOfFin_mem _ _ _⟩
  have htup : ∀ j, j < m + 1 → tup ⟨T.val.erase (e b), herase⟩ j = dF b (tup T) j := by
    intro j hj
    have h1 : tup ⟨T.val.erase (e b), herase⟩ j = e (b.succAbove ⟨j, hj⟩) := by
      have := congrFun (tup_fin ⟨T.val.erase (e b), herase⟩) ⟨j, hj⟩
      rw [this]
      exact (congrFun henum ⟨j, hj⟩).symm
    have h2 : ∀ x : Fin (m + 1 + 1), e x = tup T x := fun x => (congrFun (tup_fin T) x).symm
    rw [h1, h2]
    unfold dF Fin.succAbove
    by_cases h : j < (b : ℕ)
    · rw [if_pos h, if_pos (show (⟨j, hj⟩ : Fin (m + 1)).castSucc < b from h)]
      rfl
    · rw [if_neg h, if_neg (show ¬ (⟨j, hj⟩ : Fin (m + 1)).castSucc < b from h)]
      rfl
  have hgen : ∀ (x : J) (hx : x = e b) (h1 : (T.val.erase x).card = m + 1),
      ((-1 : R) ^ (T.val.filter (fun y => y < x)).card) •
        ((faceSys G φ hφ).map (T.val.erase x) T.val (Finset.erase_subset _ _)).f i
          (H G φ hφ τ m i c ⟨T.val.erase x, h1⟩) =
      ∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ ((b : ℕ) + k)) •
        ev G φ hφ c (fun j : Fin (m + 1 + 1) => pF τ k (dF b (tup T)) j) (φ T.val) := by
    intro x hx h1
    subst hx
    have hsign : ∀ z : (G.obj (φ T.val)).X i,
        ((-1 : R) ^ (b : ℕ)) • z = ((-1 : ℤ) ^ (b : ℕ)) • z := by
      intro z
      rw [← Int.cast_smul_eq_zsmul R]
      push_cast
      rfl
    change _ • (G.res (φ (T.val.erase (e b))) (φ T.val) _).f i _ = _
    rw [H_apply, map_sum, hcard]
    refine (hsign _).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [map_zsmul, smul_smul, ← pow_add,
      res_ev G φ hφ c _ _ _ _ (face_pF φ τ hτ ⟨T.val.erase (e b), herase⟩ k _ (tup_mem _))]
    congr 2
    funext j
    have hj := j.2
    unfold pF
    split_ifs with h
    · exact htup _ (by omega)
    · exact congrArg τ (htup _ (by omega))
  exact (hgen _ hb _).symm

include hτ in
theorem H_horizontal_zero (i : ℤ) (c : (faceSys G φ hφ).Column 0 i) :
    H G φ hφ τ 0 i ((faceSys G φ hφ).horizontal 0 i c) =
      (Dτ G φ hφ τ hτ).column 0 i c - c := by
  funext T
  have h := column_identity G φ hφ τ hτ 0 i c T
  simpa using h

include hτ in
theorem homotopy_column (m : ℕ) (i : ℤ) (c : (faceSys G φ hφ).Column (m + 1) i) :
    (faceSys G φ hφ).horizontal m i (H G φ hφ τ m i c) +
        H G φ hφ τ (m + 1) i ((faceSys G φ hφ).horizontal (m + 1) i c) =
      (Dτ G φ hφ τ hτ).column (m + 1) i c - c := by
  funext T
  have h := column_identity G φ hφ τ hτ (m + 1) i c T
  have h' := horizontal_H G φ hφ τ hτ m i c T
  change (faceSys G φ hφ).horizontal m i (H G φ hφ τ m i c) T +
    H G φ hφ τ (m + 1) i ((faceSys G φ hφ).horizontal (m + 1) i c) T = _
  rw [h']
  exact (add_comm _ _).trans h

theorem H_dCol (m : ℕ) (i j : ℤ) (c : (faceSys G φ hφ).Column (m + 1) i) :
    H G φ hφ τ m j (dCol G φ hφ i j c) = dCol G φ hφ i j (H G φ hφ τ m i c) := by
  funext T
  change _ = (G.obj (φ T.val)).d i j (H G φ hφ τ m i c T)
  rw [H_apply, H_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, d_ev]

/-- The prism operator along an equality of internal degrees. -/
def Hst (m : ℕ) {i j : ℤ} (e : i = j) :
    (faceSys G φ hφ).Column (m + 1) i →ₗ[R] (faceSys G φ hφ).Column m j := by
  subst j
  exact H G φ hφ τ m i

theorem vertical_eq (p : ℕ) (i j : ℤ) (c : (faceSys G φ hφ).Column p i) :
    (faceSys G φ hφ).vertical p i j c = ((-1 : R) ^ p) • dCol G φ hφ i j c := rfl

include hτ in
theorem Hst_hStep_zero {i j : ℤ} (e : i = j) (e' : j = i) (c : (faceSys G φ hφ).Column 0 i) :
    Hst G φ hφ τ 0 e' ((faceSys G φ hφ).hStep 0 e c) =
      (Dτ G φ hφ τ hτ).column 0 i c - c := by
  subst j
  exact H_horizontal_zero G φ hφ τ hτ i c

include hτ in
theorem Hst_hStep (m : ℕ) {i j k : ℤ} (e1 : j = i) (e2 : i = j) (e3 : k = i) (e4 : i = k)
    (c : (faceSys G φ hφ).Column (m + 1) i) :
    (faceSys G φ hφ).hStep m e1 (Hst G φ hφ τ m e2 c) +
        Hst G φ hφ τ (m + 1) e3 ((faceSys G φ hφ).hStep (m + 1) e4 c) =
      (Dτ G φ hφ τ hτ).column (m + 1) i c - c := by
  subst j
  subst k
  exact homotopy_column G φ hφ τ hτ m i c

theorem Hst_vertical (m : ℕ) {i i' j j' : ℤ} (e : i = j) (e' : i' = j')
    (c : (faceSys G φ hφ).Column (m + 1) i) :
    (faceSys G φ hφ).vertical m j j' (Hst G φ hφ τ m e c) +
      Hst G φ hφ τ m e' ((faceSys G φ hφ).vertical (m + 1) i i' c) = 0 := by
  subst j
  subst j'
  change (faceSys G φ hφ).vertical m i i' (H G φ hφ τ m i c) +
    H G φ hφ τ m i' ((faceSys G φ hφ).vertical (m + 1) i i' c) = 0
  rw [vertical_eq, vertical_eq, map_smul, H_dCol, ← add_smul, pow_succ, mul_neg_one,
    add_neg_cancel, zero_smul]

/-- The homotopy on the total complex, one column at a time. -/
def hOn (q : ℤ) : (p : ℕ) →
    (faceSys G φ hφ).Column p (q + 1 - (p : ℤ)) →ₗ[R] (faceSys G φ hφ).Cochains q
  | 0 => 0
  | m + 1 => DirectSum.lof R ℕ (fun p : ℕ => (faceSys G φ hφ).Column p (q - (p : ℤ))) m ∘ₗ
      Hst G φ hφ τ m (show q + 1 - ((m + 1 : ℕ) : ℤ) = q - (m : ℤ) by push_cast; ring)

def hTot (q : ℤ) : (faceSys G φ hφ).Cochains (q + 1) →ₗ[R] (faceSys G φ hφ).Cochains q :=
  DirectSum.toModule R ℕ _ (hOn G φ hφ τ q)

theorem hTot_lof_zero (q : ℤ) (c : (faceSys G φ hφ).Column 0 (q + 1 - ((0 : ℕ) : ℤ))) :
    hTot G φ hφ τ q (DirectSum.lof R ℕ
      (fun p : ℕ => (faceSys G φ hφ).Column p (q + 1 - (p : ℤ))) 0 c) = 0 := by
  unfold hTot
  rw [DirectSum.toModule_lof]
  rfl

theorem hTot_lof_succ (q : ℤ) (m : ℕ)
    (c : (faceSys G φ hφ).Column (m + 1) (q + 1 - ((m + 1 : ℕ) : ℤ))) :
    hTot G φ hφ τ q (DirectSum.lof R ℕ
        (fun p : ℕ => (faceSys G φ hφ).Column p (q + 1 - (p : ℤ))) (m + 1) c) =
      DirectSum.lof R ℕ (fun p : ℕ => (faceSys G φ hφ).Column p (q - (p : ℤ))) m
        (Hst G φ hφ τ m (show q + 1 - ((m + 1 : ℕ) : ℤ) = q - (m : ℤ) by push_cast; ring) c) := by
  unfold hTot
  rw [DirectSum.toModule_lof]
  rfl

include hτ in
theorem homotopy_total (q : ℤ) (x : (faceSys G φ hφ).Cochains (q + 1)) :
    (faceSys G φ hφ).cechD q (hTot G φ hφ τ q x) +
        hTot G φ hφ τ (q + 1) ((faceSys G φ hφ).cechD (q + 1) x) =
      (show (faceSys G φ hφ).Cochains (q + 1) from
        ((Dτ G φ hφ τ hτ).pullback.f (q + 1)) x) - x := by
  induction x using DirectSum.induction_on with
  | H_zero => simp only [map_zero, add_zero, sub_zero]
  | H_basic p c =>
    rw [← DirectSum.lof_eq_of R]
    rw [PullDatum.pullback_lof, FaceSystem.cechD_lof]
    cases p with
    | zero =>
      rw [hTot_lof_zero, map_zero, zero_add, map_add, hTot_lof_succ, hTot_lof_zero, add_zero,
        Hst_hStep_zero G φ hφ τ hτ, map_sub]
    | succ m =>
      rw [hTot_lof_succ, map_add, hTot_lof_succ, hTot_lof_succ, FaceSystem.cechD_lof,
        add_add_add_comm, ← map_add, ← map_add, Hst_hStep G φ hφ τ hτ,
        Hst_vertical G φ hφ τ, map_zero, add_zero, map_sub]
  | H_plus x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    exact sub_add_sub_comm _ _ _ _

include hτ in
/-- On cycles, the pullback along `τ` differs from the identity by a boundary. -/
theorem homotopy_cycle (n : ℤ) (w : (faceSys G φ hφ).total.X n)
    (hw : (faceSys G φ hφ).total.d n (n + 1) w = 0) :
    ∃ y : (faceSys G φ hφ).total.X (n - 1),
      (faceSys G φ hφ).total.d (n - 1) n y = ((Dτ G φ hφ τ hτ).pullback.f n) w - w := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, n = q + 1 := ⟨n - 1, by ring⟩
  have e : q + 1 - 1 = q := by ring
  rw [e]
  refine ⟨hTot G φ hφ τ q w, ?_⟩
  rw [(faceSys G φ hφ).total_d] at hw ⊢
  have h := homotopy_total G φ hφ τ hτ q w
  have hw' : (faceSys G φ hφ).cechD (q + 1) w = 0 := hw
  rw [hw', map_zero, add_zero] at h
  exact h

end Cochain

/-! ## One stage -/

section Stage
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
  (G : HA.KComplex R X) (a : SA.Thickening X)

/-- The stage of `α`, before passing to the colimit over rigid covers. -/
def stageMap : thickCech G a ⟶
    (faceSys G (rigidFaces (thickCover a)) (rigidFaces_antitone (thickCover a))).total :=
  (alphaDatum G a (thickCover a) le_rfl).pullback

/-- A point of every nonempty piece. -/
def pick : PieceLabel a.base → RigidIndex X := fun v => v.nonempty.some

theorem rigidPiece_pick : (rigidPiece a.base ∘ pick a) = id := by
  funext v
  exact PieceLabel.eq_of_mem (PieceLabel.mem_of a.base _) v.nonempty.some_mem

theorem piece_pick (S : Finset (PieceLabel a.base)) :
    (thickFace a S).1 ⊆ (rigidFaces (thickCover a) (S.image (pick a))).1 := by
  intro x hx
  change ∀ i ∈ S.image (pick a), x ∈ closure ((thickCover a).U i)
  refine Finset.forall_mem_image.mpr fun v hv => ?_
  have h : PieceLabel.of a.base (v.nonempty.some) = v := congrFun (rigidPiece_pick a) v
  change x ∈ closure (a.U (PieceLabel.of a.base v.nonempty.some) : Set X)
  rw [h]
  exact (mem_thickFace a S x).mp hx v hv

def back : (faceSys G (rigidFaces (thickCover a)) (rigidFaces_antitone (thickCover a))).total ⟶
    thickCech G a :=
  (faceDatum G (rigidFaces (thickCover a)) (rigidFaces_antitone (thickCover a))
    (thickFace a) (thickFace_mono a) (pick a) (piece_pick a)).pullback

theorem stageMap_back : stageMap G a ≫ back G a = 𝟙 _ := by
  have hc : ∀ S : Finset (PieceLabel a.base),
      (thickFace a S).1 ⊆ (thickFace a (S.image id)).1 := fun S => by
    rw [Finset.image_id]
  refine (faceDatum_comp G _ _ _ _ _ _ (pick a) (rigidPiece a.base) id (rigidPiece_pick a)
    _ _ hc).trans ?_
  exact faceDatum_id G _ _ id rfl hc

theorem tau_face (T U : Finset (RigidIndex X))
    (h : U ⊆ T ∪ T.image (pick a ∘ rigidPiece a.base)) :
    (rigidFaces (thickCover a) T).1 ⊆ (rigidFaces (thickCover a) U).1 := by
  intro x hx i hi
  rcases Finset.mem_union.mp (h hi) with hiT | hiT
  · exact hx i hiT
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hiT
    have e : PieceLabel.of a.base ((pick a ∘ rigidPiece a.base) j : X) =
        PieceLabel.of a.base (j : X) := congrFun (rigidPiece_pick a) (rigidPiece a.base j)
    change x ∈ closure (a.U (PieceLabel.of a.base ((pick a ∘ rigidPiece a.base) j : X)) : Set X)
    rw [e]
    exact hx j hj

theorem back_stageMap : back G a ≫ stageMap G a =
    (Dτ G (rigidFaces (thickCover a)) (rigidFaces_antitone (thickCover a))
      (pick a ∘ rigidPiece a.base) (tau_face a)).pullback :=
  faceDatum_comp G _ _ _ _ _ _ (rigidPiece a.base) (pick a) _ rfl _ _ _

theorem stage_injective (n : ℤ) (z : (thickCech G a).X n)
    (b : (faceSys G (rigidFaces (thickCover a))
      (rigidFaces_antitone (thickCover a))).total.X (n - 1))
    (h : (faceSys G (rigidFaces (thickCover a))
      (rigidFaces_antitone (thickCover a))).total.d (n - 1) n b = (stageMap G a).f n z) :
    ∃ c : (thickCech G a).X (n - 1), (thickCech G a).d (n - 1) n c = z := by
  refine ⟨(back G a).f (n - 1) b, ?_⟩
  rw [HA.differential_map_int, h]
  have e := congrArg (fun f => (f.f n) z) (stageMap_back G a)
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply, HomologicalComplex.id_f,
    ModuleCat.id_apply] using e

theorem stage_surjective (n : ℤ)
    (w : (faceSys G (rigidFaces (thickCover a)) (rigidFaces_antitone (thickCover a))).total.X n)
    (hw : (faceSys G (rigidFaces (thickCover a))
      (rigidFaces_antitone (thickCover a))).total.d n (n + 1) w = 0) :
    ∃ z : (thickCech G a).X n, (thickCech G a).d n (n + 1) z = 0 ∧
      ∃ b : (faceSys G (rigidFaces (thickCover a))
          (rigidFaces_antitone (thickCover a))).total.X (n - 1),
        (stageMap G a).f n z + (faceSys G (rigidFaces (thickCover a))
          (rigidFaces_antitone (thickCover a))).total.d (n - 1) n b = w := by
  obtain ⟨y, hy⟩ := homotopy_cycle G _ (rigidFaces_antitone (thickCover a)) _ (tau_face a) n w hw
  refine ⟨(back G a).f n w, ?_, -y, ?_⟩
  · rw [HA.differential_map_int, hw, map_zero]
  · have e : (stageMap G a).f n ((back G a).f n w) =
        ((Dτ G (rigidFaces (thickCover a)) (rigidFaces_antitone (thickCover a))
          (pick a ∘ rigidPiece a.base) (tau_face a)).pullback.f n) w := by
      have h := congrArg (fun f => (f.f n) w) (back_stageMap G a)
      simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using h
    rw [e, map_neg, hy]
    abel

theorem stageMap_step {b : SA.Thickening X} (h : a ≤ b) :
    thickStep G h ≫ stageMap G b =
      stageMap G a ≫ (RigidCech.kRefine G (thickCover_le h)).total := by
  have hle := thickCover_le h
  have h1 : thickStep G h ≫ (alphaDatum G b (thickCover b) le_rfl).pullback =
      (alphaDatum G a (thickCover b) hle).pullback := by
    refine faceDatum_comp G _ _ _ _ _ _ (rigidPiece b.base) (PieceLabel.coarse h.choose)
      (rigidPiece a.base) ?_ _ _ _
    funext x
    exact PieceLabel.coarse_of h.choose x
  have h2 : (alphaDatum G a (thickCover a) le_rfl).pullback ≫
        (RigidCech.kRefine G hle).total =
      (alphaDatum G a (thickCover b) hle).pullback := by
    have n := PullDatum.pullback_natural (alphaDatum G a (thickCover a) le_rfl)
      (alphaDatum G a (thickCover b) hle) (RigidCech.kRefine G hle)
      (FaceSystem.Hom.id (faceSys G (thickFace a) (thickFace_mono a))) (fun S => by
        change G.res _ _ _ ≫ G.res _ _ _ = 𝟙 _ ≫ G.res _ _ _
        rw [G.res_comp, Category.id_comp])
    rw [FaceSystem.Hom.total_id, Category.id_comp] at n
    exact n.symm
  exact h1.trans h2.symm

end Stage

/-! ## Thickenings of rigid covers -/

section Cofinal
variable {X : Type} [TopologicalSpace X]

/-- The partition of `X` into the fibres of the cover. -/
def fiberPieces (V : RigidCover X) : Pieces X := by
  classical
  exact
  { parts := V.finite_values.toFinset.image (fun W => {x | V.U x = W})
    pairwiseDisjoint := by
      intro E hE F hF hne
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨W', _, rfl⟩ := Finset.mem_image.mp hF
      refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
      have e : W = W' := (show V.U x = W from hx).symm.trans hx'
      rw [e]
    covers := fun x => ⟨{y | V.U y = V.U x},
      Finset.mem_image.mpr ⟨V.U x, V.finite_values.mem_toFinset.mpr ⟨x, rfl⟩, rfl⟩, rfl⟩ }

theorem fiberPieces_const (V : RigidCover X) {E : Set X} (hE : E ∈ (fiberPieces V).parts)
    {x y : X} (hx : x ∈ E) (hy : y ∈ E) : V.U x = V.U y := by
  classical
  obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hE
  exact (show V.U x = W from hx).trans (show V.U y = W from hy).symm

/-- A thickening with prescribed rigid cover, refining a given partition. -/
def ofCover (V : RigidCover X) (P : Pieces X) : SA.Thickening X where
  base := P.commonRefinement (fiberPieces V)
  U v := ⟨V.U v.nonempty.some, V.isOpen _⟩
  sub v := by
    obtain ⟨F, hF, hsub⟩ := Pieces.le_commonRefinement_right P (fiberPieces V) _ v.vertex.2
    have h : v.vertex.val ⊆ {x | V.U x = V.U v.nonempty.some} := fun x hx =>
      fiberPieces_const V hF (hsub hx) (hsub v.nonempty.some_mem)
    exact (closure_mono h).trans (V.closedFiber _)

theorem ofCover_value (V : RigidCover X) (P : Pieces X) (x : X) :
    (((ofCover V P).U (PieceLabel.of (ofCover V P).base x)) : Set X) = V.U x := by
  set v := PieceLabel.of (ofCover V P).base x
  obtain ⟨F, hF, hsub⟩ := Pieces.le_commonRefinement_right P (fiberPieces V) _ v.vertex.2
  exact fiberPieces_const V hF (hsub v.nonempty.some_mem)
    (hsub (PieceLabel.mem_of (ofCover V P).base x))

variable [CompactSpace X]

theorem thickCover_ofCover (V : RigidCover X) (P : Pieces X) :
    thickCover (ofCover V P) = V := by
  have h : (thickCover (ofCover V P)).U = V.U := funext fun x => ofCover_value V P x
  generalize thickCover (ofCover V P) = W at h
  cases W
  cases V
  cases h
  rfl

omit [CompactSpace X] in
theorem le_ofCover [CompactSpace X] (a : SA.Thickening X) (V : RigidCover X)
    (h : thickCover a ≤ V) : a ≤ ofCover V a.base := by
  refine ⟨Pieces.le_commonRefinement_left _ _, fun w => ?_⟩
  obtain ⟨x, hx⟩ := w.nonempty
  have hw : PieceLabel.of (ofCover V a.base).base x = w :=
    PieceLabel.eq_of_mem (PieceLabel.mem_of _ x) hx
  have hc : PieceLabel.coarse (Pieces.le_commonRefinement_left a.base (fiberPieces V)) w =
      PieceLabel.of a.base x :=
    PieceLabel.eq_of_mem (PieceLabel.subset_coarse _ w hx) (PieceLabel.mem_of a.base x)
  change (((ofCover V a.base).U w) : Set X) ⊆ a.U (PieceLabel.coarse _ w)
  rw [hc, ← hw, ofCover_value]
  exact h x

instance : Nonempty (SA.Thickening X) :=
  ⟨{ base :=
      { parts := {Set.univ}
        pairwiseDisjoint := by
          intro E hE F hF hne
          rw [Finset.mem_singleton] at hE hF
          exact absurd (hE.trans hF.symm) hne
        covers := fun x => ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩ }
     U := fun _ => ⊤
     sub := fun _ => Set.subset_univ _ }⟩

instance : IsDirected (SA.Thickening X) (· ≤ ·) := by
  refine ⟨fun a b => ?_⟩
  have h1 := Pieces.le_commonRefinement_left a.base b.base
  have h2 := Pieces.le_commonRefinement_right a.base b.base
  refine ⟨{ base := a.base.commonRefinement b.base
            U := fun w => a.U (PieceLabel.coarse h1 w) ⊓ b.U (PieceLabel.coarse h2 w)
            sub := fun w => Set.subset_inter
              ((closure_mono (PieceLabel.subset_coarse h1 w)).trans (a.sub _))
              ((closure_mono (PieceLabel.subset_coarse h2 w)).trans (b.sub _)) },
    ⟨h1, fun w => inf_le_left⟩, ⟨h2, fun w => inf_le_right⟩⟩

instance : IsDirected (RigidCover X) (· ≤ ·) :=
  ⟨fun V W => ⟨V.common W, V.le_common_left W, V.le_common_right W⟩⟩

end Cofinal

/-! ## Elements of filtered colimits of complexes -/

section Colim
variable {R : Type} [CommRing R] {J : Type} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
  (C : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

theorem colim_rep (n : ℤ) (z : (colimit C).X n) :
    ∃ (j : J) (y : (C.obj j).X n), (colimit.ι C j).f n y = z :=
  Concrete.isColimit_exists_rep (C ⋙ HomologicalComplex.eval _ _ n)
    (isColimitOfPreserves (HomologicalComplex.eval _ _ n) (colimit.isColimit C)) z

theorem colim_zero (n : ℤ) (j : J) (y : (C.obj j).X n) (h : (colimit.ι C j).f n y = 0) :
    ∃ (k : J) (f : j ⟶ k), (C.map f).f n y = 0 := by
  obtain ⟨k, f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq
    (C ⋙ HomologicalComplex.eval _ _ n)
    (isColimitOfPreserves (HomologicalComplex.eval _ _ n) (colimit.isColimit C))
    (i := j) (j := j) y (0 : (C.obj j).X n) (by
      change (colimit.ι C j).f n y = (colimit.ι C j).f n 0
      rw [h, map_zero])
  refine ⟨k, f, e.trans ?_⟩
  change (C.map g).f n 0 = 0
  rw [map_zero]

theorem colim_cycle (n : ℤ) (z : (colimit C).X n) (hz : (colimit C).d n (n + 1) z = 0) :
    ∃ (j : J) (y : (C.obj j).X n), (colimit.ι C j).f n y = z ∧ (C.obj j).d n (n + 1) y = 0 := by
  obtain ⟨j, y, rfl⟩ := colim_rep C n z
  rw [HA.differential_map_int] at hz
  obtain ⟨k, f, e⟩ := colim_zero C (n + 1) j _ hz
  refine ⟨k, (C.map f).f n y, ?_, ?_⟩
  · have h := congrArg (fun g => (g.f n) y) (colimit.w C f)
    simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using h
  · rw [HA.differential_map_int]
    exact e

end Colim

/-! ## The comparison is a quasi-isomorphism -/

section Main
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
  (G : HA.KComplex R X)

theorem alpha_isQuasiIso : HA.isQuasiIso (alpha G) := by
  have hα : ∀ (a : SA.Thickening X) (n : ℤ) (y : (thickCech G a).X n),
      (alpha G).f n ((thickIn G a).f n y) =
        (RigidCech.kCechIn G (thickCover a)).f n ((stageMap G a).f n y) := by
    intro a n y
    have h := congrArg (fun f => (f.f n) y) (thickIn_alpha G a)
    simpa only [alphaAt, stageMap, HomologicalComplex.comp_f, ModuleCat.comp_apply] using h
  have hin : ∀ {a b : SA.Thickening X} (h : a ≤ b) (n : ℤ) (y : (thickCech G a).X n),
      (thickIn G b).f n ((thickStep G h).f n y) = (thickIn G a).f n y := by
    intro a b h n y
    have e := congrArg (fun f => (f.f n) y) (colimit.w (thickFunctor G) (homOfLE h))
    simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply, thickIn] using e
  have kin : ∀ {V W : RigidCover X} (h : V ≤ W) (n : ℤ)
      (y : ((RigidCech.kCechFunctor G).obj V).X n),
      (RigidCech.kCechIn G W).f n (((RigidCech.kCechFunctor G).map (homOfLE h)).f n y) =
        (RigidCech.kCechIn G V).f n y := by
    intro V W h n y
    have e := congrArg (fun f => (f.f n) y) (colimit.w (RigidCech.kCechFunctor G) (homOfLE h))
    simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using e
  rw [HA.quasi_iff_cycle_criteria]
  constructor
  · intro n z hz hb
    obtain ⟨b, hb⟩ := hb
    obtain ⟨a, za, hza, hzd⟩ := colim_cycle (thickFunctor G) n z hz
    change (thickIn G a).f n za = z at hza
    change (thickCech G a).d n (n + 1) za = 0 at hzd
    obtain ⟨V, bV, hbV⟩ := colim_rep (RigidCech.kCechFunctor G) (n - 1) b
    change (RigidCech.kCechIn G V).f (n - 1) bV = b at hbV
    obtain ⟨W, hW1, hW2⟩ : ∃ W : RigidCover X, thickCover a ≤ W ∧ V ≤ W :=
      ⟨_, (thickCover a).le_common_left V, (thickCover a).le_common_right V⟩
    set u := ((RigidCech.kCechFunctor G).map (homOfLE hW1)).f n ((stageMap G a).f n za) -
      ((RigidCech.kCechFunctor G).obj W).d (n - 1) n
        (((RigidCech.kCechFunctor G).map (homOfLE hW2)).f (n - 1) bV) with hu
    have hu0 : (colimit.ι (RigidCech.kCechFunctor G) W).f n u = 0 := by
      change (RigidCech.kCechIn G W).f n u = 0
      have hd : (RigidCech.kCechIn G W).f n (((RigidCech.kCechFunctor G).obj W).d (n - 1) n
          (((RigidCech.kCechFunctor G).map (homOfLE hW2)).f (n - 1) bV)) =
          (RigidCech.kCech G).d (n - 1) n b := by
        refine (HA.differential_map_int (RigidCech.kCechIn G W) (n - 1) n _).symm.trans ?_
        rw [kin, hbV]
      rw [hu, map_sub, kin, hd, hb, ← hza, hα, sub_self]
    obtain ⟨W', f, hW'⟩ := colim_zero (RigidCech.kCechFunctor G) n W u hu0
    have hW' : ((RigidCech.kCechFunctor G).map f).f n u = 0 := hW'
    have haW' : thickCover a ≤ W' := hW1.trans (leOfHom f)
    have hle := le_ofCover a W' haW'
    have key : ∃ b' : ((RigidCech.kCechFunctor G).obj
          (thickCover (ofCover W' a.base))).X (n - 1),
        ((RigidCech.kCechFunctor G).obj (thickCover (ofCover W' a.base))).d (n - 1) n b' =
          (stageMap G (ofCover W' a.base)).f n ((thickStep G hle).f n za) := by
      have hs : (stageMap G (ofCover W' a.base)).f n ((thickStep G hle).f n za) =
          ((RigidCech.kCechFunctor G).map (homOfLE (thickCover_le hle))).f n
            ((stageMap G a).f n za) := by
        have h := congrArg (fun f => (f.f n) za) (stageMap_step G a hle)
        simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using h
      have hcov : thickCover (ofCover W' a.base) = W' := thickCover_ofCover W' a.base
      have htrans : ∀ (V' : RigidCover X) (hV' : V' = W') (h' : thickCover a ≤ V'),
          ∃ b' : ((RigidCech.kCechFunctor G).obj V').X (n - 1),
            ((RigidCech.kCechFunctor G).obj V').d (n - 1) n b' =
              ((RigidCech.kCechFunctor G).map (homOfLE h')).f n ((stageMap G a).f n za) := by
        intro V' hV' h'
        subst hV'
        refine ⟨((RigidCech.kCechFunctor G).map f).f (n - 1)
          (((RigidCech.kCechFunctor G).map (homOfLE hW2)).f (n - 1) bV), ?_⟩
        rw [HA.differential_map_int]
        have h1 : ((RigidCech.kCechFunctor G).map (homOfLE h')).f n ((stageMap G a).f n za) =
            ((RigidCech.kCechFunctor G).map f).f n
              (((RigidCech.kCechFunctor G).map (homOfLE hW1)).f n ((stageMap G a).f n za)) := by
          have e : homOfLE h' = homOfLE hW1 ≫ f := Subsingleton.elim _ _
          rw [e, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply]
        rw [hu, map_sub, sub_eq_zero] at hW'
        rw [h1, hW']
      obtain ⟨b', hb'⟩ := htrans _ hcov (thickCover_le hle)
      exact ⟨b', hb'.trans hs.symm⟩
    obtain ⟨b', hb'⟩ := key
    obtain ⟨c, hc⟩ := stage_injective G (ofCover W' a.base) n _ b' hb'
    refine ⟨(thickIn G (ofCover W' a.base)).f (n - 1) c, ?_⟩
    refine (HA.differential_map_int (thickIn G (ofCover W' a.base)) (n - 1) n c).trans ?_
    rw [hc, hin, hza]
  · intro n w hw
    obtain ⟨V, wV, hwV, hwd⟩ := colim_cycle (RigidCech.kCechFunctor G) n w hw
    change (RigidCech.kCechIn G V).f n wV = w at hwV
    have htrans : ∀ (V' : RigidCover X) (a : SA.Thickening X), thickCover a = V' →
        ∀ wV : ((RigidCech.kCechFunctor G).obj V').X n,
          ((RigidCech.kCechFunctor G).obj V').d n (n + 1) wV = 0 →
          ∃ z : (thickColim G).X n, (thickColim G).d n (n + 1) z = 0 ∧
            ∃ b' : (RigidCech.kCech G).X (n - 1),
              (alpha G).f n z + (RigidCech.kCech G).d (n - 1) n b' =
                (RigidCech.kCechIn G V').f n wV := by
      intro V' a ha wV hwd
      subst ha
      obtain ⟨z, hz, b, hb⟩ := stage_surjective G a n wV hwd
      refine ⟨(thickIn G a).f n z, ?_, (RigidCech.kCechIn G (thickCover a)).f (n - 1) b, ?_⟩
      · refine (HA.differential_map_int (thickIn G a) n (n + 1) z).trans ?_
        rw [hz, map_zero]
      · rw [hα]
        have hd : (RigidCech.kCech G).d (n - 1) n
              ((RigidCech.kCechIn G (thickCover a)).f (n - 1) b) =
            (RigidCech.kCechIn G (thickCover a)).f n
              (((RigidCech.kCechFunctor G).obj (thickCover a)).d (n - 1) n b) :=
          HA.differential_map_int (RigidCech.kCechIn G (thickCover a)) (n - 1) n b
        rw [hd, ← map_add]
        exact congrArg _ hb
    obtain ⟨z, hz, b', hb'⟩ := htrans V (ofCover V (Classical.arbitrary (SA.Thickening X)).base)
      (thickCover_ofCover _ _) wV hwd
    exact ⟨z, hz, b', hb'.trans hwV⟩

end Main

/-- Lemma A.9.12: `α` is a quasi-isomorphism for a finite local sheaf `F`. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.CompactModule R X), DR.finiteLocalSheaf F →
    HA.isQuasiIso (alpha (RigidCech.singleK F))

theorem proved : Statement := by
  intro R _ X _ _ _ F _
  exact alpha_isQuasiIso (RigidCech.singleK F)

end ImplicitAtlas.Full.DR.CompactDual.Alpha
end
