import ImplicitAtlas.Specs.Full.XP.TrfFitting
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout.Arr

/-!
# One side of the pushout

A finite complex `C` on `T`, a linear map `lin q` to `ℝⁿ` which is injective on the faces of the
subcomplex `A`, and a family of affine functionals on `ℝⁿ` containing the facets and equations of
the images of these faces.  The arrangement cuts `|C|` into cells, and over the faces of `A` the
representative points are prescribed by representative points in `ℝⁿ`.
-/

noncomputable section

open Finset
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout

open ImplicitAtlas.Specs.Full.XP.TrfFitting

variable {n : ℕ}

/-- `lin q` as a linear map. -/
def linQ {T : Type} [Fintype T] (q : T → VFC.Rn n) : (T → ℝ) →ₗ[ℝ] VFC.Rn n :=
  ∑ v, (LinearMap.proj v).smulRight (q v)

theorem linQ_apply {T : Type} [Fintype T] (q : T → VFC.Rn n) (w : T → ℝ) :
    linQ q w = lin q w := by
  simp [linQ, lin, LinearMap.sum_apply]

theorem sum_extend {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M] {j : α → β}
    (hj : Function.Injective j) (u : α → ℝ) (f : β → ℝ → M) (hf : ∀ b, f b 0 = 0) :
    ∑ b, f b (Function.extend j u 0 b) = ∑ a, f (j a) (u a) := by
  rw [← sum_subset (subset_univ (univ.image j))]
  · rw [sum_image fun x _ y _ h => hj h]
    exact sum_congr rfl fun a _ => by rw [hj.extend_apply]
  · intro b _ hb
    rw [Function.extend_apply']
    · exact hf b
    · rintro ⟨a, rfl⟩
      exact hb (mem_image_of_mem _ (mem_univ _))

theorem extend_ne_zero {α β : Type} {j : α → β} (hj : Function.Injective j) {u : α → ℝ}
    {b : β} (h : Function.extend j u 0 b ≠ 0) : ∃ a, j a = b ∧ u a ≠ 0 := by
  by_cases hb : ∃ a, j a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [hj.extend_apply] at h
    exact ⟨a, rfl, h⟩
  · rw [Function.extend_apply' _ _ _ hb] at h
    exact absurd rfl h

theorem convex_face {T : Type} [Fintype T] (A : Finset T) : Convex ℝ (face A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2.1,
      hy.2.1, mul_one, hab]
  · by_contra h
    apply hv
    have h1 : x v = 0 := by_contra fun e => h (hx.2.2 v e)
    have h2 : y v = 0 := by_contra fun e => h (hy.2.2 v e)
    simp [h1, h2]

theorem face_mono {T : Type} [Fintype T] {A B : Finset T} (h : A ⊆ B) : face A ⊆ face B :=
  fun _ hx => ⟨hx.1, hx.2.1, fun v hv => h (hx.2.2 v hv)⟩

theorem mem_real {T : Type} [Fintype T] {C : Finset (Finset T)} {x : T → ℝ} :
    x ∈ real C ↔ ∃ a ∈ C, x ∈ face a := by
  simp [real]

/-- A linear map which is injective on a face has an affine left inverse there. -/
theorem exists_leftInv {T : Type} [Fintype T] (q : T → VFC.Rn n) (A : Finset T)
    (h : Set.InjOn (lin q) (face A)) :
    ∃ (L : VFC.Rn n →ₗ[ℝ] (T → ℝ)) (m : T → ℝ),
      ∀ w : T → ℝ, ∑ v, w v = 1 → (∀ v ∉ A, w v = 0) → L (lin q w) + m = w := by
  set ext := Function.ExtendByZero.linearMap ℝ (Subtype.val : A → T) with hext
  set Φ : (A → ℝ) →ₗ[ℝ] VFC.Rn n × ℝ :=
    LinearMap.prod (∑ a : A, (LinearMap.proj a).smulRight (q a.1)) (∑ a : A, LinearMap.proj a)
    with hΦdef
  have hext' : ∀ w : A → ℝ, ext w = Function.extend Subtype.val w 0 := fun _ => rfl
  have hΦ1 : ∀ w : A → ℝ, (Φ w).1 = lin q (ext w) := by
    intro w
    have h1 := sum_extend Subtype.val_injective w (fun v r => r • q v) fun _ => zero_smul _ _
    rw [hext']
    refine Eq.trans ?_ h1.symm
    simp [hΦdef, LinearMap.sum_apply]
  have hΦ2 : ∀ w : A → ℝ, (Φ w).2 = ∑ v, ext w v := by
    intro w
    have h1 := sum_extend Subtype.val_injective w (fun _ r => r) fun _ => rfl
    rw [hext']
    refine Eq.trans ?_ h1.symm
    simp [hΦdef, LinearMap.sum_apply]
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have h1 : lin q (ext w) = 0 := by rw [← hΦ1, hw]; rfl
    have h2 : ∑ v, ext w v = 0 := by rw [← hΦ2, hw]; rfl
    funext a
    have hne : A.Nonempty := ⟨a.1, a.2⟩
    have hN : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hne.card_pos
    set b : T → ℝ := fun v => if v ∈ A then (A.card : ℝ)⁻¹ else 0 with hbdef
    set ε : ℝ := (A.card : ℝ)⁻¹ / (‖w‖ + 1) with hε
    have hε0 : 0 < ε := div_pos (inv_pos.2 hN) (by positivity)
    have hbsum : ∑ v, b v = 1 := by
      simp only [hbdef, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hN.ne'
    have hbface : b ∈ face A := by
      refine ⟨fun v => ?_, hbsum, fun v hv => ?_⟩
      · simp only [hbdef]
        split
        · exact (inv_pos.2 hN).le
        · exact le_rfl
      · by_contra hc
        exact hv (by simp [hbdef, hc])
    have hout : ∀ v, v ∉ A → ext w v = 0 := by
      intro v hv
      rw [hext', Function.extend_apply']
      · rfl
      · rintro ⟨a, rfl⟩
        exact hv a.2
    have hface : b + ε • ext w ∈ face A := by
      refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
      · by_cases hv : v ∈ A
        · have h3 : ext w v = w ⟨v, hv⟩ := by
            rw [hext']
            exact Subtype.val_injective.extend_apply _ _ ⟨v, hv⟩
          have h4 : |w ⟨v, hv⟩| ≤ ‖w‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm w _
          have h5 : ε * |w ⟨v, hv⟩| ≤ (A.card : ℝ)⁻¹ := by
            rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left (h4.trans (le_add_of_nonneg_right zero_le_one))
              (inv_pos.2 hN).le
          have h6 := neg_abs_le (w ⟨v, hv⟩)
          have h7 := mul_le_mul_of_nonneg_left h6 hε0.le
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbdef, if_pos hv, h3]
          linarith
        · simp [hbdef, hv, hout v hv]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h2,
          mul_zero, add_zero, hbsum]
      · by_contra hc
        exact hv (by simp [hbdef, hc, hout v hc])
    have h3 : lin q (b + ε • ext w) = lin q b := by
      rw [← linQ_apply, ← linQ_apply, map_add, map_smul, linQ_apply q (ext w), h1, smul_zero,
        add_zero]
    have h4 := h hface hbface h3
    have h5 : ε • ext w = 0 := by simpa using h4
    have h6 := congrFun ((smul_eq_zero.1 h5).resolve_left hε0.ne') a.1
    rw [hext', Subtype.val_injective.extend_apply] at h6
    exact h6
  obtain ⟨G, hG⟩ := Φ.exists_leftInverse_of_injective hker
  refine ⟨ext.comp (G.comp (LinearMap.inl ℝ _ _)), ext (G (0, 1)), fun w hw1 hw0 => ?_⟩
  have hw : ext (fun a : A => w a.1) = w := by
    funext v
    rw [hext']
    by_cases hv : v ∈ A
    · exact Subtype.val_injective.extend_apply _ _ ⟨v, hv⟩
    · rw [Function.extend_apply', hw0 v hv]
      · rfl
      · rintro ⟨a, rfl⟩
        exact hv a.2
  have e : Φ (fun a : A => w a.1) = (lin q w, 1) := by
    refine Prod.ext ?_ ?_
    · rw [hΦ1, hw]
    · rw [hΦ2, hw, hw1]
  have h2 : G (lin q w, 1) = fun a : A => w a.1 := by
    rw [← e]
    exact LinearMap.congr_fun hG _
  show ext (G (lin q w, 0)) + ext (G (0, 1)) = w
  rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, h2, hw]

/-! ### Sides -/

/-- The signs of the functionals on `ℝⁿ`. -/
def sgM {M : Type} (h : M → VFC.Rn n → ℝ) (z : VFC.Rn n) : M → SignType :=
  fun m => SignType.sign (h m z)

/-- A complex with a linear map, injective on the faces of a subcomplex, and functionals on `ℝⁿ`
containing the inverse coordinates of these faces. -/
structure Side (n : ℕ) (M : Type) (h : M → VFC.Rn n → ℝ) (T : Type) [Fintype T]
    (q : T → VFC.Rn n) where
  C : Finset (Finset T)
  A : Finset (Finset T)
  hC : IsComplex C
  hA : IsComplex A
  g : Finset T → VFC.Rn n → T → ℝ
  left : ∀ a ∈ A, ∀ w : T → ℝ, ∑ v, w v = 1 → (∀ v ∉ a, w v = 0) → g a (lin q w) = w
  k : ∀ a ∈ A, T ⊕ Fin n ⊕ Unit → M
  coord : ∀ (a : Finset T) (ha : a ∈ A) v z, h (k a ha (.inl v)) z = g a z v
  res : ∀ (a : Finset T) (ha : a ∈ A) i z,
    h (k a ha (.inr (.inl i))) z = (z - lin q (g a z)) i
  total : ∀ (a : Finset T) (ha : a ∈ A) z, h (k a ha (.inr (.inr ()))) z = ∑ v, g a z v - 1

variable {M : Type} {h : M → VFC.Rn n → ℝ} {T : Type} [Fintype T] {q : T → VFC.Rn n}

theorem Side.transfer (S : Side n M h T q) {a : Finset T} (ha : a ∈ S.A) {w : T → ℝ}
    (hw : w ∈ face a) {z : VFC.Rn n} (hz : ∀ m, Ok (h m z) (SignType.sign (h m (lin q w)))) :
    S.g a z ∈ face a ∧ lin q (S.g a z) = z := by
  have hw0 : ∀ v ∉ a, w v = 0 := fun v hv => by_contra fun e => hv (hw.2.2 v e)
  have hg : S.g a (lin q w) = w := S.left a ha w hw.2.1 hw0
  have zero : ∀ m, h m (lin q w) = 0 → h m z = 0 := by
    intro m hm
    have h1 := hz m
    rw [hm, sign_zero] at h1
    exact ok_zero.1 h1
  have hres : lin q (S.g a z) = z := by
    have h1 : z - lin q (S.g a z) = 0 := by
      ext i
      rw [← S.res a ha i z]
      refine zero _ ?_
      rw [S.res a ha, hg, sub_self]
      rfl
    exact (sub_eq_zero.1 h1).symm
  have hsum : ∑ v, S.g a z v = 1 := by
    have h1 : h (S.k a ha (.inr (.inr ()))) z = 0 := by
      refine zero _ ?_
      rw [S.total a ha, hg, hw.2.1, sub_self]
    rw [S.total a ha] at h1
    linarith
  have hsign : ∀ v, Ok (S.g a z v) (SignType.sign (w v)) := by
    intro v
    have h1 := hz (S.k a ha (.inl v))
    rwa [S.coord a ha, S.coord a ha, hg] at h1
  refine ⟨⟨fun v => ?_, hsum, fun v hv => ?_⟩, hres⟩
  · rcases hsign v with e | e
    · exact (sign_eq_zero_iff.1 e).ge
    · rw [← sign_nonneg_iff, e, sign_nonneg_iff]
      exact hw.1 v
  · by_contra hc
    have h1 := hsign v
    rw [hw0 v hc, sign_zero] at h1
    exact hv (ok_zero.1 h1)

/-! ### The cells of a side -/

variable (lam : M → (VFC.Rn n →ₗ[ℝ] ℝ)) (kap : M → ℝ)

/-- The functionals on `T → ℝ`: coordinates, total mass, and the pull-backs. -/
def cellL (q : T → VFC.Rn n) : T ⊕ Unit ⊕ M → ((T → ℝ) →ₗ[ℝ] ℝ) :=
  Sum.elim (fun v => LinearMap.proj v)
    (Sum.elim (fun _ => ∑ v, LinearMap.proj v) fun m => (lam m).comp (linQ q))

def cellC : T ⊕ Unit ⊕ M → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => -1) kap)

theorem sg_coord (x : T → ℝ) (v : T) :
    sg (cellL lam q) (cellC kap) x (.inl v) = SignType.sign (x v) := by
  show SignType.sign (x v + 0) = _
  rw [add_zero]

theorem sg_total (x : T → ℝ) :
    sg (cellL lam q) (cellC kap) x (.inr (.inl ())) = SignType.sign (∑ v, x v - 1) := by
  show SignType.sign ((∑ v, LinearMap.proj v : (T → ℝ) →ₗ[ℝ] ℝ) x + -1) = _
  rw [LinearMap.sum_apply, sub_eq_add_neg]
  rfl

theorem sg_pull (x : T → ℝ) (m : M) :
    sg (cellL lam q) (cellC kap) x (.inr (.inr m)) =
      SignType.sign (lam m (lin q x) + kap m) := by
  show SignType.sign (lam m (linQ q x) + kap m) = _
  rw [linQ_apply]

/-- The vertex set of a sign vector. -/
def supp (s : T ⊕ Unit ⊕ M → SignType) : Finset T := univ.filter fun v => s (.inl v) ≠ 0

/-- The signs of the functionals on `ℝⁿ` in a sign vector. -/
def mpart (s : T ⊕ Unit ⊕ M → SignType) : M → SignType := fun m => s (.inr (.inr m))

theorem mem_face_supp {C : Finset (Finset T)} (hC : IsComplex C) {x : T → ℝ}
    (hx : x ∈ real C) {s : T ⊕ Unit ⊕ M → SignType} (hs : sg (cellL lam q) (cellC kap) x = s) :
    x ∈ face (supp s) ∧ supp s ∈ C := by
  obtain ⟨a, ha, hxa⟩ := mem_real.1 hx
  have h1 : x ∈ face (supp s) := by
    refine ⟨hxa.1, hxa.2.1, fun v hv => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [← hs, sg_coord]
    exact fun e => hv (sign_eq_zero_iff.1 e)
  refine ⟨h1, hC a ha _ fun v hv => ?_⟩
  have h2 := (mem_filter.1 hv).2
  rw [← hs, sg_coord] at h2
  exact hxa.2.2 v fun e => h2 (sign_eq_zero_iff.2 e)

theorem sign_closed {C : Finset (Finset T)} :
    ∀ x ∈ real C, ∀ y, Le (sg (cellL lam q) (cellC kap) y)
      (sg (cellL lam q) (cellC kap) x) → y ∈ real C := by
  intro x hx y hle
  obtain ⟨a, ha, hxa⟩ := mem_real.1 hx
  refine mem_real.2 ⟨a, ha, fun v => ?_, ?_, fun v hv => ?_⟩
  · have h1 := hle (.inl v)
    rw [sg_coord, sg_coord] at h1
    rcases h1 with e | e
    · exact (sign_eq_zero_iff.1 e).ge
    · rw [← sign_nonneg_iff, e, sign_nonneg_iff]
      exact hxa.1 v
  · have h1 := hle (.inr (.inl ()))
    rw [sg_total, sg_total, hxa.2.1, sub_self, sign_zero, or_self, sign_eq_zero_iff] at h1
    linarith
  · have h1 := hle (.inl v)
    rw [sg_coord, sg_coord] at h1
    rcases h1 with e | e
    · exact absurd (sign_eq_zero_iff.1 e) hv
    · refine hxa.2.2 v fun e' => hv ?_
      rw [e', sign_zero] at e
      exact sign_eq_zero_iff.1 e

theorem real_bounded {C : Finset (Finset T)} : ∃ R : ℝ, ∀ x ∈ real C, ‖x‖ ≤ R := by
  refine ⟨1, fun x hx => ?_⟩
  obtain ⟨a, _, hxa⟩ := mem_real.1 hx
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_
  rw [Real.norm_of_nonneg (hxa.1 v), ← hxa.2.1]
  exact single_le_sum (fun u _ => hxa.1 u) (mem_univ v)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout
end
