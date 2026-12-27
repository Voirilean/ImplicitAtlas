import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Triangulation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Sign
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Euclidean fitting lemma for finitely many linearly realised complexes

Finitely many linearly realised finite complexes in `ℝ^N` admit a common triangulation
without moving any point: take the arrangement of the hyperplanes cutting out all the
simplices, and barycentrically subdivide the resulting cells.
-/

open Finset
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.PL

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

/-- The geometric face spanned by the images of the vertices in `A`. -/
def geoFace {V : Type} {N : ℕ} (c : V → VFC.Rn N) (A : Finset V) : Set (VFC.Rn N) :=
  convexHull ℝ (c '' (A : Set V))

namespace Arr

variable {N : ℕ}

theorem mem_hull {V : Type} [Fintype V] [DecidableEq V] {c : V → VFC.Rn N} {A : Finset V}
    {p : VFC.Rn N} : p ∈ convexHull ℝ (c '' (A : Set V)) ↔
      ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧ (∀ v ∉ A, w v = 0) ∧
        (∑ v, w v • c v) = p := by
  constructor
  · intro h
    refine convexHull_min (s := c '' (A : Set V))
      (t := {p | ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧ (∀ v ∉ A, w v = 0) ∧
        (∑ v, w v • c v) = p}) ?_ ?_ h
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨Pi.single v 1, fun u => ?_, ?_, fun u hu => ?_, ?_⟩
      · rw [Pi.single_apply]; split <;> norm_num
      · simp [Pi.single_apply]
      · rw [Pi.single_apply, if_neg]
        rintro rfl
        exact hu hv
      · simp [Pi.single_apply, ite_smul]
    · rintro p ⟨w1, a1, a2, a3, rfl⟩ q ⟨w2, b1, b2, b3, rfl⟩ a b ha hb hab
      refine ⟨fun v => a * w1 v + b * w2 v, fun v => ?_, ?_, fun v hv => ?_, ?_⟩
      · exact add_nonneg (mul_nonneg ha (a1 v)) (mul_nonneg hb (b1 v))
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum, a2, b2, mul_one, mul_one, hab]
      · simp only [a3 v hv, b3 v hv, mul_zero, add_zero]
      · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
  · rintro ⟨w, h0, h1, h2, rfl⟩
    have e : (∑ v, w v • c v) = ∑ v ∈ A, w v • c v :=
      (sum_subset (subset_univ A) fun v _ hv => by rw [h2 v hv, zero_smul]).symm
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) ?_
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    rw [← h1]
    exact sum_subset (subset_univ A) fun v _ hv => h2 v hv

/-! ### Sign vectors -/

def Ok (a : ℝ) (s : SignType) : Prop := SignType.sign a = 0 ∨ SignType.sign a = s

theorem ok_zero {a : ℝ} : Ok a 0 ↔ a = 0 := by
  unfold Ok
  rw [or_self, sign_eq_zero_iff]

theorem ok_pos {a : ℝ} : Ok a 1 ↔ 0 ≤ a := by
  unfold Ok
  rw [sign_eq_zero_iff, sign_eq_one_iff]
  exact ⟨fun h => h.elim (fun h => h.ge) le_of_lt, fun h => h.eq_or_lt.imp Eq.symm id⟩

theorem ok_neg {a : ℝ} : Ok a (-1) ↔ a ≤ 0 := by
  unfold Ok
  rw [sign_eq_zero_iff, sign_eq_neg_one_iff]
  exact ⟨fun h => h.elim (fun h => h.le) le_of_lt, fun h => h.eq_or_lt⟩

theorem sign_cases (s : SignType) : s = 0 ∨ s = 1 ∨ s = -1 := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

variable {K : Type} [Fintype K] [DecidableEq K] (l : K → (VFC.Rn N →ₗ[ℝ] ℝ)) (c0 : K → ℝ)

noncomputable def val (k : K) (x : VFC.Rn N) : ℝ := l k x + c0 k

noncomputable def sg (x : VFC.Rn N) : K → SignType := fun k => SignType.sign (val l c0 k x)

def Le (t s : K → SignType) : Prop := ∀ k, t k = 0 ∨ t k = s k

omit [Fintype K] [DecidableEq K] in
theorem Le.refl (s : K → SignType) : Le s s := fun _ => Or.inr rfl

omit [Fintype K] [DecidableEq K] in
theorem Le.trans {t u s : K → SignType} (h1 : Le t u) (h2 : Le u s) : Le t s := fun k => by
  rcases h1 k with h | h
  · exact Or.inl h
  · rw [h]; exact h2 k

omit [Fintype K] [DecidableEq K] in
theorem Le.antisymm {t s : K → SignType} (h1 : Le t s) (h2 : Le s t) : t = s := funext fun k => by
  rcases h1 k with h | h
  · rcases h2 k with h' | h'
    · rw [h, h']
    · exact h'.symm
  · exact h

def nz (s : K → SignType) : ℕ := (univ.filter fun k => s k ≠ 0).card

theorem nz_lt {t s : K → SignType} (h : Le t s) (hne : t ≠ s) : nz t < nz s := by
  have hsub : (univ.filter fun k => t k ≠ 0) ⊆ univ.filter fun k => s k ≠ 0 := by
    intro k hk
    rw [mem_filter] at hk ⊢
    refine ⟨mem_univ _, ?_⟩
    rcases h k with h' | h'
    · exact (hk.2 h').elim
    · rw [← h']; exact hk.2
  refine card_lt_card ((Finset.ssubset_iff_subset_ne).2 ⟨hsub, fun e => hne ?_⟩)
  funext k
  rcases h k with h' | h'
  · have : k ∉ univ.filter fun k => s k ≠ 0 := by
      rw [← e, mem_filter]
      exact fun hc => hc.2 h'
    rw [mem_filter, not_and, not_not] at this
    rw [h', this (mem_univ _)]
  · exact h'

omit [Fintype K] [DecidableEq K] in
theorem val_sum {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → VFC.Rn N) (h : (∑ v, w v) = 1)
    (k : K) : val l c0 k (∑ v, w v • p v) = ∑ v, w v * val l c0 k (p v) := by
  simp only [val, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul, h, one_mul]

omit [Fintype K] [DecidableEq K] in
theorem le_comb {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → VFC.Rn N) (h0 : ∀ v, 0 ≤ w v)
    (h1 : (∑ v, w v) = 1) (s : K → SignType) (hs : ∀ v, w v ≠ 0 → Le (sg l c0 (p v)) s) :
    Le (sg l c0 (∑ v, w v • p v)) s := by
  intro k
  change Ok (val l c0 k (∑ v, w v • p v)) (s k)
  rw [val_sum l c0 w p h1]
  have hk : ∀ v, w v ≠ 0 → Ok (val l c0 k (p v)) (s k) := fun v hv => hs v hv k
  rcases sign_cases (s k) with e | e | e <;> rw [e] at hk ⊢
  · rw [ok_zero]
    refine sum_eq_zero fun v _ => ?_
    by_cases hv : w v = 0
    · rw [hv, zero_mul]
    · rw [ok_zero.1 (hk v hv), mul_zero]
  · rw [ok_pos]
    refine sum_nonneg fun v _ => ?_
    by_cases hv : w v = 0
    · rw [hv, zero_mul]
    · exact mul_nonneg (h0 v) (ok_pos.1 (hk v hv))
  · rw [ok_neg]
    refine sum_nonpos fun v _ => ?_
    by_cases hv : w v = 0
    · rw [hv, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (h0 v) (ok_neg.1 (hk v hv))

omit [Fintype K] [DecidableEq K] in
theorem sg_comb {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → VFC.Rn N) (h0 : ∀ v, 0 ≤ w v)
    (h1 : (∑ v, w v) = 1) (s : K → SignType) (hs : ∀ v, w v ≠ 0 → Le (sg l c0 (p v)) s)
    (v0 : ι) (hv0 : 0 < w v0) (e0 : sg l c0 (p v0) = s) :
    sg l c0 (∑ v, w v • p v) = s := by
  funext k
  change SignType.sign (val l c0 k (∑ v, w v • p v)) = s k
  rw [val_sum l c0 w p h1]
  have hk : ∀ v, w v ≠ 0 → Ok (val l c0 k (p v)) (s k) := fun v hv => hs v hv k
  have hk0 : SignType.sign (val l c0 k (p v0)) = s k := congrFun e0 k
  rcases sign_cases (s k) with e | e | e <;> rw [e] at hk hk0 ⊢
  · rw [sign_eq_zero_iff]
    refine sum_eq_zero fun v _ => ?_
    by_cases hv : w v = 0
    · rw [hv, zero_mul]
    · rw [ok_zero.1 (hk v hv), mul_zero]
  · rw [sign_eq_one_iff]
    refine sum_pos' (fun v _ => ?_) ⟨v0, mem_univ _, mul_pos hv0 (sign_eq_one_iff.1 hk0)⟩
    by_cases hv : w v = 0
    · rw [hv, zero_mul]
    · exact mul_nonneg (h0 v) (ok_pos.1 (hk v hv))
  · rw [sign_eq_neg_one_iff]
    have : (0 : ℝ) < ∑ v, w v * -val l c0 k (p v) := by
      refine sum_pos' (fun v _ => ?_) ⟨v0, mem_univ _,
        mul_pos hv0 (neg_pos.2 (sign_eq_neg_one_iff.1 hk0))⟩
      by_cases hv : w v = 0
      · rw [hv, zero_mul]
      · exact mul_nonneg (h0 v) (neg_nonneg.2 (ok_neg.1 (hk v hv)))
    simp only [mul_neg, sum_neg_distrib] at this
    linarith

omit [Fintype K] [DecidableEq K] in
/-- A point strictly between `b` and a point of the closed cell of `b` lies in the cell of `b`. -/
theorem sg_segment (b y : VFC.Rn N) (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ < 1)
    (hy : Le (sg l c0 y) (sg l c0 b)) : sg l c0 ((1 - μ) • b + μ • y) = sg l c0 b := by
  have h := sg_comb l c0 (ι := Fin 2) ![1 - μ, μ] ![b, y]
    (fun v => by fin_cases v <;> simp [h0, h1.le]) (by simp [Fin.sum_univ_two]) (sg l c0 b)
    (fun v _ => by
      fin_cases v
      · exact Le.refl _
      · exact hy) 0 (by simpa using h1) rfl
  simpa [Fin.sum_univ_two] using h

/-! ### The subdivision of the arrangement restricted to a compact sign-closed region -/

variable (U : Set (VFC.Rn N))

noncomputable def R : Finset (K → SignType) := univ.filter fun s => ∃ x ∈ U, sg l c0 x = s

abbrev Vx := {s : K → SignType // s ∈ R l c0 U}

noncomputable def pt (v : Vx l c0 U) : VFC.Rn N := (mem_filter.1 v.2).2.choose

theorem pt_mem (v : Vx l c0 U) : pt l c0 U v ∈ U := (mem_filter.1 v.2).2.choose_spec.1

theorem sg_pt (v : Vx l c0 U) : sg l c0 (pt l c0 U v) = v.1 := (mem_filter.1 v.2).2.choose_spec.2

def IsRep (w : Vx l c0 U → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧ ∀ a b, w a ≠ 0 → w b ≠ 0 → Le a.1 b.1 ∨ Le b.1 a.1

noncomputable def P (w : Vx l c0 U → ℝ) : VFC.Rn N := ∑ v, w v • pt l c0 U v

theorem exists_top {w : Vx l c0 U → ℝ} (hw : IsRep l c0 U w) :
    ∃ t, 0 < w t ∧ ∀ v, w v ≠ 0 → Le v.1 t.1 := by
  have hne : (univ.filter fun v => w v ≠ 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : (∑ v, w v) = 0 := sum_eq_zero fun v _ => by
      simpa using h (mem_univ v)
    rw [hw.2.1] at this
    exact one_ne_zero this
  obtain ⟨t, ht, hmax⟩ := exists_max_image _ (fun v : Vx l c0 U => nz v.1) hne
  rw [mem_filter] at ht
  refine ⟨t, lt_of_le_of_ne (hw.1 t) (Ne.symm ht.2), fun v hv => ?_⟩
  rcases hw.2.2 v t hv ht.2 with h | h
  · exact h
  · by_cases e : t.1 = v.1
    · rw [e]; exact Le.refl _
    · have := nz_lt h e
      have := hmax v (mem_filter.2 ⟨mem_univ _, hv⟩)
      omega

theorem sg_P {w : Vx l c0 U → ℝ} (hw : IsRep l c0 U w) (t : Vx l c0 U) (ht : 0 < w t)
    (htop : ∀ v, w v ≠ 0 → Le v.1 t.1) : sg l c0 (P l c0 U w) = t.1 :=
  sg_comb l c0 w _ hw.1 hw.2.1 t.1 (fun v hv => by rw [sg_pt]; exact htop v hv) t ht (sg_pt ..)

theorem isRep_single (s : Vx l c0 U) : IsRep l c0 U (Pi.single s 1) := by
  refine ⟨fun v => ?_, by simp [Pi.single_apply], fun a b ha hb => ?_⟩
  · rw [Pi.single_apply]; split <;> norm_num
  · have h : ∀ v : Vx l c0 U, (Pi.single s (1:ℝ) : Vx l c0 U → ℝ) v ≠ 0 → v = s := by
      intro v hv
      by_contra e
      exact hv (by rw [Pi.single_apply, if_neg e])
    rw [h a ha, h b hb]
    exact Or.inl (Le.refl _)

theorem P_single (s : Vx l c0 U) : P l c0 U (Pi.single s 1) = pt l c0 U s := by
  simp [P, Pi.single_apply, ite_smul]

variable (hU : ∀ x ∈ U, ∀ y, Le (sg l c0 y) (sg l c0 x) → y ∈ U)
  (hbd : ∃ C : ℝ, ∀ x ∈ U, ‖x‖ ≤ C)

include hU hbd in
theorem exists_rep (x : VFC.Rn N) (hx : x ∈ U) :
    ∃ w, IsRep l c0 U w ∧ (∀ v, w v ≠ 0 → Le v.1 (sg l c0 x)) ∧ P l c0 U w = x := by
  induction' h : nz (sg l c0 x) using Nat.strong_induction_on with n ih generalizing x
  let s : Vx l c0 U := ⟨sg l c0 x, mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩⟩
  have hsb : sg l c0 (pt l c0 U s) = sg l c0 x := sg_pt l c0 U s
  by_cases hxb : x = pt l c0 U s
  · refine ⟨Pi.single s 1, isRep_single l c0 U s, fun v hv => ?_,
      (P_single l c0 U s).trans hxb.symm⟩
    have e : v = s := by
      by_contra e
      exact hv (by rw [Pi.single_apply, if_neg e])
    rw [e]
    exact Le.refl _
  set b := pt l c0 U s with hb
  have hray : ∀ (τ : ℝ) (k : K), val l c0 k (b + τ • (x - b)) =
      val l c0 k b + τ * (val l c0 k x - val l c0 k b) := by
    intro τ k
    simp only [val, map_add, map_smul, map_sub, smul_eq_mul]
    ring
  have hb0 : ∀ k, SignType.sign (val l c0 k b) = SignType.sign (val l c0 k x) := fun k =>
    congrFun hsb k
  set J := univ.filter fun k => (0 < val l c0 k x ∧ val l c0 k x < val l c0 k b) ∨
    (val l c0 k x < 0 ∧ val l c0 k b < val l c0 k x) with hJdef
  have hclass : ∀ (τ : ℝ), 0 ≤ τ → ∀ k,
      (k ∈ J → τ * |val l c0 k b - val l c0 k x| ≤ |val l c0 k b|) →
      Ok (val l c0 k (b + τ • (x - b))) (SignType.sign (val l c0 k x)) := by
    intro τ hτ k hk
    rw [hray]
    rcases lt_trichotomy (val l c0 k x) 0 with hn | hz | hp
    · have hbn : val l c0 k b < 0 := by
        rw [← sign_eq_neg_one_iff, hb0, sign_neg hn]
      rw [sign_neg hn, ok_neg]
      by_cases hj : k ∈ J
      · have hlt : val l c0 k b < val l c0 k x := by
          rw [hJdef, mem_filter] at hj
          rcases hj.2 with h' | h'
          · exact absurd h'.1 (not_lt.2 hn.le)
          · exact h'.2
        have := hk hj
        rw [abs_of_neg (sub_neg.2 hlt), abs_of_neg hbn] at this
        nlinarith
      · have hle : val l c0 k x ≤ val l c0 k b := by
          by_contra hc
          exact hj (mem_filter.2 ⟨mem_univ _, Or.inr ⟨hn, not_le.1 hc⟩⟩)
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hτ (sub_nonpos.2 hle)]
    · have hbz : val l c0 k b = 0 := by
        rw [← sign_eq_zero_iff, hb0, hz, sign_zero]
      rw [hz, sign_zero, ok_zero, hbz]
      ring
    · have hbp : 0 < val l c0 k b := by
        rw [← sign_eq_one_iff, hb0, sign_pos hp]
      rw [sign_pos hp, ok_pos]
      by_cases hj : k ∈ J
      · have hlt : val l c0 k x < val l c0 k b := by
          rw [hJdef, mem_filter] at hj
          rcases hj.2 with h' | h'
          · exact h'.2
          · exact absurd h'.1 (not_lt.2 hp.le)
        have := hk hj
        rw [abs_of_pos (sub_pos.2 hlt), abs_of_pos hbp] at this
        nlinarith
      · have hle : val l c0 k b ≤ val l c0 k x := by
          by_contra hc
          exact hj (mem_filter.2 ⟨mem_univ _, Or.inl ⟨hp, not_le.1 hc⟩⟩)
        nlinarith [mul_nonneg hτ (sub_nonneg.2 hle)]
  have hmem : ∀ τ : ℝ, 0 ≤ τ → (∀ k ∈ J, τ * |val l c0 k b - val l c0 k x| ≤ |val l c0 k b|) →
      Le (sg l c0 (b + τ • (x - b))) (sg l c0 x) := fun τ hτ hk k =>
    hclass τ hτ k (hk k)
  have hJ : J.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    obtain ⟨C, hC⟩ := hbd
    have hd : 0 < ‖x - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hxb)
    set τ := (C + ‖b‖ + 1) / ‖x - b‖ with hτdef
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx)
    have hτ : 0 ≤ τ := div_nonneg (by positivity) hd.le
    have hU' : b + τ • (x - b) ∈ U :=
      hU x hx _ (hmem τ hτ (by rw [hc]; intro k hk; exact absurd hk (not_mem_empty k)))
    have h1 := hC _ hU'
    have h2 : ‖τ • (x - b)‖ = C + ‖b‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hτ, hτdef, div_mul_cancel₀ _ hd.ne']
    have h3 : ‖τ • (x - b)‖ ≤ ‖b + τ • (x - b)‖ + ‖b‖ := by
      have := norm_sub_le (b + τ • (x - b)) b
      rwa [add_sub_cancel_left] at this
    linarith
  obtain ⟨k0, hk0, hmin⟩ := exists_min_image J
    (fun k => |val l c0 k b| / |val l c0 k b - val l c0 k x|) hJ
  have hJpos : ∀ k ∈ J, 0 < |val l c0 k b - val l c0 k x| ∧
      |val l c0 k b - val l c0 k x| < |val l c0 k b| := by
    intro k hk
    rw [hJdef, mem_filter] at hk
    rcases hk.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos (sub_pos.2 h2), abs_of_pos (h1.trans h2)]
      exact ⟨sub_pos.2 h2, by linarith⟩
    · rw [abs_of_neg (sub_neg.2 h2), abs_of_neg (h2.trans h1)]
      exact ⟨by linarith, by linarith⟩
  set τ := |val l c0 k0 b| / |val l c0 k0 b - val l c0 k0 x| with hτdef
  have hτ1 : 1 < τ := (one_lt_div (hJpos k0 hk0).1).2 (hJpos k0 hk0).2
  have hτ0 : 0 < τ := one_pos.trans hτ1
  set y := b + τ • (x - b) with hy
  have hle : Le (sg l c0 y) (sg l c0 x) := hmem τ hτ0.le fun k hk =>
    (le_div_iff₀ (hJpos k hk).1).1 (hmin k hk)
  have hzero : val l c0 k0 y = 0 := by
    have hk := hk0
    rw [hJdef, mem_filter] at hk
    rw [hy, hray, hτdef]
    rcases hk.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos (h1.trans h2), abs_of_pos (sub_pos.2 h2)]
      have h3 : val l c0 k0 b - val l c0 k0 x ≠ 0 := (sub_pos.2 h2).ne'
      rw [show val l c0 k0 x - val l c0 k0 b = -(val l c0 k0 b - val l c0 k0 x) by ring, mul_neg,
        div_mul_cancel₀ _ h3, add_neg_cancel]
    · rw [abs_of_neg (h2.trans h1), abs_of_neg (sub_neg.2 h2)]
      have h3 : val l c0 k0 x - val l c0 k0 b ≠ 0 := (sub_pos.2 h2).ne'
      rw [show -(val l c0 k0 b - val l c0 k0 x) = val l c0 k0 x - val l c0 k0 b by ring,
        div_mul_cancel₀ _ h3, add_neg_cancel]
  have hne : sg l c0 y ≠ sg l c0 x := by
    intro e
    have h1 : sg l c0 y k0 = 0 := by
      change SignType.sign (val l c0 k0 y) = 0
      rw [hzero, sign_zero]
    rw [e] at h1
    have h2 : val l c0 k0 x = 0 := sign_eq_zero_iff.1 h1
    have hk := hk0
    rw [hJdef, mem_filter] at hk
    rcases hk.2 with h' | h'
    · exact h'.1.ne' h2
    · exact h'.1.ne h2
  obtain ⟨wy, hwy, hwyle, hwyP⟩ := ih (nz (sg l c0 y)) (h ▸ nz_lt hle hne) y (hU x hx y hle) rfl
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ0
  have hτi1 : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ1
  set w : Vx l c0 U → ℝ := fun v => τ⁻¹ * wy v + (1 - τ⁻¹) * (Pi.single s 1 : Vx l c0 U → ℝ) v
    with hw
  have hsupp : ∀ v, w v ≠ 0 → v = s ∨ (wy v ≠ 0 ∧ Le v.1 s.1) := by
    intro v hv
    by_cases e : v = s
    · exact Or.inl e
    refine Or.inr ⟨fun hc => hv ?_, ?_⟩
    · simp only [hw, hc, mul_zero, zero_add, Pi.single_apply, if_neg e]
    · have : wy v ≠ 0 := fun hc => hv (by
        simp only [hw, hc, mul_zero, zero_add, Pi.single_apply, if_neg e])
      exact (hwyle v this).trans hle
  refine ⟨w, ⟨fun v => ?_, ?_, fun a a' ha ha' => ?_⟩, fun v hv => ?_, ?_⟩
  · refine add_nonneg (mul_nonneg hτi.le (hwy.1 v))
      (mul_nonneg (sub_nonneg.2 hτi1.le) ?_)
    rw [Pi.single_apply]; split <;> norm_num
  · have h1 : (∑ v, (Pi.single s 1 : Vx l c0 U → ℝ) v) = 1 := by simp [Pi.single_apply]
    simp only [hw]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hwy.2.1, h1]
    ring
  · rcases hsupp a ha with ea | ⟨ha1, ha2⟩
    · rcases hsupp a' ha' with ea' | ⟨_, ha2'⟩
      · rw [ea, ea']; exact Or.inl (Le.refl _)
      · rw [ea]; exact Or.inr ha2'
    · rcases hsupp a' ha' with ea' | ⟨ha1', _⟩
      · rw [ea']; exact Or.inl ha2
      · exact hwy.2.2 a a' ha1 ha1'
  · rcases hsupp v hv with e | ⟨_, h2⟩
    · rw [e]; exact Le.refl _
    · exact h2
  · have h1 : P l c0 U w = τ⁻¹ • P l c0 U wy + (1 - τ⁻¹) • b := by
      rw [hb, ← P_single l c0 U s]
      simp only [P, hw, add_smul, mul_smul, sum_add_distrib, smul_sum]
    rw [h1, hwyP, hy, smul_add, smul_smul, inv_mul_cancel₀ hτ0.ne', one_smul, sub_smul, one_smul]
    abel

theorem rep_unique (w w' : Vx l c0 U → ℝ) (hw : IsRep l c0 U w) (hw' : IsRep l c0 U w')
    (hP : P l c0 U w = P l c0 U w') : w = w' := by
  induction' h : (univ.filter fun v => w v ≠ 0).card using Nat.strong_induction_on with n ih
    generalizing w w'
  obtain ⟨t, ht, htop⟩ := exists_top l c0 U hw
  obtain ⟨t', ht', htop'⟩ := exists_top l c0 U hw'
  have e : t' = t := Subtype.ext (by
    rw [← sg_P l c0 U hw' t' ht' htop', ← hP, sg_P l c0 U hw t ht htop])
  rw [e] at ht' htop'
  set b := pt l c0 U t with hb
  have hsb : sg l c0 b = t.1 := sg_pt l c0 U t
  have le1 : ∀ u : Vx l c0 U → ℝ, IsRep l c0 U u → u t ≤ 1 := fun u hu => by
    rw [← hu.2.1]
    exact single_le_sum (fun v _ => hu.1 v) (mem_univ t)
  have one : ∀ u : Vx l c0 U → ℝ, IsRep l c0 U u → u t = 1 → u = Pi.single t 1 := by
    intro u hu h1
    funext v
    by_cases hv : v = t
    · rw [hv, h1, Pi.single_eq_same]
    rw [Pi.single_apply, if_neg hv]
    have h2 : u t + u v ≤ 1 := by
      rw [← hu.2.1, ← sum_pair (f := u) (Ne.symm hv)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hu.1 x
    have := hu.1 v
    linarith
  have rest : ∀ u : Vx l c0 U → ℝ, IsRep l c0 U u → (∀ v, u v ≠ 0 → Le v.1 t.1) → u t < 1 →
      ∃ r : Vx l c0 U → ℝ, IsRep l c0 U r ∧ (∀ v, v ≠ t → u v = (1 - u t) * r v) ∧ r t = 0 ∧
        P l c0 U u = u t • b + (1 - u t) • P l c0 U r ∧ Le (sg l c0 (P l c0 U r)) t.1 ∧
        sg l c0 (P l c0 U r) ≠ t.1 := by
    intro u hu hutop h1
    have hpos : 0 < 1 - u t := sub_pos.2 h1
    set r : Vx l c0 U → ℝ := fun v => if v = t then 0 else u v / (1 - u t) with hr
    have hur : ∀ v, v ≠ t → u v = (1 - u t) * r v := fun v hv => by
      simp only [hr, if_neg hv]
      rw [mul_div_cancel₀ _ hpos.ne']
    have hrt : r t = 0 := by simp only [hr, if_pos]
    have hsuppr : ∀ v, r v ≠ 0 → v ≠ t ∧ u v ≠ 0 := by
      intro v hv
      have hvt : v ≠ t := fun ev => hv (ev ▸ hrt)
      refine ⟨hvt, fun hc => hv ?_⟩
      simp only [hr, if_neg hvt, hc, zero_div]
    have hsplit : ∀ v, u v = (1 - u t) * r v + u t * (Pi.single t 1 : Vx l c0 U → ℝ) v := by
      intro v
      by_cases hv : v = t
      · rw [hv, hrt, Pi.single_eq_same, mul_zero, zero_add, mul_one]
      · rw [Pi.single_apply, if_neg hv, mul_zero, add_zero, hur v hv]
    have hsum1 : (∑ v, (Pi.single t 1 : Vx l c0 U → ℝ) v) = 1 := by simp [Pi.single_apply]
    have hrsum : (∑ v, r v) = 1 := by
      have h2 : (∑ v, u v) = (1 - u t) * (∑ v, r v) + u t := by
        rw [sum_congr rfl fun v _ => hsplit v, sum_add_distrib, ← mul_sum, ← mul_sum, hsum1,
          mul_one]
      rw [hu.2.1] at h2
      have h3 : (1 - u t) * (∑ v, r v) = (1 - u t) * 1 := by rw [mul_one]; linarith
      exact mul_left_cancel₀ hpos.ne' h3
    have hrrep : IsRep l c0 U r := by
      refine ⟨fun v => ?_, hrsum, fun a a' ha ha' =>
        hu.2.2 a a' (hsuppr a ha).2 (hsuppr a' ha').2⟩
      simp only [hr]
      split
      · exact le_rfl
      · exact div_nonneg (hu.1 v) hpos.le
    have hPu : P l c0 U u = u t • b + (1 - u t) • P l c0 U r := by
      have h2 : P l c0 U u = (1 - u t) • P l c0 U r + u t • P l c0 U (Pi.single t 1) := by
        unfold P
        rw [smul_sum, smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        conv_lhs => rw [hsplit v]
        rw [add_smul, mul_smul, mul_smul]
      rw [h2, P_single, add_comm]
    obtain ⟨t2, ht2, htop2⟩ := exists_top l c0 U hrrep
    have h2 := hsuppr t2 ht2.ne'
    have hsgr := sg_P l c0 U hrrep t2 ht2 htop2
    refine ⟨r, hrrep, hur, hrt, hPu, ?_, ?_⟩
    · rw [hsgr]; exact hutop t2 h2.2
    · rw [hsgr]
      exact fun ec => h2.1 (Subtype.ext ec)
  have point : ∀ u : Vx l c0 U → ℝ, IsRep l c0 U u → (∀ v, u v ≠ 0 → Le v.1 t.1) →
      P l c0 U u = b → u t = 1 := by
    intro u hu hutop hPb
    by_contra hc
    have h1 : u t < 1 := lt_of_le_of_ne (le1 u hu) hc
    obtain ⟨r, _, _, _, hPr, _, hne⟩ := rest u hu hutop h1
    rw [hPb] at hPr
    have h2 : (1 - u t) • P l c0 U r = (1 - u t) • b := by
      rw [sub_smul (1:ℝ) (u t) b, one_smul]
      exact eq_sub_of_add_eq' hPr.symm
    have h3 := smul_right_injective (VFC.Rn N) (sub_pos.2 h1).ne' h2
    exact hne (by rw [h3, hsb])
  by_cases h1 : w t = 1
  · have hwb : P l c0 U w = b := by rw [one w hw h1, P_single]
    have h1' := point w' hw' htop' (hP ▸ hwb)
    rw [one w hw h1, one w' hw' h1']
  by_cases h1' : w' t = 1
  · have hwb : P l c0 U w' = b := by rw [one w' hw' h1', P_single]
    exact absurd (point w hw htop (hP.trans hwb)) h1
  have hα : w t < 1 := lt_of_le_of_ne (le1 w hw) h1
  have hα' : w' t < 1 := lt_of_le_of_ne (le1 w' hw') h1'
  obtain ⟨r, hr, hur, hrt, hPr, hle, hne⟩ := rest w hw htop hα
  obtain ⟨r', hr', hur', hrt', hPr', hle', hne'⟩ := rest w' hw' htop' hα'
  have no : ∀ (α β : ℝ) (y z : VFC.Rn N), α < β → β < 1 → Le (sg l c0 z) t.1 →
      α • b + (1 - α) • y = β • b + (1 - β) • z → sg l c0 y = t.1 := by
    intro α β y z hab hb1 hz heq
    have hα1 : 0 < 1 - α := by linarith
    have hμ0 : 0 ≤ (1 - β) / (1 - α) := div_nonneg (by linarith) hα1.le
    have hμ1 : (1 - β) / (1 - α) < 1 := (div_lt_one hα1).2 (by linarith)
    have hy : y = (1 - (1 - β) / (1 - α)) • b + ((1 - β) / (1 - α)) • z := by
      have h2 : (1 - α) • y = (1 - α) • ((1 - (1 - β) / (1 - α)) • b +
          ((1 - β) / (1 - α)) • z) := by
        rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hα1.ne']
        have h3 : (1 - α) • y = β • b + (1 - β) • z - α • b := by
          rw [← heq, add_sub_cancel_left]
        rw [h3, show (1 - α) - (1 - β) = β - α by ring, sub_smul β α]
        abel
      exact smul_right_injective (VFC.Rn N) hα1.ne' h2
    rw [hy, sg_segment l c0 b z _ hμ0 hμ1 (by rw [hsb]; exact hz), hsb]
  have heq : w t • b + (1 - w t) • P l c0 U r = w' t • b + (1 - w' t) • P l c0 U r' := by
    rw [← hPr, ← hPr', hP]
  have hαα : w t = w' t := by
    rcases lt_trichotomy (w t) (w' t) with hlt | he | hgt
    · exact absurd (no _ _ _ _ hlt hα' hle' heq) hne
    · exact he
    · exact absurd (no _ _ _ _ hgt hα hle heq.symm) hne'
  have hPP : P l c0 U r = P l c0 U r' := by
    rw [← hαα] at heq
    exact smul_right_injective (VFC.Rn N) (sub_pos.2 hα).ne' (add_left_cancel heq)
  have hcard : (univ.filter fun v => r v ≠ 0).card < n := by
    rw [← h]
    refine card_lt_card ((Finset.ssubset_iff_of_subset fun v hv => ?_).2
      ⟨t, mem_filter.2 ⟨mem_univ _, ht.ne'⟩, fun hc => (mem_filter.1 hc).2 hrt⟩)
    rw [mem_filter] at hv ⊢
    refine ⟨mem_univ _, ?_⟩
    have hvt : v ≠ t := fun ev => hv.2 (ev ▸ hrt)
    rw [hur v hvt]
    exact mul_ne_zero (sub_pos.2 hα).ne' hv.2
  have hrr := ih _ hcard r r' hr hr' hPP rfl
  funext v
  by_cases hv : v = t
  · rw [hv, hαα]
  · rw [hur v hv, hur' v hv, hαα, hrr]

/-! ### Faces -/

def IsChain (A : Finset (Vx l c0 U)) : Prop := ∀ a ∈ A, ∀ b ∈ A, Le a.1 b.1 ∨ Le b.1 a.1

theorem hull_inter (A B : Finset (Vx l c0 U)) (hA : IsChain l c0 U A) (hB : IsChain l c0 U B) :
    convexHull ℝ (pt l c0 U '' (A : Set (Vx l c0 U))) ∩
      convexHull ℝ (pt l c0 U '' (B : Set (Vx l c0 U))) =
    convexHull ℝ (pt l c0 U '' ((A ∩ B : Finset (Vx l c0 U)) : Set (Vx l c0 U))) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono (Set.image_subset _ (coe_subset.2 inter_subset_left)))
    (convexHull_mono (Set.image_subset _ (coe_subset.2 inter_subset_right))))
  rintro p ⟨hpA, hpB⟩
  obtain ⟨w, w0, w1, wA, wP⟩ := mem_hull.1 hpA
  obtain ⟨w', w0', w1', wB, wP'⟩ := mem_hull.1 hpB
  have rep : ∀ (u : Vx l c0 U → ℝ) (C : Finset (Vx l c0 U)), IsChain l c0 U C → (∀ v, 0 ≤ u v) →
      (∑ v, u v) = 1 → (∀ v ∉ C, u v = 0) → IsRep l c0 U u := by
    intro u C hC u0 u1 uC
    refine ⟨u0, u1, fun a b ha hb => hC a ?_ b ?_⟩
    · exact by_contra fun hc => ha (uC a hc)
    · exact by_contra fun hc => hb (uC b hc)
  have e : w = w' := rep_unique l c0 U w w' (rep w A hA w0 w1 wA) (rep w' B hB w0' w1' wB)
    (wP.trans wP'.symm)
  refine mem_hull.2 ⟨w, w0, w1, fun v hv => ?_, wP⟩
  rw [mem_inter, not_and_or] at hv
  rcases hv with h | h
  · exact wA v h
  · rw [e]; exact wB v h

/-! ### The triangulation of a union of convex sign-closed pieces -/

variable {J : Type} [Fintype J] (C : J → Set (VFC.Rn N)) (hCc : ∀ j, Convex ℝ (C j))
  (hCs : ∀ j, ∀ x ∈ C j, ∀ y, Le (sg l c0 y) (sg l c0 x) → y ∈ C j)
  (S : Finset J)

def W : Set (VFC.Rn N) := ⋃ j ∈ S, C j

noncomputable instance : DecidableEq (Vx l c0 U) := inferInstance

abbrev VW := {v : Vx l c0 U // pt l c0 U v ∈ W C S}

noncomputable def FW : Finset (Finset (VW l c0 U C S)) :=
  univ.filter fun A => ∀ a ∈ A, ∀ b ∈ A, Le a.1.1 b.1.1 ∨ Le b.1.1 a.1.1

theorem FW_down : ∀ A ∈ FW l c0 U C S, ∀ B ⊆ A, B ∈ FW l c0 U C S := by
  intro A hA B hB
  rw [FW, mem_filter] at hA ⊢
  exact ⟨mem_univ _, fun a ha b hb => hA.2 a (hB ha) b (hB hb)⟩

noncomputable def gW (w : realSet (FW l c0 U C S)) : VFC.Rn N := ∑ u, w.1 u • pt l c0 U u.1

theorem continuous_gW : Continuous (gW l c0 U C S) :=
  continuous_finset_sum _ fun u _ =>
    ((continuous_apply u).comp continuous_subtype_val).smul continuous_const

noncomputable def ext0 (u : VW l c0 U C S → ℝ) (v : Vx l c0 U) : ℝ :=
  if h : pt l c0 U v ∈ W C S then u ⟨v, h⟩ else 0

theorem sum_ext0 {M : Type} [AddCommMonoid M] (u : VW l c0 U C S → ℝ) (f : Vx l c0 U → ℝ → M)
    (hf : ∀ v, f v 0 = 0) : (∑ v, f v (ext0 l c0 U C S u v)) = ∑ a : VW l c0 U C S, f a.1 (u a) := by
  have h1 : (∑ v, f v (ext0 l c0 U C S u v)) =
      ∑ v ∈ univ.filter (fun v => pt l c0 U v ∈ W C S), f v (ext0 l c0 U C S u v) := by
    refine (sum_filter_of_ne fun v _ hv => ?_).symm
    by_contra hc
    exact hv (by rw [ext0, dif_neg hc, hf])
  rw [h1, sum_subtype (univ.filter fun v => pt l c0 U v ∈ W C S)
    (p := fun v => pt l c0 U v ∈ W C S) (fun v => by simp)]
  refine sum_congr rfl fun a _ => ?_
  rw [ext0, dif_pos a.2]

theorem ext0_rep (w : realSet (FW l c0 U C S)) : IsRep l c0 U (ext0 l c0 U C S w.1) ∧
    P l c0 U (ext0 l c0 U C S w.1) = gW l c0 U C S w := by
  obtain ⟨w0, w1, wF⟩ := w.2
  have hsum : (∑ v, ext0 l c0 U C S w.1 v) = 1 := by
    rw [sum_ext0 l c0 U C S w.1 (fun _ t => t) fun _ => rfl]
    exact w1
  refine ⟨⟨fun v => ?_, hsum, fun a b ha hb => ?_⟩, ?_⟩
  · unfold ext0
    split
    · exact w0 _
    · exact le_rfl
  · have key : ∀ v, ext0 l c0 U C S w.1 v ≠ 0 →
        ∃ h : pt l c0 U v ∈ W C S, (⟨v, h⟩ : VW l c0 U C S) ∈ supp w.1 := by
      intro v hv
      unfold ext0 at hv
      split at hv
      · rename_i h
        exact ⟨h, mem_supp.2 hv⟩
      · exact absurd rfl hv
    obtain ⟨h1, m1⟩ := key a ha
    obtain ⟨h2, m2⟩ := key b hb
    exact (mem_filter.1 wF).2 _ m1 _ m2
  · exact sum_ext0 l c0 U C S w.1 (fun v t => t • pt l c0 U v) fun _ => zero_smul ℝ _

theorem gW_injective : Function.Injective (gW l c0 U C S) := by
  intro w w' h
  have e := rep_unique l c0 U _ _ (ext0_rep l c0 U C S w).1 (ext0_rep l c0 U C S w').1
    (by rw [(ext0_rep l c0 U C S w).2, (ext0_rep l c0 U C S w').2, h])
  refine Subtype.ext (funext fun a => ?_)
  have := congrFun e a.1
  rwa [ext0, ext0, dif_pos a.2, dif_pos a.2] at this

include hCc hCs in
theorem gW_mem (w : realSet (FW l c0 U C S)) : gW l c0 U C S w ∈ W C S := by
  obtain ⟨hrep, hP⟩ := ext0_rep l c0 U C S w
  obtain ⟨t, ht, htop⟩ := exists_top l c0 U hrep
  have htW : pt l c0 U t ∈ W C S := by
    by_contra hc
    rw [ext0, dif_neg hc] at ht
    exact lt_irrefl _ ht
  obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.1 htW
  refine Set.mem_iUnion₂.2 ⟨j, hj, ?_⟩
  rw [← hP]
  have hfil : P l c0 U (ext0 l c0 U C S w.1) =
      ∑ v ∈ univ.filter (fun v => ext0 l c0 U C S w.1 v ≠ 0),
        ext0 l c0 U C S w.1 v • pt l c0 U v := by
    refine (sum_filter_of_ne fun v _ hv => ?_).symm
    intro hc
    exact hv (by rw [hc, zero_smul])
  rw [hfil]
  refine (hCc j).sum_mem (fun v _ => hrep.1 v) ?_ fun v hv => ?_
  · rw [sum_filter_ne_zero]
    exact hrep.2.1
  · refine hCs j _ htj _ ?_
    rw [sg_pt, sg_pt]
    exact htop v (mem_filter.1 hv).2

include hU hbd hCs in
theorem gW_surj (hsub : W C S ⊆ U) (x : VFC.Rn N) (hx : x ∈ W C S) :
    ∃ w : realSet (FW l c0 U C S), gW l c0 U C S w = x := by
  obtain ⟨w, hw, hle, hP⟩ := exists_rep l c0 U hU hbd x (hsub hx)
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
  have hin : ∀ v, w v ≠ 0 → pt l c0 U v ∈ W C S := fun v hv =>
    Set.mem_iUnion₂.2 ⟨j, hj, hCs j x hxj _ (by rw [sg_pt]; exact hle v hv)⟩
  let u : VW l c0 U C S → ℝ := fun a => w a.1
  have hext : ext0 l c0 U C S u = w := by
    funext v
    unfold ext0
    split
    · rfl
    · rename_i h
      by_contra hc
      exact h (hin v (Ne.symm hc))
  have hsum : (∑ a, u a) = 1 := by
    rw [← sum_ext0 l c0 U C S u (fun _ t => t) fun _ => rfl, hext]
    exact hw.2.1
  have hmem : u ∈ realSet (FW l c0 U C S) := by
    refine ⟨fun a => hw.1 _, hsum, mem_filter.2 ⟨mem_univ _, fun a ha b hb => ?_⟩⟩
    have h1 : ∀ c : VW l c0 U C S, c ∈ supp u → w c.1 ≠ 0 := fun c hc => by
      have := mem_supp.1 hc
      exact this
    exact hw.2.2 _ _ (h1 a ha) (h1 b hb)
  refine ⟨⟨u, hmem⟩, ?_⟩
  rw [← (ext0_rep l c0 U C S ⟨u, hmem⟩).2]
  change P l c0 U (ext0 l c0 U C S u) = x
  rw [hext, hP]

include hU hbd hCc hCs in
theorem exists_homeo (hsub : W C S ⊆ U) :
    ∃ h : realSet (FW l c0 U C S) ≃ₜ W C S, ∀ w, (h w).1 = gW l c0 U C S w := by
  haveI : CompactSpace (realSet (FW l c0 U C S)) :=
    isCompact_iff_compactSpace.1 (isCompact_realSet _ (FW_down l c0 U C S))
  let f : realSet (FW l c0 U C S) → W C S := fun w =>
    ⟨gW l c0 U C S w, gW_mem l c0 U C hCc hCs S w⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => gW_injective l c0 U C S (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨w, hw⟩ := gW_surj l c0 U hU hbd C hCs S hsub x.1 x.2
    exact ⟨w, Subtype.ext hw⟩
  have hc : Continuous (Equiv.ofBijective f hf) :=
    (continuous_gW l c0 U C S).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 hc, fun w => rfl⟩

end Arr

open Arr

theorem image_filter_inter {α : Type} [DecidableEq α] {p q : α → Prop} (A : Finset {x // p x})
    (B : Finset {x // q x}) :
    (A.filter fun a => a.1 ∈ B.image Subtype.val).image Subtype.val =
      A.image Subtype.val ∩ B.image Subtype.val := by
  ext v
  simp only [mem_inter, mem_image, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hb⟩
  · rintro ⟨⟨a, ha, rfl⟩, hb⟩
    exact ⟨a, ⟨ha, hb⟩, rfl⟩

set_option maxHeartbeats 1600000 in
theorem proved :
    ∀ (N m : ℕ)
      (X : Fin m → Type) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
      (T : ∀ i, Tri (X i))
      (c : ∀ i, (T i).V → VFC.Rn N),
      (∀ i, Function.Injective (fun x : X i => ∑ v, lam (T i) x v • c i v)) →
      ∀ ε : ℝ, 0 < ε →
      ∃ (T' : ∀ i, Tri (X i)) (c' : ∀ i, (T' i).V → VFC.Rn N),
        (∀ i, ∀ x : X i, dist (∑ v, lam (T' i) x v • c' i v)
                                (∑ v, lam (T i) x v • c i v) ≤ ε) ∧
        (∀ i, Function.Injective (fun x : X i => ∑ v, lam (T' i) x v • c' i v)) ∧
        (∀ i j (A : Finset (T' i).V) (B : Finset (T' j).V),
          A ∈ (T' i).F → B ∈ (T' j).F →
          geoFace (c' i) A ∩ geoFace (c' j) B = ∅ ∨
          ∃ (A' : Finset (T' i).V) (B' : Finset (T' j).V),
            A' ∈ (T' i).F ∧ B' ∈ (T' j).F ∧ A' ⊆ A ∧ B' ⊆ B ∧
            geoFace (c' i) A' = geoFace (c' i) A ∩ geoFace (c' j) B ∧
            geoFace (c' j) B' = geoFace (c' i) A ∩ geoFace (c' j) B) := by
  intro N m X _ _ T c hinj ε hε
  -- the simplices
  let J := Σ i : Fin m, {A : Finset (T i).V // A ∈ (T i).F}
  let φ : ∀ i, X i → VFC.Rn N := fun i x => ∑ v, lam (T i) x v • c i v
  -- affine independence of the vertices of every face
  let L : ∀ j : J, (↥j.2.1 → ℝ) →ₗ[ℝ] ℝ × VFC.Rn N := fun j =>
    LinearMap.prod (∑ a, LinearMap.proj a)
      (∑ a : ↥j.2.1, (LinearMap.proj a).smulRight (c j.1 a.1))
  have hL1 : ∀ (j : J) (w : ↥j.2.1 → ℝ), L j w = (∑ a, w a, ∑ a, w a • c j.1 a.1) := by
    intro j w
    simp only [L, LinearMap.prod_apply, Pi.prod, LinearMap.coeFn_sum, Finset.sum_apply,
      LinearMap.proj_apply, LinearMap.smulRight_apply]
  have hker : ∀ j : J, LinearMap.ker (L j) = ⊥ := by
    intro j
    rw [LinearMap.ker_eq_bot']
    intro w hw
    rw [hL1, Prod.mk_eq_zero] at hw
    obtain ⟨hw1, hw2⟩ := hw
    rcases isEmpty_or_nonempty ↥j.2.1 with he | hne
    · exact funext fun a => (he.false a).elim
    set n := Fintype.card ↥j.2.1 with hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
    set M := ∑ a, |w a| with hM
    have hM0 : 0 ≤ M := sum_nonneg fun a _ => abs_nonneg _
    set t : ℝ := 1 / (n * (M + 1)) with ht
    have ht0 : 0 < t := div_pos one_pos (mul_pos hn0 (by linarith))
    let ex : (↥j.2.1 → ℝ) → (T j.1).V → ℝ := fun u v =>
      if h : v ∈ j.2.1 then u ⟨v, h⟩ else 0
    have hsum : ∀ (u : ↥j.2.1 → ℝ) {Y : Type} [AddCommMonoid Y] (f : (T j.1).V → ℝ → Y),
        (∀ v, f v 0 = 0) → (∑ v, f v (ex u v)) = ∑ a : ↥j.2.1, f a.1 (u a) := by
      intro u Y _ f hf
      have h1 : (∑ v, f v (ex u v)) = ∑ v ∈ j.2.1, f v (ex u v) := by
        refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
        simp only [ex, dif_neg hv, hf]
      rw [h1, ← sum_coe_sort]
      refine sum_congr rfl fun a _ => ?_
      simp only [ex, dif_pos a.2]
    have hmem : ∀ u : ↥j.2.1 → ℝ, (∀ a, 0 ≤ u a) → (∑ a, u a) = 1 →
        ex u ∈ realSet (T j.1).F := by
      intro u u0 u1
      refine ⟨fun v => ?_, ?_, (T j.1).down _ j.2.2 _ fun v hv => ?_⟩
      · simp only [ex]
        split
        · exact u0 _
        · exact le_rfl
      · rw [hsum u (fun _ t => t) fun _ => rfl, u1]
      · rw [mem_supp] at hv
        by_contra hc
        exact hv (by simp only [ex, dif_neg hc])
    let u1 : ↥j.2.1 → ℝ := fun _ => 1 / n
    let u2 : ↥j.2.1 → ℝ := fun a => 1 / n + t * w a
    have hu1s : (∑ a, u1 a) = 1 := by
      simp only [u1, sum_const, card_univ, ← hn, nsmul_eq_mul]
      field_simp
    have hu2s : (∑ a, u2 a) = 1 := by
      simp only [u2]
      rw [sum_add_distrib, ← mul_sum, hw1, mul_zero, add_zero]
      exact hu1s
    have hu2n : ∀ a, 0 ≤ u2 a := by
      intro a
      have h1 : |w a| ≤ M := single_le_sum (f := fun a => |w a|) (fun a _ => abs_nonneg _)
        (mem_univ a)
      have h2 : t * |w a| ≤ 1 / n := by
        rw [ht, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (mul_pos hn0 (by linarith)) hn0]
        nlinarith [mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right zero_le_one))
          hn0.le]
      have h3 : -(t * |w a|) ≤ t * w a := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _) ht0.le
      simp only [u2]
      linarith
    have m1 := hmem u1 (fun _ => div_nonneg zero_le_one hn0.le) hu1s
    have m2 := hmem u2 hu2n hu2s
    have hlam : ∀ (u : (T j.1).V → ℝ) (hu : u ∈ realSet (T j.1).F),
        lam (T j.1) ((T j.1).e.symm ⟨u, hu⟩) = u := by
      intro u hu
      simp only [lam, Homeomorph.apply_symm_apply]
    have hφ : ∀ (u : ↥j.2.1 → ℝ) (hu : ex u ∈ realSet (T j.1).F),
        φ j.1 ((T j.1).e.symm ⟨ex u, hu⟩) = ∑ a, u a • c j.1 a.1 := by
      intro u hu
      simp only [φ, hlam]
      exact hsum u (fun v t => t • c j.1 v) fun _ => zero_smul ℝ _
    have h12 : (∑ a, u1 a • c j.1 a.1) = ∑ a, u2 a • c j.1 a.1 := by
      simp only [u1, u2, add_smul, sum_add_distrib, mul_smul, ← smul_sum (r := t), hw2,
        smul_zero, add_zero]
    have h3 := hinj j.1 (((hφ u1 m1).trans (h12.trans (hφ u2 m2).symm)) :
      φ j.1 _ = φ j.1 _)
    have h4 := congrArg Subtype.val ((T j.1).e.symm.injective h3)
    funext a
    have h5 := congrFun h4 a.1
    simp only [ex, dif_pos a.2, u1, u2, Subtype.coe_eta] at h5
    have h6 : t * w a = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left ht0.ne'
  have hM : ∀ j : J, ∃ M : (ℝ × VFC.Rn N) →ₗ[ℝ] (↥j.2.1 → ℝ), M.comp (L j) = LinearMap.id :=
    fun j => (L j).exists_leftInverse_of_injective (hker j)
  choose M hM using hM
  -- the hyperplanes
  let K := Σ j : J, (↥j.2.1 ⊕ (Unit ⊕ Fin N))
  let βl : ∀ j : J, ↥j.2.1 → (VFC.Rn N →ₗ[ℝ] ℝ) := fun j a =>
    (LinearMap.proj a).comp ((M j).comp (LinearMap.inr ℝ ℝ (VFC.Rn N)))
  let βc : ∀ j : J, ↥j.2.1 → ℝ := fun j a => M j (1, 0) a
  let l : K → (VFC.Rn N →ₗ[ℝ] ℝ) := fun k => Sum.elim (βl k.1)
    (Sum.elim (fun _ => ∑ a, βl k.1 a)
      (fun q => (EuclideanSpace.proj q).toLinearMap.comp
        ((∑ a : ↥k.1.2.1, (βl k.1 a).smulRight (c k.1.1 a.1)) - LinearMap.id))) k.2
  let c0 : K → ℝ := fun k => Sum.elim (βc k.1)
    (Sum.elim (fun _ => (∑ a, βc k.1 a) - 1)
      (fun q => (∑ a : ↥k.1.2.1, βc k.1 a • c k.1.1 a.1) q)) k.2
  have hβ : ∀ (j : J) (x : VFC.Rn N) (a : ↥j.2.1),
      Arr.val l c0 ⟨j, Sum.inl a⟩ x = M j (1, x) a := by
    intro j x a
    have e : ((1 : ℝ), x) = (1, 0) + (0, x) := by simp
    rw [e, map_add, Pi.add_apply, add_comm]
    rfl
  have hr1 : ∀ (j : J) (x : VFC.Rn N),
      Arr.val l c0 ⟨j, Sum.inr (Sum.inl ())⟩ x = (∑ a, M j (1, x) a) - 1 := by
    intro j x
    have h1 : Arr.val l c0 ⟨j, Sum.inr (Sum.inl ())⟩ x = (∑ a, Arr.val l c0 ⟨j, Sum.inl a⟩ x) - 1 := by
      simp only [Arr.val, l, c0, Sum.elim_inl, Sum.elim_inr, LinearMap.coeFn_sum, Finset.sum_apply,
        sum_add_distrib]
      ring
    rw [h1]
    simp only [hβ]
  have hr2 : ∀ (j : J) (x : VFC.Rn N) (q : Fin N),
      Arr.val l c0 ⟨j, Sum.inr (Sum.inr q)⟩ x = ((∑ a, M j (1, x) a • c j.1 a.1) - x) q := by
    intro j x q
    have h1 : (∑ a : ↥j.2.1, M j (1, x) a • c j.1 a.1) =
        (∑ a : ↥j.2.1, βl j a x • c j.1 a.1) + ∑ a : ↥j.2.1, βc j a • c j.1 a.1 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← add_smul, ← hβ j x a]
      rfl
    have h2 : Arr.val l c0 ⟨j, Sum.inr (Sum.inr q)⟩ x =
        ((∑ a : ↥j.2.1, βl j a x • c j.1 a.1) - x) q +
          (∑ a : ↥j.2.1, βc j a • c j.1 a.1) q := by
      simp only [Arr.val, l, c0, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply, LinearMap.id_coe, id_eq]
      rfl
    rw [h2, h1]
    change (_ - x q) + _ = (_ + _) - x q
    ring
  let Cs : J → Set (VFC.Rn N) := fun j => convexHull ℝ (c j.1 '' (j.2.1 : Set (T j.1).V))
  have hmemC : ∀ (j : J) (x : VFC.Rn N), x ∈ Cs j ↔
      (∀ a, 0 ≤ Arr.val l c0 ⟨j, Sum.inl a⟩ x) ∧ Arr.val l c0 ⟨j, Sum.inr (Sum.inl ())⟩ x = 0 ∧
        ∀ q, Arr.val l c0 ⟨j, Sum.inr (Sum.inr q)⟩ x = 0 := by
    intro j x
    constructor
    · intro hx
      obtain ⟨w, w0, w1, wA, wx⟩ := mem_hull.1 hx
      have h1 : (∑ a : ↥j.2.1, w a.1) = 1 := by
        rw [sum_coe_sort j.2.1 w, ← w1]
        exact sum_subset (subset_univ _) fun v _ hv => wA v hv
      have h2 : (∑ a : ↥j.2.1, w a.1 • c j.1 a.1) = x := by
        rw [sum_coe_sort j.2.1 fun v => w v • c j.1 v, ← wx]
        exact sum_subset (subset_univ _) fun v _ hv => by rw [wA v hv, zero_smul]
      have h3 : M j (1, x) = fun a : ↥j.2.1 => w a.1 := by
        have h4 := LinearMap.congr_fun (hM j) (fun a : ↥j.2.1 => w a.1)
        rw [LinearMap.comp_apply, hL1, h1, h2] at h4
        exact h4
      refine ⟨fun a => ?_, ?_, fun q => ?_⟩
      · rw [hβ, h3]; exact w0 _
      · rw [hr1, h3]
        simp only [h1, sub_self]
      · rw [hr2, h3]
        simp only [h2, sub_self]
        rfl
    · rintro ⟨h0, h1, h2⟩
      have e1 : (∑ a, M j (1, x) a) = 1 := by
        rw [hr1] at h1
        linarith
      have e2 : (∑ a : ↥j.2.1, M j (1, x) a • c j.1 a.1) = x := by
        rw [← sub_eq_zero]
        ext q
        rw [← hr2, h2]
        rfl
      rw [← e2]
      refine (convex_convexHull ℝ _).sum_mem (fun a _ => ?_) e1
        fun a _ => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
      rw [← hβ]
      exact h0 a
  have hCc : ∀ j, Convex ℝ (Cs j) := fun j => convex_convexHull ℝ _
  have hCs : ∀ j, ∀ x ∈ Cs j, ∀ y, Le (sg l c0 y) (sg l c0 x) → y ∈ Cs j := by
    intro j x hx y hle
    obtain ⟨h0, h1, h2⟩ := (hmemC j x).1 hx
    have hz : ∀ k : K, Arr.val l c0 k x = 0 → Arr.val l c0 k y = 0 := by
      intro k hk
      have h3 := hle k
      have h4 : sg l c0 x k = 0 := by
        change SignType.sign (Arr.val l c0 k x) = 0
        rw [hk, sign_zero]
      rw [h4, or_self] at h3
      exact sign_eq_zero_iff.1 h3
    refine (hmemC j y).2 ⟨fun a => ?_, hz _ h1, fun q => hz _ (h2 q)⟩
    have h3 : Ok (Arr.val l c0 ⟨j, Sum.inl a⟩ y) (SignType.sign (Arr.val l c0 ⟨j, Sum.inl a⟩ x)) :=
      hle ⟨j, Sum.inl a⟩
    rcases (h0 a).eq_or_lt with h4 | h4
    · exact (hz _ h4.symm).ge
    · rw [sign_pos h4, ok_pos] at h3
      exact h3
  let U : Set (VFC.Rn N) := ⋃ j, Cs j
  have hUs : ∀ x ∈ U, ∀ y, Le (sg l c0 y) (sg l c0 x) → y ∈ U := by
    intro x hx y hle
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨j, hCs j x hj y hle⟩
  have hbd : ∃ b : ℝ, ∀ x ∈ U, ‖x‖ ≤ b := by
    have h1 : IsCompact U := isCompact_iUnion fun j =>
      (j.2.1.finite_toSet.image (c j.1)).isCompact_convexHull
    exact h1.isBounded.exists_norm_le
  -- the image of each complex
  let S : Fin m → Finset J := fun i => univ.filter fun j => j.1 = i
  have himg : ∀ i x, φ i x ∈ W Cs (S i) := by
    intro i x
    refine Set.mem_iUnion₂.2 ⟨⟨i, ⟨supp (lam (T i) x), lam_supp (T i) x⟩⟩,
      mem_filter.2 ⟨mem_univ _, rfl⟩, ?_⟩
    refine mem_hull.2 ⟨lam (T i) x, lam_nonneg _ _, lam_sum _ _, fun v hv => ?_, rfl⟩
    by_contra hc
    exact hv (mem_supp.2 hc)
  have hsurj : ∀ i, ∀ p ∈ W Cs (S i), ∃ x, φ i x = p := by
    intro i p hp
    obtain ⟨⟨i', A⟩, hj, hpj⟩ := Set.mem_iUnion₂.1 hp
    have e : i' = i := (mem_filter.1 hj).2
    subst e
    obtain ⟨w, w0, w1, wA, wx⟩ := mem_hull.1 hpj
    have hmem : w ∈ realSet (T i').F := by
      refine ⟨w0, w1, (T i').down _ A.2 _ fun v hv => ?_⟩
      rw [mem_supp] at hv
      exact by_contra fun hc => hv (wA v hc)
    refine ⟨(T i').e.symm ⟨w, hmem⟩, ?_⟩
    simp only [φ, lam, Homeomorph.apply_symm_apply]
    exact wx
  have h1 : ∀ i, ∃ h : X i ≃ₜ W Cs (S i), ∀ x, (h x).1 = φ i x := by
    intro i
    let f : X i → W Cs (S i) := fun x => ⟨φ i x, himg i x⟩
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => hinj i (congrArg Subtype.val h), fun p => ?_⟩
      obtain ⟨x, hx⟩ := hsurj i p.1 p.2
      exact ⟨x, Subtype.ext hx⟩
    have hc : Continuous (Equiv.ofBijective f hf) := by
      refine Continuous.subtype_mk (continuous_finset_sum _ fun v _ => ?_) _
      exact ((continuous_apply v).comp (continuous_lam (T i))).smul continuous_const
    exact ⟨Continuous.homeoOfEquivCompactToT2 hc, fun x => rfl⟩
  choose h1 h1v using h1
  have hsub : ∀ i, W Cs (S i) ⊆ U := by
    intro i p hp
    obtain ⟨j, _, hpj⟩ := Set.mem_iUnion₂.1 hp
    exact Set.mem_iUnion.2 ⟨j, hpj⟩
  have h2 := fun i => exists_homeo l c0 U hUs hbd Cs hCc hCs (S i) (hsub i)
  choose h2 h2v using h2
  let T' : ∀ i, Tri (X i) := fun i =>
    { V := VW l c0 U Cs (S i)
      F := FW l c0 U Cs (S i)
      down := FW_down l c0 U Cs (S i)
      e := (h1 i).trans (h2 i).symm }
  let c' : ∀ i, (T' i).V → VFC.Rn N := fun i u => pt l c0 U u.1
  have hmap : ∀ i x, (∑ v, lam (T' i) x v • c' i v) = φ i x := by
    intro i x
    have h3 : (∑ v, lam (T' i) x v • c' i v) = gW l c0 U Cs (S i) ((h2 i).symm (h1 i x)) := rfl
    rw [h3, ← h2v, Homeomorph.apply_symm_apply, h1v]
  refine ⟨T', c', fun i x => ?_, fun i a b h => ?_, fun i j A B hA hB => Or.inr ?_⟩
  · rw [hmap]
    change dist (φ i x) (φ i x) ≤ ε
    rw [dist_self]
    exact hε.le
  · exact hinj i (((hmap i a).symm.trans (h.trans (hmap i b))) : φ i a = φ i b)
  · change Finset (VW l c0 U Cs (S i)) at A
    change Finset (VW l c0 U Cs (S j)) at B
    change A ∈ FW l c0 U Cs (S i) at hA
    change B ∈ FW l c0 U Cs (S j) at hB
    let Av : Finset (Vx l c0 U) := A.image Subtype.val
    let Bv : Finset (Vx l c0 U) := B.image Subtype.val
    let A' : Finset (VW l c0 U Cs (S i)) := A.filter fun a => a.1 ∈ Bv
    let B' : Finset (VW l c0 U Cs (S j)) := B.filter fun b => b.1 ∈ Av
    have chain : ∀ (k : Fin m) (D : Finset (VW l c0 U Cs (S k))), D ∈ FW l c0 U Cs (S k) →
        IsChain l c0 U (D.image Subtype.val) := by
      intro k D hD a ha b hb
      obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
      exact (mem_filter.1 hD).2 a' ha' b' hb'
    have face : ∀ (k : Fin m) (D : Finset (VW l c0 U Cs (S k))),
        geoFace (N := N) (fun u : VW l c0 U Cs (S k) => pt l c0 U u.1) D =
          convexHull ℝ (pt l c0 U '' ((D.image Subtype.val : Finset (Vx l c0 U)) : Set _)) := by
      intro k D
      rw [geoFace, coe_image, Set.image_image]
    have eA : A'.image Subtype.val = Av ∩ Bv := image_filter_inter A B
    have eB : B'.image Subtype.val = Av ∩ Bv :=
      (image_filter_inter B A).trans (inter_comm _ _)
    have hint := hull_inter l c0 U Av Bv (chain i A hA) (chain j B hB)
    refine ⟨A', B', FW_down l c0 U Cs (S i) A hA _ (filter_subset _ _),
      FW_down l c0 U Cs (S j) B hB _ (filter_subset _ _), filter_subset _ _, filter_subset _ _,
      ?_, ?_⟩
    · change geoFace (N := N) (fun u : VW l c0 U Cs (S i) => pt l c0 U u.1) A' =
        geoFace (N := N) (fun u : VW l c0 U Cs (S i) => pt l c0 U u.1) A ∩
          geoFace (N := N) (fun u : VW l c0 U Cs (S j) => pt l c0 U u.1) B
      rw [face, face, face, eA]
      exact hint.symm
    · change geoFace (N := N) (fun u : VW l c0 U Cs (S j) => pt l c0 U u.1) B' =
        geoFace (N := N) (fun u : VW l c0 U Cs (S i) => pt l c0 U u.1) A ∩
          geoFace (N := N) (fun u : VW l c0 U Cs (S j) => pt l c0 U u.1) B
      rw [face, face, face, eB]
      exact hint.symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.PL
