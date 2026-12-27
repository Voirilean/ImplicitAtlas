import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Sign

/-!
# The cell decomposition of a hyperplane arrangement

Sign vectors of finitely many affine functionals cut a compact sign-closed region into cells;
choosing one point in every cell, every point of the region has a unique barycentric
representation over a chain of cells.  The representative points are a parameter.
-/

noncomputable section

open Finset
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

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

variable {K : Type} [Fintype K] (l : K → (E →ₗ[ℝ] ℝ)) (c0 : K → ℝ)

noncomputable def val (k : K) (x : E) : ℝ := l k x + c0 k

noncomputable def sg (x : E) : K → SignType := fun k => SignType.sign (val l c0 k x)

def Le (t s : K → SignType) : Prop := ∀ k, t k = 0 ∨ t k = s k

omit [Fintype K] in
theorem Le.refl (s : K → SignType) : Le s s := fun _ => Or.inr rfl

omit [Fintype K] in
theorem Le.trans {t u s : K → SignType} (h1 : Le t u) (h2 : Le u s) : Le t s := fun k => by
  rcases h1 k with h | h
  · exact Or.inl h
  · rw [h]; exact h2 k

omit [Fintype K] in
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

omit [Fintype K] in
theorem val_sum {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → E) (h : (∑ v, w v) = 1)
    (k : K) : val l c0 k (∑ v, w v • p v) = ∑ v, w v * val l c0 k (p v) := by
  simp only [val, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib, ← sum_mul, h, one_mul]

omit [Fintype K] in
theorem le_comb {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → E) (h0 : ∀ v, 0 ≤ w v)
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

omit [Fintype K] in
theorem sg_comb {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → E) (h0 : ∀ v, 0 ≤ w v)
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

omit [Fintype K] in
/-- A point strictly between `b` and a point of the closed cell of `b` lies in the cell of `b`. -/
theorem sg_segment (b y : E) (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ < 1)
    (hy : Le (sg l c0 y) (sg l c0 b)) : sg l c0 ((1 - μ) • b + μ • y) = sg l c0 b := by
  have h := sg_comb l c0 (ι := Fin 2) ![1 - μ, μ] ![b, y]
    (fun v => by fin_cases v <;> simp [h0, h1.le]) (by simp [Fin.sum_univ_two]) (sg l c0 b)
    (fun v _ => by
      fin_cases v
      · exact Le.refl _
      · exact hy) 0 (by simpa using h1) rfl
  simpa [Fin.sum_univ_two] using h

/-! ### The subdivision of the arrangement restricted to a compact sign-closed region -/

variable (U : Set E)

noncomputable def R : Finset (K → SignType) := univ.filter fun s => ∃ x ∈ U, sg l c0 x = s

abbrev Vx := {s : K → SignType // s ∈ R l c0 U}

theorem mem_R {x : E} (hx : x ∈ U) : sg l c0 x ∈ R l c0 U :=
  mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩

/-- A choice of representative points for the cells. -/
structure Reps where
  pt : Vx l c0 U → E
  mem : ∀ v, pt v ∈ U
  sg_eq : ∀ v, sg l c0 (pt v) = v.1

variable (ρ : Reps l c0 U)

def IsRep (w : Vx l c0 U → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧ ∀ a b, w a ≠ 0 → w b ≠ 0 → Le a.1 b.1 ∨ Le b.1 a.1

noncomputable def P (w : Vx l c0 U → ℝ) : E := ∑ v, w v • ρ.pt v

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
    (htop : ∀ v, w v ≠ 0 → Le v.1 t.1) : sg l c0 (P l c0 U ρ w) = t.1 :=
  sg_comb l c0 w _ hw.1 hw.2.1 t.1 (fun v hv => by rw [ρ.sg_eq]; exact htop v hv) t ht (ρ.sg_eq _)

theorem isRep_single (s : Vx l c0 U) : IsRep l c0 U (Pi.single s 1) := by
  refine ⟨fun v => ?_, by simp [Pi.single_apply], fun a b ha hb => ?_⟩
  · rw [Pi.single_apply]; split <;> norm_num
  · have h : ∀ v : Vx l c0 U, (Pi.single s (1:ℝ) : Vx l c0 U → ℝ) v ≠ 0 → v = s := by
      intro v hv
      by_contra e
      exact hv (by rw [Pi.single_apply, if_neg e])
    rw [h a ha, h b hb]
    exact Or.inl (Le.refl _)

theorem P_single (s : Vx l c0 U) : P l c0 U ρ (Pi.single s 1) = ρ.pt s := by
  simp [P, Pi.single_apply, ite_smul]

variable (hU : ∀ x ∈ U, ∀ y, Le (sg l c0 y) (sg l c0 x) → y ∈ U)
  (hbd : ∃ C : ℝ, ∀ x ∈ U, ‖x‖ ≤ C)

include hU hbd in
theorem exists_rep (x : E) (hx : x ∈ U) :
    ∃ w, IsRep l c0 U w ∧ (∀ v, w v ≠ 0 → Le v.1 (sg l c0 x)) ∧ P l c0 U ρ w = x := by
  induction' h : nz (sg l c0 x) using Nat.strong_induction_on with n ih generalizing x
  let s : Vx l c0 U := ⟨sg l c0 x, mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩⟩
  have hsb : sg l c0 (ρ.pt s) = sg l c0 x := ρ.sg_eq s
  by_cases hxb : x = ρ.pt s
  · refine ⟨Pi.single s 1, isRep_single l c0 U s, fun v hv => ?_,
      (P_single l c0 U ρ s).trans hxb.symm⟩
    have e : v = s := by
      by_contra e
      exact hv (by rw [Pi.single_apply, if_neg e])
    rw [e]
    exact Le.refl _
  set b := ρ.pt s with hb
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
  · have h1 : P l c0 U ρ w = τ⁻¹ • P l c0 U ρ wy + (1 - τ⁻¹) • b := by
      rw [hb, ← P_single l c0 U ρ s]
      simp only [P, hw, add_smul, mul_smul, sum_add_distrib, smul_sum]
    rw [h1, hwyP, hy, smul_add, smul_smul, inv_mul_cancel₀ hτ0.ne', one_smul, sub_smul, one_smul]
    abel

theorem rep_unique (w w' : Vx l c0 U → ℝ) (hw : IsRep l c0 U w) (hw' : IsRep l c0 U w')
    (hP : P l c0 U ρ w = P l c0 U ρ w') : w = w' := by
  induction' h : (univ.filter fun v => w v ≠ 0).card using Nat.strong_induction_on with n ih
    generalizing w w'
  obtain ⟨t, ht, htop⟩ := exists_top l c0 U hw
  obtain ⟨t', ht', htop'⟩ := exists_top l c0 U hw'
  have e : t' = t := Subtype.ext (by
    rw [← sg_P l c0 U ρ hw' t' ht' htop', ← hP, sg_P l c0 U ρ hw t ht htop])
  rw [e] at ht' htop'
  set b := ρ.pt t with hb
  have hsb : sg l c0 b = t.1 := ρ.sg_eq t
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
        P l c0 U ρ u = u t • b + (1 - u t) • P l c0 U ρ r ∧ Le (sg l c0 (P l c0 U ρ r)) t.1 ∧
        sg l c0 (P l c0 U ρ r) ≠ t.1 := by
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
    have hPu : P l c0 U ρ u = u t • b + (1 - u t) • P l c0 U ρ r := by
      have h2 : P l c0 U ρ u = (1 - u t) • P l c0 U ρ r + u t • P l c0 U ρ (Pi.single t 1) := by
        unfold P
        rw [smul_sum, smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        conv_lhs => rw [hsplit v]
        rw [add_smul, mul_smul, mul_smul]
      rw [h2, P_single, add_comm]
    obtain ⟨t2, ht2, htop2⟩ := exists_top l c0 U hrrep
    have h2 := hsuppr t2 ht2.ne'
    have hsgr := sg_P l c0 U ρ hrrep t2 ht2 htop2
    refine ⟨r, hrrep, hur, hrt, hPu, ?_, ?_⟩
    · rw [hsgr]; exact hutop t2 h2.2
    · rw [hsgr]
      exact fun ec => h2.1 (Subtype.ext ec)
  have point : ∀ u : Vx l c0 U → ℝ, IsRep l c0 U u → (∀ v, u v ≠ 0 → Le v.1 t.1) →
      P l c0 U ρ u = b → u t = 1 := by
    intro u hu hutop hPb
    by_contra hc
    have h1 : u t < 1 := lt_of_le_of_ne (le1 u hu) hc
    obtain ⟨r, _, _, _, hPr, _, hne⟩ := rest u hu hutop h1
    rw [hPb] at hPr
    have h2 : (1 - u t) • P l c0 U ρ r = (1 - u t) • b := by
      rw [sub_smul (1:ℝ) (u t) b, one_smul]
      exact eq_sub_of_add_eq' hPr.symm
    have h3 := smul_right_injective (E) (sub_pos.2 h1).ne' h2
    exact hne (by rw [h3, hsb])
  by_cases h1 : w t = 1
  · have hwb : P l c0 U ρ w = b := by rw [one w hw h1, P_single]
    have h1' := point w' hw' htop' (hP ▸ hwb)
    rw [one w hw h1, one w' hw' h1']
  by_cases h1' : w' t = 1
  · have hwb : P l c0 U ρ w' = b := by rw [one w' hw' h1', P_single]
    exact absurd (point w hw htop (hP.trans hwb)) h1
  have hα : w t < 1 := lt_of_le_of_ne (le1 w hw) h1
  have hα' : w' t < 1 := lt_of_le_of_ne (le1 w' hw') h1'
  obtain ⟨r, hr, hur, hrt, hPr, hle, hne⟩ := rest w hw htop hα
  obtain ⟨r', hr', hur', hrt', hPr', hle', hne'⟩ := rest w' hw' htop' hα'
  have no : ∀ (α β : ℝ) (y z : E), α < β → β < 1 → Le (sg l c0 z) t.1 →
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
      exact smul_right_injective (E) hα1.ne' h2
    rw [hy, sg_segment l c0 b z _ hμ0 hμ1 (by rw [hsb]; exact hz), hsb]
  have heq : w t • b + (1 - w t) • P l c0 U ρ r = w' t • b + (1 - w' t) • P l c0 U ρ r' := by
    rw [← hPr, ← hPr', hP]
  have hαα : w t = w' t := by
    rcases lt_trichotomy (w t) (w' t) with hlt | he | hgt
    · exact absurd (no _ _ _ _ hlt hα' hle' heq) hne
    · exact he
    · exact absurd (no _ _ _ _ hgt hα hle heq.symm) hne'
  have hPP : P l c0 U ρ r = P l c0 U ρ r' := by
    rw [← hαα] at heq
    exact smul_right_injective (E) (sub_pos.2 hα).ne' (add_left_cancel heq)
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

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout
end
