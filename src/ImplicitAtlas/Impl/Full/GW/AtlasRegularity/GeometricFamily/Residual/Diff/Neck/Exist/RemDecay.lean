import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeakJetComp

/-!
# Classical `partialWord` Bounds and Composition Remainder Decay (`RemDecay`)
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

lemma partialWord_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l₁ l₂ : List (Fin 2)) (f : PlaneCoord → E) :
    partialWord (l₁ ++ l₂) f = partialWord l₁ (partialWord l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons d l₁ ih =>
    funext y
    change fderiv ℝ (partialWord (l₁ ++ l₂) f) y (planeDir d) =
      fderiv ℝ (partialWord l₁ (partialWord l₂ f)) y (planeDir d)
    rw [ih]

lemma partialWord_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PlaneCoord → E} {y : PlaneCoord} (h : f =ᶠ[𝓝 y] g) :
    ∀ l : List (Fin 2), partialWord l f =ᶠ[𝓝 y] partialWord l g
  | [] => h
  | d :: l =>
    (partialWord_eventuallyEq h l).fderiv.mono fun _ hy =>
      congrArg (fun L : PlaneCoord →L[ℝ] E => L (planeDir d)) hy

lemma partialWord_finset_sum {α : Type*} {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    (s : Finset α) (f : α → PlaneCoord → ℝ)
    (hf : ∀ a ∈ s, ContDiffOn ℝ (n : WithTop ℕ∞) (f a) U) :
    ∀ (l : List (Fin 2)), l.length ≤ n → ∀ y ∈ U,
      partialWord l (fun y' => ∑ a ∈ s, f a y') y = ∑ a ∈ s, partialWord l (f a) y
  | [], _, _, _ => rfl
  | d :: l, hlen, y, hy => by
    have hlen' : l.length ≤ n := Nat.le_of_succ_le hlen
    have ih := partialWord_finset_sum hU s f hf l hlen'
    have hev : partialWord l (fun y' => ∑ a ∈ s, f a y') =ᶠ[𝓝 y]
        fun y' => ∑ a ∈ s, partialWord l (f a) y' := by
      filter_upwards [hU.mem_nhds hy] with y' hy' using ih y' hy'
    have hd : ∀ a ∈ s, DifferentiableAt ℝ (partialWord l (f a)) y := by
      intro a ha
      have h1 : 1 ≤ n - l.length := by simp only [List.length_cons] at hlen; omega
      exact ((partialWord_contDiffOn_nat hU (hf a ha) l hlen').contDiffAt
        (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast h1)
    have hsum : HasFDerivAt (fun y' => ∑ a ∈ s, partialWord l (f a) y')
        (∑ a ∈ s, fderiv ℝ (partialWord l (f a)) y) y :=
      HasFDerivAt.sum fun a ha => (hd a ha).hasFDerivAt
    change fderiv ℝ (partialWord l (fun y' => ∑ a ∈ s, f a y')) y (planeDir d) = _
    rw [hev.fderiv_eq, hsum.fderiv]
    simp [ContinuousLinearMap.sum_apply, partialWord]

lemma partialWord_mul_eq {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f g : PlaneCoord → ℝ} (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f U)
    (hg : ContDiffOn ℝ (n : WithTop ℕ∞) g U) :
    ∀ (l : List (Fin 2)), l.length ≤ n → ∀ y ∈ U,
      partialWord l (fun y' => f y' * g y') y =
        ((leibnizTerms l).map fun p => partialWord p.1 f y * partialWord p.2 g y).sum
  | [], _, _, _ => by simp [partialWord, leibnizTerms]
  | d :: l, hlen, y, hy => by
    have hlen' : l.length ≤ n := Nat.le_of_succ_le hlen
    have ih := partialWord_mul_eq hU hf hg l hlen'
    have hev : partialWord l (fun y' => f y' * g y') =ᶠ[𝓝 y]
        fun y' => ((leibnizTerms l).map fun p => partialWord p.1 f y' * partialWord p.2 g y').sum := by
      filter_upwards [hU.mem_nhds hy] with y' hy' using ih y' hy'
    have hterm : ∀ p ∈ leibnizTerms l,
        HasFDerivAt (fun y' => partialWord p.1 f y' * partialWord p.2 g y')
          (partialWord p.1 f y • fderiv ℝ (partialWord p.2 g) y +
            partialWord p.2 g y • fderiv ℝ (partialWord p.1 f) y) y := by
      intro p hp
      have hpl := leibnizTerms_lengths l p hp
      have h1 : 1 ≤ n - p.1.length := by simp only [List.length_cons] at hlen; omega
      have h2 : 1 ≤ n - p.2.length := by simp only [List.length_cons] at hlen; omega
      have hdf := ((partialWord_contDiffOn_nat hU hf p.1 (by omega)).contDiffAt
        (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast h1)
      have hdg := ((partialWord_contDiffOn_nat hU hg p.2 (by omega)).contDiffAt
        (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast h2)
      exact hdf.hasFDerivAt.mul hdg.hasFDerivAt
    have hsum_aux : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (∀ p ∈ L, HasFDerivAt (fun y' => partialWord p.1 f y' * partialWord p.2 g y')
          (partialWord p.1 f y • fderiv ℝ (partialWord p.2 g) y +
            partialWord p.2 g y • fderiv ℝ (partialWord p.1 f) y) y) →
        HasFDerivAt (fun y' => (L.map fun p => partialWord p.1 f y' * partialWord p.2 g y').sum)
          ((L.map fun p => partialWord p.1 f y • fderiv ℝ (partialWord p.2 g) y +
            partialWord p.2 g y • fderiv ℝ (partialWord p.1 f) y).sum) y := by
      intro L; induction L with
      | nil => intro _; simpa using hasFDerivAt_const (0 : ℝ) y
      | cons p ps ihp =>
        intro hL
        simpa using (hL p (List.mem_cons_self p ps)).add
          (ihp fun q hq => hL q (List.mem_cons_of_mem p hq))
    have hsum := hsum_aux (leibnizTerms l) hterm
    change fderiv ℝ (partialWord l (fun y' => f y' * g y')) y (planeDir d) = _
    rw [hev.fderiv_eq, hsum.fderiv]
    have hlmap : ∀ (L : List (PlaneCoord →L[ℝ] ℝ)) (v : PlaneCoord),
        L.sum v = (L.map fun T => T v).sum := by
      intro L v; induction L with | nil => simp | cons T Ts ihT => simp [ihT]
    rw [hlmap]
    simp only [leibnizTerms, List.map_append, List.sum_append, List.map_map]
    clear hsum hsum_aux hterm ih hev hlen hlen'
    induction leibnizTerms l with
    | nil => simp
    | cons p ps ihp =>
      simp only [List.map_cons, List.sum_cons, Function.comp, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, partialWord]
      linarith

private lemma list_norm_sum_le (L : List ℝ) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => exact (norm_add_le x xs.sum).trans (add_le_add_left ih _)

private lemma list_sum_mul (L : List ℝ) (c : ℝ) : L.sum * c = (L.map (· * c)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

lemma partialWord_mul_bound {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f g : PlaneCoord → ℝ} {B₁ B₂ : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f U) (hg : ContDiffOn ℝ (n : WithTop ℕ∞) g U)
    (hB₁ : ∀ y ∈ U, 0 ≤ B₁ y)
    (hfb : ∀ p : List (Fin 2), p.length ≤ n → ∃ C ≥ 0, ∀ y ∈ U, ‖partialWord p f y‖ ≤ C * B₁ y)
    (hgb : ∀ q : List (Fin 2), q.length ≤ n → ∃ C ≥ 0, ∀ y ∈ U, ‖partialWord q g y‖ ≤ C * B₂ y)
    (l : List (Fin 2)) (hl : l.length ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ‖partialWord l (fun y' => f y' * g y') y‖ ≤ C * (B₁ y * B₂ y) := by
  choose Cf hCf0 hCf using fun (p : {p : List (Fin 2) // p.length ≤ n}) => hfb p.1 p.2
  choose Cg hCg0 hCg using fun (q : {q : List (Fin 2) // q.length ≤ n}) => hgb q.1 q.2
  let C : ℝ := ((leibnizTerms l).map fun p =>
    if hp : p.1.length ≤ n ∧ p.2.length ≤ n then Cf ⟨p.1, hp.1⟩ * Cg ⟨p.2, hp.2⟩ else 0).sum
  refine ⟨C, List.sum_nonneg fun x hx => ?_, fun y hy => ?_⟩
  · rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    split_ifs with hp
    · exact mul_nonneg (hCf0 _) (hCg0 _)
    · exact le_rfl
  · rw [partialWord_mul_eq hU hf hg l hl y hy]
    refine (list_norm_sum_le _).trans ?_
    rw [show C * (B₁ y * B₂ y) = _ from list_sum_mul _ _]
    have hle : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (∀ p ∈ L, p.1.length + p.2.length = l.length) →
        (L.map fun p => ‖partialWord p.1 f y * partialWord p.2 g y‖).sum ≤
        (L.map fun p => (if hp : p.1.length ≤ n ∧ p.2.length ≤ n then
          Cf ⟨p.1, hp.1⟩ * Cg ⟨p.2, hp.2⟩ else 0) * (B₁ y * B₂ y)).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons p ps ihL =>
        simp only [List.map_cons, List.sum_cons]
        have hpl := hL p (List.mem_cons_self p ps)
        have hp : p.1.length ≤ n ∧ p.2.length ≤ n := ⟨by omega, by omega⟩
        rw [dif_pos hp, norm_mul]
        refine add_le_add ?_ (ihL fun q hq => hL q (List.mem_cons_of_mem p hq))
        calc ‖partialWord p.1 f y‖ * ‖partialWord p.2 g y‖
            ≤ (Cf ⟨p.1, hp.1⟩ * B₁ y) * (Cg ⟨p.2, hp.2⟩ * B₂ y) :=
              mul_le_mul (hCf ⟨p.1, hp.1⟩ y hy) (hCg ⟨p.2, hp.2⟩ y hy) (norm_nonneg _)
                (mul_nonneg (hCf0 _) (hB₁ y hy))
          _ = (Cf ⟨p.1, hp.1⟩ * Cg ⟨p.2, hp.2⟩) * (B₁ y * B₂ y) := by ring
    simpa only [List.map_map, Function.comp] using hle (leibnizTerms l) (leibnizTerms_lengths l)

private lemma nat_le_withTop {a b : ℕ} (h : a ≤ b) : (a : WithTop ℕ∞) ≤ (b : WithTop ℕ∞) := by
  exact_mod_cast h

private lemma partialWord_comp_bdd_aux {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {m : ℕ} {z : PlaneCoord → κ → ℝ} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
    (hzK : ∀ y ∈ U, z y ∈ K)
    (hz_bdd : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ‖partialWord u z y‖ ≤ M) :
    ∀ k : ℕ, k ≤ m → ∀ (l : List (Fin 2)), l.length ≤ k →
      ∀ (F : (κ → ℝ) → ℝ), ContDiffOn ℝ ∞ F Ω →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ‖partialWord l (F ∘ z) y‖ ≤ C := by
  intro k
  induction k with
  | zero =>
    intro _ l hl F hF
    cases l with
    | nil =>
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKΩ)
      exact ⟨max C 0, le_max_right _ _, fun y hy => (hC (z y) (hzK y hy)).trans (le_max_left _ _)⟩
    | cons _ _ => simp at hl
  | succ k ih =>
    intro hkm l hl F hF
    rcases l.eq_nil_or_concat with rfl | ⟨l', d, rfl⟩
    · exact ih (Nat.le_of_succ_le hkm) [] (Nat.zero_le _) F hF
    · have hl'_le : l'.length ≤ k := by simp at hl; omega
      have h1m : 1 ≤ m := by omega
      have hDF : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x) Ω := hF.fderiv_of_isOpen hΩ (by simp)
      have hFa : ∀ a : κ, ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x (Pi.single a 1)) Ω := fun a =>
        hDF.clm_apply contDiffOn_const
      have hz_coord_cd : ∀ a : κ, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => z y a) U := fun a =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz
      have h1eq : ∀ y ∈ U, partialWord [d] (F ∘ z) y =
          ∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * partialWord [d] (fun y' => z y' a) y := by
        intro y hy
        have hcomp := partialWord_comp_decomp_and_rem hU hΩ hF hz (fun y' hy' => hKΩ (hzK y' hy'))
          [d] (by simp) h1m
        rw [hcomp.1 y hy, remComp, add_zero]
        have hpi : partialWord [d] z y =
            ∑ a : κ, partialWord [d] (fun y' => z y' a) y • (Pi.single a (1 : ℝ) : κ → ℝ) := by
          ext b; rw [partialWord_pi_apply hU hz [d] h1m y hy b]; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hpi, clm_map_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [_root_.map_smul, smul_eq_mul, mul_comm]
      have hFa_cd : ∀ a : κ, ContDiffOn ℝ (l'.length : WithTop ℕ∞)
          (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) U := fun a =>
        ((hFa a).of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (hz.of_le (nat_le_withTop (by omega))) (fun y' hy' => hKΩ (hzK y' hy'))
      have hz1_cd : ∀ a : κ, ContDiffOn ℝ (l'.length : WithTop ℕ∞)
          (partialWord [d] (fun y'' => z y'' a)) U := fun a =>
        (partialWord_contDiffOn_nat hU (hz_coord_cd a) [d] h1m).of_le
          (nat_le_withTop (by simp; omega))
      have hterm_bdd : ∀ a : κ, ∃ Ca ≥ 0, ∀ y ∈ U,
          ‖partialWord l' (fun y' => fderiv ℝ F (z y') (Pi.single a 1) *
            partialWord [d] (fun y'' => z y'' a) y') y‖ ≤ Ca := by
        intro a
        obtain ⟨Ca, hCa0, hCa⟩ := partialWord_mul_bound hU (hFa_cd a) (hz1_cd a)
          (B₁ := fun _ => 1) (B₂ := fun _ => 1) (fun _ _ => zero_le_one)
          (fun p hp => by
            obtain ⟨C, hC0, hC⟩ := ih (Nat.le_of_succ_le hkm) p (hp.trans hl'_le) _ (hFa a)
            exact ⟨C, hC0, fun y hy => by simpa using hC y hy⟩)
          (fun q hq => by
            obtain ⟨M, hM0, hM⟩ := hz_bdd (q ++ [d]) (by simp) (by simp; omega)
            refine ⟨M, hM0, fun y hy => ?_⟩
            rw [mul_one, ← partialWord_append, ← partialWord_pi_apply hU hz (q ++ [d])
              (by simp; omega) y hy a]
            exact (norm_le_pi_norm _ a).trans (hM y hy)) l' le_rfl
        exact ⟨Ca, hCa0, fun y hy => by simpa using hCa y hy⟩
      choose Ca hCa0 hCa using hterm_bdd
      refine ⟨∑ a : κ, Ca a, Finset.sum_nonneg fun a _ => hCa0 a, fun y hy => ?_⟩
      rw [List.concat_eq_append, partialWord_append]
      have hev : partialWord [d] (F ∘ z) =ᶠ[𝓝 y]
          fun y' => ∑ a : κ, fderiv ℝ F (z y') (Pi.single a 1) *
            partialWord [d] (fun y'' => z y'' a) y' := by
        filter_upwards [hU.mem_nhds hy] with y' hy' using h1eq y' hy'
      rw [(partialWord_eventuallyEq hev l').eq_of_nhds,
        partialWord_finset_sum hU Finset.univ _ (fun a _ => (hFa_cd a).mul (hz1_cd a)) l' le_rfl y hy]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => hCa a y hy)

lemma partialWord_comp_bdd {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {m : ℕ} {z : PlaneCoord → κ → ℝ} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
    (hzK : ∀ y ∈ U, z y ∈ K)
    (hz_bdd : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ‖partialWord u z y‖ ≤ M)
    (l : List (Fin 2)) (hl : l.length ≤ m) (F : (κ → ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ‖partialWord l (F ∘ z) y‖ ≤ C :=
  partialWord_comp_bdd_aux hU hΩ hK hKΩ hz hzK hz_bdd m le_rfl l hl F hF

lemma partialWord_remComp_decay {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {Ω K : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {m : ℕ} {z : PlaneCoord → κ → ℝ} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
    (hzK : ∀ y ∈ U, z y ∈ K)
    {B : PlaneCoord → ℝ} (hB0 : ∀ y ∈ U, 0 ≤ B y) (hB1 : ∀ y ∈ U, B y ≤ 1)
    (hz_dec : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ‖partialWord u z y‖ ≤ M * B y) :
    ∀ (w₀ : List (Fin 2)), 1 ≤ w₀.length → w₀.length ≤ m →
      ∀ (l : List (Fin 2)), w₀.length + l.length ≤ m + 1 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ‖partialWord l (remComp F z w₀) y‖ ≤ C * (B y) ^ 2 := by
  have hz_bdd : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ m →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U, ‖partialWord u z y‖ ≤ M := fun u h1 hm => by
    obtain ⟨M, hM0, hM⟩ := hz_dec u h1 hm
    exact ⟨M, hM0, fun y hy => (hM y hy).trans (mul_le_of_le_one_right hM0 (hB1 y hy))⟩
  have hDF : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x) Ω := hF.fderiv_of_isOpen hΩ (by simp)
  have hD2F : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun x' => fderiv ℝ F x') x) Ω :=
    hDF.fderiv_of_isOpen hΩ (by simp)
  have hz_coord_cd : ∀ a : κ, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => z y a) U := fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz
  intro w₀
  induction w₀ with
  | nil => intro h1; exact absurd h1 (by simp)
  | cons d w' ih =>
    cases w' with
    | nil =>
      intro _ _ l hl
      refine ⟨0, le_rfl, fun y _ => ?_⟩
      have h0 : partialWord l (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
        clear ih hl; induction l with
        | nil => rfl
        | cons _ _ ihl => funext y'; simp [partialWord, ihl, fderiv_const]
      change ‖partialWord l (fun _ : PlaneCoord => (0 : ℝ)) y‖ ≤ 0 * (B y) ^ 2
      rw [h0]; simp
    | cons d' w =>
      intro _ hwm l hl
      have hwm' : (d' :: w).length ≤ m := Nat.le_of_succ_le hwm
      have hlen_l : l.length + (d' :: w).length ≤ m := by
        simp only [List.length_cons] at hl hwm ⊢; omega
      have h1m : 1 ≤ m := by simp only [List.length_cons] at hwm; omega
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih (by simp) hwm' (l ++ [d]) (by
        simp only [List.length_cons, List.length_append, List.length_nil] at hl ⊢; omega)
      have hrem_cd : ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord [d] (remComp F z (d' :: w))) U := by
        have hrc := (partialWord_comp_decomp_and_rem hU hΩ hF hz
          (fun y hy => hKΩ (hzK y hy)) (d' :: w) (by simp) hwm').2
        exact (hrc.fderiv_of_isOpen hU
          (by exact_mod_cast (show l.length + 1 ≤ m - (d' :: w).length + 1 by omega))).clm_apply
          contDiffOn_const
      let Fab : κ × κ → (κ → ℝ) → ℝ := fun ab x =>
        fderiv ℝ (fun x' => fderiv ℝ F x') x (Pi.single ab.1 1) (Pi.single ab.2 1)
      have hFab_sm : ∀ ab : κ × κ, ContDiffOn ℝ ∞ (Fab ab) Ω := fun ab =>
        (hD2F.clm_apply contDiffOn_const).clm_apply contDiffOn_const
      have hterm1_eq : ∀ y ∈ U,
          fderiv ℝ (fun x' => fderiv ℝ F x') (z y) (partialWord [d] z y) (partialWord (d' :: w) z y) =
          ∑ ab : κ × κ, (Fab ab (z y) * partialWord [d] (fun y' => z y' ab.1) y) *
            partialWord (d' :: w) (fun y' => z y' ab.2) y := by
        intro y hy
        have hpi1 : partialWord [d] z y =
            ∑ a : κ, partialWord [d] (fun y' => z y' a) y • (Pi.single a (1 : ℝ) : κ → ℝ) := by
          ext c; rw [partialWord_pi_apply hU hz [d] h1m y hy c]
          simp [Finset.sum_apply, Pi.single_apply]
        have hpi2 : partialWord (d' :: w) z y =
            ∑ b : κ, partialWord (d' :: w) (fun y' => z y' b) y • (Pi.single b (1 : ℝ) : κ → ℝ) := by
          ext c; rw [partialWord_pi_apply hU hz (d' :: w) hwm' y hy c]
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hpi1, clm_map_sum, ContinuousLinearMap.sum_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        rw [_root_.map_smul, ContinuousLinearMap.smul_apply, hpi2, clm_map_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [_root_.map_smul, smul_eq_mul, smul_eq_mul]; simp only [Fab]; ring
      have hA_cd : ∀ ab : κ × κ, ContDiffOn ℝ (l.length : WithTop ℕ∞) (fun y' => Fab ab (z y')) U :=
        fun ab => ((hFab_sm ab).of_le (WithTop.coe_le_coe.mpr le_top)).comp
          (hz.of_le (nat_le_withTop (by omega))) (fun y' hy' => hKΩ (hzK y' hy'))
      have hu_cd : ∀ a : κ, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord [d] (fun y'' => z y'' a)) U := fun a =>
        (partialWord_contDiffOn_nat hU (hz_coord_cd a) [d] h1m).of_le
          (nat_le_withTop (by simp only [List.length_cons, List.length_nil] at hlen_l ⊢; omega))
      have hv_cd : ∀ b : κ, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (partialWord (d' :: w) (fun y'' => z y'' b)) U := fun b =>
        (partialWord_contDiffOn_nat hU (hz_coord_cd b) (d' :: w) hwm').of_le
          (nat_le_withTop (by omega))
      have hterm1_cd : ∀ ab : κ × κ, ContDiffOn ℝ (l.length : WithTop ℕ∞)
          (fun y' => (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
            partialWord (d' :: w) (fun y'' => z y'' ab.2) y') U :=
        fun ab => ((hA_cd ab).mul (hu_cd ab.1)).mul (hv_cd ab.2)
      have hprod_dec : ∀ ab : κ × κ, ∃ Cab ≥ 0, ∀ y ∈ U,
          ‖partialWord l (fun y' => (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
            partialWord (d' :: w) (fun y'' => z y'' ab.2) y') y‖ ≤ Cab * (B y) ^ 2 := by
        intro ab
        obtain ⟨Cab, hCab0, hCab⟩ := partialWord_mul_bound hU ((hA_cd ab).mul (hu_cd ab.1))
          (hv_cd ab.2) hB0
          (fun p hp => by
            obtain ⟨M, hM0, hM⟩ := partialWord_mul_bound hU (hA_cd ab) (hu_cd ab.1)
              (B₁ := fun _ => 1) (B₂ := B) (fun _ _ => zero_le_one)
              (fun q hq => by
                obtain ⟨C, hC0, hC⟩ := partialWord_comp_bdd hU hΩ hK hKΩ hz hzK hz_bdd q
                  (by omega) (Fab ab) (hFab_sm ab)
                exact ⟨C, hC0, fun y hy => by simpa using hC y hy⟩)
              (fun q hq => by
                have hqm : (q ++ [d]).length ≤ m := by
                  simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega
                obtain ⟨M', hM'0, hM'⟩ := hz_dec (q ++ [d]) (by simp) hqm
                refine ⟨M', hM'0, fun y hy => ?_⟩
                rw [← partialWord_append, ← partialWord_pi_apply hU hz (q ++ [d]) hqm y hy ab.1]
                exact (norm_le_pi_norm _ ab.1).trans (hM' y hy)) p hp
            exact ⟨M, hM0, fun y hy => by simpa using hM y hy⟩)
          (fun q hq => by
            have hqm : (q ++ d' :: w).length ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen_l ⊢; omega
            have hq1 : 1 ≤ (q ++ d' :: w).length := by simp; omega
            obtain ⟨M', hM'0, hM'⟩ := hz_dec (q ++ d' :: w) hq1 hqm
            refine ⟨M', hM'0, fun y hy => ?_⟩
            rw [← partialWord_append, ← partialWord_pi_apply hU hz (q ++ d' :: w) hqm y hy ab.2]
            exact (norm_le_pi_norm _ ab.2).trans (hM' y hy)) l le_rfl
        exact ⟨Cab, hCab0, fun y hy => by simpa [sq] using hCab y hy⟩
      choose Cab hCab0 hCab using hprod_dec
      refine ⟨(∑ ab : κ × κ, Cab ab) + C₂, add_nonneg (Finset.sum_nonneg fun ab _ => hCab0 ab) hC₂0,
        fun y hy => ?_⟩
      have hev : remComp F z (d :: d' :: w) =ᶠ[𝓝 y]
          fun y' => (∑ ab : κ × κ, (Fab ab (z y') * partialWord [d] (fun y'' => z y'' ab.1) y') *
            partialWord (d' :: w) (fun y'' => z y'' ab.2) y') +
            partialWord [d] (remComp F z (d' :: w)) y' := by
        filter_upwards [hU.mem_nhds hy] with y' hy'
        change fderiv ℝ (fun x' => fderiv ℝ F x') (z y') (partialWord [d] z y')
            (partialWord (d' :: w) z y') + partialWord [d] (remComp F z (d' :: w)) y' = _
        rw [hterm1_eq y' hy']
      rw [(partialWord_eventuallyEq hev l).eq_of_nhds]
      have h2sum : ∀ (f₁ f₂ : PlaneCoord → ℝ),
          ContDiffOn ℝ (l.length : WithTop ℕ∞) f₁ U →
          ContDiffOn ℝ (l.length : WithTop ℕ∞) f₂ U →
          partialWord l (fun y' => f₁ y' + f₂ y') y = partialWord l f₁ y + partialWord l f₂ y := by
        intro f₁ f₂ hf₁ hf₂
        have := partialWord_finset_sum hU (Finset.univ : Finset Bool)
          (fun b => if b then f₁ else f₂) (fun b _ => by cases b <;> simpa using ‹_›) l le_rfl y hy
        simpa [Fintype.sum_bool] using this
      rw [h2sum _ _ (ContDiffOn.sum fun ab _ => hterm1_cd ab) hrem_cd,
        partialWord_finset_sum hU Finset.univ _ (fun ab _ => hterm1_cd ab) l le_rfl y hy,
        ← partialWord_append]
      calc ‖(∑ ab : κ × κ, partialWord l (fun y' => (Fab ab (z y') *
              partialWord [d] (fun y'' => z y'' ab.1) y') *
              partialWord (d' :: w) (fun y'' => z y'' ab.2) y') y) +
            partialWord (l ++ [d]) (remComp F z (d' :: w)) y‖
          ≤ (∑ ab : κ × κ, ‖partialWord l (fun y' => (Fab ab (z y') *
              partialWord [d] (fun y'' => z y'' ab.1) y') *
              partialWord (d' :: w) (fun y'' => z y'' ab.2) y') y‖) +
            ‖partialWord (l ++ [d]) (remComp F z (d' :: w)) y‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
        _ ≤ (∑ ab : κ × κ, Cab ab * (B y) ^ 2) + C₂ * (B y) ^ 2 :=
            add_le_add (Finset.sum_le_sum fun ab _ => hCab ab y hy) (hC₂ y hy)
        _ = ((∑ ab : κ × κ, Cab ab) + C₂) * (B y) ^ 2 := by rw [← Finset.sum_mul, add_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
