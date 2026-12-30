import ImplicitAtlas.Impl.Full.EQ.MFPLTriRel.Cells

/-!
Admissible vertex tuples of the collar triangulation, their cell maps, and the existence and
uniqueness of the open cell containing a point of the open prism.
-/

open Set
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFPLCollar

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFPLTriRel

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable (M : PLCellsData)

/-- Data of the core triangulation `U₀` and of the boundary triangulation `T`. -/
structure Setup (B : Set M.space) (U₀ T : Set (Par M.space)) : Prop where
  emb : Function.Injective M.emb
  finU : U₀.Finite
  finT : T.Finite
  niceU : ∀ p ∈ U₀, Nice M p
  niceT : ∀ p ∈ T, Nice M p
  closedU : Closed U₀
  closedT : Closed T
  subT : ∀ p ∈ T, range p.2 ⊆ B
  uniqU : ∀ x, ∃! p, p ∈ U₀ ∧ ∃ v : Δ p.1, (∀ j, 0 < v.val j) ∧ p.2 v = x
  uniqT : ∀ x ∈ B, ∃! p, p ∈ T ∧ ∃ v : Δ p.1, (∀ j, 0 < v.val j) ∧ p.2 v = x
  rel : ∀ q ∈ T, ∀ p ∈ U₀,
    (∃ v : Δ p.1, (∀ j, 0 < v.val j) ∧ p.2 v ∈ range q.2) →
    ∃ L : Euc (p.1 + 1) →ᵃ[ℝ] Euc (q.1 + 1), ∀ v, ∃ w, q.2 w = p.2 v ∧ w.val = L v.val

/-- The cone point over the face `S`. -/
def cpt {d : ℕ} (S : Finset (Fin (d + 1))) : Euc (d + 2) :=
  ins (1 / 2) (fun a => if a ∈ S then (S.card : ℝ)⁻¹ else 0)

variable (U₀ : Set (Par M.space))

def BotC (q : Par M.space) {n : ℕ} (V : Fin (n + 1) → Euc (q.1 + 2))
    (κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1)))) : Prop :=
  ∃ σ ∈ U₀, ∃ L : Euc (σ.1 + 1) →ᵃ[ℝ] Euc (q.1 + 1), ∃ g : Fin (n + 1) → Fin (σ.1 + 1),
    (∀ i j, i < j → κ i = none → κ j = none → g i < g j) ∧
    (∀ i, κ i = none → V i = ins 0 (L (vtx (g i)))) ∧
    ∀ v : Δ σ.1, (∀ a, v.val a ≠ 0 → ∃ i, κ i = none ∧ g i = a) →
      ∃ w : Δ q.1, q.2 w = σ.2 v ∧ w.val = L v.val

def TopC {d n : ℕ} (V : Fin (n + 1) → Euc (d + 2))
    (κ : Fin (n + 1) → Option (Finset (Fin (d + 1)))) : Prop :=
  ∃ g : Fin (n + 1) → Fin (d + 1), (∀ i j, i < j → κ i = none → κ j = none → g i < g j) ∧
    ∀ i, κ i = none → V i = ins 1 (vtx (g i))

structure Adm (q : Par M.space) {n : ℕ} (V : Fin (n + 1) → Euc (q.1 + 2))
    (κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1)))) : Prop where
  up : ∀ i j, i < j → ∀ S, κ i = some S → ∃ S', κ j = some S' ∧ S ⊂ S'
  cone : ∀ i S, κ i = some S → S.Nonempty ∧ V i = cpt S
  base : BotC M U₀ q V κ ∨ TopC V κ
  supp : ∀ i j S, κ i = none → κ j = some S → ∀ a ∉ S, V i a.succ = 0

def mix {n k : ℕ} (V : Fin (n + 1) → Euc k) : Euc (n + 1) →ₗ[ℝ] Euc k :=
  ∑ i, (LinearMap.proj i).smulRight (V i)

lemma mix_apply {n k : ℕ} (V : Fin (n + 1) → Euc k) (v : Euc (n + 1)) :
    mix V v = ∑ i, v i • V i := by
  simp [mix, LinearMap.sum_apply]

lemma mix_coord {n k : ℕ} (V : Fin (n + 1) → Euc k) (v : Euc (n + 1)) (a : Fin k) :
    mix V v a = ∑ i, v i * V i a := by
  simp [mix_apply, Finset.sum_apply]

lemma mix_vtx {n k : ℕ} (V : Fin (n + 1) → Euc k) (i : Fin (n + 1)) : mix V (vtx i) = V i := by
  rw [mix_apply, Finset.sum_eq_single i]
  · simp [vtx]
  · intro j _ hj
    simp [vtx, Pi.single_eq_of_ne hj]
  · simp

lemma mix_push {m n k : ℕ} (V : Fin (n + 1) → Euc k) (e : Fin (m + 1) → Fin (n + 1))
    (v : Euc (m + 1)) : mix V (push e v) = mix (V ∘ e) v := by
  rw [push, map_sum, mix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mix_vtx]; rfl

def cm (q : Par M.space) {n : ℕ} (V : Fin (n + 1) → Euc (q.1 + 2)) : Δ n → Euc (M.amb + 1) :=
  fun v => φ M q (mix V v.val)

variable {M U₀}
variable {B : Set M.space} {T : Set (Par M.space)}

lemma cpt_mem {d : ℕ} {S : Finset (Fin (d + 1))} (hS : S.Nonempty) : cpt S ∈ prism d := by
  refine ins_mem_prism ⟨fun a => ?_, ?_⟩ ⟨by norm_num, by norm_num⟩
  · dsimp only
    split
    · positivity
    · exact le_rfl
  · have h : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ h]

lemma cpt_succ {d : ℕ} (S : Finset (Fin (d + 1))) (a : Fin (d + 1)) :
    cpt S a.succ = if a ∈ S then (S.card : ℝ)⁻¹ else 0 := rfl

lemma cpt_zero {d : ℕ} (S : Finset (Fin (d + 1))) : cpt S 0 = 1 / 2 := rfl

lemma vert_mem {q : Par M.space} {n : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)} {κ}
    (h : Adm M U₀ q V κ) (i : Fin (n + 1)) : V i ∈ prism q.1 := by
  cases hi : κ i with
  | some S =>
    obtain ⟨hS, hV⟩ := h.cone i S hi
    rw [hV]; exact cpt_mem hS
  | none =>
    rcases h.base with ⟨σ, _, L, g, _, hV, hL⟩ | ⟨g, _, hV⟩
    · obtain ⟨w, _, hw⟩ := hL (vtxS (g i)) (fun a ha => by
        refine ⟨i, hi, ?_⟩
        by_contra hne
        exact ha (by simp [vtxS, vtx, Pi.single_eq_of_ne (Ne.symm hne)]))
      have hw' : w.val = L (vtx (g i)) := hw
      rw [hV i hi, ← hw']
      exact ins_mem_prism w.property ⟨le_rfl, zero_le_one⟩
    · rw [hV i hi]
      exact ins_mem_prism (vtx_mem _) ⟨zero_le_one, le_rfl⟩

lemma mix_mem {q : Par M.space} {n : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)} {κ}
    (h : Adm M U₀ q V κ) (v : Δ n) : mix V v.val ∈ prism q.1 := by
  rw [mix_apply]
  exact (convex_prism _).sum_mem (fun i _ => v.property.1 i) v.property.2
    (fun i _ => vert_mem h i)

/-- Coefficients of a vanishing affine combination of vertices vanish at cone points. -/
lemma adm_cone_zero {q : Par M.space} {n : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)} {κ}
    (h : Adm M U₀ q V κ) (c : Fin (n + 1) → ℝ) (h1 : ∑ i, c i • V i = 0) (h2 : ∑ i, c i = 0) :
    ∀ i, κ i ≠ none → c i = 0 := by
  by_contra hcon
  push_neg at hcon
  let Bad : Finset (Fin (n + 1)) := Finset.univ.filter fun i => κ i ≠ none ∧ c i ≠ 0
  have hBad : Bad.Nonempty := by
    obtain ⟨i, hi, hc⟩ := hcon
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hc⟩⟩
  let i := Bad.max' hBad
  have hiB : κ i ≠ none ∧ c i ≠ 0 := (Finset.mem_filter.mp (Bad.max'_mem hBad)).2
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp hiB.1
  have hafter : ∀ j, i < j → c j = 0 := by
    intro j hj
    obtain ⟨S', hS', _⟩ := h.up i j hj S hS
    by_contra hc
    have : j ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hS']; simp, hc⟩
    exact absurd (Bad.le_max' j this) (not_le.mpr hj)
  have hcoord : ∀ a, ∑ j, c j * V j a = 0 := by
    intro a
    have := congrFun h1 a
    simpa [Finset.sum_apply] using this
  by_cases hb : ∃ j, j < i ∧ κ j ≠ none
  · let Pr : Finset (Fin (n + 1)) := Finset.univ.filter fun j => j < i ∧ κ j ≠ none
    have hPr : Pr.Nonempty := by
      obtain ⟨j, hj⟩ := hb
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let i1 := Pr.max' hPr
    have hi1 : i1 < i ∧ κ i1 ≠ none := (Finset.mem_filter.mp (Pr.max'_mem hPr)).2
    obtain ⟨S1, hS1⟩ := Option.ne_none_iff_exists'.mp hi1.2
    obtain ⟨S', hS', hss⟩ := h.up i1 i hi1.1 S1 hS1
    rw [hS] at hS'; cases hS'
    obtain ⟨a, ha, ha1⟩ := Finset.exists_of_ssubset hss
    have hz : ∀ j, j ≠ i → c j * V j a.succ = 0 := by
      intro j hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · cases hk : κ j with
        | none => rw [h.supp j i1 S1 hk hS1 a ha1, mul_zero]
        | some Sj =>
          have hmem : j ∈ Pr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by rw [hk]; simp⟩
          have hle := Pr.le_max' j hmem
          have haj : a ∉ Sj := by
            rcases lt_or_eq_of_le hle with hl | he
            · obtain ⟨S2, hS2, hss2⟩ := h.up j i1 hl Sj hk
              rw [hS1] at hS2; cases hS2
              exact fun hm => ha1 (hss2.subset hm)
            · have : j = i1 := he
              rw [this, hS1] at hk; cases hk
              exact ha1
          rw [(h.cone j Sj hk).2, cpt_succ, if_neg haj, mul_zero]
      · rw [hafter j hgt, zero_mul]
    have hs := hcoord a.succ
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp), (h.cone i S hS).2, cpt_succ,
      if_pos ha] at hs
    rcases mul_eq_zero.mp hs with h0 | h0
    · exact hiB.2 h0
    · have : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h.cone i S hS).1.card_pos.ne'
      exact this (inv_eq_zero.mp h0)
  · push_neg at hb
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ j, κ j = none → V j 0 = t := by
      rcases h.base with ⟨σ, _, L, g, _, hV, _⟩ | ⟨g, _, hV⟩
      · exact ⟨0, fun j hj => by rw [hV j hj]; rfl⟩
      · exact ⟨1, fun j hj => by rw [hV j hj]; rfl⟩
    have hterm : ∀ j, c j * V j 0 = t * c j + (if j = i then c i * (1 / 2 - t) else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, (h.cone i S hS).2, cpt_zero]; ring
      · rw [if_neg hj, add_zero]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · rw [ht j (hb j hlt), mul_comm]
        · rw [hafter j hgt, zero_mul, mul_zero]
    have hs := hcoord 0
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, h2, mul_zero, zero_add,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
    rcases mul_eq_zero.mp hs with h0 | h0
    · exact hiB.2 h0
    · have htt : t = 0 ∨ t = 1 := by
        rcases h.base with ⟨σ, _, L, g, _, hV, _⟩ | ⟨g, _, hV⟩
        · by_cases hn : ∃ j, κ j = none
          · obtain ⟨j, hj⟩ := hn
            left; rw [← ht j hj, hV j hj]; rfl
          · exfalso
            have : ∀ j, c j = 0 ∨ j = i := by
              intro j
              by_cases hj : j = i
              · exact Or.inr hj
              rcases lt_or_gt_of_ne hj with hlt | hgt
              · exact absurd ⟨j, hb j hlt⟩ hn
              · exact Or.inl (hafter j hgt)
            apply hiB.2
            rw [← h2, Finset.sum_eq_single i (fun j _ hj => (this j).resolve_right hj) (by simp)]
        · by_cases hn : ∃ j, κ j = none
          · obtain ⟨j, hj⟩ := hn
            right; rw [← ht j hj, hV j hj]; rfl
          · exfalso
            have : ∀ j, c j = 0 ∨ j = i := by
              intro j
              by_cases hj : j = i
              · exact Or.inr hj
              rcases lt_or_gt_of_ne hj with hlt | hgt
              · exact absurd ⟨j, hb j hlt⟩ hn
              · exact Or.inl (hafter j hgt)
            apply hiB.2
            rw [← h2, Finset.sum_eq_single i (fun j _ hj => (this j).resolve_right hj) (by simp)]
      rcases htt with rfl | rfl <;> norm_num at h0

lemma adm_indep (hS : Setup M B U₀ T) {q : Par M.space} (hq : q ∈ T) {n : ℕ}
    {V : Fin (n + 1) → Euc (q.1 + 2)} {κ} (h : Adm M U₀ q V κ) (c : Fin (n + 1) → ℝ)
    (h1 : ∑ i, c i • V i = 0) (h2 : ∑ i, c i = 0) : c = 0 := by
  have hc := adm_cone_zero h c h1 h2
  funext i
  by_cases hi : κ i = none
  swap
  · exact hc i hi
  rcases h.base with ⟨σ, hσ, L, g, hg, hV, hL⟩ | ⟨g, hg, hV⟩
  · have hginj : ∀ i j, κ i = none → κ j = none → g i = g j → i = j := by
      intro i j hi hj e
      rcases lt_trichotomy i j with hl | he | hl
      · exact absurd e (hg i j hl hi hj).ne
      · exact he
      · exact absurd e (hg j i hl hj hi).ne'
    let cp : Fin (n + 1) → ℝ := fun j => max (c j) 0
    let cn : Fin (n + 1) → ℝ := fun j => max (-c j) 0
    have hcpn : ∀ j, c j = cp j - cn j := by
      intro j
      rcases le_total 0 (c j) with h0 | h0
      · simp [cp, cn, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
      · simp [cp, cn, max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
    let s := ∑ j, cp j
    have hsn : ∑ j, cn j = s := by
      have : ∑ j, c j = ∑ j, cp j - ∑ j, cn j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => hcpn j
      rw [h2] at this
      show _ = ∑ j, cp j
      linarith
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => le_max_right _ _
    rcases hs0.eq_or_lt with hs | hs
    · have z1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => le_max_right (c j) 0)).mp hs.symm i (Finset.mem_univ _)
      have z2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => le_max_right (-c j) 0)).mp (hsn.trans hs.symm) i (Finset.mem_univ _)
      rw [hcpn i]; show cp i - cn i = 0
      simp only [cp, cn, z1, z2, sub_zero]
    exfalso
    have hcp0 : ∀ j, κ j ≠ none → cp j = 0 := fun j hj => by simp [cp, hc j hj]
    have hcn0 : ∀ j, κ j ≠ none → cn j = 0 := fun j hj => by simp [cn, hc j hj]
    have hmk : ∀ (w : Fin (n + 1) → ℝ), (∀ j, 0 ≤ w j) → ∑ j, w j = s →
        (∑ j, (w j / s) • vtx (g j)) ∈ stdSimplex ℝ (Fin (σ.1 + 1)) := by
      intro w hw hws
      refine (convex_stdSimplex ℝ _).sum_mem (fun j _ => div_nonneg (hw j) hs.le) ?_
        (fun j _ => vtx_mem _)
      rw [← Finset.sum_div, hws, div_self hs.ne']
    let a : Δ σ.1 := ⟨_, hmk cp (fun j => le_max_right _ _) rfl⟩
    let b : Δ σ.1 := ⟨_, hmk cn (fun j => le_max_right _ _) hsn⟩
    have hsupp : ∀ (w : Fin (n + 1) → ℝ), (∀ j, κ j ≠ none → w j = 0) → ∀ x,
        (∑ j, (w j / s) • vtx (g j)) x ≠ 0 → ∃ i, κ i = none ∧ g i = x := by
      intro w hw x hx
      by_contra hcon
      push_neg at hcon
      apply hx
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : κ j = none
      · simp [vtx, Pi.single_eq_of_ne (Ne.symm (hcon j hj))]
      · simp [hw j hj]
    obtain ⟨wa, hwa, ea⟩ := hL a (hsupp cp hcp0)
    obtain ⟨wb, hwb, eb⟩ := hL b (hsupp cn hcn0)
    have hLsum : ∀ (w : Fin (n + 1) → ℝ), (∀ j, 0 ≤ w j) → ∑ j, w j = s →
        L (∑ j, (w j / s) • vtx (g j)) = ∑ j, (w j / s) • L (vtx (g j)) := by
      intro w _ hws
      have h1' : ∑ j, w j / s = 1 := by rw [← Finset.sum_div, hws, div_self hs.ne']
      have hdec : ∀ x : Euc (σ.1 + 1), L x = L.linear x + L 0 := fun x => by
        simpa [vadd_eq_add] using L.map_vadd 0 x
      rw [hdec, map_sum]
      have : ∀ j, (w j / s) • L (vtx (g j)) =
          L.linear ((w j / s) • vtx (g j)) + (w j / s) • L 0 := by
        intro j
        rw [hdec (vtx (g j)), smul_add, map_smul]
      simp only [this, Finset.sum_add_distrib, ← Finset.sum_smul, h1', one_smul]
    have hzero : ∑ j, c j • L (vtx (g j)) = 0 := by
      have e1 : ∀ j, c j • V j = c j • ins 0 (L (vtx (g j))) := by
        intro j
        by_cases hj : κ j = none
        · rw [hV j hj]
        · rw [hc j hj, zero_smul, zero_smul]
      funext x
      have := congrFun h1 x.succ
      simp only [e1] at this
      simpa [Finset.sum_apply, ins] using this
    have eab : L a.val = L b.val := by
      show L (∑ j, (cp j / s) • vtx (g j)) = L (∑ j, (cn j / s) • vtx (g j))
      rw [hLsum cp (fun j => le_max_right _ _) rfl, hLsum cn (fun j => le_max_right _ _) hsn]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have : ∀ j, (cp j / s) • L (vtx (g j)) - (cn j / s) • L (vtx (g j)) =
          s⁻¹ • (c j • L (vtx (g j))) := by
        intro j
        rw [← sub_smul, smul_smul]
        congr 1
        rw [hcpn j]; ring
      simp only [this, ← Finset.smul_sum, hzero, smul_zero]
    have hw : wa = wb := Subtype.ext (by rw [ea, eb, eab])
    have hab : a = b := (hS.niceU σ hσ).inj (by rw [← hwa, ← hwb, hw])
    have hsum0 : ∑ j, c j • vtx (g j) = (0 : Euc (σ.1 + 1)) := by
      have hv : (∑ j, (cp j / s) • vtx (g j) : Euc (σ.1 + 1)) = ∑ j, (cn j / s) • vtx (g j) :=
        congrArg Subtype.val hab
      have : ∀ j, c j • (vtx (g j) : Euc (σ.1 + 1)) =
          s • ((cp j / s) • vtx (g j) - (cn j / s) • vtx (g j)) := by
        intro j
        rw [← sub_smul, smul_smul]
        congr 1
        rw [hcpn j]; field_simp
      simp only [this, ← Finset.smul_sum, Finset.sum_sub_distrib, hv, sub_self, smul_zero]
    have := congrFun hsum0 (g i)
    rw [Finset.sum_apply, Finset.sum_eq_single i] at this
    · simp [vtx] at this
      have z : cp i = 0 ∧ cn i = 0 := by simp [cp, cn, this]
      -- every coefficient vanishes, contradicting `0 < s`
      have hall : ∀ j, c j = 0 := by
        intro j
        by_cases hj : κ j = none
        swap
        · exact hc j hj
        have t := congrFun hsum0 (g j)
        rw [Finset.sum_apply, Finset.sum_eq_single j] at t
        · simpa [vtx] using t
        · intro k _ hk
          by_cases hk' : κ k = none
          · have : g j ≠ g k := fun e => hk (hginj k j hk' hj e.symm)
            simp [vtx, Pi.single_eq_of_ne this]
          · simp [hc k hk']
        · simp
      have : s = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [cp, hall j]
      exact hs.ne' this
    · intro k _ hk
      by_cases hk' : κ k = none
      · have : g i ≠ g k := fun e => hk (hginj k i hk' hi e.symm)
        simp [vtx, Pi.single_eq_of_ne this]
      · simp [hc k hk']
    · simp
  · have e1 := congrFun h1 (g i).succ
    rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single i] at e1
    · rw [Pi.smul_apply, hV i hi] at e1
      simpa [ins, vtx] using e1
    · intro k _ hk
      by_cases hk' : κ k = none
      · have : g i ≠ g k := by
          intro e
          rcases lt_or_gt_of_ne hk with hl | hl
          · exact (hg k i hl hk' hi).ne e.symm
          · exact (hg i k hl hi hk').ne e
        rw [Pi.smul_apply, hV k hk']
        simp [ins, vtx, Pi.single_eq_of_ne this]
      · simp [hc k hk']
    · simp

/-- An affine left inverse of the vertex map on the simplex. -/
lemma adm_retract (hS : Setup M B U₀ T) {q : Par M.space} (hq : q ∈ T) {n : ℕ}
    {V : Fin (n + 1) → Euc (q.1 + 2)} {κ} (h : Adm M U₀ q V κ) :
    ∃ R : Euc (q.1 + 2) →ᵃ[ℝ] Euc (n + 1), ∀ v : Δ n, R (mix V v.val) = v.val := by
  let one : Euc (n + 1) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hone : ∀ v, one v = ∑ i, v i := fun v => by simp [one, LinearMap.sum_apply]
  let F : Euc (n + 1) →ₗ[ℝ] Euc (q.1 + 2) × ℝ := (mix V).prod one
  have hF : LinearMap.ker F = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h1 : mix V c = 0 := congrArg Prod.fst hc
    have h2 : one c = 0 := congrArg Prod.snd hc
    rw [mix_apply] at h1
    rw [hone] at h2
    exact adm_indep hS hq h c h1 h2
  obtain ⟨G, hG⟩ := F.exists_leftInverse_of_injective hF
  refine ⟨(G.comp (LinearMap.inl ℝ _ _)).toAffineMap + AffineMap.const ℝ _ (G (0, 1)),
    fun v => ?_⟩
  show G (mix V v.val, 0) + G (0, 1) = v.val
  rw [← map_add]
  have : ((mix V v.val, 0) + (0, 1) : Euc (q.1 + 2) × ℝ) = F v.val := by
    have h1 : one v.val = 1 := by rw [hone]; exact v.property.2
    refine Prod.ext ?_ ?_
    · simp [F]
    · simp [F, h1]
  rw [this]
  exact LinearMap.congr_fun hG v.val

lemma adm_injective (hS : Setup M B U₀ T) {q : Par M.space} (hq : q ∈ T) {n : ℕ}
    {V : Fin (n + 1) → Euc (q.1 + 2)} {κ} (h : Adm M U₀ q V κ) : Function.Injective V := by
  intro i j e
  obtain ⟨R, hR⟩ := adm_retract hS hq h
  have h1 := hR (vtxS i)
  have h2 := hR (vtxS j)
  change R (mix V (vtx i)) = vtx i at h1
  change R (mix V (vtx j)) = vtx j at h2
  rw [mix_vtx] at h1 h2
  rw [e] at h1
  have := congrFun (h1.symm.trans h2) i
  by_contra hne
  simp [vtx, Pi.single_eq_of_ne hne] at this

/-! ### Faces -/

lemma adm_comp {q : Par M.space} {n m : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)} {κ}
    (h : Adm M U₀ q V κ) (e : Fin (m + 1) → Fin (n + 1)) (he : StrictMono e) :
    Adm M U₀ q (V ∘ e) (κ ∘ e) := by
  refine ⟨fun i j hij S hS => h.up _ _ (he hij) S hS, fun i S hS => h.cone _ S hS, ?_,
    fun i j S hi hj a ha => h.supp _ _ S hi hj a ha⟩
  rcases h.base with ⟨σ, hσ, L, g, hg, hV, hL⟩ | ⟨g, hg, hV⟩
  · refine Or.inl ⟨σ, hσ, L, g ∘ e, fun i j hij hi hj => hg _ _ (he hij) hi hj,
      fun i hi => hV _ hi, fun v hv => hL v fun a ha => ?_⟩
    obtain ⟨i, hi, hgi⟩ := hv a ha
    exact ⟨e i, hi, hgi⟩
  · exact Or.inr ⟨g ∘ e, fun i j hij hi hj => hg _ _ (he hij) hi hj, fun i hi => hV _ hi⟩

/-- A tuple without cone points is a core cell at height `0` or a boundary face at height `1`. -/
lemma base_cell (hS : Setup M B U₀ T) {q : Par M.space} (hq : q ∈ T) {n : ℕ}
    {V : Fin (n + 1) → Euc (q.1 + 2)} {κ} (h : Adm M U₀ q V κ) (hk : ∀ i, κ i = none) :
    (∃ τ : Δ n → M.space, (⟨n, τ⟩ : Par M.space) ∈ U₀ ∧
        (∀ v, cm M q V v = ins 0 (M.emb (τ v))) ∧ ∀ v : Δ n, mix V v.val 0 = 0) ∨
    (∃ τ : Δ n → M.space, (⟨n, τ⟩ : Par M.space) ∈ T ∧
        (∀ v, cm M q V v = ins 1 (M.emb (τ v))) ∧ ∀ v : Δ n, mix V v.val 0 = 1) := by
  rcases h.base with ⟨σ, hσ, L, g, hg, hV, hL⟩ | ⟨g, hg, hV⟩
  · have hgm : StrictMono g := fun i j hij => hg i j hij (hk i) (hk j)
    refine Or.inl ⟨fun v => σ.2 (pushS g v), face_mem hS.closedU σ hσ g hgm, ?_⟩
    have key : ∀ v : Δ n, ∃ w : Δ q.1, q.2 w = σ.2 (pushS g v) ∧ mix V v.val = ins 0 w.val := by
      intro v
      obtain ⟨w, hw, ew⟩ := hL (pushS g v) (fun a ha => by
        by_contra hcon
        push_neg at hcon
        exact ha (push_apply_notMem g _ a fun i => hcon i (hk i)))
      refine ⟨w, hw, ?_⟩
      have hdec : ∀ x : Euc (σ.1 + 1), L x = L.linear x + L 0 := fun x => by
        simpa [vadd_eq_add] using L.map_vadd 0 x
      have hsum : L (push g v.val) = ∑ i, v.val i • L (vtx (g i)) := by
        rw [hdec, push, map_sum]
        have : ∀ i, v.val i • L (vtx (g i)) = L.linear (v.val i • vtx (g i)) + v.val i • L 0 := by
          intro i
          rw [hdec (vtx (g i)), smul_add, map_smul]
        have h1 : ∑ i, v.val i = 1 := v.property.2
        simp only [this, Finset.sum_add_distrib, ← Finset.sum_smul, h1, one_smul]
      have ew' : w.val = L (push g v.val) := ew
      rw [ew', hsum, mix_apply]
      funext x
      refine Fin.cases ?_ (fun y => ?_) x
      · simp only [Finset.sum_apply, Pi.smul_apply, ins_zero_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [hV i (hk i)]; simp [ins]
      · simp only [Finset.sum_apply, Pi.smul_apply, ins, Fin.cons_succ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hV i (hk i)]; rfl
    refine ⟨fun v => ?_, fun v => ?_⟩
    · obtain ⟨w, hw, e⟩ := key v
      show φ M q (mix V v.val) = _
      rw [e, φ_ins, hw]
    · obtain ⟨w, _, e⟩ := key v
      rw [e]; rfl
  · have hgm : StrictMono g := fun i j hij => hg i j hij (hk i) (hk j)
    refine Or.inr ⟨fun v => q.2 (pushS g v), face_mem hS.closedT q hq g hgm, ?_⟩
    have key : ∀ v : Δ n, mix V v.val = ins 1 (pushS g v).val := by
      intro v
      rw [mix_apply]
      funext x
      refine Fin.cases ?_ (fun y => ?_) x
      · simp only [Finset.sum_apply, Pi.smul_apply, ins_zero_apply]
        have : ∀ i, v.val i • V i 0 = v.val i := fun i => by
          rw [hV i (hk i)]; simp [ins]
        simp only [this]
        exact v.property.2
      · simp only [Finset.sum_apply, Pi.smul_apply, ins, Fin.cons_succ, pushS, push]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hV i (hk i)]; rfl
    refine ⟨fun v => ?_, fun v => ?_⟩
    · show φ M q (mix V v.val) = _
      rw [key, φ_ins]
    · rw [key]; rfl

/-! ### The gauge from the centre of the prism -/

def gauge {d : ℕ} (z : Euc (d + 2)) : ℝ :=
  max |2 * z 0 - 1|
    (Finset.univ.sup' Finset.univ_nonempty fun a : Fin (d + 1) => 1 - ((d : ℝ) + 1) * z a.succ)

lemma gauge_le {d : ℕ} {z : Euc (d + 2)} {r : ℝ} (h0 : |2 * z 0 - 1| ≤ r)
    (h1 : ∀ a : Fin (d + 1), 1 - ((d : ℝ) + 1) * z a.succ ≤ r) : gauge z ≤ r :=
  max_le h0 (Finset.sup'_le _ _ fun a _ => h1 a)

lemma le_gauge_t {d : ℕ} (z : Euc (d + 2)) : |2 * z 0 - 1| ≤ gauge z := le_max_left _ _

lemma le_gauge_a {d : ℕ} (z : Euc (d + 2)) (a : Fin (d + 1)) :
    1 - ((d : ℝ) + 1) * z a.succ ≤ gauge z :=
  le_trans (Finset.le_sup' (fun a : Fin (d + 1) => 1 - ((d : ℝ) + 1) * z a.succ)
    (Finset.mem_univ a)) (le_max_right _ _)

lemma gauge_prism_le {d : ℕ} {z : Euc (d + 2)} (h : z ∈ prism d) : gauge z ≤ 1 := by
  refine gauge_le ?_ fun a => ?_
  · rw [abs_le]; constructor <;> linarith [h.2.1, h.2.2]
  · have : 0 ≤ z a.succ := h.1.1 a
    have : 0 ≤ ((d : ℝ) + 1) * z a.succ := by positivity
    linarith

/-- The top cone point over the whole boundary simplex. -/
abbrev centre (d : ℕ) : Euc (d + 2) := cpt (Finset.univ : Finset (Fin (d + 1)))

lemma centre_succ {d : ℕ} (a : Fin (d + 1)) : centre d a.succ = ((d : ℝ) + 1)⁻¹ := by
  simp [centre, cpt_succ]

lemma gauge_mix {d : ℕ} (z z' : Euc (d + 2)) (β : ℝ) (hβ : β ≤ 1)
    (h : z = (1 - β) • z' + β • centre d) : gauge z = (1 - β) * gauge z' := by
  have hb : 0 ≤ 1 - β := by linarith
  have h0 : 2 * z 0 - 1 = (1 - β) * (2 * z' 0 - 1) := by
    rw [h]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre, cpt_zero]; ring
  have ha : ∀ a : Fin (d + 1), 1 - ((d : ℝ) + 1) * z a.succ =
      (1 - β) * (1 - ((d : ℝ) + 1) * z' a.succ) := by
    intro a
    have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
    rw [h]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre_succ]
    field_simp
    ring
  unfold gauge
  rw [h0, abs_mul, abs_of_nonneg hb, mul_max_of_nonneg _ _ hb]
  congr 1
  simp only [ha]
  exact (Finset.comp_sup'_eq_sup'_comp _ (fun x => (1 - β) * x)
    (fun x y => mul_max_of_nonneg x y hb)).symm

/-! ### Structure of a tuple with top cone point the centre -/

lemma adm_split {q : Par M.space} {m : ℕ} {V : Fin (m + 2) → Euc (q.1 + 2)} {κ}
    (h : Adm M U₀ q V κ) (hlast : κ (Fin.last (m + 1)) = some Finset.univ)
    (v : Δ (m + 1)) (hv : ∀ j, 0 < v.val j) :
    ∃ v' : Δ m, (∀ j, 0 < v'.val j) ∧
      mix V v.val = (1 - v.val (Fin.last (m + 1))) • mix (V ∘ Fin.castSucc) v'.val +
        v.val (Fin.last (m + 1)) • centre q.1 ∧
      v.val (Fin.last (m + 1)) < 1 := by
  set β := v.val (Fin.last (m + 1)) with hβ
  have hsum : ∑ i : Fin (m + 1), v.val (Fin.castSucc i) = 1 - β := by
    have := v.property.2
    rw [Fin.sum_univ_castSucc] at this
    linarith
  have hb : 0 < 1 - β := by
    rw [← hsum]
    exact Finset.sum_pos (fun i _ => hv _) Finset.univ_nonempty
  have hmem : (fun i => v.val (Fin.castSucc i) / (1 - β)) ∈ stdSimplex ℝ (Fin (m + 1)) :=
    ⟨fun i => (div_pos (hv _) hb).le, by rw [← Finset.sum_div, hsum, div_self hb.ne']⟩
  refine ⟨⟨_, hmem⟩, fun j => div_pos (hv _) hb, ?_, by linarith⟩
  rw [mix_apply, mix_apply, Fin.sum_univ_castSucc, (h.cone _ _ hlast).2, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show v.val (Fin.castSucc i) • V (Fin.castSucc i) =
    (1 - β) • ((v.val (Fin.castSucc i) / (1 - β)) • V (Fin.castSucc i))
  rw [smul_smul, mul_div_cancel₀ _ hb.ne']

/-- The face opposite to the centre lies on the boundary of the prism. -/
lemma gauge_face {q : Par M.space} {m : ℕ} {V : Fin (m + 2) → Euc (q.1 + 2)} {κ}
    (h : Adm M U₀ q V κ) (hlast : κ (Fin.last (m + 1)) = some Finset.univ) (v' : Δ m) :
    gauge (mix (V ∘ Fin.castSucc) v'.val) = 1 := by
  have h' := adm_comp h Fin.castSucc (Fin.strictMono_castSucc)
  have hmem := mix_mem h' v'
  refine le_antisymm (gauge_prism_le hmem) ?_
  cases hk : κ (Fin.castSucc (Fin.last m)) with
  | some S =>
    obtain ⟨S', hS', hss⟩ := h.up _ _ (Fin.castSucc_lt_last (Fin.last m)) S hk
    rw [hlast] at hS'; cases hS'
    obtain ⟨a, _, ha⟩ := Finset.exists_of_ssubset hss
    have hz : mix (V ∘ Fin.castSucc) v'.val a.succ = 0 := by
      rw [mix_coord]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (V ∘ Fin.castSucc) i a.succ = 0 := by
        cases hi : κ (Fin.castSucc i) with
        | none => exact h.supp _ _ S hi hk a ha
        | some Si =>
          have hsub : Si ⊆ S := by
            rcases lt_or_eq_of_le (Fin.le_last i) with hl | he
            · obtain ⟨S2, hS2, hss2⟩ := h.up _ _ (Fin.strictMono_castSucc hl) Si hi
              rw [hk] at hS2; cases hS2
              exact hss2.subset
            · rw [he, hk] at hi; cases hi; exact subset_rfl
          show V (Fin.castSucc i) a.succ = 0
          rw [(h.cone _ _ hi).2, cpt_succ, if_neg fun hm => ha (hsub hm)]
      rw [this, mul_zero]
    have := le_gauge_a (mix (V ∘ Fin.castSucc) v'.val) a
    rwa [hz, mul_zero, sub_zero] at this
  | none =>
    have hall : ∀ i : Fin (m + 1), κ (Fin.castSucc i) = none := by
      intro i
      rcases lt_or_eq_of_le (Fin.le_last i) with hl | he
      · by_contra hne
        obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨S', hS', _⟩ := h.up _ _ (Fin.strictMono_castSucc hl) S hS
        rw [hk] at hS'; cases hS'
      · rw [he]; exact hk
    obtain ⟨t, ht, htt⟩ : ∃ t : ℝ, mix (V ∘ Fin.castSucc) v'.val 0 = t ∧ (t = 0 ∨ t = 1) := by
      have hsum : ∑ i, v'.val i = 1 := v'.property.2
      rcases h'.base with ⟨σ, _, L, g, _, hV, _⟩ | ⟨g, _, hV⟩
      · refine ⟨0, ?_, Or.inl rfl⟩
        rw [mix_coord]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hV i (hall i)]; simp [ins]
      · refine ⟨1, ?_, Or.inr rfl⟩
        rw [mix_coord, ← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hV i (hall i)]; simp [ins]
    have := le_gauge_t (mix (V ∘ Fin.castSucc) v'.val)
    rw [ht] at this
    rcases htt with rfl | rfl <;> norm_num at this <;> exact this

lemma cone_time {q : Par M.space} {n : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)} {κ}
    (h : Adm M U₀ q V κ) (hc : κ (Fin.last n) ≠ none) (v : Δ n) (hv : ∀ j, 0 < v.val j) :
    0 < mix V v.val 0 ∧ mix V v.val 0 < 1 := by
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp hc
  have hlast : V (Fin.last n) 0 = 1 / 2 := by rw [(h.cone _ _ hS).2, cpt_zero]
  have h01 : ∀ i, 0 ≤ V i 0 ∧ V i 0 ≤ 1 := fun i => (vert_mem h i).2
  have hsum : ∑ i, v.val i = 1 := v.property.2
  rw [mix_coord]
  constructor
  · refine Finset.sum_pos' (fun i _ => mul_nonneg (hv i).le (h01 i).1)
      ⟨Fin.last n, Finset.mem_univ _, ?_⟩
    rw [hlast]; exact mul_pos (hv _) (by norm_num)
  · rw [← hsum]
    refine Finset.sum_lt_sum (fun i _ => mul_le_of_le_one_right (hv i).le (h01 i).2)
      ⟨Fin.last n, Finset.mem_univ _, ?_⟩
    rw [hlast]
    nlinarith [hv (Fin.last n)]

end ImplicitAtlas.Full.EQ.MFPLTriRel

end
