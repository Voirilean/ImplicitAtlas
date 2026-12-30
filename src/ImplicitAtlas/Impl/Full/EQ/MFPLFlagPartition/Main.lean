import ImplicitAtlas.Specs.Full.EQ.MFPLTriCoreFlags

/-! The open simplices spanned by flags of sign-profile centres partition a compact
sign-saturated set (Pardon §8.7, interior subdivision), given the ray-exit property and the
geometry of flags. -/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFPLFlagPartition

open Set
open scoped Classical
open ImplicitAtlas.Full.EQ.MFPLTriCore

variable {b : ℕ} {H : Tests b} {P C : Set (Euc b)}

/-- Prepend a centre to a flag. -/
def consFlag (c : Euc b) (q : Flag b) : Flag b := ⟨q.1 + 1, Fin.cons c q.2⟩

/-- `x` is a strictly positive combination of the vertices of the flag `p`. -/
def InOpen (H : Tests b) (C : Set (Euc b)) (x : Euc b) (p : Flag b) : Prop :=
  p ∈ flags H C ∧ ∃ v : Simplex p.1, (∀ j, 0 < v.val j) ∧ point p v = x

/-- A point of the standard simplex from its barycentric coordinates. -/
def mkSimplex (n : ℕ) (w : Fin (n + 1) → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    Simplex n :=
  ⟨w, ⟨h0, h1⟩⟩

theorem point_zero (f : Fin 1 → Euc b) (v : Simplex 0) : point ⟨0, f⟩ v = f 0 := by
  have h : v.val 0 = 1 := by
    have h' : ∑ i : Fin 1, v.val i = 1 := v.2.2
    simpa using h'
  show ∑ i : Fin 1, v.val i • f i = f 0
  simp [h]

theorem inOpen_cons {c y : Euc b} {q : Flag b} {t : ℝ} (hc : c ∈ C) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : InOpen H C y q) (hlt : profile H c < profile H (q.2 0)) :
    InOpen H C ((1 - t) • c + t • y) (consFlag c q) := by
  obtain ⟨n, f⟩ := q
  obtain ⟨⟨hmem, hmono⟩, w, hw, hpt⟩ := hq
  have hpos : ∀ i : Fin (n + 2),
      0 < (Fin.cons (1 - t) (fun j => t * w.val j) : Fin (n + 2) → ℝ) i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]; linarith [ht.2]
    · intro j; simp only [Fin.cons_succ]; exact mul_pos ht.1 (hw j)
  have hsum : ∑ i, (Fin.cons (1 - t) (fun j => t * w.val j) : Fin (n + 2) → ℝ) i = 1 := by
    have hw1 : ∑ j : Fin (n + 1), w.val j = 1 := w.2.2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, hw1]
    ring
  refine ⟨⟨?_, ?_⟩, mkSimplex (n + 1) _ (fun i => (hpos i).le) hsum, hpos, ?_⟩
  · show ∀ i : Fin (n + 2), (Fin.cons c f : Fin (n + 2) → Euc b) i ∈ C
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa only [Fin.cons_zero] using hc
    · intro j; simpa only [Fin.cons_succ] using hmem j
  · show StrictMono fun i : Fin (n + 2) => profile H ((Fin.cons c f : Fin (n + 2) → Euc b) i)
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    refine Fin.cases ?_ ?_ i
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using hlt
    · intro j
      simp only [← Fin.succ_castSucc, Fin.cons_succ]
      exact hmono (Fin.castSucc_lt_succ j)
  · show ∑ i : Fin (n + 2), (Fin.cons (1 - t) (fun j => t * w.val j) : Fin (n + 2) → ℝ) i •
        (Fin.cons c f : Fin (n + 2) → Euc b) i = (1 - t) • c + t • y
    have hy : ∑ j : Fin (n + 1), w.val j • f j = y := hpt
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hy, Finset.smul_sum]
    simp only [mul_smul]

theorem inOpen_uncons (hGeom : FlagGeometry) (hR : Respects H P) (hCfin : C.Finite) (hCP : C ⊆ P)
    {x : Euc b} {n : ℕ} {f : Fin (n + 2) → Euc b} (h : InOpen H C x ⟨n + 1, f⟩) :
    ∃ (t : ℝ) (y : Euc b), t ∈ Ioo (0 : ℝ) 1 ∧ y ∈ P ∧ profile H (f 0) < profile H y ∧
      x = (1 - t) • f 0 + t • y ∧ InOpen H C y ⟨n, Fin.tail f⟩ := by
  obtain ⟨⟨hmem, hmono⟩, v, hv, hpt⟩ := h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ∑ j : Fin (n + 1), v.val j.succ := ⟨_, rfl⟩
  have hsum : v.val 0 + t = 1 := by
    have hv1 : ∑ i : Fin (n + 2), v.val i = 1 := v.2.2
    rwa [Fin.sum_univ_succ, ← ht] at hv1
  have htpos : 0 < t := ht ▸ Finset.sum_pos (fun j _ => hv j.succ) Finset.univ_nonempty
  have ht1 : t < 1 := by
    have h0 : 0 < v.val 0 := hv 0
    linarith
  have hwpos : ∀ j : Fin (n + 1), 0 < v.val j.succ / t := fun j => div_pos (hv j.succ) htpos
  have hwsum : ∑ j : Fin (n + 1), v.val j.succ / t = 1 := by
    rw [← Finset.sum_div, ← ht]; exact div_self htpos.ne'
  obtain ⟨w, hw⟩ : ∃ w : Simplex n, w = mkSimplex n _ (fun j => (hwpos j).le) hwsum := ⟨_, rfl⟩
  have hwval : ∀ j, w.val j = v.val j.succ / t := fun j => by rw [hw]; rfl
  have hwpos' : ∀ j, 0 < w.val j := fun j => (hwval j).symm ▸ hwpos j
  have hq : (⟨n, Fin.tail f⟩ : Flag b) ∈ flags H C :=
    ⟨fun i => hmem i.succ, fun i j hij => hmono (Fin.succ_lt_succ_iff.2 hij)⟩
  have hyprof : profile H (point ⟨n, Fin.tail f⟩ w) = profile H (f (Fin.succ 0)) :=
    ((hGeom b H C hCfin).2 _ hq).2.1 w hwpos'
  refine ⟨t, point ⟨n, Fin.tail f⟩ w, ⟨htpos, ht1⟩, ?_, ?_, ?_, hq, w, hwpos', rfl⟩
  · exact hR (f (Fin.succ 0)) (hCP (hmem _)) _ (by rw [hyprof])
  · rw [hyprof]
    exact hmono (Fin.succ_pos (0 : Fin (n + 1)))
  · have h0 : 1 - t = v.val 0 := by linarith
    have hx : ∑ i : Fin (n + 2), v.val i • f i = x := hpt
    have hy : point ⟨n, Fin.tail f⟩ w = ∑ j : Fin (n + 1), (v.val j.succ / t) • f j.succ := by
      show ∑ j : Fin (n + 1), w.val j • f j.succ = _
      exact Finset.sum_congr rfl fun j _ => by rw [hwval]
    rw [h0, hy, ← hx, Fin.sum_univ_succ, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, mul_div_cancel₀ _ htpos.ne']

theorem proved : RayExit → FlagGeometry → OpenPartition := by
  intro hRay hGeom b H P C hP hR hC x hx
  obtain ⟨hCfin, hCP, hcentre⟩ := hC
  suffices key : ∀ s : Set (↥H × Bool), ∀ x ∈ P, profile H x = s → ∃! p, InOpen H C x p from
    key _ x hx rfl
  intro s
  refine WellFoundedGT.induction
    (C := fun s => ∀ x ∈ P, profile H x = s → ∃! p, InOpen H C x p) s ?_
  intro s ih x hx hs
  obtain ⟨c, ⟨hcC, hcx⟩, hcu⟩ := hcentre x hx
  have hfirst : ∀ p, InOpen H C x p → p.2 0 = c := by
    rintro p ⟨hp, v, hv, hpt⟩
    refine hcu _ ⟨hp.1 0, ?_⟩
    rw [← hpt]
    exact (((hGeom b H C hCfin).2 p hp).2.1 v hv).symm
  by_cases hxc : x = c
  · refine ⟨⟨0, fun _ => c⟩, ?_, ?_⟩
    · refine ⟨⟨fun _ => hcC, fun i j hij => ?_⟩,
        mkSimplex 0 (fun _ => 1) (fun _ => zero_le_one) (by simp), fun _ => one_pos, ?_⟩
      · exact absurd ((Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm) (ne_of_lt hij)
      · rw [point_zero]; exact hxc.symm
    · rintro ⟨n, f⟩ hp
      have h0 : f 0 = c := hfirst _ hp
      cases n with
      | zero =>
        have hf : f = fun _ => c := by
          funext i
          rw [Fin.fin_one_eq_zero i, h0]
        rw [hf]
      | succ n =>
        obtain ⟨t, y, ht, -, hlt, hxy, -⟩ := inOpen_uncons hGeom hR hCfin hCP hp
        rw [h0, ← hxc] at hlt hxy
        have h1 : t • y = t • x := by
          calc t • y = x - (1 - t) • x := by rw [eq_sub_iff_add_eq, add_comm]; exact hxy.symm
            _ = t • x := by rw [sub_smul, one_smul, sub_sub_cancel]
        have h2 : y = x := by
          have h3 := congrArg (fun z => t⁻¹ • z) h1
          simpa only [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul] using h3
        rw [h2] at hlt
        exact absurd hlt (lt_irrefl _)
  · obtain ⟨⟨t, y⟩, ⟨ht, hyP, hlt, hxy⟩, huniq⟩ :=
      hRay b H P hP hR x hx c (hCP hcC) hcx hxc
    have hsy : s < profile H y := hs ▸ hlt
    obtain ⟨q, hq, hqu⟩ := ih _ hsy y hyP rfl
    have hcq : profile H c < profile H (q.2 0) := by
      obtain ⟨hqf, w, hw, hpt⟩ := hq
      rw [hcx, ← ((hGeom b H C hCfin).2 q hqf).2.1 w hw, hpt]
      exact hlt
    refine ⟨consFlag c q, ?_, ?_⟩
    · have h1 := inOpen_cons hcC ht hq hcq
      rwa [← hxy] at h1
    · rintro ⟨n, f⟩ hp
      have h0 : f 0 = c := hfirst _ hp
      cases n with
      | zero =>
        obtain ⟨-, v, -, hpt⟩ := hp
        rw [point_zero, h0] at hpt
        exact absurd hpt.symm hxc
      | succ n =>
        obtain ⟨t', y', ht', hy'P, hlt', hxy', htail⟩ := inOpen_uncons hGeom hR hCfin hCP hp
        rw [h0] at hlt' hxy'
        rw [hcx] at hlt'
        have he := huniq (t', y') ⟨ht', hy'P, hlt', hxy'⟩
        have hy : y' = y := (Prod.mk.inj he).2
        rw [hy] at htail
        have hq' := hqu _ htail
        rw [← hq', ← h0]
        exact (congrArg (Sigma.mk (β := fun m => Fin (m + 1) → Euc b) (n + 1))
          (Fin.cons_self_tail f)).symm

end ImplicitAtlas.Full.EQ.MFPLFlagPartition

end
