import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.LocalPush

/-!
# Single-chart collar equivalence

Given a `FlatChart` at `x₀ ∈ B` and any non-negative PL height `h ≤ fc.tent` on `B`, constructs
a PL equivalence `partialCollar P B h ≃ P` that maps `ins (h x) x ↦ x` for all `x ∈ B`.
-/

noncomputable section

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

namespace ImplicitAtlas.Full.EQ.MFPLCollar

lemma partialCollar_tail_mem {N : ℕ} {P B : Set (Euc N)} (hBP : B ⊆ P) {H : Euc N → ℝ}
    {v : Euc (N + 1)} (hv : v ∈ partialCollar P B H) :
    Fin.tail v ∈ P ∧ 0 ≤ v 0 ∧ (0 < v 0 → Fin.tail v ∈ B ∧ v 0 ≤ H (Fin.tail v)) := by
  rcases hv with ⟨x, hxP, rfl⟩ | ⟨x, hxB, t, ⟨ht0, htH⟩, rfl⟩
  · simp only [tail_ins, ins_zero_apply]
    exact ⟨hxP, le_rfl, fun h => absurd h (lt_irrefl _)⟩
  · simp only [tail_ins, ins_zero_apply]
    exact ⟨hBP hxB, ht0, fun _ => ⟨hxB, by simpa using htH⟩⟩

lemma mem_partialCollar_iff {N : ℕ} {P B : Set (Euc N)} (hBP : B ⊆ P) {H : Euc N → ℝ}
    {v : Euc (N + 1)} :
    v ∈ partialCollar P B H ↔
      Fin.tail v ∈ P ∧ 0 ≤ v 0 ∧ (v 0 = 0 ∨ (Fin.tail v ∈ B ∧ v 0 ≤ H (Fin.tail v))) := by
  constructor
  · intro hv
    obtain ⟨hxP, ht0, hpos⟩ := partialCollar_tail_mem hBP hv
    refine ⟨hxP, ht0, ?_⟩
    rcases eq_or_lt_of_le ht0 with h0 | hgt
    · exact Or.inl h0.symm
    · exact Or.inr (hpos hgt)
  · rintro ⟨hxP, ht0, h0 | ⟨hxB, hle⟩⟩
    · left; exact ⟨Fin.tail v, hxP, by rw [← h0, ins_head_tail]⟩
    · right; exact ⟨Fin.tail v, hxB, v 0, ⟨ht0, by simpa using hle⟩, (ins_head_tail v).symm⟩

lemma isCompactPolyhedron_bdry_inter_dom {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (fc : FlatChart hk P B x₀) :
    IsCompactPolyhedron (B ∩ fc.dom) := by
  let face0 : Set (Euc k) := Set.univ.pi fun i : Fin k => if i = ⟨0, hk⟩ then Icc 0 0 else Icc (-fc.r) fc.r
  have hface0_sub : face0 ⊆ halfBox k hk fc.r := fun w hw i hi => by
    have h := hw i hi; dsimp only at h ⊢; split_ifs at h ⊢ <;> constructor <;> linarith [h.1, h.2, fc.hr]
  have hface0_poly : IsCompactPolyhedron face0 := by
    let lo : Euc k := fun i => if i = ⟨0, hk⟩ then 0 else -fc.r
    let hi : Euc k := fun i => if i = ⟨0, hk⟩ then 0 else fc.r
    obtain ⟨A, hA⟩ := exists_polytope_box lo hi fun i => by dsimp [lo, hi]; split_ifs <;> linarith [fc.hr]
    refine ⟨{A}, ?_⟩
    rw [Finset.set_biUnion_singleton, hA]
    ext w; simp only [face0, mem_univ_pi, lo, hi]
    refine forall_congr' fun i => ?_; split_ifs <;> rfl
  have hBdom_eq : B ∩ fc.dom = range (fun w : face0 => (fc.equiv.toEquiv ⟨w.1, hface0_sub w.2⟩).1) := by
    ext x
    simp only [mem_inter_iff, mem_range, Subtype.exists]
    constructor
    · rintro ⟨hxB, hxdom⟩
      let w := fc.equiv.toEquiv.symm ⟨x, hxdom⟩
      have hw0 : w.1 ⟨0, hk⟩ = 0 := (fc.mem_bdry_iff w.1 w.2).1 (by simpa [w] using hxB)
      refine ⟨w.1, fun i _ => ?_, by simp [w]⟩
      have hi := w.2 i (mem_univ i); dsimp only at hi ⊢
      split_ifs with h0
      · rw [h0, hw0]; exact ⟨le_rfl, le_rfl⟩
      · rw [if_neg h0] at hi; exact hi
    · rintro ⟨w, hw, rfl⟩
      have hw0 : w ⟨0, hk⟩ = 0 := by
        have h := hw ⟨0, hk⟩ (mem_univ _); dsimp only at h; rw [if_pos rfl] at h; exact le_antisymm h.2 h.1
      exact ⟨(fc.mem_bdry_iff w (hface0_sub hw)).2 hw0, (fc.equiv.toEquiv _).2⟩
  rw [hBdom_eq]
  have hpl : IsPLMap (Subtype.val : face0 → Euc k)
      (fun w => (fc.equiv.toEquiv ⟨w.1, hface0_sub w.2⟩).1) := by
    obtain ⟨T, hcov, haff⟩ := fc.equiv.pl
    refine ⟨T, fun _ ⟨w, hw⟩ => hw ▸ hcov ⟨⟨w.1, hface0_sub w.2⟩, rfl⟩, fun σ hσ => ?_⟩
    obtain ⟨L, hL⟩ := haff σ hσ
    exact ⟨L, fun w hw => hL ⟨w.1, hface0_sub w.2⟩ hw⟩
  exact isCompactPolyhedron_range hface0_poly hpl

set_option maxHeartbeats 800000 in
/-- Single-chart collar equivalence: pushing a collar of height `h ≤ fc.tent` into `P`. -/
theorem single_chart_collar {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (hP : IsCompactPolyhedron P) (hB : IsCompactPolyhedron B) (hBP : B ⊆ P)
    (fc : FlatChart hk P B x₀) {h : Euc N → ℝ}
    (hh : IsPLReal B h) (hh0 : ∀ x ∈ B, 0 ≤ h x) (hh_le : ∀ x ∈ B, h x ≤ fc.tent x) :
    ∃ e : PLEquiv (Subtype.val : partialCollar P B h → Euc (N + 1)) (Subtype.val : P → Euc N),
      ∀ (v : partialCollar P B h) (x : Euc N), x ∈ B → v.1 = ins (h x) x → (e.toEquiv v).1 = x := by
  have hhb_poly := isCompactPolyhedron_halfBox k hk fc.hr
  have hBdom_poly := isCompactPolyhedron_bdry_inter_dom fc
  have hK₂_collar_poly : IsCompactPolyhedron (partialCollar fc.dom (B ∩ fc.dom) h) :=
    isCompactPolyhedron_partialCollar fc.dom_poly hBdom_poly (isPLReal_restrict inter_subset_left hh)
      (fun x hx => hh0 x hx.1)
  have hW_poly : IsCompactPolyhedron (partialCollar P B h) :=
    isCompactPolyhedron_partialCollar hP hB hh hh0
  -- Local projection `proj0 w = set0 0 w` and local height `hLoc w = h (fc.equiv (proj0 w))`.
  let proj0Aff : Euc k →ᵃ[ℝ] Euc k :=
    LinearMap.toAffineMap
      { toFun := fun w => set0 hk 0 w
        map_add' := fun x y => by funext j; simp only [set0, Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun c x => by
          funext j; simp only [set0, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hproj0_mem : ∀ {w : Euc k}, w ∈ halfBox k hk fc.r → set0 hk 0 w ∈ halfBox k hk fc.r := by
    intro w hw j _
    have hj := hw j (mem_univ j); dsimp only [set0] at hj ⊢
    split_ifs with h0
    · exact ⟨le_rfl, by linarith [fc.hr]⟩
    · rw [if_neg h0] at hj; exact hj
  have hset0_mem : ∀ {w : Euc k} {s : ℝ}, w ∈ halfBox k hk fc.r → 0 ≤ s → s ≤ 2 * fc.r →
      set0 hk s w ∈ halfBox k hk fc.r := by
    intro w s hw hs0 hsr j _
    have hj := hw j (mem_univ j); dsimp only [set0] at hj ⊢
    split_ifs with h0
    · exact ⟨hs0, hsr⟩
    · rw [if_neg h0] at hj; exact hj
  have hproj0_bdry : ∀ {w : Euc k} (hw : w ∈ halfBox k hk fc.r),
      (fc.equiv.toEquiv ⟨set0 hk 0 w, hproj0_mem hw⟩).1 ∈ B := fun hw =>
    (fc.mem_bdry_iff _ (hproj0_mem hw)).2 (by simp [set0])
  let hLoc : Euc k → ℝ := fun w =>
    if hw : w ∈ halfBox k hk fc.r then h (fc.equiv.toEquiv ⟨set0 hk 0 w, hproj0_mem hw⟩).1 else 0
  have hhLoc_0 : ∀ {w : Euc k} (hw : w ∈ halfBox k hk fc.r), 0 ≤ hLoc w := fun {w} hw => by
    simp only [hLoc, dif_pos hw]; exact hh0 _ (hproj0_bdry hw)
  have hhLoc_le_tent : ∀ {w : Euc k} (hw : w ∈ halfBox k hk fc.r), hLoc w ≤ fc.tentBox w := fun {w} hw => by
    simp only [hLoc, dif_pos hw]
    have h1 := hh_le _ (hproj0_bdry hw)
    have h2 : fc.tent (fc.equiv.toEquiv ⟨set0 hk 0 w, hproj0_mem hw⟩).1 = fc.tentBox (set0 hk 0 w) := by
      unfold FlatChart.tent
      rw [dif_pos (fc.equiv.toEquiv _).2, Equiv.symm_apply_apply]
    have h3 : maxAbsRest hk (set0 hk 0 w) = maxAbsRest hk w := by
      unfold maxAbsRest
      congr 1; funext j
      by_cases hj0 : j = ⟨0, hk⟩ <;> simp [hj0, set0]
    rw [h2] at h1
    simpa [FlatChart.tentBox, h3] using h1
  have hhLoc_le_half : ∀ {w : Euc k} (hw : w ∈ halfBox k hk fc.r), 2 * hLoc w ≤ fc.r := fun {w} hw => by
    have h1 := hhLoc_le_tent hw
    have h2 : fc.tentBox w ≤ fc.r / 2 :=
      max_le (by linarith [fc.hr]) (by linarith [maxAbsRest_nonneg hk w])
    linarith
  have hhLoc_set0 : ∀ {w : Euc k} {s : ℝ} (hw : w ∈ halfBox k hk fc.r) (hs0 : 0 ≤ s) (hsr : s ≤ 2 * fc.r),
      hLoc (set0 hk s w) = hLoc w := fun {w} {s} hw hs0 hsr => by
    have hs := hset0_mem hw hs0 hsr
    simp only [hLoc, dif_pos hw, dif_pos hs]
    have heq : set0 hk 0 (set0 hk s w) = set0 hk 0 w := by
      funext j; unfold set0; split_ifs <;> rfl
    congr 1; exact congrArg (fun u => (fc.equiv.toEquiv u).1) (Subtype.ext heq)
  have hhLoc_eq_of_w0 : ∀ {w : Euc k} (hw : w ∈ halfBox k hk fc.r),
      w ⟨0, hk⟩ = 0 → hLoc w = h (fc.equiv.toEquiv ⟨w, hw⟩).1 := fun {w} hw hw0 => by
    simp only [hLoc, dif_pos hw]
    have heq : set0 hk 0 w = w := by
      funext j; unfold set0; split_ifs with h0
      · rw [h0, hw0]
      · rfl
    congr 1; exact congrArg (fun u => (fc.equiv.toEquiv u).1) (Subtype.ext heq)
  have hh_zero_out : ∀ {x : Euc N}, x ∈ B → x ∉ fc.dom → h x = 0 := fun {x} hxB hxdom => by
    have h1 := hh_le x hxB
    have h2 : fc.tent x = 0 := dif_neg hxdom
    linarith [hh0 x hxB]
  -- Forward and inverse maps on `Euc (N + 1)` and `Euc N`.
  let fwdFn : Euc (N + 1) → Euc N := fun v =>
    if hx : Fin.tail v ∈ fc.dom then
      let w := (fc.equiv.toEquiv.symm ⟨Fin.tail v, hx⟩).1
      let s := push1D (hLoc w) (w ⟨0, hk⟩ - v 0)
      if hs : set0 hk s w ∈ halfBox k hk fc.r then (fc.equiv.toEquiv ⟨set0 hk s w, hs⟩).1 else Fin.tail v
    else Fin.tail v
  let invFn : Euc N → Euc (N + 1) := fun x =>
    if hx : x ∈ fc.dom then
      let w := (fc.equiv.toEquiv.symm ⟨x, hx⟩).1
      let s := unpush1D (hLoc w) (w ⟨0, hk⟩)
      if hs : set0 hk (max 0 s) w ∈ halfBox k hk fc.r then
        ins (max 0 (-s)) (fc.equiv.toEquiv ⟨set0 hk (max 0 s) w, hs⟩).1
      else ins 0 x
    else ins 0 x
  -- Verify `fwdFn` maps `partialCollar P B h` into `P` and `invFn` maps `P` into `partialCollar P B h`.
  have hfwd_s_mem : ∀ {v : Euc (N + 1)} (hv : v ∈ partialCollar P B h) (hx : Fin.tail v ∈ fc.dom),
      -hLoc (fc.equiv.toEquiv.symm ⟨Fin.tail v, hx⟩).1 ≤
        (fc.equiv.toEquiv.symm ⟨Fin.tail v, hx⟩).1 ⟨0, hk⟩ - v 0 ∧
      (fc.equiv.toEquiv.symm ⟨Fin.tail v, hx⟩).1 ⟨0, hk⟩ - v 0 ≤ 2 * fc.r := fun {v} hv hx => by
    obtain ⟨_, ht0, hpos⟩ := partialCollar_tail_mem hBP hv
    set w := (fc.equiv.toEquiv.symm ⟨Fin.tail v, hx⟩)
    have hw0_range := w.2 ⟨0, hk⟩ (mem_univ _)
    dsimp only at hw0_range; rw [if_pos rfl] at hw0_range
    rcases eq_or_lt_of_le ht0 with h0 | hgt
    · rw [← h0, sub_zero]
      exact ⟨by linarith [hhLoc_0 w.2, hw0_range.1], hw0_range.2⟩
    · obtain ⟨hxB, hle⟩ := hpos hgt
      have hw0 : w.1 ⟨0, hk⟩ = 0 := (fc.mem_bdry_iff w.1 w.2).1 (by simpa [w] using hxB)
      have hhEq : hLoc w.1 = h (Fin.tail v) := by
        rw [hhLoc_eq_of_w0 w.2 hw0]; simp [w]
      rw [hw0, zero_sub, hhEq]
      exact ⟨by linarith, by linarith [fc.hr]⟩
  have hfwd_mem : ∀ v ∈ partialCollar P B h, fwdFn v ∈ P := fun v hv => by
    obtain ⟨hxP, _, _⟩ := partialCollar_tail_mem hBP hv
    unfold fwdFn
    by_cases hx : Fin.tail v ∈ fc.dom
    · rw [dif_pos hx]; dsimp only
      split_ifs with hs
      · exact fc.dom_sub (fc.equiv.toEquiv _).2
      · exact hxP
    · rw [dif_neg hx]; exact hxP
  have hinv_mem : ∀ x ∈ P, invFn x ∈ partialCollar P B h := fun x hxP => by
    unfold invFn
    by_cases hx : x ∈ fc.dom
    · rw [dif_pos hx]
      set w := fc.equiv.toEquiv.symm ⟨x, hx⟩
      have hw0_range := w.2 ⟨0, hk⟩ (mem_univ _)
      dsimp only at hw0_range; rw [if_pos rfl] at hw0_range
      set s := unpush1D (hLoc w.1) (w.1 ⟨0, hk⟩)
      have hs_range := unpush1D_mem_Icc (hhLoc_0 w.2) (hhLoc_le_half w.2) hw0_range.1 hw0_range.2
      have hmax_mem : set0 hk (max 0 s) w.1 ∈ halfBox k hk fc.r :=
        hset0_mem w.2 (le_max_left 0 s) (max_le (by linarith [fc.hr]) hs_range.2)
      rw [dif_pos hmax_mem]
      rcases le_total 0 s with hge | hle
      · rw [max_eq_left (by linarith : -s ≤ 0)]
        left; exact ⟨_, fc.dom_sub (fc.equiv.toEquiv _).2, rfl⟩
      · have hpt : (fc.equiv.toEquiv ⟨set0 hk (max 0 s) w.1, hmax_mem⟩).1 =
            (fc.equiv.toEquiv ⟨set0 hk 0 w.1, hproj0_mem w.2⟩).1 :=
          congrArg (fun u => (fc.equiv.toEquiv u).1)
            (Subtype.ext (show set0 hk (max 0 s) w.1 = set0 hk 0 w.1 by rw [max_eq_left hle]))
        rw [max_eq_right (by linarith : 0 ≤ -s), hpt]
        right
        refine ⟨(fc.equiv.toEquiv ⟨set0 hk 0 w.1, hproj0_mem w.2⟩).1, hproj0_bdry w.2, -s,
          ⟨by dsimp only; linarith, ?_⟩, rfl⟩
        have hhEq : h (fc.equiv.toEquiv ⟨set0 hk 0 w.1, hproj0_mem w.2⟩).1 = hLoc w.1 := by
          simp only [hLoc, dif_pos w.2]
        dsimp only; rw [hhEq]; linarith [hs_range.1]
    · rw [dif_neg hx]; left; exact ⟨x, hxP, rfl⟩
  -- Verify `invFn (fwdFn v) = v` and `fwdFn (invFn x) = x`.
  have hinv_fwd : ∀ v ∈ partialCollar P B h, invFn (fwdFn v) = v := fun v hv => by
    obtain ⟨_, ht0, hpos⟩ := partialCollar_tail_mem hBP hv
    by_cases hx : Fin.tail v ∈ fc.dom
    · set w := fc.equiv.toEquiv.symm ⟨Fin.tail v, hx⟩
      have hsr := hfwd_s_mem hv hx
      set s' := push1D (hLoc w.1) (w.1 ⟨0, hk⟩ - v 0)
      have hs'_range := push1D_mem_Icc (hhLoc_0 w.2) (hhLoc_le_half w.2) hsr.1 hsr.2
      have hset_mem : set0 hk s' w.1 ∈ halfBox k hk fc.r := hset0_mem w.2 hs'_range.1 hs'_range.2
      have hfwd_eq : fwdFn v = (fc.equiv.toEquiv ⟨set0 hk s' w.1, hset_mem⟩).1 := by
        simp only [fwdFn, dif_pos hx, dif_pos hset_mem, w, s']
      rw [hfwd_eq]
      have hx' : (fc.equiv.toEquiv ⟨set0 hk s' w.1, hset_mem⟩).1 ∈ fc.dom := (fc.equiv.toEquiv _).2
      unfold invFn
      rw [dif_pos hx']
      have hinv_w : (fc.equiv.toEquiv.symm ⟨(fc.equiv.toEquiv ⟨set0 hk s' w.1, hset_mem⟩).1, hx'⟩).1 =
          set0 hk s' w.1 := by
        simp [Equiv.symm_apply_apply]
      have hs0_eq : set0 hk s' w.1 ⟨0, hk⟩ = s' := by simp [set0]
      have hunpush : unpush1D (hLoc (set0 hk s' w.1)) (set0 hk s' w.1 ⟨0, hk⟩) = w.1 ⟨0, hk⟩ - v 0 := by
        rw [hhLoc_set0 w.2 hs'_range.1 hs'_range.2, hs0_eq, unpush1D_push1D (hhLoc_0 w.2) hsr.1]
      dsimp only
      simp only [hinv_w, hunpush]
      have hset_simp : set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1) =
          set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) w.1 := by
        funext j; unfold set0; split_ifs <;> rfl
      have hmax_mem : set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1) ∈ halfBox k hk fc.r := by
        rw [hset_simp]; exact hset0_mem w.2 (le_max_left _ _) (max_le (by linarith [fc.hr]) hsr.2)
      rw [dif_pos hmax_mem]
      rcases eq_or_lt_of_le ht0 with h0 | hgt
      · have hw0_ge : 0 ≤ w.1 ⟨0, hk⟩ := by
          have := w.2 ⟨0, hk⟩ (mem_univ _); dsimp only at this; rw [if_pos rfl] at this; exact this.1
        have hback : set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1) = w.1 := by
          rw [← h0, sub_zero, max_eq_right hw0_ge]
          funext j; unfold set0; split_ifs with hj0
          · rw [hj0]
          · rfl
        have hval : (fc.equiv.toEquiv ⟨set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1), hmax_mem⟩).1 =
            Fin.tail v := by
          have hsub : (⟨set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1), hmax_mem⟩ : halfBox k hk fc.r) = w :=
            Subtype.ext hback
          rw [hsub]; simp [w]
        rw [hval, ← h0, sub_zero, max_eq_left (by linarith : -w.1 ⟨0, hk⟩ ≤ 0), h0, ins_head_tail]
      · obtain ⟨hxB, _⟩ := hpos hgt
        have hw0 : w.1 ⟨0, hk⟩ = 0 := (fc.mem_bdry_iff w.1 w.2).1 (by simpa [w] using hxB)
        have hback : set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1) = w.1 := by
          rw [hw0, zero_sub, max_eq_left (by linarith : -v 0 ≤ 0)]
          funext j; unfold set0; split_ifs with hj0
          · rw [hj0, hw0]
          · rfl
        have hval : (fc.equiv.toEquiv ⟨set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1), hmax_mem⟩).1 =
            Fin.tail v := by
          have hsub : (⟨set0 hk (max 0 (w.1 ⟨0, hk⟩ - v 0)) (set0 hk s' w.1), hmax_mem⟩ : halfBox k hk fc.r) = w :=
            Subtype.ext hback
          rw [hsub]; simp [w]
        rw [hval, hw0, zero_sub, neg_neg, max_eq_right ht0, ins_head_tail]
    · have hv0 : v 0 = 0 := by
        by_contra hne
        have hlt : 0 < v 0 := lt_of_le_of_ne ht0 (Ne.symm hne)
        obtain ⟨hxB, hle⟩ := hpos hlt
        have := hh_zero_out hxB hx; linarith
      simp only [fwdFn, dif_neg hx, invFn, dif_neg hx, ← hv0, ins_head_tail]
  have hfwd_inv : ∀ x ∈ P, fwdFn (invFn x) = x := fun x hxP => by
    by_cases hx : x ∈ fc.dom
    · set w := fc.equiv.toEquiv.symm ⟨x, hx⟩
      have hw0_range := w.2 ⟨0, hk⟩ (mem_univ _)
      dsimp only at hw0_range; rw [if_pos rfl] at hw0_range
      set s := unpush1D (hLoc w.1) (w.1 ⟨0, hk⟩)
      have hs_range := unpush1D_mem_Icc (hhLoc_0 w.2) (hhLoc_le_half w.2) hw0_range.1 hw0_range.2
      have hmax_mem : set0 hk (max 0 s) w.1 ∈ halfBox k hk fc.r :=
        hset0_mem w.2 (le_max_left 0 s) (max_le (by linarith [fc.hr]) hs_range.2)
      have hinv_eq : invFn x = ins (max 0 (-s)) (fc.equiv.toEquiv ⟨set0 hk (max 0 s) w.1, hmax_mem⟩).1 := by
        simp only [invFn, dif_pos hx, dif_pos hmax_mem, w, s]
      rw [hinv_eq]
      have hx' : Fin.tail (ins (max 0 (-s)) (fc.equiv.toEquiv ⟨set0 hk (max 0 s) w.1, hmax_mem⟩).1) ∈ fc.dom := by
        rw [tail_ins]; exact (fc.equiv.toEquiv _).2
      unfold fwdFn
      rw [dif_pos hx']
      have hinv_w : (fc.equiv.toEquiv.symm ⟨Fin.tail (ins (max 0 (-s))
          (fc.equiv.toEquiv ⟨set0 hk (max 0 s) w.1, hmax_mem⟩).1), hx'⟩).1 = set0 hk (max 0 s) w.1 := by
        have h1 : (⟨Fin.tail (ins (max 0 (-s))
            (fc.equiv.toEquiv ⟨set0 hk (max 0 s) w.1, hmax_mem⟩).1), hx'⟩ : fc.dom) =
            fc.equiv.toEquiv ⟨set0 hk (max 0 s) w.1, hmax_mem⟩ := Subtype.ext (tail_ins (max 0 (-s)) _)
        rw [h1, Equiv.symm_apply_apply]
      have hdiff : set0 hk (max 0 s) w.1 ⟨0, hk⟩ - max 0 (-s) = s := by
        simp only [set0, ↓reduceIte]
        rcases le_total 0 s with hge | hle
        · rw [max_eq_right hge, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
      have hpush : push1D (hLoc (set0 hk (max 0 s) w.1)) (set0 hk (max 0 s) w.1 ⟨0, hk⟩ - max 0 (-s)) =
          w.1 ⟨0, hk⟩ := by
        rw [hhLoc_set0 w.2 (le_max_left 0 s) (max_le (by linarith [fc.hr]) hs_range.2), hdiff,
          push1D_unpush1D (hhLoc_0 w.2) hw0_range.1]
      dsimp only
      simp only [hinv_w, ins_zero_apply, hpush]
      have hback : set0 hk (w.1 ⟨0, hk⟩) (set0 hk (max 0 s) w.1) = w.1 := by
        funext j; unfold set0; split_ifs with hj0
        · rw [hj0]
        · rfl
      have hmem_back : set0 hk (w.1 ⟨0, hk⟩) (set0 hk (max 0 s) w.1) ∈ halfBox k hk fc.r := by
        rw [hback]; exact w.2
      rw [dif_pos hmem_back]
      have hsub : (⟨set0 hk (w.1 ⟨0, hk⟩) (set0 hk (max 0 s) w.1), hmem_back⟩ : halfBox k hk fc.r) = w :=
        Subtype.ext hback
      rw [hsub]; simp [w]
    · simp only [invFn, dif_neg hx, fwdFn, tail_ins, dif_neg hx]
  -- Prove `IsPLReal (halfBox k hk fc.r) hLoc`.
  have hhLoc_pl : IsPLReal (halfBox k hk fc.r) hLoc := by
    have hproj_pl : IsPLMap (Subtype.val : halfBox k hk fc.r → Euc k) (fun w => set0 hk 0 w.1) :=
      isPLMap_affine hhb_poly proj0Aff
    let f0 : Euc k → Euc N := fun w =>
      if hw : w ∈ halfBox k hk fc.r then (fc.equiv.toEquiv ⟨set0 hk 0 w, hproj0_mem hw⟩).1 else 0
    have hcomp1 : IsPLMap (Subtype.val : halfBox k hk fc.r → Euc k) (fun w => f0 w.1) := by
      have hc := IsPLMap.comp (e' := Subtype.val)
        (h := fun w : halfBox k hk fc.r => ⟨set0 hk 0 w.1, hproj0_mem w.2⟩) hproj_pl fc.equiv.pl
      convert hc using 1
      funext w; simp [f0, w.2]
    have hcomp2 := isPLReal_comp_pl hcomp1
      (fun w hw => by simp only [f0, dif_pos hw]; exact hproj0_bdry hw) hh
    unfold IsPLReal at hcomp2 ⊢
    convert hcomp2 using 1
    funext w _; simp [hLoc, f0, w.2]
  -- Total chart coordinate function `wDom x` for clean PL composition.
  let wDom : Euc N → Euc k := fun x =>
    if hx : x ∈ fc.dom then (fc.equiv.toEquiv.symm ⟨x, hx⟩).1 else 0
  have hwDom_pl : IsPLMap (Subtype.val : fc.dom → Euc N) (fun x => wDom x.1) := by
    convert fc.equiv.pl_symm using 1
    funext x; simp [wDom, x.2]
  have hwDom_mem : ∀ x ∈ fc.dom, wDom x ∈ halfBox k hk fc.r := fun x hx => by
    simp only [wDom, dif_pos hx]; exact (fc.equiv.toEquiv.symm ⟨x, hx⟩).2
  -- Prove `fwdFn` is PL on `partialCollar P B h` using `isPLMap_glue_grid`.
  obtain ⟨δ, hδ, hsep⟩ := fc.sep
  let K₁ : Set (Euc N) :=
    range (fun w : smallHalfBox k hk fc.r =>
      (fc.equiv.toEquiv ⟨w.1, smallHalfBox_subset_halfBox k hk fc.hr w.2⟩).1)
  have hnotK₁_dichot : ∀ {x : Euc N} (hx : x ∈ fc.dom), x ∉ K₁ →
      fc.r / 2 < maxAbsRest hk (wDom x) ∨ fc.r < wDom x ⟨0, hk⟩ := fun {x} hx hxK₁ => by
    by_contra h
    push_neg at h
    apply hxK₁
    set w := fc.equiv.toEquiv.symm ⟨x, hx⟩
    have hwDom_eq : wDom x = w.1 := dif_pos hx
    rw [hwDom_eq] at h
    have hws : w.1 ∈ smallHalfBox k hk fc.r := by
      intro i _
      have hi := w.2 i (mem_univ i)
      dsimp only at hi ⊢
      split_ifs with h0
      · rw [if_pos h0] at hi
        rw [h0] at hi ⊢; exact ⟨hi.1, h.2⟩
      · have habs := le_trans (abs_le_maxAbsRest hk w.1 h0) h.1
        exact abs_le.1 habs
    exact ⟨⟨w.1, hws⟩, by simp [w]⟩
  -- `fwdFn` agrees with `tailAff N` outside `K₁_collar`.
  let K₁_collar : Set (Euc (N + 1)) := {v | Fin.tail v ∈ K₁}
  have hfwd_out : ∀ v ∈ partialCollar P B h \ K₁_collar, fwdFn v = tailAff N v := by
    rintro v ⟨hvW, hvK₁⟩
    change fwdFn v = Fin.tail v
    by_cases hx : Fin.tail v ∈ fc.dom
    · set w := fc.equiv.toEquiv.symm ⟨Fin.tail v, hx⟩
      have hwDom_eq : wDom (Fin.tail v) = w.1 := dif_pos hx
      have hdich := hnotK₁_dichot hx hvK₁
      rw [hwDom_eq] at hdich
      obtain ⟨_, hv0_ge, hv0_pos⟩ := partialCollar_tail_mem hBP hvW
      have hv0_eq : v 0 = 0 := by
        rcases eq_or_lt_of_le hv0_ge with h0 | hpos
        · exact h0.symm
        · exfalso
          obtain ⟨hxB, hvle⟩ := hv0_pos hpos
          rcases hdich with hrest | hw0gt
          · have htent0 : fc.tent (Fin.tail v) = 0 := by
              unfold FlatChart.tent FlatChart.tentBox
              rw [dif_pos hx]; exact max_eq_left (by linarith)
            linarith [hh_le (Fin.tail v) hxB]
          · have hw0 : w.1 ⟨0, hk⟩ = 0 := (fc.mem_bdry_iff w.1 w.2).1 (by simpa [w] using hxB)
            linarith [fc.hr]
      have hpush_eq : push1D (hLoc w.1) (w.1 ⟨0, hk⟩ - v 0) = w.1 ⟨0, hk⟩ := by
        rw [hv0_eq, sub_zero]
        rcases hdich with hrest | hw0gt
        · have htent0 : fc.tentBox w.1 = 0 := max_eq_left (by linarith)
          have hh0' : hLoc w.1 = 0 := le_antisymm (by linarith [hhLoc_le_tent w.2]) (hhLoc_0 w.2)
          rw [hh0', push1D_zero_h]
        · unfold push1D
          have h2h : 2 * hLoc w.1 ≤ fc.r := by linarith [hhLoc_le_half w.2]
          have hw0pos : 0 ≤ w.1 ⟨0, hk⟩ := by linarith [fc.hr]
          rw [max_eq_right hw0pos, max_eq_left (by linarith), add_zero]
      unfold fwdFn
      rw [dif_pos hx]
      simp only [w] at hpush_eq ⊢
      rw [hpush_eq]
      have hback : set0 hk (w.1 ⟨0, hk⟩) w.1 = w.1 := by
        funext j; unfold set0; split_ifs with hj0
        · rw [hj0]
        · rfl
      have hmem_back : set0 hk (w.1 ⟨0, hk⟩) w.1 ∈ halfBox k hk fc.r := by rw [hback]; exact w.2
      rw [dif_pos hmem_back]
      have hsub : (⟨set0 hk (w.1 ⟨0, hk⟩) w.1, hmem_back⟩ : halfBox k hk fc.r) = w := Subtype.ext hback
      rw [hsub]; simp [w]
    · unfold fwdFn; rw [dif_neg hx]
  -- `invFn` agrees with `ins0Aff N` outside `K₁`.
  have hinv_out : ∀ x ∈ P \ K₁, invFn x = ins0Aff N x := by
    rintro x ⟨hxP, hxK₁⟩
    change invFn x = ins 0 x
    by_cases hx : x ∈ fc.dom
    · set w := fc.equiv.toEquiv.symm ⟨x, hx⟩
      have hwDom_eq : wDom x = w.1 := dif_pos hx
      have hdich := hnotK₁_dichot hx hxK₁
      rw [hwDom_eq] at hdich
      have hw0_ge : 0 ≤ w.1 ⟨0, hk⟩ := by
        have h := w.2 ⟨0, hk⟩ (mem_univ _); dsimp only at h; rw [if_pos rfl] at h; exact h.1
      have hunpush_eq : unpush1D (hLoc w.1) (w.1 ⟨0, hk⟩) = w.1 ⟨0, hk⟩ := by
        rcases hdich with hrest | hw0gt
        · have htent0 : fc.tentBox w.1 = 0 := max_eq_left (by linarith)
          have hh0' : hLoc w.1 = 0 := le_antisymm (by linarith [hhLoc_le_tent w.2]) (hhLoc_0 w.2)
          rw [hh0', unpush1D_zero_h]
        · unfold unpush1D
          have h2h : 2 * hLoc w.1 ≤ fc.r := by linarith [hhLoc_le_half w.2]
          have hm : min (hLoc w.1) (2 * hLoc w.1 - w.1 ⟨0, hk⟩) = 2 * hLoc w.1 - w.1 ⟨0, hk⟩ :=
            min_eq_right (by linarith [hhLoc_0 w.2])
          rw [hm, max_eq_left (by linarith), sub_zero]
      unfold invFn
      rw [dif_pos hx]
      simp only [w] at hunpush_eq ⊢
      rw [hunpush_eq, max_eq_right hw0_ge, max_eq_left (by linarith : -w.1 ⟨0, hk⟩ ≤ 0)]
      have hback : set0 hk (w.1 ⟨0, hk⟩) w.1 = w.1 := by
        funext j; unfold set0; split_ifs with hj0
        · rw [hj0]
        · rfl
      have hmem_back : set0 hk (w.1 ⟨0, hk⟩) w.1 ∈ halfBox k hk fc.r := by rw [hback]; exact w.2
      rw [dif_pos hmem_back]
      have hsub : (⟨set0 hk (w.1 ⟨0, hk⟩) w.1, hmem_back⟩ : halfBox k hk fc.r) = w := Subtype.ext hback
      rw [hsub]; simp [w]
    · unfold invFn; rw [dif_neg hx]
  -- `fwdFn` is PL on `K₂_collar := partialCollar fc.dom (B ∩ fc.dom) h`.
  let K₂_collar : Set (Euc (N + 1)) := partialCollar fc.dom (B ∩ fc.dom) h
  have hK₂_sub : K₂_collar ⊆ partialCollar P B h := fun v hv => by
    rcases hv with ⟨x, hx, rfl⟩ | ⟨x, hx, t, ht, rfl⟩
    · exact Or.inl ⟨x, fc.dom_sub hx, rfl⟩
    · exact Or.inr ⟨x, hx.1, t, ht, rfl⟩
  have hK₂_tail_mem : ∀ v ∈ K₂_collar, Fin.tail v ∈ fc.dom := fun v hv =>
    (partialCollar_tail_mem inter_subset_right hv).1
  have hfwd_K₂ : IsPLMap (Subtype.val : K₂_collar → Euc (N + 1)) (fun v => fwdFn v.1) := by
    have htail_pl : IsPLMap (Subtype.val : K₂_collar → Euc (N + 1)) (fun v => Fin.tail v.1) :=
      isPLMap_affine hK₂_collar_poly (tailAff N)
    have hw_pl : IsPLMap (Subtype.val : K₂_collar → Euc (N + 1)) (fun v => wDom (Fin.tail v.1)) :=
      IsPLMap.comp (e' := Subtype.val) (h := fun v : K₂_collar => ⟨Fin.tail v.1, hK₂_tail_mem v.1 v.2⟩)
        htail_pl hwDom_pl
    have hw_mem : ∀ v ∈ K₂_collar, wDom (Fin.tail v) ∈ halfBox k hk fc.r := fun v hv =>
      hwDom_mem _ (hK₂_tail_mem v hv)
    have hh_v : IsPLReal K₂_collar (fun v => hLoc (wDom (Fin.tail v))) :=
      isPLReal_comp_pl hw_pl hw_mem hhLoc_pl
    have hw0_v : IsPLReal K₂_collar (fun v => wDom (Fin.tail v) ⟨0, hk⟩) := by
      simpa using isPLReal_comp_pl hw_pl hw_mem
        (isPLReal_affine hhb_poly (LinearMap.toAffineMap (LinearMap.proj (R := ℝ) ⟨0, hk⟩)))
    have hv0_v : IsPLReal K₂_collar (fun v => v 0) :=
      isPLReal_affine hK₂_collar_poly (LinearMap.toAffineMap (LinearMap.proj 0))
    have hs_v : IsPLReal K₂_collar (fun v => wDom (Fin.tail v) ⟨0, hk⟩ - v 0) :=
      isPLReal_sub hw0_v hv0_v
    have hpush_v : IsPLReal K₂_collar
        (fun v => push1D (hLoc (wDom (Fin.tail v))) (wDom (Fin.tail v) ⟨0, hk⟩ - v 0)) := by
      have hmax0 : IsPLReal K₂_collar (fun v => max 0 (wDom (Fin.tail v) ⟨0, hk⟩ - v 0)) :=
        isPLReal_max (isPLReal_const hK₂_collar_poly 0) hs_v
      have hhalf : IsPLReal K₂_collar (fun v => (1 / 2 : ℝ) * max 0 (wDom (Fin.tail v) ⟨0, hk⟩ - v 0)) :=
        isPLReal_smul (1 / 2) hmax0
      have hcomb := isPLReal_add hs_v
        (isPLReal_max (isPLReal_const hK₂_collar_poly 0) (isPLReal_sub hh_v hhalf))
      convert hcomb using 1
      funext v; unfold push1D; ring_nf
    have hset_pl : IsPLMap (Subtype.val : K₂_collar → Euc (N + 1))
        (fun v => set0 hk (push1D (hLoc (wDom (Fin.tail v.1))) (wDom (Fin.tail v.1) ⟨0, hk⟩ - v.1 0))
          (wDom (Fin.tail v.1))) :=
      isPLMap_set0 (g := fun v => wDom (Fin.tail v)) hk hpush_v hw_pl
    have hset_mem : ∀ v : K₂_collar,
        set0 hk (push1D (hLoc (wDom (Fin.tail v.1))) (wDom (Fin.tail v.1) ⟨0, hk⟩ - v.1 0))
          (wDom (Fin.tail v.1)) ∈ halfBox k hk fc.r := fun v => by
      have hx := hK₂_tail_mem v.1 v.2
      have hsr := hfwd_s_mem (hK₂_sub v.2) hx
      have hw := (fc.equiv.toEquiv.symm ⟨Fin.tail v.1, hx⟩).2
      have hr := push1D_mem_Icc (hhLoc_0 hw) (hhLoc_le_half hw) hsr.1 hsr.2
      simpa [wDom, dif_pos hx] using hset0_mem hw hr.1 hr.2
    have hcomp := IsPLMap.comp (e' := Subtype.val)
      (h := fun v : K₂_collar => ⟨_, hset_mem v⟩) hset_pl fc.equiv.pl
    convert hcomp using 1
    funext v
    have hx := hK₂_tail_mem v.1 v.2
    have hm := hset_mem v
    simp only [fwdFn, dif_pos hx, wDom, dif_pos hx] at hm ⊢
    rw [dif_pos hm]
  -- `fwdFn` is PL on `partialCollar P B h` by `isPLMap_glue_grid`.
  have hfwd_pl : IsPLMap (Subtype.val : partialCollar P B h → Euc (N + 1)) (fun v => fwdFn v.1) := by
    refine isPLMap_glue_grid hW_poly hK₂_collar_poly hδ ?_ hfwd_K₂ hfwd_out
    rintro v hvK₁ y ⟨hyW, hyK₂⟩
    have hy_not_dom : Fin.tail y ∉ fc.dom := by
      intro hydom
      apply hyK₂
      rw [mem_partialCollar_iff hBP] at hyW
      rw [mem_partialCollar_iff inter_subset_right]
      exact ⟨hydom, hyW.2.1, hyW.2.2.imp id fun h => ⟨⟨h.1, hydom⟩, h.2⟩⟩
    have htail_dist : δ ≤ ‖Fin.tail v - Fin.tail y‖ := by
      obtain ⟨w, hw⟩ := hvK₁
      rw [← hw]
      exact hsep w.1 w.2 (Fin.tail y) ⟨(partialCollar_tail_mem hBP hyW).1, hy_not_dom⟩
    have hle : ‖Fin.tail v - Fin.tail y‖ ≤ ‖v - y‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      simpa [Fin.tail, Pi.sub_apply] using norm_le_pi_norm (v - y) j.succ
    exact le_trans htail_dist hle
  -- `invFn` is PL on `fc.dom`.
  have hinv_K₂ : IsPLMap (Subtype.val : fc.dom → Euc N) (fun x => invFn x.1) := by
    have hh_x : IsPLReal fc.dom (fun x => hLoc (wDom x)) :=
      isPLReal_comp_pl hwDom_pl hwDom_mem hhLoc_pl
    have hw0_x : IsPLReal fc.dom (fun x => wDom x ⟨0, hk⟩) := by
      simpa using isPLReal_comp_pl hwDom_pl hwDom_mem
        (isPLReal_affine hhb_poly (LinearMap.toAffineMap (LinearMap.proj (R := ℝ) ⟨0, hk⟩)))
    have hs_x : IsPLReal fc.dom (fun x => unpush1D (hLoc (wDom x)) (wDom x ⟨0, hk⟩)) := by
      have h2h : IsPLReal fc.dom (fun x => 2 * hLoc (wDom x)) := isPLReal_smul 2 hh_x
      have hcomb := isPLReal_sub hw0_x
        (isPLReal_max (isPLReal_const fc.dom_poly 0) (isPLReal_min hh_x (isPLReal_sub h2h hw0_x)))
      convert hcomb using 1
    have hneg_x : IsPLReal fc.dom (fun x => max 0 (-(unpush1D (hLoc (wDom x)) (wDom x ⟨0, hk⟩)))) :=
      isPLReal_max (isPLReal_const fc.dom_poly 0) (isPLReal_neg hs_x)
    have hpos_x : IsPLReal fc.dom (fun x => max 0 (unpush1D (hLoc (wDom x)) (wDom x ⟨0, hk⟩))) :=
      isPLReal_max (isPLReal_const fc.dom_poly 0) hs_x
    have hset_pl : IsPLMap (Subtype.val : fc.dom → Euc N)
        (fun x => set0 hk (max 0 (unpush1D (hLoc (wDom x.1)) (wDom x.1 ⟨0, hk⟩))) (wDom x.1)) :=
      isPLMap_set0 hk hpos_x hwDom_pl
    have hset_mem : ∀ x : fc.dom,
        set0 hk (max 0 (unpush1D (hLoc (wDom x.1)) (wDom x.1 ⟨0, hk⟩))) (wDom x.1) ∈ halfBox k hk fc.r :=
      fun x => by
        have hw := hwDom_mem x.1 x.2
        have hw0 := hw ⟨0, hk⟩ (mem_univ _); dsimp only at hw0; rw [if_pos rfl] at hw0
        have hsr := unpush1D_mem_Icc (hhLoc_0 hw) (hhLoc_le_half hw) hw0.1 hw0.2
        exact hset0_mem hw (le_max_left 0 _) (max_le (by linarith [fc.hr]) hsr.2)
    let baseFn : Euc N → Euc N := fun x =>
      if hx : x ∈ fc.dom then (fc.equiv.toEquiv ⟨_, hset_mem ⟨x, hx⟩⟩).1 else 0
    have hbase_pl : IsPLMap (Subtype.val : fc.dom → Euc N) (fun x => baseFn x.1) := by
      have hc := IsPLMap.comp (e' := Subtype.val) (h := fun x : fc.dom => ⟨_, hset_mem x⟩) hset_pl fc.equiv.pl
      convert hc using 1
      funext x; simp [baseFn, x.2]
    have hpair := isPLMap_ins_pair hneg_x hbase_pl
    convert hpair using 1
    funext x
    have hm := hset_mem x
    simp only [invFn, baseFn, dif_pos x.2, wDom, dif_pos x.2] at hm ⊢
    rw [dif_pos hm]
  -- `invFn` is PL on `P` by `isPLMap_glue_grid`.
  have hinv_pl : IsPLMap (Subtype.val : P → Euc N) (fun x => invFn x.1) :=
    isPLMap_glue_grid hP fc.dom_poly hδ
      (fun x hx y hy => by obtain ⟨w, rfl⟩ := hx; exact hsep w.1 w.2 y hy)
      hinv_K₂ hinv_out
  -- Assemble the `PLEquiv` and verify the top-boundary identity.
  let eEquiv : partialCollar P B h ≃ P :=
    { toFun := fun v => ⟨fwdFn v.1, hfwd_mem v.1 v.2⟩
      invFun := fun x => ⟨invFn x.1, hinv_mem x.1 x.2⟩
      left_inv := fun v => Subtype.ext (hinv_fwd v.1 v.2)
      right_inv := fun x => Subtype.ext (hfwd_inv x.1 x.2) }
  refine ⟨⟨eEquiv, hfwd_pl, hinv_pl⟩, fun v x hxB hv => ?_⟩
  show fwdFn v.1 = x
  rw [hv]
  by_cases hx : x ∈ fc.dom
  · unfold fwdFn
    rw [tail_ins, dif_pos hx, ins_zero_apply]
    set w := fc.equiv.toEquiv.symm ⟨x, hx⟩
    have hw0 : w.1 ⟨0, hk⟩ = 0 := (fc.mem_bdry_iff w.1 w.2).1 (by simpa [w] using hxB)
    have hset_eq : set0 hk 0 w.1 = w.1 := by
      funext j; unfold set0; split_ifs with hj0
      · rw [hj0, hw0]
      · rfl
    have hhLoc_eq : hLoc w.1 = h x := by
      simp only [hLoc, dif_pos w.2]
      have hsub : (⟨set0 hk 0 w.1, hproj0_mem w.2⟩ : halfBox k hk fc.r) = w := Subtype.ext hset_eq
      rw [hsub]; simp [w]
    dsimp only
    rw [hw0, zero_sub, hhLoc_eq, push1D_neg_self (hh0 x hxB)]
    have hm : set0 hk 0 w.1 ∈ halfBox k hk fc.r := by rw [hset_eq]; exact w.2
    rw [dif_pos hm]
    have hsub : (⟨set0 hk 0 w.1, hm⟩ : halfBox k hk fc.r) = w := Subtype.ext hset_eq
    rw [hsub]; simp [w]
  · unfold fwdFn
    rw [tail_ins, dif_neg hx]

end ImplicitAtlas.Full.EQ.MFPLCollar

end
