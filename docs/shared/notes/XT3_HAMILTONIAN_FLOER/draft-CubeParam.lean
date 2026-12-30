import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.ShiftLines

/-!
# Cube parametrization and face/product maps of `F(Δⁿ)`

Proves for every `n : ℕ`:
* `CubeParametrizationStatement n` (Pardon p. 102 and §C.13.1)
* `FaceMapsStatement n` (Pardon (10.1.3), (10.1.4))
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation

open Filter Topology ImplicitAtlas.Full ImplicitAtlas.Full.HF

section Helpers

/-- Smoothness of `faceWave v w a` as a map `ℝ → (Fin n → ℝ)`. -/
theorem faceWave_contDiff {n : ℕ} (v w : Fin (n + 1)) (a : ShiftLine (w.val - v.val)) :
    ContDiff ℝ ⊤ (fun s : ℝ => faceWave v w a s) := by
  rw [contDiff_pi]
  intro j
  unfold faceWave
  by_cases hj1 : j.val < n - w.val
  · simp only [hj1, ↓reduceDIte]
    exact contDiff_const
  · by_cases hj2 : n - v.val ≤ j.val
    · simp only [hj1, hj2, ↓reduceDIte]
      exact contDiff_const
    · simp only [hj1, hj2, ↓reduceDIte]
      exact flowWave_contDiff.comp (contDiff_id.add contDiff_const)

/-- `simplexBary x k` for a middle vertex `1 ≤ k ≤ n - 1` is `x (n - k) - x (n - k - 1)`. -/
theorem simplexBary_middle {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n) :
    simplexBary x k = x ⟨n - k.val, by omega⟩ - x ⟨n - k.val - 1, by omega⟩ := by
  unfold simplexBary simplexExt
  dsimp only
  have h1 : n + 1 - k.val ≠ 0 := by omega
  have h2 : n + 1 - k.val ≠ n + 1 := by omega
  have h3 : n - k.val ≠ 0 := by omega
  have h4 : n - k.val ≠ n + 1 := by omega
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
  congr 1
  exact congrArg x (Fin.ext (by dsimp; omega))

/-- For a middle vertex `k` strictly inside `(v, w)`, `faceWave v w a` at `n - k` and `n - k - 1`. -/
theorem faceWave_middle_pair {n : ℕ} (v w : Fin (n + 1)) (a : ShiftLine (w.val - v.val))
    (k : Fin (n + 1)) (hvk : v.val < k.val) (hkw : k.val < w.val) (t : ℝ) :
    faceWave v w a t ⟨n - k.val, by have := w.isLt; omega⟩ =
      flowWave (t + a.shift ⟨w.val - k.val, by omega⟩) ∧
    faceWave v w a t ⟨n - k.val - 1, by have := w.isLt; omega⟩ =
      flowWave (t + a.shift ⟨w.val - k.val - 1, by omega⟩) := by
  have hv := v.isLt
  have hw := w.isLt
  constructor
  · unfold faceWave
    have h1 : ¬ (n - k.val < n - w.val) := by omega
    have h2 : ¬ (n - v.val ≤ n - k.val) := by omega
    rw [dif_neg h1, dif_neg h2]
    congr 2
    exact congrArg a.shift (Fin.ext (by dsimp; omega))
  · unfold faceWave
    have h1 : ¬ (n - k.val - 1 < n - w.val) := by omega
    have h2 : ¬ (n - v.val ≤ n - k.val - 1) := by omega
    rw [dif_neg h1, dif_neg h2]
    congr 2
    exact congrArg a.shift (Fin.ext (by dsimp; omega))

/-- When `w < k` or `k < v`, `simplexBary (faceWave v w a t) k = 0` for middle `k`. -/
theorem simplexBary_faceWave_outside {n : ℕ} (v w : Fin (n + 1))
    (a : ShiftLine (w.val - v.val)) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n)
    (hout : w.val < k.val ∨ k.val < v.val) (t : ℝ) :
    simplexBary (faceWave v w a t) k = 0 := by
  rw [simplexBary_middle _ k hk1 hk2]
  have hv := v.isLt
  have hw := w.isLt
  unfold faceWave
  rcases hout with hwk | hkv
  · have h1 : n - k.val < n - w.val := by omega
    have h2 : n - k.val - 1 < n - w.val := by omega
    rw [dif_pos h1, dif_pos h2, sub_self]
  · have h1 : ¬ (n - k.val < n - w.val) := by omega
    have h2 : n - v.val ≤ n - k.val := by omega
    have h3 : ¬ (n - k.val - 1 < n - w.val) := by omega
    have h4 : n - v.val ≤ n - k.val - 1 := by omega
    rw [dif_neg h1, dif_pos h2, dif_neg h3, dif_pos h4, sub_self]

/-- Nonconstant piece straddling a non-broken middle vertex `k`. -/
theorem exists_straddling_piece {n : ℕ} (p : BrokenTrajectory n) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n) (hnb : ¬ BrokenAt p k) :
    ∃! i : Fin (p.1 + 1), p.2.vertex i.castSucc < k ∧ k < p.2.vertex i.succ := by
  classical
  let S : Finset (Fin (p.1 + 2)) := Finset.univ.filter fun m => k < p.2.vertex m
  have hS : S.Nonempty := by
    refine ⟨Fin.last (p.1 + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [p.2.last]
    change k.val < n
    omega
  let m₀ : Fin (p.1 + 2) := S.min' hS
  have hm₀_gt : k < p.2.vertex m₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hm₀_ne : m₀.val ≠ 0 := by
    intro h0
    have hm0 : m₀ = 0 := Fin.ext h0
    rw [hm0, p.2.first] at hm₀_gt
    exact Nat.not_lt_zero _ hm₀_gt
  let i₀ : Fin (p.1 + 1) := ⟨m₀.val - 1, by have := m₀.isLt; omega⟩
  have hi₀_succ : i₀.succ = m₀ := Fin.ext (by dsimp [i₀]; omega)
  have hlt : i₀.castSucc < m₀ := by
    change i₀.val < m₀.val
    dsimp [i₀]
    omega
  have hle : p.2.vertex i₀.castSucc ≤ k := by
    by_contra hgt
    have hmem : i₀.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩
    exact not_lt_of_ge (Finset.min'_le S _ hmem) hlt
  have hlt_left : p.2.vertex i₀.castSucc < k :=
    lt_of_le_of_ne hle (fun heq => hnb ⟨i₀.castSucc, heq⟩)
  refine ⟨i₀, ⟨hlt_left, hi₀_succ ▸ hm₀_gt⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · have hle' : j.succ ≤ i₀.castSucc := by
      change j.val + 1 ≤ i₀.val
      change j.val < i₀.val at hji
      omega
    have := p.2.ordered hle'
    exact not_lt_of_ge (le_trans this hlt_left.le) hj2
  · have hle' : i₀.succ ≤ j.castSucc := by
      change i₀.val + 1 ≤ j.val
      change i₀.val < j.val at hij
      omega
    have := p.2.ordered hle'
    exact not_lt_of_ge (le_trans (hi₀_succ ▸ hm₀_gt).le this) hj1

/-- Extract the canonical shift line for piece `i` of a broken trajectory `p`. -/
def pieceShift {n : ℕ} (p : BrokenTrajectory n) (i : Fin (p.1 + 1)) :
    ShiftLine ((p.2.vertex i.succ).val - (p.2.vertex i.castSucc).val) :=
  Classical.choose ((lineClassification_proved n (p.2.vertex i.castSucc) (p.2.vertex i.succ)
    (p.2.line i) (p.2.flow i)
    (fun j => ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (p.2.leftLimit i))
    (fun j => ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (p.2.rightLimit i))).1)

theorem pieceShift_spec {n : ℕ} (p : BrokenTrajectory n) (i : Fin (p.1 + 1)) (t : ℝ) (j : Fin n) :
    (p.2.line i t).val j = faceWave (p.2.vertex i.castSucc) (p.2.vertex i.succ) (pieceShift p i) t j :=
  Classical.choose_spec ((lineClassification_proved n (p.2.vertex i.castSucc) (p.2.vertex i.succ)
    (p.2.line i) (p.2.flow i)
    (fun j => ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (p.2.leftLimit i))
    (fun j => ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (p.2.rightLimit i))).1) t j

/-- Uniqueness of `pieceShift` against any `faceWave` representation. -/
theorem pieceShift_eq_of_faceWave {n : ℕ} (p : BrokenTrajectory n) (i : Fin (p.1 + 1))
    (a : ShiftLine ((p.2.vertex i.succ).val - (p.2.vertex i.castSucc).val)) (c : ℝ)
    (h : ∀ t j, (p.2.line i t).val j = faceWave (p.2.vertex i.castSucc) (p.2.vertex i.succ) a (t + c) j) :
    ∀ r, (pieceShift p i).shift r = a.shift r + c := by
  intro r
  have hv := (p.2.vertex i.castSucc).isLt
  have hw := (p.2.vertex i.succ).isLt
  have hr := r.isLt
  let j : Fin n := ⟨n - (p.2.vertex i.succ).val + r.val, by omega⟩
  have heq := (pieceShift_spec p i 0 j).symm.trans (h 0 j)
  unfold faceWave at heq
  have hj1 : ¬ (j.val < n - (p.2.vertex i.succ).val) := by dsimp [j]; omega
  have hj2 : ¬ (n - (p.2.vertex i.castSucc).val ≤ j.val) := by dsimp [j]; omega
  rw [dif_neg hj1, dif_neg hj2, dif_neg hj1, dif_neg hj2] at heq
  have hr_eq : (⟨j.val - (n - (p.2.vertex i.succ).val), by omega⟩ :
      Fin ((p.2.vertex i.succ).val - (p.2.vertex i.castSucc).val)) = r :=
    Fin.ext (by dsimp [j]; omega)
  rw [hr_eq, zero_add, zero_add] at heq
  have hinj := flowWave_strictMono.injective heq
  linarith

end Helpers

section ZeroCase

/-- For `n = 0`, `F(Δ⁰)` is a single point (`cube 0 = {Fin.elim0}`). -/
def cubeParamZero : CubeParametrization 0 where
  equiv := brokenEquivIsEquivalence_proved 0
  ofCube _ :=
    ⟨0, {
      positive := Nat.zero_lt_one
      vertex := fun _ => 0
      first := rfl
      last := rfl
      ordered := fun _ _ _ => le_rfl
      line := fun _ _ => AN.FloerSimplex.vertex (0 : Fin 1)
      smooth := fun _ => contDiff_const
      flow := fun _ _ j => Fin.elim0 j
      leftLimit := fun _ => tendsto_const_nhds
      rightLimit := fun _ => tendsto_const_nhds
    }⟩
  coord _ := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  coord_ofCube b := by
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  ofCube_coord p := by
    have h1 : nonconstantPieces (⟨0, {
        positive := Nat.zero_lt_one
        vertex := fun _ => 0
        first := rfl
        last := rfl
        ordered := fun _ _ _ => le_rfl
        line := fun _ _ => AN.FloerSimplex.vertex (0 : Fin 1)
        smooth := fun _ => contDiff_const
        flow := fun _ _ j => Fin.elim0 j
        leftLimit := fun _ => tendsto_const_nhds
        rightLimit := fun _ => tendsto_const_nhds
      }⟩ : BrokenTrajectory 0) = ∅ := by
      ext i; simp [nonconstantPieces]
    have h2 : nonconstantPieces p = ∅ := by
      ext i
      simp only [nonconstantPieces, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact Subsingleton.elim _ _
    let e : ↥(nonconstantPieces _) ≃o ↥(nonconstantPieces p) :=
      { toFun := fun x => (by rw [h1] at x; exact x.property.elim)
        invFun := fun y => (by rw [h2] at y; exact y.property.elim)
        left_inv := fun x => by rw [h1] at x; exact x.property.elim
        right_inv := fun y => by rw [h2] at y; exact y.property.elim
        map_rel_iff' := fun {x} => by rw [h1] at x; exact x.property.elim }
    exact ⟨e, fun _ => 0, fun i hi => by rw [h1] at hi; exact hi.elim⟩
  coord_const _ _ _ := rfl
  broken_iff _ k hk1 hk2 := by omega
  through_iff _ k hk1 hk2 := by omega
  homeo := by
    letI := fDeltaTopology 0 (fun _ => Fin.elim0)
    letI s : Setoid (BrokenTrajectory 0) := ⟨_, brokenEquivIsEquivalence_proved 0⟩
    let c₀ : ↥(cube 0) := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    let p₀ : BrokenTrajectory 0 :=
      ⟨0, {
        positive := Nat.zero_lt_one
        vertex := fun _ => 0
        first := rfl
        last := rfl
        ordered := fun _ _ _ => le_rfl
        line := fun _ _ => AN.FloerSimplex.vertex (0 : Fin 1)
        smooth := fun _ => contDiff_const
        flow := fun _ _ j => Fin.elim0 j
        leftLimit := fun _ => tendsto_const_nhds
        rightLimit := fun _ => tendsto_const_nhds
      }⟩
    have huniv : ∀ q : Quotient s, q = Quotient.mk s p₀ := by
      intro q
      induction q using Quotient.inductionOn with
      | _ p =>
        apply Quotient.sound
        change BrokenEquiv p p₀
        have hp : nonconstantPieces p = ∅ := by
          ext i; simp only [nonconstantPieces, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact Subsingleton.elim _ _
        have hp0 : nonconstantPieces p₀ = ∅ := by
          ext i; simp [nonconstantPieces, p₀]
        let e : ↥(nonconstantPieces p) ≃o ↥(nonconstantPieces p₀) :=
          { toFun := fun x => (by rw [hp] at x; exact x.property.elim)
            invFun := fun y => (by rw [hp0] at y; exact y.property.elim)
            left_inv := fun x => by rw [hp] at x; exact x.property.elim
            right_inv := fun y => by rw [hp0] at y; exact y.property.elim
            map_rel_iff' := fun {x} => by rw [hp] at x; exact x.property.elim }
        exact ⟨e, fun _ => 0, fun i hi => by rw [hp] at hi; exact hi.elim⟩
    refine ⟨{
      toFun := fun _ => c₀
      invFun := fun _ => Quotient.mk s p₀
      left_inv := fun q => (huniv q).symm
      right_inv := fun b => Subtype.ext (funext fun i => Fin.elim0 i)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const
    }, fun _ => rfl⟩

end ZeroCase

section PosCase

/-- The finset of break vertices for a cube point `b ∈ [0,1]^{n-1}` when `1 ≤ n`. -/
def breakSet {n : ℕ} (b : ↥(cube n)) : Finset (Fin (n + 1)) :=
  ({0, Fin.last n} : Finset (Fin (n + 1))) ∪
    Finset.univ.filter fun k : Fin (n + 1) =>
      ∃ (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n), b.val ⟨k.val - 1, by omega⟩ = 1

theorem zero_mem_breakSet {n : ℕ} (b : ↥(cube n)) : (0 : Fin (n + 1)) ∈ breakSet b := by
  simp [breakSet]

theorem last_mem_breakSet {n : ℕ} (b : ↥(cube n)) : Fin.last n ∈ breakSet b := by
  simp [breakSet]

theorem mem_breakSet_middle_iff {n : ℕ} (b : ↥(cube n)) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n) :
    k ∈ breakSet b ↔ b.val ⟨k.val - 1, by omega⟩ = 1 := by
  unfold breakSet
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hne0 : k ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have hnel : k ≠ Fin.last n := fun h => by have := congrArg Fin.val h; dsimp at this; omega
  simp only [hne0, hnel, false_or]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hk1, hk2, h⟩⟩

theorem two_le_card_breakSet {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) : 2 ≤ (breakSet b).card := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hsub : ({0, Fin.last n} : Finset (Fin (n + 1))) ⊆ breakSet b := Finset.subset_union_left
  calc 2 = ({0, Fin.last n} : Finset (Fin (n + 1))).card := (Finset.card_pair hne).symm
    _ ≤ (breakSet b).card := Finset.card_le_card hsub

/-- Gap `-log(1 - b_{k-1})` for an interior coordinate `b_{k-1} ∈ [0, 1)`. -/
def cubeGap {n : ℕ} (b : ↥(cube n)) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k + 1 ≤ n then -Real.log (1 - b.val ⟨k - 1, by omega⟩) else 0

theorem cubeGap_nonneg {n : ℕ} (b : ↥(cube n)) (k : ℕ)
    (hlt : ∀ (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n), b.val ⟨k - 1, by omega⟩ < 1) :
    0 ≤ cubeGap b k := by
  unfold cubeGap
  split_ifs with hk
  · have hmem := b.property ⟨k - 1, by omega⟩
    have hpos : 0 < 1 - b.val ⟨k - 1, by omega⟩ := sub_pos.mpr (hlt hk.1 hk.2)
    have hle1 : 1 - b.val ⟨k - 1, by omega⟩ ≤ 1 := by linarith [hmem.1]
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
  · exact le_rfl

/-- Shift vector built from cumulative `cubeGap` sums on a piece `[v, w]` with no interior breaks. -/
def pieceShiftOfCube {n : ℕ} (b : ↥(cube n)) (v w : Fin (n + 1))
    (hno : ∀ k : Fin (n + 1), v.val < k.val → k.val < w.val → k ∉ breakSet b) :
    ShiftLine (w.val - v.val) where
  shift r := ∑ t ∈ Finset.range r.val, cubeGap b (w.val - 1 - t)
  mono := by
    intro r₁ r₂ hr
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
    intro t ht _
    have ht_lt : t < r₂.val := Finset.mem_range.mp ht
    have hr₂ := r₂.isLt
    have hw := w.isLt
    apply cubeGap_nonneg
    intro hk1 hk2
    let k : Fin (n + 1) := ⟨w.val - 1 - t, by omega⟩
    have hvk : v.val < k.val := by dsimp [k]; omega
    have hkw : k.val < w.val := by dsimp [k]; omega
    have hnot : k ∉ breakSet b := hno k hvk hkw
    have hne1 : b.val ⟨k.val - 1, by omega⟩ ≠ 1 := by
      intro heq
      exact hnot ((mem_breakSet_middle_iff b k hk1 hk2).mpr heq)
    exact lt_of_le_of_ne (b.property ⟨k.val - 1, by omega⟩).2 hne1

theorem pieceShiftOfCube_diff {n : ℕ} (b : ↥(cube n)) (v w : Fin (n + 1))
    (hno : ∀ k : Fin (n + 1), v.val < k.val → k.val < w.val → k ∉ breakSet b)
    (k : Fin (n + 1)) (hvk : v.val < k.val) (hkw : k.val < w.val) :
    (pieceShiftOfCube b v w hno).shift ⟨w.val - k.val, by omega⟩ -
      (pieceShiftOfCube b v w hno).shift ⟨w.val - k.val - 1, by omega⟩ =
      cubeGap b k.val := by
  dsimp only [pieceShiftOfCube]
  have hsucc : w.val - k.val = (w.val - k.val - 1) + 1 := by omega
  rw [hsucc, Finset.sum_range_succ, add_sub_cancel_left]
  congr 1
  omega

/-- Construct the canonical broken trajectory `ofCube b` for `1 ≤ n`. -/
def ofCubePos {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) : BrokenTrajectory n :=
  let card := (breakSet b).card
  have hcard : 2 ≤ card := two_le_card_breakSet hn b
  let e : Fin card ≃o breakSet b := (breakSet b).orderIsoOfFin rfl
  let m : ℕ := card - 2
  have hm : m + 2 = card := by omega
  let vert : Fin (m + 2) → Fin (n + 1) := fun r => (e (Fin.cast hm r)).val
  have hstrict : StrictMono vert := fun a b hab => e.strictMono (by exact hab)
  have hfirst : vert 0 = 0 := by
    apply le_antisymm _ (Fin.zero_le _)
    have hmem : (⟨0, zero_mem_breakSet b⟩ : breakSet b) = e (e.symm ⟨0, zero_mem_breakSet b⟩) :=
      (e.apply_symm_apply _).symm
    have h0le : Fin.cast hm (0 : Fin (m + 2)) ≤ e.symm ⟨0, zero_mem_breakSet b⟩ := Fin.zero_le _
    have := e.monotone h0le
    rw [← hmem] at this
    exact this
  have hlast : vert (Fin.last (m + 1)) = Fin.last n := by
    apply le_antisymm (Fin.le_last _)
    have hmem : (⟨Fin.last n, last_mem_breakSet b⟩ : breakSet b) =
        e (e.symm ⟨Fin.last n, last_mem_breakSet b⟩) :=
      (e.apply_symm_apply _).symm
    have hlelast : e.symm ⟨Fin.last n, last_mem_breakSet b⟩ ≤ Fin.cast hm (Fin.last (m + 1)) := by
      change (e.symm ⟨Fin.last n, last_mem_breakSet b⟩).val ≤ m + 1
      have := (e.symm ⟨Fin.last n, last_mem_breakSet b⟩).isLt
      omega
    have := e.monotone hlelast
    rw [← hmem] at this
    exact this
  have hno : ∀ (i : Fin (m + 1)) (k : Fin (n + 1)),
      (vert i.castSucc).val < k.val → k.val < (vert i.succ).val → k ∉ breakSet b := by
    intro i k h1 h2 hk
    let r := e.symm ⟨k, hk⟩
    have hr_val : (e r).val = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
    have hlt1 : Fin.cast hm i.castSucc < r := by
      apply e.strictMono.lt_iff_lt.mp
      change (vert i.castSucc).val < (e r).val.val
      rw [hr_val]; exact h1
    have hlt2 : r < Fin.cast hm i.succ := by
      apply e.strictMono.lt_iff_lt.mp
      change (e r).val.val < (vert i.succ).val
      rw [hr_val]; exact h2
    change i.val < r.val at hlt1
    change r.val < i.val + 1 at hlt2
    omega
  ⟨m, {
    positive := Nat.succ_pos m
    vertex := vert
    first := hfirst
    last := hlast
    ordered := hstrict.monotone
    line := fun i t =>
      ⟨faceWave (vert i.castSucc) (vert i.succ) (pieceShiftOfCube b _ _ (hno i)) t,
        faceWave_mem _ _ (hstrict.monotone (Fin.castSucc_le_succ i)) _ t⟩
    smooth := fun i => faceWave_contDiff _ _ _
    flow := fun i s j =>
      faceWave_hasDerivAt _ _ (hstrict.monotone (Fin.castSucc_le_succ i)) _ s j
    leftLimit := fun i => by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro j
      exact (faceWave_tendsto _ _ (hstrict.monotone (Fin.castSucc_le_succ i)) _ j).1
    rightLimit := fun i => by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro j
      exact (faceWave_tendsto _ _ (hstrict.monotone (Fin.castSucc_le_succ i)) _ j).2
  }⟩

theorem ofCubePos_range_vertex {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) (k : Fin (n + 1)) :
    BrokenAt (ofCubePos hn b) k ↔ k ∈ breakSet b := by
  unfold BrokenAt ofCubePos
  dsimp only
  let e : Fin (breakSet b).card ≃o breakSet b := (breakSet b).orderIsoOfFin rfl
  have hm : (breakSet b).card - 2 + 2 = (breakSet b).card := by
    have := two_le_card_breakSet hn b; omega
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr]
    exact (e (Fin.cast hm r)).property
  · intro hk
    let s := e.symm ⟨k, hk⟩
    refine ⟨Fin.cast hm.symm s, ?_⟩
    have hcast : Fin.cast hm (Fin.cast hm.symm s) = s := by ext; simp
    rw [hcast]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)

theorem ofCubePos_all_nonconstant {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n))
    (i : Fin ((ofCubePos hn b).1 + 1)) :
    i ∈ nonconstantPieces (ofCubePos hn b) := by
  unfold nonconstantPieces ofCubePos
  dsimp only
  intro heq
  let e : Fin (breakSet b).card ≃o breakSet b := (breakSet b).orderIsoOfFin rfl
  have hcard := two_le_card_breakSet hn b
  have hm : (breakSet b).card - 2 + 2 = (breakSet b).card := by omega
  have hlt : (e (Fin.cast hm i.castSucc)).val < (e (Fin.cast hm i.succ)).val :=
    e.strictMono (by change i.val < i.val + 1; omega)
  exact ne_of_lt hlt heq

/-- Extract the cube coordinate of a broken trajectory `p` for `1 ≤ n`. -/
def coordPos {n : ℕ} (p : BrokenTrajectory n) : ↥(cube n) :=
  ⟨fun j =>
    let k : Fin (n + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
    if hbr : BrokenAt p k then 1
    else
      have hk1 : 1 ≤ k.val := by dsimp [k]; omega
      have hk2 : k.val + 1 ≤ n := by have := j.isLt; dsimp [k]; omega
      let i := Classical.choose (exists_straddling_piece p k hk1 hk2 hbr)
      have hi : p.2.vertex i.castSucc < k ∧ k < p.2.vertex i.succ :=
        (Classical.choose_spec (exists_straddling_piece p k hk1 hk2 hbr)).1
      let a := pieceShift p i
      let Δ := a.shift ⟨(p.2.vertex i.succ).val - k.val, by
          have := hi.1; have := hi.2; change (p.2.vertex i.castSucc).val < k.val at this
          change k.val < (p.2.vertex i.succ).val at *; omega⟩ -
        a.shift ⟨(p.2.vertex i.succ).val - k.val - 1, by
          have := hi.1; have := hi.2; change (p.2.vertex i.castSucc).val < k.val at this
          change k.val < (p.2.vertex i.succ).val at *; omega⟩
      1 - Real.exp (-Δ),
  by
    intro j
    dsimp only
    split_ifs with hbr
    · exact ⟨zero_le_one, le_rfl⟩
    · have hk1 : 1 ≤ j.val + 1 := by omega
      have hk2 : j.val + 1 + 1 ≤ n := by have := j.isLt; omega
      let k : Fin (n + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
      let i := Classical.choose (exists_straddling_piece p k hk1 hk2 hbr)
      have hi : p.2.vertex i.castSucc < k ∧ k < p.2.vertex i.succ :=
        (Classical.choose_spec (exists_straddling_piece p k hk1 hk2 hbr)).1
      have hΔ : 0 ≤ (pieceShift p i).shift ⟨(p.2.vertex i.succ).val - k.val, by
            have h1 : (p.2.vertex i.castSucc).val < k.val := hi.1
            have h2 : k.val < (p.2.vertex i.succ).val := hi.2
            omega⟩ -
          (pieceShift p i).shift ⟨(p.2.vertex i.succ).val - k.val - 1, by
            have h1 : (p.2.vertex i.castSucc).val < k.val := hi.1
            have h2 : k.val < (p.2.vertex i.succ).val := hi.2
            omega⟩ := by
        apply sub_nonneg.mpr
        apply (pieceShift p i).mono
        change (p.2.vertex i.succ).val - k.val - 1 ≤ (p.2.vertex i.succ).val - k.val
        omega
      have hexp_pos : 0 < Real.exp _ := Real.exp_pos _
      have hexp_le : Real.exp _ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΔ)
      constructor <;> linarith⟩

/-- Evaluate `coordPos p` at a non-broken middle vertex `k` using any straddling piece `i`. -/
theorem coordPos_of_straddling {n : ℕ} (p : BrokenTrajectory n) (j : Fin (n - 1))
    (hnb : ¬ BrokenAt p ⟨j.val + 1, by have := j.isLt; omega⟩)
    (i : Fin (p.1 + 1))
    (h1 : p.2.vertex i.castSucc < ⟨j.val + 1, by have := j.isLt; omega⟩)
    (h2 : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (n + 1)) < p.2.vertex i.succ) :
    (coordPos p).val j =
      1 - Real.exp (-((pieceShift p i).shift ⟨(p.2.vertex i.succ).val - (j.val + 1), by
          change (p.2.vertex i.castSucc).val < j.val + 1 at h1
          change j.val + 1 < (p.2.vertex i.succ).val at h2; omega⟩ -
        (pieceShift p i).shift ⟨(p.2.vertex i.succ).val - (j.val + 1) - 1, by
          change (p.2.vertex i.castSucc).val < j.val + 1 at h1
          change j.val + 1 < (p.2.vertex i.succ).val at h2; omega⟩)) := by
  unfold coordPos
  dsimp only
  rw [dif_neg hnb]
  let k : Fin (n + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hk1 : 1 ≤ k.val := by dsimp [k]; omega
  have hk2 : k.val + 1 ≤ n := by have := j.isLt; dsimp [k]; omega
  have hi_eq : i = Classical.choose (exists_straddling_piece p k hk1 hk2 hnb) :=
    (Classical.choose_spec (exists_straddling_piece p k hk1 hk2 hnb)).2 i ⟨h1, h2⟩
  subst hi_eq
  rfl

theorem coordPos_ofCubePos {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) :
    coordPos (ofCubePos hn b) = b := by
  apply Subtype.ext
  funext j
  let k : Fin (n + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hk1 : 1 ≤ k.val := by dsimp [k]; omega
  have hk2 : k.val + 1 ≤ n := by have := j.isLt; dsimp [k]; omega
  by_cases hbr : BrokenAt (ofCubePos hn b) k
  · have hmem : k ∈ breakSet b := (ofCubePos_range_vertex hn b k).mp hbr
    have hb1 : b.val j = 1 := (mem_breakSet_middle_iff b k hk1 hk2).mp hmem
    unfold coordPos
    dsimp only
    rw [dif_pos hbr, hb1]
  · obtain ⟨i, ⟨hi1, hi2⟩, _⟩ := exists_straddling_piece (ofCubePos hn b) k hk1 hk2 hbr
    rw [coordPos_of_straddling (ofCubePos hn b) j hbr i hi1 hi2]
    have hnot : k ∉ breakSet b := fun hm => hbr ((ofCubePos_range_vertex hn b k).mpr hm)
    have hne1 : b.val j ≠ 1 := fun heq => hnot ((mem_breakSet_middle_iff b k hk1 hk2).mpr heq)
    have hlt1 : b.val j < 1 := lt_of_le_of_ne (b.property j).2 hne1
    have hshift : ∀ r, (pieceShift (ofCubePos hn b) i).shift r =
        (pieceShiftOfCube b ((ofCubePos hn b).2.vertex i.castSucc)
          ((ofCubePos hn b).2.vertex i.succ) (by
            intro k' hk'1 hk'2 hm
            have hbr' : BrokenAt (ofCubePos hn b) k' := (ofCubePos_range_vertex hn b k').mpr hm
            obtain ⟨r', hr'⟩ := hbr'
            have hmono := (ofCubePos hn b).2.ordered
            have hlt1' : i.castSucc < r' := by
              by_contra hle; exact not_lt_of_ge (hmono (not_lt.mp hle)) (hr' ▸ hk'1)
            have hlt2' : r' < i.succ := by
              by_contra hle; exact not_lt_of_ge (hmono (not_lt.mp hle)) (hr' ▸ hk'2)
            change i.val < r'.val at hlt1'
            change r'.val < i.val + 1 at hlt2'
            omega)).shift r + 0 := by
      apply pieceShift_eq_of_faceWave
      intro t l
      rw [add_zero]
      rfl
    rw [hshift, hshift, add_zero, add_zero, pieceShiftOfCube_diff b _ _ _ k hi1 hi2]
    unfold cubeGap
    rw [dif_pos ⟨hk1, hk2⟩]
    have hj_eq : (⟨k.val - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp [k]; omega)
    rw [hj_eq, neg_neg, Real.exp_log (sub_pos.mpr hlt1)]
    ring

theorem coordPos_const {n : ℕ} (p q : BrokenTrajectory n) (h : BrokenEquiv p q) :
    coordPos p = coordPos q := by
  apply Subtype.ext
  funext j
  let k : Fin (n + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hk1 : 1 ≤ k.val := by dsimp [k]; omega
  have hk2 : k.val + 1 ≤ n := by have := j.isLt; dsimp [k]; omega
  have hbr_iff : BrokenAt p k ↔ BrokenAt q k := (brokenEquivLaws_proved n).2.1 p q h k hk1 hk2
  by_cases hbr : BrokenAt p k
  · have hbrq : BrokenAt q k := hbr_iff.mp hbr
    unfold coordPos
    dsimp only
    rw [dif_pos hbr, dif_pos hbrq]
  · have hbrq : ¬ BrokenAt q k := fun hq => hbr (hbr_iff.mpr hq)
    obtain ⟨i, ⟨hi1, hi2⟩, _⟩ := exists_straddling_piece p k hk1 hk2 hbr
    have hi_nc : i ∈ nonconstantPieces p := by
      unfold nonconstantPieces
      exact ne_of_lt (lt_trans hi1 hi2)
    obtain ⟨e, c, hc⟩ := h
    let i' := (e ⟨i, hi_nc⟩).val
    have hv := piece_vertices_eq_of_translate p q i i' (c i) (hc i hi_nc)
    have hi'1 : q.2.vertex i'.castSucc < k := hv.1.symm ▸ hi1
    have hi'2 : k < q.2.vertex i'.succ := hv.2.symm ▸ hi2
    rw [coordPos_of_straddling p j hbr i hi1 hi2, coordPos_of_straddling q j hbrq i' hi'1 hi'2]
    have hshift : ∀ r, (pieceShift q i').shift r =
        (pieceShift p i).shift (Fin.cast (by rw [hv.1, hv.2]) r) + c i := by
      let a' : ShiftLine ((q.2.vertex i'.succ).val - (q.2.vertex i'.castSucc).val) :=
        { shift := fun r => (pieceShift p i).shift (Fin.cast (by rw [hv.1, hv.2]) r)
          mono := fun r₁ r₂ hr => (pieceShift p i).mono hr }
      apply pieceShift_eq_of_faceWave q i' a' (c i)
      intro t l
      rw [hc i hi_nc t, pieceShift_spec p i (t + c i) l]
      unfold faceWave
      simp only [hv.1, hv.2]
      by_cases hl1 : l.val < n - (p.2.vertex i.succ).val
      · rw [dif_pos hl1, dif_pos hl1]
      · rw [dif_neg hl1, dif_neg hl1]
        by_cases hl2 : n - (p.2.vertex i.castSucc).val ≤ l.val
        · rw [dif_pos hl2, dif_pos hl2]
        · rw [dif_neg hl2, dif_neg hl2]
          congr 2
    rw [hshift, hshift]
    have hcast1 :
        Fin.cast (by rw [hv.1, hv.2]) ⟨(q.2.vertex i'.succ).val - (j.val + 1), by
          change (q.2.vertex i'.castSucc).val < j.val + 1 at hi'1
          change j.val + 1 < (q.2.vertex i'.succ).val at hi'2; omega⟩ =
        ⟨(p.2.vertex i.succ).val - (j.val + 1), by
          change (p.2.vertex i.castSucc).val < j.val + 1 at hi1
          change j.val + 1 < (p.2.vertex i.succ).val at hi2; omega⟩ := by
      ext; simp [hv.2]
    have hcast2 :
        Fin.cast (by rw [hv.1, hv.2]) ⟨(q.2.vertex i'.succ).val - (j.val + 1) - 1, by
          change (q.2.vertex i'.castSucc).val < j.val + 1 at hi'1
          change j.val + 1 < (q.2.vertex i'.succ).val at hi'2; omega⟩ =
        ⟨(p.2.vertex i.succ).val - (j.val + 1) - 1, by
          change (p.2.vertex i.castSucc).val < j.val + 1 at hi1
          change j.val + 1 < (p.2.vertex i.succ).val at hi2; omega⟩ := by
      ext; simp [hv.2]
    rw [hcast1, hcast2]
    congr 2
    ring

/-- The break set of `coordPos p` is exactly `Set.range p.2.vertex`. -/
theorem breakSet_coordPos {n : ℕ} (p : BrokenTrajectory n) (k : Fin (n + 1)) :
    k ∈ breakSet (coordPos p) ↔ BrokenAt p k := by
  by_cases h0 : k = 0
  · subst h0
    exact ⟨fun _ => ⟨0, p.2.first⟩, fun _ => zero_mem_breakSet _⟩
  · by_cases hl : k = Fin.last n
    · subst hl
      exact ⟨fun _ => ⟨Fin.last (p.1 + 1), p.2.last⟩, fun _ => last_mem_breakSet _⟩
    · have hk := k.isLt
      have hk1 : 1 ≤ k.val := by
        by_contra h; exact h0 (Fin.ext (by omega))
      have hk2 : k.val + 1 ≤ n := by
        by_contra h; exact hl (Fin.ext (by dsimp; omega))
      rw [mem_breakSet_middle_iff (coordPos p) k hk1 hk2]
      unfold coordPos
      dsimp only
      have hk_eq : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      by_cases hbr : BrokenAt p k
      · rw [dif_pos hbr]
        exact ⟨fun _ => hbr, fun _ => rfl⟩
      · rw [dif_neg hbr]
        have hlt : 1 - Real.exp _ < 1 := by linarith [Real.exp_pos (-(_ : ℝ))]
        exact ⟨fun heq => (ne_of_lt hlt heq).elim, fun h => (hbr h).elim⟩

/-- Two sequences on `Fin m` with equal consecutive differences differ by a constant. -/
theorem shift_eq_add_const_of_diff_eq {m : ℕ} (hm : 0 < m) (f g : Fin m → ℝ)
    (hdiff : ∀ r : ℕ, (hr : r + 1 < m) →
      f ⟨r + 1, hr⟩ - f ⟨r, by omega⟩ = g ⟨r + 1, hr⟩ - g ⟨r, by omega⟩) :
    ∀ r : Fin m, g r = f r + (g ⟨0, hm⟩ - f ⟨0, hm⟩) := by
  intro ⟨r, hr⟩
  induction r with
  | zero => ring
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 := hdiff r hr
    linarith

/-- For `1 ≤ n`, `ofCubePos hn (coordPos p)` is `BrokenEquiv` to `p`. -/
theorem ofCubePos_coordPos {n : ℕ} (hn : 1 ≤ n) (p : BrokenTrajectory n) :
    BrokenEquiv (ofCubePos hn (coordPos p)) p := by
  let q := ofCubePos hn (coordPos p)
  have hnc_q : ∀ i : Fin (q.1 + 1), i ∈ nonconstantPieces q := ofCubePos_all_nonconstant hn (coordPos p)
  have hmatch : ∀ i : Fin (q.1 + 1),
      ∃ j ∈ nonconstantPieces p,
        p.2.vertex j.castSucc = q.2.vertex i.castSucc ∧ p.2.vertex j.succ = q.2.vertex i.succ := by
    intro i
    have hbr_succ : BrokenAt p (q.2.vertex i.succ) :=
      (breakSet_coordPos p _).mp ((ofCubePos_range_vertex hn (coordPos p) _).mp ⟨i.succ, rfl⟩)
    have h1 : 1 ≤ (q.2.vertex i.succ).val := by
      have hlt : q.2.vertex i.castSucc < q.2.vertex i.succ :=
        lt_of_le_of_ne (q.2.ordered (Fin.castSucc_le_succ i)) (hnc_q i)
      change (q.2.vertex i.castSucc).val < (q.2.vertex i.succ).val at hlt
      omega
    obtain ⟨j, hj_nc, hj_succ⟩ := (brokenAt_iff_nonconstant_succ p _ h1).mp hbr_succ
    refine ⟨j, hj_nc, ?_, hj_succ⟩
    have hlt_j : p.2.vertex j.castSucc < q.2.vertex i.succ :=
      hj_succ ▸ lt_of_le_of_ne (p.2.ordered (Fin.castSucc_le_succ j)) hj_nc
    have hmem_j : p.2.vertex j.castSucc ∈ breakSet (coordPos p) :=
      (breakSet_coordPos p _).mpr ⟨j.castSucc, rfl⟩
    obtain ⟨r, hr⟩ := (ofCubePos_range_vertex hn (coordPos p) _).mpr hmem_j
    have hr_lt : r < i.succ := by
      by_contra hle
      exact not_lt_of_ge (q.2.ordered (not_lt.mp hle)) (hr.symm ▸ hlt_j)
    have hr_le : r ≤ i.castSucc := by
      change r.val ≤ i.val
      change r.val < i.val + 1 at hr_lt
      omega
    have hle1 : p.2.vertex j.castSucc ≤ q.2.vertex i.castSucc := hr ▸ q.2.ordered hr_le
    -- Also `q.2.vertex i.castSucc` is in `range p.2.vertex`, so cannot lie strictly between `p.2.vertex j.castSucc` and `p.2.vertex j.succ`
    have hbr_cast : BrokenAt p (q.2.vertex i.castSucc) :=
      (breakSet_coordPos p _).mp ((ofCubePos_range_vertex hn (coordPos p) _).mp ⟨i.castSucc, rfl⟩)
    obtain ⟨s, hs⟩ := hbr_cast
    have hs_lt : s < j.succ := by
      by_contra hle
      have hge := p.2.ordered (not_lt.mp hle)
      rw [hs, hj_succ] at hge
      have hlt_q : q.2.vertex i.castSucc < q.2.vertex i.succ :=
        lt_of_le_of_ne (q.2.ordered (Fin.castSucc_le_succ i)) (hnc_q i)
      exact not_lt_of_ge hge hlt_q
    have hs_le : s ≤ j.castSucc := by
      change s.val ≤ j.val
      change s.val < j.val + 1 at hs_lt
      omega
    have hle2 : q.2.vertex i.castSucc ≤ p.2.vertex j.castSucc := hs ▸ p.2.ordered hs_le
    exact le_antisymm hle1 hle2
  choose f hf_nc hf_cast hf_succ using hmatch
  have hf_strict : StrictMono f := by
    intro i₁ i₂ hlt
    by_contra hge
    have hle : f i₂ ≤ f i₁ := not_lt.mp hge
    have hle_succ : (f i₂).succ ≤ (f i₁).succ := by
      change (f i₂).val + 1 ≤ (f i₁).val + 1
      change (f i₂).val ≤ (f i₁).val at hle; omega
    have hle_v := p.2.ordered hle_succ
    rw [hf_succ i₁, hf_succ i₂] at hle_v
    have hlt_q : q.2.vertex i₁.succ < q.2.vertex i₂.succ := by
      have hle_i : i₁.succ ≤ i₂.castSucc := by
        change i₁.val + 1 ≤ i₂.val; change i₁.val < i₂.val at hlt; omega
      exact lt_of_le_of_lt (q.2.ordered hle_i)
        (lt_of_le_of_ne (q.2.ordered (Fin.castSucc_le_succ i₂)) (hnc_q i₂))
    exact not_lt_of_ge hle_v hlt_q
  have hf_surj : ∀ j ∈ nonconstantPieces p, ∃ i : Fin (q.1 + 1), f i = j := by
    intro j hj_nc
    have hbr : q.2.vertex (Fin.last (q.1 + 1)) = Fin.last n := q.2.last
    have hmem_succ : p.2.vertex j.succ ∈ breakSet (coordPos p) :=
      (breakSet_coordPos p _).mpr ⟨j.succ, rfl⟩
    obtain ⟨r, hr⟩ := (ofCubePos_range_vertex hn (coordPos p) _).mpr hmem_succ
    have hr_ne : r.val ≠ 0 := by
      intro h0
      have hr0 : r = 0 := Fin.ext h0
      rw [hr0, q.2.first] at hr
      have hlt : p.2.vertex j.castSucc < p.2.vertex j.succ :=
        lt_of_le_of_ne (p.2.ordered (Fin.castSucc_le_succ j)) hj_nc
      rw [← hr] at hlt
      exact Nat.not_lt_zero _ hlt
    let i : Fin (q.1 + 1) := ⟨r.val - 1, by have := r.isLt; omega⟩
    have hi_succ : i.succ = r := Fin.ext (by dsimp [i]; omega)
    refine ⟨i, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (f i).succ ≤ j.castSucc := by
        change (f i).val + 1 ≤ j.val; change (f i).val < j.val at hlt; omega
      have := p.2.ordered hle
      rw [hf_succ i, hi_succ, hr] at this
      have hlt_j : p.2.vertex j.castSucc < p.2.vertex j.succ :=
        lt_of_le_of_ne (p.2.ordered (Fin.castSucc_le_succ j)) hj_nc
      exact not_lt_of_ge this hlt_j
    · have hle : j.succ ≤ (f i).castSucc := by
        change j.val + 1 ≤ (f i).val; change j.val < (f i).val at hgt; omega
      have := p.2.ordered hle
      rw [← hr, ← hi_succ, ← hf_succ i] at this
      have hlt_fi : p.2.vertex (f i).castSucc < p.2.vertex (f i).succ :=
        lt_of_le_of_ne (p.2.ordered (Fin.castSucc_le_succ (f i))) (hf_nc i)
      exact not_lt_of_ge this hlt_fi
  let e : ↥(nonconstantPieces q) ≃o ↥(nonconstantPieces p) :=
    OrderIso.ofStrictMono
      (fun x => ⟨f x.val, hf_nc x.val⟩)
      (fun x y hxy => hf_strict hxy)
      (by
        rintro ⟨j, hj⟩
        obtain ⟨i, hi⟩ := hf_surj j hj
        exact ⟨⟨i, hnc_q i⟩, Subtype.ext hi⟩)
  have hshift_eq : ∀ i : Fin (q.1 + 1), ∃ c : ℝ, ∀ t, p.2.line (f i) t = q.2.line i (t + c) := by
    intro i
    have hlt_q : q.2.vertex i.castSucc < q.2.vertex i.succ :=
      lt_of_le_of_ne (q.2.ordered (Fin.castSucc_le_succ i)) (hnc_q i)
    have hpos : 0 < (q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val := by
      change (q.2.vertex i.castSucc).val < (q.2.vertex i.succ).val at hlt_q; omega
    let g_shift : Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val) → ℝ :=
      fun r => (pieceShift p (f i)).shift (Fin.cast (by rw [hf_cast i, hf_succ i]) r)
    let f_shift : Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val) → ℝ :=
      (pieceShift q i).shift
    have hdiff : ∀ r : ℕ, (hr : r + 1 < (q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val) →
        f_shift ⟨r + 1, hr⟩ - f_shift ⟨r, by omega⟩ =
        g_shift ⟨r + 1, hr⟩ - g_shift ⟨r, by omega⟩ := by
      intro r hr
      have hw := (q.2.vertex i.succ).isLt
      let k : Fin (n + 1) := ⟨(q.2.vertex i.succ).val - 1 - r, by omega⟩
      have hvk : q.2.vertex i.castSucc < k := by change (q.2.vertex i.castSucc).val < k.val; dsimp [k]; omega
      have hkw : k < q.2.vertex i.succ := by change k.val < (q.2.vertex i.succ).val; dsimp [k]; omega
      have hnb_q : ¬ BrokenAt q k := by
        intro hbr
        obtain ⟨m, hm⟩ := hbr
        have hlt1 : i.castSucc < m := by
          by_contra hle; exact not_lt_of_ge (q.2.ordered (not_lt.mp hle)) (hm ▸ hvk)
        have hlt2 : m < i.succ := by
          by_contra hle; exact not_lt_of_ge (q.2.ordered (not_lt.mp hle)) (hm ▸ hkw)
        change i.val < m.val at hlt1; change m.val < i.val + 1 at hlt2; omega
      have hnb_p : ¬ BrokenAt p k := fun hbr =>
        hnb_q ((ofCubePos_range_vertex hn (coordPos p) k).mpr ((breakSet_coordPos p k).mpr hbr))
      let j : Fin (n - 1) := ⟨k.val - 1, by dsimp [k]; omega⟩
      have hjk : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (n + 1)) = k :=
        Fin.ext (by dsimp [j, k]; omega)
      have hcoord_eq : (coordPos q).val j = (coordPos p).val j :=
        congrFun (congrArg Subtype.val (coordPos_ofCubePos hn (coordPos p))) j
      have hq_val := coordPos_of_straddling q j (hjk.symm ▸ hnb_q) i (hjk.symm ▸ hvk) (hjk.symm ▸ hkw)
      have hp_val := coordPos_of_straddling p j (hjk.symm ▸ hnb_p) (f i)
        ((hf_cast i).symm ▸ hjk.symm ▸ hvk) ((hf_succ i).symm ▸ hjk.symm ▸ hkw)
      rw [hq_val, hp_val] at hcoord_eq
      have hexp_eq : Real.exp (-_) = Real.exp (-_) := by linarith
      have hlin := neg_inj.mp (Real.exp_injective hexp_eq)
      have hr1_q : (⟨(q.2.vertex i.succ).val - (j.val + 1), by omega⟩ :
          Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val)) = ⟨r + 1, hr⟩ :=
        Fin.ext (by dsimp [j, k]; omega)
      have hr0_q : (⟨(q.2.vertex i.succ).val - (j.val + 1) - 1, by omega⟩ :
          Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val)) = ⟨r, by omega⟩ :=
        Fin.ext (by dsimp [j, k]; omega)
      have hr1_p : (⟨(p.2.vertex (f i).succ).val - (j.val + 1), by
            rw [hf_succ i]; omega⟩ :
          Fin ((p.2.vertex (f i).succ).val - (p.2.vertex (f i).castSucc).val)) =
          Fin.cast (by rw [hf_cast i, hf_succ i]) ⟨r + 1, hr⟩ :=
        Fin.ext (by dsimp [j, k]; rw [hf_succ i]; omega)
      have hr0_p : (⟨(p.2.vertex (f i).succ).val - (j.val + 1) - 1, by
            rw [hf_succ i]; omega⟩ :
          Fin ((p.2.vertex (f i).succ).val - (p.2.vertex (f i).castSucc).val)) =
          Fin.cast (by rw [hf_cast i, hf_succ i]) ⟨r, by omega⟩ :=
        Fin.ext (by dsimp [j, k]; rw [hf_succ i]; omega)
      dsimp only [f_shift, g_shift]
      rw [← hr1_q, ← hr0_q, ← hr1_p, ← hr0_p]
      exact hlin
    have hconst := shift_eq_add_const_of_diff_eq hpos f_shift g_shift hdiff
    refine ⟨g_shift ⟨0, hpos⟩ - f_shift ⟨0, hpos⟩, fun t => ?_⟩
    apply Subtype.ext
    funext l
    rw [pieceShift_spec p (f i) t l, pieceShift_spec q i (t + _) l]
    unfold faceWave
    simp only [hf_cast i, hf_succ i]
    by_cases hl1 : l.val < n - (q.2.vertex i.succ).val
    · rw [dif_pos hl1, dif_pos hl1]
    · rw [dif_neg hl1, dif_neg hl1]
      by_cases hl2 : n - (q.2.vertex i.castSucc).val ≤ l.val
      · rw [dif_pos hl2, dif_pos hl2]
      · rw [dif_neg hl2, dif_neg hl2]
        let r : Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val) :=
          ⟨l.val - (n - (q.2.vertex i.succ).val), by
            have := l.isLt; have := (q.2.vertex i.castSucc).isLt; have := (q.2.vertex i.succ).isLt; omega⟩
        have hrc := hconst r
        dsimp only [f_shift, g_shift] at hrc
        have hcast : (⟨l.val - (n - (p.2.vertex (f i).succ).val), by
              have := l.isLt; have := (p.2.vertex (f i).castSucc).isLt; have := (p.2.vertex (f i).succ).isLt
              rw [hf_cast i, hf_succ i] at *; omega⟩ :
            Fin ((p.2.vertex (f i).succ).val - (p.2.vertex (f i).castSucc).val)) =
            Fin.cast (by rw [hf_cast i, hf_succ i]) r := Fin.ext (by dsimp [r]; rw [hf_succ i])
        have harg : t + (pieceShift p (f i)).shift (Fin.cast (by rw [hf_cast i, hf_succ i]) r) =
            t + (g_shift ⟨0, hpos⟩ - f_shift ⟨0, hpos⟩) + (pieceShift q i).shift r := by
          linarith
        simpa only [hcast] using congrArg flowWave harg
  choose c hc using hshift_eq
  exact ⟨e, c, fun i hi t => hc i t⟩

theorem ofCubePos_through_iff {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n) :
    FactorsThrough (ofCubePos hn b) k ↔ b.val ⟨k.val - 1, by omega⟩ = 0 := by
  let q := ofCubePos hn b
  let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
  have hjk : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp [j]; omega)
  constructor
  · intro hft
    have hnb : ¬ BrokenAt q k := by
      intro hbr
      obtain ⟨i, _, hi_succ⟩ := (brokenAt_iff_nonconstant_succ q k hk1).mp hbr
      have hcont : Continuous (fun x : Fin n → ℝ => simplexBary x k) := by
        unfold simplexBary simplexExt
        apply Continuous.sub <;>
        · split_ifs
          · exact continuous_const
          · exact continuous_const
          · exact continuous_apply _
      have hlim : Tendsto (fun s => simplexBary (q.2.line i s).val k) atTop
          (𝓝 (simplexBary (vertexPt k) k)) := by
        rw [← hi_succ]
        exact (hcont.comp continuous_subtype_val).continuousAt.tendsto.comp (q.2.rightLimit i)
      have hlim0 : Tendsto (fun s => simplexBary (q.2.line i s).val k) atTop (𝓝 0) :=
        tendsto_const_nhds.congr (fun s => (hft i s).symm)
      have h10 := tendsto_nhds_unique hlim hlim0
      rw [simplexBary_vertexPt, if_pos rfl] at h10
      norm_num at h10
    obtain ⟨i, ⟨hi1, hi2⟩, _⟩ := exists_straddling_piece q k hk1 hk2 hnb
    have h0 := hft i 0
    rw [simplexBary_middle _ k hk1 hk2] at h0
    rw [pieceShift_spec q i 0, pieceShift_spec q i 0] at h0
    have hpair := faceWave_middle_pair (q.2.vertex i.castSucc) (q.2.vertex i.succ)
      (pieceShift q i) k hi1 hi2 0
    rw [hpair.1, hpair.2, zero_add, zero_add] at h0
    have hdiff0 : (pieceShift q i).shift ⟨(q.2.vertex i.succ).val - k.val, by
          change (q.2.vertex i.castSucc).val < k.val at hi1
          change k.val < (q.2.vertex i.succ).val at hi2; omega⟩ -
        (pieceShift q i).shift ⟨(q.2.vertex i.succ).val - k.val - 1, by
          change (q.2.vertex i.castSucc).val < k.val at hi1
          change k.val < (q.2.vertex i.succ).val at hi2; omega⟩ = 0 :=
      sub_eq_zero.mpr (flowWave_strictMono.injective (sub_eq_zero.mp h0))
    have hc := coordPos_of_straddling q j (hjk.symm ▸ hnb) i (hjk.symm ▸ hi1) (hjk.symm ▸ hi2)
    have hco : (coordPos q).val j = b.val j :=
      congrFun (congrArg Subtype.val (coordPos_ofCubePos hn b)) j
    rw [← hco, hc]
    have h1 : (⟨(q.2.vertex i.succ).val - (j.val + 1), by
          change (q.2.vertex i.castSucc).val < k.val at hi1
          change k.val < (q.2.vertex i.succ).val at hi2; dsimp [j] at *; omega⟩ :
        Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val)) =
        ⟨(q.2.vertex i.succ).val - k.val, by
          change (q.2.vertex i.castSucc).val < k.val at hi1
          change k.val < (q.2.vertex i.succ).val at hi2; omega⟩ := Fin.ext (by dsimp [j]; omega)
    have h2 : (⟨(q.2.vertex i.succ).val - (j.val + 1) - 1, by
          change (q.2.vertex i.castSucc).val < k.val at hi1
          change k.val < (q.2.vertex i.succ).val at hi2; dsimp [j] at *; omega⟩ :
        Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val)) =
        ⟨(q.2.vertex i.succ).val - k.val - 1, by
          change (q.2.vertex i.castSucc).val < k.val at hi1
          change k.val < (q.2.vertex i.succ).val at hi2; omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [h1, h2, hdiff0, neg_zero, Real.exp_zero, sub_self]
  · intro hb0 i t
    have hnb : ¬ BrokenAt q k := by
      intro hbr
      have hb1 := (mem_breakSet_middle_iff b k hk1 hk2).mp ((ofCubePos_range_vertex hn b k).mp hbr)
      linarith
    have hne_v : q.2.vertex i.castSucc ≠ k := fun h => hnb ⟨i.castSucc, h⟩
    have hne_w : q.2.vertex i.succ ≠ k := fun h => hnb ⟨i.succ, h⟩
    rw [pieceShift_spec q i t]
    rcases lt_or_gt_of_ne hne_w with hwk | hkw
    · exact simplexBary_faceWave_outside _ _ _ k hk1 hk2 (Or.inl hwk) t
    · rcases lt_or_gt_of_ne hne_v with hvk | hkv
      · rw [simplexBary_middle _ k hk1 hk2]
        have hpair := faceWave_middle_pair (q.2.vertex i.castSucc) (q.2.vertex i.succ)
          (pieceShift q i) k hvk hkw t
        rw [hpair.1, hpair.2]
        have hc := coordPos_of_straddling q j (hjk.symm ▸ hnb) i (hjk.symm ▸ hvk) (hjk.symm ▸ hkw)
        have hco : (coordPos q).val j = b.val j :=
          congrFun (congrArg Subtype.val (coordPos_ofCubePos hn b)) j
        rw [hco, hb0] at hc
        have hexp : Real.exp (-_) = 1 := by linarith
        have hdiff0 : _ = (0 : ℝ) := neg_eq_zero.mp (Real.exp_eq_one_iff.mp hexp)
        have h1 : (⟨(q.2.vertex i.succ).val - (j.val + 1), by
              change (q.2.vertex i.castSucc).val < k.val at hvk
              change k.val < (q.2.vertex i.succ).val at hkw; dsimp [j] at *; omega⟩ :
            Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val)) =
            ⟨(q.2.vertex i.succ).val - k.val, by
              change (q.2.vertex i.castSucc).val < k.val at hvk
              change k.val < (q.2.vertex i.succ).val at hkw; omega⟩ := Fin.ext (by dsimp [j]; omega)
        have h2 : (⟨(q.2.vertex i.succ).val - (j.val + 1) - 1, by
              change (q.2.vertex i.castSucc).val < k.val at hvk
              change k.val < (q.2.vertex i.succ).val at hkw; dsimp [j] at *; omega⟩ :
            Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val)) =
            ⟨(q.2.vertex i.succ).val - k.val - 1, by
              change (q.2.vertex i.castSucc).val < k.val at hvk
              change k.val < (q.2.vertex i.succ).val at hkw; omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [h1, h2] at hdiff0
        rw [sub_eq_zero.mp hdiff0, sub_self]
      · exact simplexBary_faceWave_outside _ _ _ k hk1 hk2 (Or.inr hkv) t

/-- Cube parametrization for every `n ≥ 1`. -/
def cubeParamPos {n : ℕ} (hn : 1 ≤ n) : CubeParametrization n where
  equiv := brokenEquivIsEquivalence_proved n
  ofCube := ofCubePos hn
  coord := coordPos
  coord_ofCube := coordPos_ofCubePos hn
  ofCube_coord := ofCubePos_coordPos hn
  coord_const := coordPos_const
  broken_iff b k hk1 hk2 :=
    (ofCubePos_range_vertex hn b k).trans (mem_breakSet_middle_iff b k hk1 hk2)
  through_iff := ofCubePos_through_iff hn
  homeo := by
    letI := fDeltaTopology n (fun p => (coordPos p : Fin (n - 1) → ℝ))
    letI s : Setoid (BrokenTrajectory n) := ⟨_, brokenEquivIsEquivalence_proved n⟩
    have hcont_coord : Continuous (coordPos (n := n)) :=
      continuous_induced_rng.mpr continuous_induced_dom
    have hcont_ofCube : Continuous (ofCubePos hn) := by
      refine continuous_induced_rng.mpr ?_
      have heq : (fun b : ↥(cube n) => ((coordPos (ofCubePos hn b)) : Fin (n - 1) → ℝ)) =
          Subtype.val := by
        funext b
        exact congrArg Subtype.val (coordPos_ofCubePos hn b)
      rw [heq]
      exact continuous_subtype_val
    refine ⟨{
      toFun := Quotient.lift coordPos coordPos_const
      invFun := fun b => Quotient.mk s (ofCubePos hn b)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ p => exact Quotient.sound (ofCubePos_coordPos hn p)
      right_inv := fun b => coordPos_ofCubePos hn b
      continuous_toFun := continuous_quot_lift _ hcont_coord
      continuous_invFun := continuous_quot_mk.comp hcont_ofCube
    }, fun _ => rfl⟩

theorem cubeParametrization_proved (n : ℕ) : CubeParametrizationStatement n := by
  cases n with
  | zero => exact ⟨cubeParamZero⟩
  | succ m => exact ⟨cubeParamPos (Nat.succ_pos m)⟩

end PosCase

section FaceMaps

theorem cubeProduct_mem {n : ℕ} (k : Fin (n + 1)) (b₀ : ↥(cube k.val)) (b₁ : ↥(cube (n - k.val))) :
    cubeProduct k b₀.val b₁.val ∈ cube n := by
  intro j
  unfold cubeProduct
  split_ifs
  · exact b₀.property _
  · exact ⟨zero_le_one, le_rfl⟩
  · exact b₁.property _

theorem cubeFace_mem {n : ℕ} (k : Fin (n + 1)) (hk : 1 ≤ k.val) (hk' : k.val + 1 ≤ n)
    (b : ↥(cube (n - 1))) :
    cubeFace k hk hk' b.val ∈ cube n := by
  intro j
  unfold cubeFace
  split_ifs
  · exact b.property _
  · exact ⟨le_rfl, zero_le_one⟩
  · exact b.property _

/-- Complete proof of `ImplicitAtlas.Full.HF.FaceMapsStatement`. -/
theorem faceMaps_proved (n : ℕ) : FaceMapsStatement n := by
  constructor
  · intro k P P₀ P₁
    let prod : BrokenTrajectory k.val × BrokenTrajectory (n - k.val) → BrokenTrajectory n :=
      fun p => P.ofCube ⟨cubeProduct k (P₀.coord p.1).val (P₁.coord p.2).val,
        cubeProduct_mem k (P₀.coord p.1) (P₁.coord p.2)⟩
    refine ⟨prod, ?_, ?_⟩
    · intro b₀ b₁
      dsimp only [prod]
      rw [P.coord_ofCube, P₀.coord_ofCube, P₁.coord_ofCube]
    · intro p₀ q₀ p₁ q₁ h₀ h₁
      dsimp only [prod]
      rw [P₀.coord_const p₀ q₀ h₀, P₁.coord_const p₁ q₁ h₁]
      exact P.equiv.refl _
  · intro k hk hk' P Q
    let face : BrokenTrajectory (n - 1) → BrokenTrajectory n :=
      fun p => P.ofCube ⟨cubeFace k hk hk' (Q.coord p).val, cubeFace_mem k hk hk' (Q.coord p)⟩
    refine ⟨face, ?_, ?_⟩
    · intro b
      dsimp only [face]
      rw [P.coord_ofCube, Q.coord_ofCube]
    · intro p q h
      dsimp only [face]
      rw [Q.coord_const p q h]
      exact P.equiv.refl _

end FaceMaps

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation
end
