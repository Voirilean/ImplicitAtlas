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
open scoped Classical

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
theorem simplexBary_faceWave_outside {n : ℕ} (v w : Fin (n + 1)) (hvw : v.val ≤ w.val)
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
    (_hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n) (hnb : ¬ BrokenAt p k) :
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

attribute [irreducible] pieceShift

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
      exact Fin.ext (by omega)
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
          exact Fin.ext (by omega)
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
  conv_lhs =>
    arg 1
    rw [hsucc, Finset.sum_range_succ]
  rw [add_sub_cancel_left]
  congr 1
  omega

/-- Number of interior pieces minus one for `ofCubePos`. -/
def ofCubeLen {n : ℕ} (b : ↥(cube n)) : ℕ := (breakSet b).card - 2

/-- Strictly increasing sequence of break vertices for `ofCubePos`. -/
def ofCubeVert {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) (r : Fin (ofCubeLen b + 2)) : Fin (n + 1) :=
  have hcard : 2 ≤ (breakSet b).card := two_le_card_breakSet hn b
  have hm : ofCubeLen b + 2 = (breakSet b).card := by unfold ofCubeLen; omega
  ((breakSet b).orderIsoOfFin rfl (Fin.cast hm r)).val

theorem ofCubeVert_strictMono {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) :
    StrictMono (ofCubeVert hn b) := by
  intro r₁ r₂ hr
  unfold ofCubeVert
  exact ((breakSet b).orderIsoOfFin rfl).strictMono (by exact hr)

theorem ofCubeVert_zero {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) :
    ofCubeVert hn b 0 = 0 := by
  unfold ofCubeVert
  have hcard : 2 ≤ (breakSet b).card := two_le_card_breakSet hn b
  have hm : ofCubeLen b + 2 = (breakSet b).card := by unfold ofCubeLen; omega
  let e : Fin (breakSet b).card ≃o breakSet b := (breakSet b).orderIsoOfFin rfl
  apply le_antisymm _ (Fin.zero_le _)
  have hmem : (⟨0, zero_mem_breakSet b⟩ : breakSet b) = e (e.symm ⟨0, zero_mem_breakSet b⟩) :=
    (e.apply_symm_apply _).symm
  have h0le : Fin.cast hm (0 : Fin (ofCubeLen b + 2)) ≤ e.symm ⟨0, zero_mem_breakSet b⟩ := by
    change (0 : ℕ) ≤ (e.symm ⟨0, zero_mem_breakSet b⟩).val; omega
  have := e.monotone h0le
  rw [← hmem] at this
  exact this

theorem ofCubeVert_last {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) :
    ofCubeVert hn b (Fin.last (ofCubeLen b + 1)) = Fin.last n := by
  unfold ofCubeVert
  have hcard : 2 ≤ (breakSet b).card := two_le_card_breakSet hn b
  have hm : ofCubeLen b + 2 = (breakSet b).card := by unfold ofCubeLen; omega
  let e : Fin (breakSet b).card ≃o breakSet b := (breakSet b).orderIsoOfFin rfl
  apply le_antisymm (Fin.le_last _)
  have hmem : (⟨Fin.last n, last_mem_breakSet b⟩ : breakSet b) =
      e (e.symm ⟨Fin.last n, last_mem_breakSet b⟩) :=
    (e.apply_symm_apply _).symm
  have hlelast : e.symm ⟨Fin.last n, last_mem_breakSet b⟩ ≤ Fin.cast hm (Fin.last (ofCubeLen b + 1)) := by
    change (e.symm ⟨Fin.last n, last_mem_breakSet b⟩).val ≤ ofCubeLen b + 1
    have := (e.symm ⟨Fin.last n, last_mem_breakSet b⟩).isLt
    omega
  have := e.monotone hlelast
  rw [← hmem] at this
  exact this

theorem ofCubeVert_no_middle {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) (i : Fin (ofCubeLen b + 1))
    (k : Fin (n + 1)) (h1 : (ofCubeVert hn b i.castSucc).val < k.val)
    (h2 : k.val < (ofCubeVert hn b i.succ).val) : k ∉ breakSet b := by
  intro hk
  have hcard : 2 ≤ (breakSet b).card := two_le_card_breakSet hn b
  have hm : ofCubeLen b + 2 = (breakSet b).card := by unfold ofCubeLen; omega
  let e : Fin (breakSet b).card ≃o breakSet b := (breakSet b).orderIsoOfFin rfl
  let r := e.symm ⟨k, hk⟩
  have hr_val : (e r).val = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
  have hlt1 : Fin.cast hm i.castSucc < r := by
    apply e.strictMono.lt_iff_lt.mp
    change (ofCubeVert hn b i.castSucc).val < (e r).val.val
    rw [hr_val]; exact h1
  have hlt2 : r < Fin.cast hm i.succ := by
    apply e.strictMono.lt_iff_lt.mp
    change (e r).val.val < (ofCubeVert hn b i.succ).val
    rw [hr_val]; exact h2
  change i.val < r.val at hlt1
  change r.val < i.val + 1 at hlt2
  omega

/-- Construct the canonical broken trajectory `ofCube b` for `1 ≤ n`. -/
def ofCubePos {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) : BrokenTrajectory n :=
  ⟨ofCubeLen b, {
    positive := Nat.succ_pos (ofCubeLen b)
    vertex := ofCubeVert hn b
    first := ofCubeVert_zero hn b
    last := ofCubeVert_last hn b
    ordered := (ofCubeVert_strictMono hn b).monotone
    line := fun i t =>
      ⟨faceWave (ofCubeVert hn b i.castSucc) (ofCubeVert hn b i.succ)
          (pieceShiftOfCube b _ _ (ofCubeVert_no_middle hn b i)) t,
        faceWave_mem _ _ ((ofCubeVert_strictMono hn b).monotone (Fin.castSucc_le_succ i)) _ t⟩
    smooth := fun i => faceWave_contDiff _ _ _
    flow := fun i s j =>
      faceWave_hasDerivAt _ _ ((ofCubeVert_strictMono hn b).monotone (Fin.castSucc_le_succ i)) _ s j
    leftLimit := fun i => by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro j
      exact (faceWave_tendsto _ _ ((ofCubeVert_strictMono hn b).monotone (Fin.castSucc_le_succ i)) _ j).1
    rightLimit := fun i => by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro j
      exact (faceWave_tendsto _ _ ((ofCubeVert_strictMono hn b).monotone (Fin.castSucc_le_succ i)) _ j).2
  }⟩

theorem ofCubePos_line_val {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n))
    (i : Fin ((ofCubePos hn b).1 + 1))
    (hno : ∀ k : Fin (n + 1), ((ofCubePos hn b).2.vertex i.castSucc).val < k.val →
      k.val < ((ofCubePos hn b).2.vertex i.succ).val → k ∉ breakSet b)
    (t : ℝ) (l : Fin n) :
    ((ofCubePos hn b).2.line i t).val l =
      faceWave ((ofCubePos hn b).2.vertex i.castSucc) ((ofCubePos hn b).2.vertex i.succ)
        (pieceShiftOfCube b ((ofCubePos hn b).2.vertex i.castSucc)
          ((ofCubePos hn b).2.vertex i.succ) hno) t l := rfl

theorem ofCubePos_range_vertex {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) (k : Fin (n + 1)) :
    BrokenAt (ofCubePos hn b) k ↔ k ∈ breakSet b := by
  unfold BrokenAt ofCubePos ofCubeVert
  dsimp only
  let e : Fin (breakSet b).card ≃o breakSet b := (breakSet b).orderIsoOfFin rfl
  have hm : ofCubeLen b + 2 = (breakSet b).card := by
    unfold ofCubeLen; have := two_le_card_breakSet hn b; omega
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr]
    exact (e (Fin.cast hm r)).property
  · intro hk
    let s := e.symm ⟨k, hk⟩
    refine ⟨Fin.cast hm.symm s, ?_⟩
    have hcast : Fin.cast hm (Fin.cast hm.symm s) = s := by ext; simp
    dsimp only
    rw [hcast]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)

theorem ofCubePos_all_nonconstant {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n))
    (i : Fin ((ofCubePos hn b).1 + 1)) :
    i ∈ nonconstantPieces (ofCubePos hn b) := by
  unfold nonconstantPieces ofCubePos
  dsimp only
  exact ne_of_lt (ofCubeVert_strictMono hn b (Fin.castSucc_lt_succ i))

attribute [irreducible] ofCubePos

/-- Adjacent shift gap `a(w - k) - a(w - k - 1)` for `v < k < w`. -/
def shiftGap {n : ℕ} (v w : Fin (n + 1)) (a : ShiftLine (w.val - v.val))
    (k : Fin (n + 1)) (hvk : v < k) (hkw : k < w) : ℝ :=
  a.shift ⟨w.val - k.val, by change v.val < k.val at hvk; change k.val < w.val at hkw; omega⟩ -
    a.shift ⟨w.val - k.val - 1, by change v.val < k.val at hvk; change k.val < w.val at hkw; omega⟩

theorem shiftGap_nonneg {n : ℕ} (v w : Fin (n + 1)) (a : ShiftLine (w.val - v.val))
    (k : Fin (n + 1)) (hvk : v < k) (hkw : k < w) :
    0 ≤ shiftGap v w a k hvk hkw := by
  unfold shiftGap
  apply sub_nonneg.mpr
  apply a.mono
  change w.val - k.val - 1 ≤ w.val - k.val
  omega

theorem shiftGap_congr {n : ℕ} {v w v' w' : Fin (n + 1)} (hv : v' = v) (hw : w' = w)
    (a : ShiftLine (w.val - v.val)) (b : ShiftLine (w'.val - v'.val))
    (c : ℝ) (h : ∀ r, b.shift (Fin.cast (by rw [hv, hw]) r) = a.shift r + c)
    (k : Fin (n + 1)) (hvk : v < k) (hkw : k < w) (hvk' : v' < k) (hkw' : k < w') :
    shiftGap v' w' b k hvk' hkw' = shiftGap v w a k hvk hkw := by
  subst hv; subst hw
  unfold shiftGap
  have h1 := h ⟨w'.val - k.val, by change v'.val < k.val at hvk; change k.val < w'.val at hkw; omega⟩
  have h2 := h ⟨w'.val - k.val - 1, by change v'.val < k.val at hvk; change k.val < w'.val at hkw; omega⟩
  simp only [Fin.cast_refl, id_eq] at h1 h2
  linarith only [h1, h2]

theorem shiftGap_pieceShiftOfCube {n : ℕ} (b : ↥(cube n)) (v w : Fin (n + 1))
    (hno : ∀ k : Fin (n + 1), v.val < k.val → k.val < w.val → k ∉ breakSet b)
    (k : Fin (n + 1)) (hvk : v < k) (hkw : k < w) :
    shiftGap v w (pieceShiftOfCube b v w hno) k hvk hkw = cubeGap b k.val :=
  pieceShiftOfCube_diff b v w hno k hvk hkw

theorem shiftGap_index {n : ℕ} (v w : Fin (n + 1)) (a : ShiftLine (w.val - v.val))
    (r : ℕ) (hr : r + 1 < w.val - v.val)
    (hvk : v < ⟨w.val - 1 - r, by have := w.isLt; omega⟩)
    (hkw : (⟨w.val - 1 - r, by have := w.isLt; omega⟩ : Fin (n + 1)) < w) :
    shiftGap v w a ⟨w.val - 1 - r, by have := w.isLt; omega⟩ hvk hkw =
      a.shift ⟨r + 1, hr⟩ - a.shift ⟨r, by omega⟩ := by
  unfold shiftGap
  have h1 : (⟨w.val - (w.val - 1 - r), by
        change v.val < w.val - 1 - r at hvk; change w.val - 1 - r < w.val at hkw; omega⟩ :
      Fin (w.val - v.val)) = ⟨r + 1, hr⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨w.val - (w.val - 1 - r) - 1, by
        change v.val < w.val - 1 - r at hvk; change w.val - 1 - r < w.val at hkw; omega⟩ :
      Fin (w.val - v.val)) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
  exact congrArg₂ (· - ·) (congrArg a.shift h1) (congrArg a.shift h2)

theorem shiftGap_index_cast {n : ℕ} {v w v' w' : Fin (n + 1)} (hv : v' = v) (hw : w' = w)
    (a : ShiftLine (w'.val - v'.val)) (r : ℕ) (hr : r + 1 < w.val - v.val)
    (hvk' : v' < ⟨w.val - 1 - r, by have := w.isLt; omega⟩)
    (hkw' : (⟨w.val - 1 - r, by have := w.isLt; omega⟩ : Fin (n + 1)) < w') :
    shiftGap v' w' a ⟨w.val - 1 - r, by have := w.isLt; omega⟩ hvk' hkw' =
      a.shift (Fin.cast (by rw [hv, hw]) ⟨r + 1, hr⟩) -
        a.shift (Fin.cast (by rw [hv, hw]) ⟨r, by omega⟩) := by
  subst hv; subst hw
  exact shiftGap_index v' w' a r hr hvk' hkw'

theorem simplexBary_faceWave_middle {n : ℕ} (v w : Fin (n + 1)) (a : ShiftLine (w.val - v.val))
    (k : Fin (n + 1)) (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n)
    (hvk : v < k) (hkw : k < w) (t : ℝ) :
    simplexBary (faceWave v w a t) k = 0 ↔ shiftGap v w a k hvk hkw = 0 := by
  rw [simplexBary_middle _ k hk1 hk2]
  have hpair := faceWave_middle_pair v w a k hvk hkw t
  rw [hpair.1, hpair.2]
  unfold shiftGap
  constructor
  · intro h
    have heq := flowWave_strictMono.injective (sub_eq_zero.mp h)
    linarith only [heq]
  · intro h
    have heq : a.shift ⟨w.val - k.val, by change v.val < k.val at hvk; change k.val < w.val at hkw; omega⟩ =
        a.shift ⟨w.val - k.val - 1, by change v.val < k.val at hvk; change k.val < w.val at hkw; omega⟩ :=
      sub_eq_zero.mp h
    rw [heq, sub_self]

theorem faceWave_eq_of_const_shift {n : ℕ} {v w v' w' : Fin (n + 1)}
    (hv : v' = v) (hw : w' = w)
    (a : ShiftLine (w.val - v.val)) (b : ShiftLine (w'.val - v'.val))
    (c : ℝ) (h : ∀ r, b.shift (Fin.cast (by rw [hv, hw]) r) = a.shift r + c) (t : ℝ) (l : Fin n) :
    faceWave v' w' b t l = faceWave v w a (t + c) l := by
  subst hv; subst hw
  unfold faceWave
  split_ifs with hl1 hl2
  · rfl
  · rfl
  · congr 1
    have hl := l.isLt; have hv' := v'.isLt; have hw' := w'.isLt
    have hr := h ⟨l.val - (n - w'.val), by omega⟩
    simp only [Fin.cast_refl, id_eq] at hr
    linarith only [hr]

attribute [irreducible] shiftGap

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
      1 - Real.exp (-shiftGap _ _ (pieceShift p i) k hi.1 hi.2),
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
      have hΔ : 0 ≤ shiftGap _ _ (pieceShift p i) k hi.1 hi.2 :=
        shiftGap_nonneg _ _ _ _ _ _
      have hexp_pos : 0 < Real.exp (-shiftGap _ _ (pieceShift p i) k hi.1 hi.2) := Real.exp_pos _
      have hexp_le : Real.exp (-shiftGap _ _ (pieceShift p i) k hi.1 hi.2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΔ)
      constructor <;> linarith only [hexp_pos, hexp_le]⟩

/-- Evaluate `coordPos p` at a non-broken middle vertex `k` using any straddling piece `i`. -/
theorem coordPos_of_straddling {n : ℕ} (p : BrokenTrajectory n) (j : Fin (n - 1))
    (k : Fin (n + 1)) (hk : k.val = j.val + 1)
    (hnb : ¬ BrokenAt p k)
    (i : Fin (p.1 + 1)) (h1 : p.2.vertex i.castSucc < k) (h2 : k < p.2.vertex i.succ) :
    (coordPos p).val j = 1 - Real.exp (-shiftGap _ _ (pieceShift p i) k h1 h2) := by
  have hltj : j.val + 1 < n + 1 := by clear k hk hnb h1 h2; have := j.isLt; omega
  obtain rfl : k = ⟨j.val + 1, hltj⟩ := Fin.ext hk
  unfold coordPos
  dsimp only
  rw [dif_neg hnb]
  have hk1 : 1 ≤ j.val + 1 := by omega
  have hk2 : j.val + 1 + 1 ≤ n := by have := j.isLt; omega
  have hi_eq : Classical.choose (exists_straddling_piece p ⟨j.val + 1, hltj⟩ hk1 hk2 hnb) = i :=
    ((Classical.choose_spec (exists_straddling_piece p ⟨j.val + 1, hltj⟩ hk1 hk2 hnb)).2 i ⟨h1, h2⟩).symm
  have hgap : ∀ (i₁ i₂ : Fin (p.1 + 1)) (hi : i₁ = i₂)
      (h1a : p.2.vertex i₁.castSucc < ⟨j.val + 1, hltj⟩) (h2a : ⟨j.val + 1, hltj⟩ < p.2.vertex i₁.succ)
      (h1b : p.2.vertex i₂.castSucc < ⟨j.val + 1, hltj⟩) (h2b : ⟨j.val + 1, hltj⟩ < p.2.vertex i₂.succ),
      shiftGap _ _ (pieceShift p i₁) ⟨j.val + 1, hltj⟩ h1a h2a =
        shiftGap _ _ (pieceShift p i₂) ⟨j.val + 1, hltj⟩ h1b h2b := by
    rintro _ _ rfl _ _ _ _; rfl
  congr 2
  exact congrArg Neg.neg (hgap _ _ hi_eq _ _ h1 h2)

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
    rw [coordPos_of_straddling (ofCubePos hn b) j k rfl hbr i hi1 hi2]
    have hnot : k ∉ breakSet b := fun hm => hbr ((ofCubePos_range_vertex hn b k).mpr hm)
    have hne1 : b.val j ≠ 1 := fun heq => hnot ((mem_breakSet_middle_iff b k hk1 hk2).mpr heq)
    have hlt1 : b.val j < 1 := lt_of_le_of_ne (b.property j).2 hne1
    have hno_i : ∀ k' : Fin (n + 1), ((ofCubePos hn b).2.vertex i.castSucc).val < k'.val →
        k'.val < ((ofCubePos hn b).2.vertex i.succ).val → k' ∉ breakSet b := by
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
      omega
    have hshift : ∀ r, (pieceShift (ofCubePos hn b) i).shift r =
        (pieceShiftOfCube b ((ofCubePos hn b).2.vertex i.castSucc)
          ((ofCubePos hn b).2.vertex i.succ) hno_i).shift r + 0 := by
      apply pieceShift_eq_of_faceWave
      intro t l
      rw [add_zero]
      exact ofCubePos_line_val hn b i hno_i t l
    have hgap : shiftGap _ _ (pieceShift (ofCubePos hn b) i) k hi1 hi2 =
        shiftGap _ _ (pieceShiftOfCube b _ _ hno_i) k hi1 hi2 :=
      shiftGap_congr rfl rfl _ _ 0 (fun r => hshift r) k hi1 hi2 hi1 hi2
    rw [hgap, shiftGap_pieceShiftOfCube]
    unfold cubeGap
    rw [dif_pos ⟨hk1, hk2⟩]
    have hj_eq : (⟨k.val - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
    rw [hj_eq, neg_neg, Real.exp_log (sub_pos.mpr hlt1), sub_sub_cancel]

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
    rw [coordPos_of_straddling p j k rfl hbr i hi1 hi2,
      coordPos_of_straddling q j k rfl hbrq i' hi'1 hi'2]
    have hshift : ∀ r, (pieceShift q i').shift r =
        (pieceShift p i).shift (Fin.cast (by rw [hv.1, hv.2]) r) + c i := by
      let a' : ShiftLine ((q.2.vertex i'.succ).val - (q.2.vertex i'.castSucc).val) :=
        { shift := fun r => (pieceShift p i).shift (Fin.cast (by rw [hv.1, hv.2]) r)
          mono := fun r₁ r₂ hr => (pieceShift p i).mono hr }
      apply pieceShift_eq_of_faceWave q i' a' (c i)
      intro t l
      rw [hc i hi_nc t, pieceShift_spec p i (t + c i) l]
      have hfw := faceWave_eq_of_const_shift hv.1.symm hv.2.symm a' (pieceShift p i) 0
        (fun r => by dsimp [a']; rw [add_zero]) (t + c i) l
      rwa [add_zero] at hfw
    have hgap : shiftGap _ _ (pieceShift q i') k hi'1 hi'2 =
        shiftGap _ _ (pieceShift p i) k hi1 hi2 :=
      shiftGap_congr hv.1 hv.2 (pieceShift p i) (pieceShift q i') (c i)
        (fun r => by
          have hs := hshift (Fin.cast (by rw [hv.1, hv.2]) r)
          simp only [Fin.cast_trans, Fin.cast_refl, id_eq] at hs
          exact hs) k hi1 hi2 hi'1 hi'2
    rw [hgap]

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
        by_contra h; exact h0 (Fin.ext (show k.val = 0 by omega))
      have hk2 : k.val + 1 ≤ n := by
        by_contra h; exact hl (Fin.ext (show k.val = n by omega))
      rw [mem_breakSet_middle_iff (coordPos p) k hk1 hk2]
      unfold coordPos
      dsimp only
      have hk_eq : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
      have hbr_iff : BrokenAt p ⟨k.val - 1 + 1, by omega⟩ ↔ BrokenAt p k := by rw [hk_eq]
      by_cases hbr : BrokenAt p ⟨k.val - 1 + 1, by omega⟩
      · rw [dif_pos hbr]
        exact ⟨fun _ => hbr_iff.mp hbr, fun _ => rfl⟩
      · rw [dif_neg hbr]
        have hlt : ∀ x : ℝ, 1 - Real.exp x < 1 := fun x => by linarith only [Real.exp_pos x]
        exact ⟨fun heq => (ne_of_lt (hlt _) heq).elim, fun h => (hbr (hbr_iff.mpr h)).elim⟩

attribute [irreducible] coordPos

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

private theorem piece_translate_of_coord_eq {n : ℕ} (p q : BrokenTrajectory n)
    (hcoord : coordPos q = coordPos p)
    (hbr_iff : ∀ k, BrokenAt q k ↔ BrokenAt p k)
    (i : Fin (q.1 + 1)) (fi : Fin (p.1 + 1))
    (hnc : q.2.vertex i.castSucc ≠ q.2.vertex i.succ)
    (hcast : p.2.vertex fi.castSucc = q.2.vertex i.castSucc)
    (hsucc : p.2.vertex fi.succ = q.2.vertex i.succ) :
    ∃ c : ℝ, ∀ t, p.2.line fi t = q.2.line i (t + c) := by
  have hlt_q : q.2.vertex i.castSucc < q.2.vertex i.succ :=
    lt_of_le_of_ne (q.2.ordered (Fin.castSucc_le_succ i)) hnc
  have hpos : 0 < (q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val := by
    change (q.2.vertex i.castSucc).val < (q.2.vertex i.succ).val at hlt_q; omega
  let g_shift : Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val) → ℝ :=
    fun r => (pieceShift p fi).shift (Fin.cast (by rw [hcast, hsucc]) r)
  let f_shift : Fin ((q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val) → ℝ :=
    (pieceShift q i).shift
  have hdiff : ∀ r : ℕ, (hr : r + 1 < (q.2.vertex i.succ).val - (q.2.vertex i.castSucc).val) →
      f_shift ⟨r + 1, hr⟩ - f_shift ⟨r, by omega⟩ =
      g_shift ⟨r + 1, hr⟩ - g_shift ⟨r, by omega⟩ := by
    intro r hr
    have hw := (q.2.vertex i.succ).isLt
    let k : Fin (n + 1) := ⟨(q.2.vertex i.succ).val - 1 - r, by omega⟩
    have hvk : q.2.vertex i.castSucc < k := by
      change (q.2.vertex i.castSucc).val < k.val; dsimp [k]; omega
    have hkw : k < q.2.vertex i.succ := by
      change k.val < (q.2.vertex i.succ).val; dsimp [k]; omega
    have hvk_p : p.2.vertex fi.castSucc < k := by rw [hcast]; exact hvk
    have hkw_p : k < p.2.vertex fi.succ := by rw [hsucc]; exact hkw
    have hnb_q : ¬ BrokenAt q k := by
      intro hbr
      obtain ⟨m, hm⟩ := hbr
      have hlt1 : i.castSucc < m := by
        by_contra hle; exact not_lt_of_ge (q.2.ordered (not_lt.mp hle)) (hm ▸ hvk)
      have hlt2 : m < i.succ := by
        by_contra hle; exact not_lt_of_ge (q.2.ordered (not_lt.mp hle)) (hm ▸ hkw)
      change i.val < m.val at hlt1; change m.val < i.val + 1 at hlt2; omega
    have hnb_p : ¬ BrokenAt p k := fun hbr => hnb_q ((hbr_iff k).mpr hbr)
    let j : Fin (n - 1) := ⟨k.val - 1, by dsimp [k]; omega⟩
    have hjk : k.val = j.val + 1 := by dsimp [j, k]; omega
    have hcoord_eq : (coordPos q).val j = (coordPos p).val j :=
      congrFun (congrArg Subtype.val hcoord) j
    have hq_val := coordPos_of_straddling q j k hjk hnb_q i hvk hkw
    have hp_val := coordPos_of_straddling p j k hjk hnb_p fi hvk_p hkw_p
    rw [hq_val, hp_val] at hcoord_eq
    have hgap_eq : shiftGap _ _ (pieceShift q i) k hvk hkw =
        shiftGap _ _ (pieceShift p fi) k hvk_p hkw_p := by
      have hexp_eq : Real.exp (-shiftGap _ _ (pieceShift q i) k hvk hkw) =
          Real.exp (-shiftGap _ _ (pieceShift p fi) k hvk_p hkw_p) := by
        linarith only [hcoord_eq]
      exact neg_inj.mp (Real.exp_injective hexp_eq)
    rw [shiftGap_index _ _ (pieceShift q i) r hr hvk hkw,
      shiftGap_index_cast hcast hsucc (pieceShift p fi) r hr hvk_p hkw_p] at hgap_eq
    exact hgap_eq
  have hconst := shift_eq_add_const_of_diff_eq hpos f_shift g_shift hdiff
  refine ⟨g_shift ⟨0, hpos⟩ - f_shift ⟨0, hpos⟩, fun t => ?_⟩
  apply Subtype.ext
  funext l
  rw [pieceShift_spec p fi t l, pieceShift_spec q i (t + _) l]
  exact faceWave_eq_of_const_shift hcast hsucc (pieceShift q i) (pieceShift p fi)
    (g_shift ⟨0, hpos⟩ - f_shift ⟨0, hpos⟩) hconst t l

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
    have hrlt : r.val < q.1 + 2 := r.isLt
    let i : Fin (q.1 + 1) := ⟨r.val - 1, by omega⟩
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
    { toEquiv := Equiv.ofBijective (fun x => ⟨f x.val, hf_nc x.val⟩)
        ⟨fun x y hxy => Subtype.ext (hf_strict.injective (congrArg Subtype.val hxy)),
         fun ⟨j, hj⟩ => let ⟨i, hi⟩ := hf_surj j hj; ⟨⟨i, hnc_q i⟩, Subtype.ext hi⟩⟩
      map_rel_iff' := fun {x y} => hf_strict.le_iff_le }
  have hbr_iff : ∀ k, BrokenAt q k ↔ BrokenAt p k := fun k =>
    (ofCubePos_range_vertex hn (coordPos p) k).trans (breakSet_coordPos p k)
  have hshift_eq : ∀ i : Fin (q.1 + 1), ∃ c : ℝ, ∀ t, p.2.line (f i) t = q.2.line i (t + c) :=
    fun i => piece_translate_of_coord_eq p q (coordPos_ofCubePos hn (coordPos p)) hbr_iff
      i (f i) (hnc_q i) (hf_cast i) (hf_succ i)
  choose c hc using hshift_eq
  exact ⟨e, c, fun i hi t => hc i t⟩

theorem ofCubePos_through_iff {n : ℕ} (hn : 1 ≤ n) (b : ↥(cube n)) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) (hk2 : k.val + 1 ≤ n) :
    FactorsThrough (ofCubePos hn b) k ↔ b.val ⟨k.val - 1, by omega⟩ = 0 := by
  let q := ofCubePos hn b
  let j : Fin (n - 1) := ⟨k.val - 1, by omega⟩
  have hjk : k.val = j.val + 1 := by dsimp [j]; omega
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
        have ht := (hcont.comp continuous_subtype_val).continuousAt.tendsto.comp (q.2.rightLimit i)
        simpa only [Function.comp_def, hi_succ, vertexPt] using ht
      have hlim0 : Tendsto (fun s => simplexBary (q.2.line i s).val k) atTop (𝓝 0) :=
        tendsto_const_nhds.congr (fun s => (hft i s).symm)
      have h10 := tendsto_nhds_unique hlim hlim0
      rw [simplexBary_vertexPt, if_pos rfl] at h10
      norm_num at h10
    obtain ⟨i, ⟨hi1, hi2⟩, _⟩ := exists_straddling_piece q k hk1 hk2 hnb
    have h0 := hft i 0
    have hline0 : (q.2.line i 0).val = faceWave (q.2.vertex i.castSucc) (q.2.vertex i.succ)
        (pieceShift q i) 0 := funext fun l => pieceShift_spec q i 0 l
    rw [hline0] at h0
    have hgap0 : shiftGap _ _ (pieceShift q i) k hi1 hi2 = 0 :=
      (simplexBary_faceWave_middle _ _ _ k hk1 hk2 hi1 hi2 0).mp h0
    have hc := coordPos_of_straddling q j k hjk hnb i hi1 hi2
    have hco : (coordPos q).val j = b.val j :=
      congrFun (congrArg Subtype.val (coordPos_ofCubePos hn b)) j
    rw [← hco, hc, hgap0, neg_zero, Real.exp_zero, sub_self]
  · intro hb0 i t
    have hnb : ¬ BrokenAt q k := by
      intro hbr
      have hb1 := (mem_breakSet_middle_iff b k hk1 hk2).mp ((ofCubePos_range_vertex hn b k).mp hbr)
      linarith only [hb0, hb1]
    have hne_v : q.2.vertex i.castSucc ≠ k := fun h => hnb ⟨i.castSucc, h⟩
    have hne_w : q.2.vertex i.succ ≠ k := fun h => hnb ⟨i.succ, h⟩
    have hlinet : (q.2.line i t).val = faceWave (q.2.vertex i.castSucc) (q.2.vertex i.succ)
        (pieceShift q i) t := funext fun l => pieceShift_spec q i t l
    rw [hlinet]
    rcases lt_or_gt_of_ne hne_w with hwk | hkw
    · exact simplexBary_faceWave_outside _ _ (q.2.ordered (Fin.castSucc_le_succ i)) _ k hk1 hk2 (Or.inl hwk) t
    · rcases lt_or_gt_of_ne hne_v with hvk | hkv
      · rw [simplexBary_faceWave_middle _ _ _ k hk1 hk2 hvk hkw t]
        have hc := coordPos_of_straddling q j k hjk hnb i hvk hkw
        have hco : (coordPos q).val j = b.val j :=
          congrFun (congrArg Subtype.val (coordPos_ofCubePos hn b)) j
        rw [hco, hb0] at hc
        have hexp : Real.exp (-shiftGap _ _ (pieceShift q i) k hvk hkw) = 1 := by linarith only [hc]
        exact neg_eq_zero.mp (Real.exp_injective (hexp.trans Real.exp_zero.symm))
      · exact simplexBary_faceWave_outside _ _ (q.2.ordered (Fin.castSucc_le_succ i)) _ k hk1 hk2 (Or.inr hkv) t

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
      have heq : ((fun p => ((coordPos p) : Fin (n - 1) → ℝ)) ∘ ofCubePos hn) =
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

