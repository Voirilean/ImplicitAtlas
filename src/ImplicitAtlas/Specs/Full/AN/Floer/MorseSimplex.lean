import Mathlib

/-! Pardon, Definitions 10.1.4, 10.2.2(ii) and Appendix C.1(ii). -/

noncomputable section
open Filter Topology
namespace ImplicitAtlas.Full.AN

/-- Ordered coordinates (10.1.1), with the redundant initial zero suppressed. -/
def floerSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  { x | Monotone x ∧ ∀ j, 0 ≤ x j ∧ x j ≤ 1 }

abbrev FloerSimplex (n : ℕ) := ↥(floerSimplex n)

namespace FloerSimplex

variable {m n : ℕ}

/-- The last i entries are one. Index j in Lean denotes coordinate j+1 in the paper. -/
def vertex (i : Fin (n + 1)) : FloerSimplex n :=
  ⟨fun j => if n ≤ j.val + i.val then 1 else 0, by
    constructor
    · intro j l h
      change j.val ≤ l.val at h
      dsimp
      split_ifs <;> first | norm_num1; done | omega
    · intro j
      dsimp
      split <;> norm_num⟩

/-- Tail sum of barycentric coordinates starting at vertex r. -/
def tail (x : FloerSimplex m) (r : Fin (m + 1)) : ℝ :=
  if h : r.val = 0 then 1 else x.val ⟨m - r.val, by omega⟩

theorem tail_bounds (x : FloerSimplex m) (r : Fin (m + 1)) :
    0 ≤ tail x r ∧ tail x r ≤ 1 := by
  unfold tail
  split
  · norm_num
  · exact x.property.2 _

theorem tail_anti (x : FloerSimplex m) : Antitone (tail x) := by
  intro r t h
  change r.val ≤ t.val at h
  unfold tail
  split_ifs
  · exact le_rfl
  · omega
  · exact (x.property.2 _).2
  · apply x.property.1
    change m - t.val ≤ m - r.val
    omega

/-- Ordered faces [i₀,...,iₘ] are precisely strictly increasing lists of vertices. -/
abbrev Face (m n : ℕ) := Fin (m + 1) ↪o Fin (n + 1)

/-- The j-th coordinate collects the mass of vertices e(r) ≥ n-j.
The maximum selects the first such tail, with zero for an empty tail. -/
def faceMap (e : Face m n) (x : FloerSimplex m) : FloerSimplex n :=
  ⟨fun j => Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (m + 1) =>
    if n ≤ j.val + (e r).val then tail x r else 0), by
    constructor
    · intro j l h
      change j.val ≤ l.val at h
      apply Finset.sup'_le
      intro r hr
      refine le_trans ?_ (Finset.le_sup' _ hr)
      dsimp
      split_ifs <;> first | exact le_rfl | exact (tail_bounds x r).1 | omega
    · intro j
      constructor
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (m + 1))))
        dsimp
        split <;> first | exact le_rfl | exact (tail_bounds x _).1
      · apply Finset.sup'_le
        intro r _
        dsimp
        split <;> first | exact zero_le_one | exact (tail_bounds x r).2⟩

theorem faceMap_tail (e : Face m n) (x : FloerSimplex m) (r : Fin (m + 1)) :
    tail (faceMap e x) (e r) = tail x r := by
  by_cases h : (e r).val = 0
  · have hr : r.val = 0 := by
      by_contra hn
      have hlt := e.strictMono (show (0 : Fin (m+1)) < r from Nat.pos_of_ne_zero hn)
      change (e 0).val < (e r).val at hlt
      omega
    simp [tail, h, hr]
  rw [tail, dif_neg h]
  simp only [faceMap]
  apply le_antisymm
  · apply Finset.sup'_le
    intro t _
    dsimp
    split
    · apply tail_anti x
      apply e.le_iff_le.mp
      change (e r).val ≤ (e t).val
      omega
    · exact (tail_bounds x r).1
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ r))
    dsimp
    rw [if_pos (by omega)]

/-- The actual inclusion of an ordered face. -/
def faceInclusion (e : Face m n) : FloerSimplex m ↪ FloerSimplex n where
  toFun := faceMap e
  inj' := by
    intro x y h
    apply Subtype.ext
    funext i
    let r : Fin (m+1) := ⟨m-i.val, by omega⟩
    have hr : r.val ≠ 0 := by dsimp [r]; omega
    have hi : (⟨m-r.val, by omega⟩ : Fin m) = i := by
      apply Fin.ext
      dsimp [r]
      omega
    have ht := (faceMap_tail e x r).symm.trans ((congrArg (fun z => tail z (e r)) h).trans
      (faceMap_tail e y r))
    simpa only [tail, dif_neg hr, hi] using ht

theorem tail_vertex (v r : Fin (m+1)) : tail (vertex v) r = if r ≤ v then 1 else 0 := by
  unfold tail
  split
  · rw [if_pos (by change r.val ≤ v.val; omega)]
  · simp only [vertex]
    split_ifs <;> first | rfl | omega

/-- Face inclusions carry each vertex to the one specified by the order embedding. -/
@[simp] theorem faceInclusion_vertex (e : Face m n) (v : Fin (m+1)) :
    faceInclusion e (vertex v) = vertex (e v) := by
  apply Subtype.ext
  funext j
  change (faceMap e (vertex v)).val j = if n ≤ j.val + (e v).val then 1 else 0
  simp only [faceMap]
  apply le_antisymm
  · apply Finset.sup'_le
    intro r _
    have h : r ≤ v → (e r).val ≤ (e v).val := fun hr => e.monotone hr
    try dsimp
    rw [tail_vertex]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ v))
    try dsimp
    rw [tail_vertex]
    simp

def potential (x : Fin n → ℝ) : ℝ := ∑ i, Real.cos (Real.pi * x i)

/-- The positive sign is the convention of the displayed equation (10.1.2). -/
def velocity (x : Fin n → ℝ) (i : Fin n) : ℝ := Real.pi * Real.sin (Real.pi * x i)

end FloerSimplex

/-- Parameterized broken trajectory from vertex zero to n, including constant pieces. -/
structure FloerMorsePath (n k : ℕ) where
  positive : 0 < k
  vertex : Fin (k+1) → Fin (n+1)
  first : vertex 0 = 0
  last : vertex (Fin.last k) = Fin.last n
  ordered : Monotone vertex
  line : Fin k → ℝ → FloerSimplex n
  smooth : ∀ i, ContDiff ℝ ⊤ (fun s => (line i s).val)
  flow : ∀ i s j, HasDerivAt (fun t => (line i t).val j)
    (FloerSimplex.velocity (line i s).val j) s
  leftLimit : ∀ i, Tendsto (line i) atBot (𝓝 (FloerSimplex.vertex (vertex i.castSucc)))
  rightLimit : ∀ i, Tendsto (line i) atTop (𝓝 (FloerSimplex.vertex (vertex i.succ)))

namespace FloerMorsePath
variable {n k : ℕ} (p : FloerMorsePath n k)

/-- The index set for the product of transverse slices on p. 168. -/
abbrev Nonconstant := { i : Fin k // ∃ s t, p.line i s ≠ p.line i t }

def faceDim (i : Fin k) : ℕ := (p.vertex i.succ).val - (p.vertex i.castSucc).val

/-- Consecutive face [vᵢ,...,vᵢ₊₁], a point when the vertices coincide. -/
def segmentFace (i : Fin k) : FloerSimplex.Face (p.faceDim i) n :=
  OrderEmbedding.ofStrictMono
    (fun j : Fin (p.faceDim i + 1) =>
      (⟨(p.vertex i.castSucc).val + j.val, by
        have h := j.isLt
        unfold faceDim at h
        omega⟩ : Fin (n+1))) (by
      intro a b hab
      exact Nat.add_lt_add_left hab _)

def segmentSimplex (i : Fin k) : Set (FloerSimplex n) :=
  Set.range (FloerSimplex.faceInclusion (p.segmentFace i))

end FloerMorsePath
end ImplicitAtlas.Full.AN
end
