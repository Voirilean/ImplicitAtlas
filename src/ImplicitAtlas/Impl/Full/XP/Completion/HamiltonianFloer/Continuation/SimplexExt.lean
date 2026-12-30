import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.Simplex
import ImplicitAtlas.Impl.Full.HF.SpecRegression.Statements

/-!
# Smooth affine extension of compatible simplicial spheres on `ℝ^{n+2}`

Given a compatible family of functions `F : Fin (n + 3) → (Fin (n + 1) → ℝ) → W` into any real
vector space `W`, we construct a global extension `sphereExt F : (Fin (n + 2) → ℝ) → W` via
local inclusion–exclusion on each coordinate chart `{λ_k ≠ 0}` glued by a `C^∞` partition of unity
`facePartition n k` that vanishes in a neighborhood of `{λ_k = 0}`.

The extension:
1. Is a finite sum of `C^∞` real-valued weights times `F i ∘ simplexMap φ`, hence inherits joint
   smoothness on arbitrary manifolds.
2. Restricts on every face hyperplane `simplexMap (skip j)` (all of `ℝ^{n+1}`) to `F j`.
3. Preserves `ConstantNearVertices`.
-/

noncomputable section

open scoped ContDiff BigOperators Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.HF.SpecRegression (skip_eq_succAbove skip_comm)

section SmoothSimplexMaps

theorem contDiff_simplexExt {m : ℕ} (t : Fin (m + 2)) :
    ContDiff ℝ ∞ (fun x : Fin m → ℝ => simplexExt x t) := by
  unfold simplexExt
  split_ifs
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_apply ℝ ℝ _

theorem contDiff_simplexBary {m : ℕ} (r : Fin (m + 1)) :
    ContDiff ℝ ∞ (fun x : Fin m → ℝ => simplexBary x r) :=
  (contDiff_simplexExt _).sub (contDiff_simplexExt _)

theorem contDiff_simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    ContDiff ℝ ∞ (simplexMap f) := by
  rw [contDiff_pi]
  intro j
  unfold simplexMap
  refine ContDiff.sum fun r _ => ?_
  split_ifs
  · exact contDiff_simplexBary r
  · exact contDiff_const

theorem continuous_simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    Continuous (simplexMap f) :=
  (contDiff_simplexMap f).continuous

theorem continuous_simplexBary {m : ℕ} (r : Fin (m + 1)) :
    Continuous (fun x : Fin m → ℝ => simplexBary x r) :=
  (contDiff_simplexBary r).continuous

end SmoothSimplexMaps

section SmoothCutoffs

/-- A `C^∞` bump around `0` with inner radius `rIn` and outer radius `rOut`. -/
def zeroBump (rIn rOut : ℝ) (hrIn : 0 < rIn) (hIO : rIn < rOut) : ContDiffBump (0 : ℝ) where
  rIn := rIn
  rOut := rOut
  rIn_pos := hrIn
  rIn_lt_rOut := hIO

/-- A `C^∞` cutoff `ℝ → ℝ` with values in `[0, 1]`, equal to `0` for `|t| ≤ rIn` and `1` for
`|t| ≥ rOut`. -/
def outerCutoff (rIn rOut : ℝ) (hrIn : 0 < rIn) (hIO : rIn < rOut) (t : ℝ) : ℝ :=
  1 - zeroBump rIn rOut hrIn hIO t

theorem contDiff_outerCutoff (rIn rOut : ℝ) (hrIn : 0 < rIn) (hIO : rIn < rOut) :
    ContDiff ℝ ∞ (outerCutoff rIn rOut hrIn hIO) :=
  contDiff_const.sub (zeroBump rIn rOut hrIn hIO).contDiff

theorem outerCutoff_nonneg (rIn rOut : ℝ) (hrIn : 0 < rIn) (hIO : rIn < rOut) (t : ℝ) :
    0 ≤ outerCutoff rIn rOut hrIn hIO t := by
  unfold outerCutoff
  linarith [(zeroBump rIn rOut hrIn hIO).le_one (x := t)]

theorem outerCutoff_le_one (rIn rOut : ℝ) (hrIn : 0 < rIn) (hIO : rIn < rOut) (t : ℝ) :
    outerCutoff rIn rOut hrIn hIO t ≤ 1 := by
  unfold outerCutoff
  linarith [(zeroBump rIn rOut hrIn hIO).nonneg (x := t)]

theorem outerCutoff_eq_zero (rIn rOut : ℝ) (hrIn : 0 < rIn) (hIO : rIn < rOut) {t : ℝ}
    (ht : |t| ≤ rIn) : outerCutoff rIn rOut hrIn hIO t = 0 := by
  unfold outerCutoff
  have hmem : t ∈ Metric.closedBall (0 : ℝ) (zeroBump rIn rOut hrIn hIO).rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, zeroBump] using ht
  rw [(zeroBump rIn rOut hrIn hIO).one_of_mem_closedBall hmem, sub_self]

theorem outerCutoff_eq_one (rIn rOut : ℝ) (hrIn : 0 < rIn) (hIO : rIn < rOut) {t : ℝ}
    (ht : rOut ≤ |t|) : outerCutoff rIn rOut hrIn hIO t = 1 := by
  unfold outerCutoff
  have hdist : (zeroBump rIn rOut hrIn hIO).rOut ≤ dist t 0 := by
    simpa [Real.dist_eq, zeroBump] using ht
  rw [(zeroBump rIn rOut hrIn hIO).zero_of_le_dist hdist, sub_zero]

/-- A `C^∞` step function `ℝ → ℝ` equal to `0` on `(-∞, 1/3]` and `1` on `[2/3, ∞)`. -/
def edgeStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
  outerCutoff (1 / 3) (2 / 3) (by norm_num) (by norm_num) t

theorem edgeStep_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : edgeStep t = 0 := by
  unfold edgeStep
  split_ifs with h0
  · rfl
  · push_neg at h0
    exact outerCutoff_eq_zero _ _ _ _ (by rw [abs_of_pos h0]; exact ht)

theorem edgeStep_eq_one {t : ℝ} (ht : 2 / 3 ≤ t) : edgeStep t = 1 := by
  unfold edgeStep
  have h0 : ¬ (t ≤ 0) := by linarith
  rw [if_neg h0]
  exact outerCutoff_eq_one _ _ _ _ (by rw [abs_of_pos (by linarith)]; exact ht)

theorem contDiff_edgeStep : ContDiff ℝ ∞ edgeStep := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  by_cases ht : t₀ < 1 / 4
  · have hev : edgeStep =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with t ht'
      have ht'' : t < 1 / 4 := ht'
      exact edgeStep_eq_zero (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push_neg at ht
    have hpos : 0 < t₀ := by linarith
    have hev : edgeStep =ᶠ[𝓝 t₀] outerCutoff (1 / 3) (2 / 3) (by norm_num) (by norm_num) := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht'
      unfold edgeStep
      rw [if_neg (not_le.mpr ht')]
    exact (contDiff_outerCutoff _ _ _ _).contDiffAt.congr_of_eventuallyEq hev

/-- Smooth partition of unity on `ℝ^{n+2}` indexed by `k : Fin (n + 3)`, where `facePartition n k y`
vanishes whenever `|simplexBary y k| ≤ 1 / (3 * (n + 3))`. -/
def faceWeight (n : ℕ) (k : Fin (n + 3)) (y : Fin (n + 2) → ℝ) : ℝ :=
  outerCutoff (1 / (3 * ((n + 3 : ℕ) : ℝ))) (2 / (3 * ((n + 3 : ℕ) : ℝ)))
    (by positivity) (by
      have hpos : (0 : ℝ) < 3 * ((n + 3 : ℕ) : ℝ) := by positivity
      exact div_lt_div_of_pos_right (by norm_num) hpos)
    (simplexBary y k)

theorem contDiff_faceWeight (n : ℕ) (k : Fin (n + 3)) :
    ContDiff ℝ ∞ (faceWeight n k) :=
  (contDiff_outerCutoff _ _ _ _).comp (contDiff_simplexBary k)

theorem faceWeight_nonneg (n : ℕ) (k : Fin (n + 3)) (y : Fin (n + 2) → ℝ) :
    0 ≤ faceWeight n k y :=
  outerCutoff_nonneg _ _ _ _ _

theorem faceWeight_eq_zero (n : ℕ) (k : Fin (n + 3)) {y : Fin (n + 2) → ℝ}
    (hy : |simplexBary y k| ≤ 1 / (3 * ((n + 3 : ℕ) : ℝ))) :
    faceWeight n k y = 0 :=
  outerCutoff_eq_zero _ _ _ _ hy

theorem sum_faceWeight_pos (n : ℕ) (y : Fin (n + 2) → ℝ) :
    0 < ∑ k : Fin (n + 3), faceWeight n k y := by
  have hsum : (∑ k : Fin (n + 3), simplexBary y k) = 1 := sum_simplexBary y
  have hex : ∃ k : Fin (n + 3), (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ simplexBary y k := by
    by_contra h
    push_neg at h
    have hlt : (∑ k : Fin (n + 3), simplexBary y k) <
        ∑ _k : Fin (n + 3), ((1 : ℝ) / ((n + 3 : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => h k)
    have hrhs : (∑ _k : Fin (n + 3), ((1 : ℝ) / ((n + 3 : ℕ) : ℝ))) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (by positivity)
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have hge : 2 / (3 * ((n + 3 : ℕ) : ℝ)) ≤ |simplexBary y k₀| := by
    have h1 : 2 / (3 * ((n + 3 : ℕ) : ℝ)) ≤ 1 / ((n + 3 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hpos]
      linarith
    have h2 : 0 ≤ simplexBary y k₀ := le_trans (by positivity) hk₀
    rw [abs_of_nonneg h2]
    exact le_trans h1 hk₀
  have h1 : faceWeight n k₀ y = 1 := outerCutoff_eq_one _ _ _ _ hge
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = faceWeight n k₀ y := h1.symm
    _ ≤ ∑ k : Fin (n + 3), faceWeight n k y :=
      Finset.single_le_sum (fun k _ => faceWeight_nonneg n k y) (Finset.mem_univ k₀)

def facePartition (n : ℕ) (k : Fin (n + 3)) (y : Fin (n + 2) → ℝ) : ℝ :=
  faceWeight n k y / ∑ j : Fin (n + 3), faceWeight n j y

theorem contDiff_facePartition (n : ℕ) (k : Fin (n + 3)) :
    ContDiff ℝ ∞ (facePartition n k) := by
  unfold facePartition
  exact (contDiff_faceWeight n k).div
    (ContDiff.sum fun j _ => contDiff_faceWeight n j)
    (fun y => (sum_faceWeight_pos n y).ne')

theorem sum_facePartition (n : ℕ) (y : Fin (n + 2) → ℝ) :
    (∑ k : Fin (n + 3), facePartition n k y) = 1 := by
  unfold facePartition
  rw [← Finset.sum_div]
  exact div_self (sum_faceWeight_pos n y).ne'

theorem facePartition_eq_zero (n : ℕ) (k : Fin (n + 3)) {y : Fin (n + 2) → ℝ}
    (hy : |simplexBary y k| ≤ 1 / (3 * ((n + 3 : ℕ) : ℝ))) :
    facePartition n k y = 0 := by
  unfold facePartition
  rw [faceWeight_eq_zero n k hy, zero_div]

theorem facePartition_on_face (n : ℕ) (j : Fin (n + 3)) (x : Fin (n + 1) → ℝ) :
    facePartition n j (simplexMap (skip (N := n + 2) j) x) = 0 := by
  apply facePartition_eq_zero
  have hb : simplexBary (simplexMap (skip (N := n + 2) j) x) j = 0 := by
    rw [simplexBary_simplexMap]
    apply Finset.sum_eq_zero
    intro r _
    have hne : skip (N := n + 2) j r ≠ j := by
      rw [skip_eq_succAbove]
      exact Fin.succAbove_ne j r
    simp [hne]
  rw [hb, abs_zero]
  positivity

end SmoothCutoffs

section CombinatorialCollapse

/-- Preimage of `s ≠ i` under `skip i : Fin N → Fin (N + 1)`. -/
def unskip {N : ℕ} (i s : Fin (N + 1)) (h : s ≠ i) : Fin N :=
  if hlt : s.val < i.val then ⟨s.val, by have := i.isLt; omega⟩
  else ⟨s.val - 1, by
    have hs := s.isLt
    have hne : s.val ≠ i.val := fun heq => h (Fin.ext heq)
    omega⟩

theorem skip_unskip {N : ℕ} (i s : Fin (N + 1)) (h : s ≠ i) :
    skip (N := N) i (unskip i s h) = s := by
  apply Fin.ext
  unfold skip unskip
  have hne : s.val ≠ i.val := fun heq => h (Fin.ext heq)
  by_cases hlt : s.val < i.val
  · rw [dif_pos hlt]
    dsimp only
    rw [if_pos hlt]
    rfl
  · rw [dif_neg hlt]
    dsimp only
    have hnot : ¬ (s.val - 1 < i.val) := by omega
    rw [if_neg hnot]
    simp only [Fin.val_succ]
    omega

theorem skip_injective {N : ℕ} (i : Fin (N + 1)) : Function.Injective (skip (N := N) i) :=
  (skip_strictMono (N := N) i).injective

/-- For `k ∉ I` and `I` nonempty with minimum `i₀ = I.min' hI`, the vertex map
`collapseMap n k I hk hI : Fin (n + 3) → Fin (n + 2)` whose composition with `skip i₀` collapses
every vertex in `I` to `k` and fixes all vertices outside `I`. -/
def collapseMap (n : ℕ) (k : Fin (n + 3)) (I : Finset (Fin (n + 3)))
    (hk : k ∉ I) (hI : I.Nonempty) (r : Fin (n + 3)) : Fin (n + 2) :=
  unskip (I.min' hI) (if r ∈ I then k else r) (by
    split_ifs with hr
    · intro h
      exact hk (h ▸ Finset.min'_mem I hI)
    · intro h
      exact hr (h ▸ Finset.min'_mem I hI))

theorem skip_collapseMap (n : ℕ) (k : Fin (n + 3)) (I : Finset (Fin (n + 3)))
    (hk : k ∉ I) (hI : I.Nonempty) (r : Fin (n + 3)) :
    skip (N := n + 2) (I.min' hI) (collapseMap n k I hk hI r) = if r ∈ I then k else r :=
  skip_unskip _ _ _

/-- On a singleton `{j}` (`j ≠ k`), `collapseMap n k {j} _ _ ∘ skip j = id`. -/
theorem collapseMap_singleton_comp_skip (n : ℕ) (k j : Fin (n + 3)) (hjk : j ≠ k) :
    collapseMap n k {j} (by simp [Ne.symm hjk]) (Finset.singleton_nonempty j) ∘
      skip (N := n + 2) j = id := by
  funext r
  apply skip_injective j
  have hmin : ({j} : Finset (Fin (n + 3))).min' (Finset.singleton_nonempty j) = j :=
    Finset.min'_singleton j
  have hstep := skip_collapseMap n k {j} (by simp [Ne.symm hjk]) (Finset.singleton_nonempty j)
    (skip (N := n + 2) j r)
  rw [hmin] at hstep
  have hne : skip (N := n + 2) j r ≠ j := by
    rw [skip_eq_succAbove]
    exact Fin.succAbove_ne j r
  simpa [hne] using hstep

/-- Key combinatorial identity for inclusion–exclusion: if `k ∉ insert j I`, `j ∉ I`, and `I` is
nonempty, then for any compatible family `F` of faces on `∂Δ^{n+2}` into a type `W`, evaluating
`F (I.min')` at `collapseMap n k I` agrees with evaluating `F ((insert j I).min')` at
`collapseMap n k (insert j I)` on the entire face `simplexMap (skip j) x`. -/
theorem compat_collapseMap_insert {n : ℕ} {W : Type*}
    (F : Fin (n + 3) → (Fin (n + 1) → ℝ) → W)
    (hcompat : ∀ (i j : Fin (n + 3)) (h : i < j) (x : Fin n → ℝ),
      F i (simplexMap (skip (N := n + 1) (j.pred (Fin.ne_zero_of_lt h))) x) =
      F j (simplexMap (skip (N := n + 1) (i.castPred (Fin.ne_last_of_lt h))) x))
    (k j : Fin (n + 3)) (I : Finset (Fin (n + 3)))
    (hkI : k ∉ I) (hjk : j ≠ k) (hjI : j ∉ I) (hI : I.Nonempty)
    (x : Fin (n + 1) → ℝ) :
    F (I.min' hI) (simplexMap (collapseMap n k I hkI hI) (simplexMap (skip (N := n + 2) j) x)) =
    F ((insert j I).min' (Finset.insert_nonempty j I))
      (simplexMap (collapseMap n k (insert j I) (by simp [Ne.symm hjk, hkI])
        (Finset.insert_nonempty j I)) (simplexMap (skip (N := n + 2) j) x)) := by
  set i₀ := I.min' hI
  set I' := insert j I
  have hI' : I'.Nonempty := Finset.insert_nonempty j I
  have hkI' : k ∉ I' := by simp [I', Ne.symm hjk, hkI]
  set i₁ := I'.min' hI'
  have hcol : ∀ r : Fin (n + 2),
      skip (N := n + 2) i₀ (collapseMap n k I hkI hI (skip (N := n + 2) j r)) =
      skip (N := n + 2) i₁ (collapseMap n k I' hkI' hI' (skip (N := n + 2) j r)) := by
    intro r
    rw [skip_collapseMap, skip_collapseMap]
    have hne : skip (N := n + 2) j r ≠ j := by
      rw [skip_eq_succAbove]
      exact Fin.succAbove_ne j r
    simp [I', hne]
  have hi₀_mem : i₀ ∈ I := Finset.min'_mem I hI
  have hi₀_ne_j : i₀ ≠ j := fun h => hjI (h ▸ hi₀_mem)
  rcases lt_or_gt_of_ne hi₀_ne_j with hlt | hgt
  · -- Case 1: i₀ < j, so i₁ = i₀
    have heq_min : i₁ = i₀ := by
      apply le_antisymm
      · exact Finset.min'_le I' i₀ (Finset.mem_insert_of_mem hi₀_mem)
      · apply Finset.le_min'
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haI
        · exact le_of_lt hlt
        · exact Finset.min'_le I a haI
    have hmap : collapseMap n k I hkI hI ∘ skip (N := n + 2) j =
        collapseMap n k I' hkI' hI' ∘ skip (N := n + 2) j := by
      funext r
      apply skip_injective i₀
      have h := hcol r
      rw [heq_min] at h
      exact h
    rw [simplexMap_comp, simplexMap_comp, hmap, heq_min]
  · -- Case 2: j < i₀, so i₁ = j
    have heq_min : i₁ = j := by
      apply le_antisymm
      · exact Finset.min'_le I' j (Finset.mem_insert_self j I)
      · apply Finset.le_min'
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haI
        · exact le_rfl
        · exact le_trans (le_of_lt hgt) (Finset.min'_le I a haI)
    let j' : Fin (n + 2) := j.castPred (Fin.ne_last_of_lt hgt)
    let i₀' : Fin (n + 2) := i₀.pred (Fin.ne_zero_of_lt hgt)
    have hne_j' : ∀ r : Fin (n + 2),
        collapseMap n k I hkI hI (skip (N := n + 2) j r) ≠ j' := by
      intro r heq
      have h1 := congrArg (skip (N := n + 2) i₀) heq
      rw [skip_collapseMap] at h1
      have hcomm := congrFun (skip_comm j i₀ hgt)
      have hskip : skip (N := n + 2) i₀ j' = j := by
        apply Fin.ext
        simp only [skip_eq_succAbove, j', Fin.succAbove, Fin.lt_def, Fin.coe_castPred,
          Fin.coe_castSucc]
        have hlt' : j.val < i₀.val := hgt
        rw [if_pos hlt']
        simp only [Fin.coe_castSucc, Fin.coe_castPred]
      rw [hskip] at h1
      split_ifs at h1 with hr
      · exact hjk h1.symm
      · have hne : skip (N := n + 2) j r ≠ j := by
          rw [skip_eq_succAbove]
          exact Fin.succAbove_ne j r
        exact hne h1
    let ψ : Fin (n + 2) → Fin (n + 1) :=
      fun r => unskip j' (collapseMap n k I hkI hI (skip (N := n + 2) j r)) (hne_j' r)
    have hleft : collapseMap n k I hkI hI ∘ skip (N := n + 2) j =
        skip (N := n + 1) j' ∘ ψ := by
      funext r
      exact (skip_unskip j' _ (hne_j' r)).symm
    have hright : collapseMap n k I' hkI' hI' ∘ skip (N := n + 2) j =
        skip (N := n + 1) i₀' ∘ ψ := by
      funext r
      apply skip_injective j
      have h1 : skip (N := n + 2) j (collapseMap n k I' hkI' hI' (skip (N := n + 2) j r)) =
          skip (N := n + 2) i₀ (collapseMap n k I hkI hI (skip (N := n + 2) j r)) := by
        have hc := hcol r
        rw [heq_min] at hc
        exact hc.symm
      rw [Function.comp_apply, h1]
      have h2 := congrFun (skip_comm j i₀ hgt) (ψ r)
      have h3 := congrFun hleft r
      simp only [Function.comp_apply] at h2 h3
      rw [h3]
      exact h2.symm
    rw [simplexMap_comp, simplexMap_comp, hleft, hright, ← simplexMap_comp, ← simplexMap_comp]
    rw [heq_min]
    exact (hcompat j i₀ hgt (simplexMap ψ x)).symm

end CombinatorialCollapse

section VectorExtension

variable {W : Type} [AddCommGroup W] [Module ℝ W]

/-- Local inclusion–exclusion extension of `F` on chart `k` (defined globally on `ℝ^{n+2}`). -/
def localSphereExt {n : ℕ} (F : Fin (n + 3) → (Fin (n + 1) → ℝ) → W)
    (k : Fin (n + 3)) (y : Fin (n + 2) → ℝ) : W :=
  ∑ I : Finset (Fin (n + 3)),
    if h : k ∉ I ∧ I.Nonempty then
      ((-1 : ℝ) ^ (I.card + 1)) • F (I.min' h.2) (simplexMap (collapseMap n k I h.1 h.2) y)
    else 0

/-- Global `C^∞` extension of a compatible simplicial sphere `F` to all of `ℝ^{n+2}`. -/
def sphereExt {n : ℕ} (F : Fin (n + 3) → (Fin (n + 1) → ℝ) → W)
    (y : Fin (n + 2) → ℝ) : W :=
  ∑ k : Fin (n + 3), facePartition n k y • localSphereExt F k y

/-- On any face `j ≠ k`, `localSphereExt F k` agrees with `F j` on all of `ℝ^{n+1}`. -/
theorem localSphereExt_on_face {n : ℕ} (F : Fin (n + 3) → (Fin (n + 1) → ℝ) → W)
    (hcompat : ∀ (i j : Fin (n + 3)) (h : i < j) (x : Fin n → ℝ),
      F i (simplexMap (skip (N := n + 1) (j.pred (Fin.ne_zero_of_lt h))) x) =
      F j (simplexMap (skip (N := n + 1) (i.castPred (Fin.ne_last_of_lt h))) x))
    (k j : Fin (n + 3)) (hjk : j ≠ k) (x : Fin (n + 1) → ℝ) :
    localSphereExt F k (simplexMap (skip (N := n + 2) j) x) = F j x := by
  classical
  let y := simplexMap (skip (N := n + 2) j) x
  let term : Finset (Fin (n + 3)) → W := fun I =>
    if h : k ∉ I ∧ I.Nonempty then
      ((-1 : ℝ) ^ (I.card + 1)) • F (I.min' h.2) (simplexMap (collapseMap n k I h.1 h.2) y)
    else 0
  change (∑ I : Finset (Fin (n + 3)), term I) = F j x
  -- Split the sum into sets not containing `j` vs sets containing `j`.
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Finset (Fin (n + 3)) => j ∈ I)]
  -- Pull out `{j}` from the `j ∈ I` sum.
  have hmem_sing : ({j} : Finset (Fin (n + 3))) ∈ Finset.univ.filter (fun I => j ∈ I) := by
    simp
  rw [← Finset.add_sum_erase _ _ hmem_sing]
  have hsing : term {j} = F j x := by
    have hk : k ∉ ({j} : Finset (Fin (n + 3))) := by simp [Ne.symm hjk]
    have hne : ({j} : Finset (Fin (n + 3))).Nonempty := Finset.singleton_nonempty j
    dsimp only [term]
    rw [dif_pos ⟨hk, hne⟩]
    have hcard : ({j} : Finset (Fin (n + 3))).card = 1 := Finset.card_singleton j
    have hmin : ({j} : Finset (Fin (n + 3))).min' hne = j := Finset.min'_singleton j
    rw [hcard, hmin]
    have hpow : ((-1 : ℝ) ^ (1 + 1)) = 1 := by norm_num
    rw [hpow, one_smul]
    dsimp only [y]
    rw [simplexMap_comp, collapseMap_singleton_comp_skip n k j hjk, simplexMap_id]
  rw [hsing, add_assoc]
  -- Pair every `I` with `j ∉ I` against `insert j I` (which has `j ∈ insert j I` and `≠ {j}` when `I ≠ ∅`).
  have hcancel :
      (∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin (n + 3)) => j ∈ I)).erase {j}, term I) +
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (n + 3)) => j ∉ I), term I) = 0 := by
    -- Pull `∅` out of the `j ∉ I` sum (its term is 0).
    have hmem_empty : (∅ : Finset (Fin (n + 3))) ∈ Finset.univ.filter (fun I => j ∉ I) := by
      simp
    rw [← Finset.add_sum_erase _ _ hmem_empty]
    have hempty : term ∅ = 0 := by
      dsimp only [term]
      rw [dif_neg (by simp)]
    rw [hempty, zero_add]
    -- Reindex the first sum by `I ↦ insert j I` over `{I | j ∉ I, I ≠ ∅}`.
    have hbij :
        (∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin (n + 3)) => j ∈ I)).erase {j}, term I) =
        ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin (n + 3)) => j ∉ I)).erase ∅,
          term (insert j I) := by
      symm
      refine Finset.sum_bij (fun I _ => insert j I) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro I hI
        have hI' := Finset.mem_erase.mp hI
        have hjI : j ∉ I := (Finset.mem_filter.mp hI'.2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j I⟩⟩
        intro heq
        apply hI'.1
        ext a
        simp only [Finset.not_mem_empty, iff_false]
        intro ha
        have ha' : a ∈ ({j} : Finset (Fin (n + 3))) := heq ▸ Finset.mem_insert_of_mem ha
        rw [Finset.mem_singleton] at ha'
        exact hjI (ha' ▸ ha)
      · intro I₁ hI₁ I₂ hI₂ heq
        have hj1 : j ∉ I₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hI₁).2).2
        have hj2 : j ∉ I₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hI₂).2).2
        have := congrArg (fun S => S.erase j) heq
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
      · intro J hJ
        have hJ' := Finset.mem_erase.mp hJ
        have hjJ : j ∈ J := (Finset.mem_filter.mp hJ'.2).2
        refine ⟨J.erase j, ?_, Finset.insert_erase hjJ⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_mem_erase j J⟩⟩
        intro heq
        apply hJ'.1
        rw [← Finset.insert_erase hjJ, heq]
        rfl
    rw [hbij, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro I hI
    have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
    have hjI : j ∉ I := (Finset.mem_filter.mp (Finset.mem_erase.mp hI).2).2
    by_cases hkI : k ∈ I
    · have hkI' : k ∈ insert j I := Finset.mem_insert_of_mem hkI
      dsimp only [term]
      rw [dif_neg (fun h => h.1 hkI'), dif_neg (fun h => h.1 hkI), add_zero]
    · have hkI' : k ∉ insert j I := by simp [Ne.symm hjk, hkI]
      have hI'ne : (insert j I).Nonempty := Finset.insert_nonempty j I
      dsimp only [term]
      rw [dif_pos ⟨hkI', hI'ne⟩, dif_pos ⟨hkI, hIne⟩]
      have hval := compat_collapseMap_insert F hcompat k j I hkI hjk hjI hIne x
      rw [← hval]
      rw [Finset.card_insert_of_not_mem hjI, ← add_smul]
      have hsign : (-1 : ℝ) ^ (I.card + 1 + 1) + (-1 : ℝ) ^ (I.card + 1) = 0 := by
        rw [pow_succ]
        ring
      rw [hsign, zero_smul]
  rw [hcancel, add_zero]

/-- On every face `j : Fin (n + 3)`, `sphereExt F (simplexMap (skip j) x) = F j x`. -/
theorem sphereExt_on_face {n : ℕ} (F : Fin (n + 3) → (Fin (n + 1) → ℝ) → W)
    (hcompat : ∀ (i j : Fin (n + 3)) (h : i < j) (x : Fin n → ℝ),
      F i (simplexMap (skip (N := n + 1) (j.pred (Fin.ne_zero_of_lt h))) x) =
      F j (simplexMap (skip (N := n + 1) (i.castPred (Fin.ne_last_of_lt h))) x))
    (j : Fin (n + 3)) (x : Fin (n + 1) → ℝ) :
    sphereExt F (simplexMap (skip (N := n + 2) j) x) = F j x := by
  unfold sphereExt
  have hterm : ∀ k : Fin (n + 3),
      facePartition n k (simplexMap (skip (N := n + 2) j) x) •
        localSphereExt F k (simplexMap (skip (N := n + 2) j) x) =
      facePartition n k (simplexMap (skip (N := n + 2) j) x) • F j x := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      rw [facePartition_on_face, zero_smul, zero_smul]
    · rw [localSphereExt_on_face F hcompat k j (Ne.symm hkj) x]
  simp_rw [hterm]
  rw [← Finset.sum_smul, sum_facePartition, one_smul]

/-- Alternating sum over all nonempty subsets of a nonempty finite set equals `1`. -/
theorem sum_alternating_nonempty {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    (∑ I ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (I.card + 1)) = 1 := by
  have hbin : (∑ I ∈ S.powerset, (-1 : ℝ) ^ I.card) = 0 := by
    rw [Finset.sum_powerset_apply_card (f := fun k => (-1 : ℝ) ^ k)]
    have h2 : (∑ k ∈ Finset.range (S.card + 1), (S.card.choose k : ℝ) * (-1 : ℝ) ^ k) = 0 := by
      have hpow := add_pow (-1 : ℝ) 1 S.card
      simp only [neg_add_cancel, zero_pow hS.card_pos.ne', one_pow, mul_one] at hpow
      rw [hpow]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simpa [nsmul_eq_mul] using h2
  have hsplit : (∑ I ∈ S.powerset, (-1 : ℝ) ^ I.card) =
      (-1 : ℝ) ^ (∅ : Finset α).card + ∑ I ∈ S.powerset.erase ∅, (-1 : ℝ) ^ I.card :=
    (Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)).symm
  have hfilt : S.powerset.filter Finset.Nonempty = S.powerset.erase ∅ := by
    ext I
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [hfilt]
  have hneg : (∑ I ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (I.card + 1)) =
      -(∑ I ∈ S.powerset.erase ∅, (-1 : ℝ) ^ I.card) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro I _
    rw [pow_succ]
    ring
  rw [hneg]
  simp only [Finset.card_empty, pow_zero] at hsplit
  linarith

/-- If every face `F i` is constant near its vertices (and faces agree at shared vertices), then
`sphereExt F` is constant near every vertex of `Δ^{n+2}`. -/
theorem sphereExt_constantNearVertices {n : ℕ} (F : Fin (n + 3) → (Fin (n + 1) → ℝ) → W)
    (hcompat : ∀ (i j : Fin (n + 3)) (h : i < j) (x : Fin n → ℝ),
      F i (simplexMap (skip (N := n + 1) (j.pred (Fin.ne_zero_of_lt h))) x) =
      F j (simplexMap (skip (N := n + 1) (i.castPred (Fin.ne_last_of_lt h))) x))
    (hconst : ∀ i : Fin (n + 3), ConstantNearVertices (F i)) :
    ConstantNearVertices (sphereExt F) := by
  classical
  intro v
  -- First find a small radius `ε₁` so that near `vertexPt v`, `facePartition n k y = 0` for all `k ≠ v`.
  have hpart_nhd : ∃ ε₁ > 0, ∀ y : Fin (n + 2) → ℝ, ‖y - vertexPt v‖ < ε₁ →
      ∀ k : Fin (n + 3), k ≠ v → facePartition n k y = 0 := by
    have hcont : ∀ k : Fin (n + 3), k ≠ v →
        ∀ᶠ y in 𝓝 (vertexPt v), |simplexBary y k| < 1 / (3 * ((n + 3 : ℕ) : ℝ)) := by
      intro k hkv
      have h0 : |simplexBary (vertexPt v) k| = 0 := by
        rw [simplexBary_vertexPt, if_neg hkv, abs_zero]
      have hc : Continuous (fun y : Fin (n + 2) → ℝ => |simplexBary y k|) :=
        (continuous_simplexBary k).abs
      have ht := hc.continuousAt (x := vertexPt v)
      rw [ContinuousAt, h0] at ht
      exact ht (Iio_mem_nhds (by positivity))
    have hall : ∀ᶠ y in 𝓝 (vertexPt v), ∀ k : Fin (n + 3), k ≠ v →
        |simplexBary y k| < 1 / (3 * ((n + 3 : ℕ) : ℝ)) := by
      rw [Filter.eventually_all]
      intro k
      by_cases hkv : k = v
      · exact Filter.Eventually.of_forall (fun _ h => (h hkv).elim)
      · exact (hcont k hkv).mono (fun y hy _ => hy)
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp hall
    refine ⟨ε₁, hε₁, fun y hy k hkv => facePartition_eq_zero n k (le_of_lt ?_)⟩
    exact hball (by simpa [dist_eq_norm] using hy) k hkv
  -- Next, for each nonempty `I` with `v ∉ I`, `collapseMap n v I` maps `vertexPt v` to a vertex of `Δ^{n+1}`.
  have hcol_nhd : ∀ (I : Finset (Fin (n + 3))) (h : v ∉ I ∧ I.Nonempty),
      ∃ εI > 0, ∀ y ∈ AN.floerSimplex (n + 2), ‖y - vertexPt v‖ < εI →
        F (I.min' h.2) (simplexMap (collapseMap n v I h.1 h.2) y) =
        F (I.min' h.2) (vertexPt (collapseMap n v I h.1 h.2 v)) := by
    intro I h
    set i₀ := I.min' h.2
    set w := collapseMap n v I h.1 h.2 v
    obtain ⟨δ, hδ, hF⟩ := hconst i₀ w
    have hcont : Continuous (simplexMap (collapseMap n v I h.1 h.2)) :=
      continuous_simplexMap _
    have hval : simplexMap (collapseMap n v I h.1 h.2) (vertexPt v) = vertexPt w :=
      simplexMap_vertexPt _ v
    obtain ⟨εI, hεI, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := vertexPt v)) δ hδ
    refine ⟨εI, hεI, fun y hy hny => ?_⟩
    apply hF
    · exact simplexMap_mem_floerSimplex _ hy
    · exact (AN.FloerSimplex.vertex w).2
    · rw [← dist_eq_norm, ← hval]
      exact hball (by rwa [dist_eq_norm])
    · simp [hδ]
  -- Also all those vertex values equal the single value `sphereExt F (vertexPt v)`.
  have hval_eq : ∀ (I : Finset (Fin (n + 3))) (h : v ∉ I ∧ I.Nonempty),
      F (I.min' h.2) (vertexPt (collapseMap n v I h.1 h.2 v)) = sphereExt F (vertexPt v) := by
    intro I h
    set i₀ := I.min' h.2
    set w := collapseMap n v I h.1 h.2 v
    have hskip : skip (N := n + 2) i₀ w = v := by
      have hs := skip_collapseMap n v I h.1 h.2 v
      rw [if_neg h.1] at hs
      exact hs
    have hv_eq : simplexMap (skip (N := n + 2) i₀) (vertexPt w) = vertexPt v := by
      rw [simplexMap_vertexPt, hskip]
    rw [← hv_eq, sphereExt_on_face F hcompat i₀ (vertexPt w)]
  -- Intersect the finitely many neighborhoods.
  obtain ⟨ε₁, hε₁, hpart⟩ := hpart_nhd
  let S := (Finset.univ.erase v).powerset.filter Finset.Nonempty
  have hS_ne : S.Nonempty := by
    let j₀ : Fin (n + 3) := if v = 0 then 1 else 0
    have hj₀ : j₀ ≠ v := by
      dsimp only [j₀]
      split_ifs with hv
      · subst hv; exact one_ne_zero
      · exact Ne.symm hv
    refine ⟨{j₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.singleton_nonempty j₀⟩⟩
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩
  have hε_ex : ∀ I ∈ S, ∃ εI > 0, ∀ y ∈ AN.floerSimplex (n + 2), ‖y - vertexPt v‖ < εI →
      ∀ (h : v ∉ I ∧ I.Nonempty),
        F (I.min' h.2) (simplexMap (collapseMap n v I h.1 h.2) y) = sphereExt F (vertexPt v) := by
    intro I hI
    have hI' := Finset.mem_filter.mp hI
    have hvI : v ∉ I := fun hv => (Finset.mem_erase.mp (Finset.mem_powerset.mp hI'.1 hv)).1 rfl
    obtain ⟨εI, hεI, hball⟩ := hcol_nhd I ⟨hvI, hI'.2⟩
    exact ⟨εI, hεI, fun y hy hny _ => (hball y hy hny).trans (hval_eq I ⟨hvI, hI'.2⟩)⟩
  choose εf hεf_pos hεf_eq using hε_ex
  let ε₂ : ℝ := S.inf' hS_ne (fun I => if hI : I ∈ S then εf I hI else 1)
  have hε₂_pos : 0 < ε₂ := by
    rw [Finset.lt_inf'_iff]
    intro I hI
    rw [dif_pos hI]
    exact hεf_pos I hI
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂_pos, fun x hx y hy hnx hny => ?_⟩
  have hconst_at : ∀ z ∈ AN.floerSimplex (n + 2), ‖z - vertexPt v‖ < min ε₁ ε₂ →
      sphereExt F z = sphereExt F (vertexPt v) := by
    intro z hz hnz
    have hnz1 : ‖z - vertexPt v‖ < ε₁ := lt_of_lt_of_le hnz (min_le_left _ _)
    have hnz2 : ‖z - vertexPt v‖ < ε₂ := lt_of_lt_of_le hnz (min_le_right _ _)
    have hpv : facePartition n v z = 1 := by
      have hs := sum_facePartition n z
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hs
      have hrest : (∑ k ∈ Finset.univ.erase v, facePartition n k z) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        exact hpart z hnz1 k (Finset.mem_erase.mp hk).1
      linarith
    have hsph : sphereExt F z = localSphereExt F v z := by
      unfold sphereExt
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hpv, one_smul]
      have hrest : (∑ k ∈ Finset.univ.erase v, facePartition n k z • localSphereExt F k z) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [hpart z hnz1 k (Finset.mem_erase.mp hk).1, zero_smul]
      rw [hrest, add_zero]
    rw [hsph]
    unfold localSphereExt
    have hsum_eq :
        (∑ I : Finset (Fin (n + 3)),
          if h : v ∉ I ∧ I.Nonempty then
            ((-1 : ℝ) ^ (I.card + 1)) • F (I.min' h.2) (simplexMap (collapseMap n v I h.1 h.2) z)
          else 0) =
        ∑ I ∈ S, ((-1 : ℝ) ^ (I.card + 1)) • sphereExt F (vertexPt v) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · apply Finset.sum_congr rfl
        intro I hI
        have hI' := Finset.mem_filter.mp hI
        have hvI : v ∉ I := fun hv => (Finset.mem_erase.mp (Finset.mem_powerset.mp hI'.1 hv)).1 rfl
        rw [dif_pos ⟨hvI, hI'.2⟩]
        have hle : ε₂ ≤ εf I hI := by
          have := Finset.inf'_le (f := fun I => if hI : I ∈ S then εf I hI else 1) hI
          simpa [ε₂, hI] using this
        rw [hεf_eq I hI z hz (lt_of_lt_of_le hnz2 hle) ⟨hvI, hI'.2⟩]
      · intro I _ hInS
        have hneg : ¬ (v ∉ I ∧ I.Nonempty) := by
          rintro ⟨hvI, hIne⟩
          apply hInS
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hIne⟩
          intro a ha
          exact Finset.mem_erase.mpr ⟨fun hav => hvI (hav ▸ ha), Finset.mem_univ _⟩
        rw [dif_neg hneg]
    rw [hsum_eq, ← Finset.sum_smul]
    have h1 : (∑ I ∈ S, (-1 : ℝ) ^ (I.card + 1)) = 1 :=
      sum_alternating_nonempty (Finset.univ.erase v) (by
        let j₀ : Fin (n + 3) := if v = 0 then 1 else 0
        refine ⟨j₀, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        dsimp only [j₀]; split_ifs with hv
        · subst hv; exact one_ne_zero
        · exact Ne.symm hv)
    rw [h1, one_smul]
  rw [hconst_at x hx hnx, hconst_at y hy hny]

/-- Smooth 1-simplex filler connecting `w₀` (at vertex 1, i.e. `skip 0`) and `w₁` (at vertex 0,
i.e. `skip 1`). -/
def edgeExt (w₀ w₁ : W) (y : Fin 1 → ℝ) : W :=
  (1 - edgeStep (y 0)) • w₁ + edgeStep (y 0) • w₀

theorem edgeExt_skip_zero (w₀ w₁ : W) (x : Fin 0 → ℝ) :
    edgeExt w₀ w₁ (simplexMap (skip (N := 1) 0) x) = w₀ := by
  have hy : simplexMap (skip (N := 1) 0) x 0 = 1 := by
    have hv : x = vertexPt (0 : Fin 1) := funext fun j => Fin.elim0 j
    rw [hv, simplexMap_vertexPt]
    simp [vertexPt, AN.FloerSimplex.vertex, skip]
  unfold edgeExt
  rw [hy, edgeStep_eq_one (by norm_num)]
  simp

theorem edgeExt_skip_one (w₀ w₁ : W) (x : Fin 0 → ℝ) :
    edgeExt w₀ w₁ (simplexMap (skip (N := 1) 1) x) = w₁ := by
  have hy : simplexMap (skip (N := 1) 1) x 0 = 0 := by
    have hv : x = vertexPt (0 : Fin 1) := funext fun j => Fin.elim0 j
    rw [hv, simplexMap_vertexPt]
    simp [vertexPt, AN.FloerSimplex.vertex, skip]
  unfold edgeExt
  rw [hy, edgeStep_eq_zero (by norm_num)]
  simp

theorem edgeExt_constantNearVertices (w₀ w₁ : W) : ConstantNearVertices (edgeExt w₀ w₁) := by
  intro i
  refine ⟨1 / 4, by norm_num, fun x _ y _ hnx hny => ?_⟩
  fin_cases i
  · have hx0 : x 0 ≤ 1 / 3 := by
      have h := (norm_le_pi_norm (x - vertexPt (0 : Fin 2)) 0).trans_lt hnx
      have hv : vertexPt (0 : Fin 2) 0 = 0 := by simp [vertexPt, AN.FloerSimplex.vertex]
      simp only [Pi.sub_apply, hv, sub_zero, Real.norm_eq_abs] at h
      linarith [(abs_le.mp h.le).2]
    have hy0 : y 0 ≤ 1 / 3 := by
      have h := (norm_le_pi_norm (y - vertexPt (0 : Fin 2)) 0).trans_lt hny
      have hv : vertexPt (0 : Fin 2) 0 = 0 := by simp [vertexPt, AN.FloerSimplex.vertex]
      simp only [Pi.sub_apply, hv, sub_zero, Real.norm_eq_abs] at h
      linarith [(abs_le.mp h.le).2]
    unfold edgeExt
    rw [edgeStep_eq_zero hx0, edgeStep_eq_zero hy0]
  · have hx1 : 2 / 3 ≤ x 0 := by
      have h := (norm_le_pi_norm (x - vertexPt (1 : Fin 2)) 0).trans_lt hnx
      have hv : vertexPt (1 : Fin 2) 0 = 1 := by simp [vertexPt, AN.FloerSimplex.vertex]
      simp only [Pi.sub_apply, hv, Real.norm_eq_abs] at h
      linarith [(abs_le.mp h.le).1]
    have hy1 : 2 / 3 ≤ y 0 := by
      have h := (norm_le_pi_norm (y - vertexPt (1 : Fin 2)) 0).trans_lt hny
      have hv : vertexPt (1 : Fin 2) 0 = 1 := by simp [vertexPt, AN.FloerSimplex.vertex]
      simp only [Pi.sub_apply, hv, Real.norm_eq_abs] at h
      linarith [(abs_le.mp h.le).1]
    unfold edgeExt
    rw [edgeStep_eq_one hx1, edgeStep_eq_one hy1]

end VectorExtension

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation
end
