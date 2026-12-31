import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseLift
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.TimeCircle

/-!
# Flat symplectic parameter torus `Torus n = Fin (2 * n + 2) → TimeCircle`

Provides the compact even-dimensional flat torus `Torus n` modeled on
`TorusModel n = Fin (2 * n + 2) → ℝ` with:
- flat product charts `(chartAt p).symm = torusProj n`, `mfderiv (torusProj n) = id`, and
  `tangentCoordChange = id`;
- standard complex structure `stdJ n` and constant symplectic form `stdOmega n` satisfying
  `‖v‖ ^ 2 ≤ stdOmega n v (stdJ n v)`;
- smooth simplex evaluation `torusSimplex n : Torus n → AN.FloerSimplex n` lifting
  `morseFlow (2π x) (simplexOfAngles n θ)` for `|x| ≤ 1/4`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.ParamTorus

open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseLift

/-! ### 1. Model space and flat torus -/

/-- Model Euclidean space `ℝ^{2n + 2}` for `Torus n`. -/
abbrev TorusModel (n : ℕ) := Fin (2 * n + 2) → ℝ

private theorem t2_normed_local (V : Type) [NormedAddCommGroup V] : T2Space V := by
  refine ⟨fun x y h => ?_⟩
  have hd : 0 < dist x y := dist_pos.mpr h
  exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    Metric.mem_ball_self (by positivity), Metric.ball_disjoint_ball (by linarith only [hd])⟩

attribute [local instance 2000] t2_normed_local

/-- Wrapper around `Fin (2 * n + 2) → TimeCircle` carrying a clean flat manifold structure. -/
@[ext]
structure Torus (n : ℕ) where
  coord : Fin (2 * n + 2) → TimeCircle

namespace Torus

variable {n : ℕ}

instance : TopologicalSpace (Torus n) :=
  TopologicalSpace.induced Torus.coord inferInstance

/-- Canonical homeomorphism `Torus n ≃ₜ (Fin (2 * n + 2) → TimeCircle)`. -/
def homeomorph (n : ℕ) : Torus n ≃ₜ (Fin (2 * n + 2) → TimeCircle) where
  toFun := Torus.coord
  invFun := Torus.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace (Torus n) := (homeomorph n).symm.compactSpace

instance : T2Space (Torus n) := (homeomorph n).isEmbedding.t2Space

/-- Flat covering projection `TorusModel n → Torus n`. -/
def proj (n : ℕ) (v : TorusModel n) : Torus n :=
  ⟨fun i => TimeCircle.proj (v i)⟩

theorem continuous_proj (n : ℕ) : Continuous (proj n) :=
  (homeomorph n).symm.continuous.comp (continuous_pi fun i => TimeCircle.continuous_proj.comp (continuous_apply i))

/-- Coordinatewise open interval chart on `Torus n`. -/
def chartOf (n : ℕ) (a : Fin (2 * n + 2) → ℝ) : PartialHomeomorph (Torus n) (TorusModel n) :=
  (homeomorph n).toPartialHomeomorph.trans
    (PartialHomeomorph.pi fun i => TimeCircle.chartIoo (a i))

/-- Base shift vector `a_i ∈ {-1/2, 0}` choosing a chart around `p : Torus n`. -/
def shiftOf (p : Torus n) (i : Fin (2 * n + 2)) : ℝ :=
  if (p.coord i).val = (0 : AN.FloerTime) then (-1 / 2 : ℝ) else (0 : ℝ)

theorem chartIoo_shiftOf_eq_chartAt (p : Torus n) (i : Fin (2 * n + 2)) :
    TimeCircle.chartIoo (shiftOf p i) = chartAt ℝ (p.coord i) := by
  unfold shiftOf
  change TimeCircle.chartIoo (if (p.coord i).val = (0 : AN.FloerTime) then -1 / 2 else 0) =
    if (p.coord i).val = (0 : AN.FloerTime) then TimeCircle.chartIoo (-1 / 2 : ℝ)
    else TimeCircle.chartIoo (0 : ℝ)
  by_cases h : (p.coord i).val = (0 : AN.FloerTime)
  · simp [h]
  · simp [h]

theorem chartOf_apply (a : Fin (2 * n + 2) → ℝ) (p : Torus n) (i : Fin (2 * n + 2)) :
    chartOf n a p i = TimeCircle.chartIoo (a i) (p.coord i) := rfl

theorem chartOf_symm (a : Fin (2 * n + 2) → ℝ) (v : TorusModel n) :
    (chartOf n a).symm v = proj n v := rfl

theorem chartOf_source (a : Fin (2 * n + 2) → ℝ) :
    (chartOf n a).source = {p : Torus n | ∀ i, p.coord i ∈ (TimeCircle.chartIoo (a i)).source} := by
  ext p
  simp [chartOf, homeomorph, PartialHomeomorph.pi]

theorem chartOf_target (a : Fin (2 * n + 2) → ℝ) :
    (chartOf n a).target = {v : TorusModel n | ∀ i, v i ∈ (TimeCircle.chartIoo (a i)).target} := by
  ext v
  simp [chartOf, homeomorph, PartialHomeomorph.pi]

theorem chartOf_transition_mem (a b : Fin (2 * n + 2) → ℝ) :
    (chartOf n a).symm.trans (chartOf n b) ∈ contDiffGroupoid ∞ 𝓘(ℝ, TorusModel n) := by
  have hdir : ∀ (a' b' : Fin (2 * n + 2) → ℝ),
      ContDiffOn ℝ ∞ ((chartOf n a').symm.trans (chartOf n b'))
        ((chartOf n a').symm.trans (chartOf n b')).source := by
    intro a' b' v₀ hv₀
    have hv_coord : ∀ i, v₀ i ∈ ((TimeCircle.chartIoo (a' i)).symm.trans (TimeCircle.chartIoo (b' i))).source := by
      intro i
      refine ⟨?_, ?_⟩
      · have h1 : v₀ ∈ (chartOf n a').target := hv₀.1
        rw [chartOf_target] at h1
        exact h1 i
      · have h2 : (chartOf n a').symm v₀ ∈ (chartOf n b').source := hv₀.2
        rw [chartOf_source] at h2
        exact h2 i
    have htr : ∀ i, ∃ k : ℝ, (fun t => TimeCircle.chartIoo (b' i) ((TimeCircle.chartIoo (a' i)).symm t)) =ᶠ[𝓝 (v₀ i)]
        (fun t => t + k) := fun i => TimeCircle.chartIoo_transition_eventuallyEq (a' i) (b' i) (v₀ i) (hv_coord i)
    choose k hk using htr
    have hcd : ContDiffAt ℝ ∞ (fun v : TorusModel n => fun i => v i + k i) v₀ :=
      (contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).add contDiff_const).contDiffAt
    have hev : ((chartOf n a').symm.trans (chartOf n b') : TorusModel n → TorusModel n) =ᶠ[𝓝 v₀]
        fun v => fun i => v i + k i := by
      have hfin : ∀ᶠ v in 𝓝 v₀, ∀ i : Fin (2 * n + 2),
          TimeCircle.chartIoo (b' i) ((TimeCircle.chartIoo (a' i)).symm (v i)) = v i + k i := by
        rw [eventually_all]
        intro i
        exact (continuous_apply i).continuousAt.eventually (hk i)
      filter_upwards [hfin] with v hv
      funext i
      exact hv i
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  constructor
  · intro v₀ hv₀
    simpa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using hdir a b v₀ hv₀.1
  · intro v₀ hv₀
    simpa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] using hdir b a v₀ hv₀.1

instance : ChartedSpace (TorusModel n) (Torus n) where
  atlas := Set.range (chartOf n)
  chartAt p := chartOf n (shiftOf p)
  mem_chart_source p := by
    rw [chartOf_source]
    intro i
    rw [chartIoo_shiftOf_eq_chartAt p i]
    exact mem_chart_source ℝ (p.coord i)
  chart_mem_atlas p := ⟨shiftOf p, rfl⟩

instance : IsManifold 𝓘(ℝ, TorusModel n) ∞ (Torus n) where
  compatible := by
    rintro e₁ e₂ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact chartOf_transition_mem a b

theorem extChartAt_symm_eq_proj (p : Torus n) (v : TorusModel n) :
    (extChartAt 𝓘(ℝ, TorusModel n) p).symm v = proj n v := rfl

theorem chartAt_proj_eventuallyEq (p : Torus n) (v₀ : TorusModel n)
    (hmem : proj n v₀ ∈ (chartAt (TorusModel n) p).source) :
    ∃ k : TorusModel n, (fun v => chartAt (TorusModel n) p (proj n v)) =ᶠ[𝓝 v₀] fun v => v + k := by
  have hmem' : ∀ i, TimeCircle.proj (v₀ i) ∈ (TimeCircle.chartIoo (shiftOf p i)).source := by
    have hsrc : proj n v₀ ∈ (chartOf n (shiftOf p)).source := hmem
    rw [chartOf_source] at hsrc
    exact hsrc
  choose k _ hk using fun i => TimeCircle.chartIoo_proj_eventuallyEq (shiftOf p i) (v₀ i) (hmem' i)
  refine ⟨k, ?_⟩
  have hfin : ∀ᶠ v in 𝓝 v₀, ∀ i : Fin (2 * n + 2),
      TimeCircle.chartIoo (shiftOf p i) (TimeCircle.proj (v i)) = v i + k i := by
    rw [eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually (hk i)
  filter_upwards [hfin] with v hv
  funext i
  exact hv i

theorem contMDiff_proj (n : ℕ) :
    ContMDiff 𝓘(ℝ, TorusModel n) 𝓘(ℝ, TorusModel n) ∞ (proj n) := by
  intro v₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_proj n).continuousAt, ?_⟩
  obtain ⟨k, hev⟩ := chartAt_proj_eventuallyEq (proj n v₀) v₀ (mem_chart_source _ _)
  have hfun : (extChartAt 𝓘(ℝ, TorusModel n) (proj n v₀) ∘ proj n ∘
      (extChartAt 𝓘(ℝ, TorusModel n) v₀).symm) = fun v => chartAt (TorusModel n) (proj n v₀) (proj n v) := by
    funext v; rfl
  rw [hfun, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  exact ((contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev

theorem hasMFDerivAt_proj (n : ℕ) (v₀ : TorusModel n) :
    HasMFDerivAt 𝓘(ℝ, TorusModel n) 𝓘(ℝ, TorusModel n) (proj n) v₀
      (ContinuousLinearMap.id ℝ (TorusModel n)) := by
  refine ⟨(continuous_proj n).continuousAt, ?_⟩
  obtain ⟨k, hev⟩ := chartAt_proj_eventuallyEq (proj n v₀) v₀ (mem_chart_source _ _)
  have hfun : writtenInExtChartAt 𝓘(ℝ, TorusModel n) 𝓘(ℝ, TorusModel n) v₀ (proj n) =
      fun v => chartAt (TorusModel n) (proj n v₀) (proj n v) := by
    funext v; rfl
  rw [hfun, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hderiv : HasFDerivAt (fun v : TorusModel n => v + k) (ContinuousLinearMap.id ℝ (TorusModel n)) v₀ := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) v₀).add (hasFDerivAt_const (𝕜 := ℝ) k v₀)
  exact hderiv.congr_of_eventuallyEq hev

theorem mfderiv_proj (n : ℕ) (v₀ : TorusModel n) :
    mfderiv 𝓘(ℝ, TorusModel n) 𝓘(ℝ, TorusModel n) (proj n) v₀ =
      ContinuousLinearMap.id ℝ (TorusModel n) :=
  (hasMFDerivAt_proj n v₀).mfderiv

theorem tangentCoordChange_eq_id (p₁ p₂ p : Torus n)
    (h1 : p ∈ (chartAt (TorusModel n) p₁).source)
    (h2 : p ∈ (chartAt (TorusModel n) p₂).source) :
    tangentCoordChange 𝓘(ℝ, TorusModel n) p₁ p₂ p = ContinuousLinearMap.id ℝ (TorusModel n) := by
  set v₀ := extChartAt 𝓘(ℝ, TorusModel n) p₁ p
  have hleft : proj n v₀ = p := (extChartAt 𝓘(ℝ, TorusModel n) p₁).left_inv (by rwa [extChartAt_source])
  have hmem : proj n v₀ ∈ (chartAt (TorusModel n) p₂).source := by rwa [hleft]
  obtain ⟨k, hev⟩ := chartAt_proj_eventuallyEq p₂ v₀ hmem
  have hfun : (extChartAt 𝓘(ℝ, TorusModel n) p₂ ∘ (extChartAt 𝓘(ℝ, TorusModel n) p₁).symm) =
      fun v => chartAt (TorusModel n) p₂ (proj n v) := by
    funext v; rfl
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ, hev.fderiv_eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) v₀).add (hasFDerivAt_const (𝕜 := ℝ) k v₀)).fderiv.trans (by simp)

/-! ### 2. Coordinate projections, `stdJ`, and `stdOmega` -/

/-- Index `0` (`x`) in `Fin (2 * n + 2)`. -/
def idxX (n : ℕ) : Fin (2 * n + 2) := ⟨0, Nat.succ_pos _⟩

/-- Index `1` (`y`) in `Fin (2 * n + 2)`. -/
def idxY (n : ℕ) : Fin (2 * n + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩

/-- Index `2 * j + 2` (`θ_j`) in `Fin (2 * n + 2)`. -/
def idxAngle (n : ℕ) (j : Fin n) : Fin (2 * n + 2) :=
  ⟨2 * j.val + 2, by have := j.isLt; linarith only [this]⟩

/-- `x` circle coordinate on `Torus n`. -/
def xCoord (p : Torus n) : TimeCircle := p.coord (idxX n)

/-- `y` circle coordinate on `Torus n`. -/
def yCoord (p : Torus n) : TimeCircle := p.coord (idxY n)

/-- Linear `x`-projection `TorusModel n →L[ℝ] ℝ`. -/
def dxL (n : ℕ) : TorusModel n →L[ℝ] ℝ := ContinuousLinearMap.proj (idxX n)

/-- Linear `y`-projection `TorusModel n →L[ℝ] ℝ`. -/
def dyL (n : ℕ) : TorusModel n →L[ℝ] ℝ := ContinuousLinearMap.proj (idxY n)

/-- Linear angle extractor `TorusModel n → Fin n → ℝ`. -/
def angleModel (n : ℕ) (v : TorusModel n) (j : Fin n) : ℝ := v (idxAngle n j)

/-- Unit `x`-basis vector in `TorusModel n`. -/
def exVec (n : ℕ) : TorusModel n := Pi.single (idxX n) 1

/-- Unit `y`-basis vector in `TorusModel n`. -/
def eyVec (n : ℕ) : TorusModel n := Pi.single (idxY n) 1

theorem dxL_exVec (n : ℕ) : dxL n (exVec n) = 1 := by simp [dxL, exVec]
theorem dyL_exVec (n : ℕ) : dyL n (exVec n) = 0 := by
  simp [dyL, exVec, idxX, idxY]
theorem dxL_eyVec (n : ℕ) : dxL n (eyVec n) = 0 := by
  simp [dxL, eyVec, idxX, idxY]
theorem dyL_eyVec (n : ℕ) : dyL n (eyVec n) = 1 := by simp [dyL, eyVec]

/-- Pairwise partner index swapping `2k ↔ 2k + 1` in `Fin (2 * n + 2)`. -/
def pairIdx (n : ℕ) (i : Fin (2 * n + 2)) : Fin (2 * n + 2) :=
  if h : i.val % 2 = 0 then
    ⟨i.val + 1, by
      have hlt : i.val < 2 * n + 2 := i.isLt
      have hne : i.val ≠ 2 * n + 1 := fun heq => by
        rw [heq] at h
        have : (2 * n + 1) % 2 = 1 := by
          rw [Nat.add_mod, Nat.mul_mod_right]
        rw [this] at h; exact Nat.one_ne_zero h
      exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hlt) (fun h1 => hne (Nat.succ.inj h1))⟩
  else
    ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem pairIdx_invol (n : ℕ) (i : Fin (2 * n + 2)) : pairIdx n (pairIdx n i) = i := by
  apply Fin.ext
  unfold pairIdx
  by_cases h : i.val % 2 = 0
  · rw [dif_pos h]
    have h1 : (i.val + 1) % 2 ≠ 0 := by
      rw [Nat.add_mod, h]; norm_num
    rw [dif_neg h1]
    exact Nat.add_sub_cancel i.val 1
  · rw [dif_neg h]
    have hpos : 1 ≤ i.val := by
      rcases Nat.eq_zero_or_pos i.val with h0 | hp
      · exact absurd (by simp [h0]) h
      · exact hp
    have hmod : i.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one i.val).resolve_left h
    have h1 : (i.val - 1) % 2 = 0 := by
      have heq : i.val = (i.val - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      rcases Nat.mod_two_eq_zero_or_one (i.val - 1) with hz | ho
      · exact hz
      · exfalso
        have : i.val % 2 = 0 := by rw [heq, Nat.add_mod, ho]
        rw [hmod] at this; exact Nat.one_ne_zero this
    rw [dif_pos h1]
    exact Nat.sub_add_cancel hpos

/-- Standard complex structure on `TorusModel n`: `(v_{2k}, v_{2k+1}) ↦ (-v_{2k+1}, v_{2k})`. -/
def stdJ (n : ℕ) : TorusModel n →L[ℝ] TorusModel n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => if i.val % 2 = 0 then -(v (pairIdx n i)) else v (pairIdx n i)
      map_add' := fun u v => by
        funext i
        dsimp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c v => by
        funext i
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }

theorem stdJ_apply (n : ℕ) (v : TorusModel n) (i : Fin (2 * n + 2)) :
    stdJ n v i = if i.val % 2 = 0 then -(v (pairIdx n i)) else v (pairIdx n i) := rfl

theorem pairIdx_mod_eq_zero_iff (n : ℕ) (i : Fin (2 * n + 2)) :
    (pairIdx n i).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
  unfold pairIdx
  by_cases h : i.val % 2 = 0
  · rw [dif_pos h]
    have h1 : (i.val + 1) % 2 = 1 := by rw [Nat.add_mod, h]
    simp [h, h1]
  · rw [dif_neg h]
    have hpos : 1 ≤ i.val := by
      rcases Nat.eq_zero_or_pos i.val with h0 | hp
      · exact absurd (by simp [h0]) h
      · exact hp
    have hmod : i.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one i.val).resolve_left h
    have h1 : (i.val - 1) % 2 = 0 := by
      have heq : i.val = (i.val - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      rcases Nat.mod_two_eq_zero_or_one (i.val - 1) with hz | ho
      · exact hz
      · exfalso
        have : i.val % 2 = 0 := by rw [heq, Nat.add_mod, ho]
        rw [hmod] at this; exact Nat.one_ne_zero this
    simp [h, h1]

theorem stdJ_sq (n : ℕ) (v : TorusModel n) : stdJ n (stdJ n v) = -v := by
  funext i
  rw [stdJ_apply, stdJ_apply, pairIdx_invol]
  change (if i.val % 2 = 0 then -(if (pairIdx n i).val % 2 = 0 then -(v i) else v i)
    else if (pairIdx n i).val % 2 = 0 then -(v i) else v i) = -(v i)
  by_cases h : i.val % 2 = 0
  · have h' : ¬((pairIdx n i).val % 2 = 0) := by rw [pairIdx_mod_eq_zero_iff]; exact not_not.mpr h
    rw [if_pos h, if_neg h']
  · have h' : (pairIdx n i).val % 2 = 0 := (pairIdx_mod_eq_zero_iff n i).mpr h
    rw [if_neg h, if_pos h']

theorem dxL_stdJ (n : ℕ) (v : TorusModel n) : dxL n (stdJ n v) = -(dyL n v) := by
  change stdJ n v (idxX n) = -(v (idxY n))
  rw [stdJ_apply]
  have h0 : (idxX n).val % 2 = 0 := by simp [idxX]
  have hp : pairIdx n (idxX n) = idxY n := by apply Fin.ext; simp [pairIdx, idxX, idxY]
  rw [if_pos h0, hp]

theorem dyL_stdJ (n : ℕ) (v : TorusModel n) : dyL n (stdJ n v) = dxL n v := by
  change stdJ n v (idxY n) = v (idxX n)
  rw [stdJ_apply]
  have h1 : (idxY n).val % 2 ≠ 0 := by simp [idxY]
  have hp : pairIdx n (idxY n) = idxX n := by apply Fin.ext; simp [pairIdx, idxX, idxY]
  rw [if_neg h1, hp]

theorem stdJ_exVec (n : ℕ) : stdJ n (exVec n) = eyVec n := by
  funext i
  rw [stdJ_apply]
  unfold exVec eyVec Pi.single Function.update
  by_cases hi : i = idxY n
  · subst hi
    have h1 : (idxY n).val % 2 ≠ 0 := by simp [idxY]
    have hp : pairIdx n (idxY n) = idxX n := by apply Fin.ext; simp [pairIdx, idxX, idxY]
    simp [h1, hp]
  · have hpi : pairIdx n i ≠ idxX n := by
      intro heq
      apply hi
      have h2 := congrArg (pairIdx n) heq
      rw [pairIdx_invol] at h2
      have hxy : pairIdx n (idxX n) = idxY n := by apply Fin.ext; simp [pairIdx, idxX, idxY]
      exact h2.trans hxy
    simp [hi, hpi]

/-- Even index `2 * k` in `Fin (2 * n + 2)`. -/
def evenIdx (n : ℕ) (k : Fin (n + 1)) : Fin (2 * n + 2) :=
  ⟨2 * k.val, by have := k.isLt; linarith only [this]⟩

/-- Odd index `2 * k + 1` in `Fin (2 * n + 2)`. -/
def oddIdx (n : ℕ) (k : Fin (n + 1)) : Fin (2 * n + 2) :=
  ⟨2 * k.val + 1, by have := k.isLt; linarith only [this]⟩

/-- Standard constant symplectic form `∑_{k=0}^n (u_{2k} v_{2k+1} - u_{2k+1} v_{2k})` on `TorusModel n`. -/
def stdOmega (n : ℕ) : LinearMap.BilinForm ℝ (TorusModel n) :=
  LinearMap.mk₂ ℝ
    (fun u v => ∑ k : Fin (n + 1),
      (u (evenIdx n k) * v (oddIdx n k) - u (oddIdx n k) * v (evenIdx n k)))
    (fun u₁ u₂ v => by
      dsimp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply]; ring)
    (fun c u v => by
      dsimp only
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ => by
      dsimp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply]; ring)
    (fun c u v => by
      dsimp only
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem stdOmega_skew (n : ℕ) (u v : TorusModel n) : stdOmega n u v = -(stdOmega n v u) := by
  change ∑ k : Fin (n + 1), _ = -(∑ k : Fin (n + 1), _)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem stdOmega_stdJ_eq_sum_sq (n : ℕ) (v : TorusModel n) :
    stdOmega n v (stdJ n v) =
      ∑ k : Fin (n + 1), (v (evenIdx n k) ^ 2 + v (oddIdx n k) ^ 2) := by
  change ∑ k : Fin (n + 1), _ = _
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : (evenIdx n k).val % 2 = 0 := Nat.mul_mod_right 2 k.val
  have h1 : (oddIdx n k).val % 2 ≠ 0 := by
    change (2 * k.val + 1) % 2 ≠ 0
    rw [Nat.add_mod, Nat.mul_mod_right]; norm_num
  have hp0 : pairIdx n (evenIdx n k) = oddIdx n k := by
    apply Fin.ext; unfold pairIdx; rw [dif_pos h0]; rfl
  have hp1 : pairIdx n (oddIdx n k) = evenIdx n k := by
    apply Fin.ext; unfold pairIdx; rw [dif_neg h1]; exact Nat.add_sub_cancel (2 * k.val) 1
  rw [stdJ_apply, stdJ_apply, if_pos h0, if_neg h1, hp0, hp1]
  ring

theorem norm_sq_le_stdOmega_stdJ (n : ℕ) (v : TorusModel n) :
    ‖v‖ ^ 2 ≤ stdOmega n v (stdJ n v) := by
  rw [stdOmega_stdJ_eq_sum_sq]
  have hnonneg : ∀ k : Fin (n + 1),
      0 ≤ v (evenIdx n k) ^ 2 + v (oddIdx n k) ^ 2 :=
    fun k => by positivity
  have hcoord : ∀ i : Fin (2 * n + 2), ‖v i‖ ^ 2 ≤
      ∑ k : Fin (n + 1), (v (evenIdx n k) ^ 2 + v (oddIdx n k) ^ 2) := by
    intro i
    let k : Fin (n + 1) := ⟨i.val / 2, Nat.div_lt_of_lt_mul (by have := i.isLt; linarith only [this])⟩
    have hle := Finset.single_le_sum (fun m _ => hnonneg m) (Finset.mem_univ k)
    rw [Real.norm_eq_abs, sq_abs]
    have hdm := Nat.div_add_mod i.val 2
    by_cases hev : i.val % 2 = 0
    · have hi : i = evenIdx n k := Fin.ext (by change i.val = 2 * (i.val / 2); linarith only [hdm, hev])
      rw [hi]
      linarith only [hle, sq_nonneg (v (oddIdx n k))]
    · have hmod : i.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one i.val).resolve_left hev
      have hi : i = oddIdx n k := Fin.ext (by change i.val = 2 * (i.val / 2) + 1; linarith only [hdm, hmod])
      rw [hi]
      linarith only [hle, sq_nonneg (v (evenIdx n k))]
  have hnorm_le : ‖v‖ ≤ Real.sqrt (∑ k : Fin (n + 1),
      (v (evenIdx n k) ^ 2 + v (oddIdx n k) ^ 2)) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    exact Real.le_sqrt_of_sq_le (hcoord i)
  have hsum_nn : 0 ≤ ∑ k : Fin (n + 1), (v (evenIdx n k) ^ 2 + v (oddIdx n k) ^ 2) :=
    Finset.sum_nonneg fun k _ => hnonneg k
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (∑ k : Fin (n + 1),
          (v (evenIdx n k) ^ 2 + v (oddIdx n k) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ∑ k : Fin (n + 1), (v (evenIdx n k) ^ 2 + v (oddIdx n k) ^ 2) :=
        Real.sq_sqrt hsum_nn

theorem stdOmega_exVec_eyVec (n : ℕ) : stdOmega n (exVec n) (eyVec n) = 1 := by
  rw [← stdJ_exVec n, stdOmega_stdJ_eq_sum_sq]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [exVec, evenIdx, oddIdx, idxX]
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    have h1 : evenIdx n k ≠ idxX n := fun h => by
      have hv := congrArg Fin.val h
      change 2 * k.val = 0 at hv
      exact hk0 (by linarith only [hv])
    have h2 : oddIdx n k ≠ idxX n := fun h => by
      have hv := congrArg Fin.val h
      change 2 * k.val + 1 = 0 at hv
      linarith only [hv]
    simp [exVec, h1, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 3. Parameter curve `w ↦ proj (a * w.re, b₀ + a * w.im, θ)` -/

/-- Lift `(x, y, θ)` into `TorusModel n` (setting odd dummy coordinates to `0`). -/
def mkModel (n : ℕ) (x y : ℝ) (θ : Fin n → ℝ) : TorusModel n := fun i =>
  if h0 : i.val = 0 then x
  else if h1 : i.val = 1 then y
  else if h2 : i.val % 2 = 0 then
    θ ⟨(i.val - 2) / 2, Nat.div_lt_of_lt_mul (by
      have hi2 : 2 ≤ i.val := by
        cases hv : i.val with
        | zero => exact absurd hv h0
        | succ k =>
          cases k with
          | zero => exact absurd hv h1
          | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
      have hsub := Nat.sub_add_cancel hi2
      have hlt := i.isLt
      linarith only [hsub, hlt])⟩
  else 0

theorem mkModel_idxX (n : ℕ) (x y : ℝ) (θ : Fin n → ℝ) : mkModel n x y θ (idxX n) = x := by
  simp [mkModel, idxX]

theorem mkModel_idxY (n : ℕ) (x y : ℝ) (θ : Fin n → ℝ) : mkModel n x y θ (idxY n) = y := by
  simp [mkModel, idxY]

theorem mkModel_idxAngle (n : ℕ) (x y : ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    mkModel n x y θ (idxAngle n j) = θ j := by
  unfold mkModel idxAngle
  have h0 : 2 * j.val + 2 ≠ 0 := by positivity
  have h1 : 2 * j.val + 2 ≠ 1 := by
    have : 2 ≤ 2 * j.val + 2 := Nat.le_add_left 2 (2 * j.val)
    linarith only [this]
  have h2 : (2 * j.val + 2) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  rw [dif_neg h0, dif_neg h1, dif_pos h2]
  congr 1
  apply Fin.ext
  change (2 * j.val + 2 - 2) / 2 = j.val
  rw [Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left j.val (by norm_num)

/-- Odd partner index `2 * j + 3` of `idxAngle n j` in `Fin (2 * n + 2)`. -/
def idxOddAngle (n : ℕ) (j : Fin n) : Fin (2 * n + 2) :=
  ⟨2 * j.val + 3, by have := j.isLt; linarith only [this]⟩

theorem mkModel_idxOddAngle (n : ℕ) (x y : ℝ) (θ : Fin n → ℝ) (j : Fin n) :
    mkModel n x y θ (idxOddAngle n j) = 0 := by
  unfold mkModel idxOddAngle
  have h0 : 2 * j.val + 3 ≠ 0 := Nat.succ_ne_zero _
  have h1 : 2 * j.val + 3 ≠ 1 := by
    have : 3 ≤ 2 * j.val + 3 := Nat.le_add_left 3 (2 * j.val)
    linarith only [this]
  have h2 : ¬ ((2 * j.val + 3) % 2 = 0) := by
    rw [Nat.add_mod, Nat.mul_mod_right]; norm_num
  rw [dif_neg h0, dif_neg h1, dif_neg h2]

theorem pairIdx_idxAngle (n : ℕ) (j : Fin n) : pairIdx n (idxAngle n j) = idxOddAngle n j := by
  apply Fin.ext
  unfold pairIdx idxAngle idxOddAngle
  have h : (2 * j.val + 2) % 2 = 0 := by rw [Nat.add_mod, Nat.mul_mod_right]
  rw [dif_pos h]

theorem pairIdx_idxOddAngle (n : ℕ) (j : Fin n) : pairIdx n (idxOddAngle n j) = idxAngle n j := by
  apply Fin.ext
  unfold pairIdx idxAngle idxOddAngle
  have h : ¬ ((2 * j.val + 3) % 2 = 0) := by
    rw [Nat.add_mod, Nat.mul_mod_right]; norm_num
  rw [dif_neg h]
  exact Nat.add_sub_cancel (2 * j.val + 2) 1

theorem mkModel_contDiff (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fx fy : F → ℝ} {fθ : F → Fin n → ℝ}
    (hfx : ContDiff ℝ ∞ fx) (hfy : ContDiff ℝ ∞ fy) (hfθ : ContDiff ℝ ∞ fθ) :
    ContDiff ℝ ∞ (fun q : F => mkModel n (fx q) (fy q) (fθ q)) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold mkModel
  split_ifs
  · exact hfx
  · exact hfy
  · exact (contDiff_apply ℝ ℝ _).comp hfθ
  · exact contDiff_const

/-! ### 4. Global smooth simplex evaluation `torusSimplex`, Morse velocity `torusVel`, and `torusEndo` -/

theorem equivIco_sub_int (u : ℝ) :
    ∃ k : ℤ, (AddCircle.equivIco (1 : ℝ) 0 (TimeCircle.proj u).val).val = u + k := by
  set r := (AddCircle.equivIco (1 : ℝ) 0 (TimeCircle.proj u).val).val
  have hrc : (r : AN.FloerTime) = (u : AN.FloerTime) :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (u : AN.FloerTime)
  have hsub : ((r - u : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.mk_sub, hrc, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨k, by linarith only [hk]⟩

/-- Representative angles in `[0, 1)` of the `n` simplex-circle coordinates of `p : Torus n`. -/
def torusAngles (n : ℕ) (p : Torus n) (j : Fin n) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 (p.coord (idxAngle n j)).val).val

/-- Global smooth simplex evaluation `Torus n → AN.FloerSimplex n` (no cutoff or `|x| ≤ 1/4` restriction). -/
def torusSimplex (n : ℕ) (p : Torus n) : AN.FloerSimplex n :=
  angleSimplex n (torusAngles n p)

theorem torusSimplex_proj (n : ℕ) (v : TorusModel n) :
    torusSimplex n (proj n v) = angleSimplex n (angleModel n v) := by
  unfold torusSimplex
  refine angleSimplex_periodic n (angleModel n v) (torusAngles n (proj n v)) fun j => ?_
  exact equivIco_sub_int (angleModel n v j)

theorem contMDiff_torusSimplex_val (n : ℕ) :
    ContMDiff 𝓘(ℝ, TorusModel n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun p : Torus n => (torusSimplex n p).val) := by
  intro p₀
  rw [contMDiffAt_iff]
  have hchart_eq : (fun v : TorusModel n => (torusSimplex n ((extChartAt 𝓘(ℝ, TorusModel n) p₀).symm v)).val) =
      fun v : TorusModel n => (angleSimplex n (angleModel n v)).val := by
    funext v
    rw [extChartAt_symm_eq_proj, torusSimplex_proj]
  have hangle_cd : ContDiff ℝ ∞ (angleModel n) :=
    contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (idxAngle n j)
  have hcd : ContDiff ℝ ∞ (fun v : TorusModel n => (angleSimplex n (angleModel n v)).val) :=
    (contDiff_angleSimplex_val n).comp hangle_cd
  have hcont_at : ContinuousAt (fun p : Torus n => (torusSimplex n p).val) p₀ := by
    have h1 := hcd.continuous.continuousAt (x := extChartAt 𝓘(ℝ, TorusModel n) p₀ p₀)
    have h2 := h1.comp (continuousAt_extChartAt (I := 𝓘(ℝ, TorusModel n)) p₀)
    refine h2.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, TorusModel n)) p₀] with p hp
    have hleft := (extChartAt 𝓘(ℝ, TorusModel n) p₀).left_inv hp
    have hval := congr_fun hchart_eq (extChartAt 𝓘(ℝ, TorusModel n) p₀ p)
    rw [hleft] at hval
    exact hval.symm
  refine ⟨hcont_at, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_def, id_eq,
    ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  rw [hchart_eq]
  exact hcd.contDiffAt

theorem torusSimplex_mkModel_eq (n : ℕ) (x y : ℝ) (θ : Fin n → ℝ) :
    torusSimplex n (proj n (mkModel n x y θ)) = angleSimplex n θ := by
  rw [torusSimplex_proj]
  have hang : angleModel n (mkModel n x y θ) = θ := funext fun k => mkModel_idxAngle n x y θ k
  rw [hang]

/-- Smooth Morse-lift vector field `V(p) ∈ TorusModel n` supported in the `idxAngle` coordinates. -/
def torusVel (n : ℕ) (p : Torus n) : TorusModel n :=
  mkModel n 0 0 (angleVel n (torusAngles n p))

theorem dxL_torusVel (n : ℕ) (p : Torus n) : dxL n (torusVel n p) = 0 :=
  mkModel_idxX n 0 0 (angleVel n (torusAngles n p))

theorem dyL_torusVel (n : ℕ) (p : Torus n) : dyL n (torusVel n p) = 0 :=
  mkModel_idxY n 0 0 (angleVel n (torusAngles n p))

theorem torusVel_idxAngle (n : ℕ) (p : Torus n) (j : Fin n) :
    torusVel n p (idxAngle n j) = angleVel n (torusAngles n p) j :=
  mkModel_idxAngle n 0 0 (angleVel n (torusAngles n p)) j

theorem torusVel_idxOddAngle (n : ℕ) (p : Torus n) (j : Fin n) :
    torusVel n p (idxOddAngle n j) = 0 :=
  mkModel_idxOddAngle n 0 0 (angleVel n (torusAngles n p)) j

theorem torusVel_proj (n : ℕ) (v : TorusModel n) :
    torusVel n (proj n v) = mkModel n 0 0 (angleVel n (angleModel n v)) := by
  unfold torusVel
  exact congrArg (mkModel n 0 0)
    (angleVel_periodic n (angleModel n v) (torusAngles n (proj n v)) fun j =>
      equivIco_sub_int (angleModel n v j))

theorem contDiff_torusVel_proj (n : ℕ) :
    ContDiff ℝ ∞ (fun v : TorusModel n => torusVel n (proj n v)) := by
  have heq : (fun v : TorusModel n => torusVel n (proj n v)) =
      fun v => mkModel n 0 0 (angleVel n (angleModel n v)) :=
    funext fun v => torusVel_proj n v
  rw [heq]
  have hangle_cd : ContDiff ℝ ∞ (angleModel n) :=
    contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (idxAngle n j)
  exact mkModel_contDiff n contDiff_const contDiff_const ((contDiff_angleVel n).comp hangle_cd)

theorem continuous_torusVel (n : ℕ) : Continuous (torusVel n) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have h1 := (contDiff_torusVel_proj n).continuous.continuousAt (x := extChartAt 𝓘(ℝ, TorusModel n) p₀ p₀)
  have h2 := h1.comp (continuousAt_extChartAt (I := 𝓘(ℝ, TorusModel n)) p₀)
  refine h2.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, TorusModel n)) p₀] with p hp
  have hleft := (extChartAt 𝓘(ℝ, TorusModel n) p₀).left_inv hp
  change torusVel n (proj n (extChartAt 𝓘(ℝ, TorusModel n) p₀ p)) = torusVel n p
  rw [← extChartAt_symm_eq_proj p₀, hleft]

/-- Sheared almost complex structure `J_torus(p)` on `Torus n`:
`J_torus(p)(v) = stdJ v - dxL(v) • stdJ(V(p)) - dyL(v) • V(p)`. -/
def torusEndo (n : ℕ) (p : Torus n) : TorusModel n →L[ℝ] TorusModel n :=
  stdJ n - (dxL n).smulRight (stdJ n (torusVel n p)) - (dyL n).smulRight (torusVel n p)

theorem torusEndo_apply (n : ℕ) (p : Torus n) (v : TorusModel n) :
    torusEndo n p v = stdJ n v - dxL n v • stdJ n (torusVel n p) - dyL n v • torusVel n p := rfl

theorem dxL_torusEndo (n : ℕ) (p : Torus n) (v : TorusModel n) :
    dxL n (torusEndo n p v) = -(dyL n v) := by
  rw [torusEndo_apply, map_sub, map_sub, _root_.map_smul, _root_.map_smul,
    dxL_stdJ, dxL_stdJ, dyL_torusVel, dxL_torusVel]
  simp

theorem dyL_torusEndo (n : ℕ) (p : Torus n) (v : TorusModel n) :
    dyL n (torusEndo n p v) = dxL n v := by
  rw [torusEndo_apply, map_sub, map_sub, _root_.map_smul, _root_.map_smul,
    dyL_stdJ, dyL_stdJ, dxL_torusVel, dyL_torusVel]
  simp

theorem torusEndo_sq (n : ℕ) (p : Torus n) (v : TorusModel n) :
    torusEndo n p (torusEndo n p v) = -v := by
  rw [torusEndo_apply, dxL_torusEndo, dyL_torusEndo, torusEndo_apply,
    map_sub, map_sub, _root_.map_smul, _root_.map_smul, stdJ_sq, stdJ_sq]
  module

theorem torusEndo_apply_exVec_add_vel (n : ℕ) (p : Torus n) :
    torusEndo n p (exVec n + torusVel n p) = eyVec n := by
  rw [torusEndo_apply, map_add, map_add, map_add, stdJ_exVec, dxL_exVec, dxL_torusVel,
    dyL_exVec, dyL_torusVel]
  simp

theorem torusEndo_idxAngle (n : ℕ) (p : Torus n) (v : TorusModel n) (j : Fin n) :
    torusEndo n p v (idxAngle n j) =
      -(v (idxOddAngle n j)) - dyL n v * torusVel n p (idxAngle n j) := by
  rw [torusEndo_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hev : (idxAngle n j).val % 2 = 0 := by
    change (2 * j.val + 2) % 2 = 0
    rw [Nat.add_mod, Nat.mul_mod_right]
  rw [stdJ_apply, stdJ_apply, if_pos hev, if_pos hev, pairIdx_idxAngle, torusVel_idxOddAngle]
  ring

theorem torusEndo_idxOddAngle (n : ℕ) (p : Torus n) (v : TorusModel n) (j : Fin n) :
    torusEndo n p v (idxOddAngle n j) =
      v (idxAngle n j) - dxL n v * torusVel n p (idxAngle n j) := by
  rw [torusEndo_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hodd : ¬ ((idxOddAngle n j).val % 2 = 0) := by
    change ¬ ((2 * j.val + 3) % 2 = 0)
    rw [Nat.add_mod, Nat.mul_mod_right]; norm_num
  rw [stdJ_apply, stdJ_apply, if_neg hodd, if_neg hodd, pairIdx_idxOddAngle, torusVel_idxOddAngle]
  ring

theorem contDiff_torusEndo_proj_apply (n : ℕ) :
    ContDiff ℝ ∞ (fun q : TorusModel n × TorusModel n => torusEndo n (proj n q.1) q.2) := by
  have h1 : ContDiff ℝ ∞ (fun q : TorusModel n × TorusModel n => stdJ n q.2) :=
    (stdJ n).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun q : TorusModel n × TorusModel n =>
      dxL n q.2 • stdJ n (torusVel n (proj n q.1))) :=
    ((dxL n).contDiff.comp contDiff_snd).smul
      ((stdJ n).contDiff.comp ((contDiff_torusVel_proj n).comp contDiff_fst))
  have h3 : ContDiff ℝ ∞ (fun q : TorusModel n × TorusModel n =>
      dyL n q.2 • torusVel n (proj n q.1)) :=
    ((dyL n).contDiff.comp contDiff_snd).smul ((contDiff_torusVel_proj n).comp contDiff_fst)
  exact (h1.sub h2).sub h3

/-! ### 5. Weighted constant symplectic form `torusOmega n K` on `TorusModel n` -/

/-- Weighted constant symplectic form on `TorusModel n`: weight `K` on the base `(x, y)` pair
and weight `1` on each simplex `(u_j, v_j)` pair. -/
def torusOmega (n : ℕ) (K : ℝ) : LinearMap.BilinForm ℝ (TorusModel n) :=
  LinearMap.mk₂ ℝ
    (fun u v =>
      K * (u (idxX n) * v (idxY n) - u (idxY n) * v (idxX n)) +
        ∑ j : Fin n, (u (idxAngle n j) * v (idxOddAngle n j) -
          u (idxOddAngle n j) * v (idxAngle n j)))
    (fun u₁ u₂ v => by
      dsimp only
      have h1 : K * ((u₁ + u₂) (idxX n) * v (idxY n) - (u₁ + u₂) (idxY n) * v (idxX n)) =
          K * (u₁ (idxX n) * v (idxY n) - u₁ (idxY n) * v (idxX n)) +
            K * (u₂ (idxX n) * v (idxY n) - u₂ (idxY n) * v (idxX n)) := by
        simp only [Pi.add_apply]; ring
      rw [h1]
      have h2 : ∑ j : Fin n, ((u₁ + u₂) (idxAngle n j) * v (idxOddAngle n j) -
            (u₁ + u₂) (idxOddAngle n j) * v (idxAngle n j)) =
          ∑ j : Fin n, ((u₁ (idxAngle n j) * v (idxOddAngle n j) -
              u₁ (idxOddAngle n j) * v (idxAngle n j)) +
            (u₂ (idxAngle n j) * v (idxOddAngle n j) -
              u₂ (idxOddAngle n j) * v (idxAngle n j))) :=
        Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
      rw [h2, Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      dsimp only
      rw [smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · simp only [Pi.smul_apply, smul_eq_mul]; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun u v₁ v₂ => by
      dsimp only
      have h1 : K * (u (idxX n) * (v₁ + v₂) (idxY n) - u (idxY n) * (v₁ + v₂) (idxX n)) =
          K * (u (idxX n) * v₁ (idxY n) - u (idxY n) * v₁ (idxX n)) +
            K * (u (idxX n) * v₂ (idxY n) - u (idxY n) * v₂ (idxX n)) := by
        simp only [Pi.add_apply]; ring
      rw [h1]
      have h2 : ∑ j : Fin n, (u (idxAngle n j) * (v₁ + v₂) (idxOddAngle n j) -
            u (idxOddAngle n j) * (v₁ + v₂) (idxAngle n j)) =
          ∑ j : Fin n, ((u (idxAngle n j) * v₁ (idxOddAngle n j) -
              u (idxOddAngle n j) * v₁ (idxAngle n j)) +
            (u (idxAngle n j) * v₂ (idxOddAngle n j) -
              u (idxOddAngle n j) * v₂ (idxAngle n j))) :=
        Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
      rw [h2, Finset.sum_add_distrib]
      ring)
    (fun c u v => by
      dsimp only
      rw [smul_eq_mul, mul_add, Finset.mul_sum]
      congr 1
      · simp only [Pi.smul_apply, smul_eq_mul]; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem torusOmega_apply (n : ℕ) (K : ℝ) (u v : TorusModel n) :
    torusOmega n K u v =
      K * (u (idxX n) * v (idxY n) - u (idxY n) * v (idxX n)) +
        ∑ j : Fin n, (u (idxAngle n j) * v (idxOddAngle n j) -
          u (idxOddAngle n j) * v (idxAngle n j)) := rfl

theorem torusOmega_skew (n : ℕ) (K : ℝ) (u v : TorusModel n) :
    torusOmega n K u v = -(torusOmega n K v u) := by
  rw [torusOmega_apply, torusOmega_apply]
  have hsum : ∑ j : Fin n, (u (idxAngle n j) * v (idxOddAngle n j) -
      u (idxOddAngle n j) * v (idxAngle n j)) =
    -(∑ j : Fin n, (v (idxAngle n j) * u (idxOddAngle n j) -
      v (idxOddAngle n j) * u (idxAngle n j))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

theorem torusOmega_exVec_add_vel_eyVec (n : ℕ) (K : ℝ) (p : Torus n) :
    torusOmega n K (exVec n + torusVel n p) (eyVec n) = K := by
  rw [torusOmega_apply]
  have h1 : (exVec n + torusVel n p) (idxX n) = 1 := by
    change dxL n (exVec n + torusVel n p) = 1
    rw [map_add, dxL_exVec, dxL_torusVel, add_zero]
  have h2 : (exVec n + torusVel n p) (idxY n) = 0 := by
    change dyL n (exVec n + torusVel n p) = 0
    rw [map_add, dyL_exVec, dyL_torusVel, add_zero]
  have h3 : eyVec n (idxX n) = 0 := dxL_eyVec n
  have h4 : eyVec n (idxY n) = 1 := dyL_eyVec n
  have hsum : ∑ j : Fin n, ((exVec n + torusVel n p) (idxAngle n j) * eyVec n (idxOddAngle n j) -
      (exVec n + torusVel n p) (idxOddAngle n j) * eyVec n (idxAngle n j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have ha : eyVec n (idxAngle n j) = 0 := by
      have hne : idxAngle n j ≠ idxY n := fun h => by
        have hv := congrArg Fin.val h; change 2 * j.val + 2 = 1 at hv; linarith only [hv]
      exact Pi.single_eq_of_ne hne (1 : ℝ)
    have hb : eyVec n (idxOddAngle n j) = 0 := by
      have hne : idxOddAngle n j ≠ idxY n := fun h => by
        have hv := congrArg Fin.val h; change 2 * j.val + 3 = 1 at hv; linarith only [hv]
      exact Pi.single_eq_of_ne hne (1 : ℝ)
    rw [ha, hb]
    ring
  rw [h1, h2, h3, h4, hsum]
  ring

theorem torusOmega_torusEndo_lower (n : ℕ) (K : ℝ) (p : Torus n) (v : TorusModel n) :
    (K - (1 / 2) * ∑ j : Fin n, (torusVel n p (idxAngle n j)) ^ 2) *
        (dxL n v ^ 2 + dyL n v ^ 2) +
      (1 / 2) * ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) ≤
      torusOmega n K v (torusEndo n p v) := by
  rw [torusOmega_apply]
  have hbase : v (idxX n) * torusEndo n p v (idxY n) - v (idxY n) * torusEndo n p v (idxX n) =
      dxL n v ^ 2 + dyL n v ^ 2 := by
    change dxL n v * dyL n (torusEndo n p v) - dyL n v * dxL n (torusEndo n p v) = _
    rw [dxL_torusEndo, dyL_torusEndo]
    ring
  rw [hbase]
  have hterm : ∀ j : Fin n,
      (1 / 2) * (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) -
        (1 / 2) * (torusVel n p (idxAngle n j)) ^ 2 * (dxL n v ^ 2 + dyL n v ^ 2) ≤
      v (idxAngle n j) * torusEndo n p v (idxOddAngle n j) -
        v (idxOddAngle n j) * torusEndo n p v (idxAngle n j) := by
    intro j
    rw [torusEndo_idxAngle, torusEndo_idxOddAngle]
    have hsq1 : 0 ≤ (v (idxAngle n j) - dxL n v * torusVel n p (idxAngle n j)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (v (idxOddAngle n j) + dyL n v * torusVel n p (idxAngle n j)) ^ 2 := sq_nonneg _
    nlinarith only [hsq1, hsq2]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  linarith only [hsum]

theorem norm_sq_le_base_add_fiber (n : ℕ) (v : TorusModel n) :
    ‖v‖ ^ 2 ≤ (dxL n v ^ 2 + dyL n v ^ 2) +
      ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) := by
  have hnn : 0 ≤ (dxL n v ^ 2 + dyL n v ^ 2) +
      ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) := by
    have h1 : 0 ≤ ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) :=
      Finset.sum_nonneg fun j _ => by positivity
    positivity
  have hcoord : ∀ i : Fin (2 * n + 2), ‖v i‖ ^ 2 ≤
      (dxL n v ^ 2 + dyL n v ^ 2) +
        ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
    have hsum_nn : 0 ≤ ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) :=
      Finset.sum_nonneg fun j _ => by positivity
    by_cases h0 : i.val = 0
    · have hi : i = idxX n := Fin.ext h0
      rw [hi]; change (dxL n v) ^ 2 ≤ _
      linarith only [sq_nonneg (dyL n v), hsum_nn]
    · by_cases h1 : i.val = 1
      · have hi : i = idxY n := Fin.ext h1
        rw [hi]; change (dyL n v) ^ 2 ≤ _
        linarith only [sq_nonneg (dxL n v), hsum_nn]
      · have hi2 : 2 ≤ i.val := by
          cases hv : i.val with
          | zero => exact absurd hv h0
          | succ k =>
            cases k with
            | zero => exact absurd hv h1
            | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
        have hsub := Nat.sub_add_cancel hi2
        have hlt := i.isLt
        let j : Fin n := ⟨(i.val - 2) / 2, Nat.div_lt_of_lt_mul (by linarith only [hsub, hlt])⟩
        have hle := Finset.single_le_sum (fun k _ => (by positivity : 0 ≤ v (idxAngle n k) ^ 2 + v (idxOddAngle n k) ^ 2))
          (Finset.mem_univ j)
        have hdm := Nat.div_add_mod (i.val - 2) 2
        by_cases hev : i.val % 2 = 0
        · have hmod : (i.val - 2) % 2 = 0 := by
            have := Nat.add_mod (i.val - 2) 2 2
            rw [hsub, hev] at this
            simpa using this.symm
          have hi : i = idxAngle n j := Fin.ext (by
            change i.val = 2 * ((i.val - 2) / 2) + 2; linarith only [hsub, hdm, hmod])
          rw [hi]
          linarith only [hle, sq_nonneg (dxL n v), sq_nonneg (dyL n v), sq_nonneg (v (idxOddAngle n j))]
        · have hmod1 : i.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one i.val).resolve_left hev
          have hmod : (i.val - 2) % 2 = 1 := by
            have := Nat.add_mod (i.val - 2) 2 2
            rw [hsub, hmod1] at this
            simpa using this.symm
          have hi : i = idxOddAngle n j := Fin.ext (by
            change i.val = 2 * ((i.val - 2) / 2) + 3; linarith only [hsub, hdm, hmod])
          rw [hi]
          linarith only [hle, sq_nonneg (dxL n v), sq_nonneg (dyL n v), sq_nonneg (v (idxAngle n j))]
  have hnorm_le : ‖v‖ ≤ Real.sqrt ((dxL n v ^ 2 + dyL n v ^ 2) +
      ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2)) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    exact Real.le_sqrt_of_sq_le (hcoord i)
  calc ‖v‖ ^ 2 ≤ (Real.sqrt ((dxL n v ^ 2 + dyL n v ^ 2) +
          ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (dxL n v ^ 2 + dyL n v ^ 2) +
          ∑ j : Fin n, (v (idxAngle n j) ^ 2 + v (idxOddAngle n j) ^ 2) :=
        Real.sq_sqrt hnn

/-! ### 6. Lifted parameter curve `torusCurveLift` along a rescaled Morse path -/

/-- Smooth curve `ℂ → Torus n` lifting `(t₀, r, α)` to `(r/(2π) w.re, (t₀ + r w.im)/(2π), α(w.re))`. -/
def torusCurveLift (n : ℕ) (t₀ r : ℝ) (α : ℝ → (Fin n → ℝ)) (w : ℂ) : Torus n :=
  proj n (mkModel n ((r / (2 * Real.pi)) * w.re) ((t₀ + r * w.im) / (2 * Real.pi)) (α w.re))

/-- Linear derivative `ℂ →L[ℝ] TorusModel n` sending `1 ↦ a • exVec + mkModel 0 0 v` and `I ↦ a • eyVec`. -/
def torusCurveLiftDeriv (n : ℕ) (a : ℝ) (v : Fin n → ℝ) : ℂ →L[ℝ] TorusModel n :=
  Complex.reCLM.smulRight (a • exVec n + mkModel n 0 0 v) +
    Complex.imCLM.smulRight (a • eyVec n)

theorem torusCurveLiftDeriv_one (n : ℕ) (a : ℝ) (v : Fin n → ℝ) :
    torusCurveLiftDeriv n a v (1 : ℂ) = a • exVec n + mkModel n 0 0 v := by
  simp [torusCurveLiftDeriv]

theorem torusCurveLiftDeriv_I (n : ℕ) (a : ℝ) (v : Fin n → ℝ) :
    torusCurveLiftDeriv n a v Complex.I = a • eyVec n := by
  simp [torusCurveLiftDeriv]

theorem contMDiff_torusCurveLift (n : ℕ) (t₀ r : ℝ) {α : ℝ → (Fin n → ℝ)}
    (hα : ContDiff ℝ ∞ α) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) ∞ (torusCurveLift n t₀ r α) := by
  have h1 : ContDiff ℝ ∞ (fun w : ℂ => (r / (2 * Real.pi)) * w.re) :=
    contDiff_const.mul Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ (fun w : ℂ => (t₀ + r * w.im) / (2 * Real.pi)) :=
    (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).div_const (2 * Real.pi)
  have h3 : ContDiff ℝ ∞ (fun w : ℂ => α w.re) := hα.comp Complex.reCLM.contDiff
  exact (contMDiff_proj n).comp (mkModel_contDiff n h1 h2 h3).contMDiff

theorem hasMFDerivAt_torusCurveLift (n : ℕ) (t₀ r : ℝ) {α : ℝ → (Fin n → ℝ)}
    {v : Fin n → ℝ} {w : ℂ} (hα : ∀ j, HasDerivAt (fun s => α s j) (v j) w.re) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TorusModel n) (torusCurveLift n t₀ r α) w
      (torusCurveLiftDeriv n (r / (2 * Real.pi)) v) := by
  set a : ℝ := r / (2 * Real.pi)
  have hfd : HasFDerivAt
      (fun z : ℂ => mkModel n (a * z.re) ((t₀ + r * z.im) / (2 * Real.pi)) (α z.re))
      (torusCurveLiftDeriv n a v) w := by
    have hpi : torusCurveLiftDeriv n a v =
        ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i).comp (torusCurveLiftDeriv n a v) := by
      ext z i; rfl
    rw [hpi, hasFDerivAt_pi]
    intro i
    have hcomp_eq : (ContinuousLinearMap.proj i).comp (torusCurveLiftDeriv n a v) =
        (torusCurveLiftDeriv n a v 1 i) • Complex.reCLM +
          (torusCurveLiftDeriv n a v Complex.I i) • Complex.imCLM := by
      ext z
      have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
        apply Complex.ext <;> simp
      change torusCurveLiftDeriv n a v z i =
        torusCurveLiftDeriv n a v 1 i * z.re + torusCurveLiftDeriv n a v Complex.I i * z.im
      conv_lhs => rw [hz]
      simp only [map_add, _root_.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcomp_eq, torusCurveLiftDeriv_one, torusCurveLiftDeriv_I]
    by_cases h0 : i.val = 0
    · have hi : i = idxX n := Fin.ext h0
      rw [hi]
      have hfn : (fun z : ℂ => mkModel n (a * z.re) ((t₀ + r * z.im) / (2 * Real.pi)) (α z.re) (idxX n)) =
          fun z : ℂ => a * z.re := funext fun z => mkModel_idxX n _ _ _
      rw [hfn]
      have h1 : (a • exVec n + mkModel n 0 0 v) (idxX n) = a := by
        simp [exVec, mkModel_idxX]
      have h2 : (a • eyVec n) (idxX n) = 0 := by simp [eyVec, idxX, idxY]
      rw [h1, h2, zero_smul, add_zero]
      exact Complex.reCLM.hasFDerivAt.const_mul a
    · by_cases h1 : i.val = 1
      · have hi : i = idxY n := Fin.ext h1
        rw [hi]
        have hfn : (fun z : ℂ => mkModel n (a * z.re) ((t₀ + r * z.im) / (2 * Real.pi)) (α z.re) (idxY n)) =
            fun z : ℂ => t₀ / (2 * Real.pi) + a * z.im := funext fun z => by
          rw [mkModel_idxY]; dsimp only [a]; ring
        rw [hfn]
        have ha1 : (a • exVec n + mkModel n 0 0 v) (idxY n) = 0 := by
          change a * dyL n (exVec n) + mkModel n 0 0 v (idxY n) = 0
          rw [dyL_exVec, mkModel_idxY]; ring
        have ha2 : (a • eyVec n) (idxY n) = a := by simp [eyVec]
        rw [ha1, ha2, zero_smul, zero_add]
        simpa using (hasFDerivAt_const (𝕜 := ℝ) (t₀ / (2 * Real.pi)) w).add
          (Complex.imCLM.hasFDerivAt.const_mul a)
      · have hi2 : 2 ≤ i.val := by
          cases hv : i.val with
          | zero => exact absurd hv h0
          | succ k =>
            cases k with
            | zero => exact absurd hv h1
            | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))
        have hsub := Nat.sub_add_cancel hi2
        have hlt := i.isLt
        let j : Fin n := ⟨(i.val - 2) / 2, Nat.div_lt_of_lt_mul (by linarith only [hsub, hlt])⟩
        have hdm := Nat.div_add_mod (i.val - 2) 2
        by_cases h2 : i.val % 2 = 0
        · have hmod : (i.val - 2) % 2 = 0 := by
            have := Nat.add_mod (i.val - 2) 2 2
            rw [hsub, h2] at this
            simpa using this.symm
          have hi : i = idxAngle n j := Fin.ext (by
            change i.val = 2 * ((i.val - 2) / 2) + 2; linarith only [hsub, hdm, hmod])
          rw [hi]
          have hfn : (fun z : ℂ => mkModel n (a * z.re) ((t₀ + r * z.im) / (2 * Real.pi)) (α z.re) (idxAngle n j)) =
              fun z : ℂ => α z.re j := funext fun z => mkModel_idxAngle n _ _ _ j
          rw [hfn]
          have ha1 : (a • exVec n + mkModel n 0 0 v) (idxAngle n j) = v j := by
            have hne : idxAngle n j ≠ idxX n := fun h => by
              have hv := congrArg Fin.val h; change 2 * j.val + 2 = 0 at hv; linarith only [hv]
            have hex0 : exVec n (idxAngle n j) = 0 := Pi.single_eq_of_ne hne (1 : ℝ)
            simp [hex0, mkModel_idxAngle]
          have ha2 : (a • eyVec n) (idxAngle n j) = 0 := by
            have hne : idxAngle n j ≠ idxY n := fun h => by
              have hv := congrArg Fin.val h; change 2 * j.val + 2 = 1 at hv; linarith only [hv]
            have hey0 : eyVec n (idxAngle n j) = 0 := Pi.single_eq_of_ne hne (1 : ℝ)
            simp [hey0]
          rw [ha1, ha2, zero_smul, add_zero]
          have hcomp := (hα j).hasFDerivAt.comp w Complex.reCLM.hasFDerivAt
          have hlin : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v j)).comp Complex.reCLM =
              v j • Complex.reCLM := by
            ext z; simp [mul_comm]
          rw [hlin] at hcomp
          exact hcomp
        · have hmod1 : i.val % 2 = 1 := (Nat.mod_two_eq_zero_or_one i.val).resolve_left h2
          have hmod : (i.val - 2) % 2 = 1 := by
            have := Nat.add_mod (i.val - 2) 2 2
            rw [hsub, hmod1] at this
            simpa using this.symm
          have hi : i = idxOddAngle n j := Fin.ext (by
            change i.val = 2 * ((i.val - 2) / 2) + 3; linarith only [hsub, hdm, hmod])
          rw [hi]
          have hfn : (fun z : ℂ => mkModel n (a * z.re) ((t₀ + r * z.im) / (2 * Real.pi)) (α z.re) (idxOddAngle n j)) =
              fun _ : ℂ => (0 : ℝ) := funext fun z => mkModel_idxOddAngle n _ _ _ j
          rw [hfn]
          have ha1 : (a • exVec n + mkModel n 0 0 v) (idxOddAngle n j) = 0 := by
            have hne : idxOddAngle n j ≠ idxX n := fun h => by
              have hv := congrArg Fin.val h; change 2 * j.val + 3 = 0 at hv; linarith only [hv]
            have hex0 : exVec n (idxOddAngle n j) = 0 := Pi.single_eq_of_ne hne (1 : ℝ)
            simp [hex0, mkModel_idxOddAngle]
          have ha2 : (a • eyVec n) (idxOddAngle n j) = 0 := by
            have hne : idxOddAngle n j ≠ idxY n := fun h => by
              have hv := congrArg Fin.val h; change 2 * j.val + 3 = 1 at hv; linarith only [hv]
            have hey0 : eyVec n (idxOddAngle n j) = 0 := Pi.single_eq_of_ne hne (1 : ℝ)
            simp [hey0]
          rw [ha1, ha2, zero_smul, zero_smul, add_zero]
          exact hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) w
  have h := (hasMFDerivAt_proj n _).comp w hfd.hasMFDerivAt
  simpa [torusCurveLift, a] using h

end Torus

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.ParamTorus
end
