import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv

/-!
# Explicit `TriangleChart` and triangular cap equivalence (`TriangleStatement`)

Proves `ImplicitAtlas.Full.HF.TriangleStatement X` (Pardon Def. 10.2.1 & App. C.1, pp. 102, 160):
1. Constructs an explicit homeomorphism `canonicalTriangleChart : TriangleChart` from
   `AN.FloerSimplex 2` to `CappingDisk` by radial projection from the barycenter `(1/3, 1/3, 1/3)`
   of `stdSimplex ℝ (Fin 3)` (using `CompactSpace` + `T2Space` to avoid manual inverse continuity).
2. Constructs an explicit boundary-supported `2`-chain `triangleFiller` on `Set.range boundaryPoint`
   converting any `TriangleChart`'s fundamental `2`-simplex `σ_T` into a `DiskChain`
   `diskChainOfChart T`.
3. Combines `disk_cycle_is_boundary` with `mem_relBoundaries_iff_mem_floerBoundaries` from
   `SimplexEquiv` to conclude `(triangleCap T u).toClass = (triangleCap U v).toClass ↔
   gluedClass D u v = 0`.
-/

noncomputable section

open scoped Classical Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv

/-! ### 1. Explicit radial homeomorphism `stdSimplex ℝ (Fin 3) ≃ₜ CappingDisk` -/

private def triMin (w : stdSimplex ℝ (Fin 3)) : ℝ :=
  min (w.1 0) (min (w.1 1) (w.1 2))

private def triRadius (w : stdSimplex ℝ (Fin 3)) : ℝ :=
  1 - 3 * triMin w

private theorem triMin_nonneg (w : stdSimplex ℝ (Fin 3)) : 0 ≤ triMin w :=
  le_min (w.2.1 0) (le_min (w.2.1 1) (w.2.1 2))

private theorem triMin_le_third (w : stdSimplex ℝ (Fin 3)) : triMin w ≤ 1 / 3 := by
  have h0 : triMin w ≤ w.1 0 := min_le_left _ _
  have h1 : triMin w ≤ w.1 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : triMin w ≤ w.1 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
    have := w.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  linarith only [h0, h1, h2, hsum]

private theorem triRadius_bounds (w : stdSimplex ℝ (Fin 3)) :
    0 ≤ triRadius w ∧ triRadius w ≤ 1 := by
  unfold triRadius
  constructor <;> linarith only [triMin_nonneg w, triMin_le_third w]

private theorem triRadius_eq_zero_iff (w : stdSimplex ℝ (Fin 3)) :
    triRadius w = 0 ↔ w.1 0 = 1 / 3 ∧ w.1 1 = 1 / 3 ∧ w.1 2 = 1 / 3 := by
  have h0 : triMin w ≤ w.1 0 := min_le_left _ _
  have h1 : triMin w ≤ w.1 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : triMin w ≤ w.1 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
    have := w.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  constructor
  · intro hr
    have hm : triMin w = 1 / 3 := by unfold triRadius at hr; linarith only [hr]
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [h0, h1, h2, hsum, hm]
  · rintro ⟨e0, e1, e2⟩
    unfold triRadius triMin
    rw [e0, e1, e2, min_self, min_self]
    ring

private def triProj (w : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun i => (w.1 i - triMin w) / triRadius w

private theorem triProj_mem (w : stdSimplex ℝ (Fin 3)) (hr : triRadius w ≠ 0) :
    (∀ i, 0 ≤ triProj w i) ∧ triProj w 0 + triProj w 1 + triProj w 2 = 1 ∧
      (triProj w 0 = 0 ∨ triProj w 1 = 0 ∨ triProj w 2 = 0) := by
  have hrpos : 0 < triRadius w := lt_of_le_of_ne (triRadius_bounds w).1 hr.symm
  have h0 : triMin w ≤ w.1 0 := min_le_left _ _
  have h1 : triMin w ≤ w.1 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : triMin w ≤ w.1 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
    have := w.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  refine ⟨fun i => ?_, ?_, ?_⟩
  · refine div_nonneg ?_ (le_of_lt hrpos)
    fin_cases i
    · exact sub_nonneg.2 h0
    · exact sub_nonneg.2 h1
    · exact sub_nonneg.2 h2
  · unfold triProj
    rw [← add_div, ← add_div]
    have hnum : (w.1 0 - triMin w) + (w.1 1 - triMin w) + (w.1 2 - triMin w) = triRadius w := by
      unfold triRadius
      linarith only [hsum]
    rw [hnum, div_self hr]
  · rcases min_choice (w.1 0) (min (w.1 1) (w.1 2)) with h | h
    · left; unfold triProj triMin; rw [h, sub_self, zero_div]
    · rcases min_choice (w.1 1) (w.1 2) with h' | h'
      · right; left; unfold triProj triMin; rw [h, h', sub_self, zero_div]
      · right; right; unfold triProj triMin; rw [h, h', sub_self, zero_div]

/-- Boundary angle map on `∂Δ²` (expressed in turns `AN.FloerTime`), matching `TriangleChart`. -/
private def bdryTurn (b : Fin 3 → ℝ) : AN.FloerTime :=
  if b 2 ≤ 0 then ((b 1 / 3 : ℝ) : AN.FloerTime)
  else if b 0 ≤ 0 then (((1 + b 2) / 3 : ℝ) : AN.FloerTime)
  else ((1 - b 2 / 3 : ℝ) : AN.FloerTime)

private theorem bdryTurn_eq_of_zero2 {b : Fin 3 → ℝ} (hb2 : b 2 = 0) :
    bdryTurn b = ((b 1 / 3 : ℝ) : AN.FloerTime) := by
  unfold bdryTurn
  rw [if_pos (le_of_eq hb2)]

private theorem bdryTurn_eq_of_zero0 {b : Fin 3 → ℝ}
    (hsum : b 0 + b 1 + b 2 = 1) (hb0 : b 0 = 0) (hb2 : 0 ≤ b 2) :
    bdryTurn b = (((1 + b 2) / 3 : ℝ) : AN.FloerTime) := by
  unfold bdryTurn
  split_ifs with h2 h0
  · have h20 : b 2 = 0 := le_antisymm h2 hb2
    have hb1 : b 1 = 1 := by linarith only [hsum, hb0, h20]
    rw [hb1, h20]
    norm_num
  · rfl
  · exact absurd (le_of_eq hb0) h0

private theorem bdryTurn_eq_of_zero1 {b : Fin 3 → ℝ}
    (hsum : b 0 + b 1 + b 2 = 1) (hb1 : b 1 = 0) (hb0 : 0 ≤ b 0) (hb2 : 0 ≤ b 2) :
    bdryTurn b = ((1 - b 2 / 3 : ℝ) : AN.FloerTime) := by
  unfold bdryTurn
  split_ifs with h2 h0
  · have h20 : b 2 = 0 := le_antisymm h2 hb2
    rw [hb1, h20]
    simp only [zero_div, sub_zero]
    exact (QuotientAddGroup.eq_zero_iff (1 : ℝ)).2 (by simp) |>.symm
  · have h00 : b 0 = 0 := le_antisymm h0 hb0
    have h21 : b 2 = 1 := by linarith only [hsum, hb1, h00]
    rw [h21]
    norm_num
  · rfl

private def triToDiskFun (w : stdSimplex ℝ (Fin 3)) : ℂ :=
  if triRadius w = 0 then 0
  else ((triRadius w : ℝ) : ℂ) * (boundaryPoint (turn (bdryTurn (triProj w)))).1

private theorem norm_triToDiskFun (w : stdSimplex ℝ (Fin 3)) :
    ‖triToDiskFun w‖ = triRadius w := by
  unfold triToDiskFun
  split_ifs with h
  · simp [h]
  · dsimp only [boundaryPoint]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (triRadius_bounds w).1,
      (turn (bdryTurn (triProj w))).2, mul_one]

private theorem continuousOn_union_closed {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {A B : Set α} (hA : ContinuousOn f A) (hB : ContinuousOn f B)
    (hclA : IsClosed A) (hclB : IsClosed B) : ContinuousOn f (A ∪ B) := by
  have hpre : ∀ {S : Set α} {C : Set β}, ContinuousOn f S → IsClosed S → IsClosed C →
      IsClosed (f ⁻¹' C ∩ S) := by
    intro S C hS hclS hC
    rw [continuousOn_iff_continuous_restrict, continuous_iff_isClosed] at hS
    obtain ⟨U, hU, hEq⟩ := isClosed_induced_iff.1 (hS C hC)
    have hset : f ⁻¹' C ∩ S = U ∩ S := by
      ext x
      constructor
      · rintro ⟨hxC, hxS⟩
        have hx' : (⟨x, hxS⟩ : S) ∈ S.restrict f ⁻¹' C := hxC
        rw [← hEq] at hx'
        exact ⟨hx', hxS⟩
      · rintro ⟨hxU, hxS⟩
        have hx' : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' U := hxU
        rw [hEq] at hx'
        exact ⟨hx', hxS⟩
    rw [hset]
    exact hU.inter hclS
  rw [continuousOn_iff_continuous_restrict, continuous_iff_isClosed]
  intro C hC
  rw [isClosed_induced_iff]
  refine ⟨(f ⁻¹' C ∩ A) ∪ (f ⁻¹' C ∩ B), (hpre hA hclA hC).union (hpre hB hclB hC), ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.restrict_apply]
  rcases hx with hxA | hxB <;> tauto

private theorem continuousOn_bdryTurn :
    ContinuousOn bdryTurn
      {b : Fin 3 → ℝ | (∀ i, 0 ≤ b i) ∧ b 0 + b 1 + b 2 = 1 ∧ (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0)} := by
  let S := {b : Fin 3 → ℝ | (∀ i, 0 ≤ b i) ∧ b 0 + b 1 + b 2 = 1 ∧ (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0)}
  let S2 := {b : Fin 3 → ℝ | b ∈ S ∧ b 2 = 0}
  let S0 := {b : Fin 3 → ℝ | b ∈ S ∧ b 0 = 0}
  let S1 := {b : Fin 3 → ℝ | b ∈ S ∧ b 1 = 0}
  have hS : S = S2 ∪ (S0 ∪ S1) := by
    ext b
    simp only [S, S2, S0, S1, Set.mem_union, Set.mem_setOf_eq]
    tauto
  have hclosedS : IsClosed S := by
    have hc1 : IsClosed {b : Fin 3 → ℝ | ∀ i, 0 ≤ b i} := by
      rw [show {b : Fin 3 → ℝ | ∀ i, 0 ≤ b i} = ⋂ i : Fin 3, {b | 0 ≤ b i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hc2 : IsClosed {b : Fin 3 → ℝ | b 0 + b 1 + b 2 = 1} :=
      isClosed_eq (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
        continuous_const
    have hc3 : IsClosed {b : Fin 3 → ℝ | b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0} :=
      (isClosed_eq (continuous_apply 0) continuous_const).union
        ((isClosed_eq (continuous_apply 1) continuous_const).union
          (isClosed_eq (continuous_apply 2) continuous_const))
    exact hc1.inter (hc2.inter hc3)
  have hcl2 : IsClosed S2 := hclosedS.inter (isClosed_eq (continuous_apply 2) continuous_const)
  have hcl0 : IsClosed S0 := hclosedS.inter (isClosed_eq (continuous_apply 0) continuous_const)
  have hcl1 : IsClosed S1 := hclosedS.inter (isClosed_eq (continuous_apply 1) continuous_const)
  have hcoe : Continuous (fun r : ℝ => (r : AN.FloerTime)) := continuous_quot_mk
  have hcS2 : ContinuousOn bdryTurn S2 := by
    have hf : Continuous (fun b : Fin 3 → ℝ => ((b 1 / 3 : ℝ) : AN.FloerTime)) :=
      hcoe.comp ((continuous_apply 1).div_const 3)
    refine hf.continuousOn.congr ?_
    intro b hb
    exact bdryTurn_eq_of_zero2 hb.2
  have hcS0 : ContinuousOn bdryTurn S0 := by
    have hf : Continuous (fun b : Fin 3 → ℝ => (((1 + b 2) / 3 : ℝ) : AN.FloerTime)) :=
      hcoe.comp ((continuous_const.add (continuous_apply 2)).div_const 3)
    refine hf.continuousOn.congr ?_
    intro b hb
    exact bdryTurn_eq_of_zero0 hb.1.2.1 hb.2 (hb.1.1 2)
  have hcS1 : ContinuousOn bdryTurn S1 := by
    have hf : Continuous (fun b : Fin 3 → ℝ => ((1 - b 2 / 3 : ℝ) : AN.FloerTime)) :=
      hcoe.comp (continuous_const.sub ((continuous_apply 2).div_const 3))
    refine hf.continuousOn.congr ?_
    intro b hb
    exact bdryTurn_eq_of_zero1 hb.1.2.1 hb.2 (hb.1.1 0) (hb.1.1 2)
  change ContinuousOn bdryTurn S
  rw [hS]
  exact continuousOn_union_closed hcS2
    (continuousOn_union_closed hcS0 hcS1 hcl0 hcl1) hcl2 (hcl0.union hcl1)

private theorem continuous_triRadius : Continuous triRadius := by
  unfold triRadius triMin
  exact continuous_const.sub (continuous_const.mul
    (((continuous_apply 0).comp continuous_subtype_val).min
      (((continuous_apply 1).comp continuous_subtype_val).min
        ((continuous_apply 2).comp continuous_subtype_val))))

private theorem continuous_triToDiskFun : Continuous triToDiskFun := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hr : triRadius w = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 continuous_triRadius.continuousAt ε hε
    refine ⟨δ, hδpos, fun w' hw' => ?_⟩
    have h' := hδ hw'
    rw [hr, Real.dist_eq, sub_zero, abs_of_nonneg (triRadius_bounds w').1] at h'
    have hw0 : triToDiskFun w = 0 := by simp [triToDiskFun, hr]
    rw [hw0, dist_zero_right, norm_triToDiskFun]
    exact h'
  · let U := {w' : stdSimplex ℝ (Fin 3) | triRadius w' ≠ 0}
    have hU : IsOpen U := isOpen_ne.preimage continuous_triRadius
    have hproj : ContinuousOn triProj U := by
      refine continuousOn_pi.2 fun i => ?_
      have hnum : Continuous (fun w' : stdSimplex ℝ (Fin 3) => w'.1 i - triMin w') :=
        ((continuous_apply i).comp continuous_subtype_val).sub
          (((continuous_apply 0).comp continuous_subtype_val).min
            (((continuous_apply 1).comp continuous_subtype_val).min
              ((continuous_apply 2).comp continuous_subtype_val)))
      exact hnum.continuousOn.div continuous_triRadius.continuousOn (fun w' hw' => hw')
    have hmaps : Set.MapsTo triProj U
        {b : Fin 3 → ℝ | (∀ i, 0 ≤ b i) ∧ b 0 + b 1 + b 2 = 1 ∧ (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0)} :=
      fun w' hw' => triProj_mem w' hw'
    have hbp : Continuous (fun z : LoopCircle => (boundaryPoint z).1) := continuous_subtype_val
    have hcontOn : ContinuousOn
        (fun w' : stdSimplex ℝ (Fin 3) =>
          ((triRadius w' : ℝ) : ℂ) * (boundaryPoint (turn (bdryTurn (triProj w')))).1) U :=
      (Complex.continuous_ofReal.comp continuous_triRadius).continuousOn.mul
        ((hbp.comp turn.continuous).comp_continuousOn (continuousOn_bdryTurn.comp hproj hmaps))
    have hEq : triToDiskFun =ᶠ[𝓝 w]
        fun w' => ((triRadius w' : ℝ) : ℂ) * (boundaryPoint (turn (bdryTurn (triProj w')))).1 := by
      filter_upwards [hU.mem_nhds hr] with w' hw'
      simp only [triToDiskFun, if_neg hw']
    exact (hcontOn.continuousAt (hU.mem_nhds hr)).congr hEq.symm

/-- Inverse map `CappingDisk → stdSimplex ℝ (Fin 3)` using `AddCircle.equivIco 1 0`. -/
private def invBdry (t : ℝ) : Fin 3 → ℝ :=
  if t < 1 / 3 then ![1 - 3 * t, 3 * t, 0]
  else if t < 2 / 3 then ![0, 2 - 3 * t, 3 * t - 1]
  else ![3 * t - 2, 0, 3 - 3 * t]

private theorem invBdry_props {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∀ i, 0 ≤ invBdry t i) ∧ invBdry t 0 + invBdry t 1 + invBdry t 2 = 1 ∧
      min (invBdry t 0) (min (invBdry t 1) (invBdry t 2)) = 0 ∧
      bdryTurn (invBdry t) = (t : AN.FloerTime) := by
  unfold invBdry
  split_ifs with h1 h2
  · refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [ht0, h1]
    · simp
    · change min (1 - 3 * t) (min (3 * t) 0) = 0
      have a0 : 0 ≤ 1 - 3 * t := by linarith only [h1]
      have a1 : 0 ≤ 3 * t := by linarith only [ht0]
      rw [min_eq_right a1, min_eq_right a0]
    · rw [bdryTurn_eq_of_zero2 rfl]
      change (((3 * t) / 3 : ℝ) : AN.FloerTime) = (t : AN.FloerTime)
      congr 1; ring
  · refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [h1, h2]
    · simp; ring
    · change min 0 (min (2 - 3 * t) (3 * t - 1)) = 0
      have a1 : 0 ≤ 2 - 3 * t := by linarith only [h2]
      have a2 : 0 ≤ 3 * t - 1 := by linarith only [h1]
      rw [min_eq_left (le_min a1 a2)]
    · rw [bdryTurn_eq_of_zero0 (by change 0 + (2 - 3 * t) + (3 * t - 1) = 1; ring) rfl
        (by change 0 ≤ 3 * t - 1; linarith only [h1])]
      change (((1 + (3 * t - 1)) / 3 : ℝ) : AN.FloerTime) = (t : AN.FloerTime)
      congr 1; ring
  · refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [h2, ht1]
    · simp; ring
    · change min (3 * t - 2) (min 0 (3 - 3 * t)) = 0
      have a0 : 0 ≤ 3 * t - 2 := by linarith only [h2]
      have a2 : 0 ≤ 3 - 3 * t := by linarith only [ht1]
      rw [min_eq_left a2, min_eq_right a0]
    · rw [bdryTurn_eq_of_zero1 (by change (3 * t - 2) + 0 + (3 - 3 * t) = 1; ring) rfl
        (by change 0 ≤ 3 * t - 2; linarith only [h2])
        (by change 0 ≤ 3 - 3 * t; linarith only [ht1])]
      change ((1 - (3 - 3 * t) / 3 : ℝ) : AN.FloerTime) = (t : AN.FloerTime)
      congr 1; ring

private def diskToTri (z : CappingDisk) : stdSimplex ℝ (Fin 3) :=
  if hz : z.1 = 0 then
    ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩⟩
  else
    let r : ℝ := ‖z.1‖
    let u : LoopCircle := ⟨z.1 / (r : ℂ), by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hz)]⟩
    let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm u)).1
    let b := invBdry t
    ⟨fun i => (1 - r) / 3 + r * b i, by
      have ht := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm u)).2
      have hb := invBdry_props ht.1 (by simpa only [zero_add] using ht.2)
      have hr0 : 0 ≤ r := norm_nonneg _
      have hr1 : r ≤ 1 := z.2
      refine ⟨fun i => ?_, ?_⟩
      · exact add_nonneg (by linarith only [hr1]) (mul_nonneg hr0 (hb.1 i))
      · rw [Fin.sum_univ_three]
        have hbsum : b 0 + b 1 + b 2 = 1 := hb.2.1
        calc (1 - r) / 3 + r * b 0 + ((1 - r) / 3 + r * b 1) + ((1 - r) / 3 + r * b 2)
            = (1 - r) + r * (b 0 + b 1 + b 2) := by ring
          _ = 1 := by rw [hbsum]; ring⟩

private theorem bdryTurn_real_in_Ico {b : Fin 3 → ℝ}
    (hnn : ∀ i, 0 ≤ b i) (hsum : b 0 + b 1 + b 2 = 1) (hbd : b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ bdryTurn b = (t : AN.FloerTime) ∧ invBdry t = b := by
  by_cases h2 : b 2 = 0
  · by_cases h1 : b 1 = 1
    · refine ⟨1 / 3, by norm_num, by norm_num, ?_, ?_⟩
      · rw [bdryTurn_eq_of_zero2 h2, h1]
      · funext i
        have h0 : b 0 = 0 := by linarith only [hsum, h1, h2]
        unfold invBdry
        rw [if_neg (by norm_num), if_pos (by norm_num)]
        fin_cases i <;> simp [h0, h1, h2] <;> norm_num
    · have h1lt : b 1 < 1 := lt_of_le_of_ne (by linarith only [hnn 0, hsum, h2]) h1
      refine ⟨b 1 / 3, by linarith only [hnn 1], by linarith only [h1lt], bdryTurn_eq_of_zero2 h2, ?_⟩
      funext i
      unfold invBdry
      rw [if_pos (by linarith only [h1lt])]
      fin_cases i <;> simp [h2] <;> linarith only [hsum, h2]
  · rcases hbd with h0 | h1 | h2'
    · by_cases h21 : b 2 = 1
      · refine ⟨2 / 3, by norm_num, by norm_num, ?_, ?_⟩
        · rw [bdryTurn_eq_of_zero0 hsum h0 (hnn 2), h21]; norm_num
        · funext i
          have h10 : b 1 = 0 := by linarith only [hsum, h0, h21]
          unfold invBdry
          rw [if_neg (by norm_num), if_neg (by norm_num)]
          fin_cases i <;> simp [h0, h10, h21] <;> norm_num
      · have h2lt : b 2 < 1 := lt_of_le_of_ne (by linarith only [hnn 1, hsum, h0]) h21
        have h2pos : 0 < b 2 := lt_of_le_of_ne (hnn 2) (Ne.symm h2)
        refine ⟨(1 + b 2) / 3, by linarith only [h2pos], by linarith only [h2lt],
          bdryTurn_eq_of_zero0 hsum h0 (hnn 2), ?_⟩
        funext i
        unfold invBdry
        rw [if_neg (by linarith only [h2pos]), if_pos (by linarith only [h2lt])]
        fin_cases i <;> simp [h0] <;> linarith only [hsum, h0]
    · have h2pos : 0 < b 2 := lt_of_le_of_ne (hnn 2) (Ne.symm h2)
      have h2le : b 2 ≤ 1 := by linarith only [hnn 0, hsum, h1]
      refine ⟨1 - b 2 / 3, by linarith only [h2le], by linarith only [h2pos],
        bdryTurn_eq_of_zero1 hsum h1 (hnn 0) (hnn 2), ?_⟩
      funext i
      unfold invBdry
      rw [if_neg (by linarith only [h2le]), if_neg (by linarith only [h2le])]
      fin_cases i <;> simp [h1] <;> linarith only [hsum, h1]
    · exact absurd h2' h2

private def triToDiskEquiv : stdSimplex ℝ (Fin 3) ≃ CappingDisk where
  toFun w := ⟨triToDiskFun w, by rw [norm_triToDiskFun]; exact (triRadius_bounds w).2⟩
  invFun := diskToTri
  left_inv w := by
    by_cases hr : triRadius w = 0
    · have h0 : triToDiskFun w = 0 := by simp [triToDiskFun, hr]
      have hw := (triRadius_eq_zero_iff w).1 hr
      refine Subtype.ext (funext fun i => ?_)
      simp only [diskToTri, dif_pos h0]
      fin_cases i <;> simp [hw]
    · have hz : triToDiskFun w ≠ 0 := by
        intro h0
        have := norm_triToDiskFun w
        rw [h0, norm_zero] at this
        exact hr this.symm
      have hrpos : 0 < triRadius w := lt_of_le_of_ne (triRadius_bounds w).1 (Ne.symm hr)
      have hproj := triProj_mem w hr
      obtain ⟨t, ht0, ht1, ht_eq, hinv⟩ := bdryTurn_real_in_Ico hproj.1 hproj.2.1 hproj.2.2
      have hnorm : ‖triToDiskFun w‖ = triRadius w := norm_triToDiskFun w
      have hu : (⟨triToDiskFun w / (‖triToDiskFun w‖ : ℂ), by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.2 hz)]⟩ : LoopCircle) =
          turn (t : AN.FloerTime) := by
        refine Subtype.ext ?_
        change triToDiskFun w / (‖triToDiskFun w‖ : ℂ) = (turn (t : AN.FloerTime)).1
        rw [hnorm]
        simp only [triToDiskFun, if_neg hr, ht_eq]
        rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr)]
        rfl
      have ht_ico : (AddCircle.equivIco (1 : ℝ) 0 (turn.symm ⟨triToDiskFun w / (‖triToDiskFun w‖ : ℂ), by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.2 hz)]⟩)).1 = t := by
        rw [hu, Homeomorph.symm_apply_apply]
        have hmem : t ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨ht0, by simpa only [zero_add] using ht1⟩
        exact congrArg Subtype.val
          ((AddCircle.equivIco (1 : ℝ) 0).apply_symm_apply ⟨t, hmem⟩)
      refine Subtype.ext (funext fun i => ?_)
      simp only [diskToTri, dif_neg hz]
      rw [ht_ico, hnorm, hinv]
      unfold triProj triRadius
      have hne : (1 - 3 * triMin w) ≠ 0 := hr
      field_simp [hne]
  right_inv z := by
    by_cases hz : z.1 = 0
    · refine Subtype.ext ?_
      have hdt : diskToTri z = ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩⟩ := by
        simp only [diskToTri, dif_pos hz]
      rw [hdt]
      have hr0 : triRadius ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩⟩ = 0 :=
        (triRadius_eq_zero_iff _).2 ⟨rfl, rfl, rfl⟩
      simp only [triToDiskFun, if_pos hr0, hz]
    · set r : ℝ := ‖z.1‖
      set u : LoopCircle := ⟨z.1 / (r : ℂ), by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.2 hz)]⟩
      set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm u)).1
      have ht := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm u)).2
      have hb := invBdry_props ht.1 (by simpa only [zero_add] using ht.2)
      have hrpos : 0 < r := norm_pos_iff.2 hz
      have hrne : r ≠ 0 := ne_of_gt hrpos
      have hdt_val : ∀ i, (diskToTri z).1 i = (1 - r) / 3 + r * invBdry t i := fun i => by
        simp only [diskToTri, dif_neg hz, r, u, t]
      have hmin : triMin (diskToTri z) = (1 - r) / 3 := by
        unfold triMin
        rw [hdt_val 0, hdt_val 1, hdt_val 2]
        rw [← add_min, ← add_min, ← mul_min_of_nonneg _ _ (le_of_lt hrpos),
          ← mul_min_of_nonneg _ _ (le_of_lt hrpos), hb.2.2.1, mul_zero, add_zero]
      have hrad : triRadius (diskToTri z) = r := by
        unfold triRadius
        rw [hmin]
        ring
      have hproj : triProj (diskToTri z) = invBdry t := by
        funext i
        unfold triProj
        rw [hdt_val i, hmin, hrad]
        field_simp [hrne]
      have hturn : (t : AN.FloerTime) = turn.symm u :=
        (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (turn.symm u)
      refine Subtype.ext ?_
      change triToDiskFun (diskToTri z) = z.1
      unfold triToDiskFun
      rw [hrad, if_neg hrne, hproj, hb.2.2.2, hturn, Homeomorph.apply_symm_apply]
      change (r : ℂ) * (z.1 / (r : ℂ)) = z.1
      exact mul_div_cancel₀ z.1 (Complex.ofReal_ne_zero.2 hrne)

private def triToDiskHomeo : stdSimplex ℝ (Fin 3) ≃ₜ CappingDisk :=
  Continuous.homeoOfEquivCompactToT2 (f := triToDiskEquiv) (continuous_triToDiskFun.subtype_mk _)

/-- Explicit `TriangleChart` parametrizing `CappingDisk` by `AN.FloerSimplex 2`. -/
def canonicalTriangleChart : TriangleChart where
  param := stdToFloer2.symm.trans triToDiskHomeo
  first p hp := by
    let w := stdToFloer2.symm p
    have hw2 : w.1 2 = 0 := hp
    have hw1 : w.1 1 = p.1 1 := by
      change p.1 1 - p.1 0 = p.1 1
      rw [hp, sub_zero]
    have hmin : triMin w = 0 :=
      le_antisymm (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_of_eq hw2)))
        (triMin_nonneg w)
    have hrad : triRadius w = 1 := by unfold triRadius; rw [hmin]; ring
    have hproj : triProj w = w.1 := by
      funext i; unfold triProj; rw [hmin, hrad, sub_zero, div_one]
    refine Subtype.ext ?_
    change triToDiskFun w = (boundaryPoint (turn ((p.1 1 / 3 : ℝ) : AN.FloerTime))).1
    unfold triToDiskFun
    rw [hrad, if_neg one_ne_zero, hproj, bdryTurn_eq_of_zero2 hw2, hw1, Complex.ofReal_one, one_mul]
  second p hp := by
    let w := stdToFloer2.symm p
    have hw0 : w.1 0 = 0 := by
      change 1 - p.1 1 = 0
      rw [hp, sub_self]
    have hw2 : w.1 2 = p.1 0 := rfl
    have hmin : triMin w = 0 :=
      le_antisymm (le_trans (min_le_left _ _) (le_of_eq hw0)) (triMin_nonneg w)
    have hrad : triRadius w = 1 := by unfold triRadius; rw [hmin]; ring
    have hproj : triProj w = w.1 := by
      funext i; unfold triProj; rw [hmin, hrad, sub_zero, div_one]
    have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
      have := w.2.2; rw [Fin.sum_univ_three] at this; exact this
    refine Subtype.ext ?_
    change triToDiskFun w = (boundaryPoint (turn (((1 + p.1 0) / 3 : ℝ) : AN.FloerTime))).1
    unfold triToDiskFun
    rw [hrad, if_neg one_ne_zero, hproj, bdryTurn_eq_of_zero0 hsum hw0 (w.2.1 2), hw2,
      Complex.ofReal_one, one_mul]
  third p hp := by
    let w := stdToFloer2.symm p
    have hw1 : w.1 1 = 0 := by
      change p.1 1 - p.1 0 = 0
      rw [hp, sub_self]
    have hw2 : w.1 2 = p.1 0 := rfl
    have hmin : triMin w = 0 :=
      le_antisymm (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_of_eq hw1)))
        (triMin_nonneg w)
    have hrad : triRadius w = 1 := by unfold triRadius; rw [hmin]; ring
    have hproj : triProj w = w.1 := by
      funext i; unfold triProj; rw [hmin, hrad, sub_zero, div_one]
    have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
      have := w.2.2; rw [Fin.sum_univ_three] at this; exact this
    refine Subtype.ext ?_
    change triToDiskFun w = (boundaryPoint (turn ((1 - p.1 0 / 3 : ℝ) : AN.FloerTime))).1
    unfold triToDiskFun
    rw [hrad, if_neg one_ne_zero, hproj, bdryTurn_eq_of_zero1 hsum hw1 (w.2.1 0) (w.2.1 2), hw2,
      Complex.ofReal_one, one_mul]

theorem nonempty_triangleChart : Nonempty TriangleChart := ⟨canonicalTriangleChart⟩

/-! ### 2. Boundary filler converting any `TriangleChart` into a `DiskChain` -/

private def bdryTurnSimplex (f : stdSimplex ℝ (Fin 3) → ℝ) (hf : Continuous f) :
    Simplex 2 CappingDisk where
  toFun p := boundaryPoint (turn ((f p : ℝ) : AN.FloerTime))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    have hcoe : Continuous (fun r : ℝ => (r : AN.FloerTime)) := continuous_quot_mk
    exact hbp.comp (turn.continuous.comp (hcoe.comp hf))

private def bdryTurnEdge (f : stdSimplex ℝ (Fin 2) → ℝ) (hf : Continuous f) :
    Simplex 1 CappingDisk where
  toFun p := boundaryPoint (turn ((f p : ℝ) : AN.FloerTime))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    have hcoe : Continuous (fun r : ℝ => (r : AN.FloerTime)) := continuous_quot_mk
    exact hbp.comp (turn.continuous.comp (hcoe.comp hf))

private def arc01 : Simplex 1 CappingDisk :=
  bdryTurnEdge (fun p => p.1 1 / 3)
    (((continuous_apply 1).comp continuous_subtype_val).div_const 3)

private def arc12 : Simplex 1 CappingDisk :=
  bdryTurnEdge (fun p => (1 + p.1 1) / 3)
    ((continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def arc02Rev : Simplex 1 CappingDisk :=
  bdryTurnEdge (fun p => 1 - p.1 1 / 3)
    (continuous_const.sub (((continuous_apply 1).comp continuous_subtype_val).div_const 3))

private def arc02Fwd : Simplex 1 CappingDisk :=
  bdryTurnEdge (fun p => 2 * p.1 1 / 3)
    ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def arc20Fwd : Simplex 1 CappingDisk :=
  bdryTurnEdge (fun p => (2 + p.1 1) / 3)
    ((continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def ptTwoThirds : CappingDisk :=
  boundaryPoint (turn ((2 / 3 : ℝ) : AN.FloerTime))

private def triFill1 : Simplex 2 CappingDisk :=
  bdryTurnSimplex (fun p => (p.1 1 + 2 * p.1 2) / 3)
    ((((continuous_apply 1).comp continuous_subtype_val).add
      (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).div_const 3)

private def triFill2 : Simplex 2 CappingDisk :=
  bdryTurnSimplex (fun p => 2 * p.1 1 / 3 + p.1 2)
    (((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).div_const 3).add
      ((continuous_apply 2).comp continuous_subtype_val))

private def triFill3 : Simplex 2 CappingDisk :=
  bdryTurnSimplex (fun p => (2 + p.1 1) / 3)
    ((continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)).div_const 3)

private def triangleFiller : Chain 2 CappingDisk :=
  Finsupp.single triFill1 1 + Finsupp.single triFill2 1 -
    Finsupp.single triFill3 1 - Finsupp.single (constSimplex 2 ptTwoThirds) 1

private theorem triFill1_faces :
    triFill1.comp (faceMap 1 0) = arc12 ∧
    triFill1.comp (faceMap 1 1) = arc02Fwd ∧
    triFill1.comp (faceMap 1 2) = arc01 := by
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_⟩
  · have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    change boundaryPoint (turn (((p.1 0 + 2 * p.1 1) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn (((1 + p.1 1) / 3 : ℝ) : AN.FloerTime))
    congr 3; linarith only [hsum]
  · change boundaryPoint (turn (((0 + 2 * p.1 1) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((2 * p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring
  · change boundaryPoint (turn (((p.1 1 + 2 * 0) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring

private theorem triFill2_faces :
    triFill2.comp (faceMap 1 0) = arc20Fwd ∧
    triFill2.comp (faceMap 1 1) = rim ∧
    triFill2.comp (faceMap 1 2) = arc02Fwd := by
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_⟩
  · have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    change boundaryPoint (turn ((2 * p.1 0 / 3 + p.1 1 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn (((2 + p.1 1) / 3 : ℝ) : AN.FloerTime))
    congr 3; linarith only [hsum]
  · change boundaryPoint (turn ((2 * 0 / 3 + p.1 1 : ℝ) : AN.FloerTime)) =
      boundaryPoint (circleModel (Circle.exp (2 * Real.pi * p.1 1)))
    rw [show 2 * (0 : ℝ) / 3 + p.1 1 = p.1 1 by ring, turn_real]
  · change boundaryPoint (turn ((2 * p.1 1 / 3 + 0 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((2 * p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring

private theorem triFill3_faces :
    triFill3.comp (faceMap 1 0) = arc02Rev ∧
    triFill3.comp (faceMap 1 1) = constSimplex 1 ptTwoThirds ∧
    triFill3.comp (faceMap 1 2) = arc20Fwd := by
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_⟩
  · have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    change boundaryPoint (turn (((2 + p.1 0) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((1 - p.1 1 / 3 : ℝ) : AN.FloerTime))
    congr 3; linarith only [hsum]
  · change boundaryPoint (turn (((2 + 0) / 3 : ℝ) : AN.FloerTime)) =
      boundaryPoint (turn ((2 / 3 : ℝ) : AN.FloerTime))
    congr 3; ring
  · rfl

private theorem boundary_triangleFiller :
    boundary 2 triangleFiller =
      Finsupp.single arc12 1 - Finsupp.single arc02Rev 1 + Finsupp.single arc01 1 -
        Finsupp.single rim 1 := by
  have hb1 : boundary 2 (Finsupp.single triFill1 1) =
      Finsupp.single arc12 1 - Finsupp.single arc02Fwd 1 + Finsupp.single arc01 1 := by
    change boundaryPos 1 (Finsupp.single triFill1 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, triFill1_faces.1, triFill1_faces.2.1,
      triFill1_faces.2.2, Finsupp.single_neg]
    abel
  have hb2 : boundary 2 (Finsupp.single triFill2 1) =
      Finsupp.single arc20Fwd 1 - Finsupp.single rim 1 + Finsupp.single arc02Fwd 1 := by
    change boundaryPos 1 (Finsupp.single triFill2 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, triFill2_faces.1, triFill2_faces.2.1,
      triFill2_faces.2.2, Finsupp.single_neg]
    abel
  have hb3 : boundary 2 (Finsupp.single triFill3 1) =
      Finsupp.single arc02Rev 1 - Finsupp.single (constSimplex 1 ptTwoThirds) 1 +
        Finsupp.single arc20Fwd 1 := by
    change boundaryPos 1 (Finsupp.single triFill3 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, triFill3_faces.1, triFill3_faces.2.1,
      triFill3_faces.2.2, Finsupp.single_neg]
    abel
  have hbc : boundary 2 (Finsupp.single (constSimplex 2 ptTwoThirds) 1) =
      Finsupp.single (constSimplex 1 ptTwoThirds) 1 := by
    change boundaryPos 1 (Finsupp.single (constSimplex 2 ptTwoThirds) 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, Finsupp.single_neg]
    have h0 : (constSimplex 2 ptTwoThirds).comp (faceMap 1 0) = constSimplex 1 ptTwoThirds := rfl
    have h1 : (constSimplex 2 ptTwoThirds).comp (faceMap 1 1) = constSimplex 1 ptTwoThirds := rfl
    have h2 : (constSimplex 2 ptTwoThirds).comp (faceMap 1 2) = constSimplex 1 ptTwoThirds := rfl
    rw [h0, h1, h2]
    abel
  simp only [triangleFiller, map_sub, map_add, hb1, hb2, hb3, hbc]
  abel

/-- The fundamental `2`-simplex `stdSimplex ℝ (Fin 3) → CappingDisk` of a `TriangleChart`. -/
def chartSimplex (T : TriangleChart) : Simplex 2 CappingDisk :=
  ⟨T.param ∘ stdToFloer2, T.param.continuous.comp stdToFloer2.continuous⟩

private theorem chartSimplex_boundary (T : TriangleChart) :
    boundary 2 (Finsupp.single (chartSimplex T) 1) =
      Finsupp.single arc12 1 - Finsupp.single arc02Rev 1 + Finsupp.single arc01 1 := by
  have hf0 : (chartSimplex T).comp (faceMap 1 0) = arc12 := by
    refine ContinuousMap.ext fun p => ?_
    have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    have h1 : (stdToFloer2 (faceMap 1 0 p)).1 1 = 1 := by
      change p.1 0 + p.1 1 = 1; exact hsum
    have h0 : (stdToFloer2 (faceMap 1 0 p)).1 0 = p.1 1 := rfl
    exact (T.second (stdToFloer2 (faceMap 1 0 p)) h1).trans (by rw [h0]; rfl)
  have hf1 : (chartSimplex T).comp (faceMap 1 1) = arc02Rev := by
    refine ContinuousMap.ext fun p => ?_
    have heq : (stdToFloer2 (faceMap 1 1 p)).1 0 = (stdToFloer2 (faceMap 1 1 p)).1 1 := by
      change p.1 1 = 0 + p.1 1; ring
    have h0 : (stdToFloer2 (faceMap 1 1 p)).1 0 = p.1 1 := rfl
    exact (T.third (stdToFloer2 (faceMap 1 1 p)) heq).trans (by rw [h0]; rfl)
  have hf2 : (chartSimplex T).comp (faceMap 1 2) = arc01 := by
    refine ContinuousMap.ext fun p => ?_
    have h0 : (stdToFloer2 (faceMap 1 2 p)).1 0 = 0 := rfl
    have h1 : (stdToFloer2 (faceMap 1 2 p)).1 1 = p.1 1 := by
      change p.1 1 + 0 = p.1 1; ring
    exact (T.first (stdToFloer2 (faceMap 1 2 p)) h0).trans (by rw [h1]; rfl)
  change boundaryPos 1 (Finsupp.single (chartSimplex T) 1) = _
  rw [boundaryPos_single, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
    show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg]
  abel

/-- Every `TriangleChart` yields a `DiskChain` by subtracting `triangleFiller`. -/
def diskChainOfChart (T : TriangleChart) : DiskChain where
  chain := Finsupp.single (chartSimplex T) 1 - triangleFiller
  oriented := by
    rw [map_sub, chartSimplex_boundary T, boundary_triangleFiller]
    abel

private theorem pushChain_triangleFiller_eq {X : Type} [TopologicalSpace X] {γ : LoopCircle → X}
    (u v : Cap γ) :
    pushChain u.val 2 triangleFiller = pushChain v.val 2 triangleFiller := by
  have heq : ∀ (σ : Simplex 2 CappingDisk), (∀ p, σ p ∈ Set.range boundaryPoint) →
      u.val.comp σ = v.val.comp σ := by
    intro σ hσ
    refine ContinuousMap.ext fun p => ?_
    obtain ⟨z, hz⟩ := hσ p
    change u.val (σ p) = v.val (σ p)
    rw [← hz]
    exact (u.property z).trans (v.property z).symm
  simp only [triangleFiller, map_sub, map_add, pushChain_single]
  rw [heq triFill1 (fun p => ⟨_, rfl⟩), heq triFill2 (fun p => ⟨_, rfl⟩),
    heq triFill3 (fun p => ⟨_, rfl⟩), heq (constSimplex 2 ptTwoThirds) (fun _ => ⟨_, rfl⟩)]

/-- Complete proof of `TriangleStatement X` for any topological space `X`. -/
theorem triangleStatement_proved (X : Type) [TopologicalSpace X] : TriangleStatement X := by
  refine ⟨nonempty_triangleChart, fun D γ u v T U => ?_⟩
  rw [AN.FloerCap.toClass_eq_iff, gluedClass_eq_zero_iff]
  have hDT : ∃ bT : Chain 3 CappingDisk, boundaryPos 2 bT = D.chain - (diskChainOfChart T).chain :=
    disk_cycle_is_boundary _
      (by rw [map_sub, D.oriented, (diskChainOfChart T).oriented, sub_self])
      (by rw [map_sub, chainSum_diskChain D, chainSum_diskChain (diskChainOfChart T), sub_self])
  have hDU : ∃ bU : Chain 3 CappingDisk, boundaryPos 2 bU = D.chain - (diskChainOfChart U).chain :=
    disk_cycle_is_boundary _
      (by rw [map_sub, D.oriented, (diskChainOfChart U).oriented, sub_self])
      (by rw [map_sub, chainSum_diskChain D, chainSum_diskChain (diskChainOfChart U), sub_self])
  obtain ⟨bT, hbT⟩ := hDT
  obtain ⟨bU, hbU⟩ := hDU
  have hdiff : (diskChain D u - diskChain D v) -
      (Finsupp.single (u.val.comp (chartSimplex T)) 1 -
        Finsupp.single (v.val.comp (chartSimplex U)) 1) =
      boundaryPos 2 (pushChain u.val 3 bT - pushChain v.val 3 bU) := by
    have hu : boundaryPos 2 (pushChain u.val 3 bT) =
        diskChain D u - pushChain u.val 2 (diskChainOfChart T).chain := by
      calc boundaryPos 2 (pushChain u.val 3 bT)
          = boundary 3 (pushChain u.val 3 bT) := rfl
        _ = pushChain u.val 2 (boundary 3 bT) := boundary_pushChain u.val 3 bT
        _ = pushChain u.val 2 (D.chain - (diskChainOfChart T).chain) := by
            rw [show boundary 3 bT = boundaryPos 2 bT from rfl, hbT]
        _ = diskChain D u - pushChain u.val 2 (diskChainOfChart T).chain := map_sub _ _ _
    have hv : boundaryPos 2 (pushChain v.val 3 bU) =
        diskChain D v - pushChain v.val 2 (diskChainOfChart U).chain := by
      calc boundaryPos 2 (pushChain v.val 3 bU)
          = boundary 3 (pushChain v.val 3 bU) := rfl
        _ = pushChain v.val 2 (boundary 3 bU) := boundary_pushChain v.val 3 bU
        _ = pushChain v.val 2 (D.chain - (diskChainOfChart U).chain) := by
            rw [show boundary 3 bU = boundaryPos 2 bU from rfl, hbU]
        _ = diskChain D v - pushChain v.val 2 (diskChainOfChart U).chain := map_sub _ _ _
    rw [map_sub, hu, hv]
    simp only [diskChainOfChart, map_sub, pushChain_single]
    rw [pushChain_triangleFiller_eq u v]
    abel
  have hchainT : chainToFloer (Finsupp.single (u.val.comp (chartSimplex T)) 1) =
      (triangleCap T u).chain := by
    rw [chainToFloer_single_one]
    congr 1
    funext q
    change u.val (T.param (stdToFloer2 (stdToFloer2.symm q))) = u.val (T.param q)
    rw [Homeomorph.apply_symm_apply]
  have hchainU : chainToFloer (Finsupp.single (v.val.comp (chartSimplex U)) 1) =
      (triangleCap U v).chain := by
    rw [chainToFloer_single_one]
    congr 1
    funext q
    change v.val (U.param (stdToFloer2 (stdToFloer2.symm q))) = v.val (U.param q)
    rw [Homeomorph.apply_symm_apply]
  have hmem := mem_relBoundaries_iff_mem_floerBoundaries
    (Finsupp.single (u.val.comp (chartSimplex T)) 1 -
      Finsupp.single (v.val.comp (chartSimplex U)) 1)
  rw [map_sub, hchainT, hchainU, mem_relBoundaries_empty_iff] at hmem
  rw [← hmem]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b + (pushChain u.val 3 bT - pushChain v.val 3 bU), ?_⟩
    rw [map_add, hb, ← hdiff]
    abel
  · rintro ⟨b, hb⟩
    refine ⟨b - (pushChain u.val 3 bT - pushChain v.val 3 bU), ?_⟩
    rw [map_sub, hb, ← hdiff]
    abel

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

end
