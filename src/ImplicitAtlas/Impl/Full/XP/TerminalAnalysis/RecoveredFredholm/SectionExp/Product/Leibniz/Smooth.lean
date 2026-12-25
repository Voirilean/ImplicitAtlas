import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Terms
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Words

/-!
# The pointwise Leibniz formula for products of smooth chart functions (Pardon B.1.6)

For globally smooth `g i` the standard word derivative of `∏ i, g i` is the finite sum of the
products of word derivatives over the Leibniz allocations.  Each step differentiates the finite sum
by the product rule, which is exactly one application of `extendAllocations`.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
  (wordDerivativeStep)

variable {m : ℕ}

/-- Differentiating a finite sum of products along a coordinate direction extends the
allocations by one derivative. -/
theorem fderiv_allocationSum (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ)) (d : Fin 2)
    (hdiff : ∀ i β, Differentiable ℝ (G i β))
    (hstep : ∀ i (β : ℕ × ℕ) (y : PlaneCoord), fderiv ℝ (G i β) y (planeDir d) =
      G i (β.1 + if d = 0 then 1 else 0, β.2 + if d = 1 then 1 else 0) y)
    (L : List (Fin m → ℕ × ℕ)) (y : PlaneCoord) :
    fderiv ℝ (fun z => (L.map (fun ω => ∏ i, G i (ω i) z)).sum) y (planeDir d) =
      ((extendAllocations m d L).map (fun ω => ∏ i, G i (ω i) y)).sum := by
  have hprod : ∀ ω : Fin m → ℕ × ℕ, Differentiable ℝ (fun z => ∏ i, G i (ω i) z) := by
    intro ω z
    exact (HasFDerivAt.finset_prod (u := Finset.univ)
      (fun i _ => (hdiff i (ω i) z).hasFDerivAt)).differentiableAt
  have hsum : ∀ L : List (Fin m → ℕ × ℕ),
      Differentiable ℝ (fun z => (L.map (fun ω => ∏ i, G i (ω i) z)).sum) := by
    intro L
    induction L with
    | nil => simpa using differentiable_const (0 : ℝ)
    | cons ω L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hprod ω).add ih
  -- the product rule for one allocation
  have hone : ∀ ω : Fin m → ℕ × ℕ,
      fderiv ℝ (fun z => ∏ i, G i (ω i) z) y (planeDir d) =
        ((List.ofFn (fun i : Fin m => bumpAllocation d i ω)).map
          (fun ω' => ∏ i, G i (ω' i) y)).sum := by
    intro ω
    rw [fderiv_finset_prod (fun i _ => hdiff i (ω i) y), List.map_ofFn, List.sum_ofFn,
      ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_apply, hstep, smul_eq_mul, Function.comp_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j => G j (bumpAllocation d i ω j) y)
        (Finset.mem_univ i), mul_comm]
    congr 1
    · simp [bumpAllocation]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [bumpAllocation, hji]
  induction L with
  | nil => simp [extendAllocations]
  | cons ω L ih =>
    have e : extendAllocations m d (ω :: L) =
        List.ofFn (fun i : Fin m => bumpAllocation d i ω) ++ extendAllocations m d L := by
      simp [extendAllocations]
    rw [e, List.map_append, List.sum_append]
    simp only [List.map_cons, List.sum_cons]
    rw [fderiv_add (hprod ω y) (hsum L y), ContinuousLinearMap.add_apply, hone, ih]

/-- **The pointwise Leibniz formula** for globally smooth factors. -/
theorem smoothLeibniz (m : ℕ) (g : Fin m → PlaneCoord → ℝ)
    (hg : ∀ i (n : ℕ), ContDiff ℝ n (g i)) (α : ℕ × ℕ) :
    chartWordDeriv (chartDirectionWord α) (fun y => ∏ i, g i y) =
      multiLeibnizJet m (fun i β => chartWordDeriv (chartDirectionWord β) (g i)) α := by
  set G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ) :=
    fun i β => chartWordDeriv (chartDirectionWord β) (g i) with hG
  have hdiff : ∀ i β, Differentiable ℝ (G i β) := fun i β =>
    (wordDerivativeStep (g i) (hg i) β.1 β.2).1.differentiable le_rfl
  have hstep : ∀ (d : Fin 2) i (β : ℕ × ℕ) (y : PlaneCoord), fderiv ℝ (G i β) y (planeDir d) =
      G i (β.1 + if d = 0 then 1 else 0, β.2 + if d = 1 then 1 else 0) y := by
    intro d i β y
    have h := wordDerivativeStep (g i) (hg i) β.1 β.2
    fin_cases d
    · exact congrFun h.2.1 y
    · exact congrFun h.2.2 y
  -- the derivatives in the second direction
  have hb : ∀ b : ℕ, chartWordDeriv (chartDirectionWord (0, b)) (fun y => ∏ i, g i y) =
      fun y => ((onesAllocations m b).map (fun ω => ∏ i, G i (ω i) y)).sum := by
    intro b
    induction b with
    | zero =>
      funext y
      have h0 : chartDirectionWord (0, 0) = [] := by simp [chartDirectionWord]
      have h0' : chartDirectionWord (0 : ℕ × ℕ) = [] := h0
      have h1 : ∀ f : PlaneCoord → ℝ, chartWordDeriv [] f = f := fun f => rfl
      simp [onesAllocations, hG, h0, h0', h1]
    | succ b ih =>
      have hw : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      funext y
      rw [hw]
      change fderiv ℝ (chartWordDeriv (chartDirectionWord (0, b)) (fun y => ∏ i, g i y)) y
        (planeDir 1) = _
      rw [ih]
      exact fderiv_allocationSum G 1 hdiff (hstep 1) _ y
  -- the derivatives in the first direction
  have ha : ∀ a b : ℕ, chartWordDeriv (chartDirectionWord (a, b)) (fun y => ∏ i, g i y) =
      fun y => ((leibnizAllocations m a b).map (fun ω => ∏ i, G i (ω i) y)).sum := by
    intro a b
    induction a with
    | zero => simpa [leibnizAllocations] using hb b
    | succ a ih =>
      have hw : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      funext y
      rw [hw]
      change fderiv ℝ (chartWordDeriv (chartDirectionWord (a, b)) (fun y => ∏ i, g i y)) y
        (planeDir 0) = _
      rw [ih]
      exact fderiv_allocationSum G 0 hdiff (hstep 0) _ y
  exact ha α.1 α.2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
