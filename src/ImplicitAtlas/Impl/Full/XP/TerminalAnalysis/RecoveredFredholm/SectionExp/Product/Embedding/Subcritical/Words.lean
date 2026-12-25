import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.RieszKernel

/-!
# First derivatives of the standard direction words of a smooth function

Used for the subcritical chart Sobolev embeddings (Adams–Fournier, Theorem 4.12; Pardon,
arXiv:1309.2370v6, (B.1.6) and §B.4).  For smooth `u` the derivative of the word derivative
`∂₀^a ∂₁^b u` in the direction `∂₀`, resp. `∂₁`, is the word derivative with multi-index
`(a+1, b)`, resp. `(a, b+1)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)

/-- Iterated directional derivatives of a smooth function are smooth. -/
theorem chartWordDeriv_contDiff {u : PlaneCoord → ℝ} (hu : ∀ m : ℕ, ContDiff ℝ m u) :
    ∀ (w : List PlaneCoord) (m : ℕ), ContDiff ℝ m (chartWordDeriv w u)
  | [], m => hu m
  | v :: w, m => by
      have h1 : ContDiff ℝ ((m + 1 : ℕ)) (chartWordDeriv w u) :=
        chartWordDeriv_contDiff hu w (m + 1)
      have h2 : ContDiff ℝ m (fderiv ℝ (chartWordDeriv w u)) :=
        h1.fderiv_right (by push_cast; exact le_rfl)
      exact h2.clm_apply contDiff_const

/-- Two adjacent letters of a word commute. -/
theorem chartWordDeriv_swap {u : PlaneCoord → ℝ} (hu : ∀ m : ℕ, ContDiff ℝ m u)
    (v v' : PlaneCoord) (l : List PlaneCoord) :
    chartWordDeriv (v :: v' :: l) u = chartWordDeriv (v' :: v :: l) u := by
  funext x
  set h := chartWordDeriv l u with hh
  have h2 : ContDiff ℝ 2 h := by
    have := chartWordDeriv_contDiff hu l 2
    simpa using this
  have hd : Differentiable ℝ (fderiv ℝ h) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have key : ∀ a b : PlaneCoord,
      fderiv ℝ (fun y => fderiv ℝ h y b) x a = fderiv ℝ (fderiv ℝ h) x a b := by
    intro a b
    rw [fderiv_clm_apply (hd x) (differentiableAt_const b)]
    simp
  show fderiv ℝ (fun y => fderiv ℝ h y v') x v = fderiv ℝ (fun y => fderiv ℝ h y v) x v'
  rw [key, key]
  exact second_derivative_symmetric (f := h) (f' := fderiv ℝ h)
    (fun y => ((h2.differentiable (by norm_num)) y).hasFDerivAt) (hd x).hasFDerivAt v v'

/-- A letter can be moved to the front past a block of equal letters. -/
theorem chartWordDeriv_replicate_cons {u : PlaneCoord → ℝ} (hu : ∀ m : ℕ, ContDiff ℝ m u)
    (e v : PlaneCoord) (l : List PlaneCoord) :
    ∀ a : ℕ, chartWordDeriv (List.replicate a e ++ v :: l) u =
      chartWordDeriv (v :: (List.replicate a e ++ l)) u
  | 0 => rfl
  | a + 1 => by
      have ih := chartWordDeriv_replicate_cons hu e v l a
      have h : chartWordDeriv (List.replicate (a + 1) e ++ v :: l) u =
          chartWordDeriv (e :: v :: (List.replicate a e ++ l)) u := by
        rw [List.replicate_succ, List.cons_append]
        funext x
        show fderiv ℝ (chartWordDeriv (List.replicate a e ++ v :: l) u) x e =
          fderiv ℝ (chartWordDeriv (v :: (List.replicate a e ++ l)) u) x e
        rw [ih]
      rw [h, chartWordDeriv_swap hu, List.replicate_succ, List.cons_append]

/-- The two coordinate derivatives of a standard direction word of a smooth function, and its
`C¹` regularity. -/
theorem wordDerivativeStep :
    ∀ (u : PlaneCoord → ℝ), (∀ m : ℕ, ContDiff ℝ m u) → ∀ a b : ℕ,
      ContDiff ℝ 1 (chartWordDeriv (chartDirectionWord (a, b)) u) ∧
      (fun x => fderiv ℝ (chartWordDeriv (chartDirectionWord (a, b)) u) x (planeDir 0)) =
        chartWordDeriv (chartDirectionWord (a + 1, b)) u ∧
      (fun x => fderiv ℝ (chartWordDeriv (chartDirectionWord (a, b)) u) x (planeDir 1)) =
        chartWordDeriv (chartDirectionWord (a, b + 1)) u := by
  intro u hu a b
  refine ⟨?_, ?_, ?_⟩
  · have h := chartWordDeriv_contDiff hu (chartDirectionWord (a, b)) 1
    simpa using h
  · have h : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
      simp [chartDirectionWord, List.replicate_succ]
    rw [h]
    rfl
  · have h : chartDirectionWord (a, b + 1) =
        List.replicate a (planeDir 0) ++ planeDir 1 :: List.replicate b (planeDir 1) := by
      simp [chartDirectionWord, List.replicate_succ]
    rw [h, chartWordDeriv_replicate_cons hu]
    rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
