import Mathlib
import ImplicitAtlas.Specs.Full.AN.LinearizationRegularity

open ImplicitAtlas.Full.EL in
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {W Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : W →L[ℝ] Y) (pr : W →L[ℝ] Z) :
    LinearizationRegular D pr ↔ Function.Surjective (fun v : W => (D v, pr v)) :=
  (surjective_pair_iff D pr).symm

open ImplicitAtlas.Full.EL in
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {W Y V Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z) (i : W →L[ℝ] V) (j : Y →L[ℝ] Z)
    (h : ∀ x, D' (i x) = j (D x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hdense : DenseRange j) (hD : fredholmCondition D) (hD' : fredholmCondition D')
    (lift : EllipticLifting D D' i j) : LinearizationFredholm D D' i j h :=
  linearizationFredholm_of_lift D D' i j h hi hj hdense hD hD' lift

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL in
example {T V X : Type} [AddCommGroup T] [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] (D : PregluedKernelData T V X) (h : PregluedKernelVector D) (q : ℝ × T)
    (hq : q.1 ≤ D.S - 1) : D.bubbleVector q = D.ξ q := h.2.2.2.2.1 hq
