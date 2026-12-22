import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.FloerDeformedMap

/-! Targets for the card «Pardon C.1.5 (iv) / (C.1.7) · 圆柱上的图与渐近/能量/残差条件»: the public
names of `FloerDeformedMap` and their basic shape. -/

open scoped Manifold ContDiff
noncomputable section
open ImplicitAtlas.Full.AN

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type} [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  (L : FloerLocalInput I M)

/-- The data `(α, w, ℓ_{α,w}, u, e)` of a deformed Floer map. -/
example (d : FloerDeformedMap.Data L) : L.Parameters := d.a

example (d : FloerDeformedMap.Data L) : L.T.Preimage → M := d.map

example (d : FloerDeformedMap.Data L) : L.Coefficients := d.param

/-- `(C.1.7)`: a solution has the glued trajectory `ℓ_{α,w}`. -/
example (d : FloerDeformedMap.Data L) (hs : FloerDeformedMap.IsSolution L d) :
    L.IsTrajectory d.a d.ℓ := by
  obtain ⟨h₁, _⟩ := hs
  exact h₁

/-- `(C.1.7)`: the residual `L.residual` vanishes on the deformed cylinders. -/
example (d : FloerDeformedMap.Data L) (hs : FloerDeformedMap.IsSolution L d) (q : L.T.Preimage)
    (hk : L.D.Kept (L.alpha d.a) q) (hsm : L.T.IsSmoothPoint q) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    L.residual d.a d.ℓ d.map d.param q v = 0 := by
  obtain ⟨_, h₂⟩ := hs
  exact h₂ q hk hsm v

/-- Smoothness, finite energy and the asymptotic condition (C.1.5 (iv)) are predicates on the data. -/
example (d : FloerDeformedMap.Data L) : Prop := FloerDeformedMap.IsSmooth L d

example (d : FloerDeformedMap.Data L) : Prop := FloerDeformedMap.HasFiniteEnergy L d

example (d : FloerDeformedMap.Data L) : Prop := FloerDeformedMap.IsAsymptotic L d

end
