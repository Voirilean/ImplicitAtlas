import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.FloerBrokenSource

/-! Targets for the card «Pardon C.1.5 · 粘合参数域 M̄ 与断圆柱纤维 C̄^$»: the public names of
`FloerBrokenSource` and their basic shape. -/

open scoped Manifold ContDiff
noncomputable section
open ImplicitAtlas.Full.AN

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type} [TopologicalSpace B]
  {I : ModelWithCorners ℝ E B} {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  (L : FloerLocalInput I M)

/-- `M̄`: the main gluing parameters lie in `(ℝ^{k-1}_{≥0})^{≤𝔰}`. -/
example (b : FloerBrokenSource.Base L) : b.gluing.main ∈ L.Dm.breakParams :=
  FloerBrokenSource.mem_breakParams L b

/-- `M̄`: the gluing is small. -/
example (b : FloerBrokenSource.Base L) : L.D.Small b.gluing :=
  FloerBrokenSource.small_gluing L b

/-- The capped fibre `C^$_α` over a point of `M̄`. -/
example (b : FloerBrokenSource.Base L) : Type := FloerBrokenSource.fibre L b

/-- The total space `C̄^$` fibres over `M̄`. -/
example : Type := FloerBrokenSource.Total L

example (x : FloerBrokenSource.Total L) : FloerBrokenSource.Base L := FloerBrokenSource.proj L x

/-- The retained points of the normalization of `C_α` and the circles over the punctures land in
`C^$_α`. -/
example (b : FloerBrokenSource.Base L) (q : L.T.Preimage) (hk : L.D.Kept b.gluing q) :
    FloerBrokenSource.fibre L b := FloerBrokenSource.ofPreimage L b q hk

example (b : FloerBrokenSource.Base L) (i : Fin (L.k + 1)) :
    Circle → FloerBrokenSource.fibre L b := FloerBrokenSource.circle L b i

end
