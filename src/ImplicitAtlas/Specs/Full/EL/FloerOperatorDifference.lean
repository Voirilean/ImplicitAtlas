import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces

/-!
# Operator-norm continuity of the pulled-back linearizations: the two pieces (C.13.2)

`Y` carries the target norm of the reference datum `x₀`, so the difference of two pulled-back
operators is measured on representatives along the reference map: a patch part and a weighted
tail part.
-/

noncomputable section
open Filter Topology MeasureTheory ImplicitAtlas.Full.AN
open scoped ContDiff ENNReal
namespace ImplicitAtlas.Full.EL

/-- Patch part of the difference of the pulled-back linearizations, in the norm choice of the
reference datum `x₀` (the norm of `Y`): representatives along `u₀` of `pull D x w` and
`pull D x₁ w`, on every patch and both components, in `W^{k-1,2}`. -/
def FloerOperatorDifferenceCore : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen U → x₀ ∈ U →
    ∀ (g : FloerGeometricTrivialization x₀ U)
      (D : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x),
      (∀ x : U, IsFloerLinearizationOn
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) (D x)) →
      ∀ (x₁ : U) (ε : ℝ), 0 < ε → ∀ᶠ x in 𝓝 x₁,
        ∀ (w : g.W) (η η₁ : FloerForms x₀.1.raw),
          g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x w) η →
          g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x₁ w) η₁ →
          ∀ (j : Fin g.toTrivialization.tgtRef.choice.m) (d : Fin 2),
            chartSobolevNormVec (g.toTrivialization.tgtRef.choice.patch j).region
                (x₀.1.raw.k - 1) 2
                ((g.toTrivialization.tgtRef.choice.patch j).expr
                  (fun y => (η y - η₁ y) (planeDir d)))
              ≤ ε * ‖w‖

/-- Weighted tail part of the same difference, on both ends. -/
def FloerOperatorDifferenceTail : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen U → x₀ ∈ U →
    ∀ (g : FloerGeometricTrivialization x₀ U)
      (D : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x),
      (∀ x : U, IsFloerLinearizationOn
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) (D x)) →
      ∀ (x₁ : U) (ε : ℝ), 0 < ε → ∀ᶠ x in 𝓝 x₁,
        ∀ (w : g.W) (η η₁ : FloerForms x₀.1.raw),
          g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x w) η →
          g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x₁ w) η₁ →
          ∀ (b : Bool) (d : Fin 2),
            floerTailNorm (x₀.1.raw.k - 1) x₀.1.raw.δ g.toTrivialization.tgtRef.choice.cut
                (x₀.1.raw.tubeExpr b (g.toTrivialization.tgtRef.choice.tube b)
                  (fun y => (η y - η₁ y) (planeDir d)))
              ≤ ε * ‖w‖

end ImplicitAtlas.Full.EL
end
