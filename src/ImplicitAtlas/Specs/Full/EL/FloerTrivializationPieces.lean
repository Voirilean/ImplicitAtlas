import ImplicitAtlas.Specs.Full.EL.FloerLinearizationContinuitySplit

/-!
# Pieces of the existence of a geometric local trivialization (C.13)

1. `FloerTrivializationDomainOpen`: the parameters `x` for which a real transport from the reference
   map `u₀` to the map `u_x` is defined and invertible (also after making it complex linear) and for
   which `u_x` stays in the patches and tubes of the reference norm data form an open set of
   `FloerOperatorTopology`.
2. `FloerCoefficientMembership`: multiplication by a coefficient `A(s, u(y), U(y))`, smooth in the
   target charts on an open set of `(s, m₁, m₂)` containing the diagonal and independent of `s` far
   out, maps the weighted section space
   along `u` into the weighted section space along `U`.
-/

noncomputable section
open Filter Topology ImplicitAtlas.Full.AN
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.EL

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The parameters which can be trivialized from `x₀` with the real transport `P` and the norm
data `c₀`. -/
noncomputable def floerTrivializationDomain (x₀ : FloerParameterFiber T p q k δ) (P : FloerRealTransport T)
    (c₀ : FloerNormChoice x₀.1.raw) : Set (FloerParameterFiber T p q k δ) :=
  {x | (∀ y : PlaneCoord,
      (x₀.castMap.outward true y, x.castMap.outward true y) ∈ P.diagNbhd ∧
      IsUnit (P.map (x₀.castMap.outward true y) (x.castMap.outward true y)) ∧
      IsUnit (P.complexMap (x₀.castPath.J (y 1)) (x.castPath.J (y 1))
        (x₀.castMap.outward true y) (x.castMap.outward true y))) ∧
    (∀ j : Fin c₀.m,
      x.castMap.inPatch (x₀.castPoint (c₀.patch j).base) (c₀.patch j).region) ∧
    ∀ b : Bool, x.castMap.inTube b (x₀.castTube b (c₀.tube b)) c₀.cut}

/-- Sub-card: the trivialization domain is open for the final topology of the parameter fibre. -/
noncomputable def FloerTrivializationDomainOpen : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ)
    (P : FloerRealTransport T) (c₀ : FloerNormChoice x₀.1.raw),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen (floerTrivializationDomain x₀ P c₀)

/-- The operator datum with the given path and map. -/
noncomputable def floerDatum (P : FloerCylinderPath T p q) (h : P.admissible k δ) (u : FloerCylinderMap T p q)
    (hu : u.weighted k δ) : FloerOperatorDatum :=
  ⟨⟨T, p, q, P, u, k, δ, h⟩, hu⟩

/-- Sub-card: multiplication by a coefficient along two maps preserves the weighted section spaces
of every order `4 ≤ m ≤ k`.  The paths play no role in the section spaces. -/
noncomputable def FloerCoefficientMembership : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (P₀ P₁ : FloerCylinderPath T p q)
    (h₀ : P₀.admissible k δ) (h₁ : P₁.admissible k δ) (u₀ u₁ : FloerCylinderMap T p q)
    (w₀ : u₀.weighted k δ) (w₁ : u₁.weighted k δ)
    (O : Set (ℝ × T.M × T.M)), IsOpen O → (∀ s z, (s, z, z) ∈ O) →
    ∀ (A : ℝ → T.M → T.M → (T.E →L[ℝ] T.E)),
    (∀ a b : T.M, ContDiffOn ℝ ∞
      (fun z : ℝ × T.E × T.E =>
        let m₁ := (extChartAt T.I a).symm z.2.1
        let m₂ := (extChartAt T.I b).symm z.2.2
        (T.toCoords b m₂).comp ((A z.1 m₁ m₂).comp (T.fromCoords a m₁)))
      {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
        (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ O}) →
    (∃ R : ℝ, (∀ s, R ≤ s → A s = A R) ∧ ∀ s, s ≤ -R → A s = A (-R)) →
    (∀ y : PlaneCoord, (y 1, u₀.outward true y, u₁.outward true y) ∈ O) →
    ∀ (c₀ : FloerNormChoice (floerDatum P₀ h₀ u₀ w₀).raw)
      (c₁ : FloerNormChoice (floerDatum P₁ h₁ u₁ w₁).raw)
      (m : ℕ), 4 ≤ m → m ≤ k → ∀ ξ : PlaneCoord → T.E,
      IsPeriodicAE ξ →
      (floerDatum P₀ h₀ u₀ w₀).raw.IsLocalSobolev m ξ →
      (∀ b, IsFloerTail m δ c₀.cut
        ((floerDatum P₀ h₀ u₀ w₀).raw.tubeExpr b (c₀.tube b) ξ)) →
      IsPeriodicAE (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (ξ y)) ∧
      (floerDatum P₁ h₁ u₁ w₁).raw.IsLocalSobolev m
        (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (ξ y)) ∧
      ∀ b, IsFloerTail m δ c₁.cut
        ((floerDatum P₁ h₁ u₁ w₁).raw.tubeExpr b (c₁.tube b)
          (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (ξ y)))

end ImplicitAtlas.Full.EL
end
