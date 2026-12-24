import ImplicitAtlas.Specs.Full.DM.GromovBasis
import ImplicitAtlas.Specs.Full.WT.StableInput

/-!
# PRC02A: the geometric curve atlas (Pardon §9.1–9.2, Def. 9.2.1 (iv), fn. 31–32, (B.1.3))

The coarse Deligne–Mumford topology `ImplicitAtlas.Full.WT.dmTopology` on isomorphism classes of
stable curves — the finest topology for which the classifying map of every holomorphic curve chart
is continuous — and its pointed analogue `pointedTopology` on the universal curve are fixed here,
together with the notion of a *versal* (Kuranishi) chart and the bundle of properties,
`GeometricCurveAtlas`, that the analytic construction of `M̄_{g,n}` and of its universal curve
`C̄_{g,n}` provides (Deligne–Mumford 1969, §1 Lemma 1.3, Lemma 1.4, Prop. 1.5 and §4; Pardon
Def. 9.1.1, Def. 9.2.1 (iv), footnotes 31–32, (B.1.3)).  Nothing is asserted in this file.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.DM
open GW

/-- The topology of the universal curve over the coarse space (Def. 9.1.1, (B.1.3)): the finest
topology for which the total-space map `CurvePatch.total` of every holomorphic curve chart is
continuous.  No compactness, separation or coverage property is built in. -/
def pointedTopology (g n : ℕ) : TopologicalSpace (PointedClasses g n) :=
  ⨆ P : {P : CurvePatch g n // ImplicitAtlas.Full.WT.HolomorphicPatch P},
    TopologicalSpace.coinduced P.1.total P.1.topT

/-- A chart is **versal** (a Kuranishi family; Deligne–Mumford 1969, Lemma 1.3, Lemma 1.4 and
Prop. 1.5, Pardon §9.2 (iv) with footnotes 31–32 and (B.1.3)): it is holomorphic, and every
holomorphic chart of a curve isomorphic to one of its fibres is locally pulled back from it,
with the lift prescribed by the given isomorphism of that fibre — i.e. `CurvePatch.compatible`
with every holomorphic chart.  Stabilizers need not act effectively (footnote 31). -/
def VersalPatch (P : CurvePatch g n) : Prop :=
  ImplicitAtlas.Full.WT.HolomorphicPatch P ∧ ∀ Q : CurvePatch g n,
    ImplicitAtlas.Full.WT.HolomorphicPatch Q → P.compatible Q

/-- Def. 9.1.1 and Def. 9.2.1 (iv), footnotes 31–32 and (B.1.3), at the level of the coarse
topologies `ImplicitAtlas.Full.WT.dmTopology` and `pointedTopology`: every point of `M̄_{g,n}`
carries a holomorphic orbifold chart `B_α/Γ_α` (with possibly ineffective stabilizer, fn. 31)
whose actual fibres are the curves (fn. 32); both coarse spaces are compact Hausdorff and second
countable; the classifying maps are continuous and open with fibres the `Γ_α`-orbits; the
projection `C̄_{g,n} → M̄_{g,n}` of the universal curve is continuous; and any two charts are
linked by holomorphic orbifold transition maps. -/
structure GeometricCurveAtlas (g n : ℕ) where
  /-- A versal chart at every point of the coarse space. -/
  chart : StableClasses g n → CurvePatch g n
  versal : ∀ x, VersalPatch (chart x)
  /-- The chart at `x` classifies a curve representing `x` (Def. 9.2.1 (iv)). -/
  covering : ∀ x, x ∈ Set.range (chart x).base
  /-- `M̄_{g,n}` is compact Hausdorff second countable (Def. 9.1.1). -/
  compact : @CompactSpace (StableClasses g n) (ImplicitAtlas.Full.WT.dmTopology g n)
  hausdorff : @T2Space (StableClasses g n) (ImplicitAtlas.Full.WT.dmTopology g n)
  secondCountable : @SecondCountableTopology (StableClasses g n) (ImplicitAtlas.Full.WT.dmTopology g n)
  /-- `C̄_{g,n}` is compact Hausdorff second countable ((B.1.3)). -/
  pointedCompact : @CompactSpace (PointedClasses g n) (pointedTopology g n)
  pointedHausdorff : @T2Space (PointedClasses g n) (pointedTopology g n)
  pointedSecondCountable : @SecondCountableTopology (PointedClasses g n) (pointedTopology g n)
  /-- The projection of the universal curve is continuous. -/
  projContinuous : @Continuous (PointedClasses g n) (StableClasses g n)
    (pointedTopology g n) (ImplicitAtlas.Full.WT.dmTopology g n)
    (UniversalCurve.coarseProjQuot (markedRelation g n))
  /-- Classifying maps of the charts are continuous and open, with fibres the `Γ_α`-orbits
  (Def. 9.2.1 (iv), fn. 31–32). -/
  baseContinuous : ∀ x, @Continuous (chart x).B (StableClasses g n)
    (chart x).topB (ImplicitAtlas.Full.WT.dmTopology g n) (chart x).base
  baseOpen : ∀ x, @IsOpenMap (chart x).B (StableClasses g n)
    (chart x).topB (ImplicitAtlas.Full.WT.dmTopology g n) (chart x).base
  baseOrbits : ∀ x b c, (chart x).base b = (chart x).base c ↔ ∃ γ : (chart x).G, γ • b = c
  /-- Total-space maps of the charts are continuous and open, with fibres the `Γ_α`-orbits. -/
  totalContinuous : ∀ x, @Continuous (chart x).T (PointedClasses g n)
    (chart x).topT (pointedTopology g n) (chart x).total
  totalOpen : ∀ x, @IsOpenMap (chart x).T (PointedClasses g n)
    (chart x).topT (pointedTopology g n) (chart x).total
  totalOrbits : ∀ x z w, (chart x).total z = (chart x).total w ↔ ∃ γ : (chart x).G, γ • z = w
  /-- Holomorphic orbifold transition maps between any two charts ((B.1.3)). -/
  transitions : ∀ x y, (chart x).compatible (chart y)

end ImplicitAtlas.Full.DM
