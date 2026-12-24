import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.TameGeometry

/-!
# Local two-forms in charts on closed symplectic manifolds (Pardon §9.1, §10.1)

Standing hypothesis of Pardon §§9–10: the target `X` is a closed symplectic manifold, i.e. a
compact Hausdorff smooth manifold without boundary carrying a closed nondegenerate two-form
`form`; §9.1 then fixes a smooth almost complex structure tamed by `form`, and Def. 10.1.2 defines the
Hamiltonian vector field through `ι_{X_H} form = dH`.

GW01 encodes the two-form on the actual tangent bundle as `AN.SymplecticStructure 𝓘(ℝ, E) X`,
tested in extended charts through `AN.chartTwoForm` and `AN.extDeriv`. This file gives the
equivalent chartwise presentation. A `LocalTwoForm E M` assigns to every `p : M` and chart
coordinate `y : E` a bilinear form `sympForm p y : E →ₗ[ℝ] E →ₗ[ℝ] ℝ`; values off the chart
target of `p` are unconstrained extension values, and no global coordinates, constant
coefficients or exactness are ever assumed. `symplecticInCharts` requires that on each chart
target the form is alternating and nondegenerate (`GW.symplecticFiber`), smooth in every
coefficient, closed in the sense of the cyclic identity `dform = 0` on constant vector fields
(`formClosedAt`), and that on overlaps it is the pullback along the differential of the
transition map.
All conversion comparisons below concern only points in the relevant open chart target;
unconstrained extension values cannot be identified with the pulled-back form.

`ClosedSmoothInput`, `GWtoLocal`, `LocalToGW`, `LocalGWCompat`, `closedSymplecticToChartwise`
and `chartwiseToClosedSymplectic` state the conversion to, and compatibility with, GW01's
tangent-bundle input. Everything here is a `Prop` to be proved elsewhere; no conclusion is
built into a definition.
-/

noncomputable section
namespace ImplicitAtlas.Full.AT

open scoped Manifold ContDiff

section Local

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- A chartwise two-form: for `p : M` and chart coordinate `y : E` a bilinear form on the
model `E`. Only `y ∈ (chartAt E p).target` is meaningful; other values are unconstrained
extension values. -/
abbrev LocalTwoForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type)
    [TopologicalSpace M] [ChartedSpace E M] : Type :=
  M → E → (E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

/-- Closedness at the chart coordinate `y` of the chart at `p`: the cyclic identity for the
exterior derivative on constant vector fields, written with ordinary derivatives (the model is
boundaryless). -/
def formClosedAt (sympForm : LocalTwoForm E M) (p : M) (y : E) : Prop :=
  ∀ u v w : E,
    fderiv ℝ (fun z => sympForm p z v w) y u + fderiv ℝ (fun z => sympForm p z w u) y v +
      fderiv ℝ (fun z => sympForm p z u v) y w = 0

/-- Chartwise symplectic: on each chart target the form is alternating and nondegenerate
(`GW.symplecticFiber`), smooth in every coefficient, and closed (`formClosedAt`); on overlaps
it is the pullback of the neighbouring chart's form along the differential `D` of the
transition map `chartAt E q ∘ (chartAt E p).symm`. -/
def symplecticInCharts (sympForm : LocalTwoForm E M) : Prop :=
  (∀ p : M, ∀ y ∈ (chartAt E p).target,
    ImplicitAtlas.Full.GW.symplecticFiber (sympForm p y) ∧
    (∀ u v : E, ContDiffAt ℝ ∞ (fun z => sympForm p z u v) y) ∧ formClosedAt E sympForm p y) ∧
  ∀ p q x : M, x ∈ (chartAt E p).source → x ∈ (chartAt E q).source →
    ∀ u v : E,
      let D := fderiv ℝ (fun z : E => chartAt E q ((chartAt E p).symm z)) (chartAt E p x)
      sympForm p (chartAt E p x) u v = sympForm q (chartAt E q x) (D u) (D v)

end Local

section Compat

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M]

/-- §9.1 standing hypothesis on the target: a closed smooth manifold modelled on the
finite-dimensional real vector space `E`, without boundary (the model with corners is
`𝓘(ℝ, E)` itself), compact and Hausdorff. -/
def ClosedSmoothInput : Prop :=
  FiniteDimensional ℝ E ∧ IsManifold 𝓘(ℝ, E) ∞ M ∧ CompactSpace M ∧ T2Space M

/-- `form` is the chartwise form of the GW01 tangent-bundle structure `σ`: its coefficients are
those of `σ.omega` read through `AN.chartTwoForm`, and it is symplectic in charts. -/
def ChartwiseOfGW (σ : AN.SymplecticStructure 𝓘(ℝ, E) M) (form : LocalTwoForm E M) : Prop :=
  (∀ x y, y ∈ (chartAt E x).target → ∀ u v, form x y u v = AN.chartTwoForm 𝓘(ℝ, E) M σ.omega x y u v) ∧
    symplecticInCharts E form

/-- Conversion GW01 → charts: every symplectic structure on the tangent bundle (smooth, closed,
skew, nondegenerate in the sense of `AN.SymplecticStructure`) determines a chartwise symplectic
form with the same chart coefficients. -/
def GWtoLocal (σ : AN.SymplecticStructure 𝓘(ℝ, E) M) : Prop :=
  ∃ form : LocalTwoForm E M, ChartwiseOfGW E M σ form

/-- Conversion charts → GW01: a chartwise symplectic form on a closed smooth manifold
determines a symplectic structure on the tangent bundle, given in the chart at `x` directly by
`form x (chartAt E x x)`, whose chart coefficients are those of `form` on every chart. -/
def LocalToGW (form : LocalTwoForm E M) : Prop :=
  ClosedSmoothInput E M → symplecticInCharts E form →
    ∃ σ : AN.SymplecticStructure 𝓘(ℝ, E) M,
      (∀ (x : M) (v w : E), σ.omega x v w = form x (chartAt E x x) v w) ∧
      (∀ (x : M) (y : E), y ∈ (chartAt E x).target → ∀ u v : E, AN.chartTwoForm 𝓘(ℝ, E) M σ.omega x y u v = form x y u v)

/-- Compatibility of the two presentations: converting a tangent-bundle form to charts and back
by the rule of `LocalToGW` recovers the original form on every tangent space (the differential
of the inverse chart is the identity at the chart point). -/
def LocalGWCompat : Prop :=
  ∀ σ : AN.SymplecticStructure 𝓘(ℝ, E) M, ∀ form : LocalTwoForm E M, ChartwiseOfGW E M σ form →
    ∀ σ' : AN.SymplecticStructure 𝓘(ℝ, E) M,
      (∀ (x : M) (v w : E), σ'.omega x v w = form x (chartAt E x x) v w) →
      σ'.omega = σ.omega

/-- The chartwise formulation of "closed symplectic manifold" (§9.1): closed smooth target
together with a chartwise symplectic form. -/
def ChartwiseClosedSymplectic (form : LocalTwoForm E M) : Prop :=
  ClosedSmoothInput E M ∧ symplecticInCharts E form

/-- Every GW01 closed symplectic manifold is chartwise symplectic, with the chart coefficients
of its tangent-bundle form. -/
def closedSymplecticToChartwise (M' : GW.ClosedSymplectic E M) : Prop :=
  ∃ form : LocalTwoForm E M, ChartwiseClosedSymplectic E M form ∧
    ∀ x y, y ∈ (chartAt E x).target → ∀ u v, form x y u v = AN.chartTwoForm 𝓘(ℝ, E) M M'.symp.omega x y u v

/-- Every chartwise closed symplectic manifold is a GW01 closed symplectic manifold with the
same chart coefficients. -/
def chartwiseToClosedSymplectic (form : LocalTwoForm E M) : Prop :=
  ChartwiseClosedSymplectic E M form →
    ∃ M' : GW.ClosedSymplectic E M,
      ∀ x y, y ∈ (chartAt E x).target → ∀ u v, AN.chartTwoForm 𝓘(ℝ, E) M M'.symp.omega x y u v = form x y u v

end Compat

end ImplicitAtlas.Full.AT
end
