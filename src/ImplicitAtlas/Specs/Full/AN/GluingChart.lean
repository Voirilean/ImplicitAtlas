import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.NewtonPicard

/-!
# AN07-A · Pardon B.10–B.12, C.10–C.12: the projected local gluing chart

* `projectedChart g p x reg a b` — the conclusion of Lemma B.12.1 / C.12 and of Theorem B.1.1 (i)–(iii),
  (C.2.1): `g p = x`, an open `U ∋ p` with open image `g '' U ⊆ reg`, `b ∘ g = a` on `U` (the map commutes
  with the projection to `M × E/E′`), and a homeomorphism `↥U ≃ₜ ↥(g '' U)` induced by `g`.  Only a
  homeomorphism is required (Lemma B.12.1); the charts need not be smooth nor `S¹`-equivariant (footnote 51 of C.1).
* `cylinderBound μ gap s N l r` — the two-sided exponential bound of Proposition C.11.1 (b) on `S¹ × [0, N]`.
* `GluingReadout`, `gluingSection`, `gluingCoefficient`, `gluingMap` — the gluing map (B.10.1)–(B.10.4),
  (C.10.1)–(C.10.4) `(α, y, κ) ↦ (α, y, exp_{u_α} κ_{α,y}, e₀ + proj_E κ_{α,y})`, with `κ_{α,y}` the
  Newton–Picard solution of B.9.2 / C.9.2 (`correctedKernelVector`, AN06).
* `MapsNeighborhoodInto` (Lemma B.10.2 / C.10.2), `InjectiveOnNeighborhood` (B.10.3 / C.10.3),
  `CoversNeighborhoods` (B.11.5 / C.11.3) and `CommutesWithProjectionOnNeighborhood`, together with
  continuity B.10.4 / C.10.4: the five properties to be proved for the gluing maps.
* `GluingChartHypotheses`, `GluingChartHypotheses'` — the hypotheses of Lemma B.12.1 and the topological
  part of C.12; the conclusions `gluingChart_of_hypotheses`, `gluingChart_of_hypotheses'` are proved in
  `ImplicitAtlas.Impl.Full.AN.GluingChart.Ball`.
-/

noncomputable section
namespace ImplicitAtlas.Full.AN
open Filter

/-! ### The conclusions of B.12 / C.12 and the bound of C.11.1 -/

/-- The conclusion of Lemma B.12.1 / C.12, i.e. of Theorem B.1.1 (i)–(iii) and of the chart (C.2.1):
`g p = x`; there is an open neighborhood `U` of `p` whose image `g '' U` is open and contained in the
regular set `reg`; `g` commutes on `U` with the projections `a : P → Z` and `b : M → Z` (the projections
to `M × E/E′`, resp. to `ℂ^d × (ℝ^{k-1}_{≥0})_{≤ s} × ℝ* × ∏ (H_i)_{≤ s} × E/E′`); and `g` restricts to a
homeomorphism `↥U ≃ₜ ↥(g '' U)`.  Only a homeomorphism is required (Lemma B.12.1). -/
def projectedChart {P M Z : Type} [TopologicalSpace P] [TopologicalSpace M]
    (g : P → M) (p : P) (x : M) (reg : Set M) (a : P → Z) (b : M → Z) : Prop :=
  g p = x ∧ ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsOpen (g '' U) ∧ g '' U ⊆ reg ∧
    (∀ t ∈ U, b (g t) = a t) ∧
    ∃ e : ↥U ≃ₜ ↥(g '' U), ∀ t : ↥U, (e t).val = g t.val

/-- The two-sided bound of Proposition C.11.1 (b) for a connecting cylinder on `S¹ × [0, N]`:
`c_k · [e^{-μ δ s} ‖ξ(·,0)‖_{L²} + e^{-μ δ (N-s)} ‖ξ(·,N)‖_{L²}]`; `gap` is the smallest magnitude `δ`
of the eigenvalues of the asymptotic operator, `μ < 1`. -/
def cylinderBound (μ gap s N l r : ℝ) : ℝ :=
  Real.exp (-μ * gap * s) * l + Real.exp (-μ * gap * (N - s)) * r

/-! ### The gluing map (B.10.1)–(B.10.4), (C.10.1)–(C.10.4) -/

/-- The readouts of the moving fibers `(f p).X = W^{k,2,δ}(C_α, u_α^* TX)_D ⊕ E` into the data of the
moduli space, (B.10.1)–(B.10.2), (C.10.1)–(C.10.2): `exp p` is `exp_{u_α}` (acting on the section
component of a corrected vector), `proj p` is `proj_E` (the `E`-component), `e₀` is the base perturbation. -/
structure GluingReadout {P : Type} (f : P → GluingFiber) (U E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- `exp_{u_α}`. -/
  exp : ∀ p : P, (f p).X → U
  /-- `proj_E` as a continuous linear map. -/
  proj : ∀ p : P, (f p).X →L[ℝ] E
  /-- The base perturbation data `e₀`. -/
  e₀ : E

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Type} (f : P → GluingFiber) (F₀ : W → Y) (pre : ∀ p, BasedDirections F₀ → (f p).X)
  (T : ∀ p, (f p).H →L[ℝ] (f p).X)

/-- (B.10.1), (C.10.1): `u_{α,y,κ} := exp_{u_α} κ_{α,y}`, where `κ_{α,y}` is the Newton–Picard solution
of B.9.2 / C.9.2 (`correctedKernelVector`, the limit of the Newton iteration (B.9.6)–(B.9.7)). -/
def gluingSection {U E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : GluingReadout f U E) (p : P) (κ : BasedDirections F₀) : U :=
  r.exp p (correctedKernelVector f F₀ pre T p κ)

/-- (B.10.2), (C.10.2): `e_{α,y,κ} := e₀ + proj_E κ_{α,y}`. -/
def gluingCoefficient {U E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : GluingReadout f U E) (p : P) (κ : BasedDirections F₀) : E :=
  r.e₀ + r.proj p (correctedKernelVector f F₀ pre T p κ)

/-- The gluing map (B.10.3)–(B.10.4), (C.10.3)–(C.10.4): `(α, y, κ) ↦ (α, y, u_{α,y,κ}, e_{α,y,κ})`
(here `U` models the map component `u` of the moduli-space point and `E` the perturbation coefficient; the
marked points `{x_i}` of (C.10.4) are determined and omitted).  It commutes with the projection to the
non-`K` parameters by construction. -/
def gluingMap {U E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : GluingReadout f U E) : P × BasedDirections F₀ → P × U × E :=
  fun q => (q.1, gluingSection f F₀ pre T r q.1 q.2, gluingCoefficient f F₀ pre T r q.1 q.2)

@[simp] theorem gluingMap_apply {U E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : GluingReadout f U E) (p : P) (κ : BasedDirections F₀) :
    gluingMap f F₀ pre T r (p, κ) =
      (p, gluingSection f F₀ pre T r p κ, gluingCoefficient f F₀ pre T r p κ) := rfl

/-! ### The properties of the gluing map to be proved (B.10.2–B.10.4, B.11.5 / C.10.2–C.10.4, C.11.3) -/

/-- Lemma B.10.2 / C.10.2 (to be proved): `g` maps some open neighborhood of `q₀` into `S`
(the regular set, given by AN04). -/
def MapsNeighborhoodInto {Q M : Type} [TopologicalSpace Q] [TopologicalSpace M] (g : Q → M) (q₀ : Q)
    (S : Set M) : Prop :=
  ∃ O : Set Q, IsOpen O ∧ q₀ ∈ O ∧ ∀ q ∈ O, g q ∈ S

/-- Lemma B.10.3 / C.10.3 (to be proved): `g` is injective on some open neighborhood of `q₀`. -/
def InjectiveOnNeighborhood {Q M : Type} [TopologicalSpace Q] [TopologicalSpace M] (g : Q → M) (q₀ : Q) :
    Prop :=
  ∃ O : Set Q, IsOpen O ∧ q₀ ∈ O ∧ Set.InjOn g O

/-- Proposition B.11.5 / C.11.3 (to be proved): the restriction of `g` to any open neighborhood of `q₀`
is surjective onto a neighborhood of `g q₀`. -/
def CoversNeighborhoods {Q M : Type} [TopologicalSpace Q] [TopologicalSpace M] (g : Q → M) (q₀ : Q) : Prop :=
  ∀ V : Set Q, IsOpen V → q₀ ∈ V → ∃ W : Set M, IsOpen W ∧ g q₀ ∈ W ∧ W ⊆ g '' V

/-- The projection compatibility of (B.10.3), (C.10.3) ("commutes with the projection from both sides to
`M × E/E′`"): `b (g q) = a q` on some open neighborhood of `q₀`. -/
def CommutesWithProjectionOnNeighborhood {Q M Z : Type} [TopologicalSpace Q]
    (g : Q → M) (q₀ : Q) (a : Q → Z) (b : M → Z) : Prop :=
  ∃ O : Set Q, IsOpen O ∧ q₀ ∈ O ∧ ∀ q ∈ O, b (g q) = a q

/-- The hypotheses of Lemma B.12.1 / C.12 in the form used in the proof: a compact neighborhood `K` of
`q₀` on which `g` is continuous and injective (for `Q = ℝⁿ` take the closed unit ball), the covering
property B.11.5 / C.11.3, the regular image B.10.2 / C.10.2 and the projection compatibility. -/
def GluingChartHypotheses {Q M Z : Type} [TopologicalSpace Q] [TopologicalSpace M]
    (g : Q → M) (q₀ : Q) (reg : Set M) (a : Q → Z) (b : M → Z) : Prop :=
  (∃ K : Set Q, IsCompact K ∧ q₀ ∈ interior K ∧ ContinuousOn g K ∧ Set.InjOn g K) ∧
  CoversNeighborhoods g q₀ ∧ MapsNeighborhoodInto g q₀ reg ∧
  CommutesWithProjectionOnNeighborhood g q₀ a b

/-- The same hypotheses in the form of the paper for a locally compact Hausdorff parameter space
(`Q = ℂ^d × ℝ^{dim M} × K`, resp. the manifold with corners (C.2.1)): continuity on an open
neighborhood (B.10.4 / C.10.4), injectivity (B.10.3 / C.10.3), covering (B.11.5 / C.11.3), regular
image (B.10.2 / C.10.2) and projection compatibility. -/
def GluingChartHypotheses' {Q M Z : Type} [TopologicalSpace Q] [TopologicalSpace M]
    (g : Q → M) (q₀ : Q) (reg : Set M) (a : Q → Z) (b : M → Z) : Prop :=
  (∃ O : Set Q, IsOpen O ∧ q₀ ∈ O ∧ ContinuousOn g O) ∧ InjectiveOnNeighborhood g q₀ ∧
  CoversNeighborhoods g q₀ ∧ MapsNeighborhoodInto g q₀ reg ∧
  CommutesWithProjectionOnNeighborhood g q₀ a b

end ImplicitAtlas.Full.AN
end
