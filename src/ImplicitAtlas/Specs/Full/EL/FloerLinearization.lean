import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative
import ImplicitAtlas.Specs.Full.EL.FloerHomotopy

/-!
# The linearization of the Floer equation and its analysis

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), §C.13.2 (pp. 192–194, (C.13.4)–(C.13.5)),
§C.13.3 ((C.13.10)–(C.13.11)), C.1.6, C.4 and C.5.  Conventions of `FloerEnds`: the pair `(p, q)`
has positive orbit `p` (paired with `H₁`) and negative orbit `q` (paired with `H₀`), time is
measured in turns and the weight is `e^{2 δ s}` in the outward variable of both ends.

## What is defined

* `IsFloerLinearization x D` : a bounded operator `D : W → Y` between real normed spaces is *a
  linearization of the datum `x`* when it realizes the action criterion of (C.13.4) on
  representatives (`RealizesFloerDerivative`): there are complete weighted models of `W` and `Y`
  (`FloerSourceModel`, `FloerTargetModel`) such that `D w` is represented by `η` if and only if the
  representative `ξ` of `w` solves the weak equation of the tensor built from the **J-linear
  connection** `∇_X Y = ½(∇⁰_X Y - J(∇⁰_X(JY)))` (`FloerConnectionData.corrected`), the weak
  derivatives of the first jets of `u` and of the section, the Hamiltonian term and the torsion
  term, projected on the (0,1) part, in the **trajectory convention** of the proof of C.11.1 and
  Fredholm statement of `FloerDerivative` (the coefficient `-1` of the Hamiltonian term; the
  coefficient `+2` printed in (C.13.4) is *not* identified with it and is not claimed here).  The
  weight is the actual one of the datum: `x.raw.δ` avoids the spectrum of the asymptotic
  operators of both ends (`FloerEnd.avoids`, `x.raw.small`).  Neither Fredholmness, nor
  surjectivity, nor a solution of the nonlinear equation is part of the definition.
* `FloerTrivialization`: a *local trivialization* over a set `U` of the parameter fibre
  `FloerParameterFiber` (paths `H, J` and maps `u` with fixed ends, order and weight): fixed
  Banach spaces `W`, `Y`, source and target models at every point of `U`, and isomorphisms of `W`,
  `Y` with them *induced by a field of linear isomorphisms of the fibres of `u^*TM`* (the
  transports `srcTransport`, `tgtTransport`): the same section represents `w` along `u₀` and
  `Φ_x w` along `u_x`.
* `FloerLinearizationContinuity`, `FloerLinearizationIndex`, `FloerLinearizationAnalysis`: the
  statements (to be proved) described below.

## What `FloerLinearizationAnalysis` says (all quantifiers over raw geometric data)

1. the analyses already stated for the ends, the weighted maps and their topology, the relative
   classes, the connection, the section models, the derivative (existence of models, Fredholmness
   for *every* realization, comparison of the models, bridge with EL04) and the thickened
   operators `D = D_hol + compact`, `D_hol = D` without (C.5.6)–(C.5.8) of (C.13.10)–(C.13.11);
2. continuity under local trivializations: every point of the parameter fibre (for the final
   topology `FloerOperatorTopology`) has an open neighbourhood with a local trivialization in
   which the pulled operators form a norm-continuous family of Fredholm operators;
3. the Fredholm index depends on `(H, J, u)` only through the relative class of `u` (this is the
   statement that the orientation line `o_{p,q}` is attached to the homotopy class).

## Scope

Nothing of 1.–3. is proved here.  Only formal consequences of the definitions are proved: the
projections of the conjunction, that every linearization is Fredholm and that two linearizations
of the same datum are conjugate by Banach isomorphisms (given the stated analysis), and the
spectral gap in the eigenvalue form of AN.  The comparison of two trivializations (the transition
functions) is **not** claimed: it belongs to the gluing of the determinant lines (EL05T/EL05H).
-/

noncomputable section
open Filter Topology ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Full.EL

/-! ### The operator -/

/-- **A linearization of the Floer datum `x`** (Pardon (C.13.4)): a bounded operator whose graph on
representatives is the weak equation of the J-linearly corrected covariant derivative (trajectory
convention, see the header), in complete weighted models of the source `W^{k,2,δ}(u^*TM)` and of
the target `W^{k-1,2,δ}(Ω^{0,1} ⊗ u^*TM)`.  The condition is that of `RealizesFloerDerivative`; no
Fredholm hypothesis, no surjectivity, no solution of the equation enters. -/
def IsFloerLinearization (x : FloerOperatorDatum) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) : Prop :=
  RealizesFloerDerivative x D

/-- The same criterion in two *given* models. -/
def IsFloerLinearizationOn {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (D : W →L[ℝ] Y) : Prop :=
  RealizesFloerDerivativeOn ms mt D

theorem IsFloerLinearization.completeSource {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (h : IsFloerLinearization x D) : CompleteSpace W :=
  h.1

theorem IsFloerLinearization.completeTarget {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (h : IsFloerLinearization x D) : CompleteSpace Y :=
  h.2.1

theorem IsFloerLinearization.exists_models {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (h : IsFloerLinearization x D) :
    ∃ (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y), IsFloerLinearizationOn ms mt D :=
  h.2.2

theorem IsFloerLinearizationOn.isFloerLinearization {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace W] [CompleteSpace Y]
    {ms : FloerSourceModel x W} {mt : FloerTargetModel x Y} {D : W →L[ℝ] Y}
    (h : IsFloerLinearizationOn ms mt D) : IsFloerLinearization x D :=
  ⟨inferInstance, inferInstance, ms, mt, h⟩

/-- On given models there is at most one linearization. -/
theorem IsFloerLinearizationOn.unique {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ms : FloerSourceModel x W} {mt : FloerTargetModel x Y} {D D' : W →L[ℝ] Y}
    (h : IsFloerLinearizationOn ms mt D) (h' : IsFloerLinearizationOn ms mt D') : D = D' :=
  RealizesFloerDerivativeOn.unique h h'

/-- The spectral gap of a datum, in the form of the orbit frames of AN: the weight is smaller than
the modulus of every eigenvalue of an asymptotic operator of either end. -/
theorem FloerOperatorDatum.eigenvalue_gap_positive (x : FloerOperatorDatum) (n : ℕ)
    (G : x.raw.p.Frame x.raw.path.plus n)
    (A : OrbitOperator (EuclideanSpace ℝ (Fin n))) (h : G.isAsymptoticOperator A) :
    ∀ a ∈ endEigenvalues _ A, x.raw.δ < |a| :=
  (FloerEnd.avoids_iff x.raw.p x.raw.path.plus x.raw.δ n G A h).mp (x.raw.small.2.2.2.2 n G)

/-- The same for the negative end. -/
theorem FloerOperatorDatum.eigenvalue_gap_negative (x : FloerOperatorDatum) (n : ℕ)
    (G : x.raw.q.Frame x.raw.path.minus n)
    (A : OrbitOperator (EuclideanSpace ℝ (Fin n))) (h : G.isAsymptoticOperator A) :
    ∀ a ∈ endEigenvalues _ A, x.raw.δ < |a| :=
  (FloerEnd.avoids_iff x.raw.q x.raw.path.minus x.raw.δ n G A h).mp (x.raw.small.2.2.2.1 n G)

/-! ### Local trivializations of the bundles of weighted spaces -/

section Trivialization

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- A section `ξ` of `u₀^*TM` is carried to a section along `u` by a field of linear isomorphisms of
the fibres `E`. -/
def floerTransportSection {x₀ x : FloerOperatorDatum}
    (τ : PlaneCoord → (x₀.raw.target.E ≃L[ℝ] x.raw.target.E)) (ξ : FloerAlong x₀.raw) :
    FloerAlong x.raw :=
  fun y => τ y (ξ y)

/-- The same for the values of a `1`-form (the target of the operator). -/
def floerTransportForm {x₀ x : FloerOperatorDatum}
    (τ : PlaneCoord → (x₀.raw.target.E ≃L[ℝ] x.raw.target.E)) (η : FloerForms x₀.raw) :
    FloerForms x.raw :=
  fun y => (τ y : x₀.raw.target.E →L[ℝ] x.raw.target.E).comp (η y)

/-- A **local trivialization** over `U ⊆ FloerParameterFiber T p q k δ` with reference point `x₀`
(a datum with the same ends, order and weight): fixed spaces `W`, `Y` realizing the models of the
reference, and at every `x ∈ U` models `Ws x`, `Ys x` of the weighted spaces of `x`, identified with
`W`, `Y` by isomorphisms `srcIso x`, `tgtIso x` of the topological vector spaces.  The isomorphisms
are the geometric ones: if `ξ` represents `w` along `u₀` then the transported section
`τ_x ξ` represents `srcIso x w` along `u_x` (and likewise for the values of the forms);
`srcIso x`, `tgtIso x` are thereby determined by the transports.  No claim about the existence
of such data or about continuity is part of the structure. -/
structure FloerTrivialization (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)) (W Y : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Type 1 where
  srcRef : FloerSourceModel x₀.1 W
  tgtRef : FloerTargetModel x₀.1 Y
  Ws : U → Type
  [normedWs : ∀ x, NormedAddCommGroup (Ws x)]
  [spaceWs : ∀ x, NormedSpace ℝ (Ws x)]
  Ys : U → Type
  [normedYs : ∀ x, NormedAddCommGroup (Ys x)]
  [spaceYs : ∀ x, NormedSpace ℝ (Ys x)]
  srcModel : ∀ x : U, FloerSourceModel x.1.1 (Ws x)
  tgtModel : ∀ x : U, FloerTargetModel x.1.1 (Ys x)
  srcTransport : ∀ x : U, PlaneCoord → (x₀.1.raw.target.E ≃L[ℝ] x.1.1.raw.target.E)
  tgtTransport : ∀ x : U, PlaneCoord → (x₀.1.raw.target.E ≃L[ℝ] x.1.1.raw.target.E)
  srcIso : ∀ x : U, W ≃L[ℝ] Ws x
  tgtIso : ∀ x : U, Y ≃L[ℝ] Ys x
  src_rep : ∀ (x : U) (w : W) (ξ : FloerAlong x₀.1.raw), srcRef.rel w ξ →
    (srcModel x).rel (srcIso x w) (floerTransportSection (srcTransport x) ξ)
  tgt_rep : ∀ (x : U) (w : Y) (η : FloerForms x₀.1.raw), tgtRef.rel w η →
    (tgtModel x).rel (tgtIso x w) (floerTransportForm (tgtTransport x) η)

attribute [instance] FloerTrivialization.normedWs FloerTrivialization.spaceWs
  FloerTrivialization.normedYs FloerTrivialization.spaceYs

variable {x₀ : FloerParameterFiber T p q k δ} {U : Set (FloerParameterFiber T p q k δ)}
  {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The operator `D x : Ws x → Ys x` read in the trivialization: `Ψ_x⁻¹ ∘ D_x ∘ Φ_x : W → Y`. -/
def FloerTrivialization.pull (τ : FloerTrivialization x₀ U W Y)
    (D : ∀ x : U, τ.Ws x →L[ℝ] τ.Ys x) (x : U) : W →L[ℝ] Y :=
  ((τ.tgtIso x).symm : τ.Ys x →L[ℝ] Y).comp ((D x).comp (τ.srcIso x : W →L[ℝ] τ.Ws x))

/-- **Continuity of the identifications** (the norms of the bundles, transported to the fixed
spaces, form a continuous family for the final topology of the parameter fibre): at every point
`x₁ ∈ U` and for every `ε > 0`, for `x ∈ U` near `x₁` and every `w` the two norms of `w` differ by
at most `ε ‖w‖`, for the source and for the target. -/
def FloerTrivialization.NormsContinuous (τ : FloerTrivialization x₀ U W Y) : Prop :=
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  ∀ x₁ : U, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 x₁,
    (∀ w : W, |‖τ.srcIso x w‖ - ‖τ.srcIso x₁ w‖| ≤ ε * ‖w‖) ∧
    ∀ w : Y, |‖τ.tgtIso x w‖ - ‖τ.tgtIso x₁ w‖| ≤ ε * ‖w‖

end Trivialization

/-! ### The statements -/

/-- **Continuity under local trivializations** (statement): for fixed ends, order and weight, every
point `x₀` of the parameter fibre has a neighbourhood, open for the final topology
`FloerOperatorTopology` (paths `H, J` and maps `u` vary together), with complete Banach spaces `W`,
`Y` and a local trivialization with continuous norms such that the linearizations (the operators
of the given models, determined by them) pulled back to `(W, Y)` form a family of Fredholm operators
which is continuous for the operator norm.  The quantifiers run over **all** raw data
`(T, p, q, k, δ, x₀)`; neither the Fredholm property nor the continuity is assumed. -/
def FloerLinearizationContinuity : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    ∃ (U : Set (FloerParameterFiber T p q k δ)) (W Y : Type)
      (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      IsOpen U ∧ x₀ ∈ U ∧ CompleteSpace W ∧ CompleteSpace Y ∧
      ∃ τ : FloerTrivialization x₀ U W Y, τ.NormsContinuous ∧
        ∃ D : ∀ x : U, τ.Ws x →L[ℝ] τ.Ys x,
          (∀ x : U, IsFloerLinearizationOn (τ.srcModel x) (τ.tgtModel x) (D x)) ∧
          Continuous (fun x : U => τ.pull D x) ∧
          ∀ x : U, fredholmCondition (τ.pull D x)

/-- **Dependence on `(H, J, u)` only through the relative class** (statement): two data of the
parameter fibre (any support cutoffs `R`, `R'`) whose maps `u`, `u'` define the same class of
paths in the loop space from `q` to `p` (`floerRelativeClass`) have linearizations of the same
Fredholm index.  The orientation line `o_{p,q}` of (C.13.5) is thereby attached to the class. -/
def FloerLinearizationIndex : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R R' : ℕ)
    (a : FloerStage T p q k δ R) (b : FloerStage T p q k δ R'),
    floerRelativeClass a.map = floerRelativeClass b.map →
    ∀ (W Y V Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : W →L[ℝ] Y) (D' : V →L[ℝ] Z),
      IsFloerLinearization a.includeData.1 D → IsFloerLinearization b.includeData.1 D' →
        operatorIndex D = operatorIndex D'

/-- **The analysis of the linearization of the Floer equation** (Pardon C.13.2, (C.13.4),
(C.13.10)–(C.13.11); statement, to be proved).  Conjunction of the analysis of the ends and the
spectral gap, of the weighted maps and their topology, of the relative classes, of the covariant
derivative, of the section models, of the derivative (existence, Fredholmness, comparison of
models, bridge with EL04), of the thickened operators and of the two statements above.  It
contains no hypothesis. -/
def FloerLinearizationAnalysis : Prop :=
  FloerEndAnalysis ∧ FloerMapAnalysis ∧ FloerRelativeAnalysis ∧ FloerConnectionAnalysis ∧
  FloerSectionAnalysis ∧ FloerDerivativeAnalysis ∧ FloerThickeningAnalysis ∧
  FloerLinearizationContinuity ∧ FloerLinearizationIndex

/-! ### Formal consequences -/

namespace FloerLinearizationAnalysis

variable (h : FloerLinearizationAnalysis)

include h in
/-- Every datum has a Fredholm linearization on complete spaces. -/
theorem exists_linearization (x : FloerOperatorDatum) :
    ∃ (W Y : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (D : W →L[ℝ] Y),
      IsFloerLinearization x D ∧ fredholmCondition D := by
  obtain ⟨W, Y, i1, i2, i3, i4, D, hD⟩ := h.2.2.2.2.2.1.1 x
  exact ⟨W, Y, i1, i2, i3, i4, D, hD, h.2.2.2.2.2.1.2.2.1 x W Y D hD⟩

include h in
/-- Every linearization is a Fredholm operator. -/
theorem fredholm {x : FloerOperatorDatum} {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (hD : IsFloerLinearization x D) : fredholmCondition D :=
  h.2.2.2.2.2.1.2.2.1 x W Y D hD

include h in
/-- Two linearizations of the same datum are conjugate by Banach isomorphisms. -/
theorem conj {x : FloerOperatorDatum} {W Y V Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : W →L[ℝ] Y} {D' : V →L[ℝ] Z}
    (hD : IsFloerLinearization x D) (hD' : IsFloerLinearization x D') :
    ∃ (e : W ≃L[ℝ] V) (f : Y ≃L[ℝ] Z), ∀ w, f (D w) = D' (e w) := by
  obtain ⟨_, _, ms, mt, hms⟩ := hD
  obtain ⟨_, _, ns, nt, hns⟩ := hD'
  obtain ⟨e, f, _, _, hc⟩ := h.2.2.2.2.2.1.2.2.2.1 x W Y V Z ms mt ns nt D D' hms hns
  exact ⟨e, f, hc⟩

end FloerLinearizationAnalysis

end ImplicitAtlas.Full.EL
end
