import Mathlib
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev

/-! # The local section map and its linearization (Pardon (B.5.1)–(B.5.6), (C.5.1)–(C.5.8))

Pardon, arXiv:1309.2370v6, pp. 144–145 (GW theory), pp. 174–175 (Floer theory).

* The **local section map** `F_{α,y}` (B.5.1) and `F_{α,w,y}` (C.5.1): on a section `ξ` of
  `u_α^* TX` (GW) resp. `u_α^* TM` (Floer) and a perturbation coefficient `e ∈ E`,
  `F(ξ, e) = PT_{exp_{u_α} ξ → u_α}[∂̄(exp_{u_α} ξ) + λ(e₀ + e)(x₁(ξ), …, x_r(ξ), ·, (exp_{u_α} ξ)(·))]`
  where `x_i(ξ)` are the moving intersection points of (B.1.7) / (C.1.10) and `PT` is the
  `J`-linear parallel transport.  The exponential chart and the transport are the `ExpTransportData`
  of EL02.  The paper restricts the domain to the sections tangent to `D` (resp. to `D` and `H`) at
  the marked points; this restriction is `satisfiesTangentConditions` below and is a *restriction of
  the domain*, not a change of the formula.
* The **weighted extension** (B.5.1), (C.5.2): `F` extends to the weighted sections of norm `≤ c′`
  (AN03 `WeightedBanachRealization`) as a continuous map, "highly differentiable" in the GW theory
  (`k ≥ 6` is fixed throughout Appendix B) and of class `C^{k−2}` in the Floer theory.
* **Lemma B.5.1 (B.5.3), Lemma C.5.1 (C.5.4)–(C.5.8)**: the derivative `D_{α,y}` (B.5.2),
  (C.5.3) at the origin is the sum of the connection term, the torsion term, the Hamiltonian term,
  the intersection-point terms, the covariant perturbation term and the perturbation term.
-/

open MeasureTheory ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Full.AN

noncomputable section

section LocalSectionMap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [instance] WeightedBanachRealization.normedS WeightedBanachRealization.spaceS
  WeightedBanachRealization.completeS WeightedBanachRealization.normedT WeightedBanachRealization.spaceT
  WeightedBanachRealization.completeT WeightedBanachRealization.normedZ WeightedBanachRealization.spaceZ
  WeightedBanachRealization.completeZ

/-- The exponential chart `exp_{u_α} ξ` of a weighted section `ξ`, componentwise on the core charts
and on the pieces (Pardon (B.5.1), (C.5.1); `ExpTransportData.expChart` of EL02). -/
def expSection (E : ExpTransportData ι) {X : WeightedCurveData ι} (u ξ : WSrc X) : WSrc X :=
  (expChart E u.1 ξ.1, fun p q => E.exp (u.2 p q) (ξ.2 p q))

/-- The parallel transport `PT_{exp_{u_α} ξ → u_α}` applied to a `(0,1)`-form with values in the
tangent bundle: the value of the form in every direction is transported pointwise
(Pardon (B.5.1), (C.5.1); `ExpTransportData.pt` of EL02). -/
def ptSection (E : ExpTransportData ι) {X : WeightedCurveData ι} (u ξ : WSrc X) (η : WTgt X) :
    WTgt X :=
  (fun a y dv =>
      Matrix.mulVec (E.pt (E.exp (u.1 a y) (ξ.1 a y)) (u.1 a y)) (fun i => η.1 a y (dv.1, i)) dv.2,
    fun p q dv =>
      Matrix.mulVec (E.pt (E.exp (u.2 p q) (ξ.2 p q)) (u.2 p q)) (fun i => η.2 p q (dv.1, i)) dv.2)

/-- The **local section map** of Pardon (B.5.1) (GW theory: `u_α^* TX`, moving intersections with the
divisors `D_i`) and (C.5.1) (Floer theory: `u_α^* TM`, tangency conditions `D, H`): the data of
`F_{α,y}` (resp. `F_{α,w,y}`) in the exponential chart of the base map `u_α`.

* `dbar v` is the nonlinear `∂̄`-operator applied to the map `v`: `∂̄_y v` in the GW theory; in the
  Floer theory `d v + 2 d(proj_{S¹} A_y) ⊗ X_H(v)`, followed by the `(0,1)`-projection for `j_y` and
  `J(ℓ_{α,w}(A_y(·)))` (C.5.1).
* `pert e xs v` is the perturbation term `λ(e)(α, y, x₁, …, x_r, ·, v(·))` evaluated at the moving
  intersection points `xs` (B.1.7).
* `x (ξ, e)` are the moving intersection points `x_i(exp_{u_α} ξ)` of the perturbed map (B.1.7,
  C.1.10); in the paper `x_i = x_i(ξ)` depends on `ξ` only, the `e`-argument is inert. -/
structure LocalSectionMap (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The weighted curve data of the stratum (bubble ends, main ends, pieces). -/
  X : WeightedCurveData ι
  /-- Exponential map and parallel transport on the target. -/
  E : ExpTransportData ι
  /-- The Banach space `E` of perturbation coefficients. -/
  (P : Type)
  [normP : NormedAddCommGroup P]
  [spaceP : NormedSpace ℝ P]
  /-- The base map `u_α`. -/
  u : WSrc X
  /-- The base perturbation `e₀`. -/
  e₀ : P
  /-- The number `r` of moving intersection points `x₁, …, x_r`. -/
  r : ℕ
  /-- The moving intersection points `x_i(ξ)` (B.1.7, C.1.10). -/
  x : WSrc X × P → Fin r → PlaneCoord
  /-- The nonlinear `∂̄`-operator on maps. -/
  dbar : WSrc X → WTgt X
  /-- The perturbation term `λ(e)(α, y, x₁, …, x_r, ·, v(·))`. -/
  pert : P → (Fin r → PlaneCoord) → WSrc X → WTgt X

attribute [instance] LocalSectionMap.normP LocalSectionMap.spaceP

/-- **(B.5.1), (C.5.1)**: `F(ξ, e) = PT_{exp_{u_α} ξ → u_α}[∂̄(exp_{u_α} ξ) + λ(e₀ + e)(x(ξ), exp_{u_α} ξ)]`. -/
def LocalSectionMap.toFun (F : LocalSectionMap ι) (ξ : WSrc F.X × F.P) : WTgt F.X :=
  ptSection F.E F.u ξ.1
    (F.dbar (expSection F.E F.u ξ.1) +
      F.pert (F.e₀ + ξ.2) (F.x ξ) (expSection F.E F.u ξ.1))

/-- The tangency constraints of (B.5.1) and (C.5.1): *the subscript `D` indicates restriction to
sections which are tangent to `D` at `p_{n+1}, …, p_{n+ℓ}`* (GW), and *the subscript `D, H`
indicates restriction to sections which are tangent to `D` at `p₁, …, p_L` and tangent to `H` at
`p′₁, …, p′_{L′}`* (Floer).  At each marked point `q j` the section is tangent to the constraint
submanifold, i.e. its value lies in the tangent space `T j` (`trueTangentSpace` in the applications). -/
def satisfiesTangentConditions {X : WeightedCurveData ι} (s : WSrc X) {J : Type}
    (q : J → MarkedPoint X.S) (T : J → Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ j, SatisfiesTangentCondition X.S s.1 (q j) (T j)

/-- **(B.5.1), (C.5.2)**: the local section map extends to the weighted sections of norm `≤ c₀`
(`c₀` is the `c′` of (B.5.1), (C.5.2)): a map `Fw` on the Banach realization of the weighted source
(times `E`) with values in the weighted target which is continuous on the ball `{‖ξ‖ ≤ c₀}`, "highly
differentiable" there in the GW theory (B.5.1: of class `C^ℓ` for every `ℓ`, `k ≥ 6` being fixed) and
of class `C^ℓ`, `ℓ = k − 2`, in the Floer theory (C.5.2), and represents the local section map on
the weighted sections.  The paper states this on `W^{k,2,δ}(C_α, u_α^* TX)_D ⊕ E` resp.
`W^{k,2,δ,δ}(C_α, u_α^* TM)_{D,H} ⊕ E`; these are the restrictions of `Fw` to the closed subspaces of
sections satisfying `satisfiesTangentConditions` (the "small `α, w`" of (C.5.2) is part of the fixed
data `X`, `E`, `u`). -/
structure LocalSectionMap.WeightedExtension (F : LocalSectionMap ι) (k : ℕ) (δb δm c₀ : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (ℓ : ℕ∞) (Fw : R.Xs × F.P → R.Xt) : Prop where
  /-- On weighted sections `F(ξ, e)` is a weighted `(0,1)`-form and is represented by `Fw (x, e)`
  for every representative `x` of `ξ` of norm at most `c₀`. -/
  trace : ∀ ξ ∈ weightedSrcSections F.X k δb δm, ∀ e : F.P, ∀ x : R.Xs, R.relS x ξ → ‖x‖ ≤ c₀ →
    R.relT (Fw (x, e)) (F.toFun (ξ, e))
  /-- Continuity on the ball of radius `c₀`. -/
  continuousOn : ContinuousOn Fw {q : R.Xs × F.P | ‖q.1‖ ≤ c₀}
  /-- The map is of class `C^ℓ` on the ball. -/
  contDiffOn : ContDiffOn ℝ ℓ Fw {q : R.Xs × F.P | ‖q.1‖ ≤ c₀}

/-- The linear terms of **Lemma B.5.1 (B.5.3)** and **Lemma C.5.1 (C.5.4)–(C.5.8)**: continuous
linear operators from the weighted source (the Banach realization of the weighted sections, times
`E`) to the weighted target.  In the Floer theory the sum of the six terms is followed by the
`(0,1)`-projection `(·)^{0,1}_{j_y, J(ℓ_{α,w}(A_y(·)))}` (C.5.8), which commutes with `PT`; it is
part of each term. -/
structure LinearizationTerms (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) where
  /-- The connection term `(∇ξ)^{0,1}_y` of (B.5.3) (first summand) and (C.5.4) (first summand):
  the `(0,1)`-part of the covariant derivative of `ξ` for the connection fixed in C.4.1
  (`BundleConnection.covariantDeriv` of EL02).  It comes from differentiating
  `PT_{exp_{u_α} ξ → u_α}[∂̄_y exp_{u_α} ξ]` (B.5.4). -/
  connection : R.Xs × F.P →L[ℝ] R.Xt
  /-- The torsion term `T^∇(ξ, du_α)^{0,1}_y` of (B.5.3) (first line) and (C.5.4) (second summand),
  `T^∇(X, Y) = ∇_X Y − ∇_Y X − [X, Y]`; it comes from differentiating (B.5.4) as well. -/
  torsion : R.Xs × F.P →L[ℝ] R.Xt
  /-- The Hamiltonian term (C.5.5) `2 d(proj_{S¹} A_y) ⊗ ∇_{ℓ_{α,w}(A_y(·))ξ} X_H((ℓ_{α,w} × id_{S¹})(A_y(·)))`
  (absent in the GW theory, where it is zero). -/
  hamiltonian : R.Xs × F.P →L[ℝ] R.Xt
  /-- The intersection-point terms of (B.5.3) and (C.5.6): the derivatives of the perturbation term
  in the moving intersection points,
  `Σ_i (d/dx_i)[λ(e₀)](α, y, x₁, …, x_r, ·, u_α(·)) (−proj_{TC_α} ξ(x_i))`, where
  `d/dt x_i(exp_{u_α}(tξ)) = −proj_{TC_α} ξ(x_i)` by the splitting
  `T_{u_α(x_i)} X = T_{u_α(x_i)} D_i ⊕ T_{x_i} C_α` (p. 145); obtained by differentiating (B.5.5). -/
  intersection : R.Xs × F.P →L[ℝ] R.Xt
  /-- The covariant perturbation term of (B.5.3) and (C.5.7): the covariant derivative
  `∇_ξ[λ(e₀)]` of the perturbation term along the `X` (resp. `M`) factor; obtained by
  differentiating (B.5.5). -/
  covariant : R.Xs × F.P →L[ℝ] R.Xt
  /-- The perturbation term of (B.5.3) and (C.5.8): `λ(proj_E ξ)(α, y, x₁, …, x_r, ·, u_α(·))`;
  obtained by differentiating (B.5.6). -/
  perturbation : R.Xs × F.P →L[ℝ] R.Xt

/-- The linearized operator `D_{α,y}` (B.5.2), (C.5.3): the derivative of the weighted extension at
the origin, as a continuous linear operator. -/
def linearizedOperator (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt) : (R.Xs × F.P) →L[ℝ] R.Xt :=
  fderiv ℝ Fw 0

/-- **Lemma B.5.1 (B.5.3), Lemma C.5.1 (C.5.4)–(C.5.8)**: the weighted extension `Fw` is differentiable
at the origin and its derivative `D_{α,y}` is the sum of the six linear terms. -/
def HasLinearizationFormula (F : LocalSectionMap ι) (k : ℕ) (δb δm : ℝ)
    (R : WeightedBanachRealization F.X k δb δm) (Fw : R.Xs × F.P → R.Xt)
    (L : LinearizationTerms F k δb δm R) : Prop :=
  DifferentiableAt ℝ Fw 0 ∧ ∀ ξ, linearizedOperator F k δb δm R Fw ξ =
    L.connection ξ + L.torsion ξ + L.hamiltonian ξ + L.intersection ξ + L.covariant ξ +
      L.perturbation ξ

end LocalSectionMap

end
end ImplicitAtlas.Full.AN
