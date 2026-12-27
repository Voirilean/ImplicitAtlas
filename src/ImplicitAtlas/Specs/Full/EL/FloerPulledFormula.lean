import ImplicitAtlas.Specs.Full.EL.FloerOperatorDifference

/-!
# Local coefficient formula for the pulled-back linearizations (C.13.2)

The value, in a chart of the reference map `u₀`, of the pulled-back linearization is an explicit
first order expression in the reference section, with coefficients built from the data of the
point `x` (paths, connection, map) through the transport. The formula and the estimate of its
variation in `x` are stated here; the proofs are separate tasks.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN
open scoped Manifold ContDiff ENNReal
namespace ImplicitAtlas.Full.EL

/-- The transport in the chart at `a`: from the chart coordinate `c₀` to the coordinate `c`. -/
def floerChartTransport {T : FloerTarget} (R : FloerRealTransport T) (a : T.M) (c₀ c : T.E) :
    T.E →L[ℝ] T.E :=
  (T.toCoords a ((extChartAt T.I a).symm c)).comp
    ((R.map ((extChartAt T.I a).symm c₀) ((extChartAt T.I a).symm c)).comp
      (T.fromCoords a ((extChartAt T.I a).symm c₀)))

/-- The almost complex structure in the chart at `a`, at the coordinate `c`. -/
def floerChartJ {T : FloerTarget} (J : AlmostComplexStructure T.I T.M) (a : T.M) (c : T.E) :
    T.E →L[ℝ] T.E :=
  (T.toCoords a ((extChartAt T.I a).symm c)).comp
    ((J.endo ((extChartAt T.I a).symm c) : T.E →L[ℝ] T.E).comp
      (T.fromCoords a ((extChartAt T.I a).symm c)))

/-- The complex linear part of the transport in the chart. -/
def floerChartComplexTransport {T : FloerTarget} (R : FloerRealTransport T) (a : T.M)
    (J₀ J₁ : T.E →L[ℝ] T.E) (c₀ c : T.E) : T.E →L[ℝ] T.E :=
  (1 / 2 : ℝ) • (floerChartTransport R a c₀ c - J₁.comp ((floerChartTransport R a c₀ c).comp J₀))

/-- Two columns, written in a frame, as a linear map of the `(t, s)` plane. -/
def floerCols {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) (U : Fin 2 → Fin n → ℝ) : (ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e.symm (U 0)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e.symm (U 1))

/-- **The pulled-back value in the chart at `a`.** `z = (t, s)`; `c₀`, `c` are the coordinates of
`u₀` and `u`; `U₀`, `U` their first derivatives; `χ`, `dχ` the coordinates of the reference
section and its derivatives. It is linear in `(χ, dχ)`. -/
def floerPulledValue {F : FloerCylinderInput} (C : FloerConnectionData F)
    (R : FloerRealTransport F.target) (J₀ : ℝ → AlmostComplexStructure F.target.I F.target.M)
    (a : F.target.M) (z : ℝ × ℝ) (c₀ c : F.target.E)
    (U₀ U : (ℝ × ℝ) →L[ℝ] F.target.E) (χ : F.target.E) (dχ : (ℝ × ℝ) →L[ℝ] F.target.E)
    (v : ℝ × ℝ) : F.target.E :=
  let A := floerChartTransport R a c₀ c
  let DA := fderiv ℝ (fun w : F.target.E × F.target.E => floerChartTransport R a w.1 w.2) (c₀, c)
  ContinuousLinearMap.inverse
    (floerChartComplexTransport R a (floerChartJ (J₀ z.2) a c₀) (F.complexAt z.2 a c) c₀ c)
    (cylinderProject (F.complexAt z.2 a c)
      (floerPrincipalTensor C .trajectory a z c (A χ) U
        (A.comp dχ + (DA.comp (U₀.prod U)).flip χ)) v)

/-- **The local formula** (to be proved): if `η₀` is the pulled-back value of the linearization,
i.e. the transported pair solves the weak equation along `u`, then in the chart at `a` its value is
`floerPulledValue` of the coordinates and weak derivatives of `u₀`, `u` and of the reference
section. -/
def FloerTransportedJetFormula : Prop :=
  ∀ (F : FloerCylinderInput) (C : FloerConnectionData F) (R : FloerRealTransport F.target)
    (P₀ : FloerCylinderPath F.target F.p F.q) (u₀ : FloerCylinderMap F.target F.p F.q)
    (τ τ' : PlaneCoord → (F.target.E ≃L[ℝ] F.target.E)),
    (∀ y v, τ y v = R.map (u₀.outward true y) (F.map.outward true y) v) →
    (∀ y v, τ' y v = R.complexMap (P₀.J (y 1)) (F.path.J (y 1)) (u₀.outward true y)
      (F.map.outward true y) v) →
    (∀ y, (u₀.outward true y, F.map.outward true y) ∈ R.diagNbhd) →
    ∀ (a : F.target.M) (V : Set PlaneCoord), IsOpen V → IsCompact (closure V) →
      u₀.inPatch a V → F.map.inPatch a V →
    ∀ (ξ₀ : PlaneCoord → F.target.E) (η₀ : PlaneCoord → (PlaneCoord →L[ℝ] F.target.E))
      (n : ℕ) (e : F.target.E ≃L[ℝ] (Fin n → ℝ))
      (χ : PlaneCoord → Fin n → ℝ),
      (∀ y, χ y = e (F.target.toCoords a (u₀.outward true y) (ξ₀ y))) →
    ∀ (U₀ U dχ : Fin 2 → PlaneCoord → Fin n → ℝ),
      IsChartSobolevVec V F.k 2 (fun y => e (extChartAt F.target.I a (u₀.outward true y))) →
      IsChartSobolevVec V F.k 2 (fun y => e (extChartAt F.target.I a (F.map.outward true y))) →
      IsChartSobolevVec V F.k 2 χ →
      (∀ i, chartWeakDerivVec V (planeDir i)
        (fun y => e (extChartAt F.target.I a (u₀.outward true y))) (U₀ i)) →
      (∀ i, chartWeakDerivVec V (planeDir i)
        (fun y => e (extChartAt F.target.I a (F.map.outward true y))) (U i)) →
      (∀ i, chartWeakDerivVec V (planeDir i) χ (dχ i)) →
      FloerWeakEquation C .trajectory (fun y => τ y (ξ₀ y))
        (fun y => (τ' y : F.target.E →L[ℝ] F.target.E).comp (η₀ y)) →
      ∀ d : Fin 2, ∀ᵐ y ∂(volume.restrict V),
        F.target.toCoords a (u₀.outward true y) (η₀ y (planeDir d)) =
          floerPulledValue C R P₀.J a (floerTS y)
            (extChartAt F.target.I a (u₀.outward true y))
            (extChartAt F.target.I a (F.map.outward true y))
            (floerCols e fun i => U₀ i y) (floerCols e fun i => U i y)
            (e.symm (χ y)) (floerCols e fun i => dχ i y) (floerTS (planeDir d))

/-- The coordinates of the pulled-back value of the datum `(P, u)` along `u₀`, on the chart at `a`,
computed from given representatives of the jets. -/
def floerPulledCoords {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P : FloerCylinderPath T p q} {u : FloerCylinderMap T p q} {hP : P.admissible k δ}
    (C : FloerConnectionData ⟨T, p, q, P, u, k, δ, hP⟩) (R : FloerRealTransport T)
    (P₀ : FloerCylinderPath T p q) (u₀ : FloerCylinderMap T p q) (a : T.M) {n : ℕ}
    (e : T.E ≃L[ℝ] (Fin n → ℝ)) (U₀ U : Fin 2 → PlaneCoord → Fin n → ℝ)
    (χ : PlaneCoord → Fin n → ℝ) (dχ : Fin 2 → PlaneCoord → Fin n → ℝ) (d : Fin 2)
    (y : PlaneCoord) : Fin n → ℝ :=
  e (floerPulledValue C R P₀.J a (floerTS y)
    (extChartAt T.I a (u₀.outward true y)) (extChartAt T.I a (u.outward true y))
    (floerCols e fun i => U₀ i y) (floerCols e fun i => U i y)
    (e.symm (χ y)) (floerCols e fun i => dχ i y) (floerTS (planeDir d)))

/-- **The variation of the coefficients** (to be proved): near `(P₁, u₁)`, tested by finitely
many basic neighbourhoods, the pulled-back values differ by at most `ε` times the `W^{k,2}` norm
of the reference section on a slightly larger region, in `W^{k-1,2}`. -/
def FloerPulledDifferenceEstimate : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : FloerRealTransport T)
    (P₀ P₁ : FloerCylinderPath T p q) (hP₁ : P₁.admissible k δ)
    (u₀ u₁ : FloerCylinderMap T p q), u₀.weighted k δ → u₁.weighted k δ →
    (∀ y, (u₀.outward true y, u₁.outward true y) ∈ R.diagNbhd) →
    (∀ y, Function.Bijective (R.complexMap (P₀.J (y 1)) (P₁.J (y 1)) (u₀.outward true y)
      (u₁.outward true y))) →
    ∀ (a : T.M) (V V' : Set PlaneCoord), IsOpen V → IsOpen V' → IsChartRelCompact V V' →
      IsCompact (closure V') → u₀.inPatch a V' → u₁.inPatch a V' →
    ∀ (n : ℕ) (e : T.E ≃L[ℝ] (Fin n → ℝ)) (ε : ℝ), 0 < ε →
    ∃ S : Finset (Set (FloerPair T p q)),
      (∀ s ∈ S, FloerBasic k δ (fun _ => Set.univ) 0 s ∧ (P₁, u₁) ∈ s) ∧
      ∀ (P : FloerCylinderPath T p q) (hP : P.admissible k δ) (u : FloerCylinderMap T p q),
        u.weighted k δ → (∀ s ∈ S, (P, u) ∈ s) → u.inPatch a V' →
        (∀ y, (u₀.outward true y, u.outward true y) ∈ R.diagNbhd) →
        ∀ (C : FloerConnectionData ⟨T, p, q, P, u, k, δ, hP⟩)
          (C₁ : FloerConnectionData ⟨T, p, q, P₁, u₁, k, δ, hP₁⟩)
          (χ : PlaneCoord → Fin n → ℝ) (U₀ U U₁ dχ : Fin 2 → PlaneCoord → Fin n → ℝ),
          IsChartSobolevVec V' k 2 χ →
          (∀ i, chartWeakDerivVec V' (planeDir i)
            (fun y => e (extChartAt T.I a (u₀.outward true y))) (U₀ i)) →
          (∀ i, chartWeakDerivVec V' (planeDir i)
            (fun y => e (extChartAt T.I a (u.outward true y))) (U i)) →
          (∀ i, chartWeakDerivVec V' (planeDir i)
            (fun y => e (extChartAt T.I a (u₁.outward true y))) (U₁ i)) →
          (∀ i, chartWeakDerivVec V' (planeDir i) χ (dχ i)) →
          ∀ d : Fin 2,
            IsChartSobolevVec V (k - 1) 2 (fun y =>
              floerPulledCoords C R P₀ u₀ a e U₀ U χ dχ d y -
                floerPulledCoords C₁ R P₀ u₀ a e U₀ U₁ χ dχ d y) ∧
            chartSobolevNormVec V (k - 1) 2 (fun y =>
              floerPulledCoords C R P₀ u₀ a e U₀ U χ dχ d y -
                floerPulledCoords C₁ R P₀ u₀ a e U₀ U₁ χ dχ d y) ≤
              ε * chartSobolevNormVec V' k 2 χ

end ImplicitAtlas.Full.EL
end
