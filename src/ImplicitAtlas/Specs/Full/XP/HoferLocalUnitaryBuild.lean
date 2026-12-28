import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Specs.Full.EL.FloerLinearizationContinuitySplit

/-!
# Split specification for `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_BUILD`

Decomposes `FloerSmoothLoopToUnitary` into three flat, independent sub-goals:

1. `FloerLocalUnitaryTransportExists`: constructs a smooth, end-constant, local `J_r`-complex
   linear symplectic (`U(n)`-valued) parallel transport `FloerLocalUnitaryTransport P` on an
   open neighborhood of the diagonal in `ℝ × T.M × T.M`.
2. `FloerPiecewiseUnitaryTransportExists`: given a smooth end-fixed constant-`(H, J)` loop of
   maps `u` and a local unitary transport `U`, subdivides `[0, 1]` and composes `U.map`
   piecewise to obtain a global smooth, `1`-periodic, end-identity unitary fibre transport
   field `FloerPiecewiseUnitaryTransport m endCut u`.
3. `FloerUnitaryLoopFromPiecewiseField`: given a `FloerPiecewiseUnitaryTransport m endCut u`,
   builds the induced weighted Sobolev Banach isomorphisms `Φ_s, Ψ_s`, endpoint conjugations,
   and norm-continuous Fredholm operator path assembling `FloerUnitaryLoop m`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Full.EL

open ImplicitAtlas.Full.AN

/-- A local smooth, end-constant, `J_r`-complex linear, symplectic (`U(n)`-valued) parallel
transport along a fixed Floer cylinder path `P`, defined on an open neighborhood `dom` of the
diagonal in `ℝ × T.M × T.M`. -/
structure FloerLocalUnitaryTransport {T : FloerTarget} {p q : FloerEnd T}
    (P : FloerCylinderPath T p q) : Type 1 where
  dom : Set (ℝ × T.M × T.M)
  isOpen_dom : IsOpen dom
  diag_mem : ∀ r z, (r, z, z) ∈ dom
  map : ℝ → T.M → T.M → (T.E →L[ℝ] T.E)
  map_unit : ∀ r z₁ z₂, (r, z₁, z₂) ∈ dom → IsUnit (map r z₁ z₂)
  map_diag : ∀ r z, map r z z = ContinuousLinearMap.id ℝ T.E
  map_complex : ∀ r z₁ z₂, (r, z₁, z₂) ∈ dom → ∀ v : T.E,
    map r z₁ z₂ ((P.J r).endo z₁ v) = (P.J r).endo z₂ (map r z₁ z₂ v)
  map_symp : ∀ r z₁ z₂, (r, z₁, z₂) ∈ dom → ∀ v w : T.E,
    T.σ.omega z₂ (map r z₁ z₂ v) (map r z₁ z₂ w) = T.σ.omega z₁ v w
  end_const : ∃ R : ℝ, (∀ r, R ≤ r → map r = map R) ∧ ∀ r, r ≤ -R → map r = map (-R)
  smooth_in_charts : ∀ a b : T.M, ContDiffOn ℝ ∞
    (fun z : ℝ × T.E × T.E =>
      let m₁ := (extChartAt T.I a).symm z.2.1
      let m₂ := (extChartAt T.I b).symm z.2.2
      (T.toCoords b m₂).comp ((map z.1 m₁ m₂).comp (T.fromCoords a m₁)))
    {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
      (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ dom}

/-- A global unitary fibre transport field along a smooth end-fixed loop of cylinder maps `u`,
obtained by finitely subdividing `[0, 1]` and composing a local unitary transport `U` on each
subinterval `[pts i, pts (i + 1)]`. -/
structure FloerPiecewiseUnitaryTransport {T : FloerTarget} {p q : FloerEnd T}
    {k : ℕ} {δ : ℝ} (m : FloerModelledDatum T p q k δ)
    (endCut : ℝ) (u : unitInterval → FloerCylinderMap T p q) : Type 1 where
  U : FloerLocalUnitaryTransport m.stage.path
  N : ℕ
  hN : 0 < N
  pts : Fin (N + 1) → unitInterval
  pts_zero : pts 0 = 0
  pts_last : pts (Fin.last N) = 1
  pts_mono : Monotone pts
  σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)
  σ_zero : ∀ y : PlaneCoord, σ 0 y = ContinuousLinearEquiv.refl ℝ T.E
  σ_periodic : ∀ (s : unitInterval) (y : PlaneCoord), σ s (y + planeDir 0) = σ s y
  σ_end_id : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
    σ s y = ContinuousLinearEquiv.refl ℝ T.E
  σ_complex : ∀ (s : unitInterval) (y : PlaneCoord) (v : T.E),
    σ s y ((m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) v) =
      (m.stage.path.J (y 1)).endo (floerPoint (u s) y) (σ s y v)
  σ_symp : ∀ (s : unitInterval) (y : PlaneCoord) (v w : T.E),
    T.σ.omega (floerPoint (u s) y) (σ s y v) (σ s y w) =
      T.σ.omega (floerPoint m.stage.map y) v w
  σ_continuous : FloerFibreContinuous u σ
  σ_smooth_in_y : ∀ (s : unitInterval) (x₁ x₂ : T.M), ContDiffOn ℝ ∞
    (fun y : PlaneCoord =>
      floerFibreCoord x₁ x₂ (floerPoint m.stage.map y) (floerPoint (u s) y)
        (σ s y : T.E →L[ℝ] T.E))
    {y | floerPoint m.stage.map y ∈ (extChartAt T.I x₁).source ∧
      floerPoint (u s) y ∈ (extChartAt T.I x₂).source}
  inDom : ∀ (i : Fin N) (s : unitInterval),
    pts i.castSucc ≤ s → s ≤ pts i.succ →
    ∀ y : PlaneCoord, (y 1, floerPoint (u (pts i.castSucc)) y, floerPoint (u s) y) ∈ U.dom
  σ_step : ∀ (i : Fin N) (s : unitInterval),
    pts i.castSucc ≤ s → s ≤ pts i.succ →
    ∀ (y : PlaneCoord) (v : T.E),
      σ s y v = U.map (y 1) (floerPoint (u (pts i.castSucc)) y) (floerPoint (u s) y)
        (σ (pts i.castSucc) y v)

/-- Sub-goal 1: existence of a local smooth unitary parallel transport along any Floer cylinder
path `P`. -/
noncomputable def FloerLocalUnitaryTransportExists : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (P : FloerCylinderPath T p q),
    Nonempty (FloerLocalUnitaryTransport P)

/-- Sub-goal 2: existence of a piecewise-composed unitary fibre transport field along any
smooth end-fixed loop of cylinder maps `u`, given a local unitary transport `U`. -/
noncomputable def FloerPiecewiseUnitaryTransportExists : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ),
    FloerMapSmoothEndConstant m.stage.map →
    ∀ (endCut : ℝ) (u : unitInterval → FloerCylinderMap T p q),
      FloerSmoothEndFixedMapLoop m endCut u →
      FloerLocalUnitaryTransport m.stage.path →
      Nonempty (FloerPiecewiseUnitaryTransport m endCut u)

/-- Sub-goal 3: assembling a `FloerUnitaryLoop m` from a `FloerPiecewiseUnitaryTransport`. -/
noncomputable def FloerUnitaryLoopFromPiecewiseField : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ),
    FloerMapSmoothEndConstant m.stage.map →
    ∀ (endCut : ℝ) (u : unitInterval → FloerCylinderMap T p q),
      FloerSmoothEndFixedMapLoop m endCut u →
      FloerPiecewiseUnitaryTransport m endCut u →
      ∃ L : FloerUnitaryLoop m,
        ∀ s : unitInterval,
          (L.family.stage s).path = m.stage.path ∧ (L.family.stage s).map = u s

end ImplicitAtlas.Full.EL
end
