import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-!
# Split specification for `FloerTransportPathIndependent` ([FH93, Theorem 2])

Decomposes `FloerTransportPathIndependent` (Pardon arXiv:1309.2370v6 §C.13.2, pp. 192–193;
[FH93, Theorem 2] and the remark after it) into three independent sub-goals:
1. `FloerLoopReducesToUnitary`: every self-transport loop `t : FloerTransport m m` is conjugate
   in orientation to a fixed-weight, end-fixed smooth unitary loop `L : FloerUnitaryLoop m₀`
   based at a smooth end-constant datum `m₀`.
2. `FloerUnitaryLoopCompact`: along any `L : FloerUnitaryLoop m`, the operator difference
   `(L.path s).val - (L.path 0).val` is compact for every `s ∈ [0, 1]`.
3. `FloerUnitaryGaugeTrivial`: for any end-fixed unitary gauge transformation
   `G : FloerEndFixedUnitaryGauge m`, the straight-line compact perturbation comparison
   `compactComparison` agrees with the conjugation orientation comparison (trivial monodromy).
-/

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Full.EL

open ImplicitAtlas.Full.AN

/-- A Floer cylinder map is smooth on the lifted cylinder and coincides with the asymptotic
orbits outside a bounded axial strip `|s| ≤ S`. -/
def FloerMapSmoothEndConstant {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) : Prop :=
  (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (u.outward true)) ∧
  ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
    u.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)

/-- Smoothness of a fibrewise linear automorphism field along `m.stage.map`, measured in local
charts of the target manifold. -/
def FloerGaugeSmooth {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (g : PlaneCoord → (T.E ≃L[ℝ] T.E)) : Prop :=
  ∀ x₀ : T.M, ContDiffOn ℝ ∞
    (fun y : PlaneCoord =>
      floerFibreCoord x₀ x₀ (floerPoint m.stage.map y) (floerPoint m.stage.map y)
        (g y : T.E →L[ℝ] T.E))
    {y | floerPoint m.stage.map y ∈ (extChartAt T.I x₀).source}

/-- A fixed-weight, end-fixed smooth unitary loop of Floer data based at a smooth end-constant
datum `m`: the source and target fibre transports coincide, are smooth in `y`, `1`-periodic in
time, `J`-complex linear, symplectic (`U(n)`-valued), and equal to the identity outside a
bounded strip `|s| ≤ endCut` where `H`, `J`, and `u` are held fixed. -/
structure FloerUnitaryLoop {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) : Type 1 where
  smooth_map : FloerMapSmoothEndConstant m.stage.map
  gaugeW : m.W ≃L[ℝ] m.W
  gaugeY : m.Y ≃L[ℝ] m.Y
  conj0 : Conjugation m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y)
  conj1 : Conjugation m.op gaugeW gaugeY
  path : Path
    (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y),
      conj0.fredholm⟩ : FamilyDet.Locus m.W m.Y)
    (⟨conjugated m.op gaugeW gaugeY, conj1.fredholm⟩ : FamilyDet.Locus m.W m.Y)
  family : FloerDataFamily m m m.W m.Y
    (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y)
    gaugeW gaugeY (fun s => (path s).val)
  weight_const : ∀ s : unitInterval, family.weight s = δ
  endCut : ℝ
  map_smooth : ∀ s : unitInterval, FloerMapSmoothEndConstant (family.stage s).map
  end_fixed : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
    (family.stage s).path.H (y 1) = m.stage.path.H (y 1) ∧
    (family.stage s).path.J (y 1) = m.stage.path.J (y 1) ∧
    floerPoint (family.stage s).map y = floerPoint m.stage.map y
  transport_eq : ∀ (s : unitInterval) (y : PlaneCoord),
    family.tgtTransport s y = family.srcTransport s y
  transport_periodic : ∀ (s : unitInterval) (y : PlaneCoord),
    family.srcTransport s (y + planeDir 0) = family.srcTransport s y
  transport_smooth_in_y : ∀ (s : unitInterval) (x₁ x₂ : T.M), ContDiffOn ℝ ∞
    (fun y : PlaneCoord =>
      floerFibreCoord x₁ x₂ (floerPoint m.stage.map y) (floerPoint (family.stage s).map y)
        (family.srcTransport s y : T.E →L[ℝ] T.E))
    {y | floerPoint m.stage.map y ∈ (extChartAt T.I x₁).source ∧
      floerPoint (family.stage s).map y ∈ (extChartAt T.I x₂).source}
  transport_complex : ∀ (s : unitInterval) (y : PlaneCoord) (v : T.E),
    family.srcTransport s y ((m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) v) =
      ((family.stage s).path.J (y 1)).endo (floerPoint (family.stage s).map y)
        (family.srcTransport s y v)
  transport_symp : ∀ (s : unitInterval) (y : PlaneCoord) (v w : T.E),
    T.σ.omega (floerPoint (family.stage s).map y)
        (family.srcTransport s y v) (family.srcTransport s y w) =
      T.σ.omega (floerPoint m.stage.map y) v w
  transport_end_id : ∀ (s : unitInterval) (y : PlaneCoord), endCut ≤ |y 1| →
    family.srcTransport s y = ContinuousLinearEquiv.refl ℝ T.E

/-- View a `FloerUnitaryLoop m` as a self-transport `FloerTransport m m`. -/
def FloerUnitaryLoop.toTransport {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (L : FloerUnitaryLoop m) : FloerTransport m m where
  W := m.W
  Y := m.Y
  entry := ContinuousLinearEquiv.refl ℝ m.W
  exit := ContinuousLinearEquiv.refl ℝ m.Y
  entry' := L.gaugeW
  exit' := L.gaugeY
  conj := L.conj0
  conj' := L.conj1
  path := L.path
  geometric := ⟨L.family⟩

/-- An end-fixed smooth unitary gauge transformation on a smooth end-constant datum `m`:
the Banach automorphisms `e, f` correspond on representatives to multiplication by a smooth,
`1`-periodic, `J`-complex linear, symplectic (`U(n)`-valued) gauge field `g` equal to the
identity outside `|s| ≤ endCut`. -/
structure FloerEndFixedUnitaryGauge {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) : Type 1 where
  smooth_map : FloerMapSmoothEndConstant m.stage.map
  e : m.W ≃L[ℝ] m.W
  f : m.Y ≃L[ℝ] m.Y
  g : PlaneCoord → (T.E ≃L[ℝ] T.E)
  g_periodic : ∀ y : PlaneCoord, g (y + planeDir 0) = g y
  g_smooth : FloerGaugeSmooth m g
  g_complex : ∀ (y : PlaneCoord) (v : T.E),
    g y ((m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) v) =
      (m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) (g y v)
  g_symp : ∀ (y : PlaneCoord) (v w : T.E),
    T.σ.omega (floerPoint m.stage.map y) (g y v) (g y w) =
      T.σ.omega (floerPoint m.stage.map y) v w
  endCut : ℝ
  g_end : ∀ y : PlaneCoord, endCut ≤ |y 1| → g y = ContinuousLinearEquiv.refl ℝ T.E
  src_rep : ∀ (w : m.W) (ξ : PlaneCoord → T.E),
    m.src.rel (e w) ξ → m.src.rel w (fun y => g y (ξ y))
  tgt_rep : ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    m.tgt.rel (f w) η → m.tgt.rel w (fun y => (g y : T.E →L[ℝ] T.E).comp (η y))

/-- Sub-goal 1: every self-transport loop reduces by conjugation to a fixed-weight, end-fixed
smooth unitary loop on a smooth end-constant datum. -/
def FloerLoopReducesToUnitary (h : FamilyDet.PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ) (t : FloerTransport m m),
    ∃ (δ₀ : ℝ) (m₀ : FloerModelledDatum T p q k δ₀) (L : FloerUnitaryLoop m₀)
      (e : m.orientation ≃ₗ[ℤ] m₀.orientation),
      t.orientation h = e.trans ((L.toTransport.orientation h).trans e.symm)

/-- Sub-goal 2: along any fixed-weight, end-fixed smooth unitary loop, the operator difference
from the basepoint is compact at every parameter `s ∈ [0, 1]`. -/
def FloerUnitaryLoopCompact : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ) (L : FloerUnitaryLoop m) (s : unitInterval),
    IsCompactOperator (fun w => ((L.path s).val - (L.path 0).val) w)

/-- Sub-goal 3: for any end-fixed smooth unitary gauge transformation on a smooth end-constant
datum, the straight-line compact perturbation comparison agrees with the conjugation orientation
comparison (sign `+1`). -/
def FloerUnitaryGaugeTrivial (h : FamilyDet.PathLifting) (gComp : FamilyDet.CompactAnalysis) :
    Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ) (G : FloerEndFixedUnitaryGauge m)
    (c₀ : Conjugation m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y))
    (c₁ : Conjugation m.op G.e G.f)
    (hk : IsCompactOperator
      (fun w => ((⟨conjugated m.op G.e G.f, c₁.fredholm⟩ : FamilyDet.Locus m.W m.Y).val -
        (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
          (ContinuousLinearEquiv.refl ℝ m.Y), c₀.fredholm⟩ : FamilyDet.Locus m.W m.Y).val) w)),
    (c₀.orientation m.op (ContinuousLinearEquiv.refl ℝ m.W)
      (ContinuousLinearEquiv.refl ℝ m.Y) m.fredholm).trans
      ((FamilyDet.compactComparison h gComp
        ⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W)
          (ContinuousLinearEquiv.refl ℝ m.Y), c₀.fredholm⟩
        ⟨conjugated m.op G.e G.f, c₁.fredholm⟩ hk).trans
        (c₁.orientation m.op G.e G.f m.fredholm).symm) =
      LinearEquiv.refl ℤ m.orientation

end ImplicitAtlas.Full.EL
end
