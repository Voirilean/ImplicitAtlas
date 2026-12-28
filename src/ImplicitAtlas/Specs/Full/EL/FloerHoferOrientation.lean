import ImplicitAtlas.Specs.Full.EL.FloerHomotopy
import ImplicitAtlas.Specs.Full.EL.FloerLinearization
import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Specs.Full.EL.IntegralOrientation

/-!
# Floer–Hofer kernel gluing and coherent orientations (Pardon C.13.2, (C.13.5), (C.13.21)–(C.13.24))

Pardon arXiv:1309.2370v6, pp. 192–194 and 197–199; the construction is [FH93, Theorem 10,
Prop. 9].  Everything below is a *statement*: `FloerHoferAnalysis` is the transparent
conjunction of all propositions to be proved.  Quantifiers range over the concrete objects
of the project (Floer stages, modelled linearized operators, determinant lines).
-/

open scoped TensorProduct Manifold

noncomputable section
namespace ImplicitAtlas.Full.EL

open FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)

/-! ### The pregluing projection -/

section Pregluing
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pregluing `g` of two kernel elements followed by the projection `p` onto the kernel of
the glued operator (Pardon p.193: "kernel pregluing map ... projection onto the kernel"). -/
def projectPregluing {K V : Type} [AddCommGroup K] [Module ℝ K] [AddCommGroup V] [Module ℝ V]
    (g : V →ₗ[ℝ] W) (p : W →ₗ[ℝ] K) (x : V) : K := p (g x)

end Pregluing

/-! ### Linearized data with models -/

section Modelled
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- A linearized Floer operator of Pardon (C.13.4) together with its model spaces: the
concrete object carrying the orientation line `o_{p,q}` of (C.13.2), p.192–193.  Positive
end `p`, negative end `q`; `W`, `Y` complete (so the determinant lines of `FredholmLine`
apply).  The Fredholm condition is a field because it is a theorem of EL05G, not of this
card. -/
structure FloerModelledDatum (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) where
  R : ℕ
  stage : FloerStage T p q k δ R
  W : Type
  Y : Type
  [instW : NormedAddCommGroup W]
  [instSW : NormedSpace ℝ W]
  [instY : NormedAddCommGroup Y]
  [instSY : NormedSpace ℝ Y]
  completeW : CompleteSpace W
  completeY : CompleteSpace Y
  op : W →L[ℝ] Y
  src : FloerSourceModel stage.includeData.1 W
  tgt : FloerTargetModel stage.includeData.1 Y
  models : IsFloerLinearizationOn src tgt op
  fredholm : fredholmCondition op

attribute [instance] FloerModelledDatum.instW FloerModelledDatum.instSW FloerModelledDatum.instY
  FloerModelledDatum.instSY FloerModelledDatum.completeW FloerModelledDatum.completeY

/-- The orientation line `o_{p,q}` carried by a datum. -/
abbrev FloerModelledDatum.orientation (m : FloerModelledDatum T p q k δ) := fredholmOrientation m.op

theorem FloerModelledDatum.linearization (m : FloerModelledDatum T p q k δ) :
    IsFloerLinearization m.stage.includeData.1 m.op :=
  m.models.isFloerLinearization

end Modelled

/-! ### Conjugation of determinant lines -/

section Conjugation
variable {W₁ Y₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁]
  [NormedSpace ℝ Y₁]
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `f ∘ D ∘ e⁻¹`. -/
def conjugated (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) : W →L[ℝ] Y :=
  f.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap)

/-- The canonical comparison of determinant lines under conjugation: the kernel and cokernel
pushes are fixed on elements. -/
structure Conjugation (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) where
  ker : operatorKernel D ≃ₗ[ℝ] operatorKernel (conjugated D e f)
  ker_apply : ∀ a, (ker a).val = e a.val
  coker : operatorCokernel D ≃ₗ[ℝ] operatorCokernel (conjugated D e f)
  coker_apply : ∀ y, coker ((LinearMap.range D.toLinearMap).mkQ y) =
    (LinearMap.range (conjugated D e f).toLinearMap).mkQ (f y)
  fredholm : fredholmCondition (conjugated D e f)

/-- Orientation transport along a conjugation (`DetFrame.transport` on determinant lines). -/
def Conjugation.orientation (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    (c : Conjugation D e f) (hD : fredholmCondition D) :
    fredholmOrientation D ≃ₗ[ℤ] fredholmOrientation (conjugated D e f) :=
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  orientationTransport (DetFrame.transport (Module.finBasis ℝ (operatorKernel D))
    (Module.finBasis ℝ (operatorCokernel D)) c.ker c.coker)

/-- Frame independence of the conjugation comparison. -/
def FloerConjugationFrameIndependent : Prop :=
  ∀ {W₁ Y₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁]
    [NormedSpace ℝ Y₁] {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (c : Conjugation D e f)
    (hD : fredholmCondition D) (a : DetFrame.Frame (operatorKernel D))
    (b : DetFrame.Frame (operatorCokernel D)),
    c.orientation D e f hD = orientationTransport (DetFrame.transport a b c.ker c.coker)

end Conjugation

/-! ### Actual path transport between data and the common line `o_{p,q}` -/

/-- The point of a cylinder map at the plane coordinates `(t, s)`. -/
def floerPoint {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (y : PlaneCoord) : T.M :=
  u.u ((y 0 : FloerTime), y 1)

/-- A linear map `E → E`, read as a map from the fibre at `a` to the fibre at `b`, in the
coordinates of the charts centred at `x₁` and `x₂`. -/
def floerFibreCoord {T : FloerTarget} (x₁ x₂ a b : T.M) (σ : T.E →L[ℝ] T.E) : T.E →L[ℝ] T.E :=
  let da : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₁).symm (extChartAt T.I x₁ a)
  let db : T.E →L[ℝ] T.E := mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₂) b
  db.comp (σ.comp da)

/-- A field of linear isomorphisms `σ_t(y) : T_{u₀(y)}M ≃ T_{u_t(y)}M` is continuous jointly in
`(t, y)`, in the coordinates of charts of the target. -/
def FloerFibreContinuous {T : FloerTarget} {p q : FloerEnd T}
    (u : unitInterval → FloerCylinderMap T p q)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)) : Prop :=
  ∀ x₁ x₂ : T.M, ContinuousOn
    (fun z : unitInterval × PlaneCoord => floerFibreCoord x₁ x₂ (floerPoint (u 0) z.2)
      (floerPoint (u z.1) z.2) (σ z.1 z.2 : T.E →L[ℝ] T.E))
    {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₁).source ∧
      floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₂).source}

section Transport
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- **The data of a transport** ([FH93], Theorem 10 and the remark after Theorem 2; Pardon p.193):
a family of Floer data `(H_t, J_t, u_t)` with the same target, ends and order and a continuously
varying weight, joining the data of `m` and `m'`, continuous for the tests of
`FloerOperatorTopology`; the models and the linearized operators along it; fields of linear
isomorphisms of the fibres `E_{u₀} → E_{u_t}` (source and target), continuous in `(t, y)`; and
identifications `Φ_t`, `Ψ_t` of the fixed spaces `W`, `Y` with the spaces of the data, induced by
these fields on representatives.  At the two ends they identify the models of `m`, `m'` with
`W`, `Y` through `entry`, `exit`, `entry'`, `exit'` without changing representatives, and the path
of operators `P` is `Ψ_t⁻¹ D_t Φ_t`. -/
structure FloerDataFamily (m m' : FloerModelledDatum T p q k δ) (W Y : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (entry : m.W ≃L[ℝ] W) (exit : m.Y ≃L[ℝ] Y) (entry' : m'.W ≃L[ℝ] W) (exit' : m'.Y ≃L[ℝ] Y)
    (P : unitInterval → (W →L[ℝ] Y)) : Type 1 where
  weight : unitInterval → ℝ
  continuous_weight : Continuous weight
  weight_zero : weight 0 = δ
  weight_one : weight 1 = δ
  R : ℕ
  stage : ∀ t, FloerStage T p q k (weight t) R
  path_zero : (stage 0).path = m.stage.path
  map_zero : (stage 0).map = m.stage.map
  path_one : (stage 1).path = m'.stage.path
  map_one : (stage 1).map = m'.stage.map
  minWeight : ℝ
  minWeight_pos : 0 < minWeight
  minWeight_le : ∀ t, minWeight ≤ weight t
  continuous_data : @Continuous unitInterval (FloerPair T p q) _
    (TopologicalSpace.generateFrom
      {s | FloerBasic (T := T) (p := p) (q := q) k minWeight (fun _ => Set.univ) 0 s})
    (fun t => (stage t).view)
  Ws : unitInterval → Type
  [normedWs : ∀ t, NormedAddCommGroup (Ws t)]
  [spaceWs : ∀ t, NormedSpace ℝ (Ws t)]
  Ys : unitInterval → Type
  [normedYs : ∀ t, NormedAddCommGroup (Ys t)]
  [spaceYs : ∀ t, NormedSpace ℝ (Ys t)]
  src : ∀ t, FloerSourceModel (stage t).includeData.1 (Ws t)
  tgt : ∀ t, FloerTargetModel (stage t).includeData.1 (Ys t)
  op : ∀ t, Ws t →L[ℝ] Ys t
  models : ∀ t, IsFloerLinearizationOn (src t) (tgt t) (op t)
  Φ : ∀ t, W ≃L[ℝ] Ws t
  Ψ : ∀ t, Y ≃L[ℝ] Ys t
  srcTransport : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)
  tgtTransport : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)
  srcTransport_zero : ∀ y, srcTransport 0 y = ContinuousLinearEquiv.refl ℝ T.E
  tgtTransport_zero : ∀ y, tgtTransport 0 y = ContinuousLinearEquiv.refl ℝ T.E
  continuous_srcTransport : FloerFibreContinuous (fun t => (stage t).map) srcTransport
  continuous_tgtTransport : FloerFibreContinuous (fun t => (stage t).map) tgtTransport
  src_rep : ∀ t (w : W) (ξ : PlaneCoord → T.E), (src 0).rel (Φ 0 w) ξ →
    (src t).rel (Φ t w) (fun y => srcTransport t y (ξ y))
  tgt_rep : ∀ t (w : Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), (tgt 0).rel (Ψ 0 w) η →
    (tgt t).rel (Ψ t w) (fun y => (tgtTransport t y : T.E →L[ℝ] T.E).comp (η y))
  entry_rep : ∀ (w : m.W) (ξ : PlaneCoord → T.E), m.src.rel w ξ → (src 0).rel (Φ 0 (entry w)) ξ
  exit_rep : ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel w η →
    (tgt 0).rel (Ψ 0 (exit w)) η
  entry_rep' : ∀ (w : m'.W) (ξ : PlaneCoord → T.E), m'.src.rel w ξ → (src 1).rel (Φ 1 (entry' w)) ξ
  exit_rep' : ∀ (w : m'.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m'.tgt.rel w η →
    (tgt 1).rel (Ψ 1 (exit' w)) η
  path_eq : ∀ t, P t = conjugated (op t) (Φ t).symm (Ψ t).symm

/-- An actual path of Fredholm operators joining two data of the same ends through a common
complete model, induced by a family of Floer data (`FloerDataFamily`): this is what "carries" an
isomorphism of orientation lines. -/
structure FloerTransport (m m' : FloerModelledDatum T p q k δ) where
  W : Type
  Y : Type
  [instW : NormedAddCommGroup W]
  [instSW : NormedSpace ℝ W]
  [instY : NormedAddCommGroup Y]
  [instSY : NormedSpace ℝ Y]
  [completeW : CompleteSpace W]
  [completeY : CompleteSpace Y]
  entry : m.W ≃L[ℝ] W
  exit : m.Y ≃L[ℝ] Y
  entry' : m'.W ≃L[ℝ] W
  exit' : m'.Y ≃L[ℝ] Y
  conj : Conjugation m.op entry exit
  conj' : Conjugation m'.op entry' exit'
  path : Path (⟨conjugated m.op entry exit, conj.fredholm⟩ : Locus W Y)
    (⟨conjugated m'.op entry' exit', conj'.fredholm⟩ : Locus W Y)
  geometric : Nonempty (FloerDataFamily m m' W Y entry exit entry' exit' (fun t => (path t).1))

attribute [instance] FloerTransport.instW FloerTransport.instSW FloerTransport.instY FloerTransport.instSY
  FloerTransport.completeW FloerTransport.completeY

/-- The isomorphism of orientation lines carried by an actual path. -/
def FloerTransport.orientation (t : FloerTransport m m') (h : PathLifting) :
    m.orientation ≃ₗ[ℤ] m'.orientation :=
  (t.conj.orientation m.op t.entry t.exit m.fredholm).trans
    ((pathTransport h t.path).trans
      (t.conj'.orientation m'.op t.entry' t.exit' m'.fredholm).symm)

theorem FloerTransport.orientation_indep (t : FloerTransport m m') (h h' : PathLifting) :
    t.orientation h = t.orientation h' := by
  have hp : pathTransport h t.path = pathTransport h' t.path :=
    carries_unique (pathTransport_spec h t.path) (pathTransport_spec h' t.path)
  unfold FloerTransport.orientation
  rw [hp]

/-- Triviality of the orientation local system over a fixed pair of orbits and a relative
homotopy class ([FH93], remark after Theorem 2; Pardon p.193): for a base datum, every datum
of the same class is joined to it by an actual path, and the carried isomorphism is unique.
No absolute orientation of `o_{p,q}` is chosen. -/
def FloerOrientationLocalSystem : Prop :=
  ∀ (h : PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (base m : FloerModelledDatum T p q k δ),
    floerRelativeClass m.stage.map = floerRelativeClass base.stage.map →
    ∃! c : m.orientation ≃ₗ[ℤ] base.orientation, ∃ t : FloerTransport m base, t.orientation h = c

/-- Concatenation of actual transports exists, so the carried isomorphisms compose. -/
def FloerOrientationCoherent (h : PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (m m' m'' : FloerModelledDatum T p q k δ)
    (t : FloerTransport m m') (t' : FloerTransport m' m''),
    ∃ t'' : FloerTransport m m'', t''.orientation h = (t.orientation h).trans (t'.orientation h)

/-- **Path independence of the transport** ([FH93], Theorem 2 and the remark after it; Pardon
§C.13.2, pp. 192–193: "The results of Floer–Hofer [FH93] (see the remark after Theorem 2) imply
that the Fredholm orientation line of `D_Floer` is a trivial bundle over the space of paths `H`,
`J`, and maps `u`"): the isomorphism of orientation lines carried by an actual family of Floer
data depends only on the two data it joins, not on the family joining them.  This is the analytic
input missing from the pure algebra of the transport groupoid: without it, the isomorphisms
realized by self-transports of a datum only form a subgroup of `Aut(m.orientation) ≅ {±1}`, so
monodromy along a self-transport cannot be excluded.  This is *not* part of the locked
conjunction `FloerHoferAnalysis`; it is the analytic statement of [FH93, Thm 2] that has to be
supplied by the analytic cards. -/
def FloerTransportPathIndependent (h : PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m m' : FloerModelledDatum T p q k δ) (t₁ t₂ : FloerTransport m m'),
    t₁.orientation h = t₂.orientation h

end Transport

/-! ### Kernel gluing (C.13.5) and the diagram (C.13.21) -/

section Gluing
variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/- Section-level stand-ins for the two modelled data of a gluing diagram, so that every
declaration mentioning `m₁`/`m₂` carries `T p q r k δ` as implicit parameters. -/
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

set_option linter.unusedVariables false in
/-- The fixed cutoff used to glue sections and forms: `0` for `x ≤ 1`, `1` for `x ≥ 2`. -/
def floerCut (x : ℝ) : ℝ := Real.smoothTransition (x - 1)

/-- The fixed interpolation profile of the pregluing of maps: `0` for `s ≤ -1`, `1` for `1 ≤ s`. -/
def floerStep (s : ℝ) : ℝ := Real.smoothTransition ((s + 1) / 2)

/-- Concrete gluing data for a legal pair: `m₁` (positive end `p`, negative end `q`) and `m₂`
(positive end `q`, negative end `r`), the glued datum (class the composed class), the actual `L²`
inner product (over one period of the time variable) on a submodule of the glued source containing
the range of the pregluing and the kernel elements, and the kernel pregluing map described on
representatives.  Source and target models are those carried by the three data. -/
structure FloerGluingDiagram (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ) where
  glued : FloerModelledDatum T p r k δ
  legal : m₁.stage.path.matches m₂.stage.path
  gluedClass : floerRelativeClass glued.stage.map =
    composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map)
  L2Sub : Submodule ℝ glued.W
  inner : L2Sub →ₗ[ℝ] L2Sub →ₗ[ℝ] ℝ
  inner_symm : ∀ x z, inner x z = inner z x
  inner_nonneg : ∀ x, 0 ≤ inner x x
  inner_pos : ∀ x, inner x x = 0 ↔ x = 0
  inner_l2 : ∀ (x z : glued.W) (ξ ζ : PlaneCoord → T.E) (hx : x ∈ L2Sub) (hz : z ∈ L2Sub),
    glued.src.rel x ξ → glued.src.rel z ζ →
    MeasureTheory.IntegrableOn (fun y : PlaneCoord => glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint glued.stage.map y) (ξ y) (ζ y)) {y | 0 ≤ y 0 ∧ y 0 < 1} ∧
      inner ⟨x, hx⟩ ⟨z, hz⟩ =
        ∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1},
          glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint glued.stage.map y) (ξ y) (ζ y)
  shift : PlaneCoord
  preglue : m₁.W × m₂.W →ₗ[ℝ] glued.W
  range_preglue_le : LinearMap.range preglue ≤ L2Sub
  preglue_rep : ∀ (w₁ : m₁.W) (w₂ : m₂.W) (ξ₁ ξ₂ : PlaneCoord → T.E),
    m₁.src.rel w₁ ξ₁ → m₂.src.rel w₂ ξ₂ →
    ∃ ξ₃ : PlaneCoord → T.E, glued.src.rel (preglue (w₁, w₂)) ξ₃ ∧
      AEEqOnPlane ξ₃
        (fun y => floerCut (y 1) • ξ₁ (y + shift) + floerCut (-(y 1)) • ξ₂ (y - shift))

/-- `d` is the **pregluing with neck length `L`** interpolated in the tube `A` around the
intermediate orbit `q`: `m₁` translated by `L` on `s ≥ 0`, `m₂` translated by `-L` on `s ≤ 0`, for
the coefficient paths; for the maps, the two translates outside `|s| ≤ 1` and the interpolation
with the fixed profile `floerStep` of their logarithms in `A` inside. -/
def FloerGluingDiagram.IsPregluing (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ) :
    Prop :=
  d.shift = !₂[0, -L] ∧ (m₁.R : ℝ) + 1 ≤ L ∧ (m₂.R : ℝ) + 1 ≤ L ∧
  (∀ s : ℝ, 0 ≤ s → d.glued.stage.path.H s = m₁.stage.path.H (s - L) ∧
    d.glued.stage.path.J s = m₁.stage.path.J (s - L)) ∧
  (∀ s : ℝ, s ≤ 0 → d.glued.stage.path.H s = m₂.stage.path.H (s + L) ∧
    d.glued.stage.path.J s = m₂.stage.path.J (s + L)) ∧
  (∀ (t : FloerTime) (s : ℝ), 1 ≤ s → d.glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L)) ∧
  (∀ (t : FloerTime) (s : ℝ), s ≤ -1 → d.glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L)) ∧
  ∀ (t : FloerTime) (s : ℝ), |s| ≤ 1 →
    m₁.stage.map.u (t, s - L) ∈ A.image t ∧ m₂.stage.map.u (t, s + L) ∈ A.image t ∧
    d.glued.stage.map.u (t, s) =
      A.exp t (floerStep s • A.log t (m₁.stage.map.u (t, s - L)) +
        (1 - floerStep s) • A.log t (m₂.stage.map.u (t, s + L)))

/-- The pregluing of kernel elements of the stabilized operators: the auxiliary components
are summed through `e`, the sections are glued. -/
def FloerGluingDiagram.preglueKernel (d : FloerGluingDiagram m₁ m₂) {n₁ n₂ : ℕ}
    (e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂)) (L₁ : Aux n₁ →ₗ[ℝ] m₁.Y) (L₂ : Aux n₂ →ₗ[ℝ] m₂.Y)
    (x : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂) : Aux (n₁ + n₂) × d.glued.W :=
  (e.toLinearMap ((x.1 : Aux n₁ × m₁.W).1, (x.2 : Aux n₂ × m₂.W).1),
    d.preglue ((x.1 : Aux n₁ × m₁.W).2, (x.2 : Aux n₂ × m₂.W).2))

/-- Stabilization data (C.13.21): finite–dimensional pieces `L₁`, `L₂` making the two
operators surjective, the glued piece `L₃` (supported away from the ends, obtained by gluing
`L₁` and `L₂`), and the `L²`-orthogonal projection onto the kernel of the glued stabilized
operator. -/
structure FloerStabilization (d : FloerGluingDiagram m₁ m₂) where
  n₁ : ℕ
  n₂ : ℕ
  L₁ : Aux n₁ →ₗ[ℝ] m₁.Y
  L₂ : Aux n₂ →ₗ[ℝ] m₂.Y
  L₃ : Aux (n₁ + n₂) →ₗ[ℝ] d.glued.Y
  surj₁ : Function.Surjective (stabilizedValue m₁.op L₁)
  surj₂ : Function.Surjective (stabilizedValue m₂.op L₂)
  surj₃ : Function.Surjective (stabilizedValue d.glued.op L₃)
  away₁ : ∀ a : Aux n₁, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₁.tgt.rel (L₁ a) η ∧
    ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0
  away₂ : ∀ a : Aux n₂, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), m₂.tgt.rel (L₂ a) η ∧
    ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0
  away₃ : ∀ a : Aux (n₁ + n₂), ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
    d.glued.tgt.rel (L₃ a) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0
  e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂)
  e_apply : ∀ (a₁ : Aux n₁) (a₂ : Aux n₂) (i : Fin (n₁ + n₂)),
    e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i
  Λ_glued : ∀ (a₁ : Aux n₁) (a₂ : Aux n₂) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    m₁.tgt.rel (L₁ a₁) η₁ → m₂.tgt.rel (L₂ a₂) η₂ →
    ∃ η₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      d.glued.tgt.rel (L₃ (e.toLinearMap (a₁, a₂))) η₃ ∧
      AEEqOnPlane η₃
        (fun y => floerCut (y 1) • η₁ (y + d.shift) + floerCut (-(y 1)) • η₂ (y - d.shift))
  innerF : Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ
  innerF_symm : ∀ a b, innerF a b = innerF b a
  innerF_nonneg : ∀ a, 0 ≤ innerF a a
  innerF_pos : ∀ a, innerF a a = 0 ↔ a = 0
  kernel_le : ∀ k ∈ LinearMap.ker (augmented d.glued.op L₃).toLinearMap,
    (k : Aux (n₁ + n₂) × d.glued.W).2 ∈ d.L2Sub
  proj : Aux (n₁ + n₂) × d.glued.W →ₗ[ℝ] Aux (n₁ + n₂) × d.glued.W
  proj_mem : ∀ x : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂,
    proj (FloerGluingDiagram.preglueKernel d e L₁ L₂ x) ∈
      LinearMap.ker (augmented d.glued.op L₃).toLinearMap
  proj_ortho : ∀ (x : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂)
    (k : stabilizedKernel d.glued.op L₃),
    innerF ((FloerGluingDiagram.preglueKernel d e L₁ L₂ x).1 - (proj (FloerGluingDiagram.preglueKernel d e L₁ L₂ x)).1)
        ((k : Aux (n₁ + n₂) × d.glued.W).1) +
      d.inner ⟨(FloerGluingDiagram.preglueKernel d e L₁ L₂ x).2 - (proj (FloerGluingDiagram.preglueKernel d e L₁ L₂ x)).2,
        d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩)) (kernel_le _ (proj_mem x))⟩
        ⟨(k : Aux (n₁ + n₂) × d.glued.W).2, kernel_le _ k.property⟩ = 0

/-- At a sufficiently long neck the projected pregluing is invertible; this is asserted only
existentially, never required of an arbitrary linear pregluing. -/
def FloerStabilization.Glued (S : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃) : Prop :=
  ∀ x, (κ x : Aux (S.n₁ + S.n₂) × d.glued.W) =
    S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ x)

/-- The frame of a direct sum pushed through an isomorphism (no sign). -/
def joinedFrame {A B C : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (e : (A × B) ≃ₗ[ℝ] C) (a : DetFrame.Frame A) (b : DetFrame.Frame B) :
    DetFrame.Frame C :=
  ((a.prod b).map e).reindex
    (finSumFinEquiv.trans (finCongr (by simpa using (Module.finrank_eq_card_basis ((a.prod b).map e)).symm)))

/-- Stabilization elimination: the determinant line of `D` read on the kernel of the
stabilized operator and the auxiliary space (`stabilizationChart`). -/
def stabilizationScalar (D : W →L[ℝ] Y) (h : fredholmCondition D) {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hs : Function.Surjective (stabilizedValue D L)) (k : DetFrame.Frame (stabilizedKernel D L))
    (f : DetFrame.Frame (Aux n)) : determinantModel D ≃ₗ[ℝ] ℝ :=
  (stabilizationChart D L h hs).trans (DetFrame.coord k f)

set_option maxHeartbeats 800000 in
/-- (C.13.5): the characterizing property of the even isomorphism `Φ : o_{p,q} ⊗ o_{q,r} → o_{p,r}`
built from the kernel isomorphism `κ` by stabilization elimination.  The sign is that of
`DetFrame.pair` (kernel of a stabilized operator framed as (lifts of the auxiliary space, kernel
of the operator)): `(-1)^{(dim K₁ + n₁) · n₂}`, i.e. `(-1)^{n₂ · ind D₁}`, which does not change
under adding columns to the stabilizations. -/
def FloerGluingFormula (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation) : Prop :=
  ∀ (k₁ : DetFrame.Frame (stabilizedKernel m₁.op S.L₁)) (f₁ : DetFrame.Frame (Aux S.n₁))
    (k₂ : DetFrame.Frame (stabilizedKernel m₂.op S.L₂)) (f₂ : DetFrame.Frame (Aux S.n₂))
    (x₁ : m₁.orientation) (x₂ : m₂.orientation),
    -- the integer orientation functionals are read on the unit vectors of the joined frames
    (Φ (x₁ ⊗ₜ[ℤ] x₂)).val ((stabilizationScalar d.glued.op d.glued.fredholm S.L₃ S.surj₃
        (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)).symm 1 : determinantModel d.glued.op)
      = (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁) * S.n₂)
        * ((x₁.val ((stabilizationScalar m₁.op m₁.fredholm S.L₁ S.surj₁ k₁ f₁).symm 1 :
            determinantModel m₁.op) : ℝ)
          * (x₂.val ((stabilizationScalar m₂.op m₂.fredholm S.L₂ S.surj₂ k₂ f₂).symm 1 :
            determinantModel m₂.op) : ℝ))

/-- Existence of the gluing isomorphism for a legal pair (Pardon p.193, [FH93, Thm. 10]): there
is a tube around the intermediate orbit such that, however large the neck length is required to be
(depending on the stabilization data), a pregluing with a longer neck, stabilization data and an
invertible projected pregluing exist, and the isomorphism satisfying the formula is unique. -/
def FloerGluingExistence : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ), m₁.stage.path.matches m₂.stage.path →
    ∃ A : FloerTube q, ∀ R₀ : (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
        (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ,
      ∃ (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
        (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S.L₃),
        d.IsPregluing A L ∧ R₀ S.n₁ S.n₂ S.L₁ S.L₂ S.innerF ≤ L ∧ S.Glued κ ∧
          ∃! Φ, FloerGluingFormula d S κ Φ

/-- **The coherent system of gluing isomorphisms** ([FH93, Thm. 10]; Pardon p.193: "natural
associative (even) isomorphisms `o_{p,q} ⊗ o_{q,r} → o_{p,r}` by a certain kernel gluing procedure
… independent of the choices used to define it").  For fixed target, order and weight there are
isomorphisms `Φ m₁ m₂ m₃`, for matching data `m₁`, `m₂` and any datum `m₃` of the composed class,
which are natural under transports, associative, and computed by kernel gluing: for every tube
around the intermediate orbit, every pregluing with a neck longer than a threshold depending on
the stabilization data, and every such stabilization with invertible projected pregluing. -/
def FloerGluingSystem (h : PathLifting) : Prop :=
  ∀ (T : FloerTarget) (k : ℕ) (δ : ℝ),
  ∃ Φ : ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ) (m₃ : FloerModelledDatum T p r k δ),
      m₁.stage.path.matches m₂.stage.path →
      floerRelativeClass m₃.stage.map =
        composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map) →
      ((m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] m₃.orientation),
    -- naturality under transports of the three data
    (∀ (p q r : FloerEnd T) (m₁ m₁' : FloerModelledDatum T p q k δ)
      (m₂ m₂' : FloerModelledDatum T q r k δ) (m₃ m₃' : FloerModelledDatum T p r k δ)
      (hm hc hm' hc') (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
      (t₃ : FloerTransport m₃ m₃') (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      Φ p q r m₁' m₂' m₃' hm' hc' (t₁.orientation h x₁ ⊗ₜ[ℤ] t₂.orientation h x₂) =
        t₃.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂))) ∧
    -- associativity
    (∀ (p q r s : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ) (m₃ : FloerModelledDatum T r s k δ)
      (m₁₂ : FloerModelledDatum T p r k δ) (m₂₃ : FloerModelledDatum T q s k δ)
      (m : FloerModelledDatum T p s k δ) (h₁₂ hc₁₂ h₂₃ hc₂₃ hₗ hcₗ hᵣ hcᵣ)
      (x₁ : m₁.orientation) (x₂ : m₂.orientation) (x₃ : m₃.orientation),
      Φ p r s m₁₂ m₃ m hₗ hcₗ (Φ p q r m₁ m₂ m₁₂ h₁₂ hc₁₂ (x₁ ⊗ₜ[ℤ] x₂) ⊗ₜ[ℤ] x₃) =
        Φ p q s m₁ m₂₃ m hᵣ hcᵣ (x₁ ⊗ₜ[ℤ] Φ q r s m₂ m₃ m₂₃ h₂₃ hc₂₃ (x₂ ⊗ₜ[ℤ] x₃))) ∧
    -- computation by kernel gluing at a long neck
    ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ) (hm : m₁.stage.path.matches m₂.stage.path)
      (A : FloerTube q),
      ∃ R₀ : (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
          (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ,
        ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
          (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
            stabilizedKernel d.glued.op S.L₃),
          d.IsPregluing A L → R₀ S.n₁ S.n₂ S.L₁ S.L₂ S.innerF ≤ L → S.Glued κ →
            FloerGluingFormula d S κ (Φ p q r m₁ m₂ d.glued hm d.gluedClass)

end Gluing

/-! ### Comparison criteria (C.13.22)–(C.13.24) -/

/-- The criteria used on Pardon p.198–199.  First item: two pairs of kernel and cokernel
isomorphisms, each pair joined by continuous families of bijective maps, induce the same map
on the orientation lines of the determinant lines `det A ⊗ (det C)^*` (the case of a kernel
alone is `C = E = 0`).  The comparison is made on determinant lines, as in
`FloerConjugationFrameIndependent`, and not on `integralOrientation A`: for `dim A ≥ 2` the
latter is the lattice of all odd, positively homogeneous functions on `A`, on which only
positive multiples of an isomorphism act alike.  Second item: a difference of norm `< 1`
relative to the inverse of one of the two maps gives such a family.  The boundary maps and
the norm estimates of (C.13.22)–(C.13.24) are left to the analytic cards. -/
def FloerComparisonCriteria : Prop :=
  (∀ {A B C E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
      [FiniteDimensional ℝ E] (f g : A ≃L[ℝ] B) (f' g' : C ≃L[ℝ] E)
      (γ : Interval → (A →L[ℝ] B)) (γ' : Interval → (C →L[ℝ] E)),
      Continuous γ → (∀ t, Function.Bijective (γ t)) →
      γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap →
      γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap →
      Continuous γ' → (∀ t, Function.Bijective (γ' t)) →
      γ' ⟨0, by norm_num⟩ = f'.toContinuousLinearMap →
      γ' ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g'.toContinuousLinearMap →
      ∀ (a : DetFrame.Frame A) (c : DetFrame.Frame C),
        orientationTransport (DetFrame.transport a c f.toLinearEquiv f'.toLinearEquiv)
          = orientationTransport (DetFrame.transport a c g.toLinearEquiv g'.toLinearEquiv))
  ∧ (∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
      [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (f g : A ≃L[ℝ] B),
      ‖(g.symm.toContinuousLinearMap).comp (f.toContinuousLinearMap - g.toContinuousLinearMap)‖ < 1 →
      ∃ γ : Interval → (A →L[ℝ] B), Continuous γ ∧ (∀ t, Function.Bijective (γ t)) ∧
        γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap ∧
        γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap)

/-! ### Summary -/

/-- All propositions of this card, as a transparent conjunction for `FredholmAnalysis`. -/
def FloerHoferAnalysis : Prop :=
  FloerOrientationLocalSystem ∧ (∀ h : PathLifting, FloerOrientationCoherent h) ∧
    FloerConjugationFrameIndependent ∧ FloerGluingExistence ∧
    (∀ h : PathLifting, FloerGluingSystem h) ∧ FloerComparisonCriteria

end ImplicitAtlas.Full.EL
end
