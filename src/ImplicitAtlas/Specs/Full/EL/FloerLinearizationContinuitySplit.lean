import ImplicitAtlas.Specs.Full.EL.FloerLinearization

/-!
# Split specification for `FloerLinearizationContinuity`

Decomposes `FloerLinearizationContinuity` into three independent sub-goals over a geometric local
trivialization `FloerGeometricTrivialization`:
1. `FloerGeometricTrivializationExists`: existence of an open neighbourhood `U ∋ x₀` in
   `FloerOperatorTopology` and a geometric local trivialization built from a smooth real transport
   near the diagonal of `T.M × T.M` with shared `FloerNormChoice` data across `U`;
2. `FloerGeometricTrivializationNormsContinuous`: continuity of the pulled-back norms
   (`FloerTrivialization.NormsContinuous`) for any geometric local trivialization;
3. `FloerGeometricTrivializationOperatorContinuous`: operator-norm continuity of the pulled-back
   linearized Floer operators for any geometric local trivialization.
-/

noncomputable section
open Filter Topology ImplicitAtlas.Full.AN
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.EL

/-- Coordinate differential `d(extChartAt T.I b)_z : T_z M → E`. -/
def FloerTarget.toCoords (T : FloerTarget) (b z : T.M) : T.E →L[ℝ] T.E :=
  mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b) z

/-- Inverse coordinate differential `d((extChartAt T.I b).symm)_{extChartAt T.I b z} : E → T_z M`. -/
def FloerTarget.fromCoords (T : FloerTarget) (b z : T.M) : T.E →L[ℝ] T.E :=
  mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b).symm (extChartAt T.I b z)

/-- A smooth real linear transport on a neighbourhood of the diagonal of `T.M × T.M`, equal to the
identity on the diagonal. -/
structure FloerRealTransport (T : FloerTarget) where
  diagNbhd : Set (T.M × T.M)
  isOpen_diagNbhd : IsOpen diagNbhd
  diag_mem : ∀ z : T.M, (z, z) ∈ diagNbhd
  map : T.M → T.M → (T.E →L[ℝ] T.E)
  map_diag : ∀ z : T.M, map z z = ContinuousLinearMap.id ℝ T.E
  smooth_in_charts : ∀ (z₁ z₂ : T.M), (z₁, z₂) ∈ diagNbhd →
    ∀ (b₁ b₂ : T.M), z₁ ∈ (extChartAt T.I b₁).source → z₂ ∈ (extChartAt T.I b₂).source →
      ∃ (V₁ V₂ : Set T.E), IsOpen V₁ ∧ IsOpen V₂ ∧
        extChartAt T.I b₁ z₁ ∈ V₁ ∧ extChartAt T.I b₂ z₂ ∈ V₂ ∧
        ContDiffOn ℝ ⊤
          (fun p : T.E × T.E =>
            let w₁ := (extChartAt T.I b₁).symm p.1
            let w₂ := (extChartAt T.I b₂).symm p.2
            (T.toCoords b₂ w₂).comp ((map w₁ w₂).comp (T.fromCoords b₁ w₁)))
          (V₁ ×ˢ V₂)

/-- The `(J₀, J₁)`-linearized transport `½ (P - J₁ ∘ P ∘ J₀)` induced by a real transport `P`. -/
def FloerRealTransport.complexMap {T : FloerTarget} (P : FloerRealTransport T)
    (J₀ J₁ : AlmostComplexStructure T.I T.M) (z₁ z₂ : T.M) : T.E →L[ℝ] T.E :=
  let J0 : T.E →L[ℝ] T.E := J₀.endo z₁
  let J1 : T.E →L[ℝ] T.E := J₁.endo z₂
  (1 / 2 : ℝ) • (P.map z₁ z₂ - J1.comp ((P.map z₁ z₂).comp J0))

/-- Cast of the model space along `T' = T`. -/
def floerTargetEquiv {T' T : FloerTarget} (hT : T' = T) : T'.E ≃L[ℝ] T.E := by
  subst hT; exact ContinuousLinearEquiv.refl ℝ T'.E

/-- Cast of points along `T' = T`. -/
def floerCastPoint {T' T : FloerTarget} (hT : T' = T) : T'.M → T.M := by
  subst hT; exact id

/-- Cast of cylinder paths along target and endpoint equalities. -/
def floerCastPath {T' T : FloerTarget} {p' q' : FloerEnd T'} {p q : FloerEnd T}
    (hT : T' = T) (hp : HEq p' p) (hq : HEq q' q) :
    FloerCylinderPath T' p' q' → FloerCylinderPath T p q := by
  subst hT; cases eq_of_heq hp; cases eq_of_heq hq; exact id

/-- Cast of cylinder maps along target and endpoint equalities. -/
def floerCastMap {T' T : FloerTarget} {p' q' : FloerEnd T'} {p q : FloerEnd T}
    (hT : T' = T) (hp : HEq p' p) (hq : HEq q' q) :
    FloerCylinderMap T' p' q' → FloerCylinderMap T p q := by
  subst hT; cases eq_of_heq hp; cases eq_of_heq hq; exact id

/-- Cast of end tubes along target and endpoint equalities. -/
def floerCastTube {T' T : FloerTarget} {p' q' : FloerEnd T'} {p q : FloerEnd T}
    (hT : T' = T) (hp : HEq p' p) (hq : HEq q' q) (b : Bool) :
    FloerTube (floerOrbitAt p' q' b) → FloerTube (floerOrbitAt p q b) := by
  subst hT; cases eq_of_heq hp; cases eq_of_heq hq; exact id

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

def FloerParameterFiber.targetEquiv (x : FloerParameterFiber T p q k δ) :
    x.1.raw.target.E ≃L[ℝ] T.E :=
  floerTargetEquiv x.2.1

def FloerParameterFiber.castPoint (x : FloerParameterFiber T p q k δ) :
    x.1.raw.target.M → T.M :=
  floerCastPoint x.2.1

def FloerParameterFiber.castPath (x : FloerParameterFiber T p q k δ) :
    FloerCylinderPath T p q :=
  floerCastPath x.2.1 x.2.2.1 x.2.2.2.1 x.1.raw.path

def FloerParameterFiber.castMap (x : FloerParameterFiber T p q k δ) :
    FloerCylinderMap T p q :=
  floerCastMap x.2.1 x.2.2.1 x.2.2.2.1 x.1.raw.map

def FloerParameterFiber.castTube (x : FloerParameterFiber T p q k δ) (b : Bool) :
    FloerTube (floerOrbitAt x.1.raw.p x.1.raw.q b) → FloerTube (floerOrbitAt p q b) :=
  floerCastTube x.2.1 x.2.2.1 x.2.2.2.1 b

/-- Two `FloerNormChoice`s at `x₀` and `x` share the same cut, end tubes, and finite patch cover
(base points, regions, dimensions, and frames). -/
def SameNormChoiceData (x₀ x : FloerParameterFiber T p q k δ)
    (c₀ : FloerNormChoice x₀.1.raw) (c : FloerNormChoice x.1.raw) : Prop :=
  c.cut = c₀.cut ∧
  (∀ b : Bool, x.castTube b (c.tube b) = x₀.castTube b (c₀.tube b)) ∧
  ∃ hm : c.m = c₀.m, ∀ j : Fin c.m,
    let j₀ : Fin c₀.m := j.cast hm
    x.castPoint (c.patch j).base = x₀.castPoint (c₀.patch j₀).base ∧
    (c.patch j).region = (c₀.patch j₀).region ∧
    ∃ hd : (c.patch j).dim = (c₀.patch j₀).dim,
      ∀ v : T.E,
        (c.patch j).frame (x.targetEquiv.symm v) =
          (c₀.patch j₀).frame (x₀.targetEquiv.symm v) ∘ Fin.cast hd

/-- A geometric local trivialization over `U` with reference point `x₀`: complete Banach spaces
`W, Y`, a `FloerTrivialization x₀ U W Y` whose source and target transports come from a smooth
`FloerRealTransport T` (and its `J`-linearized counterpart), and whose source/target models across
`U` share the same `FloerNormChoice` data as the reference models. -/
structure FloerGeometricTrivialization (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)) : Type 1 where
  W : Type
  [normedW : NormedAddCommGroup W]
  [spaceW : NormedSpace ℝ W]
  [completeW : CompleteSpace W]
  Y : Type
  [normedY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [completeY : CompleteSpace Y]
  toTrivialization : FloerTrivialization x₀ U W Y
  transport : FloerRealTransport T
  inDiagNbhd : ∀ (x : U) (y : PlaneCoord),
    (x₀.castMap.outward true y, x.1.castMap.outward true y) ∈ transport.diagNbhd
  srcTransport_eq : ∀ (x : U) (y : PlaneCoord) (v : x₀.1.raw.target.E),
    x.1.targetEquiv (toTrivialization.srcTransport x y v) =
      transport.map (x₀.castMap.outward true y) (x.1.castMap.outward true y)
        (x₀.targetEquiv v)
  tgtTransport_eq : ∀ (x : U) (y : PlaneCoord) (v : x₀.1.raw.target.E),
    x.1.targetEquiv (toTrivialization.tgtTransport x y v) =
      transport.complexMap (x₀.castPath.J (y 1)) (x.1.castPath.J (y 1))
        (x₀.castMap.outward true y) (x.1.castMap.outward true y)
        (x₀.targetEquiv v)
  same_src_choice : ∀ x : U,
    SameNormChoiceData x₀ x.1 toTrivialization.srcRef.choice (toTrivialization.srcModel x).choice
  same_tgt_choice : ∀ x : U,
    SameNormChoiceData x₀ x.1 toTrivialization.tgtRef.choice (toTrivialization.tgtModel x).choice

attribute [instance] FloerGeometricTrivialization.normedW FloerGeometricTrivialization.spaceW
  FloerGeometricTrivialization.completeW FloerGeometricTrivialization.normedY
  FloerGeometricTrivialization.spaceY FloerGeometricTrivialization.completeY

/-- Sub-card 1: existence of an open neighbourhood and a geometric local trivialization. -/
def FloerGeometricTrivializationExists : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    ∃ U : Set (FloerParameterFiber T p q k δ), IsOpen U ∧ x₀ ∈ U ∧
      Nonempty (FloerGeometricTrivialization x₀ U)

/-- Sub-card 2: norm continuity for any geometric local trivialization. -/
def FloerGeometricTrivializationNormsContinuous : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen U → x₀ ∈ U →
    ∀ g : FloerGeometricTrivialization x₀ U, g.toTrivialization.NormsContinuous

/-- Sub-card 3: operator-norm continuity of the pulled-back linearizations for any geometric local
trivialization. -/
def FloerGeometricTrivializationOperatorContinuous : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (x₀ : FloerParameterFiber T p q k δ)
    (U : Set (FloerParameterFiber T p q k δ)),
    letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
    IsOpen U → x₀ ∈ U →
    ∀ (g : FloerGeometricTrivialization x₀ U)
      (D : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x),
      (∀ x : U, IsFloerLinearizationOn
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) (D x)) →
      Continuous (fun x : U => g.toTrivialization.pull D x)

end ImplicitAtlas.Full.EL
end
