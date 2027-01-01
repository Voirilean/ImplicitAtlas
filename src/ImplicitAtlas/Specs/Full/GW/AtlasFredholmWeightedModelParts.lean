import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedParts

/-! Flat 4-way split interface for `NearbyCylindricalModel` (Pardon B.5.1–2, B.5.5–7):
1. `NearbyWeightedAtlas`: smooth separated chart system, bundle cocycles/trivializations, and
   bubble cylindrical ends on `g.D.Riem p`.
2. `NearbyWeightedSpaces`: membership, two-sided norm equivalence, and target surjectivity for
   the canonical linear maps `A.srcMap w` and `A.tgtMap w`.
3. `NearbyWeightedCodim`: bounded finite-dimensional source constraint cutting out the image of
   `FrozenSubspace w p`.
4. `NearbyWeightedOperator`: elliptic core/end operators, bubble limits/spectral data, full
   `CylindricalEllipticData.Admissible`, and `IsWeakImage` realization of `(w.f p).D`. -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.EL Set Topology Filter

namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model

/-- Half-infinite bubble ends at parameter `p`: pairs `(j, b)` with `p.1 j = 0`. -/
abbrev NodeEnd {I : Context} (g : G I) (p : g.D.P) : Type :=
  { jb : Fin g.D.N × Bool // p.1 jb.1 = 0 }

noncomputable instance instFintypeNodeEnd {I : Context} (g : G I) (p : g.D.P) :
    Fintype (NodeEnd g p) :=
  letI := Classical.decPred (fun jb : Fin g.D.N × Bool => p.1 jb.1 = 0)
  Subtype.fintype _

/-- Geometric data of one cylindrical bubble end attached to a chart system `S`,
without the operator, asymptotic limit, or spectral data. -/
structure WeightedEndGeom (ι : Type) [Fintype ι] [DecidableEq ι]
    {Surf A : Type} (S : ChartSystem Surf A) : Type 1 where
  direction : EndDirection
  start : ℝ
  chartIdx : A
  collar : Set PlaneCoord
  isOpen_collar : IsOpen collar
  collar_sub : collar ⊆ (direction.region start).strip
  excised : Set PlaneCoord
  isCompact_excised : IsCompact excised
  excised_sub : excised ⊆ (S.chart chartIdx).target
  change : PlaneCoord → PlaneCoord
  change_mem : ∀ y ∈ collar, change y ∈ (S.chart chartIdx).target
  contDiffOn_change : ContDiffOn ℝ S.regularity change collar
  srcFrame : PlaneCoord → Matrix ι ι ℝ
  tgtFrame : PlaneCoord → Matrix ι ι ℝ
  contDiffOn_srcFrame : ContDiffOn ℝ S.regularity (fun y => fun i j => srcFrame y i j) collar
  contDiffOn_tgtFrame : ContDiffOn ℝ S.regularity (fun y => fun i j => tgtFrame y i j) collar
  isUnit_srcFrame : ∀ y ∈ collar, IsUnit (srcFrame y)
  isUnit_tgtFrame : ∀ y ∈ collar, IsUnit (tgtFrame y)

def WeightedEndGeom.toCylindricalEnd {ι : Type} [Fintype ι] [DecidableEq ι]
    {Surf A : Type} {S : ChartSystem Surf A} (e : WeightedEndGeom ι S)
    (op : ChartFirstOrder ι) (limit : EndLimit ι) (spectral : EndSpectralData ι) :
    CylindricalEnd ι S where
  direction := e.direction
  start := e.start
  chartIdx := e.chartIdx
  collar := e.collar
  isOpen_collar := e.isOpen_collar
  collar_sub := e.collar_sub
  excised := e.excised
  isCompact_excised := e.isCompact_excised
  excised_sub := e.excised_sub
  change := e.change
  change_mem := e.change_mem
  contDiffOn_change := e.contDiffOn_change
  srcFrame := e.srcFrame
  tgtFrame := e.tgtFrame
  contDiffOn_srcFrame := e.contDiffOn_srcFrame
  contDiffOn_tgtFrame := e.contDiffOn_tgtFrame
  isUnit_srcFrame := e.isUnit_srcFrame
  isUnit_tgtFrame := e.isUnit_tgtFrame
  op := op
  limit := limit
  spectral := spectral

def dummyOp (ι : Type) : ChartFirstOrder ι where
  A _ _ := 0
  B _ := 0

def dummyLimit (ι : Type) [Fintype ι] [DecidableEq ι] : EndLimit ι where
  a₁ _ := 0
  a₀ _ := 0
  b _ := 0
  smooth_a₁ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_a₀ := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩
  smooth_b := ⟨fun _ => rfl, fun _ _ => contDiff_const⟩

def dummySpectral (ι : Type) [Fintype ι] [DecidableEq ι] : EndSpectralData ι :=
  .bubble 0 0

/-- Smooth separated atlas, bundle cocycles with local trivializations, and bubble cylindrical
ends on `g.D.Riem p`, independent of the elliptic operator and spectral data. -/
structure WeightedAtlasData {I : Context} (g : G I) (p : g.D.P) : Type 1 where
  A : Type
  [fintypeA : Fintype A]
  S : ChartSystem (g.D.Riem p) A
  openOverlaps : S.HasOpenOverlaps
  smoothAtlas : S.IsSmoothAtlas
  separatedAtlas : S.IsSeparatedAtlas
  src : BundleCocycle S (G.UnitFrame (I := I))
  tgt : BundleCocycle S (G.UnitFrame (I := I))
  smoothSrc : src.IsSmooth
  smoothTgt : tgt.IsSmooth
  srcTriv : A → g.D.Riem p → I.V ≃ₗ[ℝ] I.R
  tgtTriv : A → g.D.Riem p → I.V ≃ₗ[ℝ] I.R
  tgtVec : A → g.D.Riem p → ℂ
  srcTriv_trans : ∀ a b z, z ∈ (S.chart a).source → z ∈ (S.chart b).source →
    ∀ v : I.V, srcTriv b z v = (src.trans a b z).mulVec (srcTriv a z v)
  tgtTriv_trans : ∀ a b z, z ∈ (S.chart a).source → z ∈ (S.chart b).source →
    ∀ (h : ℂ →ₗ[ℝ] I.V),
      (∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p ((g.D.norm p).ν z)) (h v)) →
      tgtTriv b z (h (tgtVec b z)) =
        (tgt.trans a b z).mulVec (tgtTriv a z (h (tgtVec a z)))
  endGeom : NodeEnd g p → WeightedEndGeom (G.UnitFrame (I := I)) S
  end_dir : ∀ e, (endGeom e).direction = .positive
  end_start : ∀ e, 1 ≤ (endGeom e).start
  end_collar_gluing : ∀ e,
    ((endGeom e).toCylindricalEnd (dummyOp _) (dummyLimit _) (dummySpectral _)).ValidCollarGluing
  ends_disjoint : Pairwise fun e₁ e₂ =>
    Disjoint
      ((endGeom e₁).toCylindricalEnd (dummyOp _) (dummyLimit _) (dummySpectral _)).filledDiscSurf
      ((endGeom e₂).toCylindricalEnd (dummyOp _) (dummyLimit _) (dummySpectral _)).filledDiscSurf
  end_change_eq : ∀ e, ∀ y ∈ (endGeom e).collar,
    (S.chart (endGeom e).chartIdx).symm ((endGeom e).change y) = g.c.cyl p e.1.1 e.1.2 y
  end_srcFrame_eq : ∀ e, ∀ y ∈ (endGeom e).collar, ∀ v : I.V,
    srcTriv (endGeom e).chartIdx (g.c.cyl p e.1.1 e.1.2 y) v =
      ((endGeom e).srcFrame y).mulVec (g.anchored p e.1.1 e.1.2 y v)
  end_tgtFrame_eq : ∀ e, ∀ y ∈ (endGeom e).collar, ∀ (h : ℂ →ₗ[ℝ] I.V),
    (∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (h v)) →
    tgtTriv (endGeom e).chartIdx (g.c.cyl p e.1.1 e.1.2 y)
        (h (tgtVec (endGeom e).chartIdx (g.c.cyl p e.1.1 e.1.2 y))) =
      ((endGeom e).tgtFrame y).mulVec
        (g.anchored p e.1.1 e.1.2 y (h (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))))
  coreSurf_reg : ∀ z : g.D.Riem p,
    (∀ e : NodeEnd g p, z ∉ (S.chart (endGeom e).chartIdx).symm '' (endGeom e).excised) →
    ((g.D.norm p).ν z).val ∈ g.D.reg
  end_strip_cover : ∀ e : NodeEnd g p,
    ∀ y ∈ ((endGeom e).direction.region (endGeom e).start).strip,
      (g.c.endPt p e.1.1 e.1.2 y).val ∈ g.D.reg
  excised_subset_end : ∀ e : NodeEnd g p, ∀ y ∈ (endGeom e).excised,
    ((g.D.norm p).ν ((S.chart (endGeom e).chartIdx).symm y)).val ∈ g.D.reg →
    ∃ y' ∈ ((endGeom e).direction.region (endGeom e).start).strip,
      (S.chart (endGeom e).chartIdx).symm y = g.c.cyl p e.1.1 e.1.2 y'
  /-- The chart sources are open in `Riem p`. -/
  source_open : ∀ a, IsOpen (S.chart a).source
  /-- The charts are compatible with the smooth structure of `Riem p`. -/
  contMDiffOn_chart : ∀ a,
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (S.chart a) (S.chart a).source
  contMDiffOn_symm : ∀ a,
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (S.chart a).symm (S.chart a).target
  /-- The inverse source trivialization is a smooth frame of `u^* TX` in every chart. -/
  srcTriv_smooth : letI := I.J.ac.manifold
    ∀ a (v : I.R), ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨g.u p ((g.D.norm p).ν ((S.chart a).symm y)),
        (srcTriv a ((S.chart a).symm y)).symm v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
      (S.chart a).target
  /-- The inverse target trivialization is a smooth frame of `u^* TX` in every chart. -/
  tgtTriv_smooth : letI := I.J.ac.manifold
    ∀ a (v : I.R), ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨g.u p ((g.D.norm p).ν ((S.chart a).symm y)),
        (tgtTriv a ((S.chart a).symm y)).symm v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
      (S.chart a).target
  /-- `tgtVec` is a smooth vector field on every chart source. -/
  tgtVec_smooth : ∀ a, ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ).tangent ∞
    (fun y => (⟨(S.chart a).symm y, tgtVec a ((S.chart a).symm y)⟩ :
      TangentBundle 𝓘(ℝ, ℂ) (g.D.Riem p)))
    (S.chart a).target
  /-- `tgtVec` does not vanish on the chart source. -/
  tgtVec_ne : ∀ a z, z ∈ (S.chart a).source → tgtVec a z ≠ 0

attribute [instance] WeightedAtlasData.fintypeA

/-- Assemble a `CylindricalEllipticData` from `WeightedAtlasData` and operator/spectral fields. -/
def WeightedAtlasData.toData {I : Context} {g : G I} {p : g.D.P} (A : WeightedAtlasData g p)
    (op : A.A → ChartFirstOrder (G.UnitFrame (I := I)))
    (endOp : NodeEnd g p → ChartFirstOrder (G.UnitFrame (I := I)))
    (endLimit : NodeEnd g p → EndLimit (G.UnitFrame (I := I)))
    (endJ : NodeEnd g p → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ)
    (endA : NodeEnd g p → OrbitOperator (EuclideanSpace ℝ (G.UnitFrame (I := I)))) :
    CylindricalEllipticData (G.UnitFrame (I := I)) where
  Surf := g.D.Riem p
  A := A.A
  S := A.S
  src := A.src
  tgt := A.tgt
  op := op
  E := NodeEnd g p
  endData e := (A.endGeom e).toCylindricalEnd (endOp e) (endLimit e) (.bubble (endJ e) (endA e))

/-- Reference `CylindricalEllipticData` with dummy operators; its `SrcTuple`, `TgtTuple`,
`srcSections`, `tgtSections`, `srcNorm`, and `tgtNorm` are definitionally equal to `A.toData`. -/
def WeightedAtlasData.dummyData {I : Context} {g : G I} {p : g.D.P} (A : WeightedAtlasData g p) :
    CylindricalEllipticData (G.UnitFrame (I := I)) :=
  A.toData (fun _ => dummyOp _) (fun _ => dummyOp _) (fun _ => dummyLimit _)
    (fun _ => 0) (fun _ => 0)

/-- Canonical linear embedding of `FrozenSubspace w p` into `SrcTuple A.dummyData`. -/
def WeightedAtlasData.srcMap {I : Context} {g : G I} (w : W g) {p : g.D.P}
    (A : WeightedAtlasData g p) :
    ↥(FrozenSubspace w p) →ₗ[ℝ] SrcTuple A.dummyData where
  toFun ξ :=
    (fun a y => A.srcTriv a ((A.S.chart a).symm y)
        (w.fld p ξ.1 ((g.D.norm p).ν ((A.S.chart a).symm y))),
     fun e => g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0)),
     fun e y =>
       Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
         (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 y -
           g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0))))
  map_add' ξ₁ ξ₂ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a y
      change A.srcTriv a ((A.S.chart a).symm y)
          (w.fld p (ξ₁.1 + ξ₂.1) ((g.D.norm p).ν ((A.S.chart a).symm y))) =
        A.srcTriv a ((A.S.chart a).symm y)
          (w.fld p ξ₁.1 ((g.D.norm p).ν ((A.S.chart a).symm y))) +
        A.srcTriv a ((A.S.chart a).symm y)
          (w.fld p ξ₂.1 ((g.D.norm p).ν ((A.S.chart a).symm y)))
      rw [map_add, Pi.add_apply, map_add]
    · funext e
      change g.nodeFrame e.1.1 (w.fld p (ξ₁.1 + ξ₂.1) (g.c.pair p e.1.1 0)) =
        g.nodeFrame e.1.1 (w.fld p ξ₁.1 (g.c.pair p e.1.1 0)) +
        g.nodeFrame e.1.1 (w.fld p ξ₂.1 (g.c.pair p e.1.1 0))
      rw [map_add, Pi.add_apply, map_add]
    · funext e y
      change Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
          (g.neckField p (w.fld p (ξ₁.1 + ξ₂.1)) e.1.1 e.1.2 y -
            g.nodeFrame e.1.1 (w.fld p (ξ₁.1 + ξ₂.1) (g.c.pair p e.1.1 0))) =
        Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
          (g.neckField p (w.fld p ξ₁.1) e.1.1 e.1.2 y -
            g.nodeFrame e.1.1 (w.fld p ξ₁.1 (g.c.pair p e.1.1 0))) +
        Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
          (g.neckField p (w.fld p ξ₂.1) e.1.1 e.1.2 y -
            g.nodeFrame e.1.1 (w.fld p ξ₂.1 (g.c.pair p e.1.1 0)))
      rw [← smul_add]
      congr 1
      dsimp only [G.neckField, G.anchored]
      rw [map_add, Pi.add_apply, map_add, map_add, Pi.add_apply, map_add]
      abel
  map_smul' c ξ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a y
      change A.srcTriv a ((A.S.chart a).symm y)
          (w.fld p (c • ξ.1) ((g.D.norm p).ν ((A.S.chart a).symm y))) =
        c • A.srcTriv a ((A.S.chart a).symm y)
          (w.fld p ξ.1 ((g.D.norm p).ν ((A.S.chart a).symm y)))
      rw [map_smul, Pi.smul_apply, map_smul]
    · funext e
      change g.nodeFrame e.1.1 (w.fld p (c • ξ.1) (g.c.pair p e.1.1 0)) =
        c • g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0))
      rw [map_smul, Pi.smul_apply, map_smul]
    · funext e y
      change Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
          (g.neckField p (w.fld p (c • ξ.1)) e.1.1 e.1.2 y -
            g.nodeFrame e.1.1 (w.fld p (c • ξ.1) (g.c.pair p e.1.1 0))) =
        c • (Real.exp (g.D.δ * ((A.endGeom e).direction.region (A.endGeom e).start).distance y) •
          (g.neckField p (w.fld p ξ.1) e.1.1 e.1.2 y -
            g.nodeFrame e.1.1 (w.fld p ξ.1 (g.c.pair p e.1.1 0))))
      rw [smul_comm]
      congr 1
      dsimp only [G.neckField, G.anchored]
      rw [map_smul, Pi.smul_apply, map_smul, map_smul, Pi.smul_apply, map_smul, smul_sub]

/-- Canonical linear embedding of `(w.f p).H` into `TgtTuple A.dummyData`. -/
def WeightedAtlasData.tgtMap {I : Context} {g : G I} (w : W g) {p : g.D.P}
    (A : WeightedAtlasData g p) :
    (w.f p).H →ₗ[ℝ] TgtTuple A.dummyData where
  toFun η :=
    (fun a y => A.tgtTriv a ((A.S.chart a).symm y)
        (w.form p η ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y))),
     fun e y => g.anchored p e.1.1 e.1.2 y
        (w.form p η (g.c.cyl p e.1.1 e.1.2 y)
          (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))))
  map_add' η₁ η₂ := by
    refine Prod.ext ?_ ?_
    · funext a y
      change A.tgtTriv a ((A.S.chart a).symm y)
          (w.form p (η₁ + η₂) ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y))) =
        A.tgtTriv a ((A.S.chart a).symm y)
          (w.form p η₁ ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y))) +
        A.tgtTriv a ((A.S.chart a).symm y)
          (w.form p η₂ ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y)))
      rw [map_add, Pi.add_apply, Pi.add_apply, map_add]
    · funext e y
      change g.anchored p e.1.1 e.1.2 y
          (w.form p (η₁ + η₂) (g.c.cyl p e.1.1 e.1.2 y)
            (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) =
        g.anchored p e.1.1 e.1.2 y
          (w.form p η₁ (g.c.cyl p e.1.1 e.1.2 y)
            (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) +
        g.anchored p e.1.1 e.1.2 y
          (w.form p η₂ (g.c.cyl p e.1.1 e.1.2 y)
            (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)))
      dsimp only [G.anchored]
      rw [map_add, Pi.add_apply, Pi.add_apply, map_add, map_add]
  map_smul' c η := by
    refine Prod.ext ?_ ?_
    · funext a y
      change A.tgtTriv a ((A.S.chart a).symm y)
          (w.form p (c • η) ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y))) =
        c • A.tgtTriv a ((A.S.chart a).symm y)
          (w.form p η ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y)))
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, map_smul]
    · funext e y
      change g.anchored p e.1.1 e.1.2 y
          (w.form p (c • η) (g.c.cyl p e.1.1 e.1.2 y)
            (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))) =
        c • g.anchored p e.1.1 e.1.2 y
          (w.form p η (g.c.cyl p e.1.1 e.1.2 y)
            (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)))
      dsimp only [G.anchored]
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul]

/-- Finite-dimensional bounded linear constraint cutting out `FrozenSubspace w p` in
`srcSections A.dummyData`. -/
structure WeightedCodimData {I : Context} {g : G I} (w : W g) {p : g.D.P}
    (A : WeightedAtlasData g p) : Type 1 where
  codimSpace : Type
  [codimNorm : NormedAddCommGroup codimSpace]
  [codimModule : NormedSpace ℝ codimSpace]
  [codimFinite : FiniteDimensional ℝ codimSpace]
  codimConstraint : SrcTuple A.dummyData →ₗ[ℝ] codimSpace
  codim_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ srcSections A.dummyData g.D.k g.D.δ (1 / 2),
    ‖codimConstraint s‖ ≤ C * srcNorm A.dummyData g.D.k s
  codim_ker : ∀ s ∈ srcSections A.dummyData g.D.k g.D.δ (1 / 2),
    codimConstraint s = 0 ↔
      ∃ ξ : ↥(FrozenSubspace w p), srcNorm A.dummyData g.D.k (s - A.srcMap w ξ) = 0

attribute [instance] WeightedCodimData.codimNorm WeightedCodimData.codimModule
  WeightedCodimData.codimFinite

/-- Core/end elliptic operators, bubble asymptotic limits, spectral data, admissibility, and
weak-equation realization of `(w.f p).D` on `FrozenSubspace w p`. -/
structure WeightedOperatorData {I : Context} {g : G I} (w : W g) {p : g.D.P}
    (A : WeightedAtlasData g p) : Type 1 where
  op : A.A → ChartFirstOrder (G.UnitFrame (I := I))
  endOp : NodeEnd g p → ChartFirstOrder (G.UnitFrame (I := I))
  endLimit : NodeEnd g p → EndLimit (G.UnitFrame (I := I))
  endJ : NodeEnd g p → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ
  endA : NodeEnd g p → OrbitOperator (EuclideanSpace ℝ (G.UnitFrame (I := I)))
  admissible : (A.toData op endOp endLimit endJ endA).Admissible g.D.k g.D.δ (1 / 2)
  weak_image : ∀ ξ : ↥(FrozenSubspace w p),
    IsWeakImage (A.toData op endOp endLimit endJ endA) g.D.δ (1 / 2)
      (A.srcMap w ξ) (A.tgtMap w ((w.f p).D ξ.1))

/-- Child 1: smooth separated atlas, bundle cocycles, and bubble cylindrical ends. -/
def NearbyWeightedAtlas : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), Nonempty (WeightedAtlasData g p)

/-- Child 2: weighted space membership, two-sided norm equivalences, and target surjectivity. -/
def NearbyWeightedSpaces : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ A : WeightedAtlasData g p,
      (∀ ξ, A.srcMap w ξ ∈ srcSections A.dummyData g.D.k g.D.δ (1 / 2)) ∧
      (∀ η, A.tgtMap w η ∈ tgtSections A.dummyData g.D.k g.D.δ (1 / 2)) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ξ,
        C₁ * ‖ξ.1‖ ≤ srcNorm A.dummyData g.D.k (A.srcMap w ξ) ∧
          srcNorm A.dummyData g.D.k (A.srcMap w ξ) ≤ C₂ * ‖ξ.1‖) ∧
      (∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧ ∀ η,
        C₃ * ‖η‖ ≤ tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) ∧
          tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (A.tgtMap w η) ≤ C₄ * ‖η‖) ∧
      (∀ t ∈ tgtSections A.dummyData g.D.k g.D.δ (1 / 2),
        ∃ η : (w.f p).H, tgtNorm A.dummyData g.D.k g.D.δ (1 / 2) (t - A.tgtMap w η) = 0)

/-- Child 3: finite-dimensional bounded source constraint cutting out `FrozenSubspace w p`. -/
def NearbyWeightedCodim : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ A : WeightedAtlasData g p, Nonempty (WeightedCodimData w A)

/-- Child 4: elliptic operators, bubble limits/spectrum, admissibility, and weak equation. -/
def NearbyWeightedOperator : Prop :=
  ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ A : WeightedAtlasData g p, Nonempty (WeightedOperatorData w A)

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
