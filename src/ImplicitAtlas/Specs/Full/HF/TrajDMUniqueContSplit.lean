import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueSplit

/-!
# Flat 4-way split contract for `XT3_HF_TRAJ_DM_UNIQUE_CONT`

Decomposes `CrossRatioContinuityStep` (continuity of `canonicalCrossRatioPt ∘ P.total`
on a genus-0 `CurvePatch` without `CurvePatchHolomorphic`) into four independent steps:

1. `IsothermalFibreChartsStep` (`XT3_HF_TRAJ_DM_UNIQUE_CONT_ISOTHERMAL`):
   local continuous families of fibrewise `j`-holomorphic injective disc parametrizations
   around smooth points of `P.T`.
2. `SmoothLocusLimitStep` (`XT3_HF_TRAJ_DM_UNIQUE_CONT_SMOOTH`):
   normal-family subsequential continuous convergence on `P.F.smoothLocus` to a holomorphic
   limit sending the 3 marks to `(0, 1, ∞)`.
3. `NodeExtensionStep` (`XT3_HF_TRAJ_DM_UNIQUE_CONT_NODE`):
   node-neck oscillation control, continuous extension across nodes, removable singularity
   on `N₀`, and convergence along all sequences `z k → z₀`.
4. `HurwitzUniqueMedianStep` (`XT3_HF_TRAJ_DM_UNIQUE_CONT_HURWITZ`):
   Hurwitz/Rouché verification of the unique median component condition of `IsThreeMarkMap`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit

namespace ImplicitAtlas.Full.HF.TrajDMUniqueContSplit

/-- A local continuous family of fibrewise `j`-holomorphic injective disc parametrizations
around a smooth point `p₀ ∈ P.F.fibre b₀ ∩ P.F.smoothLocus`, equipped with a continuous local
fibre coordinate `coord` on an open neighborhood `W` of `p₀` in `P.T`. -/
structure IsothermalFibreChart {n : ℕ} (P : DM.CurvePatch 0 n) (b₀ : P.B) (p₀ : P.T) where
  U : Set P.B
  isOpen_U : IsOpen U
  mem_U : b₀ ∈ U
  r : ℝ
  hr : 0 < r
  Φ : P.B → ℂ → P.T
  continuousOn_Φ : ContinuousOn (fun q : P.B × ℂ => Φ q.1 q.2) (U ×ˢ Metric.ball 0 r)
  center : Φ b₀ 0 = p₀
  proj_eq : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r, P.F.proj (Φ b w) = b
  smooth_mem : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r,
    Φ b w ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)
  lift : ∀ b, ℂ → (P.obj b).val.curve.N
  lift_eq : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r,
    (P.realise b ((P.obj b).val.curve.ν (lift b w))).val = Φ b w
  lift_hol : ∀ b ∈ U, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (lift b) (Metric.ball 0 r)
  lift_inj : ∀ b ∈ U, Set.InjOn (lift b) (Metric.ball 0 r)
  W : Set P.T
  isOpen_W : IsOpen W
  mem_W : p₀ ∈ W
  coord : P.T → ℂ
  continuousOn_coord : ContinuousOn coord W
  coord_center : coord p₀ = 0
  mapsTo_W : ∀ z ∈ W,
    P.F.proj z ∈ U ∧ coord z ∈ Metric.ball (0 : ℂ) r ∧ Φ (P.F.proj z) (coord z) = z

/-- Child 1 (`XT3_HF_TRAJ_DM_UNIQUE_CONT_ISOTHERMAL`): existence of isothermal fibre charts
around every smooth point of a genus-0 `CurvePatch` (from `P.geom.smooth_j` and
`P.geom.compatible`, without assuming `CurvePatchHolomorphic`). -/
def IsothermalFibreChartsStep : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (P : DM.CurvePatch 0 n) (b₀ : P.B) (p₀ : P.T),
    P.F.proj p₀ = b₀ →
    p₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) →
    Nonempty (IsothermalFibreChart P b₀ p₀)

/-- Smooth-locus continuous convergence of `canonicalCrossRatioPt ∘ P.total` along a base
sequence `b k → b₀` to a fibre map `f_sm : P.F.fibre b₀ → AN.RiemannSphere` that is
holomorphic away from branch points and sends the 3 marked points to `(0, 1, ∞)`. -/
def SmoothLocusLimit (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B) (f_sm : P.F.fibre b₀ → AN.RiemannSphere) : Prop :=
  (∀ (z : ℕ → P.T) (z₀ : P.T) (hz₀ : P.F.proj z₀ = b₀),
    z₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) →
    (∀ k, P.F.proj (z k) = b k) →
    Tendsto z atTop (𝓝 z₀) →
    Tendsto (fun k => canonicalCrossRatioPt hEU n hn t (P.total (z k))) atTop
      (𝓝 (f_sm ⟨z₀, hz₀⟩))) ∧
  ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
    (fun x => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x)))
    ((P.obj b₀).val.curve.branchPoints)ᶜ ∧
  f_sm ⟨P.F.mark t.1.1 b₀, P.F.mark_section t.1.1 b₀⟩ = OnePoint.some 0 ∧
  f_sm ⟨P.F.mark t.1.2.1 b₀, P.F.mark_section t.1.2.1 b₀⟩ = OnePoint.some 1 ∧
  f_sm ⟨P.F.mark t.1.2.2 b₀, P.F.mark_section t.1.2.2 b₀⟩ = OnePoint.infty

/-- Child 2 (`XT3_HF_TRAJ_DM_UNIQUE_CONT_SMOOTH`): given isothermal fibre charts, every
convergent base sequence `b k → b₀` admits a subsequence along which `canonicalCrossRatioPt`
converges continuously on the smooth locus to a holomorphic map sending the 3 marks to
`(0, 1, ∞)`. -/
def SmoothLocusLimitStep : Prop :=
  IsothermalFibreChartsStep →
  ∀ (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B),
    Tendsto b atTop (𝓝 b₀) →
    ∃ (φ : ℕ → ℕ) (f_sm : P.F.fibre b₀ → AN.RiemannSphere),
      StrictMono φ ∧ SmoothLocusLimit hEU n hn P t b₀ (b ∘ φ) f_sm

/-- Child 3 (`XT3_HF_TRAJ_DM_UNIQUE_CONT_NODE`): given isothermal fibre charts and a
smooth-locus limit `f_sm` along `b k → b₀`, `f_sm` extends continuously across all nodes to
a map `f : (P.obj b₀).val.curve.C → AN.RiemannSphere` whose normalization pullback is globally
holomorphic, and `canonicalCrossRatioPt ∘ P.total` converges to `f` along every convergent
sequence `z k → z₀` (including sequences converging to nodes). -/
def NodeExtensionStep : Prop :=
  IsothermalFibreChartsStep →
  ∀ (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B),
    Tendsto b atTop (𝓝 b₀) →
    ∀ (f_sm : P.F.fibre b₀ → AN.RiemannSphere),
      SmoothLocusLimit hEU n hn P t b₀ b f_sm →
      ∃ f : (P.obj b₀).val.curve.C → AN.RiemannSphere,
        Continuous f ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ (P.obj b₀).val.curve.ν) ∧
        (∀ x : (P.obj b₀).val.curve.C,
          (P.realise b₀ x).val ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) →
          f x = f_sm (P.realise b₀ x)) ∧
        (∀ (z : ℕ → P.T) (z₀ : P.T) (hz₀ : P.F.proj z₀ = b₀),
          (∀ k, P.F.proj (z k) = b k) →
          Tendsto z atTop (𝓝 z₀) →
          Tendsto (fun k => canonicalCrossRatioPt hEU n hn t (P.total (z k))) atTop
            (𝓝 (f ((P.realise b₀).symm ⟨z₀, hz₀⟩))))

/-- Child 4 (`XT3_HF_TRAJ_DM_UNIQUE_CONT_HURWITZ`): given isothermal fibre charts, any
continuous fibre map `f` with globally holomorphic normalization pullback, mark values
`(0, 1, ∞)`, and smooth-locus convergence from `canonicalCrossRatioPt` along `b k → b₀`
satisfies the unique-median-component injectivity/constancy condition of `IsThreeMarkMap`. -/
def HurwitzUniqueMedianStep : Prop :=
  IsothermalFibreChartsStep →
  ∀ (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B),
    Tendsto b atTop (𝓝 b₀) →
    ∀ (f : (P.obj b₀).val.curve.C → AN.RiemannSphere),
      Continuous f →
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ (P.obj b₀).val.curve.ν) →
      f ((P.obj b₀).val.mark t.1.1) = OnePoint.some 0 →
      f ((P.obj b₀).val.mark t.1.2.1) = OnePoint.some 1 →
      f ((P.obj b₀).val.mark t.1.2.2) = OnePoint.infty →
      SmoothLocusLimit hEU n hn P t b₀ b (fun y => f ((P.realise b₀).symm y)) →
      ∃! K : ConnectedComponents (P.obj b₀).val.curve.N,
        Set.InjOn (f ∘ (P.obj b₀).val.curve.ν) {x | ConnectedComponents.mk x = K} ∧
        ∀ K' : ConnectedComponents (P.obj b₀).val.curve.N, K' ≠ K →
          ∀ x y : (P.obj b₀).val.curve.N,
            ConnectedComponents.mk x = K' → ConnectedComponents.mk y = K' →
            f ((P.obj b₀).val.curve.ν x) = f ((P.obj b₀).val.curve.ν y)

end ImplicitAtlas.Full.HF.TrajDMUniqueContSplit
