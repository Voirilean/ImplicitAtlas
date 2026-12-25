import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

/-!
# Chart independence of the local operator `∇^{0,1}` (Pardon B.4)

The local operators `localOperator a` of a `CompactNormalizedBundle` are the local expressions of
one operator from sections of `V` to sections of `Ω^{0,1} ⊗ V`.

* `localOperator_transform` is the pointwise transformation law: it only needs the two local
  expressions to be differentiable at the point and related by the transition matrix near it.
* `eqOn_of_compatible` upgrades the almost-everywhere compatibility of continuous local
  expressions to an identity on the whole (open) overlap.
* `localOperator_transform_of_compatible` combines both for `C¹` compatible families, which is the
  form needed for Sobolev representatives.
* `localOperators_compatible` is the statement for smooth compatible families.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

open ImplicitAtlas.Full.EL MeasureTheory
open scoped Topology Matrix

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The derivative of `z ↦ g z *ᵥ s z`. -/
theorem fderiv_mulVec (g : PlaneCoord → ι → ι → ℝ) (s : PlaneCoord → ι → ℝ) (y v : PlaneCoord)
    (hg : DifferentiableAt ℝ g y) (hs : DifferentiableAt ℝ s y) :
    DifferentiableAt ℝ (fun z => (Matrix.of (g z)) *ᵥ (s z)) y ∧
      fderiv ℝ (fun z => (Matrix.of (g z)) *ᵥ (s z)) y v =
        (Matrix.of (fderiv ℝ g y v)) *ᵥ (s y) + (Matrix.of (g y)) *ᵥ (fderiv ℝ s y v) := by
  have hg1 : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y := fun i j =>
    differentiableAt_pi.mp (differentiableAt_pi.mp hg i) j
  have hs1 : ∀ j, DifferentiableAt ℝ (fun z => s z j) y := fun j => differentiableAt_pi.mp hs j
  have hprod : ∀ i j, DifferentiableAt ℝ (fun z => g z i j * s z j) y := fun i j =>
    (hg1 i j).mul (hs1 j)
  have hsum : ∀ i, DifferentiableAt ℝ (fun z => ∑ j, g z i j * s z j) y := fun i =>
    DifferentiableAt.sum fun j _ => hprod i j
  have hfun : (fun z => (Matrix.of (g z)) *ᵥ (s z)) = fun z i => ∑ j, g z i j * s z j := rfl
  have hdiff : DifferentiableAt ℝ (fun z i => ∑ j, g z i j * s z j) y :=
    differentiableAt_pi.mpr hsum
  refine ⟨hfun ▸ hdiff, ?_⟩
  rw [hfun]
  ext i
  have h1 : fderiv ℝ (fun z i => ∑ j, g z i j * s z j) y v i =
      fderiv ℝ (fun z => ∑ j, g z i j * s z j) y v := by
    rw [fderiv_pi hsum]
    rfl
  have h2 : fderiv ℝ (fun z => ∑ j, g z i j * s z j) y v =
      ∑ j, (g y i j * fderiv ℝ s y v j + s y j * fderiv ℝ g y v i j) := by
    rw [fderiv_sum (fun j _ => hprod i j), ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_mul (hg1 i j) (hs1 j)]
    have e1 : fderiv ℝ (fun z => s z j) y v = fderiv ℝ s y v j := by
      rw [fderiv_pi (fun k => hs1 k)]
      rfl
    have e2 : fderiv ℝ (fun z => g z i j) y v = fderiv ℝ g y v i j := by
      have hgi : ∀ k, DifferentiableAt ℝ (fun z => g z k) y := fun k =>
        differentiableAt_pi.mp hg k
      rw [fderiv_pi hgi]
      change _ = fderiv ℝ (fun z => g z i) y v j
      rw [fderiv_pi (fun k => hg1 i k)]
      rfl
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      smul_eq_mul, e1, e2]
  rw [h1, h2, Pi.add_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The plane vector `v` in the coordinate basis. -/
theorem eq_planeDir_sum (v : PlaneCoord) : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir]

omit [Fintype A] in
/-- The covariant derivative is linear in the direction. -/
theorem covariantDeriv_planeDir {S : ChartSystem Surf A} {T : BundleCocycle S ι}
    (Γ : BundleConnection S T) (a : A) (s : PlaneCoord → ι → ℝ) (y v : PlaneCoord) :
    Γ.covariantDeriv a s y v =
      v 0 • Γ.covariantDeriv a s y (planeDir 0) +
        v 1 • Γ.covariantDeriv a s y (planeDir 1) := by
  have h : fderiv ℝ s y v =
      v 0 • fderiv ℝ s y (planeDir 0) + v 1 • fderiv ℝ s y (planeDir 1) := by
    conv_lhs => rw [eq_planeDir_sum v]
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul]
  have e0 : ∑ d : Fin 2, (planeDir 0) d • Γ.gamma a y d = Γ.gamma a y 0 := by
    simp [Fin.sum_univ_two, planeDir]
  have e1 : ∑ d : Fin 2, (planeDir 1) d • Γ.gamma a y d = Γ.gamma a y 1 := by
    simp [Fin.sum_univ_two, planeDir]
  unfold BundleConnection.covariantDeriv
  rw [h, e0, e1, Fin.sum_univ_two, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.smul_mulVec_assoc]
  module

theorem change_differentiableAt (B : CompactNormalizedBundle Surf A ι) {a b : A} {y : PlaneCoord}
    (hy : y ∈ B.S.overlap a b) : DifferentiableAt ℝ (B.S.change a b) y :=
  ((B.smoothAtlas 1 a b).contDiffAt ((B.hasOpenOverlaps a b).mem_nhds hy)).differentiableAt
    le_rfl

theorem trans_differentiableAt (B : CompactNormalizedBundle Surf A ι) {a b : A} {y : PlaneCoord}
    (hy : y ∈ B.S.overlap a b) :
    DifferentiableAt ℝ (fun z => fun i j => B.T.trans a b ((B.S.chart a).symm z) i j) y :=
  ((B.smoothT 1 a b).contDiffAt ((B.hasOpenOverlaps a b).mem_nhds hy)).differentiableAt le_rfl

/-- **The covariant derivative is chart independent**:
`∇_b (g s_a) (dφ v) = g ∇_a s_a (v)`. -/
theorem covariantDeriv_transform (B : CompactNormalizedBundle Surf A ι) {a b : A}
    {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) (sa sb : PlaneCoord → ι → ℝ)
    (ha : DifferentiableAt ℝ sa y) (hb : DifferentiableAt ℝ sb (B.S.change a b y))
    (h : ∀ᶠ z in 𝓝 y, sb (B.S.change a b z) =
      (B.T.trans a b ((B.S.chart a).symm z)) *ᵥ (sa z)) (v : PlaneCoord) :
    B.Γ.covariantDeriv b sb (B.S.change a b y) (fderiv ℝ (B.S.change a b) y v) =
      (B.T.trans a b ((B.S.chart a).symm y)) *ᵥ (B.Γ.covariantDeriv a sa y v) := by
  set g : PlaneCoord → ι → ι → ℝ := fun z => fun i j => B.T.trans a b ((B.S.chart a).symm z) i j
    with hg
  have hφ := change_differentiableAt B hy
  have hgd : DifferentiableAt ℝ g y := trans_differentiableAt B hy
  have hmul := fderiv_mulVec g sa y v hgd ha
  have hcomp : fderiv ℝ sb (B.S.change a b y) (fderiv ℝ (B.S.change a b) y v) =
      fderiv ℝ (fun z => sb (B.S.change a b z)) y v := by
    have := fderiv_comp y hb hφ
    change _ = fderiv ℝ (sb ∘ B.S.change a b) y v
    rw [this]
    rfl
  have heq : fderiv ℝ (fun z => sb (B.S.change a b z)) y =
      fderiv ℝ (fun z => (Matrix.of (g z)) *ᵥ (sa z)) y := Filter.EventuallyEq.fderiv_eq h
  have hval : sb (B.S.change a b y) = (B.T.trans a b ((B.S.chart a).symm y)) *ᵥ (sa y) :=
    h.self_of_nhds
  have htr : (∑ d : Fin 2, (fderiv ℝ (B.S.change a b) y v) d •
        B.Γ.gamma b (B.S.change a b y) d) * B.T.trans a b ((B.S.chart a).symm y) =
      B.T.trans a b ((B.S.chart a).symm y) * (∑ d : Fin 2, v d • B.Γ.gamma a y d) -
        Matrix.of (fderiv ℝ g y v) := B.Γ.transformation a b y hy v
  unfold BundleConnection.covariantDeriv
  rw [hcomp, heq, hmul.2, hval, Matrix.mulVec_mulVec, htr, Matrix.sub_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hgy : Matrix.of (g y) = B.T.trans a b ((B.S.chart a).symm y) := rfl
  rw [hgy]
  abel

/-- **Pointwise transformation law of `∇^{0,1}`.** -/
theorem localOperator_transform (B : CompactNormalizedBundle Surf A ι) {a b : A}
    {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) (sa sb : PlaneCoord → ι → ℝ)
    (ha : DifferentiableAt ℝ sa y) (hb : DifferentiableAt ℝ sb (B.S.change a b y))
    (h : ∀ᶠ z in 𝓝 y, sb (B.S.change a b z) =
      (B.T.trans a b ((B.S.chart a).symm z)) *ᵥ (sa z)) :
    (B.localOperator b).applySmooth sb (B.S.change a b y) =
      (B.F.trans a b ((B.S.chart a).symm y)) *ᵥ ((B.localOperator a).applySmooth sa y) := by
  have hsrc : y ∈ (B.S.chart a).target ∧ (B.S.chart a).symm y ∈ (B.S.chart b).source := hy
  set x := (B.S.chart a).symm y with hx
  have hxa : x ∈ (B.S.chart a).source := (B.S.chart a).map_target hsrc.1
  have hxb : x ∈ (B.S.chart b).source := hsrc.2
  have hφy : B.S.change a b y ∈ (B.S.chart b).target := (B.S.chart b).map_source hxb
  set g := B.T.trans a b x with hg
  set Ja := B.J.J a y with hJa
  set Jb := B.J.J b (B.S.change a b y) with hJb
  set c0 := (fderiv ℝ (B.S.change a b) y (planeDir 0)) 0 with hc0
  set c1 := (fderiv ℝ (B.S.change a b) y (planeDir 0)) 1 with hc1
  have hCR := B.holomorphicAtlas a b y hy
  have hcomm : g * Ja = Jb * g := B.J.commute a b y hy
  have hJ2 : Jb * Jb = -1 := B.J.sq b _ hφy
  have hcocycle : (c0 • (1 : Matrix ι ι ℝ) - c1 • Jb) * B.F.trans a b x = g :=
    B.zeroOne a b y hy
  set N0 := B.Γ.covariantDeriv b sb (B.S.change a b y) (planeDir 0) with hN0
  set N1 := B.Γ.covariantDeriv b sb (B.S.change a b y) (planeDir 1) with hN1
  set M0 := B.Γ.covariantDeriv a sa y (planeDir 0) with hM0
  set M1 := B.Γ.covariantDeriv a sa y (planeDir 1) with hM1
  have h0 : g *ᵥ M0 = c0 • N0 + c1 • N1 := by
    rw [hg, hM0, ← covariantDeriv_transform B hy sa sb ha hb h (planeDir 0),
      covariantDeriv_planeDir]
  have h1 : g *ᵥ M1 = (-c1) • N0 + c0 • N1 := by
    rw [hg, hM1, ← covariantDeriv_transform B hy sa sb ha hb h (planeDir 1),
      covariantDeriv_planeDir, hCR.1, hCR.2]
  -- `g` is invertible, hence so is `c0 - c1 J_b`
  have hinv : g * B.T.trans b a x = 1 := by
    rw [hg, B.T.trans_comp b a b x hxb hxa hxb, B.T.trans_self b x hxb]
  set P := c0 • (1 : Matrix ι ι ℝ) - c1 • Jb with hP
  have hPr : P * (B.F.trans a b x * B.T.trans b a x) = 1 := by
    rw [← Matrix.mul_assoc, hcocycle, hinv]
  have hPl : (B.F.trans a b x * B.T.trans b a x) * P = 1 := Matrix.mul_eq_one_comm.mp hPr
  have hPinj : Function.Injective P.mulVec := by
    intro u w huw
    have := congrArg (B.F.trans a b x * B.T.trans b a x).mulVec huw
    simpa only [Matrix.mulVec_mulVec, hPl, Matrix.one_mulVec] using this
  apply hPinj
  have hPF : P *ᵥ (B.F.trans a b x *ᵥ ((B.localOperator a).applySmooth sa y)) =
      g *ᵥ ((B.localOperator a).applySmooth sa y) := by
    rw [Matrix.mulVec_mulVec, hcocycle]
  rw [hPF, B.localOperator_applySmooth, B.localOperator_applySmooth]
  simp only [zeroOneProjection]
  rw [← hJa, ← hJb, ← hN0, ← hN1, ← hM0, ← hM1, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_add g, Matrix.mulVec_mulVec M1 g, hcomm, ← Matrix.mulVec_mulVec M1 Jb,
    h0, h1]
  congr 1
  have hJJ : Jb *ᵥ (Jb *ᵥ N1) = -N1 := by
    rw [Matrix.mulVec_mulVec, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hP, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hJJ]
  module

/-- Continuous local expressions of a compatible family satisfy the transformation law on the
whole overlap, not only almost everywhere. -/
theorem eqOn_of_compatible (B : CompactNormalizedBundle Surf A ι) (T' : BundleCocycle B.S ι)
    (s : SectionFamily A ι) (hs : IsCompatibleFamily B.S T' s) (a b : A)
    (hT : ContinuousOn (fun y => fun i j => T'.trans a b ((B.S.chart a).symm y) i j)
      (B.S.overlap a b))
    (hsa : ContinuousOn (s a) (B.S.chart a).target)
    (hsb : ContinuousOn (s b) (B.S.chart b).target) :
    Set.EqOn (fun y => s b (B.S.change a b y))
      (fun y => (T'.trans a b ((B.S.chart a).symm y)) *ᵥ (s a y)) (B.S.overlap a b) := by
  have hsub : B.S.overlap a b ⊆ (B.S.chart a).target := fun y hy => hy.1
  have hmaps : Set.MapsTo (B.S.change a b) (B.S.overlap a b) (B.S.chart b).target :=
    fun y hy => (B.S.chart b).map_source hy.2
  have hφ : ContinuousOn (B.S.change a b) (B.S.overlap a b) :=
    (B.smoothAtlas 0 a b).continuousOn
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (hs a b) (B.hasOpenOverlaps a b)
    (hsb.comp hφ hmaps) ?_
  refine continuousOn_pi.mpr fun i => ?_
  have : (fun y => ((T'.trans a b ((B.S.chart a).symm y)) *ᵥ (s a y)) i) =
      fun y => ∑ j, T'.trans a b ((B.S.chart a).symm y) i j * s a y j := rfl
  rw [this]
  exact continuousOn_finset_sum _ fun j _ =>
    (continuousOn_pi.mp (continuousOn_pi.mp hT i) j).mul
      (continuousOn_pi.mp (hsa.mono hsub) j)

/-- The transformation law of `∇^{0,1}` for a compatible family with `C¹` local expressions
(for instance the continuous representatives of a Sobolev section of high order). -/
theorem localOperator_transform_of_compatible (B : CompactNormalizedBundle Surf A ι)
    (s : SectionFamily A ι) (hs : IsCompatibleFamily B.S B.T s)
    (hC : ∀ a, ContDiffOn ℝ 1 (s a) (B.S.chart a).target) (a b : A) {y : PlaneCoord}
    (hy : y ∈ B.S.overlap a b) :
    (B.localOperator b).applySmooth (s b) (B.S.change a b y) =
      (B.F.trans a b ((B.S.chart a).symm y)) *ᵥ ((B.localOperator a).applySmooth (s a) y) := by
  have hya : y ∈ (B.S.chart a).target := hy.1
  have hyb : B.S.change a b y ∈ (B.S.chart b).target := (B.S.chart b).map_source hy.2
  have hda : DifferentiableAt ℝ (s a) y :=
    ((hC a).contDiffAt ((B.S.isOpen_target a).mem_nhds hya)).differentiableAt le_rfl
  have hdb : DifferentiableAt ℝ (s b) (B.S.change a b y) :=
    ((hC b).contDiffAt ((B.S.isOpen_target b).mem_nhds hyb)).differentiableAt le_rfl
  have heq := eqOn_of_compatible B B.T s hs a b (B.smoothT 0 a b).continuousOn
    (hC a).continuousOn (hC b).continuousOn
  exact localOperator_transform B hy (s a) (s b) hda hdb
    (heq.eventuallyEq_of_mem ((B.hasOpenOverlaps a b).mem_nhds hy))

variable (Surf A ι) in
/-- **The local operators `∇^{0,1}` are compatible** (Pardon B.4). -/
theorem localOperators_compatible (B : CompactNormalizedBundle Surf A ι) :
    LocalOperatorsCompatible B := by
  intro s hs hC a b
  refine (ae_restrict_iff' (B.hasOpenOverlaps a b).measurableSet).mpr
    (Filter.Eventually.of_forall fun y hy => ?_)
  exact localOperator_transform_of_compatible B s hs (fun c => hC 1 c) a b hy

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

end
