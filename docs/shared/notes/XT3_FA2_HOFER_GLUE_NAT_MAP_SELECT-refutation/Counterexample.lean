import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalityMapSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

/-!
# Formal refutation of `FloerGluingKernelFamilySelection`

Card: `XT3_FA2_HOFER_GLUE_NAT_MAP_SELECT`
Spec: `src/ImplicitAtlas/Specs/Full/EL/FloerGluingNaturalityMapSplit.lean`

`FloerGluingKernelFamilySelection` asks to connect arbitrary kernel isomorphisms `κ₀` and `κ₁`
at the endpoints of transports `(t₁, t₂, t₃)` by a continuous `FloerGluingKernelFamily`, assuming
only `S₀.n₁ = S₁.n₁`, `S₀.n₂ = S₁.n₂`, and pointwise stabilizability along `t₁, t₂, t₃`.

This is false because `GL_n(ℝ)` has two connected components for `n ≥ 1`. More precisely, by
`FloerGluingDetFamilyNatural` (already proved in `DetFamily.Basic`), any `FloerGluingKernelFamily`
forces the endpoint gluing orientation isomorphisms `Φ₀, Φ₁` (uniquely determined by
`FloerGluingFormula` via `Formula.proved`) to satisfy
`Φ₁ (t₁.orientation h x₁ ⊗ₜ t₂.orientation h x₂) = t₃.orientation h (Φ₀ (x₁ ⊗ₜ x₂))`.
Taking `d₁ = d₀`, `S₁ = S₀` with `dim(stabilizedKernel d₀.glued.op S₀.L₃) = 1`, constant transports
`t₁, t₂, t₃`, and comparing `κ₁ = κ₀` against `κ₁ = -κ₀` yields `Φ₀ = -Φ₀`, contradiction.

Below we instantiate this cleanly on the 0-dimensional `FloerTarget` `E = B = M = Fin 0 → ℝ`
with `S₀.n₁ = 1`, `S₀.n₂ = 0`, where `stabilizedKernel d₀.glued.op S₀.L₃ ≃ ℝ` is 1-dimensional.
(The same obstruction holds on every symplectic target of any dimension once `dim K₃ ≥ 1`.)
-/

open scoped TensorProduct Manifold ContDiff Topology
open Filter MeasureTheory
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

noncomputable section

namespace CounterexampleSelect

/-- Zero-dimensional target model space `Fin 0 → ℝ`. -/
abbrev Z := Fin 0 → ℝ

private def zeroSymplectic : SymplecticStructure 𝓘(ℝ, Z) Z where
  manifold := inferInstance
  finite := inferInstance
  omega _ := 0
  skew _ _ _ := by
    simp only [LinearMap.zero_apply, neg_zero]
  nondegenerate _ v _ := Subsingleton.elim (α := Z) v 0
  smooth _ _ _ := by
    change ContDiffOn ℝ ∞ (fun _ : Z => (0 : ℝ)) _
    exact contDiffOn_const
  closed _ _ _ _ _ _ := by
    simp only [extDeriv, chartTwoForm, LinearMap.zero_apply, fderivWithin_const,
      ContinuousLinearMap.zero_apply, Pi.zero_apply, add_zero]

private def zeroTarget : FloerTarget where
  E := Z
  B := Z
  I := 𝓘(ℝ, Z)
  boundaryless := by
    ext x
    simp only [Set.mem_range, modelWithCornersSelf_coe, id_eq, exists_eq, Set.mem_univ]
  M := Z
  hausdorff := ⟨fun x y h => (h (Subsingleton.elim (α := Z) x y)).elim⟩
  compact := ⟨by
    rw [show (Set.univ : Set Z) = {0} by
      ext x
      simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
      exact Subsingleton.elim (α := Z) x 0]
    exact isCompact_singleton⟩
  σ := zeroSymplectic

private def z0 : zeroTarget.M := (0 : Z)

private theorem zeroM_eq (a b : zeroTarget.M) : a = b :=
  Subsingleton.elim (α := Z) a b

private theorem zeroE_eq (a b : zeroTarget.E) : a = b :=
  Subsingleton.elim (α := Z) a b

private theorem zeroTS_eq {x : zeroTarget.M} (a b : TangentSpace zeroTarget.I x) : a = b :=
  Subsingleton.elim (α := Z) a b

private theorem tangentBundle_eq (a b : TangentBundle zeroTarget.I zeroTarget.M) : a = b := by
  cases a with
  | mk x v =>
    cases b with
    | mk y w =>
      have hxy : x = y := zeroM_eq x y
      subst hxy
      congr 1
      exact zeroTS_eq v w

private def zeroEnd : FloerEnd zeroTarget where
  H _ _ := 0
  smoothH := contMDiff_const
  loop _ := z0
  smooth := contMDiff_const
  ode t := ⟨contMDiff_const.mdifferentiable le_top t, zeroTS_eq _ _⟩
  nondegenerate := by
    refine ⟨Set.univ, fun _ x => x, isOpen_univ, trivial, contMDiff_snd.contMDiffOn, ?_, ?_, rfl, ?_⟩
    · intro x _
      exact ⟨rfl, fun t _ => ⟨contMDiff_const.mdifferentiable le_top t, zeroTS_eq _ _⟩⟩
    · intro _ _
      rfl
    · intro v _
      exact zeroTS_eq v 0

private def zeroJ : AlmostComplexStructure zeroTarget.I zeroTarget.M where
  manifold := zeroTarget.σ.manifold
  finite := zeroTarget.σ.finite
  endo _ := 0
  sq _ v := zeroTS_eq _ _
  smooth _ _ := by
    letI := zeroTarget.σ.manifold
    change ContMDiff zeroTarget.I zeroTarget.I.tangent ∞
      (fun x : zeroTarget.M => (⟨x, (0 : TangentSpace zeroTarget.I x)⟩ :
        TangentBundle zeroTarget.I zeroTarget.M))
    have h0 : (fun x : zeroTarget.M => (⟨x, (0 : TangentSpace zeroTarget.I x)⟩ :
        TangentBundle zeroTarget.I zeroTarget.M)) =
        fun _ => (⟨z0, (0 : TangentSpace zeroTarget.I z0)⟩ :
          TangentBundle zeroTarget.I zeroTarget.M) := by
      funext x
      exact tangentBundle_eq _ _
    rw [h0]
    exact contMDiff_const

private theorem zeroJ_compat : zeroTarget.σ.IsCompatibleWith zeroJ := by
  refine ⟨?_, ?_⟩
  · intro _ v hv
    exact (hv (zeroTS_eq v 0)).elim
  · intro _ _ _
    simp only [zeroTarget, zeroSymplectic, LinearMap.zero_apply]

private def zeroPath : FloerCylinderPath zeroTarget zeroEnd zeroEnd where
  H _ _ _ := 0
  smoothH := contMDiff_const
  J _ := zeroJ
  smoothJ := by
    letI := zeroTarget.σ.manifold
    have h0 : (fun z : ℝ × TangentBundle zeroTarget.I zeroTarget.M =>
        (⟨z.2.1, (zeroJ).endo z.2.1 z.2.2⟩ : TangentBundle zeroTarget.I zeroTarget.M)) =
        fun _ => (⟨z0, (0 : TangentSpace zeroTarget.I z0)⟩ :
          TangentBundle zeroTarget.I zeroTarget.M) := by
      funext z
      exact tangentBundle_eq _ _
    dsimp only
    rw [h0]
    exact contMDiff_const
  compatible _ := zeroJ_compat
  minus := zeroJ
  plus := zeroJ
  atMinus := Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  atPlus := Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩

private theorem zeroEnd_avoids (δ : ℝ) : zeroEnd.avoids zeroJ δ := by
  intro n G u a hu _
  haveI hsubTS : Subsingleton (TangentSpace zeroTarget.I (zeroEnd.loop ((0 : ℝ) : FloerTime))) :=
    ⟨zeroTS_eq⟩
  haveI hsub : Subsingleton (EuclideanSpace ℝ (Fin n)) :=
    (G.frame 0).toEquiv.subsingleton
  have hu0 : u.val = 0 := Lp.ext (Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _)
  exact (hu hu0).elim

private theorem zeroPath_admissible : zeroPath.admissible 6 (1 / 2) :=
  ⟨le_rfl, by norm_num, by norm_num, zeroEnd_avoids (1 / 2), zeroEnd_avoids (1 / 2)⟩

private def zeroTube : FloerTube zeroEnd where
  n := 0
  frame t :=
    (ContinuousLinearEquiv.refl ℝ Z : (Fin 0 → ℝ) ≃L[ℝ] TangentSpace zeroTarget.I (zeroEnd.loop t))
  smoothFrame := by
    letI := zeroTarget.σ.manifold
    convert contMDiff_const (c := (⟨z0, (0 : TangentSpace zeroTarget.I z0)⟩ :
      TangentBundle zeroTarget.I zeroTarget.M)) using 1
    funext z
    exact tangentBundle_eq _ _
  dom _ := Set.univ
  image _ := Set.univ
  exp _ _ := z0
  log _ _ := 0
  openDom := isOpen_univ
  openImage := isOpen_univ
  zero _ := trivial
  center _ := rfl
  exp_log _ x _ := ⟨trivial, zeroM_eq z0 x⟩
  log_exp _ v _ := ⟨trivial, Subsingleton.elim 0 v⟩
  smoothExp := contMDiffOn_const
  smoothLog := contMDiffOn_const
  derivative _ v := Subsingleton.elim _ v

private def zeroMap : FloerCylinderMap zeroTarget zeroEnd zeroEnd where
  u := ContinuousMap.const _ z0
  negative W _ hW := Filter.Eventually.of_forall fun _ t => by
    have h := hW t
    convert h using 2
  positive W _ hW := Filter.Eventually.of_forall fun _ t => by
    have h := hW t
    convert h using 2

private theorem zeroMap_weighted : zeroMap.weighted 6 (1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro x V _ _ _ n e i
    haveI : Subsingleton zeroTarget.E := ⟨zeroE_eq⟩
    have hfr : Module.finrank ℝ (Fin n → ℝ) = 0 := by
      rw [← e.toLinearEquiv.finrank_eq]
      exact Module.finrank_zero_of_subsingleton
    rw [Module.finrank_fin_fun] at hfr
    exact Fin.elim0 (hfr ▸ i)
  · intro b
    cases b <;>
      refine ⟨zeroTube, 0, le_rfl, fun _ _ => trivial,
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩⟩ <;>
      · simp only [Finset.univ_eq_empty, Finset.sum_empty]
        exact ENNReal.zero_lt_top

private def zeroStage : FloerStage zeroTarget zeroEnd zeroEnd 6 (1 / 2) 0 where
  path := zeroPath
  small := zeroPath_admissible
  map := zeroMap
  weighted := zeroMap_weighted
  left _ _ := ⟨rfl, rfl⟩
  right _ _ := ⟨rfl, rfl⟩

private theorem exists_zeroDatum :
    Nonempty (FloerModelledDatum zeroTarget zeroEnd zeroEnd 6 (1 / 2)) := by
  let x := zeroStage.includeData.1
  obtain ⟨W, Y, instW, instSW, instY, instSY, A, hA⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.proved.1 x
  have hFred :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.proved.2.2.1 x W Y A hA
  obtain ⟨ms, mt, hmt⟩ := hA.2.2
  exact ⟨{
    R := 0
    stage := zeroStage
    W := W
    Y := Y
    instW := instW
    instSW := instSW
    instY := instY
    instSY := instSY
    completeW := hA.1
    completeY := hA.2.1
    op := A
    src := ms
    tgt := mt
    models := hmt
    fredholm := hFred }⟩

section WithDatum

variable (m : FloerModelledDatum zeroTarget zeroEnd zeroEnd 6 (1 / 2))

private theorem datum_subsingletonW : Subsingleton m.W := by
  haveI : Subsingleton zeroTarget.E := ⟨zeroE_eq⟩
  haveI : Subsingleton (FloerAlong m.stage.includeData.1.raw) := by
    change Subsingleton (PlaneCoord → zeroTarget.E)
    infer_instance
  exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.subsingleton_of_realization
    m.src.isRealization

private theorem datum_subsingletonY : Subsingleton m.Y := by
  haveI : Subsingleton zeroTarget.E := ⟨zeroE_eq⟩
  haveI : Subsingleton (FloerForms m.stage.includeData.1.raw) := by
    change Subsingleton (PlaneCoord → (PlaneCoord →L[ℝ] zeroTarget.E))
    infer_instance
  exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.subsingleton_of_realization
    m.tgt.isRealization

private def auxAdd10 : (Aux 1 × Aux 0) ≃ₗ[ℝ] Aux (1 + 0) where
  toFun p i := Fin.addCases p.1 p.2 i
  map_add' p q := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
    simp only [Fin.addCases_left, Pi.add_apply, Prod.fst_add]
  map_smul' c p := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
    simp only [Fin.addCases_left, Pi.smul_apply, Prod.smul_fst, RingHom.id_apply]
  invFun a := (fun i => a (Fin.castAdd 0 i), fun j => Fin.elim0 j)
  left_inv p := by
    ext i
    · simp only [Fin.addCases_left]
    · exact Fin.elim0 i
  right_inv a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => Fin.elim0 j) i
    simp only [Fin.addCases_left]

private def innerAux1 : Aux (1 + 0) →ₗ[ℝ] Aux (1 + 0) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => a 0 * b 0)
    (fun a₁ a₂ b => by simp only [Pi.add_apply, add_mul])
    (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun a b₁ b₂ => by simp only [Pi.add_apply, mul_add])
    (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm])

private def mkDiagram : FloerGluingDiagram m m where
  glued := m
  legal := by
    change m.stage.path.minus = m.stage.path.plus
    have hm : m.stage.path.minus.endo = m.stage.path.plus.endo := by
      funext x
      ext v
      exact zeroTS_eq _ _
    cases h1 : m.stage.path.minus
    cases h2 : m.stage.path.plus
    simp only [h1, h2] at hm
    subst hm
    rfl
  gluedClass := by
    unfold floerRelativeClass composeFloerClass
    change Quotient.mk _ m.stage.map.toLoopSpacePath =
      Quotient.mk _ (m.stage.map.toLoopSpacePath.trans m.stage.map.toLoopSpacePath)
    congr 1
    ext t s
    exact zeroM_eq _ _
  L2Sub := ⊤
  inner := 0
  inner_symm _ _ := rfl
  inner_nonneg _ := le_rfl
  inner_pos x := by
    haveI := datum_subsingletonW m
    exact ⟨fun _ => Subsingleton.elim x 0, fun _ => rfl⟩
  inner_l2 x z ξ ζ _ _ _ _ := by
    have h0 : (fun y : PlaneCoord =>
        m.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint m.stage.map y) (ξ y) (ζ y)) = fun _ => (0 : ℝ) := by
      funext y
      simp only [FloerCylinderInput.floerMetric, FloerStage.includeData,
        zeroTarget, zeroSymplectic, LinearMap.zero_apply]
    rw [h0]
    exact ⟨integrableOn_zero, by simp only [LinearMap.zero_apply, integral_zero]⟩
  shift := 0
  preglue := 0
  range_preglue_le := le_top
  preglue_rep _ _ _ _ _ _ := by
    obtain ⟨ξ₃, hξ₃⟩ := m.src.isRealization.exists_rep 0
    exact ⟨ξ₃, hξ₃, Filter.Eventually.of_forall fun _ => zeroE_eq _ _⟩

private def mkStab : FloerStabilization (mkDiagram m) where
  n₁ := 1
  n₂ := 0
  L₁ := 0
  L₂ := 0
  L₃ := 0
  surj₁ y := by
    haveI := datum_subsingletonY m
    exact ⟨0, Subsingleton.elim _ y⟩
  surj₂ y := by
    haveI := datum_subsingletonY m
    exact ⟨0, Subsingleton.elim _ y⟩
  surj₃ y := by
    haveI : Subsingleton (mkDiagram m).glued.Y := datum_subsingletonY m
    exact ⟨0, Subsingleton.elim _ y⟩
  away₁ _ := by
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep 0
    exact ⟨η, hη, 0, fun _ _ => ContinuousLinearMap.ext fun _ => zeroE_eq _ _⟩
  away₂ _ := by
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep 0
    exact ⟨η, hη, 0, fun _ _ => ContinuousLinearMap.ext fun _ => zeroE_eq _ _⟩
  away₃ _ := by
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep 0
    exact ⟨η, hη, 0, fun _ _ => ContinuousLinearMap.ext fun _ => zeroE_eq _ _⟩
  e := auxAdd10
  e_apply _ _ _ := rfl
  Λ_glued _ _ _ _ _ _ := by
    obtain ⟨η, hη⟩ := m.tgt.isRealization.exists_rep 0
    exact ⟨η, hη, Filter.Eventually.of_forall fun _ => ContinuousLinearMap.ext fun _ => zeroE_eq _ _⟩
  innerF := innerAux1
  innerF_symm a b := by
    change a 0 * b 0 = b 0 * a 0
    exact mul_comm _ _
  innerF_nonneg a := by
    change 0 ≤ a 0 * a 0
    exact mul_self_nonneg _
  innerF_pos a := by
    change a 0 * a 0 = 0 ↔ a = 0
    constructor
    · intro h
      have h0 : a 0 = 0 := mul_self_eq_zero.mp h
      funext i
      fin_cases i
      exact h0
    · intro h
      rw [h]
      simp only [Pi.zero_apply, mul_zero]
  kernel_le _ _ := trivial
  proj := LinearMap.id
  proj_mem _ := by
    haveI : Subsingleton (mkDiagram m).glued.Y := datum_subsingletonY m
    exact Subsingleton.elim _ _
  proj_ortho x k := by
    simp only [LinearMap.id_apply, sub_self, map_zero, LinearMap.zero_apply, add_zero, mkDiagram]

private def mkConj :
    Conjugation m.op
      (ContinuousLinearEquiv.refl ℝ m.W)
      (ContinuousLinearEquiv.refl ℝ m.Y) where
  ker :=
    { toFun := fun a => ⟨a.1, by haveI := datum_subsingletonY m; exact Subsingleton.elim _ _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ⟨a.1, by haveI := datum_subsingletonY m; exact Subsingleton.elim _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ker_apply _ := rfl
  coker :=
    { toFun := fun _ => 0
      map_add' := fun _ _ => (add_zero 0).symm
      map_smul' := fun _ _ => (smul_zero _).symm
      invFun := fun _ => 0
      left_inv := fun x => by
        haveI := datum_subsingletonY m
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
        rw [Subsingleton.elim y 0, map_zero]
      right_inv := fun x => by
        haveI := datum_subsingletonY m
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
        rw [Subsingleton.elim y 0, map_zero] }
  coker_apply y := by
    haveI := datum_subsingletonY m
    have hy : y = 0 := Subsingleton.elim y 0
    subst hy
    simp only [map_zero]
  fredholm := by
    have h : conjugated m.op
        (ContinuousLinearEquiv.refl ℝ m.W)
        (ContinuousLinearEquiv.refl ℝ m.Y) = m.op := by
      haveI := datum_subsingletonY m
      ext w
      exact Subsingleton.elim _ _
    rw [h]
    exact m.fredholm

private def mkDataFamily :
    FloerDataFamily m m m.W m.Y
      (ContinuousLinearEquiv.refl ℝ m.W)
      (ContinuousLinearEquiv.refl ℝ m.Y)
      (ContinuousLinearEquiv.refl ℝ m.W)
      (ContinuousLinearEquiv.refl ℝ m.Y)
      (fun _ => conjugated m.op
        (ContinuousLinearEquiv.refl ℝ m.W)
        (ContinuousLinearEquiv.refl ℝ m.Y)) where
  weight _ := 1 / 2
  continuous_weight := continuous_const
  weight_zero := rfl
  weight_one := rfl
  R := m.R
  stage _ := m.stage
  path_zero := rfl
  map_zero := rfl
  path_one := rfl
  map_one := rfl
  minWeight := 1 / 2
  minWeight_pos := by norm_num
  minWeight_le _ := le_rfl
  continuous_data := @continuous_const _ _ _ (TopologicalSpace.generateFrom _) _
  Ws _ := m.W
  Ys _ := m.Y
  src _ := m.src
  tgt _ := m.tgt
  op _ := m.op
  models _ := m.models
  Φ _ := ContinuousLinearEquiv.refl ℝ m.W
  Ψ _ := ContinuousLinearEquiv.refl ℝ m.Y
  srcTransport _ _ := ContinuousLinearEquiv.refl ℝ zeroTarget.E
  tgtTransport _ _ := ContinuousLinearEquiv.refl ℝ zeroTarget.E
  srcTransport_zero _ := rfl
  tgtTransport_zero _ := rfl
  continuous_srcTransport x₁ x₂ := by
    have h0 : (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord (T := zeroTarget) x₁ x₂
          (floerPoint m.stage.map z.2)
          (floerPoint m.stage.map z.2)
          ((ContinuousLinearEquiv.refl ℝ zeroTarget.E : zeroTarget.E →L[ℝ] zeroTarget.E))) =
        fun _ => (0 : zeroTarget.E →L[ℝ] zeroTarget.E) := by
      funext z
      exact ContinuousLinearMap.ext fun _ => zeroE_eq _ _
    rw [h0]
    exact continuousOn_const
  continuous_tgtTransport x₁ x₂ := by
    have h0 : (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord (T := zeroTarget) x₁ x₂
          (floerPoint m.stage.map z.2)
          (floerPoint m.stage.map z.2)
          ((ContinuousLinearEquiv.refl ℝ zeroTarget.E : zeroTarget.E →L[ℝ] zeroTarget.E))) =
        fun _ => (0 : zeroTarget.E →L[ℝ] zeroTarget.E) := by
      funext z
      exact ContinuousLinearMap.ext fun _ => zeroE_eq _ _
    rw [h0]
    exact continuousOn_const
  src_rep _ _ _ h := h
  tgt_rep _ _ _ h := h
  entry_rep _ _ h := h
  exit_rep _ _ h := h
  entry_rep' _ _ h := h
  exit_rep' _ _ h := h
  path_eq _ := by
    haveI := datum_subsingletonY m
    ext w
    exact Subsingleton.elim _ _

private def mkTransport : FloerTransport m m where
  W := m.W
  Y := m.Y
  entry := ContinuousLinearEquiv.refl ℝ m.W
  exit := ContinuousLinearEquiv.refl ℝ m.Y
  entry' := ContinuousLinearEquiv.refl ℝ m.W
  exit' := ContinuousLinearEquiv.refl ℝ m.Y
  conj := mkConj m
  conj' := mkConj m
  path := Path.refl
    (⟨conjugated m.op (ContinuousLinearEquiv.refl ℝ m.W) (ContinuousLinearEquiv.refl ℝ m.Y),
      (mkConj m).fredholm⟩ : Locus m.W m.Y)
  geometric := ⟨mkDataFamily m⟩

private def mkκPos :
    (stabilizedKernel m.op (mkStab m).L₁ ×
      stabilizedKernel m.op (mkStab m).L₂) ≃ₗ[ℝ]
      stabilizedKernel (mkDiagram m).glued.op (mkStab m).L₃ where
  toFun p := ⟨(auxAdd10 (p.1.1.1, p.2.1.1), 0),
    by haveI : Subsingleton (mkDiagram m).glued.Y := datum_subsingletonY m; exact Subsingleton.elim _ _⟩
  map_add' p q := by
    ext : 1
    exact Prod.ext (auxAdd10.map_add (p.1.1.1, p.2.1.1) (q.1.1.1, q.2.1.1))
      (add_zero (0 : (mkDiagram m).glued.W)).symm
  map_smul' c p := by
    ext : 1
    exact Prod.ext (auxAdd10.map_smul c (p.1.1.1, p.2.1.1))
      (smul_zero c : c • (0 : (mkDiagram m).glued.W) = 0).symm
  invFun q :=
    (⟨((auxAdd10.symm q.1.1).1, 0),
      by haveI := datum_subsingletonY m; exact Subsingleton.elim _ _⟩,
     ⟨((auxAdd10.symm q.1.1).2, 0),
      by haveI := datum_subsingletonY m; exact Subsingleton.elim _ _⟩)
  left_inv p := by
    haveI := datum_subsingletonW m
    have h := auxAdd10.symm_apply_apply (p.1.1.1, p.2.1.1)
    refine Prod.ext ?_ ?_
    · refine Subtype.ext ?_
      change ((auxAdd10.symm (auxAdd10 (p.1.1.1, p.2.1.1))).1, (0 : m.W)) = p.1.1
      rw [h]
      exact Prod.ext rfl (Subsingleton.elim _ _)
    · refine Subtype.ext ?_
      change ((auxAdd10.symm (auxAdd10 (p.1.1.1, p.2.1.1))).2, (0 : m.W)) = p.2.1
      rw [h]
      exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv q := by
    haveI : Subsingleton (mkDiagram m).glued.W := datum_subsingletonW m
    refine Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _))
    exact auxAdd10.apply_symm_apply q.1.1

private def mkκNeg :
    (stabilizedKernel m.op (mkStab m).L₁ ×
      stabilizedKernel m.op (mkStab m).L₂) ≃ₗ[ℝ]
      stabilizedKernel (mkDiagram m).glued.op (mkStab m).L₃ :=
  (mkκPos m).trans (LinearEquiv.neg ℝ)

private theorem finrank_ker3 :
    Module.finrank ℝ (stabilizedKernel (mkDiagram m).glued.op (mkStab m).L₃) = 1 := by
  haveI : Subsingleton (mkDiagram m).glued.W := datum_subsingletonW m
  haveI : Subsingleton (mkDiagram m).glued.Y := datum_subsingletonY m
  let e : stabilizedKernel (mkDiagram m).glued.op (mkStab m).L₃ ≃ₗ[ℝ] Aux (1 + 0) :=
    { toFun := fun q => q.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => ⟨(a, 0), Subsingleton.elim _ _⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun _ => rfl }
  rw [e.finrank_eq]
  exact Module.finrank_fin_fun ℝ

private theorem joinedFrame_κNeg
    (k₁ : DetFrame.Frame (stabilizedKernel m.op (mkStab m).L₁))
    (k₂ : DetFrame.Frame (stabilizedKernel m.op (mkStab m).L₂)) :
    (joinedFrame (mkκNeg m) k₁ k₂).det (joinedFrame (mkκPos m) k₁ k₂) = -1 := by
  let bPos := joinedFrame (mkκPos m) k₁ k₂
  let bNeg := joinedFrame (mkκNeg m) k₁ k₂
  have hfr : Module.finrank ℝ (stabilizedKernel (mkDiagram m).glued.op (mkStab m).L₃) = 1 :=
    finrank_ker3 m
  let j : Fin (Module.finrank ℝ (stabilizedKernel (mkDiagram m).glued.op (mkStab m).L₃)) :=
    ⟨0, by rw [hfr]; exact Nat.zero_lt_one⟩
  have hneg : ∀ i, bNeg i = -bPos i := fun i => by
    simp only [bPos, bNeg, joinedFrame, mkκNeg, Basis.reindex_apply, Basis.map_apply,
      LinearEquiv.trans_apply, LinearEquiv.neg_apply]
  have hupd : (bPos : Fin _ → _) = Function.update (bNeg : Fin _ → _) j (-bNeg j) := by
    funext i
    have hi : i.val < 1 := hfr ▸ i.isLt
    have hij : i = j := Fin.ext (by change i.val = 0; omega)
    subst hij
    simp only [Function.update_self, hneg j, neg_neg]
  change bNeg.det bPos = -1
  rw [hupd, bNeg.det.map_update_neg, Function.update_eq_self, Basis.det_self]

set_option maxHeartbeats 800000 in
private theorem formula_neg
    (Φ₀ : (m.orientation ⊗[ℤ] m.orientation) ≃ₗ[ℤ] (mkDiagram m).glued.orientation)
    (hΦ₀ : FloerGluingFormula (mkDiagram m) (mkStab m) (mkκPos m) Φ₀) :
    FloerGluingFormula (mkDiagram m) (mkStab m) (mkκNeg m) (Φ₀.trans (LinearEquiv.neg ℤ)) := by
  intro k₁ f₁ k₂ f₂ x₁ x₂
  have hdet : (joinedFrame (mkκNeg m) k₁ k₂).det (joinedFrame (mkκPos m) k₁ k₂) = -1 :=
    joinedFrame_κNeg m k₁ k₂
  let vPos : determinantModel (mkDiagram m).glued.op :=
    (stabilizationScalar (mkDiagram m).glued.op (mkDiagram m).glued.fredholm
      (mkStab m).L₃ (mkStab m).surj₃
      (joinedFrame (mkκPos m) k₁ k₂) (joinedFrame (mkStab m).e f₁ f₂)).symm 1
  have hv :
      (stabilizationScalar (mkDiagram m).glued.op (mkDiagram m).glued.fredholm
        (mkStab m).L₃ (mkStab m).surj₃
        (joinedFrame (mkκNeg m) k₁ k₂) (joinedFrame (mkStab m).e f₁ f₂)).symm 1 = -vPos := by
    rw [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.stabilizationScalar_symm_one_frameChange
      (mkDiagram m).glued.op (mkDiagram m).glued.fredholm (mkStab m).L₃ (mkStab m).surj₃
      (joinedFrame (mkκPos m) k₁ k₂) (joinedFrame (mkκNeg m) k₁ k₂)
      (joinedFrame (mkStab m).e f₁ f₂) (joinedFrame (mkStab m).e f₁ f₂)]
    rw [hdet, Basis.det_self, mul_one, inv_neg, inv_one]
    exact neg_one_smul ℝ vPos
  rw [hv]
  have hval : ((Φ₀.trans (LinearEquiv.neg ℤ)) (x₁ ⊗ₜ[ℤ] x₂)).val (-vPos) =
      (Φ₀ (x₁ ⊗ₜ[ℤ] x₂)).val vPos := by
    change -((Φ₀ (x₁ ⊗ₜ[ℤ] x₂)).val (-vPos)) = _
    rw [(Φ₀ (x₁ ⊗ₜ[ℤ] x₂)).property.2, neg_neg]
  rw [hval]
  exact hΦ₀ k₁ f₁ k₂ f₂ x₁ x₂

end WithDatum

set_option maxHeartbeats 800000 in
private theorem refute_from_datum
    (m : FloerModelledDatum zeroTarget zeroEnd zeroEnd 6 (1 / 2))
    (hSel : FloerGluingKernelFamilySelection) : False := by
  let d := mkDiagram m
  let S := mkStab m
  let t := mkTransport m
  haveI : Subsingleton t.Y := datum_subsingletonY m
  have hp₁ : FloerPathPointwiseStabilizable t S.n₁ :=
    fun _ => ⟨0, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  have hp₂ : FloerPathPointwiseStabilizable t S.n₂ :=
    fun _ => ⟨0, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  have hp₃ : FloerPathPointwiseStabilizable t (S.n₁ + S.n₂) :=
    fun _ => ⟨0, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  obtain ⟨FPos⟩ := hSel d S (mkκPos m) d S (mkκPos m) t t t rfl rfl hp₁ hp₂ hp₃
  obtain ⟨FNeg⟩ := hSel d S (mkκPos m) d S (mkκNeg m) t t t rfl rfl hp₁ hp₂ hp₃
  obtain ⟨Φ₀, hΦ₀, _⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.proved
      d S (mkκPos m)
  have hΦNeg := formula_neg m Φ₀ hΦ₀
  obtain ⟨hPath, _, _⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.determinantFamilyAnalysis.2.2.2
  have hNatPos :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily.proved
      hPath d S (mkκPos m) d S (mkκPos m) t t t FPos Φ₀ Φ₀ hΦ₀ hΦ₀
  have hNatNeg :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily.proved
      hPath d S (mkκPos m) d S (mkκNeg m) t t t FNeg Φ₀ (Φ₀.trans (LinearEquiv.neg ℤ)) hΦ₀ hΦNeg
  haveI : FiniteDimensional ℝ (stabilizedKernel m.op S.L₁) :=
    stabilized_finite m.op S.L₁ m.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m.op S.L₂) :=
    stabilized_finite m.op S.L₂ m.fredholm
  haveI : Module.Free ℝ (stabilizedKernel m.op S.L₁) := Module.Free.of_divisionRing _ _
  haveI : Module.Free ℝ (stabilizedKernel m.op S.L₂) := Module.Free.of_divisionRing _ _
  let k₁ : DetFrame.Frame (stabilizedKernel m.op S.L₁) := Module.finBasis ℝ _
  let f₁ : DetFrame.Frame (Aux S.n₁) := Module.finBasis ℝ _
  let k₂ : DetFrame.Frame (stabilizedKernel m.op S.L₂) := Module.finBasis ℝ _
  let f₂ : DetFrame.Frame (Aux S.n₂) := Module.finBasis ℝ _
  have hfr : Module.finrank ℝ (determinantModel m.op) = 1 :=
    (stabilizationScalar m.op m.fredholm S.L₁ S.surj₁ k₁ f₁).finrank_eq.trans
      (Module.finrank_self ℝ)
  haveI : FiniteDimensional ℝ (determinantModel m.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; exact one_pos)
  let v₁ : determinantModel m.op :=
    (stabilizationScalar m.op m.fredholm S.L₁ S.surj₁ k₁ f₁).symm 1
  have hv₁ : v₁ ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by
      simpa [v₁] using congrArg
        (stabilizationScalar m.op m.fredholm S.L₁ S.surj₁ k₁ f₁) h0
    norm_num at h1
  let g : m.orientation := (orientationEvalEquiv hfr v₁ hv₁).symm 1
  have hg₁ : g.val v₁ = 1 := by
    change orientationEval v₁ ((orientationEvalEquiv hfr v₁ hv₁).symm 1) = 1
    exact (orientationEvalEquiv hfr v₁ hv₁).apply_symm_apply 1
  let v₂ : determinantModel m.op :=
    (stabilizationScalar m.op m.fredholm S.L₂ S.surj₂ k₂ f₂).symm 1
  have hv₂ : v₂ ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by
      simpa [v₂] using congrArg
        (stabilizationScalar m.op m.fredholm S.L₂ S.surj₂ k₂ f₂) h0
    norm_num at h1
  have hg₂ : g.val v₂ ≠ 0 := by
    intro h0
    have h0' : orientationEvalEquiv hfr v₂ hv₂ g = orientationEvalEquiv hfr v₂ hv₂ 0 := by
      rw [LinearEquiv.map_zero]
      exact h0
    have hg0 : g = 0 := (orientationEvalEquiv hfr v₂ hv₂).injective h0'
    rw [hg0] at hg₁
    exact one_ne_zero hg₁.symm
  let x₁ : m.orientation := (t.orientation hPath).symm g
  have hx₁ : t.orientation hPath x₁ = g :=
    (t.orientation hPath).apply_symm_apply g
  have heq : Φ₀ (g ⊗ₜ[ℤ] g) = -Φ₀ (g ⊗ₜ[ℤ] g) := by
    have h1 := hNatPos x₁ x₁
    have h2 := hNatNeg x₁ x₁
    rw [hx₁] at h1 h2
    exact h1.trans h2.symm
  let v₃ : determinantModel d.glued.op :=
    (stabilizationScalar d.glued.op d.glued.fredholm
      S.L₃ S.surj₃ (joinedFrame (mkκPos m) k₁ k₂) (joinedFrame S.e f₁ f₂)).symm 1
  have hval_zero : ((Φ₀ (g ⊗ₜ[ℤ] g)).val v₃ : ℝ) = 0 := by
    have hz : (Φ₀ (g ⊗ₜ[ℤ] g)).val v₃ = -((Φ₀ (g ⊗ₜ[ℤ] g)).val v₃) := by
      simpa only [NegMemClass.coe_neg, Pi.neg_apply] using
        congrArg (fun u : d.glued.orientation => u.val v₃) heq
    have hz0 : (Φ₀ (g ⊗ₜ[ℤ] g)).val v₃ = 0 := by omega
    simp only [hz0, Int.cast_zero]
  have hform := hΦ₀ k₁ f₁ k₂ f₂ g g
  change ((Φ₀ (g ⊗ₜ[ℤ] g)).val v₃ : ℝ) =
    (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m.op S.L₁) + S.n₁) * S.n₂) *
      ((g.val v₁ : ℝ) * (g.val v₂ : ℝ)) at hform
  rw [hval_zero, hg₁, Int.cast_one] at hform
  have hne : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel m.op S.L₁) + S.n₁) * S.n₂) *
      ((1 : ℝ) * (g.val v₂ : ℝ)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero one_ne_zero ?_)
    exact_mod_cast hg₂
  exact hne hform.symm

theorem not_floerGluingKernelFamilySelection : ¬ FloerGluingKernelFamilySelection := by
  intro hSel
  obtain ⟨m⟩ := exists_zeroDatum
  exact refute_from_datum m hSel

end CounterexampleSelect
