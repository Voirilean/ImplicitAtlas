import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.CircleManifold
import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit

/-!
# Closed Symplectic Graph Target `(M_big, J_big)` for Floer Trajectories

Constructs the fixed closed symplectic manifold
`XBig X n := X × (CircleL (2π) × CircleL 4) × (TParam n × TParam n)`
with symplectic form `ω_big = ω_X ⊕ K ω_{T²} ⊕ ω_{T^{2n}}` and tame almost complex structure
`J_big` lifting the Floer equation (10.2.1) along the smooth Morse flow `morseFlowParam`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

/-! ### Helper lemmas for product manifolds and `unitCircleToAngle` -/

theorem unitCircleToAngle_symm_mk (t : ℝ) :
    AN.unitCircleToAngle.symm (t : AN.AngleCircle) = ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
  apply AN.unitCircleToAngle.injective
  rw [AddEquiv.apply_symm_apply, AN.unitCircleToAngle_mk]
  congr 1
  field_simp [Real.pi_ne_zero]

private def t2Space_of_normed {E : Type} [NormedAddCommGroup E] : T2Space E :=
  ⟨fun x y hxy => by
    have hr : 0 < dist x y / 2 := half_pos (dist_pos.mpr hxy)
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hr, Metric.mem_ball_self hr,
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 : dist z x < dist x y / 2 := Metric.mem_ball.mp hzx
    have h2 : dist z y < dist x y / 2 := Metric.mem_ball.mp hzy
    have h3 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at h3
    linarith⟩

/-- Product `ChartedSpace` with plain product model `H₁ × H₂` (defeq to `ModelProd H₁ H₂`). -/
def chartedSpaceProd {H₁ H₂ M₁ M₂ : Type}
    [TopologicalSpace H₁] [TopologicalSpace H₂]
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    [ChartedSpace H₁ M₁] [ChartedSpace H₂ M₂] : ChartedSpace (H₁ × H₂) (M₁ × M₂) :=
  prodChartedSpace H₁ M₁ H₂ M₂

theorem isManifold_prod_self {E₁ E₂ X₁ X₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace X₁] [ChartedSpace E₁ X₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace X₂] [ChartedSpace E₂ X₂]
    {k : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E₁) k X₁] [IsManifold 𝓘(ℝ, E₂) k X₂] :
    letI : ChartedSpace (E₁ × E₂) (X₁ × X₂) := chartedSpaceProd
    IsManifold 𝓘(ℝ, E₁ × E₂) k (X₁ × X₂) := by
  letI : ChartedSpace (E₁ × E₂) (X₁ × X₂) := chartedSpaceProd
  have h : IsManifold (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) k (X₁ × X₂) := IsManifold.prod X₁ X₂
  rw [← modelWithCornersSelf_prod] at h
  exact h

theorem hasMFDerivAt_prodMap {E₁ E₂ X₁ X₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace X₁] [ChartedSpace E₁ X₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace X₂] [ChartedSpace E₂ X₂]
    {f₁ : E₁ → X₁} {f₂ : E₂ → X₂} {y₁ : E₁} {y₂ : E₂}
    {L₁ : E₁ →L[ℝ] E₁} {L₂ : E₂ →L[ℝ] E₂}
    (h₁ : HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) f₁ y₁ L₁)
    (h₂ : HasMFDerivAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) f₂ y₂ L₂) :
    letI : ChartedSpace (E₁ × E₂) (X₁ × X₂) := chartedSpaceProd
    HasMFDerivAt 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁ × E₂) (Prod.map f₁ f₂) (y₁, y₂) (L₁.prodMap L₂) := by
  letI : ChartedSpace (E₁ × E₂) (X₁ × X₂) := chartedSpaceProd
  refine ⟨h₁.1.prodMap h₂.1, ?_⟩
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hf₁ : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) y₁ f₁) L₁ y₁ := by
    have := h₁.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
  have hf₂ : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) y₂ f₂) L₂ y₂ := by
    have := h₂.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
  have hfun : writtenInExtChartAt 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁ × E₂) (y₁, y₂) (Prod.map f₁ f₂) =
      Prod.map (writtenInExtChartAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) y₁ f₁)
        (writtenInExtChartAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) y₂ f₂) := by
    ext ⟨a, b⟩ <;> rfl
  rw [hfun]
  exact (hf₁.comp (y₁, y₂) (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt).prod
    (hf₂.comp (y₁, y₂) (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt)

private theorem differentiableAt_extChartAt_comp_symm {E₁ X₁ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace X₁] [ChartedSpace E₁ X₁]
    [IsManifold 𝓘(ℝ, E₁) ∞ X₁] (x y z : X₁)
    (hzx : z ∈ (chartAt E₁ x).source) (hzy : z ∈ (chartAt E₁ y).source) :
    DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E₁) y ∘ (extChartAt 𝓘(ℝ, E₁) x).symm)
      (extChartAt 𝓘(ℝ, E₁) x z) := by
  have hz1x : z ∈ (extChartAt 𝓘(ℝ, E₁) x).source := by rwa [extChartAt_source]
  have h1 : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (extChartAt 𝓘(ℝ, E₁) x).symm
      (extChartAt 𝓘(ℝ, E₁) x z) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E₁)) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E₁)) x).mem_nhds ((extChartAt 𝓘(ℝ, E₁) x).map_source hz1x))
  have h2 : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (extChartAt 𝓘(ℝ, E₁) y)
      ((extChartAt 𝓘(ℝ, E₁) x).symm (extChartAt 𝓘(ℝ, E₁) x z)) := by
    rw [(extChartAt 𝓘(ℝ, E₁) x).left_inv hz1x]
    exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E₁)) (n := ∞) (x := y)).contMDiffAt
      ((chartAt E₁ y).open_source.mem_nhds hzy)
  exact ((h2.comp _ h1).mdifferentiableAt (by simp)).differentiableAt

theorem tangentCoordChange_prod_self {E₁ E₂ X₁ X₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace X₁] [ChartedSpace E₁ X₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace X₂] [ChartedSpace E₂ X₂]
    [IsManifold 𝓘(ℝ, E₁) ∞ X₁] [IsManifold 𝓘(ℝ, E₂) ∞ X₂]
    (x y z : X₁ × X₂)
    (hzx1 : z.1 ∈ (chartAt E₁ x.1).source) (hzx2 : z.2 ∈ (chartAt E₂ x.2).source)
    (hzy1 : z.1 ∈ (chartAt E₁ y.1).source) (hzy2 : z.2 ∈ (chartAt E₂ y.2).source) :
    letI : ChartedSpace (E₁ × E₂) (X₁ × X₂) := chartedSpaceProd
    letI : IsManifold 𝓘(ℝ, E₁ × E₂) ∞ (X₁ × X₂) := isManifold_prod_self
    letI : IsManifold 𝓘(ℝ, E₁ × E₂) 1 (X₁ × X₂) := IsManifold.of_le (n := ∞) (by simp)
    tangentCoordChange 𝓘(ℝ, E₁ × E₂) x y z =
      (tangentCoordChange 𝓘(ℝ, E₁) x.1 y.1 z.1).prodMap
        (tangentCoordChange 𝓘(ℝ, E₂) x.2 y.2 z.2) := by
  letI : ChartedSpace (E₁ × E₂) (X₁ × X₂) := chartedSpaceProd
  letI : IsManifold 𝓘(ℝ, E₁ × E₂) ∞ (X₁ × X₂) := isManifold_prod_self
  letI : IsManifold 𝓘(ℝ, E₁ × E₂) 1 (X₁ × X₂) := IsManifold.of_le (n := ∞) (by simp)
  have hd1 := differentiableAt_extChartAt_comp_symm x.1 y.1 z.1 hzx1 hzy1
  have hd2 := differentiableAt_extChartAt_comp_symm x.2 y.2 z.2 hzx2 hzy2
  simp only [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hfun : (extChartAt 𝓘(ℝ, E₁ × E₂) y ∘ (extChartAt 𝓘(ℝ, E₁ × E₂) x).symm) =
      Prod.map (extChartAt 𝓘(ℝ, E₁) y.1 ∘ (extChartAt 𝓘(ℝ, E₁) x.1).symm)
        (extChartAt 𝓘(ℝ, E₂) y.2 ∘ (extChartAt 𝓘(ℝ, E₂) x.2).symm) := by
    ext ⟨a, b⟩ <;> rfl
  rw [hfun]
  exact ((hd1.hasFDerivAt.comp (extChartAt 𝓘(ℝ, E₁) x.1 z.1, extChartAt 𝓘(ℝ, E₂) x.2 z.2)
    (ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt).prod
    (hd2.hasFDerivAt.comp (extChartAt 𝓘(ℝ, E₁) x.1 z.1, extChartAt 𝓘(ℝ, E₂) x.2 z.2)
      (ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt)).fderiv

/-! ### Target space `XBig`, model `EBig`, and projections -/

abbrev TorusS : Type := CircleL (2 * Real.pi) × CircleL 4
abbrev ParamTorus (n : ℕ) : Type := TParam n × TParam n
abbrev XBig (X : Type) (n : ℕ) : Type := X × TorusS × ParamTorus n
abbrev EBig (E : Type) (n : ℕ) : Type := E × (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))

instance chartedSpace_torusS : ChartedSpace (ℝ × ℝ) TorusS :=
  chartedSpaceProd

instance chartedSpace_paramTorus (n : ℕ) :
    ChartedSpace ((Fin n → ℝ) × (Fin n → ℝ)) (ParamTorus n) :=
  chartedSpaceProd

instance chartedSpace_torusParam (n : ℕ) :
    ChartedSpace ((ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) (TorusS × ParamTorus n) :=
  chartedSpaceProd

instance chartedSpace_xBig {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [ChartedSpace E X] (n : ℕ) : ChartedSpace (EBig E n) (XBig X n) :=
  chartedSpaceProd

instance isManifold_torusS : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ TorusS :=
  isManifold_prod_self

instance isManifold_paramTorus (n : ℕ) :
    IsManifold 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞ (ParamTorus n) :=
  isManifold_prod_self

theorem tangentCoordChange_torusS (x y z : TorusS)
    (hzx : z ∈ (chartAt (ℝ × ℝ) x).source) (hzy : z ∈ (chartAt (ℝ × ℝ) y).source) :
    tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x y z = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [tangentCoordChange_prod_self x y z hzx.1 hzx.2 hzy.1 hzy.2,
    CircleL.tangentCoordChange_eq_id x.1 y.1 z.1 hzx.1 hzy.1,
    CircleL.tangentCoordChange_eq_id x.2 y.2 z.2 hzx.2 hzy.2]
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl

theorem tangentCoordChange_tParam {n : ℕ} (x y z : TParam n)
    (hzx : z ∈ (chartAt (Fin n → ℝ) x).source) (hzy : z ∈ (chartAt (Fin n → ℝ) y).source) :
    tangentCoordChange 𝓘(ℝ, Fin n → ℝ) x y z = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  obtain ⟨a, ha⟩ := TParam.chartAt_eq_chartPi x
  obtain ⟨b, hb⟩ := TParam.chartAt_eq_chartPi y
  have hmem : extChartAt 𝓘(ℝ, Fin n → ℝ) x z ∈ ((TParam.chartPi a).symm.trans (TParam.chartPi b)).source := by
    refine ⟨?_, ?_⟩
    · simp only [extChartAt, ha, PartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.comp_def, id_eq]
      exact (TParam.chartPi a).map_source (by rwa [← ha])
    · change (fun k => CircleL.proj (extChartAt 𝓘(ℝ, Fin n → ℝ) x z k)) ∈ (TParam.chartPi b).source
      have hleft : (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm (extChartAt 𝓘(ℝ, Fin n → ℝ) x z) = z :=
        (extChartAt 𝓘(ℝ, Fin n → ℝ) x).left_inv (by rwa [extChartAt_source])
      rw [TParam.extChartAt_symm_eq_proj] at hleft
      rw [hleft, ← hb]
      exact hzy
  obtain ⟨v, hev⟩ := TParam.chartPi_transition_eventuallyEq a b (extChartAt 𝓘(ℝ, Fin n → ℝ) x z) hmem
  have hfun : (extChartAt 𝓘(ℝ, Fin n → ℝ) y ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm) =
      fun α => TParam.chartPi b ((TParam.chartPi a).symm α) := by
    ext α k
    simp only [extChartAt, ha, hb, Function.comp_def, PartialHomeomorph.extend_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      id_eq]
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    hev.fderiv_eq]
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) (extChartAt 𝓘(ℝ, Fin n → ℝ) x z)).add
    (hasFDerivAt_const v (extChartAt 𝓘(ℝ, Fin n → ℝ) x z))
  rw [add_zero] at h1
  exact h1.fderiv

theorem tangentCoordChange_paramTorus {n : ℕ} (x y z : ParamTorus n)
    (hzx : z ∈ (chartAt ((Fin n → ℝ) × (Fin n → ℝ)) x).source)
    (hzy : z ∈ (chartAt ((Fin n → ℝ) × (Fin n → ℝ)) y).source) :
    tangentCoordChange 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) x y z =
      ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := by
  rw [tangentCoordChange_prod_self x y z hzx.1 hzx.2 hzy.1 hzy.2,
    tangentCoordChange_tParam x.1 y.1 z.1 hzx.1 hzy.1,
    tangentCoordChange_tParam x.2 y.2 z.2 hzx.2 hzy.2]
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; rfl

section TargetSpace

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]

def isManifold_xBig (M : GW.ClosedSymplectic E X) (n : ℕ) :
    IsManifold 𝓘(ℝ, EBig E n) ∞ (XBig X n) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  letI : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) ∞ (TorusS × ParamTorus n) :=
    isManifold_prod_self
  exact isManifold_prod_self

def compact_xBig (M : GW.ClosedSymplectic E X) (n : ℕ) : CompactSpace (XBig X n) := by
  letI : CompactSpace X := M.compact
  infer_instance

def t2_xBig (M : GW.ClosedSymplectic E X) (n : ℕ) : T2Space (XBig X n) := by
  letI : T2Space X := M.hausdorff
  infer_instance

/-- Canonical embedding of `(x, t, s, θ)` into `XBig X n`. -/
def mkPoint {n : ℕ} (x : X) (t : AN.AngleCircle) (s : ℝ) (θ : TParam n) : XBig X n :=
  (x, (CircleL.mk t, CircleL.proj s), (θ, fun _ => CircleL.proj 0))

def projX {n : ℕ} (q : XBig X n) : X := q.1
def projAngle {n : ℕ} (q : XBig X n) : AN.AngleCircle := q.2.1.1.val
def projParam {n : ℕ} (q : XBig X n) : TParam n := q.2.2.1

theorem mkPoint_cont (n : ℕ) :
    Continuous (fun q : X × AN.AngleCircle × ℝ × TParam n =>
      mkPoint q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine continuous_fst.prod_mk ?_
  refine ((((CircleL.toAddCircleHomeo (2 * Real.pi)).symm.continuous.comp
      (continuous_fst.comp continuous_snd)).prod_mk
    (CircleL.continuous_proj.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).prod_mk ?_
  exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).prod_mk continuous_const

theorem projX_smooth (M : GW.ClosedSymplectic E X) (n : ℕ) :
    letI := isManifold_xBig M n
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, EBig E n) 𝓘(ℝ, E) ∞ (projX (X := X) (n := n)) := by
  letI := M.symp.manifold
  letI : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) ∞ (TorusS × ParamTorus n) :=
    isManifold_prod_self
  have h : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))) 𝓘(ℝ, E) ∞
      (Prod.fst : XBig X n → X) := contMDiff_fst
  rw [modelWithCornersSelf_prod] at h
  exact h

omit [TopologicalSpace X] in
theorem projX_mkPoint {n : ℕ} (x : X) (t : AN.AngleCircle) (s : ℝ) (θ : TParam n) :
    projX (mkPoint x t s θ) = x := rfl

theorem projAngle_cont (n : ℕ) : Continuous (projAngle (X := X) (n := n)) :=
  (CircleL.toAddCircleHomeo (2 * Real.pi)).continuous.comp
    (continuous_fst.comp (continuous_fst.comp continuous_snd))

omit [TopologicalSpace X] in
theorem projAngle_mkPoint {n : ℕ} (x : X) (t : AN.AngleCircle) (s : ℝ) (θ : TParam n) :
    projAngle (mkPoint x t s θ) = t := rfl

theorem projParam_cont (n : ℕ) : Continuous (projParam (X := X) (n := n)) :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)

omit [TopologicalSpace X] in
theorem projParam_mkPoint {n : ℕ} (x : X) (t : AN.AngleCircle) (s : ℝ) (θ : TParam n) :
    projParam (mkPoint x t s θ) = θ := rfl

omit [TopologicalSpace X] in
theorem mkPoint_inj {n : ℕ} (x₁ x₂ : X) (t₁ t₂ : AN.AngleCircle) (s₁ s₂ : ℝ) (θ₁ θ₂ : TParam n)
    (hs₁ : |s₁| < 1) (hs₂ : |s₂| < 1)
    (h : mkPoint x₁ t₁ s₁ θ₁ = mkPoint x₂ t₂ s₂ θ₂) :
    x₁ = x₂ ∧ t₁ = t₂ ∧ s₁ = s₂ ∧ θ₁ = θ₂ := by
  have hx : x₁ = x₂ := congrArg projX h
  have ht : t₁ = t₂ := congrArg projAngle h
  have hθ : θ₁ = θ₂ := congrArg projParam h
  have hs_proj : (CircleL.proj s₁ : CircleL 4) = CircleL.proj s₂ :=
    congrArg (fun q => q.2.1.2) h
  have hs1_mem : s₁ ∈ Ico (-2 : ℝ) (-2 + 4) := by
    have := abs_lt.mp hs₁; exact ⟨by linarith, by linarith⟩
  have hs2_mem : s₂ ∈ Ico (-2 : ℝ) (-2 + 4) := by
    have := abs_lt.mp hs₂; exact ⟨by linarith, by linarith⟩
  exact ⟨hx, ht, CircleL.proj_injective_on_Ico hs1_mem hs2_mem hs_proj, hθ⟩

private theorem extChartAt_xBig_target_fst {n : ℕ} (q : XBig X n) {y : EBig E n}
    (hy : y ∈ (extChartAt 𝓘(ℝ, EBig E n) q).target) :
    y.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).target := by
  simp only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id,
    ModelWithCorners.range_eq_univ, inter_univ] at hy ⊢
  exact hy.1

private theorem extChartAt_xBig_source_fst {n : ℕ} (q : XBig X n) {p : XBig X n}
    (hp : p ∈ (extChartAt 𝓘(ℝ, EBig E n) q).source) :
    p.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).source := by
  rw [extChartAt_source] at hp ⊢
  exact hp.1

/-! ### Symplectic form `omegaBig` and `ClosedSymplectic` structure -/

/-- Product symplectic 2-form `ω_X ⊕ K (ds ∧ dt) ⊕ ∑ dθ_j ∧ dθ'_j` on `XBig X n`. -/
def omegaBig (M : GW.ClosedSymplectic E X) (n : ℕ) (K : ℝ) (q : XBig X n) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EBig E n) q) :=
  LinearMap.mk₂ ℝ
    (fun v w =>
      M.symp.omega q.1 v.1 w.1 +
      K * (v.2.1.2 * w.2.1.1 - v.2.1.1 * w.2.1.2) +
      ∑ j : Fin n, (v.2.2.1 j * w.2.2.2 j - v.2.2.2 j * w.2.2.1 j))
    (fun v₁ v₂ w => by
      change M.symp.omega q.1 (v₁.1 + v₂.1) w.1 +
          K * ((v₁.2.1.2 + v₂.2.1.2) * w.2.1.1 - (v₁.2.1.1 + v₂.2.1.1) * w.2.1.2) +
          ∑ j : Fin n, ((v₁.2.2.1 j + v₂.2.2.1 j) * w.2.2.2 j - (v₁.2.2.2 j + v₂.2.2.2 j) * w.2.2.1 j) = _
      rw [map_add, LinearMap.add_apply]
      have hsum : ∑ j : Fin n,
          ((v₁.2.2.1 j + v₂.2.2.1 j) * w.2.2.2 j - (v₁.2.2.2 j + v₂.2.2.2 j) * w.2.2.1 j) =
          (∑ j : Fin n, (v₁.2.2.1 j * w.2.2.2 j - v₁.2.2.2 j * w.2.2.1 j)) +
          (∑ j : Fin n, (v₂.2.2.1 j * w.2.2.2 j - v₂.2.2.2 j * w.2.2.1 j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [hsum]; ring)
    (fun c v w => by
      change M.symp.omega q.1 (c • v.1) w.1 +
          K * ((c * v.2.1.2) * w.2.1.1 - (c * v.2.1.1) * w.2.1.2) +
          ∑ j : Fin n, ((c * v.2.2.1 j) * w.2.2.2 j - (c * v.2.2.2 j) * w.2.2.1 j) = _
      rw [map_smul, LinearMap.smul_apply]
      have hsum : ∑ j : Fin n, ((c * v.2.2.1 j) * w.2.2.2 j - (c * v.2.2.2 j) * w.2.2.1 j) =
          c * ∑ j : Fin n, (v.2.2.1 j * w.2.2.2 j - v.2.2.2 j * w.2.2.1 j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [hsum]; simp only [smul_eq_mul]; ring)
    (fun v w₁ w₂ => by
      change M.symp.omega q.1 v.1 (w₁.1 + w₂.1) +
          K * (v.2.1.2 * (w₁.2.1.1 + w₂.2.1.1) - v.2.1.1 * (w₁.2.1.2 + w₂.2.1.2)) +
          ∑ j : Fin n, (v.2.2.1 j * (w₁.2.2.2 j + w₂.2.2.2 j) - v.2.2.2 j * (w₁.2.2.1 j + w₂.2.2.1 j)) = _
      rw [map_add]
      have hsum : ∑ j : Fin n,
          (v.2.2.1 j * (w₁.2.2.2 j + w₂.2.2.2 j) - v.2.2.2 j * (w₁.2.2.1 j + w₂.2.2.1 j)) =
          (∑ j : Fin n, (v.2.2.1 j * w₁.2.2.2 j - v.2.2.2 j * w₁.2.2.1 j)) +
          (∑ j : Fin n, (v.2.2.1 j * w₂.2.2.2 j - v.2.2.2 j * w₂.2.2.1 j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [hsum]; ring)
    (fun c v w => by
      change M.symp.omega q.1 v.1 (c • w.1) +
          K * (v.2.1.2 * (c * w.2.1.1) - v.2.1.1 * (c * w.2.1.2)) +
          ∑ j : Fin n, (v.2.2.1 j * (c * w.2.2.2 j) - v.2.2.2 j * (c * w.2.2.1 j)) = _
      rw [map_smul]
      have hsum : ∑ j : Fin n, (v.2.2.1 j * (c * w.2.2.2 j) - v.2.2.2 j * (c * w.2.2.1 j)) =
          c * ∑ j : Fin n, (v.2.2.1 j * w.2.2.2 j - v.2.2.2 j * w.2.2.1 j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [hsum]; simp only [smul_eq_mul]; ring)

theorem mfderivWithin_extChartAt_symm_xBig (M : GW.ClosedSymplectic E X) (n : ℕ)
    (q : XBig X n) {y : EBig E n} (hy : y ∈ (extChartAt 𝓘(ℝ, EBig E n) q).target)
    (v : EBig E n) :
    mfderivWithin 𝓘(ℝ, EBig E n) 𝓘(ℝ, EBig E n) (extChartAt 𝓘(ℝ, EBig E n) q).symm
      (extChartAt 𝓘(ℝ, EBig E n) q).target y v =
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q.1).symm
        (extChartAt 𝓘(ℝ, E) q.1).target y.1 v.1, v.2.1, v.2.2) := by
  letI := M.symp.manifold
  letI := isManifold_xBig M n
  have hy1 : y.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).target := extChartAt_xBig_target_fst q hy
  have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q.1).symm y.1 :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) q.1).contMDiffAt
      ((isOpen_extChartAt_target q.1).mem_nhds hy1)).mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q.1).symm y.1
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q.1).symm y.1) := hmd1.hasMFDerivAt
  have hT : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (Prod.map (CircleL.proj (L := 2 * Real.pi)) (CircleL.proj (L := 4))) y.2.1
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)) :=
    hasMFDerivAt_prodMap (CircleL.hasMFDerivAt_proj y.2.1.1) (CircleL.hasMFDerivAt_proj y.2.1.2)
  have hP : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      (Prod.map (fun α : Fin n → ℝ => (fun k => CircleL.proj (α k) : TParam n))
        (fun α : Fin n → ℝ => (fun k => CircleL.proj (α k) : TParam n))) y.2.2
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))) :=
    hasMFDerivAt_prodMap (TParam.hasMFDerivAt_projPi y.2.2.1) (TParam.hasMFDerivAt_projPi y.2.2.2)
  have hTP := hasMFDerivAt_prodMap hT hP
  have hAll := hasMFDerivAt_prodMap h1 hTP
  have hfun : (fun z : EBig E n => (extChartAt 𝓘(ℝ, EBig E n) q).symm z) =
      Prod.map (extChartAt 𝓘(ℝ, E) q.1).symm
        (Prod.map (Prod.map (CircleL.proj (L := 2 * Real.pi)) (CircleL.proj (L := 4)))
          (Prod.map (fun α : Fin n → ℝ => (fun k => CircleL.proj (α k) : TParam n))
            (fun α : Fin n → ℝ => (fun k => CircleL.proj (α k) : TParam n)))) := by
    funext z
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · exact CircleL.extChartAt_symm_eq_proj q.2.1.1 z.2.1.1
    · exact CircleL.extChartAt_symm_eq_proj q.2.1.2 z.2.1.2
    · exact TParam.extChartAt_symm_eq_proj q.2.2.1 z.2.2.1
    · exact TParam.extChartAt_symm_eq_proj q.2.2.2 z.2.2.2
  have hopen : IsOpen (extChartAt 𝓘(ℝ, EBig E n) q).target := isOpen_extChartAt_target q
  have hmf : mfderivWithin 𝓘(ℝ, EBig E n) 𝓘(ℝ, EBig E n) (extChartAt 𝓘(ℝ, EBig E n) q).symm
      (extChartAt 𝓘(ℝ, EBig E n) q).target y =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q.1).symm y.1).prodMap
        (((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)).prodMap
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap
            (ContinuousLinearMap.id ℝ (Fin n → ℝ)))) := by
    change mfderivWithin 𝓘(ℝ, EBig E n) 𝓘(ℝ, EBig E n)
      (fun z => (extChartAt 𝓘(ℝ, EBig E n) q).symm z)
      (extChartAt 𝓘(ℝ, EBig E n) q).target y = _
    rw [hfun]
    exact hAll.hasMFDerivWithinAt.mfderivWithin (hopen.uniqueMDiffWithinAt hy)
  rw [hmf, mfderivWithin_of_isOpen (isOpen_extChartAt_target q.1) hy1]
  rfl

theorem chartTwoForm_omegaBig (M : GW.ClosedSymplectic E X) (n : ℕ) (K : ℝ)
    (q : XBig X n) {y : EBig E n} (hy : y ∈ (extChartAt 𝓘(ℝ, EBig E n) q).target)
    (v w : EBig E n) :
    AN.chartTwoForm 𝓘(ℝ, EBig E n) (XBig X n) (omegaBig M n K) q y v w =
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 y.1 v.1 w.1 +
      K * (v.2.1.2 * w.2.1.1 - v.2.1.1 * w.2.1.2) +
      ∑ j : Fin n, (v.2.2.1 j * w.2.2.2 j - v.2.2.2 j * w.2.2.1 j) := by
  unfold AN.chartTwoForm
  dsimp only
  rw [mfderivWithin_extChartAt_symm_xBig M n q hy v,
    mfderivWithin_extChartAt_symm_xBig M n q hy w]
  rfl

def sympBig (M : GW.ClosedSymplectic E X) (n : ℕ) (K : ℝ) (hK : K ≠ 0) :
    AN.SymplecticStructure 𝓘(ℝ, EBig E n) (XBig X n) where
  manifold := isManifold_xBig M n
  finite := by
    letI := M.symp.finite
    infer_instance
  omega := omegaBig M n K
  skew q v w := by
    change M.symp.omega q.1 v.1 w.1 +
        K * (v.2.1.2 * w.2.1.1 - v.2.1.1 * w.2.1.2) +
        ∑ j : Fin n, (v.2.2.1 j * w.2.2.2 j - v.2.2.2 j * w.2.2.1 j) =
      -(M.symp.omega q.1 w.1 v.1 +
        K * (w.2.1.2 * v.2.1.1 - w.2.1.1 * v.2.1.2) +
        ∑ j : Fin n, (w.2.2.1 j * v.2.2.2 j - w.2.2.2 j * v.2.2.1 j))
    rw [M.symp.skew q.1 v.1 w.1]
    have hsum : ∑ j : Fin n, (v.2.2.1 j * w.2.2.2 j - v.2.2.2 j * w.2.2.1 j) =
        -(∑ j : Fin n, (w.2.2.1 j * v.2.2.2 j - w.2.2.2 j * v.2.2.1 j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsum]; ring
  nondegenerate q v hv := by
    have hv1 : v.1 = 0 := by
      apply M.symp.nondegenerate q.1
      intro w1
      have h := hv (w1, (0, 0), (0, 0))
      change M.symp.omega q.1 v.1 w1 + K * (v.2.1.2 * 0 - v.2.1.1 * 0) +
        ∑ j : Fin n, (v.2.2.1 j * 0 - v.2.2.2 j * 0) = 0 at h
      simpa using h
    have hvT1 : v.2.1.1 = 0 := by
      have h := hv (0, (0, 1), (0, 0))
      change M.symp.omega q.1 v.1 0 + K * (v.2.1.2 * 0 - v.2.1.1 * 1) +
        ∑ j : Fin n, (v.2.2.1 j * 0 - v.2.2.2 j * 0) = 0 at h
      simp only [map_zero, mul_zero, mul_one, zero_sub, sub_self, Finset.sum_const_zero,
        zero_add, add_zero, mul_neg, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hK
    have hvT2 : v.2.1.2 = 0 := by
      have h := hv (0, (1, 0), (0, 0))
      change M.symp.omega q.1 v.1 0 + K * (v.2.1.2 * 1 - v.2.1.1 * 0) +
        ∑ j : Fin n, (v.2.2.1 j * 0 - v.2.2.2 j * 0) = 0 at h
      simp only [map_zero, mul_zero, mul_one, sub_zero, sub_self, Finset.sum_const_zero,
        zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hK
    have hvP1 : v.2.2.1 = 0 := by
      funext k
      have h := hv (0, (0, 0), (0, (Pi.single k (1 : ℝ) : Fin n → ℝ)))
      change M.symp.omega q.1 v.1 0 + K * (v.2.1.2 * 0 - v.2.1.1 * 0) +
        ∑ j : Fin n, (v.2.2.1 j * (Pi.single k (1 : ℝ) : Fin n → ℝ) j - v.2.2.2 j * 0) = 0 at h
      simp only [map_zero, mul_zero, sub_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      exact h
    have hvP2 : v.2.2.2 = 0 := by
      funext k
      have h := hv (0, (0, 0), ((Pi.single k (1 : ℝ) : Fin n → ℝ), 0))
      change M.symp.omega q.1 v.1 0 + K * (v.2.1.2 * 0 - v.2.1.1 * 0) +
        ∑ j : Fin n, (v.2.2.1 j * 0 - v.2.2.2 j * (Pi.single k (1 : ℝ) : Fin n → ℝ) j) = 0 at h
      simp only [map_zero, mul_zero, zero_sub, sub_self, zero_add, Pi.single_apply, mul_ite,
        mul_one, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        neg_eq_zero] at h
      exact h
    exact Prod.ext hv1 (Prod.ext (Prod.ext hvT1 hvT2) (Prod.ext hvP1 hvP2))
  smooth q v w := by
    have h1 : ContDiffOn ℝ ∞
        (fun y : EBig E n => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 y.1 v.1 w.1)
        (extChartAt 𝓘(ℝ, EBig E n) q).target :=
      (M.symp.smooth q.1 v.1 w.1).comp contDiffOn_fst (fun y hy => extChartAt_xBig_target_fst q hy)
    have h2 : ContDiffOn ℝ ∞
        (fun y : EBig E n =>
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 y.1 v.1 w.1 +
          K * (v.2.1.2 * w.2.1.1 - v.2.1.1 * w.2.1.2) +
          ∑ j : Fin n, (v.2.2.1 j * w.2.2.2 j - v.2.2.2 j * w.2.2.1 j))
        (extChartAt 𝓘(ℝ, EBig E n) q).target :=
      (h1.add contDiffOn_const).add contDiffOn_const
    exact h2.congr fun y hy => chartTwoForm_omegaBig M n K q hy v w
  closed q y hy u v w := by
    letI := M.symp.manifold
    letI := isManifold_xBig M n
    have hy1 : y.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).target := extChartAt_xBig_target_fst q hy
    have hopen : IsOpen (extChartAt 𝓘(ℝ, EBig E n) q).target := isOpen_extChartAt_target q
    have hopen1 : IsOpen (extChartAt 𝓘(ℝ, E) q.1).target := isOpen_extChartAt_target q.1
    have hfd : ∀ a b c : EBig E n,
        fderivWithin ℝ (fun z => AN.chartTwoForm 𝓘(ℝ, EBig E n) (XBig X n) (omegaBig M n K) q z a b)
          (extChartAt 𝓘(ℝ, EBig E n) q).target y c =
        fderivWithin ℝ (fun z₁ => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 z₁ a.1 b.1)
          (extChartAt 𝓘(ℝ, E) q.1).target y.1 c.1 := by
      intro a b c
      let Cconst : ℝ := K * (a.2.1.2 * b.2.1.1 - a.2.1.1 * b.2.1.2) +
        ∑ j : Fin n, (a.2.2.1 j * b.2.2.2 j - a.2.2.2 j * b.2.2.1 j)
      have heq : EqOn
          (fun z => AN.chartTwoForm 𝓘(ℝ, EBig E n) (XBig X n) (omegaBig M n K) q z a b)
          (fun z => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 z.1 a.1 b.1 + Cconst)
          (extChartAt 𝓘(ℝ, EBig E n) q).target := fun z hz => by
        dsimp only
        rw [chartTwoForm_omegaBig M n K q hz a b]
        dsimp only [Cconst]; ring
      rw [fderivWithin_congr heq (heq hy)]
      have hd1 : DifferentiableAt ℝ (fun z₁ => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 z₁ a.1 b.1) y.1 :=
        ((M.symp.smooth q.1 a.1 b.1).contDiffAt (hopen1.mem_nhds hy1)).differentiableAt (by simp)
      have hd : HasFDerivAt (fun z : EBig E n =>
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 z.1 a.1 b.1 + Cconst)
          ((fderiv ℝ (fun z₁ => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega q.1 z₁ a.1 b.1) y.1).comp
            (ContinuousLinearMap.fst ℝ E _)) y := by
        simpa using (hd1.hasFDerivAt.comp y (hasFDerivAt_fst (𝕜 := ℝ))).add (hasFDerivAt_const Cconst y)
      rw [hd.hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffWithinAt hy),
        fderivWithin_of_isOpen hopen1 hy1]
      rfl
    unfold AN.extDeriv
    rw [hfd v w u, hfd w u v, hfd u v w]
    exact M.symp.closed q.1 y.1 hy1 u.1 v.1 w.1

def M_big (M : GW.ClosedSymplectic E X) (n : ℕ) (K : ℝ) (hK : K ≠ 0) :
    GW.ClosedSymplectic (EBig E n) (XBig X n) where
  compact := compact_xBig M n
  hausdorff := t2_xBig M n
  symp := sympBig M n K hK

/-! ### Local chart representation of `M.symp`, `hamiltonianField`, and `σ.almostComplex` -/

section LocalCharts

variable {M : GW.ClosedSymplectic E X} {n : ℕ}

private def formLin (M : GW.ClosedSymplectic E X) (p : X) (z : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z)
    (fun u u' w => by simp only [AN.chartTwoForm]; erw [map_add, map_add, LinearMap.add_apply])
    (fun c u w => by simp only [AN.chartTwoForm]; erw [map_smul, map_smul, LinearMap.smul_apply])
    (fun u w w' => by simp only [AN.chartTwoForm]; erw [map_add, map_add])
    (fun c u w => by simp only [AN.chartTwoForm]; erw [map_smul, map_smul])

private def formCLM (M : GW.ClosedSymplectic E X) (p : X) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  letI := M.symp.finite
  letI : T2Space E := t2Space_of_normed
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ
      formLin M p z)

private theorem formCLM_apply (M : GW.ClosedSymplectic E X) (p : X) (z u w : E) :
    formCLM M p z u w = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z u w := rfl

private theorem contDiffOn_formCLM (M : GW.ClosedSymplectic E X) (p : X) :
    ContDiffOn ℝ ∞ (formCLM M p) (extChartAt 𝓘(ℝ, E) p).target :=
  letI := M.symp.finite
  contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun w => M.symp.smooth p u w

private theorem dsymm_dchart (M : GW.ClosedSymplectic E X) (p : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (Y : E) :
    letI := M.symp.manifold
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) ((extChartAt 𝓘(ℝ, E) p).symm z) Y) : E) = Y := by
  letI := M.symp.manifold
  set e := extChartAt 𝓘(ℝ, E) p
  have hq : e.symm z ∈ e.source := e.map_target hz
  have hq_c : e.symm z ∈ (chartAt E p).source := by rwa [extChartAt_source] at hq
  have hez : e (e.symm z) = z := e.right_inv hz
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z) :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hq_c)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (e.symm z)) := by
    rw [hez]
    exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hid : (e.symm ∘ e) =ᶠ[𝓝 (e.symm z)] id := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hq] with x hx
    exact e.left_inv hx
  have h3 := mfderiv_comp (e.symm z) h2 h1
  rw [hid.mfderiv_eq, mfderiv_id] at h3
  have h4 := DFunLike.congr_fun h3 Y
  have h5 : ∀ (a : E), a = z → ∀ U : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm a U : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z U := by
    rintro a rfl U; rfl
  exact (h5 _ hez _).symm.trans h4.symm

private theorem dchart_dsymm (M : GW.ClosedSymplectic E X) (p : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (u : E) :
    letI := M.symp.manifold
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) ((extChartAt 𝓘(ℝ, E) p).symm z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z u) : E) = u := by
  letI := M.symp.manifold
  set e := extChartAt 𝓘(ℝ, E) p
  have hq : e.symm z ∈ e.source := e.map_target hz
  have hq_c : e.symm z ∈ (chartAt E p).source := by rwa [extChartAt_source] at hq
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm z) :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hq_c)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hid : (e ∘ e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hz] with x hx
    exact e.right_inv hx
  have h3 := mfderiv_comp z h1 h2
  rw [hid.mfderiv_eq, mfderiv_id] at h3
  exact (DFunLike.congr_fun h3 u).symm

private theorem formCLM_eq (M : GW.ClosedSymplectic E X) (p : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (u w : E) :
    letI := M.symp.manifold
    formCLM M p z u w = M.symp.omega ((extChartAt 𝓘(ℝ, E) p).symm z)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z w) := by
  letI := M.symp.manifold
  rw [formCLM_apply]
  unfold AN.chartTwoForm
  dsimp only
  rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target p) hz]

private theorem exists_formEquiv (M : GW.ClosedSymplectic E X) (p : X)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ φ : E ≃L[ℝ] (E →L[ℝ] ℝ), (φ : E →L[ℝ] (E →L[ℝ] ℝ)) = formCLM M p z := by
  letI := M.symp.manifold
  letI := M.symp.finite
  letI : T2Space E := t2Space_of_normed
  letI : T2Space (E →L[ℝ] ℝ) := t2Space_of_normed
  have hinj : Function.Injective (formCLM M p z).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z u : E) = 0 := by
      apply M.symp.nondegenerate ((extChartAt 𝓘(ℝ, E) p).symm z)
      intro Y
      have h0 := DFunLike.congr_fun (show formCLM M p z u = 0 from hu)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) ((extChartAt 𝓘(ℝ, E) p).symm z) Y)
      rw [formCLM_eq M p hz] at h0
      have h1 := dsymm_dchart M p hz Y
      erw [h1] at h0
      exact h0
    have h2 := dchart_dsymm M p hz u
    erw [h, map_zero] at h2
    exact h2.symm
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
  refine ⟨(LinearEquiv.ofBijective (formCLM M p z).toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro u; rfl

private theorem mfderiv_extChartAt_eq_tangentCoordChange (M : GW.ClosedSymplectic E X)
    (p q : X) (hq : q ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    letI := M.symp.manifold
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) q =
      tangentCoordChange 𝓘(ℝ, E) q p q := by
  letI := M.symp.manifold
  have hq_c : q ∈ (chartAt E p).source := by rwa [extChartAt_source] at hq
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) q :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hq_c)).mdifferentiableAt (by simp)
  simp only [mfderiv, hmd, ↓reduceIte, tangentCoordChange_def]
  have hfun : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) q (extChartAt 𝓘(ℝ, E) p) =
      extChartAt 𝓘(ℝ, E) p ∘ (extChartAt 𝓘(ℝ, E) q).symm := by
    ext z; rfl
  rw [hfun]

private theorem mfderiv_extChartAt_symm_eq_tangentCoordChange (M : GW.ClosedSymplectic E X)
    (p : X) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    letI := M.symp.manifold
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z =
      tangentCoordChange 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm z)
        ((extChartAt 𝓘(ℝ, E) p).symm z) := by
  letI := M.symp.manifold
  set q := (extChartAt 𝓘(ℝ, E) p).symm z
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).mdifferentiableAt (by simp)
  simp only [mfderiv, hmd, ↓reduceIte, tangentCoordChange_def]
  have hfun : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) z (extChartAt 𝓘(ℝ, E) p).symm =
      extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) p).symm := by
    ext w; rfl
  rw [hfun, (extChartAt 𝓘(ℝ, E) p).right_inv hz]
  rfl

/-- Parameter point `p(q) ∈ AN.FloerSimplex n` attached to `q ∈ XBig X n`. -/
def paramAt {n : ℕ} (q : XBig X n) : AN.FloerSimplex n :=
  morseFlowParam n (q.2.1.2, q.2.2.1)

/-- Floer time `τ(q) ∈ AN.FloerTime` attached to `q ∈ XBig X n`. -/
def timeAt {n : ℕ} (q : XBig X n) : AN.FloerTime :=
  AN.unitCircleToAngle.symm q.2.1.1.val

/-- Hamiltonian vector field `X_{H(p(q), τ(q))}(q.1)` on `X`. -/
def hamFieldAt (σ : AN.FloerHamiltonianSimplex M.symp n) (q : XBig X n) :
    TangentSpace 𝓘(ℝ, E) q.1 :=
  AN.hamiltonianField M.symp (fun y => σ.hamiltonian (paramAt q) y (timeAt q)) q.1

/-- Almost complex endomorphism `J_{p(q)}(q.1)` on `T_{q.1} X`. -/
def fiberJAt (σ : AN.FloerHamiltonianSimplex M.symp n) (q : XBig X n) :
    TangentSpace 𝓘(ℝ, E) q.1 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.1 :=
  (σ.almostComplex (paramAt q)).endo q.1

/-- The almost complex endomorphism `J_big` on `T_q (XBig X n)`. -/
def JBigEndo (σ : AN.FloerHamiltonianSimplex M.symp n) (q : XBig X n) :
    TangentSpace 𝓘(ℝ, EBig E n) q →L[ℝ] TangentSpace 𝓘(ℝ, EBig E n) q :=
  let Jq : E →L[ℝ] E := fiberJAt σ q
  let Xq : E := hamFieldAt σ q
  let Aclm : (ℝ × ℝ) →L[ℝ] E :=
    (1 / (2 * Real.pi)) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Xq -
       (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Jq Xq))
  let jT : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)
  let jP : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (-ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).prod
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
  let p1 : EBig E n →L[ℝ] E := ContinuousLinearMap.fst ℝ E _
  let p2 : EBig E n →L[ℝ] (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) := ContinuousLinearMap.snd ℝ E _
  let pT : EBig E n →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) _).comp p2
  let pP : EBig E n →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) _).comp p2
  let comp1 : EBig E n →L[ℝ] E := Jq.comp p1 + Aclm.comp pT
  let comp2 : EBig E n →L[ℝ] (ℝ × ℝ) := jT.comp pT
  let comp3 : EBig E n →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) := jP.comp pP
  comp1.prod (comp2.prod comp3)

theorem JBigEndo_apply (σ : AN.FloerHamiltonianSimplex M.symp n) (q : XBig X n)
    (v : TangentSpace 𝓘(ℝ, EBig E n) q) :
    JBigEndo σ q v =
      (fiberJAt σ q v.1 + cylinderA (fiberJAt σ q) (hamFieldAt σ q) v.2.1,
       cylinderTangentJ v.2.1,
       (-v.2.2.2, v.2.2.1)) :=
  rfl

theorem JBigEndo_sq (σ : AN.FloerHamiltonianSimplex M.symp n) (q : XBig X n)
    (v : TangentSpace 𝓘(ℝ, EBig E n) q) :
    JBigEndo σ q (JBigEndo σ q v) = -v := by
  rw [JBigEndo_apply, JBigEndo_apply]
  have h12 := floerComplexStructure_sq (σ.almostComplex (paramAt q)) q.1 (hamFieldAt σ q)
    (v.1, v.2.1)
  have h1 := congrArg Prod.fst h12
  have h2 := congrArg Prod.snd h12
  change (fiberJAt σ q (fiberJAt σ q v.1 + cylinderA (fiberJAt σ q) (hamFieldAt σ q) v.2.1) +
        cylinderA (fiberJAt σ q) (hamFieldAt σ q) (cylinderTangentJ v.2.1),
      cylinderTangentJ (cylinderTangentJ v.2.1),
      (-v.2.2.1, -v.2.2.2)) = (-v.1, -v.2.1, (-v.2.2.1, -v.2.2.2))
  exact Prod.ext h1 (Prod.ext h2 rfl)

/-- Local chart expression of `hamFieldAt σ` around `q₀`. -/
private def hamFieldChart (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n)
    (y : EBig E n) : E :=
  let H_rep := Classical.choose σ.hamiltonian_smooth
  let p_val := (morseFlow n (psi (CircleL.proj y.2.1.2)) (simplexParam n y.2.2.1)).val
  (formCLM M q₀.1 y.1).inverse
    (fderiv ℝ (fun z' => H_rep (p_val, (extChartAt 𝓘(ℝ, E) q₀.1).symm z',
      y.2.1.1 / (2 * Real.pi))) y.1)

private theorem hamFieldChart_eq (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n)
    {y : EBig E n} (hy : y ∈ (extChartAt 𝓘(ℝ, EBig E n) q₀).target) :
    letI := M.symp.manifold
    let q := (extChartAt 𝓘(ℝ, EBig E n) q₀).symm y
    hamFieldChart σ q₀ y = tangentCoordChange 𝓘(ℝ, E) q.1 q₀.1 q.1 (hamFieldAt σ q) := by
  letI := M.symp.manifold
  let H_rep := Classical.choose σ.hamiltonian_smooth
  have hH_spec := Classical.choose_spec σ.hamiltonian_smooth
  have hH_smooth := hH_spec.1
  have hH_eq : ∀ (p : AN.FloerSimplex n) (x : X) (t : ℝ),
      H_rep (p.val, x, t) = σ.hamiltonian p x (t : AN.FloerTime) := hH_spec.2
  set e := extChartAt 𝓘(ℝ, E) q₀.1
  set q := (extChartAt 𝓘(ℝ, EBig E n) q₀).symm y
  have hy1 : y.1 ∈ e.target := extChartAt_xBig_target_fst q₀ hy
  have hq1_eq : q.1 = e.symm y.1 := rfl
  have hq1_src : q.1 ∈ e.source := by rw [hq1_eq]; exact e.map_target hy1
  have hp_eq : paramAt q = morseFlow n (psi (CircleL.proj y.2.1.2)) (simplexParam n y.2.2.1) := by
    unfold paramAt morseFlowParam
    have hs : q.2.1.2 = CircleL.proj y.2.1.2 := CircleL.extChartAt_symm_eq_proj q₀.2.1.2 y.2.1.2
    have hθ : q.2.2.1 = fun k => CircleL.proj (y.2.2.1 k) :=
      TParam.extChartAt_symm_eq_proj q₀.2.2.1 y.2.2.1
    dsimp only
    rw [hs, hθ, paramMap_proj]
  have hτ_eq : timeAt q = ((y.2.1.1 / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    unfold timeAt
    have ht : q.2.1.1 = CircleL.proj y.2.1.1 := CircleL.extChartAt_symm_eq_proj q₀.2.1.1 y.2.1.1
    rw [ht]
    exact unitCircleToAngle_symm_mk y.2.1.1
  have hfun_eq : (fun z' => H_rep ((paramAt q).val, e.symm z', y.2.1.1 / (2 * Real.pi))) =
      fun z' => σ.hamiltonian (paramAt q) (e.symm z') (timeAt q) := by
    ext z'
    rw [hH_eq (paramAt q) (e.symm z') (y.2.1.1 / (2 * Real.pi)), hτ_eq]
  have hH_x : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => σ.hamiltonian (paramAt q) x (timeAt q)) := by
    have h1 : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
        (fun x : X => ((paramAt q).val, x, y.2.1.1 / (2 * Real.pi))) :=
      contMDiff_const.prod_mk (contMDiff_id.prod_mk contMDiff_const)
    have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun x : X => H_rep ((paramAt q).val, x, y.2.1.1 / (2 * Real.pi))) :=
      hH_smooth.comp_contMDiff h1 fun x => ⟨(paramAt q).property, Set.mem_univ _⟩
    have hfe : (fun x : X => σ.hamiltonian (paramAt q) x (timeAt q)) =
        fun x : X => H_rep ((paramAt q).val, x, y.2.1.1 / (2 * Real.pi)) := by
      ext x; rw [hH_eq, hτ_eq]
    rw [hfe]; exact h2
  have key : formCLM M q₀.1 y.1
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q.1 (hamFieldAt σ q)) =
      fderiv ℝ (fun z' => H_rep ((paramAt q).val, e.symm z', y.2.1.1 / (2 * Real.pi))) y.1 := by
    rw [hfun_eq]
    apply ContinuousLinearMap.ext
    intro w
    rw [formCLM_eq M q₀.1 hy1]
    have h1 := dsymm_dchart M q₀.1 hy1 (hamFieldAt σ q)
    erw [h1, AN.hamiltonianField_spec]
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
        (fun x => σ.hamiltonian (paramAt q) x (timeAt q)) (e.symm y.1) :=
      hH_x.mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y.1 :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) q₀.1).contMDiffAt
        ((isOpen_extChartAt_target q₀.1).mem_nhds hy1)).mdifferentiableAt (by simp)
    have h4 := mfderiv_comp y.1 h2 h3
    rw [mfderiv_eq_fderiv] at h4
    exact (DFunLike.congr_fun h4 w).symm
  obtain ⟨φ, hφ⟩ := exists_formEquiv M q₀.1 hy1
  dsimp only
  rw [← mfderiv_extChartAt_eq_tangentCoordChange M q₀.1 q.1 hq1_src]
  unfold hamFieldChart
  dsimp only
  rw [← hp_eq, ← key, ← hφ, ContinuousLinearMap.inverse_equiv]
  exact φ.symm_apply_apply _

private def clmX (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    EBig E n →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E ((ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))

private def clmT (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    EBig E n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ((Fin n → ℝ) × (Fin n → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))))

private def clmS (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    EBig E n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ((Fin n → ℝ) × (Fin n → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))))

private def clmΘ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    EBig E n →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((Fin n → ℝ) × (Fin n → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))))

private def clmΘ' (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    EBig E n →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((Fin n → ℝ) × (Fin n → ℝ))).comp
      (ContinuousLinearMap.snd ℝ E ((ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))))

private theorem contDiff_paramVal_pair (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
      (morseFlow n (psi (CircleL.proj p.1)) (simplexParam n p.2)).val) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => psi (CircleL.proj p.1)) :=
    contDiff_psi_comp_proj.comp contDiff_fst
  have hpair : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (psi (CircleL.proj p.1), p.2)) :=
    h1.prod contDiff_snd
  have hm : ContDiff ℝ ∞ (fun q : ℝ × (Fin n → ℝ) => (morseFlow n q.1 (simplexParam n q.2)).val) :=
    (contDiff_morseFlow_simplexParam n).of_le le_top
  exact hm.comp hpair

private theorem contDiff_paramVal (n : ℕ) :
    ContDiff ℝ ∞ (fun a : EBig E n =>
      (morseFlow n (psi (CircleL.proj a.2.1.2)) (simplexParam n a.2.2.1)).val) := by
  have hS : ContDiff ℝ ∞ (fun a : EBig E n => a.2.1.2) := by
    change ContDiff ℝ ∞ (clmS E n)
    exact (clmS E n).contDiff
  have hΘ : ContDiff ℝ ∞ (fun a : EBig E n => a.2.2.1) := by
    change ContDiff ℝ ∞ (clmΘ E n)
    exact (clmΘ E n).contDiff
  have heq : (fun a : EBig E n =>
      (morseFlow n (psi (CircleL.proj a.2.1.2)) (simplexParam n a.2.2.1)).val) =
      (fun p : ℝ × (Fin n → ℝ) =>
        (morseFlow n (psi (CircleL.proj p.1)) (simplexParam n p.2)).val) ∘
      (fun a : EBig E n => (a.2.1.2, a.2.2.1)) := by
    funext a
    simp only [Function.comp_apply]
  rw [heq]
  exact (contDiff_paramVal_pair n).comp (hS.prod hΘ)

private theorem contDiffOn_of_contMDiffOn_prod3 {E₁ E₂ E₃ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × (E₂ × E₃) → F} {s : Set (E₁ × (E₂ × E₃))}
    (hf : ContMDiffOn (𝓘(ℝ, E₁).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₃))) 𝓘(ℝ, F) ∞ f s) :
    ContDiffOn ℝ ∞ f s := by
  intro x hx
  have h := (contMDiffWithinAt_iff.mp (hf x hx)).2
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, Function.comp_def,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm] using h

private theorem contDiffOn_H_rep_chart (σ : AN.FloerHamiltonianSimplex M.symp n) (x₀ : X) :
    let H_rep := Classical.choose σ.hamiltonian_smooth
    let e := extChartAt 𝓘(ℝ, E) x₀
    ContDiffOn ℝ ∞ (fun b : (Fin n → ℝ) × (E × ℝ) => H_rep (b.1, e.symm b.2.1, b.2.2))
      (AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)) := by
  letI := M.symp.manifold
  let H_rep := Classical.choose σ.hamiltonian_smooth
  have hH_smooth := (Classical.choose_spec σ.hamiltonian_smooth).1
  set e := extChartAt 𝓘(ℝ, E) x₀
  have h1 : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
      (fun b : (Fin n → ℝ) × (E × ℝ) => (b.1, e.symm b.2.1, b.2.2))
      (AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)) := by
    have hf1 : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun b : (Fin n → ℝ) × (E × ℝ) => b.1) (AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)) :=
      contMDiff_fst.contMDiffOn
    have hf2 : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, E) ∞
        (fun b : (Fin n → ℝ) × (E × ℝ) => e.symm b.2.1)
        (AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).comp
        (contMDiff_fst.comp contMDiff_snd).contMDiffOn (fun b hb => hb.2.1)
    have hf3 : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun b : (Fin n → ℝ) × (E × ℝ) => b.2.2) (AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)) :=
      (contMDiff_snd.comp contMDiff_snd).contMDiffOn
    exact hf1.prod_mk (hf2.prod_mk hf3)
  have hcomp : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      (fun b : (Fin n → ℝ) × (E × ℝ) => H_rep (b.1, e.symm b.2.1, b.2.2))
      (AN.floerSimplex n ×ˢ (e.target ×ˢ Set.univ)) :=
    hH_smooth.comp h1 (fun b hb => ⟨hb.1, Set.mem_univ _⟩)
  exact contDiffOn_of_contMDiffOn_prod3 hcomp

private theorem contDiffOn_hamFieldChart (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n) :
    ContDiffOn ℝ ∞ (hamFieldChart σ q₀) (extChartAt 𝓘(ℝ, EBig E n) q₀).target := by
  letI := M.symp.manifold
  letI := M.symp.finite
  let H_rep := Classical.choose σ.hamiltonian_smooth
  set e := extChartAt 𝓘(ℝ, E) q₀.1
  intro y hy
  have hy1 : y.1 ∈ e.target := extChartAt_xBig_target_fst q₀ hy
  have hopen1 : IsOpen e.target := isOpen_extChartAt_target q₀.1
  suffices ContDiffAt ℝ ∞ (hamFieldChart σ q₀) y from this.contDiffWithinAt
  have hmap1 : ContDiff ℝ ∞ (fun b : EBig E n × E =>
      (morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val) := by
    have heq : (fun b : EBig E n × E =>
        (morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val) =
        (fun a : EBig E n =>
          (morseFlow n (psi (CircleL.proj a.2.1.2)) (simplexParam n a.2.2.1)).val) ∘
        (ContinuousLinearMap.fst ℝ (EBig E n) E) := by
      funext b; simp only [Function.comp_apply, ContinuousLinearMap.coe_fst']
    rw [heq]
    exact (contDiff_paramVal (E := E) n).comp (ContinuousLinearMap.fst ℝ (EBig E n) E).contDiff
  have hmap_cd : ContDiff ℝ ∞ (fun b : EBig E n × E =>
      ((morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val,
       (b.2, b.1.2.1.1 / (2 * Real.pi)))) :=
    hmap1.prod
      ((ContinuousLinearMap.snd ℝ (EBig E n) E).contDiff.prod
        ((((clmT E n).comp (ContinuousLinearMap.fst ℝ (EBig E n) E)).contDiff).div_const
          (2 * Real.pi)))
  have hcomp_cd : ContDiffOn ℝ ∞
      (fun b : EBig E n × E =>
        H_rep ((morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val,
          e.symm b.2, b.1.2.1.1 / (2 * Real.pi)))
      (Set.univ ×ˢ e.target) := by
    have heq : (fun b : EBig E n × E =>
        H_rep ((morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val,
          e.symm b.2, b.1.2.1.1 / (2 * Real.pi))) =
        (fun b : (Fin n → ℝ) × (E × ℝ) => H_rep (b.1, e.symm b.2.1, b.2.2)) ∘
        (fun b : EBig E n × E =>
          ((morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val,
           (b.2, b.1.2.1.1 / (2 * Real.pi)))) := by
      funext b; simp only [Function.comp_apply]
    rw [heq]
    exact (contDiffOn_H_rep_chart σ q₀.1).comp hmap_cd.contDiffOn fun b hb =>
      ⟨(morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).property,
        hb.2, Set.mem_univ _⟩
  have hf : ContDiffAt ℝ ∞
      (Function.uncurry fun (a : EBig E n) (z' : E) =>
        H_rep ((morseFlow n (psi (CircleL.proj a.2.1.2)) (simplexParam n a.2.2.1)).val,
          e.symm z', a.2.1.1 / (2 * Real.pi))) (y, y.1) :=
    hcomp_cd.contDiffAt ((isOpen_univ.prod hopen1).mem_nhds ⟨Set.mem_univ y, hy1⟩)
  have hd : ContDiffAt ℝ ∞
      (fun a : EBig E n => fderiv ℝ (fun z' =>
        H_rep ((morseFlow n (psi (CircleL.proj a.2.1.2)) (simplexParam n a.2.2.1)).val,
          e.symm z', a.2.1.1 / (2 * Real.pi))) a.1) y :=
    ContDiffAt.fderiv (n := ∞) hf (clmX E n).contDiff.contDiffAt (by simp)
  obtain ⟨φ, hφ⟩ := exists_formEquiv M q₀.1 hy1
  have hA : ContDiffAt ℝ ∞ (fun a : EBig E n => formCLM M q₀.1 a.1) y :=
    ((contDiffOn_formCLM M q₀.1).contDiffAt (hopen1.mem_nhds hy1)).comp y
      (clmX E n).contDiff.contDiffAt
  have hinv : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := E) (M₂ := E →L[ℝ] ℝ))
      (formCLM M q₀.1 y.1) := by
    rw [← hφ]; exact contDiffAt_map_inverse φ
  exact (hinv.comp y hA).clm_apply hd

/-- Local chart expression of `fiberJAt σ` around `q₀`. -/
private def jChart (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n)
    (y : EBig E n) (u : E) : E :=
  letI := M.symp.manifold
  let F_J := Classical.choose σ.complex_smooth
  let p_val := (morseFlow n (psi (CircleL.proj y.2.1.2)) (simplexParam n y.2.2.1)).val
  let tb_e := extChartAt 𝓘(ℝ, E).tangent (⟨q₀.1, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
  (tb_e (F_J (p_val, tb_e.symm (y.1, u)))).2

private theorem jChart_eq (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n)
    {y : EBig E n} (hy : y ∈ (extChartAt 𝓘(ℝ, EBig E n) q₀).target) (u : E) :
    letI := M.symp.manifold
    let q := (extChartAt 𝓘(ℝ, EBig E n) q₀).symm y
    jChart σ q₀ y u =
      tangentCoordChange 𝓘(ℝ, E) q.1 q₀.1 q.1
        (fiberJAt σ q (tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u)) := by
  letI := M.symp.manifold
  let F_J := Classical.choose σ.complex_smooth
  have hFJ_eq : ∀ (p : AN.FloerSimplex n) (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      F_J (p.val, ⟨x, v⟩) = ⟨x, (σ.almostComplex p).endo x v⟩ :=
    (Classical.choose_spec σ.complex_smooth).2
  set q := (extChartAt 𝓘(ℝ, EBig E n) q₀).symm y
  have hy1 : y.1 ∈ (extChartAt 𝓘(ℝ, E) q₀.1).target := extChartAt_xBig_target_fst q₀ hy
  have hq1 : q.1 = (extChartAt 𝓘(ℝ, E) q₀.1).symm y.1 := rfl
  have hq1_src : q.1 ∈ (chartAt E q₀.1).source := by
    rw [hq1, ← extChartAt_source (I := 𝓘(ℝ, E))]
    exact (extChartAt 𝓘(ℝ, E) q₀.1).map_target hy1
  have hp_eq : paramAt q = morseFlow n (psi (CircleL.proj y.2.1.2)) (simplexParam n y.2.2.1) := by
    unfold paramAt morseFlowParam
    dsimp only
    have hs : q.2.1.2 = CircleL.proj y.2.1.2 := CircleL.extChartAt_symm_eq_proj q₀.2.1.2 y.2.1.2
    have hθ : q.2.2.1 = fun k => CircleL.proj (y.2.2.1 k) :=
      TParam.extChartAt_symm_eq_proj q₀.2.2.1 y.2.2.1
    rw [hs, hθ, paramMap_proj]
  have hq1_self : q.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).source := mem_extChartAt_source _
  have hq1_src_ext : q.1 ∈ (extChartAt 𝓘(ℝ, E) q₀.1).source := by rwa [extChartAt_source]
  set tb_e := extChartAt 𝓘(ℝ, E).tangent (⟨q₀.1, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
  have htb_apply : ∀ w : TangentSpace 𝓘(ℝ, E) q.1,
      tb_e ⟨q.1, w⟩ = (chartAt E q₀.1 q.1, tangentCoordChange 𝓘(ℝ, E) q.1 q₀.1 q.1 w) := by
    intro w
    simp only [tb_e, extChartAt, PartialHomeomorph.extend_coe, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_apply, PartialHomeomorph.prod_apply, PartialHomeomorph.refl_apply,
      Trivialization.coe_coe, TangentBundle.trivializationAt_apply, hq1_src]
    rfl
  have hsymm : tb_e.symm (y.1, u) = ⟨q.1, tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u⟩ := by
    have hmem : (⟨q.1, tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u⟩ : TangentBundle 𝓘(ℝ, E) X) ∈
        tb_e.source := by
      simp only [tb_e, extChartAt_source, FiberBundle.chartedSpace_chartAt,
        PartialHomeomorph.trans_source, PartialHomeomorph.prod_source,
        PartialHomeomorph.refl_source, Trivialization.coe_coe,
        Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
      exact ⟨hq1_src, hq1_src, Set.mem_univ _⟩
    have hfwd : tb_e ⟨q.1, tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u⟩ = (y.1, u) := by
      rw [htb_apply]
      refine Prod.ext ((extChartAt 𝓘(ℝ, E) q₀.1).right_inv hy1) ?_
      have hcc := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (v := u) ⟨⟨hq1_src_ext, hq1_self⟩, hq1_src_ext⟩
      rwa [tangentCoordChange_self (I := 𝓘(ℝ, E)) hq1_src_ext] at hcc
    rw [← hfwd, tb_e.left_inv hmem]
  unfold jChart
  dsimp only
  change (tb_e (F_J ((morseFlow n (psi (CircleL.proj y.2.1.2)) (simplexParam n y.2.2.1)).val,
    tb_e.symm (y.1, u)))).2 = _
  rw [← hp_eq, hsymm, hFJ_eq (paramAt q) q.1 (tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u),
    htb_apply]
  rfl

private theorem contDiffOn_F_J_chart (σ : AN.FloerHamiltonianSimplex M.symp n) (x₀ : X) :
    letI := M.symp.manifold
    let F_J := Classical.choose σ.complex_smooth
    let tb_e := extChartAt 𝓘(ℝ, E).tangent (⟨x₀, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
    ContDiffOn ℝ ∞
      (fun b : (Fin n → ℝ) × (E × E) => (tb_e (F_J (b.1, tb_e.symm b.2))).2)
      (AN.floerSimplex n ×ˢ ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ)) := by
  letI := M.symp.manifold
  let F_J := Classical.choose σ.complex_smooth
  have hFJ_smooth := (Classical.choose_spec σ.complex_smooth).1
  have hFJ_eq : ∀ (p : AN.FloerSimplex n) (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      F_J (p.val, ⟨x, v⟩) = ⟨x, (σ.almostComplex p).endo x v⟩ :=
    (Classical.choose_spec σ.complex_smooth).2
  set tb0 : TangentBundle 𝓘(ℝ, E) X := ⟨x₀, (0 : E)⟩
  set tb_e := extChartAt 𝓘(ℝ, E).tangent tb0
  set S : Set ((Fin n → ℝ) × (E × E)) :=
    AN.floerSimplex n ×ˢ ((extChartAt 𝓘(ℝ, E) x₀).target ×ˢ Set.univ)
  have hmem_tgt : ∀ b ∈ S, b.2 ∈ tb_e.target := by
    intro b hb
    have hb1 : b.2.1 ∈ (chartAt E x₀).target := by
      simpa [extChartAt_target] using hb.2.1
    have hsymm : (𝓘(ℝ, E).tangent).symm b.2 = b.2 := rfl
    simp only [tb_e, tb0, extChartAt_target, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_target, Trivialization.target_eq,
      TangentBundle.trivializationAt_baseSet, PartialHomeomorph.prod_target,
      PartialHomeomorph.refl_target, PartialHomeomorph.prod_symm, PartialHomeomorph.prod_apply,
      PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply, ModelWithCorners.range_eq_univ,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, hsymm]
    exact ⟨⟨hb1, Set.mem_univ _⟩, (chartAt E x₀).map_target hb1⟩
  have harg : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E × E))
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E).tangent) ∞
      (fun b : (Fin n → ℝ) × (E × E) => (b.1, tb_e.symm b.2)) S :=
    contMDiff_fst.contMDiffOn.prod_mk
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E).tangent) (n := ∞) tb0).comp
        contMDiff_snd.contMDiffOn hmem_tgt)
  have hF_comp : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E × E))
      𝓘(ℝ, E).tangent ∞
      (fun b : (Fin n → ℝ) × (E × E) => F_J (b.1, tb_e.symm b.2)) S :=
    hFJ_smooth.comp harg (fun b hb => ⟨hb.1, Set.mem_univ _⟩)
  have hmaps : MapsTo (fun b : (Fin n → ℝ) × (E × E) => F_J (b.1, tb_e.symm b.2)) S
      (chartAt (ModelProd E E) tb0).source := by
    intro b hb
    set p : AN.FloerSimplex n := ⟨b.1, hb.1⟩
    set v := tb_e.symm b.2
    have hv_src : v ∈ (chartAt (ModelProd E E) tb0).source := by
      simpa only [tb_e, extChartAt_source] using tb_e.map_target (hmem_tgt b hb)
    change F_J (p.val, ⟨v.1, v.2⟩) ∈ (chartAt (ModelProd E E) tb0).source
    rw [hFJ_eq p v.1 v.2]
    simpa only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
      PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, Trivialization.coe_coe,
      Trivialization.mem_source, TangentBundle.trivializationAt_baseSet] using hv_src
  have hfull : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E × E))
      𝓘(ℝ, E × E) ∞
      (fun b : (Fin n → ℝ) × (E × E) => tb_e (F_J (b.1, tb_e.symm b.2))) S :=
    (contMDiffOn_extChartAt (I := 𝓘(ℝ, E).tangent) (n := ∞) (x := tb0)).comp hF_comp hmaps
  have hsnd : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
      (fun b : (Fin n → ℝ) × (E × E) => (tb_e (F_J (b.1, tb_e.symm b.2))).2) S :=
    (ContinuousLinearMap.snd ℝ E E).contMDiff.comp_contMDiffOn hfull
  dsimp only
  intro x hx
  have h := (contMDiffWithinAt_iff.mp (hsnd x hx)).2
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, Function.comp_def,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm] using h

private theorem contDiffOn_jChart (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n) :
    ContDiffOn ℝ ∞ (fun p : EBig E n × E => jChart σ q₀ p.1 p.2)
      ((extChartAt 𝓘(ℝ, EBig E n) q₀).target ×ˢ Set.univ) := by
  letI := M.symp.manifold
  let fstP := ContinuousLinearMap.fst ℝ (EBig E n) E
  let sndP := ContinuousLinearMap.snd ℝ (EBig E n) E
  have h1 : ContDiff ℝ ∞ (fun b : EBig E n × E =>
      (morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val) := by
    have heq : (fun b : EBig E n × E =>
        (morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val) =
        (fun a : EBig E n =>
          (morseFlow n (psi (CircleL.proj a.2.1.2)) (simplexParam n a.2.2.1)).val) ∘ fstP := by
      funext b; simp only [Function.comp_apply, fstP, ContinuousLinearMap.coe_fst']
    rw [heq]
    exact (contDiff_paramVal (E := E) n).comp fstP.contDiff
  have h2 : ContDiff ℝ ∞ (fun b : EBig E n × E => (b.1.1, b.2)) := by
    change ContDiff ℝ ∞ (((clmX E n).comp fstP).prod sndP)
    exact (((clmX E n).comp fstP).prod sndP).contDiff
  have hmap_cd : ContDiff ℝ ∞ (fun b : EBig E n × E =>
      ((morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val,
       (b.1.1, b.2))) := h1.prod h2
  let F_J := Classical.choose σ.complex_smooth
  let tb_e := extChartAt 𝓘(ℝ, E).tangent (⟨q₀.1, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
  have heq_j : (fun p : EBig E n × E => jChart σ q₀ p.1 p.2) =
      (fun b : (Fin n → ℝ) × (E × E) => (tb_e (F_J (b.1, tb_e.symm b.2))).2) ∘
        (fun b : EBig E n × E =>
          ((morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).val,
           (b.1.1, b.2))) := by
    funext b
    simp only [Function.comp_apply, jChart, F_J, tb_e]
  rw [heq_j]
  exact (contDiffOn_F_J_chart σ q₀.1).comp hmap_cd.contDiffOn fun b hb =>
    ⟨(morseFlow n (psi (CircleL.proj b.1.2.1.2)) (simplexParam n b.1.2.2.1)).property,
      extChartAt_xBig_target_fst q₀ hb.1, Set.mem_univ _⟩

/-! ### `SmoothOnTangent` and `AlmostComplexStructure` for `JBig` -/

theorem tangentCoordChange_xBig (M : GW.ClosedSymplectic E X) (n : ℕ)
    (q₁ q₂ q : XBig X n)
    (h1 : q ∈ (chartAt (EBig E n) q₁).source) (h2 : q ∈ (chartAt (EBig E n) q₂).source)
    (v : EBig E n) :
    letI := M.symp.manifold
    letI := isManifold_xBig M n
    letI : IsManifold 𝓘(ℝ, EBig E n) 1 (XBig X n) := IsManifold.of_le (n := ∞) (by simp)
    tangentCoordChange 𝓘(ℝ, EBig E n) q₁ q₂ q v =
      (tangentCoordChange 𝓘(ℝ, E) q₁.1 q₂.1 q.1 v.1, v.2.1, v.2.2) := by
  letI := M.symp.manifold
  letI := isManifold_xBig M n
  letI : IsManifold 𝓘(ℝ, EBig E n) 1 (XBig X n) := IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) ∞ (TorusS × ParamTorus n) :=
    isManifold_prod_self
  rw [tangentCoordChange_prod_self q₁ q₂ q h1.1 h1.2 h2.1 h2.2]
  have h2' : tangentCoordChange 𝓘(ℝ, (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) q₁.2 q₂.2 q.2 =
      ContinuousLinearMap.id ℝ _ := by
    rw [tangentCoordChange_prod_self q₁.2 q₂.2 q.2 h1.2.1 h1.2.2 h2.2.1 h2.2.2,
      tangentCoordChange_torusS q₁.2.1 q₂.2.1 q.2.1 h1.2.1 h2.2.1,
      tangentCoordChange_paramTorus q₁.2.2 q₂.2.2 q.2.2 h1.2.2 h2.2.2]
    apply ContinuousLinearMap.ext; rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  rw [h2']
  rfl

private def jBigChartMap (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n)
    (p : EBig E n × EBig E n) : EBig E n × EBig E n :=
  (p.1,
   (jChart σ q₀ p.1 p.2.1 +
      cylinderA (jChart σ q₀ p.1) (hamFieldChart σ q₀ p.1) p.2.2.1,
    cylinderTangentJ p.2.2.1,
    (-p.2.2.2.2, p.2.2.2.1)))

private theorem contDiffOn_jBigChartMap (σ : AN.FloerHamiltonianSimplex M.symp n) (q₀ : XBig X n) :
    ContDiffOn ℝ ∞ (jBigChartMap σ q₀) ((extChartAt 𝓘(ℝ, EBig E n) q₀).target ×ˢ Set.univ) := by
  set U : Set (EBig E n × EBig E n) := (extChartAt 𝓘(ℝ, EBig E n) q₀).target ×ˢ Set.univ
  let fstP := ContinuousLinearMap.fst ℝ (EBig E n) (EBig E n)
  let sndP := ContinuousLinearMap.snd ℝ (EBig E n) (EBig E n)
  have harg1 : ContDiffOn ℝ ∞ (fun p : EBig E n × EBig E n => (p.1, p.2.1)) U := by
    have h : (fun p : EBig E n × EBig E n => (p.1, p.2.1)) =
        fun p => (fstP p, ((clmX E n).comp sndP) p) := rfl
    rw [h]
    exact (fstP.contDiff.prod ((clmX E n).comp sndP).contDiff).contDiffOn
  have hJ1 : ContDiffOn ℝ ∞ (fun p : EBig E n × EBig E n => jChart σ q₀ p.1 p.2.1) U := by
    have heq : (fun p : EBig E n × EBig E n => jChart σ q₀ p.1 p.2.1) =
        (fun q : EBig E n × E => jChart σ q₀ q.1 q.2) ∘
          (fun p : EBig E n × EBig E n => (p.1, p.2.1)) := by
      funext p; simp only [Function.comp_apply]
    rw [heq]
    exact (contDiffOn_jChart σ q₀).comp harg1 (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  have hX : ContDiffOn ℝ ∞ (fun p : EBig E n × EBig E n => hamFieldChart σ q₀ p.1) U := by
    have heq : (fun p : EBig E n × EBig E n => hamFieldChart σ q₀ p.1) =
        (hamFieldChart σ q₀) ∘ Prod.fst := by
      funext p; simp only [Function.comp_apply]
    rw [heq]
    exact (contDiffOn_hamFieldChart σ q₀).comp contDiff_fst.contDiffOn (fun p hp => hp.1)
  have hJX : ContDiffOn ℝ ∞
      (fun p : EBig E n × EBig E n => jChart σ q₀ p.1 (hamFieldChart σ q₀ p.1)) U := by
    have heq : (fun p : EBig E n × EBig E n => jChart σ q₀ p.1 (hamFieldChart σ q₀ p.1)) =
        (fun q : EBig E n × E => jChart σ q₀ q.1 q.2) ∘
          (fun p : EBig E n × EBig E n => (p.1, hamFieldChart σ q₀ p.1)) := by
      funext p; simp only [Function.comp_apply]
    rw [heq]
    exact (contDiffOn_jChart σ q₀).comp (contDiff_fst.contDiffOn.prod hX)
      (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  have hdt : ContDiffOn ℝ ∞ (fun p : EBig E n × EBig E n => p.2.2.1.1) U :=
    ((clmT E n).comp sndP).contDiff.contDiffOn
  have hds : ContDiffOn ℝ ∞ (fun p : EBig E n × EBig E n => p.2.2.1.2) U :=
    ((clmS E n).comp sndP).contDiff.contDiffOn
  have hA : ContDiffOn ℝ ∞
      (fun p : EBig E n × EBig E n =>
        cylinderA (jChart σ q₀ p.1) (hamFieldChart σ q₀ p.1) p.2.2.1) U :=
    contDiffOn_const.smul ((hds.smul hX).sub (hdt.smul hJX))
  have hcomp1 : ContDiffOn ℝ ∞
      (fun p : EBig E n × EBig E n =>
        jChart σ q₀ p.1 p.2.1 +
          cylinderA (jChart σ q₀ p.1) (hamFieldChart σ q₀ p.1) p.2.2.1) U :=
    hJ1.add hA
  have hcomp2 : ContDiffOn ℝ ∞ (fun p : EBig E n × EBig E n => cylinderTangentJ p.2.2.1) U :=
    hds.prod hdt.neg
  have hcomp3 : ContDiffOn ℝ ∞
      (fun p : EBig E n × EBig E n => (-p.2.2.2.2, p.2.2.2.1)) U :=
    (((clmΘ' E n).comp sndP).contDiff.neg.prod ((clmΘ E n).comp sndP).contDiff).contDiffOn
  exact fstP.contDiff.contDiffOn.prod (hcomp1.prod (hcomp2.prod hcomp3))

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem extChartAt_JBigEndo_eq (σ : AN.FloerHamiltonianSimplex M.symp n)
    (q₀ : XBig X n) (v₀ : TangentSpace 𝓘(ℝ, EBig E n) q₀)
    {p : EBig E n × EBig E n}
    (hp : p ∈ (extChartAt 𝓘(ℝ, EBig E n) q₀).target ×ˢ (Set.univ : Set (EBig E n))) :
    letI := isManifold_xBig M n
    let e := extChartAt 𝓘(ℝ, EBig E n).tangent (⟨q₀, v₀⟩ : TangentBundle 𝓘(ℝ, EBig E n) (XBig X n))
    let G : TangentBundle 𝓘(ℝ, EBig E n) (XBig X n) → TangentBundle 𝓘(ℝ, EBig E n) (XBig X n) :=
      fun v => ⟨v.1, JBigEndo σ v.1 v.2⟩
    e (G (e.symm p)) = jBigChartMap σ q₀ p := by
  letI := M.symp.manifold
  letI := isManifold_xBig M n
  intro e G
  set q := (extChartAt 𝓘(ℝ, EBig E n) q₀).symm p.1
  have hq_src : q ∈ (chartAt (EBig E n) q₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, EBig E n))]
    exact (extChartAt 𝓘(ℝ, EBig E n) q₀).map_target hp.1
  have hq_self : q ∈ (chartAt (EBig E n) q).source := mem_chart_source _ q
  have hq_src_ext : q ∈ (extChartAt 𝓘(ℝ, EBig E n) q₀).source := by rwa [extChartAt_source]
  have hq_self_ext : q ∈ (extChartAt 𝓘(ℝ, EBig E n) q).source := mem_extChartAt_source _
  have he_apply : ∀ w : TangentSpace 𝓘(ℝ, EBig E n) q,
      e ⟨q, w⟩ = (chartAt (EBig E n) q₀ q, tangentCoordChange 𝓘(ℝ, EBig E n) q q₀ q w) := by
    intro w
    simp only [e, extChartAt, PartialHomeomorph.extend_coe, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_apply, PartialHomeomorph.prod_apply, PartialHomeomorph.refl_apply,
      Trivialization.coe_coe, TangentBundle.trivializationAt_apply, hq_src]
    rfl
  have hsymm : e.symm p = ⟨q, tangentCoordChange 𝓘(ℝ, EBig E n) q₀ q q p.2⟩ := by
    have hmem : (⟨q, tangentCoordChange 𝓘(ℝ, EBig E n) q₀ q q p.2⟩ :
        TangentBundle 𝓘(ℝ, EBig E n) (XBig X n)) ∈ e.source := by
      simp only [e, extChartAt_source, FiberBundle.chartedSpace_chartAt,
        PartialHomeomorph.trans_source, PartialHomeomorph.prod_source,
        PartialHomeomorph.refl_source, Trivialization.coe_coe,
        Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
      exact ⟨hq_src, hq_src, Set.mem_univ _⟩
    have hfwd : e ⟨q, tangentCoordChange 𝓘(ℝ, EBig E n) q₀ q q p.2⟩ = p := by
      rw [he_apply]
      refine Prod.ext ((extChartAt 𝓘(ℝ, EBig E n) q₀).right_inv hp.1) ?_
      have hcc := tangentCoordChange_comp (I := 𝓘(ℝ, EBig E n)) (v := p.2)
        ⟨⟨hq_src_ext, hq_self_ext⟩, hq_src_ext⟩
      rwa [tangentCoordChange_self (I := 𝓘(ℝ, EBig E n)) hq_src_ext] at hcc
    calc
      e.symm p = e.symm (e ⟨q, tangentCoordChange 𝓘(ℝ, EBig E n) q₀ q q p.2⟩) := by rw [hfwd]
      _ = ⟨q, tangentCoordChange 𝓘(ℝ, EBig E n) q₀ q q p.2⟩ := e.left_inv hmem
  have happly : e (G (e.symm p)) =
      (extChartAt 𝓘(ℝ, EBig E n) q₀ q,
       tangentCoordChange 𝓘(ℝ, EBig E n) q q₀ q
         (JBigEndo σ q (tangentCoordChange 𝓘(ℝ, EBig E n) q₀ q q p.2))) := by
    rw [hsymm]
    exact he_apply _
  rw [happly, (extChartAt 𝓘(ℝ, EBig E n) q₀).right_inv hp.1]
  refine Prod.ext rfl ?_
  rw [tangentCoordChange_xBig M n q₀ q q hq_src hq_self p.2, JBigEndo_apply,
    tangentCoordChange_xBig M n q q₀ q hq_self hq_src]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  dsimp only
  rw [map_add, ← jChart_eq σ q₀ hp.1 p.2.1]
  congr 1
  simp only [cylinderA, map_smul, map_sub]
  rw [← hamFieldChart_eq σ q₀ hp.1]
  have hJX_eq : tangentCoordChange 𝓘(ℝ, E) q.1 q₀.1 q.1 (fiberJAt σ q (hamFieldAt σ q)) =
      jChart σ q₀ p.1 (hamFieldChart σ q₀ p.1) := by
    rw [jChart_eq σ q₀ hp.1 (hamFieldChart σ q₀ p.1), hamFieldChart_eq σ q₀ hp.1]
    have hq1_self : q.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).source := by
      rw [extChartAt_source]; exact hq_self.1
    have hq1_src : q.1 ∈ (extChartAt 𝓘(ℝ, E) q₀.1).source := by
      rw [extChartAt_source]; exact hq_src.1
    have hcc := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (v := hamFieldAt σ q)
      ⟨⟨hq1_self, hq1_src⟩, hq1_self⟩
    rw [tangentCoordChange_self (I := 𝓘(ℝ, E)) hq1_self] at hcc
    rw [hcc]
  rw [hJX_eq]

private theorem contMDiffAt_tangent_of_chart {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold 𝓘(ℝ, H) 1 N]
    (G : TangentBundle 𝓘(ℝ, H) N → TangentBundle 𝓘(ℝ, H) N)
    (hproj : ∀ v, (G v).1 = v.1)
    (v₀ : TangentBundle 𝓘(ℝ, H) N)
    (g : H × H → H × H)
    (hg_cd : ContDiffOn ℝ ∞ g ((extChartAt 𝓘(ℝ, H) v₀.1).target ×ˢ (Set.univ : Set H)))
    (heq : ∀ p ∈ (extChartAt 𝓘(ℝ, H) v₀.1).target ×ˢ (Set.univ : Set H),
      extChartAt 𝓘(ℝ, H).tangent v₀ (G ((extChartAt 𝓘(ℝ, H).tangent v₀).symm p)) = g p) :
    ContMDiffAt 𝓘(ℝ, H).tangent 𝓘(ℝ, H).tangent ∞ G v₀ := by
  set e := extChartAt 𝓘(ℝ, H).tangent v₀
  have heG : extChartAt 𝓘(ℝ, H).tangent (G v₀) = e := by
    simp only [e, extChartAt, FiberBundle.chartedSpace_chartAt, hproj]
  set U : Set (H × H) := (extChartAt 𝓘(ℝ, H) v₀.1).target ×ˢ (Set.univ : Set H)
  have hU_open : IsOpen U := (isOpen_extChartAt_target v₀.1).prod isOpen_univ
  have hsrc_mem : ∀ x, x ∈ e.source ↔ x.1 ∈ (chartAt H v₀.1).source := by
    intro x
    simp only [e, extChartAt_source, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_source, PartialHomeomorph.prod_source,
      PartialHomeomorph.refl_source, Trivialization.coe_coe,
      Trivialization.mem_source, TangentBundle.trivializationAt_baseSet,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, and_self]
    exact ⟨fun h => h.1, fun h => ⟨h, by
      simp [TangentBundle.trivializationAt_apply, h]⟩⟩
  have hf_fst : ∀ x ∈ e.source, (e x).1 = extChartAt 𝓘(ℝ, H) v₀.1 x.1 := by
    intro x hx
    have hx1 : x.1 ∈ (chartAt H v₀.1).source := (hsrc_mem x).mp hx
    simp only [e, extChartAt, PartialHomeomorph.extend_coe, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_apply, PartialHomeomorph.prod_apply, PartialHomeomorph.refl_apply,
      Trivialization.coe_coe, TangentBundle.trivializationAt_apply, hx1,
      modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    rfl
  have hmemU : e v₀ ∈ U := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [hf_fst v₀ (mem_extChartAt_source _)]
    exact mem_extChartAt_target v₀.1
  have hg_at : ContDiffAt ℝ ∞ g (e v₀) := hg_cd.contDiffAt (hU_open.mem_nhds hmemU)
  have hcont : ContinuousAt G v₀ := by
    have he_cont : ContinuousAt e v₀ :=
      continuousAt_extChartAt (I := 𝓘(ℝ, H).tangent) v₀
    have hg_cont : ContinuousAt g (e v₀) := hg_at.continuousAt
    have hGe_mem : g (e v₀) ∈ e.target := by
      rw [← heq (e v₀) hmemU, e.left_inv (mem_extChartAt_source _)]
      have hsrc : G v₀ ∈ e.source :=
        (hsrc_mem (G v₀)).mpr (by rw [hproj]; exact mem_chart_source H v₀.1)
      exact e.map_source hsrc
    have he_symm : ContinuousAt e.symm (g (e v₀)) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℝ, H).tangent) v₀).continuousAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, H).tangent) v₀).mem_nhds hGe_mem)
    have h1 : ContinuousAt (fun x => e.symm (g (e x))) v₀ :=
      (he_symm.comp hg_cont).comp he_cont
    refine h1.congr ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, H).tangent) v₀).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, H).tangent) v₀)] with x hx
    have hxU : e x ∈ U := by
      refine ⟨?_, Set.mem_univ _⟩
      rw [hf_fst x hx]
      exact (extChartAt 𝓘(ℝ, H) v₀.1).map_source (by rwa [extChartAt_source, ← hsrc_mem])
    rw [← heq (e x) hxU, e.left_inv hx]
    have hGx_src : G x ∈ e.source :=
      (hsrc_mem (G x)).mpr (by rw [hproj]; exact (hsrc_mem x).mp hx)
    exact e.left_inv hGx_src
  refine contMDiffAt_iff.mpr ⟨hcont, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hev : (extChartAt 𝓘(ℝ, H).tangent (G v₀) ∘ G ∘ e.symm) =ᶠ[𝓝 (e v₀)] g := by
    filter_upwards [hU_open.mem_nhds hmemU] with p hp
    dsimp only [Function.comp_def]
    rw [heG]
    exact heq p hp
  exact hg_at.congr_of_eventuallyEq hev

theorem smoothOnTangent_JBigEndo (σ : AN.FloerHamiltonianSimplex M.symp n) :
    letI := isManifold_xBig M n
    letI : IsManifold 𝓘(ℝ, EBig E n) 1 (XBig X n) := IsManifold.of_le (n := ∞) (by simp)
    ContMDiff 𝓘(ℝ, EBig E n).tangent 𝓘(ℝ, EBig E n).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, EBig E n) (XBig X n) =>
        (⟨v.1, JBigEndo σ v.1 v.2⟩ : TangentBundle 𝓘(ℝ, EBig E n) (XBig X n))) := by
  letI := isManifold_xBig M n
  letI : IsManifold 𝓘(ℝ, EBig E n) 1 (XBig X n) := IsManifold.of_le (n := ∞) (by simp)
  intro ⟨q₀, v₀⟩
  exact contMDiffAt_tangent_of_chart
    (fun v : TangentBundle 𝓘(ℝ, EBig E n) (XBig X n) => ⟨v.1, JBigEndo σ v.1 v.2⟩)
    (fun _ => rfl) ⟨q₀, v₀⟩ (jBigChartMap σ q₀)
    (contDiffOn_jBigChartMap σ q₀)
    (fun p hp => extChartAt_JBigEndo_eq σ q₀ v₀ hp)

def JBigAC (σ : AN.FloerHamiltonianSimplex M.symp n) :
    AN.AlmostComplexStructure 𝓘(ℝ, EBig E n) (XBig X n) where
  manifold := isManifold_xBig M n
  finite := by
    letI := M.symp.finite
    infer_instance
  endo := JBigEndo σ
  sq := JBigEndo_sq σ
  smooth Y hY := by
    letI := isManifold_xBig M n
    letI : IsManifold 𝓘(ℝ, EBig E n) 1 (XBig X n) := IsManifold.of_le (n := ∞) (by simp)
    exact (smoothOnTangent_JBigEndo σ).comp hY

/-! ### Compactness bound for tameness and pointwise energy comparison -/

/-- Uniform compactness bound: there exists `M₀ > 0` such that everywhere on `XBig X n`,
both `ω(v, X_H)²` and `ω(v, J X_H)²` are bounded by `M₀ · ω(v, J v)`. -/
theorem exists_ham_energy_bound (σ : AN.FloerHamiltonianSimplex M.symp n) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ (q : XBig X n) (v : TangentSpace 𝓘(ℝ, E) q.1),
      (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2 ≤
        M₀ * M.symp.omega q.1 v (fiberJAt σ q v) ∧
      (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2 ≤
        M₀ * M.symp.omega q.1 v (fiberJAt σ q v) := by
  letI := M.symp.manifold
  letI := M.symp.finite
  letI := compact_xBig M n
  letI := t2_xBig M n
  by_cases hE : Subsingleton E
  · refine ⟨1, zero_lt_one, fun q v => ?_⟩
    have hv : v = 0 := hE.elim v 0
    subst hv
    simp
  · have hS_nonempty : (Metric.sphere (0 : E) 1).Nonempty := by
      haveI : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      refine ⟨‖u‖⁻¹ • u, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have hS_compact : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    -- For each `q₀`, find an open neighborhood `V q₀` and a local constant `C q₀ > 0`.
    have hlocal : ∀ q₀ : XBig X n,
        ∃ (V : Set (XBig X n)) (C : ℝ), IsOpen V ∧ q₀ ∈ V ∧ 0 < C ∧
          ∀ q ∈ V, ∀ v : TangentSpace 𝓘(ℝ, E) q.1,
            (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2 ≤
              C * M.symp.omega q.1 v (fiberJAt σ q v) ∧
            (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2 ≤
              C * M.symp.omega q.1 v (fiberJAt σ q v) := by
      intro q₀
      set e := extChartAt 𝓘(ℝ, EBig E n) q₀
      set U := e.target
      have hU_open : IsOpen U := isOpen_extChartAt_target q₀
      have hq0_U : e q₀ ∈ U := mem_extChartAt_target q₀
      let g : EBig E n × E → ℝ := fun p => formCLM M q₀.1 p.1.1 p.2 (jChart σ q₀ p.1 p.2)
      let f₁ : EBig E n × E → ℝ := fun p => (formCLM M q₀.1 p.1.1 p.2 (hamFieldChart σ q₀ p.1)) ^ 2
      let f₂ : EBig E n × E → ℝ :=
        fun p => (formCLM M q₀.1 p.1.1 p.2 (jChart σ q₀ p.1 (hamFieldChart σ q₀ p.1))) ^ 2
      have hform_cont : ContinuousOn (fun p : EBig E n × E => formCLM M q₀.1 p.1.1) (U ×ˢ Set.univ) := by
        have harg : ContinuousOn (fun p : EBig E n × E => p.1.1) (U ×ˢ Set.univ) :=
          ((clmX E n).comp (ContinuousLinearMap.fst ℝ (EBig E n) E)).continuous.continuousOn
        have heq : (fun p : EBig E n × E => formCLM M q₀.1 p.1.1) =
            (formCLM M q₀.1) ∘ (fun p : EBig E n × E => p.1.1) := by
          funext p; simp only [Function.comp_apply]
        rw [heq]
        exact (contDiffOn_formCLM M q₀.1).continuousOn.comp harg
          (fun p hp => extChartAt_xBig_target_fst q₀ hp.1)
      have hJ_cont : ContinuousOn (fun p : EBig E n × E => jChart σ q₀ p.1 p.2) (U ×ˢ Set.univ) :=
        (contDiffOn_jChart σ q₀).continuousOn
      have hX_cont : ContinuousOn (fun p : EBig E n × E => hamFieldChart σ q₀ p.1) (U ×ˢ Set.univ) := by
        have heq : (fun p : EBig E n × E => hamFieldChart σ q₀ p.1) =
            (hamFieldChart σ q₀) ∘ Prod.fst := by
          funext p; simp only [Function.comp_apply]
        rw [heq]
        exact (contDiffOn_hamFieldChart σ q₀).continuousOn.comp continuousOn_fst (fun p hp => hp.1)
      have hJX_cont : ContinuousOn
          (fun p : EBig E n × E => jChart σ q₀ p.1 (hamFieldChart σ q₀ p.1)) (U ×ˢ Set.univ) := by
        have heq : (fun p : EBig E n × E => jChart σ q₀ p.1 (hamFieldChart σ q₀ p.1)) =
            (fun q : EBig E n × E => jChart σ q₀ q.1 q.2) ∘
              (fun p : EBig E n × E => (p.1, hamFieldChart σ q₀ p.1)) := by
          funext p; simp only [Function.comp_apply]
        rw [heq]
        exact (contDiffOn_jChart σ q₀).continuousOn.comp (continuousOn_fst.prod hX_cont)
          (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have hg_cont : ContinuousOn g (U ×ˢ Set.univ) :=
        (hform_cont.clm_apply continuousOn_snd).clm_apply hJ_cont
      have hf₁_cont : ContinuousOn f₁ (U ×ˢ Set.univ) :=
        ((hform_cont.clm_apply continuousOn_snd).clm_apply hX_cont).pow 2
      have hf₂_cont : ContinuousOn f₂ (U ×ˢ Set.univ) :=
        ((hform_cont.clm_apply continuousOn_snd).clm_apply hJX_cont).pow 2
      -- Relate `g, f₁, f₂` to `M.symp.omega` on `U × E`
      have hrel : ∀ y ∈ U, ∀ u : E,
          let q := e.symm y
          let v := tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u
          g (y, u) = M.symp.omega q.1 v (fiberJAt σ q v) ∧
          f₁ (y, u) = (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2 ∧
          f₂ (y, u) = (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2 := by
        intro y hy u
        set q := e.symm y
        have hy1 : y.1 ∈ (extChartAt 𝓘(ℝ, E) q₀.1).target := extChartAt_xBig_target_fst q₀ hy
        have hq1_src : q.1 ∈ (extChartAt 𝓘(ℝ, E) q₀.1).source :=
          (extChartAt 𝓘(ℝ, E) q₀.1).map_target hy1
        have hq1_self : q.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).source := mem_extChartAt_source _
        have hback : ∀ w : E,
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀.1).symm y.1
              (tangentCoordChange 𝓘(ℝ, E) q.1 q₀.1 q.1 w) = w := by
          intro w
          rw [mfderiv_extChartAt_symm_eq_tangentCoordChange M q₀.1 hy1]
          have hcc := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (v := w)
            ⟨⟨hq1_self, hq1_src⟩, hq1_self⟩
          rw [tangentCoordChange_self (I := 𝓘(ℝ, E)) hq1_self] at hcc
          exact hcc
        have hds : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q₀.1).symm y.1 u =
            tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u := by
          rw [mfderiv_extChartAt_symm_eq_tangentCoordChange M q₀.1 hy1]; rfl
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [g]
          rw [formCLM_eq M q₀.1 hy1, hds, jChart_eq σ q₀ hy u, hback]; rfl
        · dsimp only [f₁]
          rw [formCLM_eq M q₀.1 hy1, hds, hamFieldChart_eq σ q₀ hy, hback]; rfl
        · dsimp only [f₂]
          rw [formCLM_eq M q₀.1 hy1, hds, jChart_eq σ q₀ hy (hamFieldChart σ q₀ y),
            hamFieldChart_eq σ q₀ hy]
          have hcc : tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1
              (tangentCoordChange 𝓘(ℝ, E) q.1 q₀.1 q.1 (hamFieldAt σ q)) = hamFieldAt σ q := by
            have := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (v := hamFieldAt σ q)
              ⟨⟨hq1_self, hq1_src⟩, hq1_self⟩
            rwa [tangentCoordChange_self (I := 𝓘(ℝ, E)) hq1_self] at this
          rw [hcc, hback]; rfl
      -- On `{e q₀} × sphere 0 1`, `g > 0`.
      have hg_pos : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < g (e q₀, u) := by
        intro u hu
        have h1 := (hrel (e q₀) hq0_U u).1
        rw [h1]
        have heq0 : e.symm (e q₀) = q₀ := e.left_inv (mem_extChartAt_source _)
        have hcc : tangentCoordChange 𝓘(ℝ, E) q₀.1 (e.symm (e q₀)).1 (e.symm (e q₀)).1 u = u := by
          rw [heq0, tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source _)]
        have hne : tangentCoordChange 𝓘(ℝ, E) q₀.1 (e.symm (e q₀)).1 (e.symm (e q₀)).1 u ≠ 0 := by
          rw [hcc]
          intro hu0
          have : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
          rw [hu0, norm_zero] at this
          exact zero_ne_one this
        exact σ.tame (paramAt (e.symm (e q₀))) (e.symm (e q₀)).1 _ hne
      -- By compactness of `sphere 0 1`, get `c > 0` and `D ≥ 0` on `{e q₀} × sphere 0 1`
      have hg_slice : ContinuousOn (fun u => g (e q₀, u)) (Metric.sphere 0 1) :=
        hg_cont.comp (continuousOn_const.prod continuousOn_id) (fun u _ => ⟨hq0_U, Set.mem_univ u⟩)
      obtain ⟨u_min, hu_min_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_nonempty hg_slice
      set c := g (e q₀, u_min) / 2
      have hc : 0 < c := half_pos (hg_pos u_min hu_min_mem)
      have hf1_slice : ContinuousOn (fun u => f₁ (e q₀, u)) (Metric.sphere 0 1) :=
        hf₁_cont.comp (continuousOn_const.prod continuousOn_id) (fun u _ => ⟨hq0_U, Set.mem_univ u⟩)
      have hf2_slice : ContinuousOn (fun u => f₂ (e q₀, u)) (Metric.sphere 0 1) :=
        hf₂_cont.comp (continuousOn_const.prod continuousOn_id) (fun u _ => ⟨hq0_U, Set.mem_univ u⟩)
      obtain ⟨u1_max, _, hu1_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hf1_slice
      obtain ⟨u2_max, _, hu2_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hf2_slice
      set D := max (f₁ (e q₀, u1_max)) (f₂ (e q₀, u2_max)) + 1
      have hD_pos : 0 < D := by
        have hnn : 0 ≤ f₁ (e q₀, u1_max) := sq_nonneg _
        have hle : f₁ (e q₀, u1_max) ≤ max (f₁ (e q₀, u1_max)) (f₂ (e q₀, u2_max)) :=
          le_max_left _ _
        dsimp only [D]
        linarith
      -- Open set of `(y, u)` in `U × univ` where `c < g` and `f₁ < D` and `f₂ < D`
      let W : Set (EBig E n × E) :=
        (U ×ˢ Set.univ) ∩ {p | c < g p ∧ f₁ p < D ∧ f₂ p < D}
      have hW_open : IsOpen W := by
        have h1 : IsOpen ((U ×ˢ (Set.univ : Set E)) ∩ g ⁻¹' Ioi c) :=
          hg_cont.isOpen_inter_preimage (hU_open.prod isOpen_univ) isOpen_Ioi
        have h2 : IsOpen ((U ×ˢ (Set.univ : Set E)) ∩ f₁ ⁻¹' Iio D) :=
          hf₁_cont.isOpen_inter_preimage (hU_open.prod isOpen_univ) isOpen_Iio
        have h3 : IsOpen ((U ×ˢ (Set.univ : Set E)) ∩ f₂ ⁻¹' Iio D) :=
          hf₂_cont.isOpen_inter_preimage (hU_open.prod isOpen_univ) isOpen_Iio
        have hEq : W = ((U ×ˢ (Set.univ : Set E)) ∩ g ⁻¹' Ioi c) ∩
            ((U ×ˢ (Set.univ : Set E)) ∩ f₁ ⁻¹' Iio D) ∩
            ((U ×ˢ (Set.univ : Set E)) ∩ f₂ ⁻¹' Iio D) := by
          ext p; simp [W]; tauto
        rw [hEq]
        exact (h1.inter h2).inter h3
      have hsub : {e q₀} ×ˢ Metric.sphere (0 : E) 1 ⊆ W := by
        rintro ⟨y, u⟩ ⟨hy, hu⟩
        rw [Set.mem_singleton_iff] at hy; subst hy
        refine ⟨⟨hq0_U, Set.mem_univ _⟩, ?_, ?_, ?_⟩
        · have hle : g (e q₀, u_min) ≤ g (e q₀, u) := hu_min hu
          have hpos : 0 < g (e q₀, u_min) := hg_pos u_min hu_min_mem
          dsimp only [c]; linarith
        · have hle : f₁ (e q₀, u) ≤ f₁ (e q₀, u1_max) := hu1_max hu
          have hmax : f₁ (e q₀, u1_max) ≤ max (f₁ (e q₀, u1_max)) (f₂ (e q₀, u2_max)) :=
            le_max_left _ _
          dsimp only [D]; linarith
        · have hle : f₂ (e q₀, u) ≤ f₂ (e q₀, u2_max) := hu2_max hu
          have hmax : f₂ (e q₀, u2_max) ≤ max (f₁ (e q₀, u1_max)) (f₂ (e q₀, u2_max)) :=
            le_max_right _ _
          dsimp only [D]; linarith
      obtain ⟨U', V', hU'_open, _, hq0_U', hS_V', hUV_sub⟩ :=
        generalized_tube_lemma isCompact_singleton hS_compact hW_open hsub
      have hq0_U'mem : e q₀ ∈ U' := hq0_U' (Set.mem_singleton _)
      let V : Set (XBig X n) := e.source ∩ e ⁻¹' (U' ∩ U)
      have hV_open : IsOpen V :=
        (continuousOn_extChartAt (I := 𝓘(ℝ, EBig E n)) q₀).isOpen_inter_preimage
          (isOpen_extChartAt_source q₀) (hU'_open.inter hU_open)
      have hq0_V : q₀ ∈ V := ⟨mem_extChartAt_source _, hq0_U'mem, hq0_U⟩
      refine ⟨V, D / c, hV_open, hq0_V, div_pos hD_pos hc, fun q hq v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp
      · set u := tangentCoordChange 𝓘(ℝ, E) q.1 q₀.1 q.1 v
        have hq1_src : q.1 ∈ (extChartAt 𝓘(ℝ, E) q₀.1).source :=
          extChartAt_xBig_source_fst q₀ hq.1
        have hq1_self : q.1 ∈ (extChartAt 𝓘(ℝ, E) q.1).source := mem_extChartAt_source _
        have hv_eq : tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u = v := by
          have := tangentCoordChange_comp (I := 𝓘(ℝ, E)) (v := v)
            ⟨⟨hq1_self, hq1_src⟩, hq1_self⟩
          rwa [tangentCoordChange_self (I := 𝓘(ℝ, E)) hq1_self] at this
        have hu_ne : u ≠ 0 := by
          intro hu0; apply hv; rw [← hv_eq, hu0, map_zero]
        have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        set u_unit := ‖u‖⁻¹ • u
        have hu_unit : u_unit ∈ Metric.sphere (0 : E) 1 := by
          simp [u_unit, norm_smul, inv_mul_cancel₀ hnu.ne']
        have hW_pt : (e q, u_unit) ∈ W := hUV_sub ⟨hq.2.1, hS_V' hu_unit⟩
        have hrel_pt := hrel (e q) hq.2.2 u_unit
        have heq_q : e.symm (e q) = q := e.left_inv hq.1
        have hv_unit : tangentCoordChange 𝓘(ℝ, E) q₀.1 q.1 q.1 u_unit = ‖u‖⁻¹ • v := by
          rw [map_smul, hv_eq]
        have hg_unit : c < M.symp.omega q.1 (‖u‖⁻¹ • v) (fiberJAt σ q (‖u‖⁻¹ • v)) := by
          have h1 := hrel_pt.1
          rw [heq_q, hv_unit] at h1
          have h2 : c < g (e q, u_unit) := hW_pt.2.1
          rwa [h1] at h2
        have hf1_unit : (M.symp.omega q.1 (‖u‖⁻¹ • v) (hamFieldAt σ q)) ^ 2 < D := by
          have h1 := hrel_pt.2.1
          rw [heq_q, hv_unit] at h1
          have h2 : f₁ (e q, u_unit) < D := hW_pt.2.2.1
          rwa [h1] at h2
        have hf2_unit : (M.symp.omega q.1 (‖u‖⁻¹ • v) (fiberJAt σ q (hamFieldAt σ q))) ^ 2 < D := by
          have h1 := hrel_pt.2.2
          rw [heq_q, hv_unit] at h1
          have h2 : f₂ (e q, u_unit) < D := hW_pt.2.2.2
          rwa [h1] at h2
        have hscale_g : M.symp.omega q.1 (‖u‖⁻¹ • v) (fiberJAt σ q (‖u‖⁻¹ • v)) =
            (‖u‖⁻¹) ^ 2 * M.symp.omega q.1 v (fiberJAt σ q v) := by
          rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        have hscale_f1 : (M.symp.omega q.1 (‖u‖⁻¹ • v) (hamFieldAt σ q)) ^ 2 =
            (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2 := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
        have hscale_f2 : (M.symp.omega q.1 (‖u‖⁻¹ • v) (fiberJAt σ q (hamFieldAt σ q))) ^ 2 =
            (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2 := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
        have hinv2_pos : 0 < (‖u‖⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hnu)
        have hg_pos_v : 0 < M.symp.omega q.1 v (fiberJAt σ q v) :=
          σ.tame (paramAt q) q.1 v hv
        constructor
        · have h1 : (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2 ≤
              (D / c) * ((‖u‖⁻¹) ^ 2 * M.symp.omega q.1 v (fiberJAt σ q v)) := by
            calc (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2
                ≤ D := le_of_lt (hscale_f1 ▸ hf1_unit)
              _ = (D / c) * c := by field_simp [hc.ne']
              _ ≤ (D / c) * ((‖u‖⁻¹) ^ 2 * M.symp.omega q.1 v (fiberJAt σ q v)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt (hscale_g ▸ hg_unit)) (div_pos hD_pos hc).le
          have h2 : (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2 ≤
              (‖u‖⁻¹) ^ 2 * ((D / c) * M.symp.omega q.1 v (fiberJAt σ q v)) := by linarith
          exact le_of_mul_le_mul_left h2 hinv2_pos
        · have h1 : (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2 ≤
              (D / c) * ((‖u‖⁻¹) ^ 2 * M.symp.omega q.1 v (fiberJAt σ q v)) := by
            calc (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2
                ≤ D := le_of_lt (hscale_f2 ▸ hf2_unit)
              _ = (D / c) * c := by field_simp [hc.ne']
              _ ≤ (D / c) * ((‖u‖⁻¹) ^ 2 * M.symp.omega q.1 v (fiberJAt σ q v)) :=
                  mul_le_mul_of_nonneg_left (le_of_lt (hscale_g ▸ hg_unit)) (div_pos hD_pos hc).le
          have h2 : (‖u‖⁻¹) ^ 2 * (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2 ≤
              (‖u‖⁻¹) ^ 2 * ((D / c) * M.symp.omega q.1 v (fiberJAt σ q v)) := by linarith
          exact le_of_mul_le_mul_left h2 hinv2_pos
    choose V C hV_open hq0_V hC_pos hbound using hlocal
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open
      (fun q _ => Set.mem_iUnion.mpr ⟨q, hq0_V q⟩)
    let M₁ : ℝ := t.fold max (1 : ℝ) C
    have hM₁_ge_one : 1 ≤ M₁ := by
      have : ∀ (s : Finset (XBig X n)), 1 ≤ s.fold max (1 : ℝ) C := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          exact le_trans ih (le_max_right _ _)
      exact this t
    have hM₁_ge : ∀ a ∈ t, C a ≤ M₁ := by
      intro a ha
      have : ∀ (s : Finset (XBig X n)), a ∈ s → C a ≤ s.fold max (1 : ℝ) C := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; exact absurd h (Finset.not_mem_empty _)
        | @insert b s _ ih =>
          intro hmem
          rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact le_max_left _ _
          · exact le_trans (ih hmem') (le_max_right _ _)
      exact this t ha
    refine ⟨M₁, by linarith, fun q v => ?_⟩
    have hmem : q ∈ ⋃ a ∈ t, V a := ht (Set.mem_univ q)
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨a, ha_t, hq_Va⟩ := hmem
    have hb := hbound a q hq_Va v
    have hnn : 0 ≤ M.symp.omega q.1 v (fiberJAt σ q v) := by
      by_cases hv : v = 0
      · subst hv; simp
      · exact (σ.tame (paramAt q) q.1 v hv).le
    exact ⟨le_trans hb.1 (mul_le_mul_of_nonneg_right (hM₁_ge a ha_t) hnn),
      le_trans hb.2 (mul_le_mul_of_nonneg_right (hM₁_ge a ha_t) hnn)⟩

/-- Chosen global constant `M₀ > 0` from `exists_ham_energy_bound`. -/
def hamBoundM0 (σ : AN.FloerHamiltonianSimplex M.symp n) : ℝ :=
  Classical.choose (exists_ham_energy_bound σ)

theorem hamBoundM0_pos (σ : AN.FloerHamiltonianSimplex M.symp n) : 0 < hamBoundM0 σ :=
  (Classical.choose_spec (exists_ham_energy_bound σ)).1

theorem hamBoundM0_spec (σ : AN.FloerHamiltonianSimplex M.symp n)
    (q : XBig X n) (v : TangentSpace 𝓘(ℝ, E) q.1) :
    (M.symp.omega q.1 v (hamFieldAt σ q)) ^ 2 ≤
      hamBoundM0 σ * M.symp.omega q.1 v (fiberJAt σ q v) ∧
    (M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))) ^ 2 ≤
      hamBoundM0 σ * M.symp.omega q.1 v (fiberJAt σ q v) :=
  (Classical.choose_spec (exists_ham_energy_bound σ)).2 q v

/-- Off-diagonal coupling constant `C₀ := M₀ / (2π)² + 1 > 0`. -/
def couplingC0 (σ : AN.FloerHamiltonianSimplex M.symp n) : ℝ :=
  hamBoundM0 σ / (2 * Real.pi) ^ 2 + 1

theorem couplingC0_pos (σ : AN.FloerHamiltonianSimplex M.symp n) : 0 < couplingC0 σ := by
  unfold couplingC0
  have h1 : 0 < hamBoundM0 σ / (2 * Real.pi) ^ 2 :=
    div_pos (hamBoundM0_pos σ) (sq_pos_of_pos (by positivity))
  linarith

/-- Symplectic weight `K := 2 * C₀ + 1 > 0` on the `T²` factor. -/
def weightK (σ : AN.FloerHamiltonianSimplex M.symp n) : ℝ :=
  2 * couplingC0 σ + 1

theorem weightK_pos (σ : AN.FloerHamiltonianSimplex M.symp n) : 0 < weightK σ := by
  unfold weightK; linarith [couplingC0_pos σ]

theorem weightK_ne_zero (σ : AN.FloerHamiltonianSimplex M.symp n) : weightK σ ≠ 0 :=
  (weightK_pos σ).ne'

/-- Pointwise bound on `|ω_X(v, cylinderA J X_H w)|`. -/
theorem abs_omega_cylinderA_le (σ : AN.FloerHamiltonianSimplex M.symp n)
    (q : XBig X n) (v : TangentSpace 𝓘(ℝ, E) q.1) (w : ℝ × ℝ) :
    |M.symp.omega q.1 v (cylinderA (fiberJAt σ q) (hamFieldAt σ q) w)| ≤
      (1 / 2) * M.symp.omega q.1 v (fiberJAt σ q v) +
        couplingC0 σ * (w.1 ^ 2 + w.2 ^ 2) := by
  have hb := hamBoundM0_spec σ q v
  set g := M.symp.omega q.1 v (fiberJAt σ q v)
  set a1 := M.symp.omega q.1 v (hamFieldAt σ q)
  set a2 := M.symp.omega q.1 v (fiberJAt σ q (hamFieldAt σ q))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hexp : M.symp.omega q.1 v (cylinderA (fiberJAt σ q) (hamFieldAt σ q) w) =
      (w.2 / (2 * Real.pi)) * a1 - (w.1 / (2 * Real.pi)) * a2 := by
    simp only [cylinderA, map_smul, map_sub, smul_eq_mul, a1, a2]
    ring
  rw [hexp]
  -- AM-GM: `|x * y| ≤ (1/4) * g + M₀ * x²` when `y² ≤ M₀ * g`
  have ham_amgm : ∀ (x y : ℝ), y ^ 2 ≤ hamBoundM0 σ * g →
      |x * y| ≤ (1 / 4) * g + hamBoundM0 σ * x ^ 2 := by
    intro x y hy
    have hM := hamBoundM0_pos σ
    have hcross : 4 * hamBoundM0 σ * |x * y| ≤ y ^ 2 + 4 * hamBoundM0 σ ^ 2 * x ^ 2 := by
      have hsq : 0 ≤ (|y| - 2 * hamBoundM0 σ * |x|) ^ 2 := sq_nonneg _
      have habs_y : |y| ^ 2 = y ^ 2 := sq_abs y
      have habs_x : |x| ^ 2 = x ^ 2 := sq_abs x
      rw [abs_mul]
      nlinarith
    have hle : 4 * hamBoundM0 σ * |x * y| ≤
        4 * hamBoundM0 σ * ((1 / 4) * g + hamBoundM0 σ * x ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left hle (by positivity)
  have h1 := ham_amgm (w.2 / (2 * Real.pi)) a1 hb.1
  have h2 := ham_amgm (w.1 / (2 * Real.pi)) a2 hb.2
  have htri : |(w.2 / (2 * Real.pi)) * a1 - (w.1 / (2 * Real.pi)) * a2| ≤
      |(w.2 / (2 * Real.pi)) * a1| + |(w.1 / (2 * Real.pi)) * a2| := abs_sub _ _
  have hsq_nn : 0 ≤ w.1 ^ 2 + w.2 ^ 2 := by positivity
  have hcoeff : hamBoundM0 σ * (w.2 / (2 * Real.pi)) ^ 2 +
      hamBoundM0 σ * (w.1 / (2 * Real.pi)) ^ 2 ≤ couplingC0 σ * (w.1 ^ 2 + w.2 ^ 2) := by
    unfold couplingC0
    have heq : hamBoundM0 σ * (w.2 / (2 * Real.pi)) ^ 2 +
        hamBoundM0 σ * (w.1 / (2 * Real.pi)) ^ 2 =
        (hamBoundM0 σ / (2 * Real.pi) ^ 2) * (w.1 ^ 2 + w.2 ^ 2) := by ring
    rw [heq]
    nlinarith
  linarith

/-- Pointwise evaluation of `ω_big(v, J_big v)`. -/
theorem omegaBig_JBigEndo_apply (σ : AN.FloerHamiltonianSimplex M.symp n)
    (q : XBig X n) (v : TangentSpace 𝓘(ℝ, EBig E n) q) :
    omegaBig M n (weightK σ) q v (JBigEndo σ q v) =
      M.symp.omega q.1 v.1 (fiberJAt σ q v.1) +
      M.symp.omega q.1 v.1 (cylinderA (fiberJAt σ q) (hamFieldAt σ q) v.2.1) +
      weightK σ * (v.2.1.1 ^ 2 + v.2.1.2 ^ 2) +
      ∑ j : Fin n, (v.2.2.1 j ^ 2 + v.2.2.2 j ^ 2) := by
  rw [JBigEndo_apply]
  change M.symp.omega q.1 v.1 (fiberJAt σ q v.1 + cylinderA (fiberJAt σ q) (hamFieldAt σ q) v.2.1) +
    weightK σ * (v.2.1.2 * (cylinderTangentJ v.2.1).1 - v.2.1.1 * (cylinderTangentJ v.2.1).2) +
    ∑ j : Fin n, (v.2.2.1 j * v.2.2.1 j - v.2.2.2 j * (-v.2.2.2 j)) = _
  rw [map_add]
  have hsum : ∑ j : Fin n, (v.2.2.1 j * v.2.2.1 j - v.2.2.2 j * (-v.2.2.2 j)) =
      ∑ j : Fin n, (v.2.2.1 j ^ 2 + v.2.2.2 j ^ 2) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  simp only [cylinderTangentJ]
  ring

set_option maxHeartbeats 400000 in
theorem tame_JBig (σ : AN.FloerHamiltonianSimplex M.symp n) :
    (sympBig M n (weightK σ) (weightK_ne_zero σ)).IsTamedBy (JBigAC σ) := by
  intro q v hv
  change 0 < omegaBig M n (weightK σ) q v (JBigEndo σ q v)
  rw [omegaBig_JBigEndo_apply]
  have hbound := abs_omega_cylinderA_le σ q v.1 v.2.1
  have habs_neg : -(M.symp.omega q.1 v.1 (cylinderA (fiberJAt σ q) (hamFieldAt σ q) v.2.1)) ≤
      (1 / 2) * M.symp.omega q.1 v.1 (fiberJAt σ q v.1) +
        couplingC0 σ * (v.2.1.1 ^ 2 + v.2.1.2 ^ 2) :=
    le_trans (neg_le_abs _) hbound
  have hlower : (1 / 2) * M.symp.omega q.1 v.1 (fiberJAt σ q v.1) +
      (couplingC0 σ + 1) * (v.2.1.1 ^ 2 + v.2.1.2 ^ 2) +
      ∑ j : Fin n, (v.2.2.1 j ^ 2 + v.2.2.2 j ^ 2) ≤
      M.symp.omega q.1 v.1 (fiberJAt σ q v.1) +
      M.symp.omega q.1 v.1 (cylinderA (fiberJAt σ q) (hamFieldAt σ q) v.2.1) +
      weightK σ * (v.2.1.1 ^ 2 + v.2.1.2 ^ 2) +
      ∑ j : Fin n, (v.2.2.1 j ^ 2 + v.2.2.2 j ^ 2) := by
    unfold weightK; linarith
  have h1_nn : 0 ≤ M.symp.omega q.1 v.1 (fiberJAt σ q v.1) := by
    by_cases hv1 : v.1 = 0
    · rw [hv1]; simp
    · exact (σ.tame (paramAt q) q.1 v.1 hv1).le
  have h2_nn : 0 ≤ (couplingC0 σ + 1) * (v.2.1.1 ^ 2 + v.2.1.2 ^ 2) := by
    have := couplingC0_pos σ; positivity
  have h3_nn : 0 ≤ ∑ j : Fin n, (v.2.2.1 j ^ 2 + v.2.2.2 j ^ 2) :=
    Finset.sum_nonneg fun j _ => by positivity
  by_cases hv1 : v.1 ≠ 0
  · have h1_pos : 0 < M.symp.omega q.1 v.1 (fiberJAt σ q v.1) :=
      σ.tame (paramAt q) q.1 v.1 hv1
    linarith
  · push_neg at hv1
    by_cases hvT : v.2.1 ≠ 0
    · have hsq_pos : 0 < v.2.1.1 ^ 2 + v.2.1.2 ^ 2 := by
        by_contra hle; push_neg at hle
        have h1 : v.2.1.1 = 0 := by nlinarith [sq_nonneg v.2.1.1, sq_nonneg v.2.1.2]
        have h2 : v.2.1.2 = 0 := by nlinarith [sq_nonneg v.2.1.1, sq_nonneg v.2.1.2]
        exact hvT (Prod.ext h1 h2)
      have h2_pos : 0 < (couplingC0 σ + 1) * (v.2.1.1 ^ 2 + v.2.1.2 ^ 2) :=
        mul_pos (by linarith [couplingC0_pos σ]) hsq_pos
      linarith
    · push_neg at hvT
      have hvP : v.2.2 ≠ 0 := by
        intro hP
        exact hv (Prod.ext hv1 (Prod.ext hvT hP))
      have h3_pos : 0 < ∑ j : Fin n, (v.2.2.1 j ^ 2 + v.2.2.2 j ^ 2) := by
        by_contra hle; push_neg at hle
        have hall : ∀ j ∈ (Finset.univ : Finset (Fin n)), v.2.2.1 j ^ 2 + v.2.2.2 j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp
            (le_antisymm hle h3_nn)
        apply hvP
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · change v.2.2.1 j = 0
          have := hall j (Finset.mem_univ j)
          nlinarith [sq_nonneg (v.2.2.1 j), sq_nonneg (v.2.2.2 j)]
        · change v.2.2.2 j = 0
          have := hall j (Finset.mem_univ j)
          nlinarith [sq_nonneg (v.2.2.1 j), sq_nonneg (v.2.2.2 j)]
      exact lt_of_lt_of_le
        (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (by norm_num) h1_nn) h2_nn) h3_pos)
        hlower

def JBigTame (σ : AN.FloerHamiltonianSimplex M.symp n) :
    GW.TameJ (M_big M n (weightK σ) (weightK_ne_zero σ)) where
  ac := JBigAC σ
  smooth := smoothOnTangent_JBigEndo σ
  tame := tame_JBig σ

end LocalCharts
end TargetSpace

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget
end
