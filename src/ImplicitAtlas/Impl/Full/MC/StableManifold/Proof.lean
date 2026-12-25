import ImplicitAtlas.Impl.Full.MC.StableManifold.Linear
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof

/-!
# The stable manifold theorem for the Morse critical points of a closed symplectic manifold

Pardon §10.5, pp.106–108.  At a critical point the gradient of `f` linearises to the endomorphism
`A` with `g(Av, w) = Hess(v, w)`, which is `g`-symmetric and invertible.  A `g`-orthonormal
eigenbasis gives coordinates in which `StableManifold.leaf_of_model` applies; the unstable
manifold is the stable manifold of `-f` for the time reversed flow.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.StableManifold

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] GradientFlowExistence.t2_normed


/-! ### The chart at a critical point -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M)

/-- The almost complex structure in the chart at `p`. -/
def jChart [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (z : E × E) : E :=
  (extChartAt 𝓘(ℝ, E).tangent (⟨p, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
    ⟨(extChartAt 𝓘(ℝ, E) p).symm z.1,
      J.val.ac.endo ((extChartAt 𝓘(ℝ, E) p).symm z.1) (psi p z.1 z.2)⟩).2

theorem jChart_eq [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (y b : E) :
    jChart M J p (y, b) = tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y) p
      ((extChartAt 𝓘(ℝ, E) p).symm y)
      (J.val.ac.endo ((extChartAt 𝓘(ℝ, E) p).symm y) (psi p y b)) := rfl

theorem psi_jChart [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) (b : E) :
    psi p y (jChart M J p (y, b)) =
      (show E from J.val.ac.endo ((extChartAt 𝓘(ℝ, E) p).symm y) (psi p y b)) := by
  rw [jChart_eq]
  exact psi_coord p y hy _

theorem contDiffOn_jChart [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) :
    ContDiffOn ℝ ∞ (jChart M J p) ((extChartAt 𝓘(ℝ, E) p).target ×ˢ univ) := by
  have hsrc : ∀ q : X, q ∈ (chartAt E p).source → ∀ v : E,
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E) X) ∈
        (chartAt (ModelProd E E) (⟨p, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)).source := by
    intro q hq v
    rw [TangentBundle.mem_chart_source_iff]
    exact hq
  have hq : ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target,
      (extChartAt 𝓘(ℝ, E) p).symm y ∈ (chartAt E p).source := fun y hy => by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) p).map_target hy
  have hTval : ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target, ∀ b : E,
      extChartAt 𝓘(ℝ, E).tangent (⟨p, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)
        ⟨(extChartAt 𝓘(ℝ, E) p).symm y, psi p y b⟩ = (y, b) := by
    intro y hy b
    show (extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm y),
      tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y) p
        ((extChartAt 𝓘(ℝ, E) p).symm y) (psi p y b)) = (y, b)
    rw [(extChartAt 𝓘(ℝ, E) p).right_inv hy, coord_psi p y hy b]
  have hsymm : ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target, ∀ b : E,
      (extChartAt 𝓘(ℝ, E).tangent (⟨p, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)).symm (y, b) =
        ⟨(extChartAt 𝓘(ℝ, E) p).symm y, psi p y b⟩ := by
    intro y hy b
    rw [← hTval y hy b]
    refine (extChartAt 𝓘(ℝ, E).tangent
      (⟨p, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X)).left_inv ?_
    rw [extChartAt_source]
    exact hsrc _ (hq y hy) _
  intro z hz
  have hy : z.1 ∈ (extChartAt 𝓘(ℝ, E) p).target := hz.1
  have hsm : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, J.val.ac.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      ⟨(extChartAt 𝓘(ℝ, E) p).symm z.1, psi p z.1 z.2⟩ := J.val.smooth _
  have h := ((contMDiffAt_iff_of_mem_source
    (x := (⟨p, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X))
    (y := (⟨p, (0 : E)⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hsrc _ (hq _ hy) _) (hsrc _ (hq _ hy) _)).mp hsm).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, hTval z.1 hy z.2] at h
  refine (h.snd.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hopen : IsOpen ((extChartAt 𝓘(ℝ, E) p).target ×ˢ (univ : Set E)) :=
    (isOpen_extChartAt_target p).prod isOpen_univ
  filter_upwards [hopen.mem_nhds hz] with z' hz'
  simp only [Function.comp_apply]
  rw [show z' = (z'.1, z'.2) from rfl, hsymm z'.1 hz'.1 z'.2]
  rfl

theorem jChart_add [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (y b b' : E) :
    jChart M J p (y, b + b') = jChart M J p (y, b) + jChart M J p (y, b') := by
  simp only [jChart_eq]
  change (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) _ p _)
      ((show E →L[ℝ] E from J.val.ac.endo _) ((show E →L[ℝ] E from psi p y) (b + b'))) = _
  rw [map_add, map_add, map_add]
  rfl

theorem jChart_smul [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (y : E) (r : ℝ) (b : E) :
    jChart M J p (y, r • b) = r • jChart M J p (y, b) := by
  simp only [jChart_eq]
  change (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) _ p _)
      ((show E →L[ℝ] E from J.val.ac.endo _) ((show E →L[ℝ] E from psi p y) (r • b))) = _
  rw [map_smul, map_smul, map_smul]
  rfl

/-- `jChart` as a linear map in the vector. -/
def jLin [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (y : E) : E →ₗ[ℝ] E where
  toFun b := jChart M J p (y, b)
  map_add' := jChart_add M J p y
  map_smul' := jChart_smul M J p y

/-- The metric in the chart at `p`. -/
def gChart [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (y : E) (v w : E) : ℝ :=
  metric J ((extChartAt 𝓘(ℝ, E) p).symm y) (psi p y v) (psi p y w)

theorem chartForm_continuousAt [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (v w : E) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    letI := M.symp.manifold
    DifferentiableAt ℝ (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y v w) y := by
  letI := M.symp.manifold
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  exact ((M.symp.smooth p v w).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hy)).differentiableAt hd1

/-- The symplectic form in the chart, expanded in a basis in its first argument. -/
theorem chartForm_expand_left [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] (p : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) (v w : E) :
    letI := M.symp.manifold
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y v w =
      ∑ i, (Module.finBasis ℝ E).repr v i *
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (Module.finBasis ℝ E i) w := by
  letI := M.symp.manifold
  let B : E →ₗ[ℝ] ℝ :=
    { toFun := fun v => M.symp.omega ((extChartAt 𝓘(ℝ, E) p).symm y) (psi p y v) (psi p y w)
      map_add' := fun a b => by
        change M.symp.omega _ ((show E →L[ℝ] E from psi p y) (a + b)) (psi p y w) = _
        rw [map_add]
        exact LinearMap.BilinForm.add_left _ _ _
      map_smul' := fun r a => by
        change M.symp.omega _ ((show E →L[ℝ] E from psi p y) (r • a)) (psi p y w) = _
        rw [map_smul]
        exact LinearMap.BilinForm.smul_left _ _ _ }
  have h : ∀ v, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y v w = B v := fun v =>
    chart_form_eq M p y hy v w
  rw [h]
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, h]

theorem gChart_eq [IsManifold 𝓘(ℝ, E) ∞ X] (p : X) (y : E)
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) (v w : E) :
    letI := M.symp.manifold
    gChart M J p y v w =
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y v (jChart M J p (y, w)) := by
  letI := M.symp.manifold
  rw [chart_form_eq M p y hy, psi_jChart M J p y hy]
  rfl

theorem gChart_continuousAt [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] (p : X) (v w : E)
    (y : E) (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ContinuousAt (fun y => gChart M J p y v w) y := by
  letI := M.symp.manifold
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hj : ContinuousAt (fun y => jChart M J p (y, w)) y := by
    have h1 : ContinuousAt (jChart M J p) (y, w) :=
      (contDiffOn_jChart M J p).continuousOn.continuousAt
        ((hopen.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)
    exact ContinuousAt.comp (g := jChart M J p) (f := fun y => (y, w)) h1
      (continuousAt_id.prod continuousAt_const)
  have h2 : ContinuousAt (fun y => ∑ i, (Module.finBasis ℝ E).repr v i *
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (Module.finBasis ℝ E i)
        (jChart M J p (y, w))) y := by
    refine tendsto_finset_sum _ fun i _ => Tendsto.const_mul _ ?_
    have h3 : ∀ z ∈ (extChartAt 𝓘(ℝ, E) p).target, ∀ b : E,
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z (Module.finBasis ℝ E i) b =
          ∑ j, (Module.finBasis ℝ E).repr b j * AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z
            (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) := by
      intro z hz b
      have hs : ∀ a b : E, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z a b =
          -AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z b a := fun a b => by
        rw [chart_form_eq M p z hz, chart_form_eq M p z hz]
        exact M.symp.skew _ _ _
      rw [hs, chartForm_expand_left M p z hz, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs (Module.finBasis ℝ E i)]
      ring
    have h4 : ContinuousAt (fun z => ∑ j, (Module.finBasis ℝ E).repr (jChart M J p (z, w)) j *
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z (Module.finBasis ℝ E i)
          (Module.finBasis ℝ E j)) y := by
      refine tendsto_finset_sum _ fun j _ => Tendsto.mul ?_
        (chartForm_continuousAt M p _ _ y hy).continuousAt
      exact (LinearMap.toContinuousLinearMap
        ((Module.finBasis ℝ E).coord j)).continuous.continuousAt.comp hj
    refine h4.congr ?_
    filter_upwards [hopen.mem_nhds hy] with z hz using (h3 z hz _).symm
  refine h2.congr ?_
  filter_upwards [hopen.mem_nhds hy] with z hz
  rw [gChart_eq M J p z hz, chartForm_expand_left M p z hz]

end Chart

/-! ### The linearized gradient -/

section Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
  (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)

include hf in
/-- At a critical point `g(Av, w) = Hess(v, w)` for the derivative `A` of the gradient. -/
theorem metric_fderiv_gradient [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
    [CompactSpace X] [T2Space X] (p : X) (hp : p ∈ criticalLocus E f) (v w : E) :
    metric J p (fderiv ℝ (chartField (MC.gradient J f) p) (extChartAt 𝓘(ℝ, E) p p) v) w =
      hessian E f p v w := by
  letI := M.symp.manifold
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) p p := ⟨_, rfl⟩
  rw [← hy0def]
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hy0def]
    exact mem_extChartAt_target p
  have hq0 : (extChartAt 𝓘(ℝ, E) p).symm y0 = p := by
    rw [hy0def]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (mem_extChartAt_source p)
  have hpsi0 : ∀ b : E, psi p y0 b = b := by
    intro b
    have h1 := psi_coord p y0 hy0 b
    have h2 : tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y0) p
        ((extChartAt 𝓘(ℝ, E) p).symm y0) b = b := by
      rw [hq0]
      exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source p)
    rw [h2] at h1
    exact h1
  have hgp : MC.gradient J f p = 0 := (mem_criticalLocus_iff M J f hf p).mp hp
  have hHp : AN.hamiltonianField M.symp f p = 0 := by
    have h1 := gradient_graph J f p
    rw [hgp, map_zero, zero_add] at h1
    exact h1
  obtain ⟨Xh, hXh⟩ : ∃ Xh : E → E, Xh = chartField (AN.hamiltonianField M.symp f) p := ⟨_, rfl⟩
  have hXhs : ContDiffOn ℝ ∞ Xh (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hXh]
    exact contDiffOn_chartField _ (contMDiff_hamiltonian M f hf) p
  have hXhd : HasFDerivAt Xh (fderiv ℝ Xh y0) y0 :=
    ((hXhs.contDiffAt (hopen.mem_nhds hy0)).differentiableAt hd1).hasFDerivAt
  have hpsiX : ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target, psi p y (Xh y) =
      (show E from AN.hamiltonianField M.symp f ((extChartAt 𝓘(ℝ, E) p).symm y)) := by
    intro y hy
    rw [hXh, chartField_eq]
    exact psi_coord p y hy _
  have hXh0 : Xh y0 = 0 := by
    rw [hXh, chartField_eq]
    have h1 : AN.hamiltonianField M.symp f ((extChartAt 𝓘(ℝ, E) p).symm y0) = 0 := by
      rw [hq0]
      exact hHp
    rw [h1]
    exact map_zero _
  -- the Hamiltonian identity in the chart
  have hid : ∀ y ∈ (extChartAt 𝓘(ℝ, E) p).target,
      AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (Xh y) w =
        fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y w := by
    intro y hy
    rw [chart_form_eq M p y hy, hpsiX y hy, fderiv_chart f hf p y hy w]
    exact AN.hamiltonianField_spec M.symp f _ _
  have hL : HasFDerivAt (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (Xh y) w)
      (∑ i, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y0 (Module.finBasis ℝ E i) w •
        (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
          (fderiv ℝ Xh y0)) y0 := by
    have h1 : HasFDerivAt (fun y => ∑ i,
        (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)) (Xh y) *
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (Module.finBasis ℝ E i) w)
        (∑ i, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y0 (Module.finBasis ℝ E i) w •
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
            (fderiv ℝ Xh y0)) y0 := by
      refine HasFDerivAt.sum fun i _ => ?_
      have h2 := ((LinearMap.toContinuousLinearMap
        ((Module.finBasis ℝ E).coord i)).hasFDerivAt.comp y0 hXhd).mul
        (chartForm_continuousAt M p (Module.finBasis ℝ E i) w y0 hy0).hasFDerivAt
      have e0 : (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)) (Xh y0) = 0 := by
        rw [hXh0, map_zero]
      simp only [Function.comp_apply, e0, zero_smul, zero_add] at h2
      exact h2
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy0] with y hy
    exact chartForm_expand_left M p y hy (Xh y) w
  have hgs : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p).target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  have hg2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0 :=
    ((hgs.contDiffAt (hopen.mem_nhds hy0)).fderiv_right (m := ∞)
      (by exact_mod_cast le_refl _)).differentiableAt hd1
  have hR : HasFDerivAt (fun y => fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y w)
      ((fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0).flip w) y0 := by
    have := hg2.hasFDerivAt.clm_apply (hasFDerivAt_const w y0)
    simpa using this
  have hR' : HasFDerivAt (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y (Xh y) w)
      ((fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0).flip w) y0 := by
    refine hR.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy0] with y hy using hid y hy
  have hDX := DFunLike.congr_fun (hL.unique hR') v
  have hhess : hessian E f p v w =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0 v w := by
    rw [hy0def]
    rfl
  have hform : AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p y0 (fderiv ℝ Xh y0 v) w =
      hessian E f p v w := by
    rw [hhess, chartForm_expand_left M p y0 hy0]
    refine Eq.trans ?_ hDX
    rw [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  -- the gradient in the chart
  have hgrad : chartField (MC.gradient J f) p =ᶠ[𝓝 y0] fun y => jChart M J p (y, Xh y) := by
    filter_upwards [hopen.mem_nhds hy0] with y hy
    rw [chartField_eq, jChart_eq, hpsiX y hy]
    rfl
  have hjs : ContDiffOn ℝ ∞ (jChart M J p) ((extChartAt 𝓘(ℝ, E) p).target ×ˢ univ) :=
    contDiffOn_jChart M J p
  have hjd : ∀ i, DifferentiableAt ℝ (fun y => jChart M J p (y, Module.finBasis ℝ E i)) y0 := by
    intro i
    have h1 : DifferentiableAt ℝ (jChart M J p) (y0, Module.finBasis ℝ E i) :=
      (hjs.contDiffAt ((hopen.prod isOpen_univ).mem_nhds ⟨hy0, trivial⟩)).differentiableAt hd1
    exact DifferentiableAt.comp (g := jChart M J p) (f := fun y => (y, Module.finBasis ℝ E i)) y0
      h1 (differentiableAt_id.prod (differentiableAt_const _))
  have hD : HasFDerivAt (fun y => jChart M J p (y, Xh y))
      (∑ i, ((LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
        (fderiv ℝ Xh y0)).smulRight (jChart M J p (y0, Module.finBasis ℝ E i))) y0 := by
    have h1 : HasFDerivAt (fun y => ∑ i,
        (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)) (Xh y) •
          jChart M J p (y, Module.finBasis ℝ E i))
        (∑ i, ((LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
          (fderiv ℝ Xh y0)).smulRight (jChart M J p (y0, Module.finBasis ℝ E i))) y0 := by
      refine HasFDerivAt.sum fun i _ => ?_
      have h2 := ((LinearMap.toContinuousLinearMap
        ((Module.finBasis ℝ E).coord i)).hasFDerivAt.comp y0 hXhd).smul (hjd i).hasFDerivAt
      have e0 : (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)) (Xh y0) = 0 := by
        rw [hXh0, map_zero]
      simp only [Function.comp_apply, e0, zero_smul, zero_add] at h2
      exact h2
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change jLin M J p y (Xh y) = ∑ i, (Module.finBasis ℝ E).repr (Xh y) i •
      jLin M J p y (Module.finBasis ℝ E i)
    conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr (Xh y)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hA : fderiv ℝ (chartField (MC.gradient J f) p) y0 v =
      jChart M J p (y0, fderiv ℝ Xh y0 v) := by
    rw [hgrad.fderiv_eq, hD.fderiv, ContinuousLinearMap.sum_apply]
    change _ = jLin M J p y0 (fderiv ℝ Xh y0 v)
    conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr (fderiv ℝ Xh y0 v)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  have hj0 : ∀ b : E, jChart M J p (y0, b) = (show E from J.val.ac.endo p b) := by
    intro b
    have h1 := psi_jChart M J p y0 hy0 b
    rw [hpsi0, hpsi0, hq0] at h1
    exact h1
  rw [hA, hj0]
  change M.symp.omega p (J.val.ac.endo p (fderiv ℝ Xh y0 v)) (J.val.ac.endo p w) = _
  rw [J.property.2, ← hform, chart_form_eq M p y0 hy0, hpsi0, hpsi0, hq0]

end Linear

/-! ### The stable manifold -/

section Half

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}

theorem half (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (p : X) (hp : p ∈ criticalLocus E f)
    (hinj : Function.Injective (hessian E f p)) (F : GradientFlow J f) :
    ∃ k m : ℕ, k + m = Module.finrank ℝ E ∧ morseIndex E f p = k ∧
      k ∈ negativeDimensions E f p ∧
      sSup {d | ∃ W : Submodule ℝ E, Module.finrank ℝ W = d ∧
        ∀ v ∈ W, v ≠ 0 → -(hessian E f p v v) < 0} = m ∧
      LeafChartStatement F (stable F p) atTop k ∧
      leafTangent F atTop p = hessianDirections J f p (Set.Iio 0) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) p p := ⟨_, rfl⟩
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hy0def]
    exact mem_extChartAt_target p
  have hq0 : (extChartAt 𝓘(ℝ, E) p).symm y0 = p := by
    rw [hy0def]
    exact (extChartAt 𝓘(ℝ, E) p).left_inv (mem_extChartAt_source p)
  have hpsi0 : ∀ b : E, psi p y0 b = b := by
    intro b
    have h1 := psi_coord p y0 hy0 b
    have h2 : tangentCoordChange 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y0) p
        ((extChartAt 𝓘(ℝ, E) p).symm y0) b = b := by
      rw [hq0]
      exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source p)
    rw [h2] at h1
    exact h1
  have hgp : MC.gradient J f p = 0 := (mem_criticalLocus_iff M J f hf p).mp hp
  -- the metric and the linearized gradient at `p`
  obtain ⟨g, hg⟩ : ∃ g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v w, g v w = metric J p v w := by
    refine ⟨LinearMap.mk₂ ℝ (fun v w => metric J p v w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a b c
      exact LinearMap.BilinForm.add_left _ _ _
    · intro r a b
      exact LinearMap.BilinForm.smul_left _ _ _
    · intro a b c
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (b + c)) = _
      rw [map_add]
      exact LinearMap.BilinForm.add_right _ _ _
    · intro r a b
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (r • b)) = _
      rw [map_smul]
      exact LinearMap.BilinForm.smul_right _ _ _
  obtain ⟨V, hVdef⟩ : ∃ V : ∀ x : X, TangentSpace 𝓘(ℝ, E) x, V = MC.gradient J f := ⟨_, rfl⟩
  have hVs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hVdef]
    exact contMDiff_gradient M J f hf
  obtain ⟨A, hAdef⟩ : ∃ A : E →L[ℝ] E, A = fderiv ℝ (chartField V p) y0 := ⟨_, rfl⟩
  have hgA : ∀ v w, g (A v) w = hessian E f p v w := by
    intro v w
    rw [hg, hAdef, hVdef, hy0def]
    exact metric_fderiv_gradient M J f hf p hp v w
  have hHsym : ∀ v w, hessian E f p v w = hessian E f p w v := by
    intro v w
    have hgs : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (extChartAt 𝓘(ℝ, E) p).target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hg2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0 :=
      ((hgs.contDiffAt (hopen.mem_nhds hy0)).fderiv_right (m := ∞)
        (by exact_mod_cast le_refl _)).differentiableAt hd1
    have h1 : ∀ᶠ y in 𝓝 y0, HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y) y := by
      filter_upwards [hopen.mem_nhds hy0] with y hy
      exact ((hgs.contDiffAt (hopen.mem_nhds hy)).differentiableAt hd1).hasFDerivAt
    have h2 := second_derivative_symmetric_of_eventually h1 hg2.hasFDerivAt v w
    rw [hy0def] at h2
    exact h2
  have hgsym : ∀ v w, g v w = g w v := fun v w => by
    rw [hg, hg]
    exact metric_symm J p v w
  have hgpos : ∀ v, v ≠ 0 → 0 < g v v := fun v hv => by
    rw [hg]
    exact metric_pos J p v hv
  obtain ⟨k, m, a, b, L, ha, hb, hAL, hgL⟩ := exists_eigenframe g hgsym hgpos A.toLinearMap
    (fun v w => by
      change g (A v) w = g v (A w)
      rw [hgA, hgsym v, hgA, hHsym])
    (fun v v' h => by
      have h1 : hessian E f p v = hessian E f p v' := by
        refine ContinuousLinearMap.ext fun w => ?_
        rw [← hgA, ← hgA]
        exact congrArg (fun z => g z w) h
      exact hinj h1)
  have hH : ∀ z z' : Ph k m, hessian E f p (L z) (L z') =
      -(∑ i, a i * z.1 i * z'.1 i) + ∑ j, b j * z.2 j * z'.2 j := by
    intro z z'
    rw [← hgA]
    change g (A.toLinearMap (L z)) (L z') = _
    rw [hAL, hgL, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hHd : ∀ z : Ph k m, hessian E f p (L z) (L z) =
      -(∑ i, a i * z.1 i ^ 2) + ∑ j, b j * z.2 j ^ 2 := by
    intro z
    rw [hH]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hkg : IsGreatest (negativeDimensions E f p) k :=
    isGreatest_negative (fun v w => hessian E f p v w) k m a b ha hb L hHd
  have hmg : IsGreatest {d | ∃ W : Submodule ℝ E, Module.finrank ℝ W = d ∧
      ∀ v ∈ W, v ≠ 0 → -(hessian E f p v v) < 0} m := by
    let L' : Ph m k ≃ₗ[ℝ] E := (LinearEquiv.prodComm ℝ (Fin m → ℝ) (Fin k → ℝ)).trans L
    refine isGreatest_negative (fun v w => -(hessian E f p v w)) m k b a hb ha L' fun z => ?_
    change -(hessian E f p (L (z.2, z.1)) (L (z.2, z.1))) = _
    rw [hHd]
    ring
  have hkm : k + m = Module.finrank ℝ E := by
    rw [← L.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  -- the chart adapted to the splitting
  obtain ⟨vc, rc, hvc, hrc, hball, hvcV⟩ := exists_cutoff V hVs p
  rw [← hy0def] at hball hvcV
  obtain ⟨Lc, hLc⟩ : ∃ Lc : Ph k m ≃L[ℝ] E, ∀ z, Lc z = L z :=
    ⟨L.toContinuousLinearEquiv, fun _ => rfl⟩
  have haff : ContDiff ℝ ∞ fun u : Ph k m => y0 + Lc u := contDiff_const.add Lc.contDiff
  have hUopen : IsOpen {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc} :=
    Metric.isOpen_ball.preimage haff.continuous
  have hU0 : (0 : Ph k m) ∈ {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc} := by
    show y0 + Lc 0 ∈ Metric.ball y0 rc
    rw [map_zero, add_zero]
    exact Metric.mem_ball_self hrc
  have hOopen : IsOpen ((chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' Metric.ball y0 rc) := by
    have h1 : ContinuousOn (extChartAt 𝓘(ℝ, E) p) (chartAt E p).source := by
      rw [← extChartAt_source 𝓘(ℝ, E)]
      exact continuousOn_extChartAt p
    exact h1.isOpen_inter_preimage (chartAt E p).open_source Metric.isOpen_ball
  obtain ⟨φ, hφdef⟩ : ∃ φ : Ph k m → X,
      φ = fun u => (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : X → Ph k m,
      κ = fun x => Lc.symm (extChartAt 𝓘(ℝ, E) p x - y0) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Ph k m → Ph k m, W = fun u => Lc.symm (vc (y0 + Lc u)) := ⟨_, rfl⟩
  have hφv : ∀ u, φ u = (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) := fun u => by rw [hφdef]
  have hφ0 : φ 0 = p := by rw [hφv, map_zero, add_zero, hq0]
  have hφ : ContMDiffOn 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) ∞ φ
      {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc} := by
    rw [hφdef]
    exact (contMDiffOn_extChartAt_symm (n := ∞) p).comp haff.contMDiff.contMDiffOn
      fun u hu => hball hu
  have hκ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Ph k m) ∞ κ
      ((chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' Metric.ball y0 rc) := by
    rw [hκdef]
    have h1 : ContDiff ℝ ∞ fun y : E => Lc.symm (y - y0) :=
      Lc.symm.contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (n := ∞) (x := p)).mono inter_subset_left)
  have hφO : MapsTo φ {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc}
      ((chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' Metric.ball y0 rc) := by
    intro u hu
    have ht := hball hu
    rw [hφv]
    constructor
    · rw [← extChartAt_source 𝓘(ℝ, E)]
      exact (extChartAt 𝓘(ℝ, E) p).map_target ht
    · show extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) ∈ Metric.ball y0 rc
      rw [(extChartAt 𝓘(ℝ, E) p).right_inv ht]
      exact hu
  have hκU : MapsTo κ ((chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' Metric.ball y0 rc)
      {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc} := by
    intro x hx
    show y0 + Lc (κ x) ∈ Metric.ball y0 rc
    have e : y0 + Lc (κ x) = extChartAt 𝓘(ℝ, E) p x := by
      rw [hκdef]
      simp
    rw [e]
    exact hx.2
  have hκφ : ∀ u ∈ {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc}, κ (φ u) = u := by
    intro u hu
    rw [hκdef, hφv]
    show Lc.symm (extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u)) - y0) = u
    rw [(extChartAt 𝓘(ℝ, E) p).right_inv (hball hu), add_sub_cancel_left,
      Lc.symm_apply_apply]
  have hφκ : ∀ x ∈ (chartAt E p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' Metric.ball y0 rc,
      φ (κ x) = x := by
    intro x hx
    have e : y0 + Lc (κ x) = extChartAt 𝓘(ℝ, E) p x := by
      rw [hκdef]
      simp
    rw [hφv, e]
    refine (extChartAt 𝓘(ℝ, E) p).left_inv ?_
    rw [extChartAt_source]
    exact hx.1
  have hW : ContDiff ℝ ∞ W := by
    rw [hWdef]
    exact Lc.symm.contDiff.comp (hvc.comp haff)
  have hfield0 : chartField V p y0 = 0 := by
    rw [chartField_eq]
    have h1 : V ((extChartAt 𝓘(ℝ, E) p).symm y0) = 0 := by
      rw [hq0, hVdef]
      exact hgp
    rw [h1]
    exact map_zero _
  have hW0 : W 0 = 0 := by
    rw [hWdef]
    show Lc.symm (vc (y0 + Lc 0)) = 0
    rw [map_zero, add_zero, hvcV y0 (Metric.mem_ball_self hrc), hfield0, map_zero]
  have hDW : ∀ z : Ph k m, fderiv ℝ W 0 z = (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := by
    intro z
    have hvA : fderiv ℝ vc y0 = A := by
      rw [hAdef]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [Metric.ball_mem_nhds y0 hrc] with y hy using hvcV y hy
    have h1 : HasFDerivAt (fun u : Ph k m => y0 + Lc u) (Lc : Ph k m →L[ℝ] E) 0 :=
      (Lc : Ph k m →L[ℝ] E).hasFDerivAt.const_add y0
    have h2 : HasFDerivAt vc (fderiv ℝ vc y0) ((fun u : Ph k m => y0 + Lc u) 0) := by
      have e : (fun u : Ph k m => y0 + Lc u) 0 = y0 := by simp
      rw [e]
      exact ((hvc.differentiable hd1) y0).hasFDerivAt
    have h3 : HasFDerivAt W ((Lc.symm : E →L[ℝ] Ph k m).comp
        ((fderiv ℝ vc y0).comp (Lc : Ph k m →L[ℝ] E))) 0 := by
      rw [hWdef]
      exact (Lc.symm : E →L[ℝ] Ph k m).hasFDerivAt.comp 0 (h2.comp 0 h1)
    rw [h3.fderiv]
    change Lc.symm (fderiv ℝ vc y0 (Lc z)) = _
    have h4 : A (L z) = L (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) := hAL z
    rw [hvA, hLc, h4, ← hLc, Lc.symm_apply_apply]
  have hdφ : ∀ u ∈ {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc}, ∀ ℓ : Ph k m,
      mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ u ℓ = psi p (y0 + Lc u) (Lc ℓ) := by
    intro u hu ℓ
    have h1 : HasFDerivAt (fun u : Ph k m => y0 + Lc u) (Lc : Ph k m →L[ℝ] E) u :=
      (Lc : Ph k m →L[ℝ] E).hasFDerivAt.const_add y0
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (y0 + Lc u) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        (hopen.mem_nhds (hball hu))).mdifferentiableAt hd1
    have h3 := HasMFDerivAt.comp (g := (extChartAt 𝓘(ℝ, E) p).symm)
      (f := fun u : Ph k m => y0 + Lc u) u h2.hasMFDerivAt h1.hasMFDerivAt
    have e : ((extChartAt 𝓘(ℝ, E) p).symm ∘ fun u : Ph k m => y0 + Lc u) = φ := by
      rw [hφdef]
      rfl
    rw [e] at h3
    rw [h3.mfderiv]
    rfl
  have hVW : ∀ u ∈ {u : Ph k m | y0 + Lc u ∈ Metric.ball y0 rc},
      V (φ u) = mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ u (W u) := by
    intro u hu
    have e : Lc (W u) = chartField V p (y0 + Lc u) := by
      rw [hWdef]
      show Lc (Lc.symm (vc (y0 + Lc u))) = _
      rw [Lc.apply_symm_apply, hvcV _ hu]
    rw [hdφ u hu, e, chartField_eq, hφv]
    exact (psi_coord p _ (hball hu) _).symm
  -- the metric in the adapted coordinates
  have hQ : ∀ (u ℓ : ℝ → Ph k m), Tendsto u atTop (𝓝 0) →
      (Tendsto (fun t => (fun x v => metric J x v v) (φ (u t))
        (mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ (u t) (ℓ t))) atTop (𝓝 0) ↔
        Tendsto ℓ atTop (𝓝 0)) := by
    intro u ℓ hu
    have hGex : ∀ u : Ph k m, ∃ G : Ph k m →ₗ[ℝ] Ph k m →ₗ[ℝ] ℝ, ∀ v w, G v w =
        gChart M J p (y0 + Lc u) (Lc v) (Lc w) := by
      intro u
      refine ⟨LinearMap.mk₂ ℝ (fun v w => gChart M J p (y0 + Lc u) (Lc v) (Lc w)) ?_ ?_ ?_ ?_,
        fun _ _ => rfl⟩
      · intro a b c
        dsimp only
        unfold gChart metric
        rw [map_add Lc]
        change M.symp.omega _ ((show E →L[ℝ] E from psi p (y0 + Lc u)) (Lc a + Lc b)) _ = _
        rw [map_add]
        exact LinearMap.BilinForm.add_left _ _ _
      · intro r a b
        dsimp only
        unfold gChart metric
        rw [map_smul Lc]
        change M.symp.omega _ ((show E →L[ℝ] E from psi p (y0 + Lc u)) (r • Lc a)) _ = _
        rw [map_smul]
        exact LinearMap.BilinForm.smul_left _ _ _
      · intro a b c
        dsimp only
        unfold gChart metric
        rw [map_add Lc]
        change M.symp.omega _ _ ((show E →L[ℝ] E from J.val.ac.endo _)
          ((show E →L[ℝ] E from psi p (y0 + Lc u)) (Lc b + Lc c))) = _
        rw [map_add, map_add]
        exact LinearMap.BilinForm.add_right _ _ _
      · intro r a b
        dsimp only
        unfold gChart metric
        rw [map_smul Lc]
        change M.symp.omega _ _ ((show E →L[ℝ] E from J.val.ac.endo _)
          ((show E →L[ℝ] E from psi p (y0 + Lc u)) (r • Lc b))) = _
        rw [map_smul, map_smul]
        exact LinearMap.BilinForm.smul_right _ _ _
    choose G hG using hGex
    have hcont : ∀ v w : Ph k m, ContinuousAt (fun u => G u v w) 0 := by
      intro v w
      have e : (fun u => G u v w) = fun u => gChart M J p (y0 + Lc u) (Lc v) (Lc w) :=
        funext fun u => hG u v w
      rw [e]
      have h1 : y0 + Lc (0 : Ph k m) = y0 := by simp
      have h2 : ContinuousAt (fun y => gChart M J p y (Lc v) (Lc w)) (y0 + Lc (0 : Ph k m)) := by
        rw [h1]
        exact gChart_continuousAt M J p _ _ y0 hy0
      exact ContinuousAt.comp (g := fun y => gChart M J p y (Lc v) (Lc w))
        (f := fun u : Ph k m => y0 + Lc u) h2 haff.continuous.continuousAt
    have hposG : ∀ v : Ph k m, v ≠ 0 → 0 < G 0 v v := by
      intro v hv
      rw [hG]
      have h1 : y0 + Lc (0 : Ph k m) = y0 := by simp
      rw [h1]
      unfold gChart
      rw [hpsi0]
      refine metric_pos J _ _ ?_
      intro h
      exact hv (Lc.injective (h.trans (map_zero Lc).symm))
    refine Iff.trans (tendsto_congr' ?_) (tendsto_quadratic G 0 hcont hposG u ℓ hu)
    filter_upwards [hu.eventually (hUopen.mem_nhds hU0)] with t ht
    rw [hG]
    have key : ∀ (z z' : X) (v v' : E), z = z' → v = v' → metric J z v v = metric J z' v' v' := by
      rintro z _ v _ rfl rfl
      rfl
    exact key _ _ _ _ (hφv _) (hdφ _ ht _)
  -- the global leaf
  have hFV : ∀ (x : X) (s : ℝ), HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t x) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (F.act s x))) := by
    intro x s
    rw [hVdef]
    exact (gradientLine_iff M J f _).mp (F.solves x) s
  obtain ⟨ι, hιs, hιinj, hιrange, hιd, hι0, hιd0⟩ :=
    leaf_of_model F.act F.initial F.compose F.smooth V hVs hFV k m a b ha hb _ hUopen hU0 _
      hOopen φ κ hφ hκ hφO hκU hκφ hφκ W hW hW0 hDW hVW (fun x v => metric J x v v) hQ
  rw [hφ0] at hιrange hι0
  refine ⟨k, m, hkm, hkg.csSup_eq, hkg.1, hmg.csSup_eq, ?_, ?_⟩
  · refine ⟨ι, hιs, hιinj, hιrange, fun q => ?_⟩
    have h1 := hιd q
    refine ⟨h1.1, ?_, h1.2⟩
    have h2 : decaying F atTop (ι q) =
        Set.range (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι q) := h1.2.symm
    unfold leafTangent
    rw [h2]
    exact (Submodule.span_eq (LinearMap.range
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ι q).toLinearMap)).symm
  · have hdec : decaying F atTop p =
        Set.range (L.toLinearMap.comp (LinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ))) := by
      have h1 := (hιd 0).2.symm.trans hιd0
      have h2 : decaying F atTop (ι 0) =
          Set.range (fun x : Fin k → ℝ => mfderiv 𝓘(ℝ, Ph k m) 𝓘(ℝ, E) φ 0 (x, 0)) := h1
      rw [hι0] at h2
      refine h2.trans (congrArg Set.range (funext fun x => ?_))
      refine (hdφ 0 hU0 _).trans ?_
      have h3 : y0 + Lc (0 : Ph k m) = y0 := by simp
      rw [h3, hpsi0, hLc]
      rfl
    have hdir : hessianDirections J f p (Set.Iio 0) =
        LinearMap.range (L.toLinearMap.comp (LinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ))) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro v ⟨c, hc, hv⟩
        obtain ⟨z, rfl⟩ := L.surjective v
        have hc' : c < 0 := hc
        have hz2 : z.2 = 0 := by
          funext j
          have h1 := hv (L (0, Pi.single j 1))
          change hessian E f p (L z) (L (0, Pi.single j 1)) =
            c * metric J p (L z) (L (0, Pi.single j 1)) at h1
          rw [hH, ← hg, hgL] at h1
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_add,
            Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
            if_true] at h1
          have h2 : (b j - c) * z.2 j = 0 := by linear_combination h1
          rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd h3 (by linarith [hb j])
          · simpa using h3
        refine ⟨z.1, ?_⟩
        show L (z.1, 0) = L z
        rw [← hz2]
      · rintro _ ⟨x, rfl⟩
        have hsum : (x, (0 : Fin m → ℝ)) = ∑ i, x i • ((Pi.single i 1 : Fin k → ℝ),
            (0 : Fin m → ℝ)) := by
          refine Prod.ext ?_ ?_
          · rw [Prod.fst_sum]
            funext j
            simp [Finset.sum_apply, Pi.single_apply]
          · rw [Prod.snd_sum]
            simp
        change L (x, 0) ∈ _
        rw [hsum, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨-(a i), ?_, fun w => ?_⟩)
        · exact neg_lt_zero.mpr (ha i)
        · obtain ⟨z', rfl⟩ := L.surjective w
          change hessian E f p (L (Pi.single i 1, 0)) (L z') =
            -(a i) * metric J p (L (Pi.single i 1, 0)) (L z')
          rw [hH, ← hg, hgL]
          simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
            Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          ring
    unfold leafTangent
    rw [hdec, hdir]
    exact Submodule.span_eq (LinearMap.range
      (L.toLinearMap.comp (LinearMap.inl ℝ (Fin k → ℝ) (Fin m → ℝ))))

/-! ### Time reversal -/

theorem gradient_neg (x : X) :
    MC.gradient J (fun x => -f x) x = -MC.gradient J f x := by
  have h1 : AN.hamiltonianField M.symp (fun x => -f x) x =
      -AN.hamiltonianField M.symp f x := by
    unfold AN.hamiltonianField
    have e : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => -f x) x : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) =
        -mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x := mfderiv_neg f x
    rw [e]
    exact map_neg _ _
  unfold MC.gradient
  rw [h1, map_neg]

theorem tendsto_reverse {α : Type} (g : ℝ → α) (l : Filter α) :
    Tendsto (fun t => g (-t)) atTop l ↔ Tendsto g atBot l := by
  rw [← Filter.map_neg_atTop, Filter.tendsto_map'_iff]
  rfl

end Half

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∀ f : X → ℝ, IsMorse E f → (criticalLocus E f).Finite ∧
      ∀ (J : CompatibleJ M) (F : GradientFlow J f), TangentStatement F := by
  intro E _ _ X _ _ M f hf
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  refine ⟨finite_criticalLocus M f hf, fun J F p hp => ?_⟩
  -- the time reversed flow is a gradient flow of `-f`
  obtain ⟨G, hG⟩ : ∃ G : GradientFlow J (fun x => -f x), G.act = fun t x => F.act (-t) x := by
    refine ⟨{ act := fun t x => F.act (-t) x
              initial := fun x => by
                show F.act (-0) x = x
                rw [neg_zero]
                exact F.initial x
              compose := fun s t x => by
                show F.act (-(s + t)) x = F.act (-s) (F.act (-t) x)
                rw [neg_add]
                exact F.compose _ _ _
              smooth := ?_
              solves := ?_ }, rfl⟩
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun z : ℝ × X => (-z.1, z.2)) := (contMDiff_fst.neg).prod_mk contMDiff_snd
      exact F.smooth.comp h1
    · intro x
      have h1 : descentLine J f (fun s => F.act (-s) x) := by
        refine (descent_iff M J f _).mpr ?_
        have e : (fun t => F.act (- -t) x) = fun t => F.act t x := by
          funext t
          rw [neg_neg]
        rw [e]
        exact F.solves x
      intro s
      refine ⟨(h1 s).1, (h1 s).2.trans ?_⟩
      exact (gradient_neg (J := J) (f := f) _).symm
  have hneg : ∀ y : X, (fun v : E => -f ((chartAt E y).symm v)) =
      -fun v : E => f ((chartAt E y).symm v) := fun _ => rfl
  have hcrit : p ∈ criticalLocus E (fun x => -f x) := by
    show fderiv ℝ (fun v : E => -f ((chartAt E p).symm v)) (chartAt E p p) = 0
    rw [fderiv_neg]
    have h1 : fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) = 0 := hp
    rw [h1, neg_zero]
  have hhess : hessian E (fun x => -f x) p = -hessian E f p := by
    unfold hessian
    have e : fderiv ℝ (fun v : E => -f ((chartAt E p).symm v)) =
        fun y => -fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) y := by
      funext y
      rw [fderiv_neg]
    rw [e]
    exact fderiv_neg
  have hinj' : Function.Injective (hessian E (fun x => -f x) p) := by
    rw [hhess]
    intro v w h
    exact hf.2 p hp (neg_injective h)
  obtain ⟨k, m, hkm, hk, hkmem, hm, hleaf, htan⟩ := half hf.1 p hp (hf.2 p hp) F
  obtain ⟨k', m', -, hk', -, -, hleaf', htan'⟩ := half (hf.1.neg) p hcrit hinj' G
  have hkk : k' = Module.finrank ℝ E - k := by
    have h1 : morseIndex E (fun x => -f x) p = m := by
      rw [← hm]
      unfold morseIndex negativeDimensions
      rw [hhess]
      rfl
    omega
  have hst : stable G p = unstable F p := by
    ext x
    show Tendsto (fun t => G.act t x) atTop (𝓝 p) ↔ Tendsto (fun t => F.act t x) atBot (𝓝 p)
    rw [hG]
    exact tendsto_reverse (fun t => F.act t x) _
  have hdec : ∀ x, decaying G atTop x = decaying F atBot x := by
    intro x
    ext v
    unfold decaying
    rw [hG]
    exact tendsto_reverse (fun t => metric J (F.act t x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x v)) _
  have hlt : ∀ x, leafTangent G atTop x = leafTangent F atBot x := by
    intro x
    unfold leafTangent
    rw [hdec]
  show morseIndex E f p ∈ negativeDimensions E f p ∧
    LeafChartStatement F (stable F p) atTop (morseIndex E f p) ∧
    LeafChartStatement F (unstable F p) atBot (Module.finrank ℝ E - morseIndex E f p) ∧
    leafTangent F atTop p = hessianDirections J f p (Set.Iio 0) ∧
    leafTangent F atBot p = hessianDirections J f p (Set.Ioi 0)
  rw [hk]
  refine ⟨hkmem, hleaf, ?_, htan, ?_⟩
  · rw [← hkk]
    obtain ⟨ι, h1, h2, h3, h4⟩ := hleaf'
    refine ⟨ι, h1, h2, h3.trans hst, fun q => ?_⟩
    obtain ⟨h5, h6, h7⟩ := h4 q
    exact ⟨h5, h6.trans (hlt _), h7.trans (hdec _)⟩
  · rw [← hlt, htan']
    unfold hessianDirections
    congr 1
    ext v
    constructor
    · rintro ⟨c, hc, hv⟩
      have hc' : c < 0 := hc
      refine ⟨-c, neg_pos.mpr hc', fun w => ?_⟩
      have h1 := hv w
      rw [hhess] at h1
      change -(hessian E f p v w) = c * metric J p v w at h1
      linear_combination (-1) * h1
    · rintro ⟨c, hc, hv⟩
      have hc' : 0 < c := hc
      refine ⟨-c, neg_lt_zero.mpr hc', fun w => ?_⟩
      have h1 := hv w
      rw [hhess]
      change -(hessian E f p v w) = -c * metric J p v w
      linear_combination (-1) * h1

end ImplicitAtlas.Impl.Full.MC.StableManifold
end
