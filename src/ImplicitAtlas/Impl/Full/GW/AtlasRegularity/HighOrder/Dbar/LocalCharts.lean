import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityHighOrder
import ImplicitAtlas.Impl.Full.GW.TameGeometry.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar.CoverLift

/-!
Chart-level geometric building blocks for the local Cauchy-Riemann formula:
`rawDbar_isForm`, `liftPoint` on `coverFitSet M.H i`, and the smooth chart expressions
`expChart`, `transChart`, `jEndoChart`, `jDomChart`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityHighOrder

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

section LocalCharts

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-! ### `rawDbar c t` is a `(0,1)`-form along `a.u` -/

theorem rawDbar_isForm {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (t : M.U) :
    Form a (rawDbar c t) := by
  intro z
  refine ⟨?_, fun v => ?_⟩
  · let du : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, V) (vary c t (a.domain.curve.ν z)) :=
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (vary c t ∘ a.domain.curve.ν) z).toLinearMap
    let jL : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z :=
      LinearMap.mulLeft ℝ Complex.I
    let Ju := (J.ac.endo (vary c t (a.domain.curve.ν z))).toLinearMap
    let T := (c.transport (a.u (a.domain.curve.ν z)) (M.ξ t (a.domain.curve.ν z))).toLinearMap
    refine ⟨T.comp ((1 / 2 : ℝ) • (du + Ju.comp (du.comp jL))), ?_⟩
    funext v
    rfl
  · have hant := normalizedDbar_antilinear J a.domain.curve.surface a.domain.curve.ν (vary c t) z v
    unfold rawDbar
    rw [hant, map_neg]
    unfold vary
    rw [c.complexLinear]

/-! ### `liftPoint` extended to `coverFitSet M.H i` -/

theorem contMDiffOn_liftPoint_fitSet {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count) :
    letI := J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞
      (Coords.liftPoint M i) (coverFitSet M.H i ×ˢ univ) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (fun z => a.u (a.domain.curve.ν z)) := a.smooth
  have hfst : ContMDiffOn 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, PlaneCoord) ∞
      Prod.fst (coverFitSet M.H i ×ˢ univ) :=
    contDiff_fst.contMDiff.contMDiffOn
  have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
      (fun q : PlaneCoord × (Fin M.H.dim → ℝ) =>
        a.u (a.domain.curve.ν ((M.H.coord i).symm q.1))) (coverFitSet M.H i ×ˢ univ) :=
    hu.comp_contMDiffOn ((M.H.inv i).comp hfst fun _ hq => hq.1.1)
  have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
      (fun q : PlaneCoord × (Fin M.H.dim → ℝ) => M.H.frame.symm q.2)
      (coverFitSet M.H i ×ˢ univ) :=
    (M.H.frame.symm.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
  refine (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞)
    (trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i))).comp
    (h1.prod_mk h2) fun q hq => ?_
  exact (trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)).mem_target.2 hq.1.2

theorem liftPoint_zero_fitSet {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count)
    {y : PlaneCoord} (hy : y ∈ coverFitSet M.H i) :
    letI := J.ac.manifold
    Coords.liftPoint M i (y, 0) = ⟨a.u (a.domain.curve.ν ((M.H.coord i).symm y)), 0⟩ := by
  letI := J.ac.manifold
  set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)
  set x := a.u (a.domain.curve.ν ((M.H.coord i).symm y))
  have hbase : x ∈ e.baseSet := hy.2
  have h0 : e.symm x 0 = 0 := (e.symmL ℝ x).map_zero
  unfold Coords.liftPoint
  dsimp only
  rw [map_zero]
  show e.toPartialHomeomorph.symm (x, 0) = Bundle.TotalSpace.mk x 0
  rw [← e.mk_symm hbase, h0]

theorem liftPoint_eq_fitSet {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count)
    (s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    {y : PlaneCoord} (hy : y ∈ coverFitSet M.H i) :
    letI := J.ac.manifold
    Coords.liftPoint M i (y, fun j => M.H.components s i j y) =
      ⟨a.u (a.domain.curve.ν ((M.H.coord i).symm y)), s ((M.H.coord i).symm y)⟩ := by
  letI := J.ac.manifold
  set z := (M.H.coord i).symm y
  set x := a.u (a.domain.curve.ν z)
  set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)
  have hbase : x ∈ e.baseSet := hy.2
  have hsrc : (⟨x, s z⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ e.source := e.mem_source.2 hbase
  have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x =
      e.continuousLinearMapAt ℝ x := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hy.2]
    exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
  have key : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (s z) : V) =
      (e ⟨x, s z⟩).2 :=
    (DFunLike.congr_fun hmf (s z)).trans (congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hbase) (s z))
  unfold Coords.liftPoint Cover.components
  dsimp only
  have hfr : (fun j => M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (s z)) j) =
      M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (s z)) := rfl
  rw [hfr, ContinuousLinearEquiv.symm_apply_apply]
  refine Eq.trans (congrArg (fun w : V => e.toPartialHomeomorph.symm (x, w)) key) ?_
  exact (congrArg e.toPartialHomeomorph.symm (e.mk_proj_snd hsrc)).trans
    (e.toPartialHomeomorph.left_inv hsrc)

/-! ### Smooth building blocks in chart `i` -/

/-- Target chart expression of the varied map `exp(u(y), w)` in `chartAt V (M.H.center i)`. -/
def expChart {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count)
    (q : PlaneCoord × (Fin M.H.dim → ℝ)) : V :=
  letI := J.ac.manifold
  (chartAt V (M.H.center i)) (c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2)

/-- Parallel transport expressed in `chartAt V (M.H.center i)` coordinates. -/
def transChart {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M) (i : Fin M.H.count)
    (q : PlaneCoord × (Fin M.H.dim → ℝ)) (v : V) : V :=
  letI := J.ac.manifold
  let r := Coords.liftPoint M i q
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) r.1
    (c.transport r.1 r.2
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) (c.exp r.1 r.2)) v))

/-- Target almost complex structure `J` at `a.u(y)` in `chartAt V (M.H.center i)` coordinates. -/
def jEndoChart {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count) (y : PlaneCoord) (v : V) : V :=
  letI := J.ac.manifold
  let x := a.u (a.domain.curve.ν ((M.H.coord i).symm y))
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x
    (J.ac.endo x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
      ((chartAt V (M.H.center i)) x) v))

/-- Domain complex structure `j` pushed into `PlaneCoord` via `M.H.coord i`. -/
def jDomChart {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count) (l : Fin 2)
    (y : PlaneCoord) : PlaneCoord :=
  let z := (M.H.coord i).symm y
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z
    (a.domain.curve.surface.j z
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)))

theorem contDiffAt_transChart_zero {k : ℕ} {p : ℝ} (M : Model a k p) (c : Coordinates M)
    (i : Fin M.H.count) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ coverFitSet M.H i) (v : V) :
    ContDiffAt ℝ ∞ (fun q : PlaneCoord × (Fin M.H.dim → ℝ) => transChart M c i q v) (y₀, 0) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set x₀ := a.u (a.domain.curve.ν ((M.H.coord i).symm y₀))
  set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)
  have hl_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞
      (Coords.liftPoint M i) (y₀, 0) :=
    (contMDiffOn_liftPoint_fitSet M i).contMDiffAt
      (((isOpen_coverFitSet M.H i).prod isOpen_univ).mem_nhds ⟨hy₀, mem_univ _⟩)
  have hl0 : Coords.liftPoint M i (y₀, 0) = ⟨x₀, 0⟩ := liftPoint_zero_fitSet M i hy₀
  have hexp_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
      (fun q => c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2) (y₀, 0) :=
    (by rw [hl0]; exact c.smooth x₀ : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X => c.exp r.1 r.2) (Coords.liftPoint M i (y₀, 0))).comp
      (y₀, 0) hl_at
  have hexp0 : c.exp (Coords.liftPoint M i (y₀, 0)).1 (Coords.liftPoint M i (y₀, 0)).2 = x₀ := by
    rw [hl0]; exact c.based x₀
  have hx₀_i : x₀ ∈ (chartAt V (M.H.center i)).source := hy₀.2
  have hx₀_0 : x₀ ∈ (chartAt V x₀).source := mem_chart_source V x₀
  set ψ : V → V := fun u => (chartAt V x₀) ((chartAt V (M.H.center i)).symm u)
  set U_ch := ((chartAt V (M.H.center i)).symm.trans (chartAt V x₀)).source
  have hU_open : IsOpen U_ch := ((chartAt V (M.H.center i)).symm.trans (chartAt V x₀)).open_source
  have hψ_cd : ContDiffOn ℝ ∞ ψ U_ch :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := ∞)).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (n := ∞)).mono inter_subset_left) fun _ hu => hu.2)
  have hmem0 : (chartAt V (M.H.center i)) x₀ ∈ U_ch := by
    refine ⟨(chartAt V (M.H.center i)).map_source hx₀_i, ?_⟩
    show (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x₀) ∈ (chartAt V x₀).source
    rwa [(chartAt V (M.H.center i)).left_inv hx₀_i]
  have hΦ_at : ContDiffAt ℝ ∞ (expChart M c i) (y₀, 0) := by
    have h1 := (contMDiffOn_chart (I := 𝓘(ℝ, V)) (x := M.H.center i) (n := ∞)).contMDiffAt
      ((chartAt V (M.H.center i)).open_source.mem_nhds hx₀_i)
    have h2 : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
        (expChart M c i) (y₀, 0) := by
      rw [← hexp0] at h1
      exact h1.comp (y₀, 0) hexp_at
    exact contMDiffAt_iff_contDiffAt.1 h2
  have hv'_at : ContDiffAt ℝ ∞ (fun q => fderiv ℝ ψ (expChart M c i q) v) (y₀, 0) := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ ψ) ((chartAt V (M.H.center i)) x₀) :=
      (hψ_cd.fderiv_of_isOpen hU_open (m := ∞) (by simp)).contDiffAt (hU_open.mem_nhds hmem0)
    have hcomp := (by rw [expChart, hexp0]; exact hfd : ContDiffAt ℝ ∞ (fderiv ℝ ψ)
      (expChart M c i (y₀, 0))).comp (y₀, 0) hΦ_at
    exact (ContinuousLinearMap.apply ℝ V v).contDiff.contDiffAt.comp (y₀, 0) hcomp
  let G : TangentBundle 𝓘(ℝ, V) X × V → TangentBundle 𝓘(ℝ, V) X := fun r =>
    ⟨r.1.1, c.transport r.1.1 r.1.2
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm ((chartAt V x₀) (c.exp r.1.1 r.1.2)) r.2)⟩
  have hG_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞
      (fun q => G (Coords.liftPoint M i q, fderiv ℝ ψ (expChart M c i q) v)) (y₀, 0) := by
    have hst := c.smoothTransport x₀ (fderiv ℝ ψ (expChart M c i (y₀, 0)) v)
    have hpair : ContMDiffAt 𝓘(ℝ, PlaneCoord × (Fin M.H.dim → ℝ))
        (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) ∞
        (fun q => (Coords.liftPoint M i q, fderiv ℝ ψ (expChart M c i q) v)) (y₀, 0) :=
      hl_at.prod_mk hv'_at.contMDiffAt
    have hst' : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞ G
        (Coords.liftPoint M i (y₀, 0), fderiv ℝ ψ (expChart M c i (y₀, 0)) v) := by
      rw [hl0]; exact hst
    exact hst'.comp (y₀, 0) hpair
  have he_at : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞ e
      (G (Coords.liftPoint M i (y₀, 0), fderiv ℝ ψ (expChart M c i (y₀, 0)) v)) := by
    refine e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds ?_)
    refine e.mem_source.2 ?_
    show (Coords.liftPoint M i (y₀, 0)).1 ∈ (chartAt V (M.H.center i)).source
    rw [hl0]; exact hx₀_i
  have hres : ContDiffAt ℝ ∞
      (fun q => (e (G (Coords.liftPoint M i q, fderiv ℝ ψ (expChart M c i q) v))).2) (y₀, 0) :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_snd.comp (y₀, 0) (he_at.comp (y₀, 0) hG_at))
  refine hres.congr_of_eventuallyEq ?_
  have hq_i : ∀ᶠ q in 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)),
      c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2 ∈
        (chartAt V (M.H.center i)).source :=
    hexp_at.continuousAt.preimage_mem_nhds ((chartAt V (M.H.center i)).open_source.mem_nhds
      (by rw [hexp0]; exact hx₀_i))
  have hq_0 : ∀ᶠ q in 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)),
      c.exp (Coords.liftPoint M i q).1 (Coords.liftPoint M i q).2 ∈ (chartAt V x₀).source :=
    hexp_at.continuousAt.preimage_mem_nhds ((chartAt V x₀).open_source.mem_nhds
      (by rw [hexp0]; exact hx₀_0))
  have hfit_q : ∀ᶠ q in 𝓝 (y₀, (0 : Fin M.H.dim → ℝ)), q.1 ∈ coverFitSet M.H i :=
    continuous_fst.continuousAt.preimage_mem_nhds ((isOpen_coverFitSet M.H i).mem_nhds hy₀)
  filter_upwards [hq_i, hq_0, hfit_q] with q hqi hq0 hfq
  set r := Coords.liftPoint M i q
  set zq := c.exp r.1 r.2
  have hr1_base : r.1 ∈ e.baseSet := by
    have : r.1 = a.u (a.domain.curve.ν ((M.H.coord i).symm q.1)) := by
      unfold r Coords.liftPoint
      exact e.proj_symm_apply (e.mem_target.2 hfq.2)
    rw [this]; exact hfq.2
  have hmf_e : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) r.1 =
      e.continuousLinearMapAt ℝ r.1 := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hr1_base]
    exact (TangentBundle.trivializationAt_continuousLinearMapAt hr1_base).symm
  have hmf_ch : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) zq) v =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm ((chartAt V x₀) zq)
        (fderiv ℝ ψ ((chartAt V (M.H.center i)) zq) v) := by
    set ui := (chartAt V (M.H.center i)) zq
    have hui_mem : ui ∈ U_ch := by
      refine ⟨(chartAt V (M.H.center i)).map_source hqi, ?_⟩
      show (chartAt V (M.H.center i)).symm ui ∈ (chartAt V x₀).source
      rwa [(chartAt V (M.H.center i)).left_inv hqi]
    have hψ_ui : ψ ui = (chartAt V x₀) zq := by
      dsimp only [ψ, ui]; rw [(chartAt V (M.H.center i)).left_inv hqi]
    have hmd_ψ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ψ ui :=
      ((hψ_cd.contDiffAt (hU_open.mem_nhds hui_mem)).differentiableAt (by simp)).mdifferentiableAt
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀).symm (ψ ui) := by
      rw [hψ_ui]
      exact ((mdifferentiable_chart (I := 𝓘(ℝ, V)) x₀).2 _
        ((chartAt V x₀).map_source hq0)).mdifferentiableAt
        ((chartAt V x₀).open_target.mem_nhds ((chartAt V x₀).map_source hq0))
    have hev : ((chartAt V x₀).symm ∘ ψ) =ᶠ[𝓝 ui] (chartAt V (M.H.center i)).symm := by
      filter_upwards [hU_open.mem_nhds hui_mem] with u hu
      dsimp only [Function.comp_apply, ψ]
      exact (chartAt V x₀).left_inv hu.2
    have hcomp := mfderiv_comp ui hmd_symm hmd_ψ
    rw [hev.mfderiv_eq, hψ_ui, mfderiv_eq_fderiv] at hcomp
    exact DFunLike.congr_fun hcomp v
  unfold transChart
  dsimp only [G]
  rw [hmf_ch, DFunLike.congr_fun hmf_e]
  exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hr1_base) _

theorem contDiffOn_jEndoChart {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count)
    (v : V) :
    ContDiffOn ℝ ∞ (fun y => jEndoChart M i y v) (coverFitSet M.H i) := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)
  have hx : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) ∞
      (fun y => a.u (a.domain.curve.ν ((M.H.coord i).symm y))) (coverFitSet M.H i) :=
    a.smooth.comp_contMDiffOn ((M.H.inv i).mono inter_subset_left)
  let liftV : PlaneCoord → TangentBundle 𝓘(ℝ, V) X := fun y =>
    e.toPartialHomeomorph.symm (a.u (a.domain.curve.ν ((M.H.coord i).symm y)), v)
  have hlift : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V).tangent ∞ liftV (coverFitSet M.H i) :=
    (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).comp
      (hx.prod_mk contMDiffOn_const) fun y hy => e.mem_target.2 hy.2
  have hJ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V).tangent ∞
      (fun y => (⟨(liftV y).1, J.ac.endo (liftV y).1 (liftV y).2⟩ : TangentBundle 𝓘(ℝ, V) X))
      (coverFitSet M.H i) :=
    J.smooth.comp_contMDiffOn hlift
  have hproj : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, V) ∞
      (fun y => (e ⟨(liftV y).1, J.ac.endo (liftV y).1 (liftV y).2⟩).2) (coverFitSet M.H i) := by
    refine contMDiff_snd.comp_contMDiffOn (e.contMDiffOn.comp hJ fun y hy => ?_)
    refine e.mem_source.2 ?_
    show (liftV y).1 ∈ e.baseSet
    have hmem : (a.u (a.domain.curve.ν ((M.H.coord i).symm y)), v) ∈ e.target := e.mem_target.2 hy.2
    rw [e.proj_symm_apply hmem]; exact hy.2
  refine (contMDiffOn_iff_contDiffOn.1 hproj).congr fun y hy => ?_
  set x := a.u (a.domain.curve.ν ((M.H.coord i).symm y))
  have hbase : x ∈ e.baseSet := hy.2
  have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x =
      e.continuousLinearMapAt ℝ x := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hy.2]
    exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
  have hsymm : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x) v = e.symm x v := by
    have hmd_ch : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hy.2).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_source.mem_nhds hy.2)
    have hmd_s : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
        ((chartAt V (M.H.center i)).map_source hy.2)).mdifferentiableAt
        ((chartAt V (M.H.center i)).open_target.mem_nhds
          ((chartAt V (M.H.center i)).map_source hy.2))
    have hev : ((chartAt V (M.H.center i)) ∘ (chartAt V (M.H.center i)).symm) =ᶠ[
        𝓝 ((chartAt V (M.H.center i)) x)] id := by
      filter_upwards [(chartAt V (M.H.center i)).open_target.mem_nhds
        ((chartAt V (M.H.center i)).map_source hy.2)] with u hu
      exact (chartAt V (M.H.center i)).right_inv hu
    have hcomp := mfderiv_comp ((chartAt V (M.H.center i)) x)
      (by rwa [(chartAt V (M.H.center i)).left_inv hy.2]) hmd_s
    rw [hev.mfderiv_eq, mfderiv_id, (chartAt V (M.H.center i)).left_inv hy.2] at hcomp
    have hlin : e.continuousLinearMapAt ℝ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
        (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x) v) = v := by
      rw [← hmf]
      exact (DFunLike.congr_fun hcomp v).symm
    have hlin2 : e.symm x (e ⟨x, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
        (chartAt V (M.H.center i)).symm ((chartAt V (M.H.center i)) x) v⟩).2 = e.symm x v := by
      rw [← congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hbase)]
      exact congrArg (e.symm x) hlin
    rwa [e.symm_apply_apply_mk hbase] at hlin2
  unfold jEndoChart
  dsimp only [liftV]
  rw [hsymm, DFunLike.congr_fun hmf]
  have hmk : e.toPartialHomeomorph.symm (x, v) = ⟨x, e.symm x v⟩ := (e.mk_symm hbase v).symm
  rw [hmk]
  exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hbase) (J.ac.endo x (e.symm x v))

theorem contDiffOn_jDomChart {k : ℕ} {p : ℝ} (M : Model a k p) (i : Fin M.H.count)
    (l : Fin 2) :
    ContDiffOn ℝ ∞ (jDomChart M i l) (M.H.coord i).target := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  intro y₀ hy₀
  set z₀ := (M.H.coord i).symm y₀
  set S_y := (M.H.coord i).target ∩ (M.H.coord i).symm ⁻¹' (chartAt ℂ z₀).source
  have hSy_open : IsOpen S_y :=
    (M.H.coord i).symm.continuousOn.isOpen_inter_preimage (M.H.coord i).open_target
      (chartAt ℂ z₀).open_source
  have hy₀_Sy : y₀ ∈ S_y := ⟨hy₀, mem_chart_source ℂ z₀⟩
  set ψ : PlaneCoord → ℂ := fun y => (chartAt ℂ z₀) ((M.H.coord i).symm y)
  set ψ_inv : ℂ → PlaneCoord := fun u => (M.H.coord i) ((chartAt ℂ z₀).symm u)
  set U_u := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' (M.H.coord i).source
  have hUu_open : IsOpen U_u :=
    (chartAt ℂ z₀).symm.continuousOn.isOpen_inter_preimage (chartAt ℂ z₀).open_target
      (M.H.coord i).open_source
  have hψ_cd : ContDiffOn ℝ ∞ ψ S_y :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ))).comp
      ((M.H.inv i).mono inter_subset_left) fun _ hy => hy.2)
  have hψinv_cd : ContDiffOn ℝ ∞ ψ_inv U_u :=
    contMDiffOn_iff_contDiffOn.1 ((M.H.smooth i).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).mono inter_subset_left) fun _ hu => hu.2)
  have hψ_maps : MapsTo ψ S_y U_u := fun y hy =>
    ⟨(chartAt ℂ z₀).map_source hy.2, by
      show (chartAt ℂ z₀).symm ((chartAt ℂ z₀) ((M.H.coord i).symm y)) ∈ (M.H.coord i).source
      rw [(chartAt ℂ z₀).left_inv hy.2]
      exact (M.H.coord i).map_target hy.1⟩
  have hfd_ψ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ ψ y (planeDir l)) S_y :=
    (hψ_cd.fderiv_of_isOpen hSy_open (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hfd_inv : ContDiffOn ℝ ∞ (fderiv ℝ ψ_inv) U_u :=
    hψinv_cd.fderiv_of_isOpen hUu_open (m := ∞) (by simp)
  have hres : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ ψ_inv (ψ y) (Complex.I * fderiv ℝ ψ y (planeDir l))) S_y := by
    have hcomp := hfd_inv.comp hψ_cd hψ_maps
    have hmul : ContDiffOn ℝ ∞ (fun y => Complex.I * fderiv ℝ ψ y (planeDir l)) S_y :=
      contDiffOn_const.mul hfd_ψ
    exact hcomp.clm_apply hmul
  refine ((hres.contDiffAt (hSy_open.mem_nhds hy₀_Sy)).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hSy_open.mem_nhds hy₀_Sy] with y hy
  set z := (M.H.coord i).symm y
  have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y :=
    ((M.H.inv i).mdifferentiableOn (mod_cast le_top) y hy.1).mdifferentiableAt
      ((M.H.coord i).open_target.mem_nhds hy.1)
  have hmd_ch : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) z₀).1 z hy.2).mdifferentiableAt
      ((chartAt ℂ z₀).open_source.mem_nhds hy.2)
  have hmd_ψinv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ_inv (ψ y) :=
    ((hψinv_cd.contDiffAt (hUu_open.mem_nhds (hψ_maps hy))).differentiableAt
      (by simp)).mdifferentiableAt
  have hev_i : (ψ_inv ∘ chartAt ℂ z₀) =ᶠ[𝓝 z] (M.H.coord i) := by
    filter_upwards [(chartAt ℂ z₀).open_source.mem_nhds hy.2] with w hw
    dsimp only [Function.comp_apply, ψ_inv]
    rw [(chartAt ℂ z₀).left_inv hw]
  have hmf_i : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (M.H.coord i) z =
      (fderiv ℝ ψ_inv (ψ y)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z) := by
    have hmd_ψinv' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ_inv ((chartAt ℂ z₀) z) := hmd_ψinv
    rw [← hev_i.mfderiv_eq, mfderiv_comp z hmd_ψinv' hmd_ch, mfderiv_eq_fderiv]
  have hmf_ψ : fderiv ℝ ψ y =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y hmd_ch hmd_inv
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z
  have hC_lin : ∀ w : ℂ, L (Complex.I * w) = Complex.I * L w := by
    intro w
    have hhol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ z₀) z :=
      (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := z₀) (n := ω)).contMDiffAt
        ((chartAt ℂ z₀).open_source.mem_nhds hy.2)
    have hmdC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ z₀) z :=
      hhol.mdifferentiableAt (by simp)
    have hdiffC : DifferentiableAt ℂ
        (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z (chartAt ℂ z₀)) (extChartAt 𝓘(ℂ, ℂ) z z) := by
      have hdw := hmdC.2
      simpa [DifferentiableWithinAtProp, writtenInExtChartAt, extChartAt,
        modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] using hdw
    have heqR : L =
        (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z (chartAt ℂ z₀))
          (extChartAt 𝓘(ℂ, ℂ) z z)).restrictScalars ℝ := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z = _
      rw [mfderiv, if_pos hmd_ch, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      exact (hdiffC.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [heqR]
    exact ContinuousLinearMap.map_smul
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z (chartAt ℂ z₀))
        (extChartAt 𝓘(ℂ, ℂ) z z)) Complex.I w
  unfold jDomChart AN.NormalizingSurface.j
  dsimp only [id_eq]
  rw [hmf_i]
  let w0 : ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y (planeDir l)
  change fderiv ℝ ψ_inv (ψ y) (L (Complex.I * w0)) =
    fderiv ℝ ψ_inv (ψ y) (Complex.I * fderiv ℝ ψ y (planeDir l))
  rw [hC_lin, hmf_ψ]
  rfl

end LocalCharts

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar

end
