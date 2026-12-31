import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.LiftManifold

/-!
# Closed symplectic form `liftOmega` and Gromov graph lift for rescaled Floer solutions

Completes the Gromov graph reduction of `IsRescaledFloerOn σ ℓ t₀ r u U` to genuine
`GW.HolomorphicOn (liftTameJ σ K) (liftMap ...) U` on the compact symplectic manifold
`(LiftTarget n X, liftOmega σ K)`:
- `liftOmega σ K = K * stdOmega + ω_X + d(liftH dy)` is skew-symmetric, smooth, closed, and
  for sufficiently large `K > 0` is `liftAC`-tamed (hence nondegenerate) with `K + ∂_x(liftH) ≥ 1`.
- For any rescaled Floer solution `u` on `U` with `|r * w.re| ≤ 1` on `U`, the lifted map
  `liftMap` is genuinely `liftTameJ`-holomorphic on `U` and satisfies the exact pointwise
  energy-density identity
  `GW.energyDensity (liftTameJ ...) (liftMap ...) w =
    rescaledFloerDensity σ ℓ t₀ r u w + (r / (2π))² * (K + ∂_x(liftH)(liftMap ... w))`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.GromovLift

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseLift
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.ParamTorus
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.LiftManifold
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence (psi psi_coord psi_injective fderiv_chart t2_normed)

attribute [local instance 2000] t2_normed

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X} {n : ℕ}

/-! ### 1. The lifted 2-form `liftOmega σ K` -/

omit [FiniteDimensional ℝ E] in
private theorem mem_extChartAt_target_snd {z₀ : LiftTarget n X} {q : LiftModel n E}
    (hq : q ∈ (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target) :
    q.2 ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).target := by
  rw [LiftTarget.extChartAt_target_eq] at hq
  exact hq.2

/-- Differential of `liftH σ` as a real-valued continuous linear map `LiftModel n E →L[ℝ] ℝ`. -/
def dLiftH (σ : AN.FloerHamiltonianSimplex M.symp n) (z : LiftTarget n X) :
    LiftModel n E →L[ℝ] ℝ :=
  letI := M.symp.manifold
  mfderiv 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, ℝ) (liftH σ) z

omit [FiniteDimensional ℝ E] in
theorem dLiftH_chart (σ : AN.FloerHamiltonianSimplex M.symp n) (x₀ : X) (q : LiftModel n E)
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : LiftModel n E) :
    dLiftH σ ⟨Torus.proj n q.1, (extChartAt 𝓘(ℝ, E) x₀).symm q.2⟩ (v.1, psi x₀ q.2 v.2) =
      fderiv ℝ (chartLiftH σ x₀) q v :=
  mfderiv_liftH_chart σ x₀ q hq v

/-- The lifted 2-form `torusOmega n K + ω_X + d(liftH dy)` on `LiftTarget n X`. -/
def liftOmega (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ) (z : LiftTarget n X) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, LiftModel n E) z) :=
  letI := M.symp.manifold
  let dH : LiftModel n E →L[ℝ] ℝ := dLiftH σ z
  LinearMap.mk₂ ℝ
    (fun v w =>
      Torus.torusOmega n K v.1 w.1 + M.symp.omega z.pt v.2 w.2 +
        (dH v * Torus.dyL n w.1 - dH w * Torus.dyL n v.1))
    (fun v₁ v₂ w => by
      dsimp only
      rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        map_add, map_add]
      ring)
    (fun c v w => by
      dsimp only
      rw [Prod.smul_fst, Prod.smul_snd, _root_.map_smul, LinearMap.smul_apply,
        _root_.map_smul, LinearMap.smul_apply, _root_.map_smul, _root_.map_smul]
      simp only [smul_eq_mul]
      ring)
    (fun v w₁ w₂ => by
      dsimp only
      rw [Prod.fst_add, Prod.snd_add, map_add, map_add, map_add, map_add]
      ring)
    (fun c v w => by
      dsimp only
      rw [Prod.smul_fst, Prod.smul_snd, _root_.map_smul, _root_.map_smul,
        _root_.map_smul, _root_.map_smul]
      simp only [smul_eq_mul]
      ring)

omit [FiniteDimensional ℝ E] in
theorem liftOmega_apply (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ)
    (z : LiftTarget n X) (v w : LiftModel n E) :
    liftOmega σ K z v w =
      Torus.torusOmega n K v.1 w.1 + M.symp.omega z.pt v.2 w.2 +
        (dLiftH σ z v * Torus.dyL n w.1 - dLiftH σ z w * Torus.dyL n v.1) := rfl

omit [FiniteDimensional ℝ E] in
theorem liftOmega_skew (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ)
    (z : LiftTarget n X) (v w : LiftModel n E) :
    liftOmega σ K z v w = -liftOmega σ K z w v := by
  rw [liftOmega_apply, liftOmega_apply, Torus.torusOmega_skew, M.symp.skew]
  ring

omit [FiniteDimensional ℝ E] in
theorem mfderivWithin_extChartAt_symm_liftTarget [IsManifold 𝓘(ℝ, E) ∞ X]
    (z₀ : LiftTarget n X) (q : LiftModel n E)
    (hq : q ∈ (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target) (v : LiftModel n E) :
    mfderivWithin 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, LiftModel n E)
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).symm (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target q v =
      (v.1, psi z₀.pt q.2 v.2) := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target := by
    rw [LiftTarget.extChartAt_target_eq]
    exact (isOpen_extChartAt_target (I := 𝓘(ℝ, TorusModel n)) z₀.torus).prod
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt)
  rw [mfderivWithin_of_isOpen hopen hq]
  have hq2 : q.2 ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).target := mem_extChartAt_target_snd hq
  have hg1 : HasMFDerivAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, TorusModel n)
      (fun r : LiftModel n E => Torus.proj n r.1) q
      (ContinuousLinearMap.fst ℝ (TorusModel n) E) := by
    have h := (Torus.hasMFDerivAt_proj n q.1).comp q (hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt
    exact h.congr_mfderiv (ContinuousLinearMap.id_comp _)
  have hg2 : HasMFDerivAt 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, E)
      (fun r : LiftModel n E => (extChartAt 𝓘(ℝ, E) z₀.pt).symm r.2) q
      ((psi z₀.pt q.2).comp (ContinuousLinearMap.snd ℝ (TorusModel n) E)) := by
    have hsym : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z₀.pt).symm q.2 :=
      ((contMDiffOn_extChartAt_symm (n := ∞) z₀.pt).contMDiffAt
        ((isOpen_extChartAt_target z₀.pt).mem_nhds hq2)).mdifferentiableAt (by exact_mod_cast le_top)
    exact hsym.hasMFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ)).hasMFDerivAt
  have hg := LiftTarget.hasMFDerivAt_mk hg1 hg2
  change mfderiv 𝓘(ℝ, LiftModel n E) 𝓘(ℝ, LiftModel n E)
    (fun r : LiftModel n E => (⟨Torus.proj n r.1, (extChartAt 𝓘(ℝ, E) z₀.pt).symm r.2⟩ : LiftTarget n X)) q v = _
  rw [hg.mfderiv]
  rfl

omit [FiniteDimensional ℝ E] in
theorem chartTwoForm_liftOmega (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ)
    (z₀ : LiftTarget n X) (q : LiftModel n E)
    (hq : q ∈ (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target) (v w : LiftModel n E) :
    AN.chartTwoForm 𝓘(ℝ, LiftModel n E) (LiftTarget n X) (liftOmega σ K) z₀ q v w =
      Torus.torusOmega n K v.1 w.1 +
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega z₀.pt q.2 v.2 w.2 +
        (fderiv ℝ (chartLiftH σ z₀.pt) q v * Torus.dyL n w.1 -
          fderiv ℝ (chartLiftH σ z₀.pt) q w * Torus.dyL n v.1) := by
  letI := M.symp.manifold
  unfold AN.chartTwoForm
  dsimp only
  have hq2 : q.2 ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).target := mem_extChartAt_target_snd hq
  rw [mfderivWithin_extChartAt_symm_liftTarget z₀ q hq v,
    mfderivWithin_extChartAt_symm_liftTarget z₀ q hq w,
    LiftTarget.extChartAt_symm_eq, liftOmega_apply,
    dLiftH_chart σ z₀.pt q hq2 v, dLiftH_chart σ z₀.pt q hq2 w]
  have hopenX : IsOpen (extChartAt 𝓘(ℝ, E) z₀.pt).target := isOpen_extChartAt_target z₀.pt
  rw [mfderivWithin_of_isOpen hopenX hq2]
  rfl

omit [FiniteDimensional ℝ E] in
theorem liftOmega_smooth (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ)
    (z₀ : LiftTarget n X) (v w : LiftModel n E) :
    ContDiffOn ℝ ∞ (fun q => AN.chartTwoForm 𝓘(ℝ, LiftModel n E) (LiftTarget n X) (liftOmega σ K) z₀ q v w)
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target := by
  letI := M.symp.manifold
  have h1 : ContDiffOn ℝ ∞ (fun _ : LiftModel n E => Torus.torusOmega n K v.1 w.1)
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target := contDiffOn_const
  have h2 : ContDiffOn ℝ ∞
      (fun q : LiftModel n E => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega z₀.pt q.2 v.2 w.2)
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target :=
    (M.symp.smooth z₀.pt v.2 w.2).comp contDiffOn_snd (fun _ hq => mem_extChartAt_target_snd hq)
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (chartLiftH σ z₀.pt))
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target := by
    have hopen : IsOpen (univ ×ˢ (extChartAt 𝓘(ℝ, E) z₀.pt).target : Set (LiftModel n E)) :=
      isOpen_univ.prod (isOpen_extChartAt_target z₀.pt)
    intro q hq
    exact (((contDiffOn_chartLiftH σ z₀.pt).contDiffAt
      (hopen.mem_nhds ⟨trivial, mem_extChartAt_target_snd hq⟩)).fderiv_right (by exact_mod_cast le_rfl)).contDiffWithinAt
  have h3 : ContDiffOn ℝ ∞
      (fun q : LiftModel n E =>
        fderiv ℝ (chartLiftH σ z₀.pt) q v * Torus.dyL n w.1 -
          fderiv ℝ (chartLiftH σ z₀.pt) q w * Torus.dyL n v.1)
      (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target :=
    ((hfd.clm_apply contDiffOn_const).mul contDiffOn_const).sub
      ((hfd.clm_apply contDiffOn_const).mul contDiffOn_const)
  exact ((h1.add h2).add h3).congr (fun q hq => chartTwoForm_liftOmega σ K z₀ q hq v w)

omit [FiniteDimensional ℝ E] in
theorem liftOmega_closed (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ)
    (z₀ : LiftTarget n X) (q : LiftModel n E)
    (hq : q ∈ (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target) (u v w : LiftModel n E) :
    AN.extDeriv (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target
      (AN.chartTwoForm 𝓘(ℝ, LiftModel n E) (LiftTarget n X) (liftOmega σ K) z₀) q u v w = 0 := by
  letI := M.symp.manifold
  haveI := M.symp.finite
  have hopenZ : IsOpen (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target := by
    rw [LiftTarget.extChartAt_target_eq]
    exact (isOpen_extChartAt_target (I := 𝓘(ℝ, TorusModel n)) z₀.torus).prod
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z₀.pt)
  have hopenX : IsOpen (extChartAt 𝓘(ℝ, E) z₀.pt).target := isOpen_extChartAt_target z₀.pt
  have hopenP : IsOpen (univ ×ˢ (extChartAt 𝓘(ℝ, E) z₀.pt).target : Set (LiftModel n E)) :=
    isOpen_univ.prod hopenX
  have hq2 : q.2 ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).target := mem_extChartAt_target_snd hq
  have hcdH : ContDiffAt ℝ ∞ (chartLiftH σ z₀.pt) q :=
    (contDiffOn_chartLiftH σ z₀.pt).contDiffAt (hopenP.mem_nhds ⟨trivial, hq2⟩)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (chartLiftH σ z₀.pt)) q :=
    (hcdH.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).differentiableAt (by exact_mod_cast le_top)
  have hsymm : ∀ a b : LiftModel n E,
      fderiv ℝ (fderiv ℝ (chartLiftH σ z₀.pt)) q a b =
        fderiv ℝ (fderiv ℝ (chartLiftH σ z₀.pt)) q b a :=
    fun a b => (hcdH.isSymmSndFDerivAt (by
      simp [minSmoothness]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq a b
  have hterm : ∀ (a b c : LiftModel n E),
      fderivWithin ℝ (fun r => AN.chartTwoForm 𝓘(ℝ, LiftModel n E) (LiftTarget n X)
          (liftOmega σ K) z₀ r b c)
        (extChartAt 𝓘(ℝ, LiftModel n E) z₀).target q a =
      fderivWithin ℝ (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega z₀.pt y b.2 c.2)
        (extChartAt 𝓘(ℝ, E) z₀.pt).target q.2 a.2 +
      (fderiv ℝ (fderiv ℝ (chartLiftH σ z₀.pt)) q a b * Torus.dyL n c.1 -
        fderiv ℝ (fderiv ℝ (chartLiftH σ z₀.pt)) q a c * Torus.dyL n b.1) := by
    intro a b c
    rw [fderivWithin_of_isOpen hopenZ hq, fderivWithin_of_isOpen hopenX hq2]
    have hev : (fun r => AN.chartTwoForm 𝓘(ℝ, LiftModel n E) (LiftTarget n X)
          (liftOmega σ K) z₀ r b c) =ᶠ[𝓝 q]
        (fun r => Torus.torusOmega n K b.1 c.1 +
          AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega z₀.pt r.2 b.2 c.2 +
          (fderiv ℝ (chartLiftH σ z₀.pt) r b * Torus.dyL n c.1 -
            fderiv ℝ (chartLiftH σ z₀.pt) r c * Torus.dyL n b.1)) := by
      filter_upwards [hopenZ.mem_nhds hq] with r hr
      exact chartTwoForm_liftOmega σ K z₀ r hr b c
    rw [hev.fderiv_eq]
    have hω_at : DifferentiableAt ℝ (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega z₀.pt y b.2 c.2) q.2 :=
      ((M.symp.smooth z₀.pt b.2 c.2).contDiffAt (hopenX.mem_nhds hq2)).differentiableAt
        (by exact_mod_cast le_top)
    have hd1 : HasFDerivAt (fun _ : LiftModel n E => Torus.torusOmega n K b.1 c.1) 0 q :=
      hasFDerivAt_const (𝕜 := ℝ) _ q
    have hd2 : HasFDerivAt (fun r : LiftModel n E => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega z₀.pt r.2 b.2 c.2)
        ((fderiv ℝ (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega z₀.pt y b.2 c.2) q.2).comp
          (ContinuousLinearMap.snd ℝ (TorusModel n) E)) q :=
      hω_at.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ))
    have hd3a := (hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) b q)).mul_const (Torus.dyL n c.1)
    have hd3b := (hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) c q)).mul_const (Torus.dyL n b.1)
    have hd := (hd1.add hd2).add (hd3a.sub hd3b)
    rw [hd.fderiv]
    simp [mul_comm]
  unfold AN.extDeriv
  rw [hterm u v w, hterm v w u, hterm w u v]
  have hclX := M.symp.closed z₀.pt q.2 hq2 u.2 v.2 w.2
  unfold AN.extDeriv at hclX
  have hs1 := hsymm u v
  have hs2 := hsymm v w
  have hs3 := hsymm w u
  linear_combination hclX + Torus.dyL n w.1 * hs1 + Torus.dyL n u.1 * hs2 + Torus.dyL n v.1 * hs3

/-! ### 2. Tameness and uniform `K > 0` by compactness -/

/-- Local tameness constant around any `z₀ : LiftTarget n X`. -/
private theorem exists_local_tame_K (σ : AN.FloerHamiltonianSimplex M.symp n) (z₀ : LiftTarget n X) :
    ∃ U : Set (LiftTarget n X), IsOpen U ∧ z₀ ∈ U ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧
        ∀ K ≥ K₀, ∀ z ∈ U,
          (∀ v : LiftModel n E, v ≠ 0 → 0 < liftOmega σ K z v (liftEndo σ z v)) ∧
          1 ≤ K + dLiftH σ z (Torus.exVec n + Torus.torusVel n z.torus, 0) ∧
          K + dLiftH σ z (Torus.exVec n + Torus.torusVel n z.torus, 0) ≤ 2 * K := by
  letI := M.symp.manifold
  haveI : LocallyCompactSpace ℝ := ⟨fun x s hs => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2), Icc_mem_nhds (by linarith) (by linarith), ?_, isCompact_Icc⟩
    intro y hy
    exact hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])⟩
  haveI : ProperSpace (LiftModel n E) := FiniteDimensional.proper ℝ (LiftModel n E)
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  set cZ := extChartAt 𝓘(ℝ, LiftModel n E) z₀
  set cX := extChartAt 𝓘(ℝ, E) z₀.pt
  set q₀ := cZ z₀
  have hopenZ : IsOpen cZ.target := isOpen_extChartAt_target z₀
  have hopenX : IsOpen cX.target := isOpen_extChartAt_target z₀.pt
  have hopenP : IsOpen (univ ×ˢ cX.target : Set (LiftModel n E)) := isOpen_univ.prod hopenX
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hopenZ q₀ (mem_extChartAt_target z₀)
  set B : Set (LiftModel n E) := Metric.closedBall q₀ (r / 2)
  have hB_sub : B ⊆ cZ.target := (Metric.closedBall_subset_ball (by linarith only [hr0])).trans hr_sub
  have hB_cpt : IsCompact B := isCompact_closedBall q₀ (r / 2)
  have hB_ne : B.Nonempty := ⟨q₀, Metric.mem_closedBall_self (by positivity)⟩
  -- Pull back `liftEndo` to chart coordinates on `B`:
  let Jx : LiftModel n E → E → E := fun q u => chartLiftJ_X σ z₀.pt q u
  let Xh : LiftModel n E → E := fun q => chartLiftHamField σ z₀.pt q
  let ωx : LiftModel n E → E →L[ℝ] E →L[ℝ] ℝ := fun q => chartSympForm M z₀.pt q.2
  let dh : LiftModel n E → LiftModel n E →L[ℝ] ℝ := fun q => fderiv ℝ (chartLiftH σ z₀.pt) q
  have hJx_cont : ContinuousOn (fun p : LiftModel n E × E => Jx p.1 p.2) (B ×ˢ univ) :=
    (contDiffOn_chartLiftJ_X_apply σ z₀.pt).continuousOn.mono
      (fun p hp => ⟨⟨trivial, mem_extChartAt_target_snd (hB_sub hp.1)⟩, trivial⟩)
  have hXh_cont : ContinuousOn Xh B :=
    (contDiffOn_chartLiftHamField σ z₀.pt).continuousOn.mono
      (fun q hq => ⟨trivial, mem_extChartAt_target_snd (hB_sub hq)⟩)
  have hωx_cont : ContinuousOn ωx B :=
    (contDiffOn_chartSympForm M z₀.pt).continuousOn.comp continuousOn_snd
      (fun q hq => mem_extChartAt_target_snd (hB_sub hq))
  have hdh_cont : ContinuousOn dh B := by
    refine ContinuousOn.mono ?_ hB_sub
    intro q hq
    exact (((contDiffOn_chartLiftH σ z₀.pt).contDiffAt
      (hopenP.mem_nhds ⟨trivial, mem_extChartAt_target_snd hq⟩)).fderiv_right
      (m := ∞) (by exact_mod_cast le_rfl)).continuousAt.continuousWithinAt
  -- Uniform bounds on `B`:
  have hω_cb : IsCompact ((B ×ˢ Metric.closedBall (0 : E) 1) ×ˢ Metric.closedBall (0 : E) 1) :=
    (hB_cpt.prod (isCompact_closedBall 0 1)).prod (isCompact_closedBall 0 1)
  have hω_eval_cont : ContinuousOn
      (fun p : (LiftModel n E × E) × E => ωx p.1.1 p.1.2 p.2)
      ((B ×ˢ Metric.closedBall (0 : E) 1) ×ˢ Metric.closedBall (0 : E) 1) := by
    have h1 : ContinuousOn (fun p : (LiftModel n E × E) × E => ωx p.1.1 p.1.2)
        ((B ×ˢ Metric.closedBall (0 : E) 1) ×ˢ Metric.closedBall (0 : E) 1) :=
      (hωx_cont.comp (continuousOn_fst.comp continuousOn_fst (fun _ hp => hp.1))
        (fun _ hp => hp.1.1)).clm_apply (continuousOn_snd.comp continuousOn_fst (fun _ hp => hp.1))
    exact h1.clm_apply continuousOn_snd
  obtain ⟨M_ω, hM_ω⟩ := hω_cb.exists_bound_of_continuousOn hω_eval_cont
  have hω_le : ∀ q ∈ B, ∀ u w : E, |ωx q u w| ≤ max M_ω 0 * ‖u‖ * ‖w‖ := by
    intro q hq u w
    by_cases hu : u = 0
    · subst hu; simp
    · by_cases hw : w = 0
      · subst hw; simp
      · have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
        set u₁ : E := (‖u‖⁻¹) • u
        set w₁ : E := (‖w‖⁻¹) • w
        have hu₁ : u₁ ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),
            inv_mul_cancel₀ hu0.ne']
        have hw₁ : w₁ ∈ Metric.closedBall (0 : E) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le),
            inv_mul_cancel₀ hw0.ne']
        have hlin : ωx q u w = ‖u‖ * ‖w‖ * ωx q u₁ w₁ := by
          have hu' : ‖u‖ • u₁ = u := by dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
          have hw' : ‖w‖ • w₁ = w := by dsimp only [w₁]; rw [smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
          calc ωx q u w = ωx q (‖u‖ • u₁) (‖w‖ • w₁) := by rw [hu', hw']
            _ = ‖u‖ • (ωx q u₁ (‖w‖ • w₁)) := by rw [(ωx q).map_smul, ContinuousLinearMap.smul_apply]
            _ = ‖u‖ * (‖w‖ * ωx q u₁ w₁) := by rw [(ωx q u₁).map_smul, smul_eq_mul, smul_eq_mul]
            _ = ‖u‖ * ‖w‖ * ωx q u₁ w₁ := by ring
        rw [hlin, abs_mul, abs_mul, abs_of_nonneg hu0.le, abs_of_nonneg hw0.le]
        have hb : ‖ωx q u₁ w₁‖ ≤ max M_ω 0 := (hM_ω ((q, u₁), w₁) ⟨⟨hq, hu₁⟩, hw₁⟩).trans (le_max_left M_ω 0)
        rw [Real.norm_eq_abs] at hb
        calc ‖u‖ * ‖w‖ * |ωx q u₁ w₁|
            ≤ ‖u‖ * ‖w‖ * max M_ω 0 := mul_le_mul_of_nonneg_left hb (by positivity)
          _ = max M_ω 0 * ‖u‖ * ‖w‖ := by ring
  obtain ⟨M_X, hM_X⟩ := hB_cpt.exists_bound_of_continuousOn hXh_cont
  obtain ⟨M_dh, hM_dh⟩ := hB_cpt.exists_bound_of_continuousOn hdh_cont
  have hJ_cb : IsCompact (B ×ˢ Metric.closedBall (0 : E) 1) := hB_cpt.prod (isCompact_closedBall 0 1)
  obtain ⟨M_J, hM_J⟩ := hJ_cb.exists_bound_of_continuousOn
    (hJx_cont.mono (fun p hp => ⟨hp.1, trivial⟩))
  have hJ_le : ∀ q ∈ B, ∀ u : E, ‖Jx q u‖ ≤ max M_J 0 * ‖u‖ := by
    intro q hq u
    by_cases hu : u = 0
    · subst hu
      change ‖chartLiftJ_X σ z₀.pt q 0‖ ≤ _
      simp
    · have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set u₁ : E := (‖u‖⁻¹) • u
      have hu₁ : u₁ ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),
          inv_mul_cancel₀ hu0.ne']
      have hlin : Jx q u = ‖u‖ • Jx q u₁ := by
        change chartLiftJ_X σ z₀.pt q u = ‖u‖ • chartLiftJ_X σ z₀.pt q ((‖u‖⁻¹) • u)
        rw [_root_.map_smul, smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
      rw [hlin, norm_smul, Real.norm_of_nonneg hu0.le, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM_J (q, u₁) ⟨hq, hu₁⟩).trans (le_max_left _ _)) hu0.le
  -- Uniform lower bound `c₀ > 0` for `ω_X(u, J_X u) ≥ c₀ * ‖u‖²` on `B`:
  have hcoerc : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q ∈ B, ∀ u : E, c₀ * ‖u‖ ^ 2 ≤ ωx q u (Jx q u) := by
    by_cases hE : Subsingleton E
    · refine ⟨1, one_pos, fun q _ u => ?_⟩
      have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      simp
    · rw [not_subsingleton_iff_nontrivial] at hE
      obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
      have hS_ne : (Metric.sphere (0 : E) 1).Nonempty :=
        ⟨(‖e₀‖⁻¹) • e₀, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]⟩
      have hBS_cpt : IsCompact (B ×ˢ Metric.sphere (0 : E) 1) := hB_cpt.prod (isCompact_sphere 0 1)
      have hq_cont : ContinuousOn (fun p : LiftModel n E × E => ωx p.1 p.2 (Jx p.1 p.2))
          (B ×ˢ Metric.sphere (0 : E) 1) := by
        have h1 : ContinuousOn (fun p : LiftModel n E × E => ωx p.1 p.2) (B ×ˢ Metric.sphere (0 : E) 1) :=
          (hωx_cont.comp continuousOn_fst (fun _ hp => hp.1)).clm_apply continuousOn_snd
        have h2 : ContinuousOn (fun p : LiftModel n E × E => Jx p.1 p.2) (B ×ˢ Metric.sphere (0 : E) 1) :=
          hJx_cont.mono (fun _ hp => ⟨hp.1, trivial⟩)
        exact h1.clm_apply h2
      obtain ⟨p_min, hp_min, hmin⟩ := hBS_cpt.exists_isMinOn (hB_ne.prod hS_ne) hq_cont
      have hpos_pt : ∀ q ∈ B, ∀ u : E, u ≠ 0 → 0 < ωx q u (Jx q u) := by
        intro q hq u hu
        have hq2 : q.2 ∈ cX.target := mem_extChartAt_target_snd (hB_sub hq)
        have hmem_x : cX.symm q.2 ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).source := cX.map_target hq2
        have hmem_s : cX.symm q.2 ∈ (extChartAt 𝓘(ℝ, E) (cX.symm q.2)).source := mem_extChartAt_source _
        have hpsi_J : psi z₀.pt q.2 (Jx q u) =
            liftJ_X σ ⟨Torus.proj n q.1, cX.symm q.2⟩ (psi z₀.pt q.2 u) := by
          change psi z₀.pt q.2 (tangentCoordChange 𝓘(ℝ, E) (cX.symm q.2) z₀.pt (cX.symm q.2)
              (liftJ_X σ ⟨Torus.proj n q.1, cX.symm q.2⟩
                (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm q.2) (cX.symm q.2) u))) = _
          rw [psi_coord z₀.pt q.2 hq2]
          congr 1
          have h1 := psi_coord z₀.pt q.2 hq2
            (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm q.2) (cX.symm q.2) u)
          have hcomp : tangentCoordChange 𝓘(ℝ, E) (cX.symm q.2) z₀.pt (cX.symm q.2)
              (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm q.2) (cX.symm q.2) u) =
              tangentCoordChange 𝓘(ℝ, E) z₀.pt z₀.pt (cX.symm q.2) u :=
            tangentCoordChange_comp (I := 𝓘(ℝ, E)) ⟨⟨hmem_x, hmem_s⟩, hmem_x⟩
          rw [tangentCoordChange_self (I := 𝓘(ℝ, E)) hmem_x] at hcomp
          rw [hcomp] at h1
          exact h1.symm
        change M.symp.omega (cX.symm q.2) (psi z₀.pt q.2 u) (psi z₀.pt q.2 (Jx q u)) > 0
        rw [hpsi_J]
        have hne : psi z₀.pt q.2 u ≠ 0 := fun h0 =>
          hu (psi_injective z₀.pt q.2 hq2 (h0.trans (map_zero _).symm))
        exact σ.tame (Torus.torusSimplex n (Torus.proj n q.1)) (cX.symm q.2) (psi z₀.pt q.2 u) hne
      have hc0_pos : 0 < ωx p_min.1 p_min.2 (Jx p_min.1 p_min.2) := by
        refine hpos_pt p_min.1 hp_min.1 p_min.2 ?_
        have hnorm : ‖p_min.2‖ = 1 := by simpa [Metric.mem_sphere] using hp_min.2
        intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
      refine ⟨ωx p_min.1 p_min.2 (Jx p_min.1 p_min.2), hc0_pos, fun q hq u => ?_⟩
      by_cases hu : u = 0
      · subst hu
        change _ ≤ ωx q 0 (chartLiftJ_X σ z₀.pt q 0)
        simp
      · have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
        set u₁ : E := (‖u‖⁻¹) • u
        have hu₁ : u₁ ∈ Metric.sphere (0 : E) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne']
        have hle := isMinOn_iff.mp hmin (q, u₁) ⟨hq, hu₁⟩
        have hscale : ωx q u (Jx q u) = ‖u‖ ^ 2 * ωx q u₁ (Jx q u₁) := by
          have h1 : ‖u‖ • u₁ = u := by
            dsimp only [u₁]
            rw [smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]
          have h2 : ‖u‖ • Jx q u₁ = Jx q u := by
            have h3 : Jx q (‖u‖ • u₁) = ‖u‖ • Jx q u₁ := (chartLiftJ_X σ z₀.pt q).map_smul ‖u‖ u₁
            rw [h1] at h3
            exact h3.symm
          calc ωx q u (Jx q u) = ωx q (‖u‖ • u₁) (‖u‖ • Jx q u₁) := by rw [h1, h2]
            _ = ‖u‖ • (ωx q u₁ (‖u‖ • Jx q u₁)) := by rw [(ωx q).map_smul, ContinuousLinearMap.smul_apply]
            _ = ‖u‖ * (‖u‖ * ωx q u₁ (Jx q u₁)) := by rw [(ωx q u₁).map_smul, smul_eq_mul, smul_eq_mul]
            _ = ‖u‖ ^ 2 * ωx q u₁ (Jx q u₁) := by ring
        rw [hscale, mul_comm]
        exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  obtain ⟨c₀, hc₀, hcoerc⟩ := hcoerc
  -- Bound `torusVel` and `∑ W_j²` on `B`:
  let Vt : LiftModel n E → TorusModel n := fun q => Torus.torusVel n (Torus.proj n q.1)
  let Vsq : LiftModel n E → ℝ := fun q => ∑ j : Fin n, (Vt q (Torus.idxAngle n j)) ^ 2
  have hVt_cont : ContinuousOn Vt B :=
    ((Torus.contDiff_torusVel_proj n).continuous.comp continuous_fst).continuousOn
  have hVsq_cont : ContinuousOn Vsq B := by
    refine Continuous.continuousOn ?_
    refine continuous_finset_sum _ fun j _ => ?_
    exact (((continuous_apply (Torus.idxAngle n j)).comp
      ((Torus.contDiff_torusVel_proj n).continuous.comp continuous_fst)).pow 2)
  obtain ⟨M_V, hM_V⟩ := hB_cpt.exists_bound_of_continuousOn hVt_cont
  obtain ⟨M_Vsq, hM_Vsq⟩ := hB_cpt.exists_bound_of_continuousOn hVsq_cont
  set Aω : ℝ := max M_ω 0
  set AX : ℝ := max M_X 0
  set Adh : ℝ := max M_dh 0
  set AJ : ℝ := max M_J 0
  set AV : ℝ := max M_V 0
  set AVsq : ℝ := max M_Vsq 0
  have hstdJ_norm : ∀ v : TorusModel n, ‖Torus.stdJ n v‖ ≤ ‖v‖ := by
    intro v
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    rw [Torus.stdJ_apply]
    split_ifs
    · rw [norm_neg]; exact norm_le_pi_norm v _
    · exact norm_le_pi_norm v _
  set Cu : ℝ := Aω * (AX + AJ * AX) + Adh * (1 + AJ)
  set Cf : ℝ := 2 * Adh
  set C0 : ℝ := Adh * (2 + 2 * AV + AX + AJ * AX)
  set K₀ : ℝ := max ((1 / 2) * AVsq + C0 + Cu ^ 2 / (2 * c₀) + Cf ^ 2 + 1) (Adh * (1 + AV) + 2)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let U : Set (LiftTarget n X) := cZ.source ∩ cZ ⁻¹' Metric.ball q₀ (r / 2)
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, LiftModel n E)) z₀).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓘(ℝ, LiftModel n E)) z₀) Metric.isOpen_ball
  have hU_mem : z₀ ∈ U := ⟨mem_extChartAt_source z₀, Metric.mem_ball_self (by positivity)⟩
  refine ⟨U, hU_open, hU_mem, K₀, hK₀_pos, fun K hK z hz => ?_⟩
  set q : LiftModel n E := cZ z
  have hqB : q ∈ B := Metric.ball_subset_closedBall hz.2
  have hqT : q ∈ cZ.target := hB_sub hqB
  have hqz : cZ.symm q = z := cZ.left_inv hz.1
  have hq2 : q.2 ∈ cX.target := mem_extChartAt_target_snd hqT
  have htor : Torus.proj n q.1 = z.torus := congrArg LiftTarget.torus hqz
  have hpt : cX.symm q.2 = z.pt := congrArg LiftTarget.pt hqz
  have hzeq : (⟨Torus.proj n q.1, cX.symm q.2⟩ : LiftTarget n X) = z := LiftTarget.ext htor hpt
  have hmem_x : z.pt ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).source := by
    have h := hz.1
    rw [LiftTarget.extChartAt_source_eq] at h
    exact h.2
  have hV_norm : ‖Torus.torusVel n z.torus‖ ≤ AV := by
    rw [← htor]
    exact (hM_V q hqB).trans (le_max_left _ _)
  have hVsq_le : ∑ j : Fin n, (Torus.torusVel n z.torus (Torus.idxAngle n j)) ^ 2 ≤ AVsq := by
    have hnn : 0 ≤ Vsq q := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hb : Vsq q ≤ AVsq := by
      rw [← Real.norm_of_nonneg hnn]
      exact (hM_Vsq q hqB).trans (le_max_left M_Vsq 0)
    dsimp only [Vsq, Vt] at hb
    rwa [htor] at hb
  constructor
  · intro v hv
    set u : E := tangentCoordChange 𝓘(ℝ, E) z.pt z₀.pt z.pt v.2
    have hpsi_u : psi z₀.pt q.2 u = v.2 := by
      have h := psi_coord z₀.pt q.2 hq2 v.2
      rw [hpt] at h
      exact h
    have hne_pair : v.1 ≠ 0 ∨ u ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hv
      apply Prod.ext hcon.1
      rw [← hpsi_u, hcon.2, map_zero]
      rfl
    have hpsi_w : psi z₀.pt q.2
        (Jx q u + Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)) =
        (liftEndo σ z v).2 := by
      have hpsi_J : ∀ w : E, psi z₀.pt q.2 (Jx q w) = liftJ_X σ z (psi z₀.pt q.2 w) := by
        intro w
        change psi z₀.pt q.2 (tangentCoordChange 𝓘(ℝ, E) (cX.symm q.2) z₀.pt (cX.symm q.2)
            (liftJ_X σ ⟨Torus.proj n q.1, cX.symm q.2⟩
              (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm q.2) (cX.symm q.2) w))) = _
        rw [psi_coord z₀.pt q.2 hq2]
        have h1 := psi_coord z₀.pt q.2 hq2
          (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm q.2) (cX.symm q.2) w)
        have hmx' : cX.symm q.2 ∈ (extChartAt 𝓘(ℝ, E) z₀.pt).source := by rwa [hpt]
        have hms' : cX.symm q.2 ∈ (extChartAt 𝓘(ℝ, E) (cX.symm q.2)).source := mem_extChartAt_source _
        have hcomp : tangentCoordChange 𝓘(ℝ, E) (cX.symm q.2) z₀.pt (cX.symm q.2)
            (tangentCoordChange 𝓘(ℝ, E) z₀.pt (cX.symm q.2) (cX.symm q.2) w) =
            tangentCoordChange 𝓘(ℝ, E) z₀.pt z₀.pt (cX.symm q.2) w :=
          tangentCoordChange_comp (I := 𝓘(ℝ, E)) ⟨⟨hmx', hms'⟩, hmx'⟩
        rw [tangentCoordChange_self (I := 𝓘(ℝ, E)) hmx'] at hcomp
        rw [hcomp] at h1
        rw [← h1, hzeq]
      have hpsi_X : psi z₀.pt q.2 (Xh q) = liftHamField σ z := by
        dsimp only [Xh]
        rw [chartLiftHamField_eq_tangentCoordChange σ z₀.pt q hq2, psi_coord z₀.pt q.2 hq2, hzeq]
      rw [map_sub, map_add, _root_.map_smul, _root_.map_smul, hpsi_J u, hpsi_u, hpsi_X, hpsi_J (Xh q), hpsi_X]
      rfl
    set w2 : E := Jx q u + Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)
    have hval : liftOmega σ K z v (liftEndo σ z v) =
        Torus.torusOmega n K v.1 (Torus.torusEndo n z.torus v.1) +
        ωx q u (Jx q u) +
        ωx q u (Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)) +
        (dh q (v.1, u) * Torus.dyL n (Torus.torusEndo n z.torus v.1) -
          dh q (Torus.torusEndo n z.torus v.1, w2) * Torus.dyL n v.1) := by
      have hd1 : dLiftH σ z v = dh q (v.1, u) := by
        have h := dLiftH_chart σ z₀.pt q hq2 (v.1, u)
        rw [hzeq, hpsi_u] at h
        exact h
      have hd2 : dLiftH σ z (liftEndo σ z v) =
          dh q (Torus.torusEndo n z.torus v.1, w2) := by
        have h := dLiftH_chart σ z₀.pt q hq2 (Torus.torusEndo n z.torus v.1, w2)
        rw [hzeq, hpsi_w] at h
        exact h
      have hωeq : M.symp.omega z.pt v.2 (liftEndo σ z v).2 = ωx q u w2 := by
        rw [← hpsi_u, ← hpsi_w, ← hpt]
        rfl
      have hw2_split : w2 = Jx q u + (Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)) := by
        dsimp only [w2]; abel
      rw [liftOmega_apply, hd1, hd2, hωeq, hw2_split, map_add, liftEndo_apply]
      ring
    -- Split torus norm into base `R₀ = √(a² + b²)` and fiber `R₁ = √(∑ (p_j² + q_j²))`:
    set R₀ : ℝ := Real.sqrt (Torus.dxL n v.1 ^ 2 + Torus.dyL n v.1 ^ 2)
    set R₁ : ℝ := Real.sqrt (∑ j : Fin n, (v.1 (Torus.idxAngle n j) ^ 2 + v.1 (Torus.idxOddAngle n j) ^ 2))
    have hR₀_nn : 0 ≤ R₀ := Real.sqrt_nonneg _
    have hR₁_nn : 0 ≤ R₁ := Real.sqrt_nonneg _
    have hR₀_sq : R₀ ^ 2 = Torus.dxL n v.1 ^ 2 + Torus.dyL n v.1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hR₁_sq : R₁ ^ 2 = ∑ j : Fin n, (v.1 (Torus.idxAngle n j) ^ 2 + v.1 (Torus.idxOddAngle n j) ^ 2) :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => by positivity)
    have hdx_R₀ : |Torus.dxL n v.1| ≤ R₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (Torus.dyL n v.1)])
    have hdy_R₀ : |Torus.dyL n v.1| ≤ R₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (Torus.dxL n v.1)])
    have hv1_le : ‖v.1‖ ≤ R₀ + R₁ := by
      have hsq := Torus.norm_sq_le_base_add_fiber n v.1
      rw [← hR₀_sq, ← hR₁_sq] at hsq
      have h1 : ‖v.1‖ ^ 2 ≤ (R₀ + R₁) ^ 2 := by nlinarith only [hsq, hR₀_nn, hR₁_nn]
      nlinarith only [h1, norm_nonneg v.1, hR₀_nn, hR₁_nn]
    have hJtor_le : ‖Torus.torusEndo n z.torus v.1‖ ≤ (1 + 2 * AV) * R₀ + R₁ := by
      rw [Torus.torusEndo_apply]
      have h1 : ‖Torus.stdJ n v.1‖ ≤ R₀ + R₁ := (hstdJ_norm v.1).trans hv1_le
      have h2 : ‖Torus.dxL n v.1 • Torus.stdJ n (Torus.torusVel n z.torus)‖ ≤ AV * R₀ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul ((hstdJ_norm _).trans hV_norm) hdx_R₀ (abs_nonneg _) (le_max_right _ _)
      have h3 : ‖Torus.dyL n v.1 • Torus.torusVel n z.torus‖ ≤ AV * R₀ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul hV_norm hdy_R₀ (abs_nonneg _) (le_max_right _ _)
      calc ‖Torus.stdJ n v.1 - Torus.dxL n v.1 • Torus.stdJ n (Torus.torusVel n z.torus) -
              Torus.dyL n v.1 • Torus.torusVel n z.torus‖
          ≤ ‖Torus.stdJ n v.1 - Torus.dxL n v.1 • Torus.stdJ n (Torus.torusVel n z.torus)‖ +
              ‖Torus.dyL n v.1 • Torus.torusVel n z.torus‖ := norm_sub_le _ _
        _ ≤ (‖Torus.stdJ n v.1‖ + ‖Torus.dxL n v.1 • Torus.stdJ n (Torus.torusVel n z.torus)‖) +
              ‖Torus.dyL n v.1 • Torus.torusVel n z.torus‖ := add_le_add_right (norm_sub_le _ _) _
        _ ≤ (R₀ + R₁ + AV * R₀) + AV * R₀ := add_le_add (add_le_add h1 h2) h3
        _ = (1 + 2 * AV) * R₀ + R₁ := by ring
    have hXrem_le : ‖Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)‖ ≤ (AX + AJ * AX) * R₀ := by
      have ha : ‖Torus.dxL n v.1 • Xh q‖ ≤ AX * R₀ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul ((hM_X q hqB).trans (le_max_left _ _)) hdx_R₀ (abs_nonneg _) (le_max_right _ _)
      have hb : ‖Torus.dyL n v.1 • Jx q (Xh q)‖ ≤ (AJ * AX) * R₀ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        have hJX : ‖Jx q (Xh q)‖ ≤ AJ * AX :=
          (hJ_le q hqB (Xh q)).trans (mul_le_mul_of_nonneg_left ((hM_X q hqB).trans (le_max_left _ _)) (le_max_right _ _))
        exact mul_le_mul hJX hdy_R₀ (abs_nonneg _) (by positivity)
      calc ‖Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)‖
          ≤ ‖Torus.dxL n v.1 • Xh q‖ + ‖Torus.dyL n v.1 • Jx q (Xh q)‖ := norm_sub_le _ _
        _ ≤ AX * R₀ + (AJ * AX) * R₀ := add_le_add ha hb
        _ = (AX + AJ * AX) * R₀ := by ring
    have hω_rem : |ωx q u (Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q))| ≤
        Aω * (AX + AJ * AX) * ‖u‖ * R₀ := by
      calc |ωx q u (Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q))|
          ≤ Aω * ‖u‖ * ‖Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)‖ :=
            hω_le q hqB u _
        _ ≤ (Aω * ‖u‖) * ((AX + AJ * AX) * R₀) :=
          mul_le_mul_of_nonneg_left hXrem_le (by positivity)
        _ = Aω * (AX + AJ * AX) * ‖u‖ * R₀ := by ring
    have hdh_rem : |dh q (v.1, u) * Torus.dyL n (Torus.torusEndo n z.torus v.1) -
          dh q (Torus.torusEndo n z.torus v.1, w2) * Torus.dyL n v.1| ≤
        Adh * (1 + AJ) * ‖u‖ * R₀ + Cf * R₁ * R₀ + C0 * R₀ ^ 2 := by
      have hdhb : ‖dh q‖ ≤ Adh := (hM_dh q hqB).trans (le_max_left _ _)
      have hw2_le : ‖w2‖ ≤ AJ * ‖u‖ + (AX + AJ * AX) * R₀ := by
        have h1 := hJ_le q hqB u
        have hsub : w2 = Jx q u + (Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)) := by
          dsimp only [w2]; abel
        rw [hsub]
        exact (norm_add_le _ _).trans (add_le_add h1 hXrem_le)
      have hnorm1 : ‖(v.1, u)‖ ≤ R₀ + R₁ + ‖u‖ := by
        rw [Prod.norm_def]
        exact max_le (by linarith only [hv1_le, norm_nonneg u]) (by linarith only [hR₀_nn, hR₁_nn])
      have hnorm2 : ‖(Torus.torusEndo n z.torus v.1, w2)‖ ≤
          (1 + 2 * AV + AX + AJ * AX) * R₀ + R₁ + AJ * ‖u‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have hnn1 : 0 ≤ (AX + AJ * AX) * R₀ := by positivity
          have hnn2 : 0 ≤ AJ * ‖u‖ := by positivity
          linarith only [hJtor_le, hnn1, hnn2]
        · have hnn1 : 0 ≤ (1 + 2 * AV) * R₀ := by positivity
          linarith only [hw2_le, hnn1, hR₁_nn]
      have ht1 : |dh q (v.1, u) * Torus.dyL n (Torus.torusEndo n z.torus v.1)| ≤
          Adh * (R₀ + R₁ + ‖u‖) * R₀ := by
        rw [abs_mul, Torus.dyL_torusEndo]
        have ha : |dh q (v.1, u)| ≤ Adh * (R₀ + R₁ + ‖u‖) := by
          rw [← Real.norm_eq_abs]
          exact ((dh q).le_opNorm _).trans (mul_le_mul hdhb hnorm1 (norm_nonneg _) (le_max_right _ _))
        exact mul_le_mul ha hdx_R₀ (abs_nonneg _) (by positivity)
      have ht2 : |dh q (Torus.torusEndo n z.torus v.1, w2) * Torus.dyL n v.1| ≤
          Adh * ((1 + 2 * AV + AX + AJ * AX) * R₀ + R₁ + AJ * ‖u‖) * R₀ := by
        rw [abs_mul]
        have ha : |dh q (Torus.torusEndo n z.torus v.1, w2)| ≤
            Adh * ((1 + 2 * AV + AX + AJ * AX) * R₀ + R₁ + AJ * ‖u‖) := by
          rw [← Real.norm_eq_abs]
          exact ((dh q).le_opNorm _).trans (mul_le_mul hdhb hnorm2 (norm_nonneg _) (le_max_right _ _))
        exact mul_le_mul ha hdy_R₀ (abs_nonneg _) (by positivity)
      calc |dh q (v.1, u) * Torus.dyL n (Torus.torusEndo n z.torus v.1) -
              dh q (Torus.torusEndo n z.torus v.1, w2) * Torus.dyL n v.1|
          ≤ |dh q (v.1, u) * Torus.dyL n (Torus.torusEndo n z.torus v.1)| +
              |dh q (Torus.torusEndo n z.torus v.1, w2) * Torus.dyL n v.1| := abs_sub _ _
        _ ≤ Adh * (R₀ + R₁ + ‖u‖) * R₀ +
              Adh * ((1 + 2 * AV + AX + AJ * AX) * R₀ + R₁ + AJ * ‖u‖) * R₀ := add_le_add ht1 ht2
        _ = Adh * (1 + AJ) * ‖u‖ * R₀ + Cf * R₁ * R₀ + C0 * R₀ ^ 2 := by dsimp only [Cf, C0]; ring
    -- Apply Young's inequalities for `‖u‖ * R₀` and `R₁ * R₀`:
    have hyoung_u : Cu * ‖u‖ * R₀ ≤ (c₀ / 2) * ‖u‖ ^ 2 + (Cu ^ 2 / (2 * c₀)) * R₀ ^ 2 := by
      have hsq : 0 ≤ (c₀ * ‖u‖ - Cu * R₀) ^ 2 := sq_nonneg _
      have h2c : (0 : ℝ) < 2 * c₀ := by positivity
      have hmul : 2 * c₀ * (Cu * ‖u‖ * R₀) ≤ 2 * c₀ * ((c₀ / 2) * ‖u‖ ^ 2 + (Cu ^ 2 / (2 * c₀)) * R₀ ^ 2) := by
        rw [mul_add]
        have h1 : 2 * c₀ * ((Cu ^ 2 / (2 * c₀)) * R₀ ^ 2) = Cu ^ 2 * R₀ ^ 2 := by
          rw [← mul_assoc, mul_div_cancel₀ _ h2c.ne']
        have h2 : 2 * c₀ * ((c₀ / 2) * ‖u‖ ^ 2) = c₀ ^ 2 * ‖u‖ ^ 2 := by ring
        rw [h1, h2]
        nlinarith only [hsq]
      exact le_of_mul_le_mul_left hmul h2c
    have hyoung_f : Cf * R₁ * R₀ ≤ (1 / 4) * R₁ ^ 2 + Cf ^ 2 * R₀ ^ 2 := by
      have hsq : 0 ≤ ((1 / 2) * R₁ - Cf * R₀) ^ 2 := sq_nonneg _
      nlinarith only [hsq]
    have htor_low := Torus.torusOmega_torusEndo_lower n K z.torus v.1
    rw [← hR₀_sq, ← hR₁_sq] at htor_low
    have htor_low2 : (K - (1 / 2) * AVsq) * R₀ ^ 2 + (1 / 2) * R₁ ^ 2 ≤
        Torus.torusOmega n K v.1 (Torus.torusEndo n z.torus v.1) := by
      have hmul : (K - (1 / 2) * AVsq) * R₀ ^ 2 ≤
          (K - (1 / 2) * ∑ j : Fin n, (Torus.torusVel n z.torus (Torus.idxAngle n j)) ^ 2) * R₀ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hVsq_le]) (sq_nonneg _)
      linarith only [htor_low, hmul]
    have hco := hcoerc q hqB u
    have hK_ge : (1 / 2) * AVsq + C0 + Cu ^ 2 / (2 * c₀) + Cf ^ 2 + 1 ≤ K := (le_max_left _ _).trans hK
    have hKmul : ((1 / 2) * AVsq + C0 + Cu ^ 2 / (2 * c₀) + Cf ^ 2 + 1) * R₀ ^ 2 ≤ K * R₀ ^ 2 :=
      mul_le_mul_of_nonneg_right hK_ge (sq_nonneg _)
    have hneg1 := neg_abs_le (ωx q u (Torus.dxL n v.1 • Xh q - Torus.dyL n v.1 • Jx q (Xh q)))
    have hneg2 := neg_abs_le (dh q (v.1, u) * Torus.dyL n (Torus.torusEndo n z.torus v.1) -
          dh q (Torus.torusEndo n z.torus v.1, w2) * Torus.dyL n v.1)
    have hCu_eq : Aω * (AX + AJ * AX) * ‖u‖ * R₀ + Adh * (1 + AJ) * ‖u‖ * R₀ = Cu * ‖u‖ * R₀ := by
      dsimp only [Cu]; ring
    have hstrict : 0 < R₀ ^ 2 + (1 / 4) * R₁ ^ 2 + (c₀ / 2) * ‖u‖ ^ 2 := by
      rcases hne_pair with hv1 | hu
      · have hv1_pos : 0 < ‖v.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
        have hsum_pos : 0 < R₀ ^ 2 + R₁ ^ 2 := by
          have hsq := Torus.norm_sq_le_base_add_fiber n v.1
          rw [← hR₀_sq, ← hR₁_sq] at hsq
          linarith only [hv1_pos, hsq]
        have hu_nn : 0 ≤ (c₀ / 2) * ‖u‖ ^ 2 := by positivity
        nlinarith only [hsum_pos, sq_nonneg R₀, sq_nonneg R₁, hu_nn]
      · have hu_pos : 0 < (c₀ / 2) * ‖u‖ ^ 2 := mul_pos (half_pos hc₀) (sq_pos_of_pos (norm_pos_iff.mpr hu))
        nlinarith only [hu_pos, sq_nonneg R₀, sq_nonneg R₁]
    linarith only [hval, htor_low2, hco, hω_rem, hdh_rem, hneg1, hneg2, hyoung_u, hyoung_f, hKmul, hCu_eq, hstrict]
  · -- `1 ≤ K + d(liftH)(exVec + torusVel, 0) ≤ 2 * K`:
    have hdx_val : dLiftH σ z (Torus.exVec n + Torus.torusVel n z.torus, 0) =
        dh q (Torus.exVec n + Torus.torusVel n z.torus, 0) := by
      have h := dLiftH_chart σ z₀.pt q hq2 (Torus.exVec n + Torus.torusVel n z.torus, 0)
      rw [hzeq, map_zero] at h
      exact h
    have hex_norm : ‖Torus.exVec n‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      unfold Torus.exVec Pi.single Function.update
      split_ifs <;> simp
    have hpair_norm : ‖(Torus.exVec n + Torus.torusVel n z.torus, (0 : E))‖ ≤ 1 + AV := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact (norm_add_le _ _).trans (add_le_add hex_norm hV_norm)
    have hbound : |dh q (Torus.exVec n + Torus.torusVel n z.torus, 0)| ≤ Adh * (1 + AV) := by
      rw [← Real.norm_eq_abs]
      exact ((dh q).le_opNorm _).trans (mul_le_mul ((hM_dh q hqB).trans (le_max_left _ _))
        hpair_norm (norm_nonneg _) (le_max_right _ _))
    have hK_ge : Adh * (1 + AV) + 2 ≤ K := (le_max_right _ _).trans hK
    have hneg := neg_abs_le (dh q (Torus.exVec n + Torus.torusVel n z.torus, 0))
    have hpos := le_abs_self (dh q (Torus.exVec n + Torus.torusVel n z.torus, 0))
    rw [hdx_val]
    exact ⟨by linarith only [hK_ge, hbound, hneg], by linarith only [hK_ge, hbound, hpos]⟩

/-- Forcing density term `K + d(liftH)(z)(exVec + torusVel z.torus, 0)` in the exact energy identity. -/
def forcingTerm (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ) (z : LiftTarget n X) : ℝ :=
  K + dLiftH σ z (Torus.exVec n + Torus.torusVel n z.torus, 0)

/-- Global uniform tameness constant `K > 0` over compact `LiftTarget n X`. -/
theorem exists_tame_K (σ : AN.FloerHamiltonianSimplex M.symp n) :
    ∃ K : ℝ, 0 < K ∧
      (∀ z : LiftTarget n X, ∀ v : LiftModel n E, v ≠ 0 →
        0 < liftOmega σ K z v (liftEndo σ z v)) ∧
      (∀ z : LiftTarget n X, 1 ≤ forcingTerm σ K z) ∧
      (∀ z : LiftTarget n X, forcingTerm σ K z ≤ 2 * K) := by
  letI := M.symp.manifold
  haveI := M.compact
  haveI := M.hausdorff
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    choose U hUo hUm Kloc hKloc_pos hKloc using fun z₀ => exists_local_tame_K σ z₀
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo (fun z _ => mem_iUnion.mpr ⟨z, hUm z⟩)
    let z_arb : LiftTarget n X := ⟨Torus.proj n 0, x₀⟩
    have hs_ne : s.Nonempty := by
      have hmem := hs (mem_univ z_arb)
      rw [mem_iUnion₂] at hmem
      obtain ⟨z₀, hz₀, _⟩ := hmem
      exact ⟨z₀, hz₀⟩
    set Kmax : ℝ := s.sup' hs_ne Kloc
    have hKmax_pos : 0 < Kmax := by
      obtain ⟨z₀, hz₀⟩ := hs_ne
      exact lt_of_lt_of_le (hKloc_pos z₀) (Finset.le_sup' Kloc hz₀)
    refine ⟨Kmax, hKmax_pos, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · have hmem := hs (mem_univ z)
      rw [mem_iUnion₂] at hmem
      obtain ⟨z₀, hz₀, hzz₀⟩ := hmem
      exact (hKloc z₀ Kmax (Finset.le_sup' Kloc hz₀) z hzz₀).1
    · have hmem := hs (mem_univ z)
      rw [mem_iUnion₂] at hmem
      obtain ⟨z₀, hz₀, hzz₀⟩ := hmem
      exact (hKloc z₀ Kmax (Finset.le_sup' Kloc hz₀) z hzz₀).2.1
    · have hmem := hs (mem_univ z)
      rw [mem_iUnion₂] at hmem
      obtain ⟨z₀, hz₀, hzz₀⟩ := hmem
      exact (hKloc z₀ Kmax (Finset.le_sup' Kloc hz₀) z hzz₀).2.2
  · refine ⟨1, one_pos, fun z => (hX ⟨z.pt⟩).elim, fun z => (hX ⟨z.pt⟩).elim, fun z => (hX ⟨z.pt⟩).elim⟩

/-! ### 3. Closed symplectic manifold `liftClosedSymp` and tame `J` `liftTameJ` -/

/-- The lifted closed symplectic manifold `(LiftTarget n X, liftOmega σ K)`. -/
def liftClosedSymp (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ)
    (hK_tame : ∀ z : LiftTarget n X, ∀ v : LiftModel n E, v ≠ 0 →
      0 < liftOmega σ K z v (liftEndo σ z v)) :
    ClosedSymplectic (LiftModel n E) (LiftTarget n X) where
  compact := by haveI := M.compact; exact inferInstance
  hausdorff := by haveI := M.hausdorff; exact inferInstance
  symp :=
    { manifold := by letI := M.symp.manifold; exact inferInstance
      finite := inferInstance
      omega := liftOmega σ K
      skew := liftOmega_skew σ K
      nondegenerate := fun z v hv => by
        by_contra hne
        have hpos := hK_tame z v hne
        have h0 := hv (liftEndo σ z v)
        linarith only [hpos, h0]
      smooth := liftOmega_smooth σ K
      closed := liftOmega_closed σ K }

/-- The lifted tame almost complex structure `liftTameJ` on `liftClosedSymp`. -/
def liftTameJ (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ)
    (hK_tame : ∀ z : LiftTarget n X, ∀ v : LiftModel n E, v ≠ 0 →
      0 < liftOmega σ K z v (liftEndo σ z v)) :
    TameJ (liftClosedSymp σ K hK_tame) where
  ac := liftAC σ
  smooth := smoothOnTangent_liftEndo σ
  tame := hK_tame

/-! ### 4. Continuity of `forcingTerm`, global Gromov lift `liftMap`, and exact energy identity -/

omit [FiniteDimensional ℝ E] in
theorem continuous_forcingTerm (σ : AN.FloerHamiltonianSimplex M.symp n) (K : ℝ) :
    Continuous (forcingTerm σ K) := by
  letI := M.symp.manifold
  unfold forcingTerm
  refine continuous_const.add ?_
  rw [continuous_iff_continuousAt]
  intro z₀
  set cZ := extChartAt 𝓘(ℝ, LiftModel n E) z₀
  set cX := extChartAt 𝓘(ℝ, E) z₀.pt
  have hopenP : IsOpen (univ ×ˢ cX.target : Set (LiftModel n E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target z₀.pt)
  have hfd_cont : ContinuousAt (fderiv ℝ (chartLiftH σ z₀.pt)) (cZ z₀) :=
    (((contDiffOn_chartLiftH σ z₀.pt).contDiffAt
      (hopenP.mem_nhds ⟨trivial, mem_extChartAt_target z₀.pt⟩)).fderiv_right
      (m := ∞) (by exact_mod_cast le_rfl)).continuousAt
  have hvec_cont : ContinuousAt
      (fun z : LiftTarget n X => (Torus.exVec n + Torus.torusVel n z.torus, (0 : E))) z₀ :=
    ((continuous_const.add ((Torus.continuous_torusVel n).comp
      (continuous_fst.comp (LiftTarget.homeomorph n X).continuous))).prod_mk continuous_const).continuousAt
  have hcomp : ContinuousAt
      (fun z : LiftTarget n X =>
        fderiv ℝ (chartLiftH σ z₀.pt) (cZ z) (Torus.exVec n + Torus.torusVel n z.torus, 0)) z₀ :=
    ((continuousOn_fst (α := LiftModel n E →L[ℝ] ℝ) (β := LiftModel n E)).clm_apply
      continuousOn_snd).continuousAt univ_mem |>.comp
      ((hfd_cont.comp (continuousAt_extChartAt (I := 𝓘(ℝ, LiftModel n E)) z₀)).prod hvec_cont)
  refine hcomp.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, LiftModel n E)) z₀] with z hz
  have hq2 : (cZ z).2 ∈ cX.target := mem_extChartAt_target_snd (cZ.map_source hz)
  have hleft : cZ.symm (cZ z) = z := cZ.left_inv hz
  have h := dLiftH_chart σ z₀.pt (cZ z) hq2 (Torus.exVec n + Torus.torusVel n z.torus, 0)
  rw [show (⟨Torus.proj n (cZ z).1, cX.symm (cZ z).2⟩ : LiftTarget n X) = z from hleft, map_zero] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- On a solution of `IsRescaledFloerOn`, `rescaledFloerDensity` simplifies to `ω(∂_s u, J ∂_s u)`. -/
theorem rescaledFloerDensity_eq_omega_of_sol {σ : AN.FloerHamiltonianSimplex M.symp n}
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ} {u : ℂ → X} {U : Set ℂ}
    (hu : IsRescaledFloerOn σ ℓ t₀ r u U) {w : ℂ} (hw : w ∈ U) :
    rescaledFloerDensity σ ℓ t₀ r u w =
      M.symp.omega (u w)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))
        ((σ.almostComplex (ℓ w.re)).endo (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))) := by
  unfold rescaledFloerDensity
  dsimp only
  set vs := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)
  set J := (σ.almostComplex (ℓ w.re)).endo (u w)
  have heq := hu.2 w hw
  have hvt : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I -
      (r / (2 * Real.pi)) • AN.hamiltonianField M.symp
        (fun y => σ.hamiltonian (ℓ w.re) y (((t₀ + r * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime)) (u w) =
      J vs := by
    rw [← heq]
    abel
  rw [hvt, (σ.almostComplex (ℓ w.re)).sq (u w) vs, map_neg, M.symp.skew (u w) (J vs) vs, neg_neg]
  ring

/-- Exact energy density identity at `w ∈ U` for any smooth map `V : ℂ → LiftTarget n X` whose
derivative at `w` has torus `1`-component `(r / 2π) • (exVec + torusVel (V w).torus)` and whose
`X`-projection solves `IsRescaledFloerOn`. -/
theorem energyDensity_eq_rescaled_add_forcing {σ : AN.FloerHamiltonianSimplex M.symp n} {K : ℝ}
    (hK_tame : ∀ z : LiftTarget n X, ∀ v : LiftModel n E, v ≠ 0 →
      0 < liftOmega σ K z v (liftEndo σ z v))
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ} {U : Set ℂ}
    {V : ℂ → LiftTarget n X} (hV_sol : IsRescaledFloerOn σ ℓ t₀ r (fun w => (V w).pt) U)
    {w : ℂ} (hw : w ∈ U)
    (hV_simp : Torus.torusSimplex n (V w).torus = ℓ w.re)
    (hV_d1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) V w (1 : ℂ) =
      ((r / (2 * Real.pi)) • (Torus.exVec n + Torus.torusVel n (V w).torus),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => (V ζ).pt) w (1 : ℂ))) :
    GW.energyDensity (liftTameJ σ K hK_tame) V w =
      rescaledFloerDensity σ ℓ t₀ r (fun ζ => (V ζ).pt) w +
        (r / (2 * Real.pi)) ^ 2 * forcingTerm σ K (V w) := by
  letI := M.symp.manifold
  set a : ℝ := r / (2 * Real.pi)
  set z : LiftTarget n X := V w
  set vs : TangentSpace 𝓘(ℝ, E) z.pt := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => (V ζ).pt) w (1 : ℂ)
  unfold GW.energyDensity
  rw [hV_d1]
  change liftOmega σ K z (a • (Torus.exVec n + Torus.torusVel n z.torus), vs)
      (liftEndo σ z (a • (Torus.exVec n + Torus.torusVel n z.torus), vs)) = _
  rw [liftEndo_apply, liftOmega_apply]
  have hdx : Torus.dxL n (a • (Torus.exVec n + Torus.torusVel n z.torus)) = a := by
    rw [_root_.map_smul, map_add, Torus.dxL_exVec, Torus.dxL_torusVel, add_zero, smul_eq_mul, mul_one]
  have hdy : Torus.dyL n (a • (Torus.exVec n + Torus.torusVel n z.torus)) = 0 := by
    rw [_root_.map_smul, map_add, Torus.dyL_exVec, Torus.dyL_torusVel, add_zero, smul_eq_mul, mul_zero]
  have hJtor : Torus.torusEndo n z.torus (a • (Torus.exVec n + Torus.torusVel n z.torus)) =
      a • Torus.eyVec n := by
    rw [_root_.map_smul, Torus.torusEndo_apply_exVec_add_vel]
  have hdyJ : Torus.dyL n (a • Torus.eyVec n) = a := by
    rw [_root_.map_smul, Torus.dyL_eyVec, smul_eq_mul, mul_one]
  rw [hdx, hdy, hJtor, hdyJ, zero_smul, sub_zero, mul_zero, sub_zero]
  have htorOm : Torus.torusOmega n K (a • (Torus.exVec n + Torus.torusVel n z.torus)) (a • Torus.eyVec n) =
      a ^ 2 * K := by
    rw [_root_.map_smul, _root_.map_smul, LinearMap.smul_apply, Torus.torusOmega_exVec_add_vel_eyVec,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [htorOm]
  have hωX : M.symp.omega z.pt vs (liftJ_X σ z vs + a • liftHamField σ z) =
      rescaledFloerDensity σ ℓ t₀ r (fun ζ => (V ζ).pt) w -
        a * dLiftH σ z (0, vs) := by
    rw [map_add, _root_.map_smul, smul_eq_mul]
    have h1 : M.symp.omega z.pt vs (liftJ_X σ z vs) =
        rescaledFloerDensity σ ℓ t₀ r (fun ζ => (V ζ).pt) w := by
      rw [rescaledFloerDensity_eq_omega_of_sol hV_sol hw]
      unfold liftJ_X
      rw [hV_simp]
    have h2 : M.symp.omega z.pt vs (liftHamField σ z) =
        -dLiftH σ z (0, vs) := by
      unfold liftHamField
      rw [M.symp.skew, AN.hamiltonianField_spec]
      congr 1
      set cX := extChartAt 𝓘(ℝ, E) z.pt
      set q : LiftModel n E := extChartAt 𝓘(ℝ, LiftModel n E) z z
      have hq2 : q.2 ∈ cX.target := mem_extChartAt_target (I := 𝓘(ℝ, E)) z.pt
      have hqz : (⟨Torus.proj n q.1, cX.symm q.2⟩ : LiftTarget n X) = z :=
        (extChartAt 𝓘(ℝ, LiftModel n E) z).left_inv (mem_extChartAt_source z)
      have htor : Torus.proj n q.1 = z.torus := congrArg LiftTarget.torus hqz
      have hpt : cX.symm q.2 = z.pt := congrArg LiftTarget.pt hqz
      have hpsi_self : psi z.pt q.2 vs = vs := by
        have h := psi_coord z.pt q.2 hq2 vs
        rw [hpt, tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source z.pt)] at h
        exact h
      have hslice_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun x : X => σ.hamiltonian (Torus.torusSimplex n z.torus) x (Torus.yCoord z.torus).val) :=
        (contMDiff_liftH σ).comp (LiftTarget.contMDiff_mk_right z.torus)
      have hf1 := fderiv_chart _ hslice_smooth z.pt q.2 hq2 vs
      rw [hpt, hpsi_self] at hf1
      have hopenP : IsOpen (univ ×ˢ cX.target : Set (LiftModel n E)) :=
        isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z.pt)
      have hgd : DifferentiableAt ℝ (chartLiftH σ z.pt) q :=
        ((contDiffOn_chartLiftH σ z.pt).contDiffAt (hopenP.mem_nhds ⟨trivial, hq2⟩)).differentiableAt
          (by exact_mod_cast le_top)
      have hinr : HasFDerivAt (fun y : E => (q.1, y)) (ContinuousLinearMap.inr ℝ (TorusModel n) E) q.2 := by
        simpa using (hasFDerivAt_const q.1 q.2).prod (hasFDerivAt_id q.2)
      have hcomp_deriv :
          fderiv ℝ (chartLiftH σ z.pt) q (0, vs) =
            fderiv ℝ ((fun x : X => σ.hamiltonian (Torus.torusSimplex n z.torus) x
              (Torus.yCoord z.torus).val) ∘ cX.symm) q.2 vs := by
        have hfun : chartLiftH σ z.pt ∘ Prod.mk q.1 =
            (fun x : X => σ.hamiltonian (Torus.torusSimplex n z.torus) x
              (Torus.yCoord z.torus).val) ∘ cX.symm := by
          funext y
          simp [chartLiftH, liftH, htor, cX]
        rw [← hfun]
        have h := congrArg (fun L => L vs) (hgd.hasFDerivAt.comp q.2 hinr).fderiv
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using h.symm
      have hd := dLiftH_chart σ z.pt q hq2 (0, vs)
      rw [hqz, hpsi_self] at hd
      rw [← hf1, ← hcomp_deriv, ← hd]
    rw [h1, h2]
    ring
  have hsplit : (a • (Torus.exVec n + Torus.torusVel n z.torus), vs) =
      a • (Torus.exVec n + Torus.torusVel n z.torus, (0 : E)) + (0, vs) := by
    ext <;> simp [mul_add]
  have hdH_split : dLiftH σ z (a • (Torus.exVec n + Torus.torusVel n z.torus), vs) =
      a * dLiftH σ z (Torus.exVec n + Torus.torusVel n z.torus, 0) +
        dLiftH σ z (0, vs) := by
    rw [hsplit, map_add, _root_.map_smul, smul_eq_mul]
  rw [hωX, hdH_split]
  unfold forcingTerm
  ring

/-- Global Gromov graph lift `w ↦ (torusCurveLift n t₀ r (liftAngles ℓ) w, u w)` into `LiftTarget n X`. -/
def liftMap (n : ℕ) (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (w : ℂ) : LiftTarget n X :=
  ⟨Torus.torusCurveLift n t₀ r (liftAngles ℓ) w, u w⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace X] in
theorem liftMap_torusSimplex {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ}
    (hℓ : IsRescaledMorsePath r ℓ) (u : ℂ → X) (w : ℂ) :
    Torus.torusSimplex n (liftMap n ℓ t₀ r u w).torus = ℓ w.re := by
  unfold liftMap Torus.torusCurveLift
  dsimp only
  rw [Torus.torusSimplex_mkModel_eq, angleSimplex_liftAngles hℓ w.re]

omit [FiniteDimensional ℝ E] [TopologicalSpace X] in
theorem liftMap_yCoord (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (w : ℂ) :
    Torus.yCoord (liftMap n ℓ t₀ r u w).torus = TimeCircle.proj ((t₀ + r * w.im) / (2 * Real.pi)) := by
  change TimeCircle.proj (Torus.mkModel n _ _ _ (Torus.idxY n)) = _
  rw [Torus.mkModel_idxY]

omit [FiniteDimensional ℝ E] [TopologicalSpace X] in
theorem liftMap_xCoord (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (w : ℂ) :
    Torus.xCoord (liftMap n ℓ t₀ r u w).torus = TimeCircle.proj ((r / (2 * Real.pi)) * w.re) := by
  change TimeCircle.proj (Torus.mkModel n _ _ _ (Torus.idxX n)) = _
  rw [Torus.mkModel_idxX]

omit [FiniteDimensional ℝ E] [TopologicalSpace X] in
theorem liftMap_oddCoord (ℓ : ℝ → AN.FloerSimplex n) (t₀ r : ℝ) (u : ℂ → X) (w : ℂ) (j : Fin n) :
    (liftMap n ℓ t₀ r u w).torus.coord (Torus.idxOddAngle n j) = TimeCircle.proj 0 := by
  change TimeCircle.proj (Torus.mkModel n _ _ _ (Torus.idxOddAngle n j)) = _
  rw [Torus.mkModel_idxOddAngle]

/-- Global holomorphicity and exact energy density identity for `liftMap` on ANY open `U ⊆ ℂ`
(no restriction on `|r * w.re|`). -/
theorem liftMap_holomorphic_and_energy {σ : AN.FloerHamiltonianSimplex M.symp n} {K : ℝ}
    (hK_tame : ∀ z : LiftTarget n X, ∀ v : LiftModel n E, v ≠ 0 →
      0 < liftOmega σ K z v (liftEndo σ z v))
    {ℓ : ℝ → AN.FloerSimplex n} {t₀ r : ℝ} (hℓ : IsRescaledMorsePath r ℓ)
    {u : ℂ → X} {U : Set ℂ} (hU : IsOpen U) (hu : IsRescaledFloerOn σ ℓ t₀ r u U) :
    GW.HolomorphicOn (liftTameJ σ K hK_tame) (liftMap n ℓ t₀ r u) U ∧
    ∀ w ∈ U,
      GW.energyDensity (liftTameJ σ K hK_tame) (liftMap n ℓ t₀ r u) w =
        rescaledFloerDensity σ ℓ t₀ r u w +
          (r / (2 * Real.pi)) ^ 2 * forcingTerm σ K (liftMap n ℓ t₀ r u w) := by
  letI := M.symp.manifold
  set a : ℝ := r / (2 * Real.pi)
  have hU_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) ∞ (liftMap n ℓ t₀ r u) U :=
    LiftTarget.contMDiffOn_mk (Torus.contMDiff_torusCurveLift n t₀ r (contDiff_liftAngles hℓ)).contMDiffOn hu.1
  have hderiv : ∀ w ∈ U,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, LiftModel n E) (liftMap n ℓ t₀ r u) w
        ((Torus.torusCurveLiftDeriv n a (fun j => a * angleVel n (liftAngles ℓ w.re) j)).prod
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w)) := by
    intro w hw
    have hu_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w :=
      (hu.1.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt (by exact_mod_cast le_top)
    exact LiftTarget.hasMFDerivAt_mk
      (Torus.hasMFDerivAt_torusCurveLift n t₀ r fun j => hasDerivAt_liftAngles hℓ w.re j)
      hu_diff.hasMFDerivAt
  have htor_d1 : ∀ w : ℂ,
      Torus.torusCurveLiftDeriv n a (fun j => a * angleVel n (liftAngles ℓ w.re) j) (1 : ℂ) =
        a • (Torus.exVec n + Torus.torusVel n (liftMap n ℓ t₀ r u w).torus) := by
    intro w
    rw [Torus.torusCurveLiftDeriv_one, smul_add]
    congr 1
    have hvel : Torus.torusVel n (liftMap n ℓ t₀ r u w).torus =
        Torus.mkModel n 0 0 (angleVel n (liftAngles ℓ w.re)) := by
      unfold liftMap Torus.torusCurveLift
      dsimp only
      rw [Torus.torusVel_proj]
      have hang : Torus.angleModel n
          (Torus.mkModel n ((r / (2 * Real.pi)) * w.re) ((t₀ + r * w.im) / (2 * Real.pi)) (liftAngles ℓ w.re)) =
          liftAngles ℓ w.re :=
        funext fun k => Torus.mkModel_idxAngle n ((r / (2 * Real.pi)) * w.re)
          ((t₀ + r * w.im) / (2 * Real.pi)) (liftAngles ℓ w.re) k
      rw [hang]
    rw [hvel]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold Torus.mkModel
    split_ifs <;> ring
  refine ⟨⟨hU_smooth, fun w hw => ?_⟩, fun w hw => ?_⟩
  · rw [(hderiv w hw).mfderiv]
    change (Torus.torusCurveLiftDeriv n a _ Complex.I, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I) =
      liftEndo σ (liftMap n ℓ t₀ r u w)
        (Torus.torusCurveLiftDeriv n a _ (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ))
    rw [htor_d1 w, Torus.torusCurveLiftDeriv_I, liftEndo_apply,
      _root_.map_smul, Torus.torusEndo_apply_exVec_add_vel,
      _root_.map_smul, map_add, Torus.dxL_exVec, Torus.dxL_torusVel, add_zero, smul_eq_mul, mul_one,
      _root_.map_smul, map_add, Torus.dyL_exVec, Torus.dyL_torusVel, add_zero, smul_eq_mul, mul_zero,
      zero_smul, sub_zero]
    refine Prod.ext rfl ?_
    dsimp only
    unfold liftJ_X liftHamField
    rw [liftMap_torusSimplex hℓ u w, liftMap_yCoord ℓ t₀ r u w]
    exact (hu.2 w hw).symm
  · refine energyDensity_eq_rescaled_add_forcing hK_tame hu hw (liftMap_torusSimplex hℓ u w) ?_
    rw [(hderiv w hw).mfderiv]
    change (Torus.torusCurveLiftDeriv n a _ (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ)) = _
    rw [htor_d1 w]
    rfl

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.GromovLift
end
