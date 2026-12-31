import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.ForbidBubble
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.LocalStokes
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.ODEUniqueness

/-!
# Forbidding collapsed trivial main cylinders under `wholeGraph` closeness

Proves:
1. `fixedPoints_finite_of_nondegenerate`: for each vertex `v : Fin (n + 1)`, the fixed-point set
   of the time-one map `(σ.flow v).evolution 1` is finite (isolated fixed points on compact `X`).
2. `orbit_eq_of_loop_zero_eq`: any two orbits `γ₁, γ₂ : σ.Orbit v` with `γ₁.loop 0 = γ₂.loop 0`
   satisfy `γ₁.loop = γ₂.loop` and `γ₁.angleLoop = γ₂.angleLoop`, and `γ.loop 0` is fixed by
   `(σ.flow v).evolution 1`.
3. `exists_eta_forbidding_trivial_piece`: there is `η > 0` such that no stable trajectory `a`
   whose pushed-forward `wholeGraph` is `η`-close to `b`'s `wholeGraph` (for rigid `L'`) can have
   a main piece `i : Fin a.1.1` with no bubble branches on which `F ∘ L.point` is constant.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open scoped Classical Manifold Topology ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

section PeriodicOrbitFiniteness

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-- Every fixed point of `(σ.flow v).evolution 1` is isolated, hence the fixed-point set on the
compact manifold `X` is finite. -/
theorem fixedPoints_finite_of_nondegenerate (σ : AN.FloerHamiltonianSimplex M.symp n)
    (v : Fin (n + 1)) :
    {x : X | (σ.flow v).evolution 1 x = x}.Finite := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  letI : CompactSpace X := M.compact
  letI : T2Space X := M.hausdorff
  let φ : X → X := (σ.flow v).evolution 1
  have hφ_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := (σ.flow v).timeOne_smooth
  let Fix : Set X := {x : X | φ x = x}
  have hFix_closed : IsClosed Fix := isClosed_eq hφ_sm.continuous continuous_id
  have hFix_comp : IsCompact Fix := hFix_closed.isCompact
  -- Show each `x₀ ∈ Fix` has an open neighborhood `V ∋ x₀` with `V ∩ Fix = {x₀}`.
  have hisol : ∀ x₀ ∈ Fix, ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ ∀ x ∈ V, x ∈ Fix → x = x₀ := by
    intro x₀ hx₀
    let ψ := extChartAt 𝓘(ℝ, E) x₀
    let y₀ : E := ψ x₀
    let f : E → E := ψ ∘ φ ∘ ψ.symm
    let U : Set E := ψ.target ∩ ψ.symm ⁻¹' (φ ⁻¹' ψ.source)
    have hU_open : IsOpen U :=
      (hφ_sm.continuous.comp_continuousOn
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).continuousOn).isOpen_inter_preimage
        (isOpen_extChartAt_target x₀) (isOpen_extChartAt_source x₀)
    have hy₀_U : y₀ ∈ U := by
      refine ⟨mem_extChartAt_target x₀, ?_⟩
      change φ (ψ.symm (ψ x₀)) ∈ ψ.source
      rw [ψ.left_inv (mem_extChartAt_source x₀), hx₀]
      exact mem_extChartAt_source x₀
    have hf_cd : ContDiffAt ℝ ∞ f y₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm y₀ :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hy₀_U.1)
      have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ψ.symm y₀) := hφ_sm (ψ.symm y₀)
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (φ (ψ.symm y₀)) :=
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).contMDiffAt
          (by rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact (isOpen_extChartAt_source x₀).mem_nhds hy₀_U.2)
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp y₀ (h2.comp y₀ h1))
    have hφx₀ : φ x₀ = x₀ := hx₀
    have hf_fix : f y₀ = y₀ := by
      dsimp only [f, y₀, ψ, Function.comp_apply]
      rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀), hφx₀]
    -- Identify `fderiv ℝ f y₀` with `mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀` (since `φ x₀ = x₀`).
    have hfd_eq : fderiv ℝ f y₀ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ := by
      have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ :=
        (hφ_sm x₀).mdifferentiableAt (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      rw [hmd.mfderiv]
      have hwr : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x₀ φ = f := by
        funext y
        simp only [writtenInExtChartAt, Function.comp_apply, hφx₀, f, ψ]
      rw [hwr, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    -- Nondegeneracy gives injectivity of `L := fderiv ℝ f y₀ - id : E →L[ℝ] E`.
    let L : E →L[ℝ] E := fderiv ℝ f y₀ - ContinuousLinearMap.id ℝ E
    have hL_inj : ∀ w : E, L w = 0 → w = 0 := by
      intro w hw
      have h1 : fderiv ℝ f y₀ w = w := sub_eq_zero.mp hw
      rw [hfd_eq] at h1
      have hnd := (σ.flow v).nondegenerate x₀ hx₀ w
      have htrans : (hx₀ ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x₀ w : TangentSpace 𝓘(ℝ, E) x₀) = w := by
        have hcast : ∀ {a b : X} (hab : a = b) (z : E),
            (hab ▸ (z : TangentSpace 𝓘(ℝ, E) a) : TangentSpace 𝓘(ℝ, E) b) = z := by
          rintro a _ rfl z; rfl
        exact (hcast hx₀ _).trans h1
      exact hnd htrans
    -- Lower bound `c * ‖w‖ ≤ ‖L w‖` on finite-dimensional `E` via unit-sphere compactness.
    have hc_ex : ∃ c > 0, ∀ w : E, c * ‖w‖ ≤ ‖L w‖ := by
      by_cases hS : (Metric.sphere (0 : E) 1).Nonempty
      · have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
        obtain ⟨w_min, hw_mem, hw_min⟩ := hcomp.exists_isMinOn hS L.continuous.norm.continuousOn
        have hpos : 0 < ‖L w_min‖ := by
          rw [norm_pos_iff]
          intro h0
          have hw0 := hL_inj w_min h0
          rw [Metric.mem_sphere, dist_zero_right, hw0, norm_zero] at hw_mem
          norm_num at hw_mem
        refine ⟨‖L w_min‖, hpos, fun w => ?_⟩
        by_cases hw : w = 0
        · simp [hw]
        · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
          have hu : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : E) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
          have hle : ‖L w_min‖ ≤ ‖L (‖w‖⁻¹ • w)‖ := isMinOn_iff.mp hw_min _ hu
          rw [map_smul, norm_smul, norm_inv, norm_norm] at hle
          calc ‖L w_min‖ * ‖w‖ ≤ (‖w‖⁻¹ * ‖L w‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right hle hn.le
            _ = ‖L w‖ := by field_simp [hn.ne']
      · rw [Set.not_nonempty_iff_eq_empty] at hS
        refine ⟨1, zero_lt_one, fun w => ?_⟩
        by_cases hw : w = 0
        · simp [hw]
        · exfalso
          have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
          have hu : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : E) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
          rw [hS] at hu; exact hu
    obtain ⟨c, hc_pos, hc_le⟩ := hc_ex
    -- Differentiability of `f` at `y₀` gives a ball where `‖f y - y₀ - df(y - y₀)‖ ≤ (c/2)‖y - y₀‖`.
    have hfd_at : HasFDerivAt f (fderiv ℝ f y₀) y₀ := (hf_cd.differentiableAt (by simp)).hasFDerivAt
    have hiso := hfd_at.isLittleO
    rw [Asymptotics.isLittleO_iff] at hiso
    have hev := hiso (half_pos hc_pos)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀_U
    let r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    let V : Set X := ψ.source ∩ ψ ⁻¹' Metric.ball y₀ r
    have hV_open : IsOpen V :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, E)) x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) Metric.isOpen_ball
    have hx₀_V : x₀ ∈ V := ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr_pos⟩
    refine ⟨V, hV_open, hx₀_V, fun x hxV hxFix => ?_⟩
    have hy_ball : ψ x ∈ Metric.ball y₀ r := hxV.2
    have hy_r1 : dist (ψ x) y₀ < r₁ := lt_of_lt_of_le (Metric.mem_ball.mp hy_ball) (min_le_left _ _)
    have hfy : f (ψ x) = ψ x := by
      dsimp only [f, ψ, Function.comp_apply]
      rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hxV.1, show φ x = x from hxFix]
    have hrem := hr₁ hy_r1
    rw [hfy, hf_fix] at hrem
    have hL_eq : L (ψ x - y₀) = -(ψ x - y₀ - fderiv ℝ f y₀ (ψ x - y₀)) := by
      dsimp only [L]; simp [ContinuousLinearMap.sub_apply]
    have hL_le : ‖L (ψ x - y₀)‖ ≤ (c / 2) * ‖ψ x - y₀‖ := by
      rw [hL_eq, norm_neg]; exact hrem
    have hc_bound := hc_le (ψ x - y₀)
    have hnorm0 : ‖ψ x - y₀‖ = 0 := by
      have hnn : 0 ≤ ‖ψ x - y₀‖ := norm_nonneg _
      nlinarith only [hc_pos, hc_bound, hL_le, hnn]
    have hy_eq : ψ x = y₀ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    exact ψ.injOn hxV.1 (mem_extChartAt_source x₀) hy_eq
  choose V hV_open hxV hV_isol using fun x : Fix => hisol x.1 x.2
  obtain ⟨t, ht_cov⟩ := hFix_comp.elim_finite_subcover V hV_open
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  have hsub : Fix ⊆ (t.image Subtype.val : Set X) := by
    intro x hx
    have hcov := ht_cov hx
    rw [Set.mem_iUnion₂] at hcov
    obtain ⟨x₀, hx₀_t, hxV₀⟩ := hcov
    have heq := hV_isol x₀ x hxV₀ hx
    rw [Finset.coe_image]
    exact ⟨x₀, hx₀_t, heq.symm⟩
  exact (t.image Subtype.val).finite_toSet.subset hsub

/-- Any capped periodic orbit `γ : σ.Orbit v` coincides on `[0, 1]` with the vertex flow
`(σ.flow v).evolution t (γ.loop 0)`. In particular, `γ.loop 0` is a fixed point of
`(σ.flow v).evolution 1`, and `γ.loop` is uniquely determined by `γ.loop 0`. -/
theorem orbit_eq_evolution (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (γ : σ.Orbit v) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ.loop (t : AN.FloerTime) = (σ.flow v).evolution t (γ.loop 0)) ∧
    (σ.flow v).evolution 1 (γ.loop 0) = γ.loop 0 := by
  have hsol : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ.loop (t : AN.FloerTime) = (σ.flow v).evolution t (γ.loop 0) :=
    floerSolution_eq_on_Icc M (vertexHamiltonian σ v) zero_le_one
      (fun t _ => γ.ode t)
      (fun t ht => (σ.flow v).solves (γ.loop 0) t ht)
      (by simp [(σ.flow v).initial])
  refine ⟨hsol, ?_⟩
  have h1 := hsol 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hper : ((1 : ℝ) : AN.FloerTime) = (0 : AN.FloerTime) :=
    QuotientAddGroup.eq.mpr (by simp)
  rw [hper] at h1
  exact h1.symm

/-- Two periodic orbits at the same vertex `v` with the same value at `t = 0` have identical loops
and identical `angleLoop`s. -/
theorem orbit_angleLoop_eq_of_zero_eq (σ : AN.FloerHamiltonianSimplex M.symp n) (v : Fin (n + 1))
    (γ₁ γ₂ : σ.Orbit v) (h0 : γ₁.loop 0 = γ₂.loop 0) :
    γ₁.angleLoop = γ₂.angleLoop := by
  have hloop : γ₁.loop = γ₂.loop := by
    funext τ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective τ
    have hfr : ((Int.fract t : ℝ) : AN.FloerTime) = (t : AN.FloerTime) := by
      rw [eq_comm, QuotientAddGroup.eq]
      change -(t : ℝ) + Int.fract t ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨-⌊t⌋, ?_⟩
      change (-⌊t⌋ : ℤ) • (1 : ℝ) = -(t : ℝ) + (t - (⌊t⌋ : ℝ))
      rw [zsmul_eq_mul, mul_one, Int.cast_neg]
      ring
    rw [← hfr]
    have hmem : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [(orbit_eq_evolution σ v γ₁).1 _ hmem, (orbit_eq_evolution σ v γ₂).1 _ hmem, h0]
  funext θ
  simp [AN.FloerCappedOrbit.angleLoop, hloop]

end PeriodicOrbitFiniteness

section ForbidCollapsedCylinders

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Private type synonym for `GraphSpace X n` carrying `D.metric` without conflicting with
the product `TopologicalSpace` instance. -/
private def GraphSpaceC (X : Type) [TopologicalSpace X] (n : ℕ) : Type := GraphSpace X n

/-- Homeomorphism between `GraphSpaceC X n` (with `D.metric`) and `GraphSpace X n` (product topology). -/
private def graphSpaceCHomeo {X : Type} [TopologicalSpace X] {n : ℕ}
    (D : GraphMetric (GraphSpace X n)) :
    @Homeomorph (GraphSpaceC X n) (GraphSpace X n)
      (D.metric : MetricSpace (GraphSpace X n)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance :=
  letI : MetricSpace (GraphSpaceC X n) := (D.metric : MetricSpace (GraphSpace X n))
  { toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      rw [continuous_def]
      intro s hs
      change @IsOpen (GraphSpace X n) D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s
      rw [D.compatible]
      exact hs
    continuous_invFun := by
      rw [continuous_def]
      intro s hs
      change @IsOpen (GraphSpace X n) inferInstance s
      rw [← D.compatible]
      exact hs }

/-- There exists `η > 0` such that no stable trajectory `a` whose pushed-forward `wholeGraph` is
`η`-close to `b`'s `wholeGraph` (for a rigid `L'`) can have a main piece `i : Fin a.1.1` with no
bubble branches on which `F ∘ L.point` is constant. -/
theorem exists_eta_forbidding_trivial_piece
    (D : GraphMetric (GraphSpace X n)) (hCF : GW.ContinuousFibres D.curves)
    (b : StableTrajectory σ γm γp) {r r' : ℕ}
    (L' : FloerAuxMarks b.1.2.tree r') (hRig : L'.Rigid)
    (F : DM.PointedClasses 0 ((2 + r) + r') → DM.PointedClasses 0 (2 + r')) :
    ∃ η > 0, ∀ (a : StableTrajectory σ γm γp)
      (L : FloerAuxMarks a.1.2.tree (r + r')),
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r')
        ((Prod.map id (fun q => F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) q))) ''
          (a.1.2.toData.wholeGraph D L))
        (b.1.2.toData.wholeGraph D L') η →
      ∀ (i : Fin a.1.1),
        (∀ c : a.1.2.tree.Branch, a.1.2.tree.pieceOf c = i → c = a.1.2.tree.main i) →
        (∀ z₁ z₂ : AN.RiemannSphere,
          F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) (L.point (a.1.2.tree.main i, z₁))) =
            F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) (L.point (a.1.2.tree.main i, z₂)))) →
        False := by
  classical
  letI : CompactSpace X := M.compact
  letI : T2Space X := M.hausdorff
  letI : MetricSpace (DM.PointedClasses 0 (2 + r')) := D.curves.points 0 (2 + r')
  letI : MetricSpace (GraphSpaceC X n) := (D.metric : MetricSpace (GraphSpace X n))
  let toProd : GraphSpaceC X n ≃ₜ GraphSpace X n := graphSpaceCHomeo D
  haveI : CompactSpace AN.AngleCircle := angleCircleHomeoCircle.symm.compactSpace
  haveI : CompactSpace (AN.FloerSimplex n) := by
    rw [← isCompact_iff_compactSpace]
    have h1 : AN.floerSimplex n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      fun x hx i _ => hx.2 i
    have hclosed : IsClosed (AN.floerSimplex n) := by
      have hmono : IsClosed {x : Fin n → ℝ | Monotone x} := by
        have heq : {x : Fin n → ℝ | Monotone x} =
            ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j} := by
          ext x; simp [Monotone]
        rw [heq]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply i) (continuous_apply j)
      have hbd : IsClosed {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := by
        have heq : {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} =
            ⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j} ∩ {x : Fin n → ℝ | x j ≤ 1} := by
          ext x; simp
        rw [heq]
        exact isClosed_iInter fun j =>
          (isClosed_le continuous_const (continuous_apply j)).inter
            (isClosed_le (continuous_apply j) continuous_const)
      exact hmono.inter hbd
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed h1
  haveI : CompactSpace (GraphSpaceC X n) := toProd.symm.compactSpace
  let t₀ : AN.AngleCircle := AN.unitCircleToAngle (0 : AN.FloerTime)
  -- Step 1: Positive separation `ρ_vert > 0` between distinct simplex vertices in `GraphSpaceC X n`.
  have hρ_vert_ex : ∃ ρ_v > 0, ∀ (v₁ v₂ : Fin (n + 1)), v₁ ≠ v₂ →
      ∀ (g₁ g₂ : GraphSpaceC X n),
        (toProd g₁).2.2 = AN.FloerSimplex.vertex v₁ →
        (toProd g₂).2.2 = AN.FloerSimplex.vertex v₂ →
        ρ_v ≤ dist g₁ g₂ := by
    have hpair : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ r > 0,
        p.1 ≠ p.2 → ∀ (g₁ g₂ : GraphSpaceC X n),
          (toProd g₁).2.2 = AN.FloerSimplex.vertex p.1 →
          (toProd g₂).2.2 = AN.FloerSimplex.vertex p.2 →
          r ≤ dist g₁ g₂ := by
      intro ⟨v₁, v₂⟩
      by_cases hne : v₁ = v₂
      · exact ⟨1, zero_lt_one, fun h => absurd hne h⟩
      · let S₁ : Set (GraphSpaceC X n) := {g | (toProd g).2.2 = AN.FloerSimplex.vertex v₁}
        let S₂ : Set (GraphSpaceC X n) := {g | (toProd g).2.2 = AN.FloerSimplex.vertex v₂}
        have hproj_s : Continuous (fun g : GraphSpaceC X n => ((toProd g).2.2 : Fin n → ℝ)) :=
          continuous_subtype_val.comp ((continuous_snd.comp continuous_snd).comp toProd.continuous)
        haveI : T2Space ℝ := ⟨fun {a b} hab => by
          have hpos : 0 < dist a b := dist_pos.mpr hab
          refine ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2),
            Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
            Metric.mem_ball_self (half_pos hpos), Set.disjoint_left.mpr fun z hza hzb => ?_⟩
          rw [Metric.mem_ball, dist_comm] at hza
          rw [Metric.mem_ball] at hzb
          have hsum := add_lt_add hza hzb
          rw [add_halves] at hsum
          exact not_lt.mpr (dist_triangle a z b) hsum⟩
        haveI : T2Space (Fin n → ℝ) := Pi.t2Space
        have hS₁ : IsCompact S₁ := by
          have heq : S₁ = {g | ((toProd g).2.2 : Fin n → ℝ) = (AN.FloerSimplex.vertex v₁ : Fin n → ℝ)} := by
            ext g; exact Subtype.ext_iff
          rw [heq]; exact (isClosed_eq hproj_s continuous_const).isCompact
        have hS₂ : IsCompact S₂ := by
          have heq : S₂ = {g | ((toProd g).2.2 : Fin n → ℝ) = (AN.FloerSimplex.vertex v₂ : Fin n → ℝ)} := by
            ext g; exact Subtype.ext_iff
          rw [heq]; exact (isClosed_eq hproj_s continuous_const).isCompact
        by_cases hne12 : (S₁ ×ˢ S₂).Nonempty
        · obtain ⟨p_min, hp_mem, hp_min⟩ :=
            (hS₁.prod hS₂).exists_isMinOn hne12 (continuous_fst.dist continuous_snd).continuousOn
          have hpos : 0 < dist p_min.1 p_min.2 := by
            rw [dist_pos]
            intro heq
            have hv : AN.FloerSimplex.vertex v₁ = AN.FloerSimplex.vertex v₂ := by
              rw [← hp_mem.1, heq, hp_mem.2]
            exact hne (floerSimplex_vertex_injective hv)
          exact ⟨dist p_min.1 p_min.2, hpos, fun _ g₁ g₂ h1 h2 =>
            isMinOn_iff.mp hp_min (g₁, g₂) ⟨h1, h2⟩⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne12
          refine ⟨1, zero_lt_one, fun _ g₁ g₂ h1 h2 => ?_⟩
          have hm : (g₁, g₂) ∈ S₁ ×ˢ S₂ := ⟨h1, h2⟩
          rw [hne12] at hm; exact hm.elim
    choose rv hrv_pos hrv_le using hpair
    let S_all := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
    have hS_ne : S_all.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    refine ⟨S_all.inf' hS_ne rv, (Finset.lt_inf'_iff hS_ne).mpr (fun p _ => hrv_pos p),
      fun v₁ v₂ hne g₁ g₂ h1 h2 => ?_⟩
    exact (Finset.inf'_le rv (Finset.mem_univ (v₁, v₂))).trans (hrv_le (v₁, v₂) hne g₁ g₂ h1 h2)
  obtain ⟨ρ_v, hρ_v_pos, hρ_v⟩ := hρ_vert_ex
  -- Step 2: Finite set of all periodic orbit basepoints `(v, x)` across all `v : Fin (n + 1)`,
  -- positive separation `ρ_orb > 0`, and open Stokes tubes `W_tube(v, x)` with uniform radius `ρ_tube > 0`.
  let OrbSet : Set (Fin (n + 1) × X) :=
    {p | (σ.flow p.1).evolution 1 p.2 = p.2 ∧ ∃ γ : σ.Orbit p.1, γ.loop 0 = p.2}
  have hOrb_fin : OrbSet.Finite := by
    have hsub : OrbSet ⊆ ⋃ v : Fin (n + 1), ({v} ×ˢ {x : X | (σ.flow v).evolution 1 x = x}) := by
      intro p hp
      rw [Set.mem_iUnion]
      exact ⟨p.1, Set.mem_prod.mpr ⟨Set.mem_singleton p.1, hp.1⟩⟩
    exact (Set.finite_iUnion fun v => (Set.finite_singleton v).prod
      (fixedPoints_finite_of_nondegenerate σ v)).subset hsub
  haveI : Fintype OrbSet := hOrb_fin.fintype
  -- Positive separation between distinct points in `OrbSet` at the same vertex.
  have hρ_orb_ex : ∃ ρ_o > 0, ∀ (p₁ p₂ : OrbSet), p₁.1.1 = p₂.1.1 → p₁.1.2 ≠ p₂.1.2 →
      ρ_o ≤ dist (toProd.symm (p₁.1.2, t₀, AN.FloerSimplex.vertex p₁.1.1))
                 (toProd.symm (p₂.1.2, t₀, AN.FloerSimplex.vertex p₂.1.1)) := by
    let pairs : Finset (OrbSet × OrbSet) := Finset.univ.filter fun q => q.1.1.1 = q.2.1.1 ∧ q.1.1.2 ≠ q.2.1.2
    by_cases hne : pairs.Nonempty
    · let df : OrbSet × OrbSet → ℝ := fun q =>
        dist (toProd.symm (q.1.1.2, t₀, AN.FloerSimplex.vertex q.1.1.1))
             (toProd.symm (q.2.1.2, t₀, AN.FloerSimplex.vertex q.2.1.1))
      refine ⟨pairs.inf' hne df, (Finset.lt_inf'_iff hne).mpr fun q hq => ?_, fun p₁ p₂ hv hx => ?_⟩
      · have hq' := (Finset.mem_filter.mp hq).2
        rw [dist_pos]
        intro heq
        exact hq'.2 (congrArg (fun g : GraphSpaceC X n => (toProd g).1) heq)
      · exact Finset.inf'_le df (b := (p₁, p₂)) (Finset.mem_filter.mpr ⟨Finset.mem_univ (p₁, p₂), hv, hx⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun p₁ p₂ hv hx => ?_⟩
      have hm : (p₁, p₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hx⟩
      rw [hne] at hm; exact (Finset.not_mem_empty _ hm).elim
  obtain ⟨ρ_o, hρ_o_pos, hρ_o⟩ := hρ_orb_ex
  -- For each `p : OrbSet`, pick a witness orbit `γ_p`, get its Stokes tube `W_p`, and a positive radius `r_p`.
  choose γ_p hγ_p using fun p : OrbSet => p.2.2
  have htube : ∀ p : OrbSet, ∃ (W_p : Set (X × AN.AngleCircle)) (r_p : ℝ),
      0 < r_p ∧
      (∀ (t : AN.AngleCircle) (g : GraphSpaceC X n),
        dist g (toProd.symm ((γ_p p).angleLoop t, t, AN.FloerSimplex.vertex p.1.1)) < r_p →
        ((toProd g).1, (toProd g).2.1) ∈ W_p) ∧
      ∀ {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k),
        a.line.vertex i.castSucc = p.1.1 →
        a.line.vertex i.succ = p.1.1 →
        AN.TendstoLoopUniformly (a.tree.mainCylinderMap a.building.map i) (γ_p p).angleLoop atBot →
        AN.TendstoLoopUniformly (a.tree.mainCylinderMap a.building.map i) (γ_p p).angleLoop atTop →
        (∀ (t : AN.AngleCircle) (s : ℝ), (a.tree.mainCylinderMap a.building.map i (t, s), t) ∈ W_p) →
        ∀ (t : AN.AngleCircle) (s₁ s₂ : ℝ),
          a.tree.mainCylinderMap a.building.map i (t, s₁) =
            a.tree.mainCylinderMap a.building.map i (t, s₂) := by
    intro p
    obtain ⟨W_p, hW_open, hW_mem, hW_const⟩ :=
      autonomous_floer_const_of_small_tube σ (γm := γm) (γp := γp) p.1.1 (γ_p p).angleLoop
        (continuous_orbit_angleLoop (γ_p p))
    let OpenG : Set (GraphSpaceC X n) := {g | ((toProd g).1, (toProd g).2.1) ∈ W_p}
    have hOpenG : IsOpen OpenG :=
      hW_open.preimage ((continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).comp toProd.continuous)
    let loopG : AN.AngleCircle → GraphSpaceC X n := fun t =>
      toProd.symm ((γ_p p).angleLoop t, t, AN.FloerSimplex.vertex p.1.1)
    have hloop_cont : Continuous loopG :=
      toProd.symm.continuous.comp
        ((continuous_orbit_angleLoop (γ_p p)).prod_mk (continuous_id.prod_mk continuous_const))
    have hloop_comp : IsCompact (Set.range loopG) := by
      rw [← Set.image_univ]; exact isCompact_univ.image hloop_cont
    have hsub : Set.range loopG ⊆ OpenG := by
      rintro _ ⟨t, rfl⟩
      exact hW_mem t
    -- Uniform radius `r_p > 0` around compact `Set.range loopG ⊆ OpenG` via Lebesgue number / distance to `OpenGᶜ`.
    have hrp_ex : ∃ r_p > 0, ∀ g ∈ Set.range loopG, Metric.ball g r_p ⊆ OpenG := by
      have hcov : Set.range loopG ⊆ ⋃ _ : Unit, OpenG := fun g hg => Set.mem_iUnion.mpr ⟨(), hsub hg⟩
      obtain ⟨r_p, hrp_pos, hrp⟩ :=
        lebesgue_number_lemma_of_metric hloop_comp (fun _ : Unit => hOpenG) hcov
      exact ⟨r_p, hrp_pos, fun g hg => let ⟨_, h⟩ := hrp g hg; h⟩
    obtain ⟨r_p, hrp_pos, hrp⟩ := hrp_ex
    exact ⟨W_p, r_p, hrp_pos, fun t g hd => hrp (loopG t) ⟨t, rfl⟩ hd, hW_const⟩
  choose W_p r_p hr_p_pos hr_p_ball hW_p_const using htube
  -- Combine all positive radii into a single `ρ > 0`.
  have hρ_tube_ex : ∃ ρ_t > 0, ∀ p : OrbSet, ρ_t ≤ r_p p := by
    by_cases hne : (Finset.univ : Finset OrbSet).Nonempty
    · exact ⟨Finset.univ.inf' hne r_p, (Finset.lt_inf'_iff hne).mpr fun p _ => hr_p_pos p,
        fun p => Finset.inf'_le r_p (Finset.mem_univ p)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun p => (Finset.not_mem_empty p (hne ▸ Finset.mem_univ p)).elim⟩
  obtain ⟨ρ_t, hρ_t_pos, hρ_t⟩ := hρ_tube_ex
  let ρ : ℝ := min (min ρ_v ρ_o) ρ_t
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ_v_pos hρ_o_pos) hρ_t_pos
  -- Step 3: Compactness of `K := b.1.2.toData.wholeGraph D L'` + `explicitWholeGraph_fiber_unique`
  -- gives `δ₀ > 0` such that `dC t₁ t₂ + dist q₁ q₂ < δ₀ → dist g₁ g₂ < ρ / 2` on `K × K`.
  let K : Set (GraphSpaceC X n × DM.PointedClasses 0 (2 + r')) := b.1.2.toData.wholeGraph D L'
  have hK_eq : K = explicitWholeGraph b.1.2.toData L' :=
    wholeGraph_eq_union D hCF b.1.2.toData L'
  have hK_closed : IsClosed K := isClosed_closure
  have hK_comp : IsCompact K := by
    have hcont_pt : Continuous (fun q : b.1.2.tree.Preimage => L'.point q) :=
      (hCF 0 (2 + r') L'.markedCurve).comp (L'.presentation.curve.symm.continuous.comp continuous_quot_mk)
    have hcomp_im : IsCompact (Set.range fun q : b.1.2.tree.Preimage => L'.point q) := by
      rw [← Set.image_univ]; exact isCompact_univ.image hcont_pt
    have hsub : K ⊆ Set.univ ×ˢ Set.range (fun q : b.1.2.tree.Preimage => L'.point q) := by
      rw [hK_eq]
      rintro z (⟨q, _, rfl⟩ | hz)
      · exact ⟨trivial, q, rfl⟩
      · rw [Set.mem_iUnion] at hz
        rcases hz with ⟨j, t, rfl⟩
        obtain ⟨q, hq⟩ := Quotient.exists_rep (b.1.2.tree.markPoint j)
        exact ⟨trivial, q, by
          change auxPointCurve L' (b.1.2.tree.curveMk q) = auxPointCurve L' (b.1.2.tree.markPoint j)
          exact congrArg (auxPointCurve L') hq⟩
    exact (isCompact_univ.prod hcomp_im).of_isClosed_subset hK_closed hsub
  let dC : AN.AngleCircle → AN.AngleCircle → ℝ := fun t₁ t₂ =>
    dist (angleCircleHomeoCircle t₁) (angleCircleHomeoCircle t₂)
  have hdC_cont : Continuous (fun p : AN.AngleCircle × AN.AngleCircle => dC p.1 p.2) :=
    (angleCircleHomeoCircle.continuous.comp continuous_fst).dist
      (angleCircleHomeoCircle.continuous.comp continuous_snd)
  have hdC_eq_zero : ∀ t₁ t₂, dC t₁ t₂ = 0 ↔ t₁ = t₂ := fun t₁ t₂ => by
    simp [dC, dist_eq_zero, angleCircleHomeoCircle.injective.eq_iff]
  have hdC_tri : ∀ t₁ t₂ t₃, dC t₁ t₃ ≤ dC t₁ t₂ + dC t₂ t₃ := fun t₁ t₂ t₃ =>
    dist_triangle _ _ _
  let Bad : Set ((GraphSpaceC X n × DM.PointedClasses 0 (2 + r')) ×
      (GraphSpaceC X n × DM.PointedClasses 0 (2 + r'))) :=
    (K ×ˢ K) ∩ {p | ρ / 2 ≤ dist p.1.1 p.2.1}
  have hBad_comp : IsCompact Bad :=
    (hK_comp.prod hK_comp).of_isClosed_subset
      ((hK_closed.prod hK_closed).inter
        (isClosed_le continuous_const ((continuous_fst.comp continuous_fst).dist
          (continuous_fst.comp continuous_snd))))
      inter_subset_left
  let sep : ((GraphSpaceC X n × DM.PointedClasses 0 (2 + r')) ×
      (GraphSpaceC X n × DM.PointedClasses 0 (2 + r'))) → ℝ :=
    fun p => dC (toProd p.1.1).2.1 (toProd p.2.1).2.1 + dist p.1.2 p.2.2
  have hsep_cont : Continuous sep := by
    have hproj_t : Continuous (fun g : GraphSpaceC X n => (toProd g).2.1) :=
      (continuous_fst.comp continuous_snd).comp toProd.continuous
    exact (hdC_cont.comp ((hproj_t.comp (continuous_fst.comp continuous_fst)).prod_mk
      (hproj_t.comp (continuous_fst.comp continuous_snd)))).add
      ((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd))
  have hδ₀_ex : ∃ δ₀ > 0, ∀ z₁ ∈ K, ∀ z₂ ∈ K,
      dC (toProd z₁.1).2.1 (toProd z₂.1).2.1 + dist z₁.2 z₂.2 < δ₀ → dist z₁.1 z₂.1 < ρ / 2 := by
    by_cases hBad_ne : Bad.Nonempty
    · obtain ⟨p_min, hp_min_mem, hp_min⟩ := hBad_comp.exists_isMinOn hBad_ne hsep_cont.continuousOn
      have hpos : 0 < sep p_min := by
        have hnn : 0 ≤ sep p_min := add_nonneg dist_nonneg dist_nonneg
        refine lt_of_le_of_ne hnn (fun h0 => ?_)
        have h1 : dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 = 0 := by
          have h0' : dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 + dist p_min.1.2 p_min.2.2 = 0 := h0.symm
          have ha : 0 ≤ dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 := dist_nonneg
          have hb : 0 ≤ dist p_min.1.2 p_min.2.2 := dist_nonneg
          linarith only [h0', ha, hb]
        have h2 : dist p_min.1.2 p_min.2.2 = 0 := by
          have h0' : dC (toProd p_min.1.1).2.1 (toProd p_min.2.1).2.1 + dist p_min.1.2 p_min.2.2 = 0 := h0.symm
          linarith only [h0', h1]
        have heq := explicitWholeGraph_fiber_unique b.1.2 L' hRig
          (hK_eq ▸ hp_min_mem.1.1) (hK_eq ▸ hp_min_mem.1.2)
          ((hdC_eq_zero _ _).mp h1) (dist_eq_zero.mp h2)
        have hd0 : dist p_min.1.1 p_min.2.1 = 0 := by
          change dist p_min.1.1 p_min.2.1 = 0
          rw [show p_min.1.1 = p_min.2.1 from congrArg Prod.fst heq, dist_self]
        have hge : ρ / 2 ≤ dist p_min.1.1 p_min.2.1 := hp_min_mem.2
        linarith only [hd0, hge, hρ_pos]
      refine ⟨sep p_min, hpos, fun z₁ hz₁ z₂ hz₂ hlt => ?_⟩
      by_contra hge
      push_neg at hge
      have hmem : (z₁, z₂) ∈ Bad := ⟨⟨hz₁, hz₂⟩, hge⟩
      have hle : sep p_min ≤ sep (z₁, z₂) := isMinOn_iff.mp hp_min (z₁, z₂) hmem
      exact not_le_of_gt hlt hle
    · rw [Set.not_nonempty_iff_eq_empty] at hBad_ne
      refine ⟨1, zero_lt_one, fun z₁ hz₁ z₂ hz₂ _ => ?_⟩
      by_contra hge
      push_neg at hge
      have hmem : (z₁, z₂) ∈ Bad := ⟨⟨hz₁, hz₂⟩, hge⟩
      rw [hBad_ne] at hmem; exact hmem
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hδ₀_ex
  -- Step 4: Uniform continuity of `g ↦ angleCircleHomeoCircle (toProd g).2.1` on compact `GraphSpaceC X n`.
  have hproj_t_cont : Continuous (fun g : GraphSpaceC X n => angleCircleHomeoCircle (toProd g).2.1) :=
    angleCircleHomeoCircle.continuous.comp ((continuous_fst.comp continuous_snd).comp toProd.continuous)
  have huc : UniformContinuous (fun g : GraphSpaceC X n => angleCircleHomeoCircle (toProd g).2.1) :=
    CompactSpace.uniformContinuous_of_continuous hproj_t_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := huc (δ₀ / 4) (by positivity)
  let η : ℝ := min (min (ρ / 4) (δ₀ / 4)) η₁
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) hη₁_pos
  refine ⟨η, hη_pos, fun a L hclose i hnobub hF_const => ?_⟩
  let F' : DM.PointedClasses 0 (2 + (r + r')) → DM.PointedClasses 0 (2 + r') :=
    fun q => F (cast (congrArg (DM.PointedClasses 0) (Nat.add_assoc 2 r r').symm) q)
  let q₀ : DM.PointedClasses 0 (2 + r') := F' (L.point (a.1.2.tree.main i, OnePoint.infty))
  -- Key closeness lemma: any two points `(g₁, q₀), (g₂, q₀)` in the pushed-forward `wholeGraph`
  -- with the same `AN.AngleCircle` coordinate satisfy `dist g₁ g₂ < ρ`!
  have hclose_pair : ∀ (g₁ g₂ : GraphSpaceC X n),
      (toProd g₁, q₀) ∈ (Prod.map id F') '' (a.1.2.toData.wholeGraph D L) →
      (toProd g₂, q₀) ∈ (Prod.map id F') '' (a.1.2.toData.wholeGraph D L) →
      (toProd g₁).2.1 = (toProd g₂).2.1 →
      dist g₁ g₂ < ρ := by
    intro g₁ g₂ hg₁ hg₂ ht_eq
    obtain ⟨k₁, hk₁_mem, hk₁_dist⟩ := hclose.1 _ hg₁
    obtain ⟨k₂, hk₂_mem, hk₂_dist⟩ := hclose.1 _ hg₂
    have hd₁ : dist g₁ (toProd.symm k₁.1) < η := lt_of_le_of_lt (le_max_left _ _) hk₁_dist
    have hq₁ : dist q₀ k₁.2 < η := lt_of_le_of_lt (le_max_right _ _) hk₁_dist
    have hd₂ : dist g₂ (toProd.symm k₂.1) < η := lt_of_le_of_lt (le_max_left _ _) hk₂_dist
    have hq₂ : dist q₀ k₂.2 < η := lt_of_le_of_lt (le_max_right _ _) hk₂_dist
    have hη_le_η₁ : η ≤ η₁ := min_le_right _ _
    have hη_le_δ : η ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hη_le_ρ : η ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hdC₁ : dC (toProd k₁.1).2.1 (toProd g₁).2.1 < δ₀ / 4 :=
      hη₁ (by rw [dist_comm]; exact lt_of_lt_of_le hd₁ hη_le_η₁)
    have hdC₂ : dC (toProd g₂).2.1 (toProd k₂.1).2.1 < δ₀ / 4 :=
      hη₁ (lt_of_lt_of_le hd₂ hη_le_η₁)
    have hdC_kk : dC (toProd k₁.1).2.1 (toProd k₂.1).2.1 < δ₀ / 2 := by
      have htri := hdC_tri (toProd k₁.1).2.1 (toProd g₁).2.1 (toProd k₂.1).2.1
      rw [ht_eq] at htri hdC₁
      linarith only [htri, hdC₁, hdC₂]
    have hq_kk : dist k₁.2 k₂.2 < δ₀ / 2 := by
      have htri := dist_triangle_left k₁.2 k₂.2 q₀
      linarith only [htri, hq₁, hq₂, hη_le_δ]
    have hkk_D : dist (toProd.symm k₁.1) (toProd.symm k₂.1) < ρ / 2 :=
      hδ₀ k₁ hk₁_mem k₂ hk₂_mem (by linarith only [hdC_kk, hq_kk])
    have htri1 := dist_triangle g₁ (toProd.symm k₁.1) g₂
    have htri2 := dist_triangle (toProd.symm k₁.1) (toProd.symm k₂.1) g₂
    rw [dist_comm (toProd.symm k₂.1) g₂] at htri2
    linarith only [htri1, htri2, hd₁, hd₂, hkk_D, hη_le_ρ, hρ_pos]
  -- Membership of the two endpoint orbits and all interior points of `main i` at fiber `q₀`.
  have hF_neg : F' (auxPointCurve L (a.1.2.tree.markPoint i.castSucc)) = q₀ := by
    rw [← curveMk_negPoint_eq_markPoint a.1.2.tree i]
    exact hF_const (a.1.2.tree.negEnd i) OnePoint.infty
  have hF_pos : F' (auxPointCurve L (a.1.2.tree.markPoint i.succ)) = q₀ := by
    rw [← curveMk_posPoint_eq_markPoint a.1.2.tree i]
    exact hF_const (a.1.2.tree.posEnd i) OnePoint.infty
  have hmem_neg : ∀ t : AN.AngleCircle,
      (((a.1.2.building.orbit i.castSucc).angleLoop t, t,
        AN.FloerSimplex.vertex (a.1.2.line.vertex i.castSucc)), q₀) ∈
        (Prod.map id F') '' (a.1.2.toData.wholeGraph D L) := by
    intro t
    refine ⟨(_, auxPointCurve L (a.1.2.tree.markPoint i.castSucc)), ?_, Prod.ext rfl hF_neg⟩
    rw [wholeGraph_eq_union D hCF a.1.2.toData L]
    right
    exact Set.mem_iUnion.mpr ⟨i.castSucc, t, rfl⟩
  have hmem_pos : ∀ t : AN.AngleCircle,
      (((a.1.2.building.orbit i.succ).angleLoop t, t,
        AN.FloerSimplex.vertex (a.1.2.line.vertex i.succ)), q₀) ∈
        (Prod.map id F') '' (a.1.2.toData.wholeGraph D L) := by
    intro t
    refine ⟨(_, auxPointCurve L (a.1.2.tree.markPoint i.succ)), ?_, Prod.ext rfl hF_pos⟩
    rw [wholeGraph_eq_union D hCF a.1.2.toData L]
    right
    exact Set.mem_iUnion.mpr ⟨i.succ, t, rfl⟩
  have hmem_int : ∀ (t : AN.AngleCircle) (s : ℝ),
      ((a.1.2.tree.mainCylinderMap a.1.2.building.map i (t, s), t, a.1.2.line.line i s), q₀) ∈
        (Prod.map id F') '' (a.1.2.toData.wholeGraph D L) := by
    intro t s
    let z_sub := (a.1.2.tree.mainEquiv i).symm (t, s)
    let q : a.1.2.tree.Preimage := (a.1.2.tree.main i, z_sub.1)
    have hqp : trajPunctured a.1.2.toData q := by
      unfold trajPunctured AN.cylinderDomain
      dsimp only [FloerTrajectory.toData, q]
      rw [a.1.2.tree.main_piece, if_pos rfl]
      rintro (h1 | h2)
      · exact z_sub.2.1 h1
      · exact z_sub.2.2 h2
    have hcyl : a.1.2.tree.cylinder i (a.1.2.tree.main i) z_sub.1 = (t, s) := by
      have h1 := (a.1.2.tree.mainEquiv i).apply_symm_apply (t, s)
      exact h1
    have hobs : trajObs a.1.2.toData q =
        (a.1.2.tree.mainCylinderMap a.1.2.building.map i (t, s), t, a.1.2.line.line i s) := by
      unfold trajObs AN.FloerSmoothBuilding.value AN.FloerCylinderTree.mainCylinderMap
      dsimp only [FloerTrajectory.toData, q]
      rw [a.1.2.tree.main_piece, hcyl]
    refine ⟨(trajObs a.1.2.toData q, L.point q), ?_, ?_⟩
    · rw [wholeGraph_eq_union D hCF a.1.2.toData L]
      left
      exact ⟨q, hqp, rfl⟩
    · exact Prod.ext hobs (hF_const z_sub.1 OnePoint.infty)
  -- Step 5: Deduce `v_- = v_+`, `γ_- = γ_+`, and `(mainCylinderMap i (t, s), t) ∈ W_p`!
  let v_m := a.1.2.line.vertex i.castSucc
  let v_p := a.1.2.line.vertex i.succ
  have hdist_ends :
      dist (toProd.symm ((a.1.2.building.orbit i.castSucc).angleLoop t₀, t₀, AN.FloerSimplex.vertex v_m))
           (toProd.symm ((a.1.2.building.orbit i.succ).angleLoop t₀, t₀, AN.FloerSimplex.vertex v_p)) < ρ :=
    hclose_pair _ _ (hmem_neg t₀) (hmem_pos t₀) rfl
  have hv_eq : v_m = v_p := by
    by_contra hne
    have hge := hρ_v v_m v_p hne
      (toProd.symm ((a.1.2.building.orbit i.castSucc).angleLoop t₀, t₀, AN.FloerSimplex.vertex v_m))
      (toProd.symm ((a.1.2.building.orbit i.succ).angleLoop t₀, t₀, AN.FloerSimplex.vertex v_p))
      rfl rfl
    have hρ_le_v : ρ ≤ ρ_v := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [hdist_ends, hge, hρ_le_v]
  -- Transport `orbit i.succ` to vertex `v_m` via `hv_eq`.
  let γ_m : σ.Orbit v_m := a.1.2.building.orbit i.castSucc
  let γ_p_raw : σ.Orbit v_m := hv_eq.symm ▸ a.1.2.building.orbit i.succ
  have hγ_p_angle : γ_p_raw.angleLoop = (a.1.2.building.orbit i.succ).angleLoop := by
    have hcast : ∀ {v₁ v₂ : Fin (n + 1)} (h : v₁ = v₂) (γ : σ.Orbit v₂),
        (h.symm ▸ γ : σ.Orbit v₁).angleLoop = γ.angleLoop := by
      rintro v₁ _ rfl γ; rfl
    exact hcast hv_eq _
  have hpm_mem : (v_m, γ_m.loop 0) ∈ OrbSet :=
    ⟨(orbit_eq_evolution σ v_m γ_m).2, γ_m, rfl⟩
  have hpp_mem : (v_m, γ_p_raw.loop 0) ∈ OrbSet :=
    ⟨(orbit_eq_evolution σ v_m γ_p_raw).2, γ_p_raw, rfl⟩
  have hloop0_m : γ_m.angleLoop t₀ = γ_m.loop 0 := by
    simp [AN.FloerCappedOrbit.angleLoop, t₀]
  have hloop0_p : (a.1.2.building.orbit i.succ).angleLoop t₀ = γ_p_raw.loop 0 := by
    rw [← hγ_p_angle]
    simp [AN.FloerCappedOrbit.angleLoop, t₀]
  have h0_eq : γ_m.loop 0 = γ_p_raw.loop 0 := by
    by_contra hne
    have hge := hρ_o ⟨(v_m, γ_m.loop 0), hpm_mem⟩ ⟨(v_m, γ_p_raw.loop 0), hpp_mem⟩ rfl hne
    have hρ_le_o : ρ ≤ ρ_o := (min_le_left _ _).trans (min_le_right _ _)
    rw [hloop0_m, hloop0_p, ← hv_eq] at hdist_ends
    linarith only [hdist_ends, hge, hρ_le_o]
  let p₀ : OrbSet := ⟨(v_m, γ_m.loop 0), hpm_mem⟩
  have hγ_m_eq : γ_m.angleLoop = (γ_p p₀).angleLoop :=
    orbit_angleLoop_eq_of_zero_eq σ v_m γ_m (γ_p p₀) (hγ_p p₀).symm
  have hγ_p_eq : (a.1.2.building.orbit i.succ).angleLoop = (γ_p p₀).angleLoop := by
    rw [← hγ_p_angle]
    exact orbit_angleLoop_eq_of_zero_eq σ v_m γ_p_raw (γ_p p₀) (h0_eq.symm.trans (hγ_p p₀).symm)
  -- Every point of `mainCylinderMap i` lies in the open tube `W_p p₀`!
  have hin_tube : ∀ (t : AN.AngleCircle) (s : ℝ),
      (a.1.2.tree.mainCylinderMap a.1.2.building.map i (t, s), t) ∈ W_p p₀ := by
    intro t s
    have hd := hclose_pair
      (toProd.symm (a.1.2.tree.mainCylinderMap a.1.2.building.map i (t, s), t, a.1.2.line.line i s))
      (toProd.symm (γ_m.angleLoop t, t, AN.FloerSimplex.vertex v_m))
      (hmem_int t s) (hmem_neg t) rfl
    rw [hγ_m_eq] at hd
    have hρ_le_r : ρ ≤ r_p p₀ := (min_le_right _ _).trans (hρ_t p₀)
    exact hr_p_ball p₀ t _ (lt_of_lt_of_le hd hρ_le_r)
  -- Apply `LocalStokes.autonomous_floer_const_of_small_tube` and `Stability.not_isStable_of_trivial_piece`!
  have hasym_neg : AN.TendstoLoopUniformly
      (a.1.2.tree.mainCylinderMap a.1.2.building.map i) (γ_p p₀).angleLoop atBot := by
    rw [← hγ_m_eq]; exact a.1.2.building.asymptotic_neg i
  have hasym_pos : AN.TendstoLoopUniformly
      (a.1.2.tree.mainCylinderMap a.1.2.building.map i) (γ_p p₀).angleLoop atTop := by
    rw [← hγ_p_eq]; exact a.1.2.building.asymptotic_pos i
  have hconst_s := hW_p_const p₀ a.1.2 i rfl hv_eq.symm hasym_neg hasym_pos hin_tube
  exact not_isStable_of_trivial_piece a.1.2 i hv_eq hconst_s hnobub a.2

end ForbidCollapsedCylinders

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
