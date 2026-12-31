import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

/-!
# Symplectic energy bound for bubble spheres in a Floer trajectory

For every bubble branch `c ≠ a.tree.main i` of a `FloerTrajectory`, proves that the coordinate map
`a.tree.cylinder i c` is constant by Liouville's theorem, deduces `CR (tameJAt σ p) (a.building.map i c)`
from `a.equation`, and applies `GromovEnergyBound.Basic.value_eq` and `energy_le` together with
`SphereModel.isFundamentalClass_sphereFundClass` to bound `bubbleBranchEnergyOn σ a.toData c Set.univ`
by `ENNReal.ofReal (omegaVal M gX [f_* S²])`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck (CR)
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.BubbleArea

private abbrev GoodAtlas := ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh.Good

/-- On any bubble branch `c ≠ T.main i`, the holomorphic cylinder coordinate `T.cylinder i c`
is constant on `AN.RiemannSphere`. -/
theorem cylinder_bubble_const {k : ℕ} (T : AN.FloerCylinderTree k)
    (i : Fin k) (c : T.Branch) (hpi : T.pieceOf c = i) (hc : c ≠ T.main i)
    (x y : AN.RiemannSphere) :
    T.cylinder i c x = T.cylinder i c y := by
  let Z : AN.RiemannSphere → ℂ := fun z => (T.cylinder i c z).coord
  have hdom : AN.cylinderDomain T.main T.negEnd T.posEnd i c = Set.univ := by
    unfold AN.cylinderDomain
    rw [if_neg hc]
  have hhol : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Z := by
    intro z
    have h := T.cylinder_holomorphic i c hpi z (by rw [hdom]; trivial)
    exact h.mdifferentiableAt (by rw [hdom]; exact Filter.univ_mem)
  have hcont : Continuous Z := hhol.continuous
  have hdiff : Differentiable ℂ (fun w : ℂ => Z (OnePoint.some w)) := by
    intro w
    have hcoe : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint.some : ℂ → AN.RiemannSphere) w := by
      have hch := (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := 1)
        (x := (OnePoint.some (0 : ℂ) : AN.RiemannSphere))).mdifferentiableOn le_rfl
      have hch0 : chartAt ℂ (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
        show (if (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = OnePoint.infty then
          AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
        rw [if_neg (OnePoint.coe_ne_infty 0)]
      rw [hch0] at hch
      exact (hch w (Set.mem_univ w)).mdifferentiableAt Filter.univ_mem
    exact ((hhol (OnePoint.some w)).comp w hcoe).differentiableAt
  have hbdd : ∃ C : ℝ, ∀ w : ℂ, ‖Z (OnePoint.some w)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range hcont).isBounded.exists_norm_le
    exact ⟨C, fun w => hC _ ⟨OnePoint.some w, rfl⟩⟩
  obtain ⟨C, hC⟩ := hbdd
  have hconst_coe : ∀ w : ℂ, Z (OnePoint.some w) = Z (OnePoint.some 0) :=
    fun w => hdiff.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨C, by
      rintro _ ⟨u, rfl⟩; exact hC u⟩) w 0
  have hZ_const : ∀ z : AN.RiemannSphere, Z z = Z (OnePoint.some 0) := by
    intro z
    induction z using OnePoint.rec with
    | coe w => exact hconst_coe w
    | infty =>
      have hd : Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
        rw [dense_iff_closure_eq]
        refine Set.eq_univ_of_forall fun p => ?_
        induction p using OnePoint.rec with
        | coe w => exact subset_closure ⟨w, rfl⟩
        | infty =>
          rw [mem_closure_iff_nhds]
          intro U hU
          rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map,
            coclosedCompact_eq_cocompact, Filter.mem_cocompact] at hU
          obtain ⟨⟨K, hK, hKs⟩, _⟩ := hU
          have hnot : ¬ (Set.univ : Set ℂ) ⊆ K := fun h => by
            have : CompactSpace ℂ := ⟨hK.of_isClosed_subset isClosed_univ h⟩
            exact not_compactSpace_iff.mpr inferInstance this
          obtain ⟨w, _, hwK⟩ := Set.not_subset.mp hnot
          exact ⟨OnePoint.some w, hKs hwK, ⟨w, rfl⟩⟩
      exact congrFun (hcont.ext_on hd continuous_const fun p hp => by
        rcases hp with ⟨w, rfl⟩; exact hconst_coe w) OnePoint.infty
  exact AN.Cylinder.coord_injective ((hZ_const x).trans (hZ_const y).symm)

/-- On any bubble branch `c ≠ a.tree.main i`, the map `a.building.map i c` is smooth and satisfies
the Cauchy-Riemann equation `CR (tameJAt σ p)` for the constant simplex point `p`. -/
theorem bubble_smooth_and_cr
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (c : a.tree.Branch)
    (hc : c ≠ a.tree.main (a.tree.pieceOf c)) :
    let i := a.tree.pieceOf c
    let p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c) ∧
      ∀ z : AN.RiemannSphere, CR (tameJAt σ p) (a.building.map i c) z := by
  intro i p
  have hdom : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c = Set.univ := by
    unfold AN.cylinderDomain
    rw [if_neg hc]
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c) := by
    have h := a.building.map_smooth i c rfl
    rwa [hdom, contMDiffOn_univ] at h
  refine ⟨hsm, fun z => ?_⟩
  have hconst : ∀ y : AN.RiemannSphere, a.tree.cylinder i c y = a.tree.cylinder i c default :=
    fun y => cylinder_bubble_const a.tree i c rfl hc y default
  have hcd0 : ∀ v : ℂ, cylinderDifferential a.tree i c z v = (0, 0) := by
    intro v
    unfold cylinderDifferential
    have hZconst : (fun y : AN.RiemannSphere => (a.tree.cylinder i c y).coord) =
        fun _ => (a.tree.cylinder i c default).coord :=
      funext fun y => congrArg AN.Cylinder.coord (hconst y)
    rw [hZconst]
    dsimp only
    rw [mfderiv_const]
    simp
  intro v
  have heq := a.equation i c rfl z (by rw [hdom]; trivial) v
  have h1 := congrArg Prod.fst heq
  dsimp only [floerJ, cylinderJ, cylinderA] at h1
  rw [hcd0 v, hconst z] at h1
  simp only [zero_smul, sub_self, smul_zero, add_zero] at h1
  exact h1.symm

/-- Symplectic energy bound for a bubble branch `c ≠ a.tree.main (a.tree.pieceOf c)` via
`GromovEnergyBound.Basic.value_eq`, `energy_le`, and `SphereModel.sphereFundClass`. -/
theorem bubbleBranchEnergyOn_le_omegaVal
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {M : GW.ClosedSymplectic E X} (gX : GoodAtlas E X)
    {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (a : FloerTrajectory σ γm γp k) (c : a.tree.Branch)
    (hc : c ≠ a.tree.main (a.tree.pieceOf c)) :
    let i := a.tree.pieceOf c
    let hf := (bubble_smooth_and_cr a c hc).1
    let fc : C(AN.RiemannSphere, X) := ⟨a.building.map i c, hf.continuous⟩
    let w : Chain 2 X := pushChain fc 2 sphereParamCycle
    let hw : w ∈ relCycles (∅ : Set X) 2 :=
      pushChain_relCycles fc (fun _ h => h.elim) 2 sphereParamCycle_mem_cycles
    bubbleBranchEnergyOn σ a.toData c Set.univ ≤ ENNReal.ofReal (omegaVal M gX (relClass w hw)) ∧
      0 ≤ omegaVal M gX (relClass w hw) := by
  intro i hf fc w hw
  have hcr := (bubble_smooth_and_cr a c hc).2
  set p := a.line.line i (a.tree.cylinder i c (default : AN.RiemannSphere)).2
  set J := tameJAt σ p
  obtain ⟨C, hC⟩ := exists_class_value M gX w (relChains_empty 1 hw)
  have hCval : C = omegaVal M gX (relClass w hw) := by
    obtain ⟨m, hm1, hm2⟩ := ((hC w 0 (by simp)).and (omegaVal_spec M gX w hw)).exists
    exact hm1.symm.trans hm2
  have hpush : pushChain fc 2 sphereParamCycle = w + boundary 3 0 := by
    simp [w]
  obtain ⟨ι, _, q, ρ, hρs, hρ0, hρ1, hK, hCeq⟩ :=
    value_eq J AN.riemannSphereSurface (a.building.map i c) hf hcr gX w
      C hC sphereParamCycle sphereParamCycle_mem_cycles
      isFundamentalClass_sphereFundClass 0 hpush
  have he := energy_le J AN.riemannSphereSurface (a.building.map i c) hf hcr q ρ hρs hρ0 hρ1 hK
  have hC0 : 0 ≤ C := by
    rw [hCeq]
    refine Finset.sum_nonneg fun j _ => MeasureTheory.integral_nonneg fun y =>
      gfun_nonneg J AN.riemannSphereSurface (a.building.map i c) hf hcr (q j) (ρ j) (hρ0 j) y
  rw [← hCeq, hCval] at he
  rw [hCval] at hC0
  exact ⟨by simpa [bubbleBranchEnergyOn, i, p, J] using he, hC0⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.BubbleArea
end
