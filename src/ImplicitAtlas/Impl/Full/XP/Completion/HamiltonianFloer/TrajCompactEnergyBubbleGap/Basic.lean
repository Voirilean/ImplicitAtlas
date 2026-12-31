import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergySplit
import ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.LiftedJ

/-!
# Uniform bubble-sphere energy gap over the compact simplex `Δⁿ`

Establishes `TrajCompactEnergySplit.TrajCompactEnergyBubbleGapStep` by lifting the smooth family
`p ↦ J^σ(p)` along `simplexFromTorus : Torus n → Δⁿ` to a tame almost complex structure on the
closed symplectic product `X × (Torus n × Torus n)` and invoking `GW.GromovEnergyGap.Basic.proved`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open scoped ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.ProdManifold

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap

/-! ### Main uniform bubble-sphere energy gap -/

private theorem isConnected_univ_riemannSphere :
    IsConnected (Set.univ : Set AN.RiemannSphere) := by
  have hne : (Set.univ : Set AN.RiemannSphere).Nonempty := ⟨OnePoint.infty, Set.mem_univ _⟩
  refine ⟨hne, ?_⟩
  have hdense : Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_iff_forall.mpr fun x => ?_
    induction x using OnePoint.rec with
    | coe z => exact subset_closure ⟨z, rfl⟩
    | infty =>
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact, Filter.mem_sup, Filter.mem_map,
        Filter.mem_cocompact] at hU
      rcases hU with ⟨⟨K, hKc, hKsub⟩, _⟩
      obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
      let z : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
      have hzK : z ∉ K := by
        intro hz
        have h1 := hR hz
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        have hpos : 0 < max R 0 + 1 := by linarith only [le_max_right R 0]
        have h2 : ‖z‖ = max R 0 + 1 := by
          simp only [z, Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_pos hpos
        linarith only [h1, h2, le_max_left R 0]
      exact ⟨OnePoint.some z, hKsub hzK, ⟨z, rfl⟩⟩
  have hconn : IsPreconnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ OnePoint.continuous_coe.continuousOn
  have hcl := hconn.closure
  rwa [hdense.closure_eq] at hcl

theorem bubbleGap_proved {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (n : ℕ)
    (σ : AN.FloerHamiltonianSimplex M.symp n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : AN.FloerSimplex n) (u : AN.RiemannSphere → X),
      GW.IsHolomorphicOnNormalization (tameJAt σ p) AN.riemannSphereSurface id u →
      (∃ x y : AN.RiemannSphere, u x ≠ u y) →
      ENNReal.ofReal δ ≤ GW.surfaceEnergy (tameJAt σ p) AN.riemannSphereSurface u Set.univ := by
  letI := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  let M_Y := prodClosedSymplectic M n
  let J_Y := liftedTameJ M n σ
  obtain ⟨δ, hδ, hgap⟩ := ImplicitAtlas.Impl.Full.GW.GromovEnergyGap.Basic.proved M_Y J_Y
  refine ⟨δ, hδ, fun p u hu hnc => ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := surjective_simplexFromTorus n p
  let uLift : AN.RiemannSphere → ProdSpace X n := fun z => (u z, (θ₀, Torus.zero n))
  have hLift_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) ∞ uLift :=
    contMDiff_prod_self hu.1 contMDiff_const
  have hLift_mfderiv : ∀ (z : AN.RiemannSphere) (v : ℂ),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) uLift z v =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z v, 0) := by
    intro z v
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z :=
      (hu.1 z).mdifferentiableAt (by exact_mod_cast le_top)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
        (fun _ : AN.RiemannSphere => (θ₀, Torus.zero n)) z 0 := hasMFDerivAt_const _ _
    have hprod : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) uLift z
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z).prod 0) :=
      hasMFDerivAt_prod_self h1.hasMFDerivAt h2
    rw [hprod.mfderiv]
    rfl
  have hLift_hol : GW.IsHolomorphicOnNormalization J_Y AN.riemannSphereSurface id uLift := by
    refine ⟨hLift_sm, fun z v => ?_⟩
    have huv := hu.2 z v
    unfold GW.normalizedDbar GW.curveDbar AN.antilinearPart at huv ⊢
    change (1 / 2 : ℝ) • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) uLift z v +
      J_Y.ac.endo (uLift z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) uLift z (AN.riemannSphereSurface.j z v))) = 0
    have huv' : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z v +
        (σ.almostComplex p).endo (u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (AN.riemannSphereSurface.j z v)) = 0 := by
      have h2 := congrArg (fun x : TangentSpace 𝓘(ℝ, E) (u z) => (2 : ℝ) • x) huv
      change (2 : ℝ) • ((1 / 2 : ℝ) • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z v +
        (σ.almostComplex p).endo (u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (AN.riemannSphereSurface.j z v)))) = (2 : ℝ) • 0 at h2
      rw [smul_smul, smul_zero] at h2
      norm_num at h2
      exact h2
    have hsum_zero : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) uLift z v +
        J_Y.ac.endo (uLift z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) uLift z (AN.riemannSphereSurface.j z v)) = 0 := by
      rw [hLift_mfderiv z v, hLift_mfderiv z (AN.riemannSphereSurface.j z v)]
      refine Prod.ext ?_ ?_
      · change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z v +
          (σ.almostComplex (simplexFromTorus θ₀)).endo (u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (AN.riemannSphereSurface.j z v)) = 0
        rw [hθ₀]
        exact huv'
      · change (0 : (Fin n → ℝ) × (Fin n → ℝ)) + torusJ n 0 = 0
        simp only [map_zero, add_zero]
    rw [hsum_zero, smul_zero]
  have hLift_nc : ∃ x ∈ (Set.univ : Set AN.RiemannSphere),
      ∃ y ∈ (Set.univ : Set AN.RiemannSphere), uLift x ≠ uLift y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨x, Set.mem_univ x, y, Set.mem_univ y, fun h => hxy (congrArg Prod.fst h)⟩
  have hEnergy_eq : GW.surfaceEnergy J_Y AN.riemannSphereSurface uLift Set.univ =
      GW.surfaceEnergy (tameJAt σ p) AN.riemannSphereSurface u Set.univ := by
    unfold GW.surfaceEnergy
    refine iSup_congr fun t => iSup_congr fun V => iSup_congr fun hV => iSup_congr fun hdisj => ?_
    refine Finset.sum_congr rfl fun z hz => ?_
    unfold GW.localEnergy
    refine setLIntegral_congr_fun (hV z hz).1 (Filter.Eventually.of_forall fun w hw => ?_)
    congr 1
    unfold GW.energyDensity
    have hw_open : IsOpen (chartAt ℂ z).target := (chartAt ℂ z).open_target
    have hch_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z).symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z)).contMDiffAt
        (hw_open.mem_nhds ((hV z hz).2.1 hw))).mdifferentiableAt (by exact_mod_cast le_top)
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ((chartAt ℂ z).symm w) :=
      (hu.1 _).mdifferentiableAt (by exact_mod_cast le_top)
    have hcomp_u : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ (chartAt ℂ z).symm) w
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ((chartAt ℂ z).symm w)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z).symm w)) :=
      hu_md.hasMFDerivAt.comp w hch_md.hasMFDerivAt
    have hcomp_lift : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ProdModel E n) (uLift ∘ (chartAt ℂ z).symm) w
        (((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ((chartAt ℂ z).symm w)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z).symm w)).prod 0) :=
      hasMFDerivAt_prod_self hcomp_u (hasMFDerivAt_const _ _)
    rw [hcomp_lift.mfderiv, hcomp_u.mfderiv]
    change M.symp.omega (u ((chartAt ℂ z).symm w)) _
        ((σ.almostComplex (simplexFromTorus θ₀)).endo (u ((chartAt ℂ z).symm w)) _) +
      torusOmega n 0 (torusJ n 0) = _
    rw [hθ₀, map_zero, LinearMap.zero_apply, add_zero]
    rfl
  rw [← hEnergy_eq]
  exact hgap AN.riemannSphereSurface uLift hLift_hol Set.univ isClopen_univ
    isConnected_univ_riemannSphere hLift_nc

namespace Basic

/-- Target export for `XT3_HF_TRAJ_COMPACT_ENERGY_BUBBLE_GAP`. -/
theorem proved :
    ImplicitAtlas.Full.HF.TrajCompactEnergySplit.TrajCompactEnergyBubbleGapStep := by
  intro _ _ _ E _ _ _ X _ _ M n σ _ _
  exact bubbleGap_proved M n σ

end Basic

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap
end
