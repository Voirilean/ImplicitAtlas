import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.Rigidity

/-!
# Proof of `TrajCompactEnergyCylGapRigidStep` (`XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP_RIGID`)

Intersects the per-orbit tubular neighborhoods `T x0 |>.N` over the finite set of time-one fixed
points `{x : X | D.phi 1 x = x}` to obtain a uniform open neighborhood `N` of `Set.diagonal X`
forcing every finite-energy autonomous Floer cylinder at vertex `v` staying `N`-close to
`γ₀.angleLoop` (and asymptotic to `γ₀.angleLoop` at `-∞`) to equal `γ₀.angleLoop` identically.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit

/-- Complete proof of `ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit.TrajCompactEnergyCylGapRigidStep`. -/
theorem proved : TrajCompactEnergyCylGapRigidStep := by
  intro _hCont hCap _hNeck E _ _ _ X _ _ M n σ v
  let D : VertexFlowData σ v := mkVertexFlowData (hCap E X M).2.1 σ v
  let fixFin : Finset X := D.fixed_finite.toFinset
  let tubeOf : ∀ x0 : X, D.phi 1 x0 = x0 → OrbitTubeData D x0 :=
    fun x0 hx0 => Classical.choice (exists_orbitTubeData D x0 hx0)
  let Nof : X → Set (X × X) := fun x0 =>
    if hx0 : D.phi 1 x0 = x0 then (tubeOf x0 hx0).N else Set.univ
  let N : Set (X × X) := ⋂ x0 ∈ fixFin, Nof x0
  have hN_open : IsOpen N := by
    refine fixFin.finite_toSet.isOpen_biInter fun x0 hx0 => ?_
    have hfix : D.phi 1 x0 = x0 := D.fixed_finite.mem_toFinset.mp hx0
    dsimp only [Nof]
    rw [dif_pos hfix]
    exact (tubeOf x0 hfix).hN_open
  have hN_diag : Set.diagonal X ⊆ N := by
    intro q hq
    refine mem_iInter₂.mpr fun x0 hx0 => ?_
    have hfix : D.phi 1 x0 = x0 := D.fixed_finite.mem_toFinset.mp hx0
    dsimp only [Nof]
    rw [dif_pos hfix]
    exact (tubeOf x0 hfix).hN_diag hq
  refine ⟨N, hN_open, hN_diag, fun γ0 u hu_cyl hu_bot hu_energy hu_close => ?_⟩
  have hfix : D.phi 1 (γ0.loop 0) = γ0.loop 0 := (D.uncappedOrbit_eq_phi γ0).1
  have hmem_fin : γ0.loop 0 ∈ fixFin := D.fixed_finite.mem_toFinset.mpr hfix
  have hclose_tube : ∀ (t : AN.AngleCircle) (s : ℝ),
      (u (t, s), γ0.angleLoop t) ∈ (tubeOf (γ0.loop 0) hfix).N := by
    intro t s
    have h := mem_iInter₂.mp (hu_close t s) (γ0.loop 0) hmem_fin
    dsimp only [Nof] at h
    rwa [dif_pos hfix] at h
  exact rigid_for_orbit D γ0 (tubeOf (γ0.loop 0) hfix) hu_cyl hu_bot hu_energy hclose_tube

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.Basic
end
