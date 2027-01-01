import ImplicitAtlas.Specs.Full.HF.TrajCompactEnergyCylGapSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.Basic

/-!
# Uniform energy quantum gap for non-trivial autonomous Floer cylinders (`XT3_HF_TRAJ_COMPACT_ENERGY_CYL_GAP`)

Pardon, arXiv:1309.2370v6, §C.11.

Combines the two flat children:
1. `TrajCompactEnergyCylGapRigid.Basic.proved`: for each vertex `v : Fin (n + 1)`, there is an
   open diagonal neighborhood `N_v ⊆ X × X` such that any finite-energy autonomous Floer cylinder
   asymptotic to `γ₀` at `-∞` and remaining `N_v`-close to `γ₀` for all `(t, s)` equals `γ₀`.
2. `TrajCompactEnergyCylGapClose.Basic.proved`: for each vertex `v` and open diagonal neighborhood
   `N_v`, there is `δ_v > 0` such that any finite-energy autonomous Floer cylinder with energy
   `< δ_v` stays `N_v`-close to its `-∞` asymptotic orbit `γ₀` everywhere.

Taking `δ = min_{v : Fin (n + 1)} δ_v > 0` yields the uniform energy quantum gap.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGap.Basic

open scoped Classical Manifold ENNReal NNReal ContDiff
open Filter Set
open ImplicitAtlas.Full
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactEnergySplit
open ImplicitAtlas.Full.HF.TrajCompactEnergyCylGapSplit

theorem proved : TrajCompactEnergyCylGapStep := by
  intro hCont hCap hNeck E _ _ _ X _ _ M n σ γm γp
  have hRigid :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.Basic.proved
      hCont hCap hNeck E X M n σ
  have hClose :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapClose.Basic.proved
      hCont hCap hNeck E X M n σ
  have hEach : ∀ v : Fin (n + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ (γ₀ γ₁ : UncappedOrbit σ v) (u : AN.Cylinder → X),
        IsAutonomousVertexFloerCylinder σ v u →
        AN.TendstoLoopUniformly u γ₀.angleLoop atBot →
        AN.TendstoLoopUniformly u γ₁.angleLoop atTop →
        AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ⊤ →
        (∃ t s₁ s₂, u (t, s₁) ≠ u (t, s₂)) →
        ENNReal.ofReal δ ≤ AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
          (fun q => u ((q.1 : AN.AngleCircle), q.2)) := by
    intro v
    obtain ⟨N, hN_open, hN_diag, hN_rigid⟩ := hRigid v
    obtain ⟨δv, hδv_pos, hδv_close⟩ := hClose v N hN_open hN_diag
    refine ⟨δv, hδv_pos, ?_⟩
    intro γ₀ γ₁ u hu hBot hTop hFin hNonConst
    by_contra hlt
    have hlt' : AN.floerEnergy σ (fun _ => AN.FloerSimplex.vertex v)
        (fun q => u ((q.1 : AN.AngleCircle), q.2)) < ENNReal.ofReal δv :=
      lt_of_not_ge hlt
    have hInN := hδv_close γ₀ γ₁ u hu hBot hTop hlt'
    have hEq := hN_rigid γ₀ u hu hBot hFin hInN
    obtain ⟨t, s₁, s₂, hne⟩ := hNonConst
    exact hne ((hEq t s₁).trans (hEq t s₂).symm)
  choose δf hδf_pos hδf_gap using hEach
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun v _ => hδf_pos v)
  refine ⟨δ, hδ_pos, ?_⟩
  intro v γ₀ γ₁ u hSmooth hEq hBot hTop hFin hNonConst
  have hδ_le : δ ≤ δf v := Finset.inf'_le δf (Finset.mem_univ v)
  exact le_trans (ENNReal.ofReal_le_ofReal hδ_le)
    (hδf_gap v γ₀ γ₁ u ⟨hSmooth, hEq⟩ hBot hTop hFin hNonConst)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGap.Basic
end
