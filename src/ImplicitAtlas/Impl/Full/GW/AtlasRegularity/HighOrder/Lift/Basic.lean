import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.VarySmooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.CurveRemarking

/-!
# High-order moving fibre identification (`MovingLift`)

Assembles `exists_vary_contMDiffOn` and `exists_single_moving_lift` across the finite thickening
index set `↥A` to prove `ImplicitAtlas.Full.GW.AtlasRegularityHighOrder.MovingLift`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.Basic

open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

/-- Proof of `ImplicitAtlas.Full.GW.AtlasRegularityHighOrder.MovingLift`. -/
theorem proved : ImplicitAtlas.Full.GW.AtlasRegularityHighOrder.MovingLift := by
  intro E X _ _ _ _ M_symp atlas J β g n hatlas Idx _ data A a k p l horder M c O hO hO0 hexp
  obtain ⟨R₁, hR₁_open, h0R₁, hR₁_sub, hvary⟩ :=
    exists_vary_contMDiffOn horder M c hO hO0 hexp
  have hsingle := fun i : ↥A =>
    exists_single_moving_lift hatlas M c (FinFam data A i) (a.val.incident i)
      (a.val.φ i) (a.val.identifies i) hR₁_open h0R₁ hvary
  choose R_i φ_i hRi_open h0Ri hRi_sub hφi_0 hφi_cont hφi_mov hφi_sm using hsingle
  let R : Set M.U := R₁ ∩ ⋂ i : ↥A, R_i i
  have hR_open : IsOpen R := hR₁_open.inter (isOpen_iInter_of_finite hRi_open)
  have h0R : (0 : M.U) ∈ R := ⟨h0R₁, mem_iInter.2 h0Ri⟩
  have hR_sub : R ⊆ c.radius := inter_subset_left.trans hR₁_sub
  let φ : M.U → Lifts a.val := fun t i => φ_i i t
  refine ⟨R, hR_open, h0R, hR_sub, φ, ⟨?_, ?_⟩, ?_⟩
  · funext i; exact hφi_0 i
  · intro i
    have hsub : R ⊆ R_i i := inter_subset_right.trans (iInter_subset R_i i)
    exact ⟨(hφi_cont i).mono (prod_mono Subset.rfl hsub), fun t ht => hφi_mov i t (hsub ht)⟩
  · intro i
    have hsub : R ⊆ R_i i := inter_subset_right.trans (iInter_subset R_i i)
    exact (hφi_sm i).mono (prod_mono Subset.rfl hsub)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.Basic
