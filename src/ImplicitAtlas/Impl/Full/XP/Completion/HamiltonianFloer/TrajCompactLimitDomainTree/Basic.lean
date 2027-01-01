import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitDomainSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Combinatorics
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Uniformize

/-!
# Proof of `XT3_HF_TRAJ_COMPACT_LIMIT_DOMAIN_TREE` (`TrajCompactLimitDomainTreeStep`)

Combines:
1. `Uniformize.uniformize_rigid_genus0`: dual-tree uniformization of any rigid stable genus-0 curve
   `C_lim : DM.StableMarked 0 (2 + r)` (`0 < r`) into a `FloerCylinderTree k` with rigid
   `FloerAuxMarks tree r` matching `C_lim` in `DMcoarsePoint`.
2. `Combinatorics.floerAuxMarks_combinatorics`: stability and cylinder-coordinate uniqueness lemmas
   on any `FloerAuxMarks T r`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Basic

open ImplicitAtlas.Full.HF.TrajCompactLimitDomainSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Combinatorics
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Uniformize

theorem proved : TrajCompactLimitDomainTreeStep := fun hTree =>
  ⟨uniformize_rigid_genus0 hTree, floerAuxMarks_combinatorics⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Basic
end
