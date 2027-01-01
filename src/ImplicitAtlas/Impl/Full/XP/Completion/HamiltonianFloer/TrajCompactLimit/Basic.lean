import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomain.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInterior.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Basic

/-!
# Conditional parent reduction for `XT3_HF_TRAJ_COMPACT_LIMIT` (`TrajCompactLimitStep`)

Assembles `ImplicitAtlas.Full.HF.TrajCompactSplit.TrajCompactLimitStep` from the five flat
(`dependsOn = []`) child obligations in `ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit`,
threading a single `(C, A, D, x, S)` witness chain `Dom → GT → ML → Int → FloerLimitData S`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimit.Basic

open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

theorem proved : TrajCompactLimitStep := by
  intro hCont _hNeck hTree C A hData hFib E _ _ _ X _ _ M n σ γm γp D hD hBalls hE hL x S hNC
  obtain ⟨Dom⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomain.Basic.proved
      hTree C A hData hFib E X M n σ γm γp D hD hBalls hE x S
  obtain ⟨GT⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.Basic.proved
      hCont E X M n σ
  obtain ⟨ML⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.Basic.proved
      hCont C A hData hFib E X M n σ γm γp D hD x S hNC Dom
  obtain ⟨Int⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInterior.Basic.proved
      C A hData hFib E X M n σ γm γp D hD hE hL x S hNC Dom ML GT
  exact
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Basic.proved
      C A hData hFib E X M n σ γm γp D hD hE hL x S hNC Dom ML Int

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimit.Basic
end
