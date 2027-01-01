import ImplicitAtlas.Specs.Full.HF.TrajCompactLocalSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalMeanValue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalCompact.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBubbleNeck.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Basic

/-!
# Assembly of `XT3_HF_TRAJ_COMPACT_LOCAL` (`TrajCompactLocalStep`)

Combines the 5 flat proof obligations from `TrajCompactLocalSplit`:
1. `TrajCompactLocalGraph` (Gromov graph-trick closed symplectic target `RescaledGraphTarget σ`),
2. `TrajCompactLocalMeanValue` (`MeanValueProp σ`),
3. `TrajCompactLocalCompact` (`CompactnessProp σ`),
4. `TrajCompactLocalBubbleNeck` (`BubbleNeckProp σ`),
5. `TrajCompactLocalBreakingNeck` (`BreakingNeckProp σ`).
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocal.Basic

theorem proved : ImplicitAtlas.Full.HF.TrajCompactSplit.TrajCompactLocalStep := by
  intro hCont hNeck E _ _ _ X _ _ M n σ
  obtain ⟨G⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.Basic.proved
      E X M n σ
  have hMV :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalMeanValue.Basic.proved
      E X M n σ G
  have hComp :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalCompact.Basic.proved
      E X M n σ G
  have hBubble :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBubbleNeck.Basic.proved
      E X M n σ G
  have hBreak :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Basic.proved
      hCont hNeck E X M n σ hMV hComp
  exact
    { meanValue := hMV
      compactness := hComp
      bubbleNeck := hBubble
      breakingNeck := hBreak }

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocal.Basic
