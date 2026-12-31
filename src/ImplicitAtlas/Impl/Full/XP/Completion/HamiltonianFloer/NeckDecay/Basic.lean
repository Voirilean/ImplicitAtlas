import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay.Global
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay.Reduction
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.Basic

/-!
# Assembly for `XT3_HF_NECK_DECAY`

Combines the parent's direct proof of `∀ n, AN.NeckDecayStatement n` (`NeckDecay.Global.proved`)
with the six flat child obligations (`NeckGap`, `NeckBubbleL2`, `NeckBubbleGrad`, `NeckBubbleReg`,
`NeckCylL2`, `NeckCylReg`) via `NeckDecay.Reduction.assemble` to prove
`ImplicitAtlas.Full.HF.HamiltonianFloerSplit.NeckDecayStep`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay

theorem proved : ImplicitAtlas.Full.HF.HamiltonianFloerSplit.NeckDecayStep :=
  ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay.Reduction.assemble
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap.Basic.proved
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay.Global.proved
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Basic.proved
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad.Basic.proved
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg.Basic.proved
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.Basic.proved
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.Basic.proved

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay
