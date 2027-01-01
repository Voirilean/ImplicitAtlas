import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitInteriorSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.MainEnergy
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.Stable

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.Basic

open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit

theorem proved : TrajCompactLimitInteriorEnergyStep := by
  intro C A dm hcf E _ _ _ X _ _ M n σ γm γp D hD hE hLoc x S hNC Dom ML GT C0 hSmooth hEq
  subst hD
  exact ⟨
    fun i => finite_cylinder_energy dm hE hNC hLoc C0 hSmooth i,
    has_stable_component dm hcf hE hLoc S hNC Dom ML GT C0 hSmooth hEq
  ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.Basic
