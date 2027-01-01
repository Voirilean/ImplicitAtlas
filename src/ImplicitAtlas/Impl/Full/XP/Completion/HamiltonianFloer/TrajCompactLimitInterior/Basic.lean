import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitInteriorSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInterior.Basic

open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit

theorem proved : TrajCompactLimitInteriorStep := by
  intro C A hDM hFib E _ _ _ X _ _ M n σ γm γp D hD hEF hLF x S hNC Dom ML GT
  obtain ⟨C0⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquicont.Basic.proved
      C A hDM hFib E X M n σ γm γp D hD hEF hLF x S hNC Dom ML GT
  obtain ⟨hsmooth, heq⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation.Basic.proved
      C A hDM hFib E X M n σ γm γp D hD hEF hLF x S hNC Dom ML GT C0
  obtain ⟨hfin, hstab⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.Basic.proved
      C A hDM hFib E X M n σ γm γp D hD hEF hLF x S hNC Dom ML GT C0 hsmooth heq
  exact ⟨{
    ψ₃ := C0.ψ₃
    ψ₃_mono := C0.ψ₃_mono
    map := C0.map
    map_smooth := hsmooth
    map_node := C0.map_node
    equation := heq
    finite_energy := hfin
    hasStable := hstab
    value_tendsto := C0.value_tendsto
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInterior.Basic
end
