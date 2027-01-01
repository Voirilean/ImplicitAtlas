import ImplicitAtlas.Specs.Full.HF.TrajBasisT2Split
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Basic

open ImplicitAtlas.Full.HF.TrajectoriesSplit

theorem proved : GromovBasisAndT2Step := by
  intro hCont hCap hNeck hTree C A hData hFib E _ _ _ X _ _ M n σ γm γp D hD
  have hBasis :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Basic.proved
      hCont hCap hNeck hTree C A hData hFib E X M n σ γm γp D hD
  have hT2 :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Basic.proved
      hCont hCap hNeck hTree C A hData hFib E X M n σ γm γp D hD hBasis
  exact ⟨hBasis, hT2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Basic
