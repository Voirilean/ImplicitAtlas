import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.HF.SpecRegression.Statements
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.CubeParam
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.JFamilies

/-!
# Assembly of `ImplicitAtlas.Full.HF.HamiltonianFloerSplit.ContinuationStep`

Assembles `Ordinary.Continuation M` (Pardon arXiv:1309.2370v6 §10.1, pp. 101–102, Defs.
10.1.3–10.1.4, (10.1.1)–(10.1.4) and §C.13.1, pp. 191–192) for every closed symplectic manifold `M`:
* `SimplexMapLaws` (`Continuation.Simplex`)
* `FamiliesClosed M` and `FamiliesAreContractibleKan M` (`Continuation.SimplexExt`,
  `Continuation.HamFamilies`, `Continuation.TameBall`, `Continuation.JFamilies`)
* `WaveLaws` (`Impl.Full.HF.SpecRegression.waveLaws_holds`)
* `ShiftLineLaws`, `LineClassificationStatement`, `TranslationEquivIsEquivalence`,
  `BrokenEquivIsEquivalence`, `BrokenEquivLaws` (`Continuation.ShiftLines`)
* `CubeParametrizationStatement`, `FaceMapsStatement` (`Continuation.CubeParam`)
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

theorem proved : ImplicitAtlas.Full.HF.HamiltonianFloerSplit.ContinuationStep := by
  intro E _ _ _ X _ _ M
  exact ⟨fun n m k => simplexMapLaws_proved (m := m) (n := n) (k := k),
    familiesClosed_proved M,
    familiesAreContractibleKan_proved M,
    ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds,
    fun n => ⟨shiftLineLaws_proved n,
      lineClassification_proved n,
      translationEquivIsEquivalence_proved n,
      brokenEquivIsEquivalence_proved n,
      brokenEquivLaws_proved n,
      cubeParametrization_proved n,
      faceMaps_proved n⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation
end
