import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.FlagFiltration

/-!
# Pardon, Lemma A.8.1 (`HocolimHomotopyKStatement`)

Under Pardon Convention A.0.1 (`[T2Space X] [LocallyCompactSpace X]`), the homotopy colimit
`totalKDiagram F` of a homotopy diagram `F : KDiagram R X S` of homotopy `K`-sheaves over a
finite poset `S` is a homotopy `K`-sheaf.

The proof follows Pardon (arXiv:1309.2370v6, p. 129, Lemma A.8.1):
1. `bar_flag_filtration` equips `totalKDiagram F` with a finite `KFiltration` whose associated
   graded pieces are objectwise shifts `objectwiseShift (F.obj (σ 0) (σ (Fin.last p)) _) p`.
2. `homK_shift_general` shows that each shifted piece is a homotopy `K`-sheaf.
3. Lemma A.2.11 (`DescentStatement.extension`, proved in `mv_proved`) concludes that
   `totalKDiagram F` is a homotopy `K`-sheaf.
-/

open CategoryTheory
open ImplicitAtlas.Full.HA

noncomputable section
namespace ImplicitAtlas.Full.XP

theorem diagram_homotopy_ksheaf_proved :
    ∀ (R : Type) [CommRing R] (X S : Type) [TopologicalSpace X] [PartialOrder S] [Fintype S],
      HocolimHomotopyKStatement R X S := by
  intro R _ X S _ _ _ _ _ F hF
  obtain ⟨n, P, hP⟩ :=
    ImplicitAtlas.Impl.Full.HA.HocolimSupport.bar_flag_filtration R X S F
  obtain ⟨_, _, hExt⟩ := mv_proved (R := R) (X := X)
  refine hExt P (fun j => ?_)
  obtain ⟨p, σ, hgraded⟩ := hP j
  rw [hgraded]
  exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R X
    (F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))) (p : ℤ)
    (hF (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)))

end ImplicitAtlas.Full.XP
end
