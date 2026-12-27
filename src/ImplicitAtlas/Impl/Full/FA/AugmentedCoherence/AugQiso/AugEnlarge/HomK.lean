import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.FlagFiltration
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Shift.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.TotalDescent.Closed.Basic

/-! # Homotopy descent and uniform lower vanishing for `virtualRel`

Proves `homK_virtualRel`: for any implicit atlas `A` on a compact Hausdorff space `X` and
coefficient ring `R` in which all isotropy group orders are units, the relative virtual cochain
`K`-presheaf `VA.virtualRel A R hU` satisfies homotopy descent (`HA.homK`) and uniform lower
vanishing (`HA.CompactCech.lowerVanishing`).

The proof packages the intervalwise relative partial complexes `VA.partialRel A R I J` into a
`KDiagram` whose homotopy colimit is definitionally `VA.virtualRel A R hU`, applies the finite
bar-flag filtration (`bar_flag_filtration`), deduces `pureK` (hence `homK` and `lowerVanishing`
via `strongLower_of_pureK`) on each intervalwise term from `VA.PartialPurity.purity`, transports
these properties across objectwise shifts via `XP.pureTotalShift`, and reassembles them along
the finite filtration via `XP.pureTotalClosed`.
-/

noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory TopologicalSpace ImplicitAtlas.Full ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

/-- The relative partial complexes assembled into a `KDiagram` over `Finset ι`, whose
homotopy colimit `totalKDiagram` is definitionally `VA.virtualRel A R h`. -/
private def relK
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) :
    KDiagram R X (Finset ι) where
  obj I J _ := VA.partialRel A R I J
  map e e' a b :=
    { app := fun K => (VA.relDiagram A R h K).map e e' a b
      naturality := fun K L hKL => ((VA.relDiagramRes A R h K L hKL).naturality e e' a b).symm }
  map_id K _ _ e := (VA.relDiagram A R h K).map_id e
  map_comp K _ _ _ _ _ _ e e' e'' a b c f := (VA.relDiagram A R h K).map_comp e e' e'' a b c f

/-- Relative virtual cochains satisfy homotopy `K`-sheaf descent and uniform lower vanishing. -/
theorem homK_virtualRel
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : GA.UnitsAt A.lab R) :
    HA.homK (VA.virtualRel A R hU) ∧
      HA.CompactCech.lowerVanishing (VA.virtualRel A R hU) := by
  obtain ⟨n, P, hP⟩ := ImplicitAtlas.Impl.Full.HA.HocolimSupport.bar_flag_filtration R X
    (Finset ι) (relK A R hU)
  have e : totalKDiagram (relK A R hU) = VA.virtualRel A R hU := rfl
  rw [← e]
  have hclosed := ImplicitAtlas.Full.XP.pureTotalClosed R X (totalKDiagram (relK A R hU)) n P
  refine ⟨hclosed.1 (fun j => ?_), (hclosed.2 (fun j => ?_)).2.2⟩
  · obtain ⟨p, σ, hσ⟩ := hP j
    rw [hσ]
    have hpure : pureK (VA.partialRel A R (σ 0) (σ (Fin.last p))) :=
      (VA.PartialPurity.purity (A := A) (R := R) (I := σ 0) (J := σ (Fin.last p))
        hU (σ.monotone (Fin.zero_le _))).1
    exact (ImplicitAtlas.Full.XP.pureTotalShift R X _ _).1 hpure.1
  · obtain ⟨p, σ, hσ⟩ := hP j
    rw [hσ]
    have hpure : pureK (VA.partialRel A R (σ 0) (σ (Fin.last p))) :=
      (VA.PartialPurity.purity (A := A) (R := R) (I := σ 0) (J := σ (Fin.last p))
        hU (σ.monotone (Fin.zero_le _))).1
    have hlow : CompactCech.lowerVanishing (VA.partialRel A R (σ 0) (σ (Fin.last p))) :=
      ⟨0, strongLower_of_pureK _ hpure⟩
    exact (ImplicitAtlas.Full.XP.pureTotalShift R X _ _).2 ⟨hpure.1.1, hpure.1.2.2, hlow⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso
