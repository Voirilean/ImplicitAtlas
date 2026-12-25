import ImplicitAtlas.Impl.Full.HA.ReliefConvention.Global.Comparison
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf

/-!
# Pardon (A.6.5): relative homology of the cone as compactly supported Čech cohomology

The relief complex is a pure homotopy K-sheaf on the one-point compactification of `X`, so
Proposition A.5.4 identifies its global cohomology with the compact Čech cohomology of its
degree-zero cohomology K-module (A.5.3).  Lemma A.6.4 identifies that K-module with
`α_*` of the relief sheaf, and compact Čech cohomology is invariant under objectwise
quasi-isomorphisms (Lemma A.4.12).
-/

noncomputable section
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention

/-- Pardon (A.6.5): for every degree `i`, the relative homology `reliefGlobal` is the compactly
supported Čech cohomology of the relief sheaf on the one-point compactification. -/
theorem reliefGlobalComparison :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M)
      [T2Space ↥X] [LocallyCompactSpace ↥X],
      IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefGlobalComparison (R := R) (n := n) (M := M) (X := X) (N := N)
        (Hc := fun i => ModuleCat.of R
          (CompactCech.compactCechH
            (CompactCech.moduleKComplex (alphaToCompact (reliefSheaf R n X N))) i)) := by
  intro R _ n _ M _ _ _ _ X N _ _ hX hN i
  have hpure : pureK (reliefComplex R n X N) := (reliefKSheaf R n M X N hX hN).2
  obtain ⟨e⟩ := reliefSheafComparison R n M X N hX hN
  obtain ⟨hPure, -, -, -, -, -, -, -, -, hQI, -⟩ :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.1 R (OnePoint ↥X)
  have e' : (alphaToCompact (reliefSheaf R n X N)).diagram ≅
      (homologyModuleK (reliefComplex R n X N) 0).diagram := e
  exact globalHomology_iso_compactCechH (reliefComplex R n X N) _
    (hPure _ hpure) hQI e' i

end ImplicitAtlas.Impl.Full.HA.ReliefConvention
