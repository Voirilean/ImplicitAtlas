import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# Global cohomology of a pure K-sheaf as compact Čech cohomology of a K-module

The general step behind Pardon (A.6.5): if `F` is a complex of K-presheaves for which the three
arrows of (A.5.3) are bijective and `G` is a K-module isomorphic to `H^0 F`, then the global
cohomology of `F` is the compact Čech cohomology of `G`.  Also registers the Hausdorff instance
for one-point compactifications.
-/

noncomputable section
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention

/-- The one-point compactification of a locally compact Hausdorff space is Hausdorff.  The
instance chain is spelled out and registered with high priority: in the import closure of this
module the default search for it exceeds the heartbeat budget, which would already stop the
statement of `reliefGlobalComparison` (and the locked target) from elaborating. -/
instance (priority := 10000) onePoint_t2Space (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] :
    T2Space (OnePoint X) :=
  have _r1 : R1Space X := T2Space.r1Space
  have _t1 : T1Space X := T2Space.t1Space
  have _n : NormalSpace (OnePoint X) := OnePoint.instNormalSpaceOfLocallyCompactSpaceOfR1Space
  have _t1' : T1Space (OnePoint X) := OnePoint.instT1Space
  have _t4 : T4Space (OnePoint X) := instT4SpaceOfT1SpaceOfNormalSpace
  have _t3 : T3Space (OnePoint X) := T4Space.t3Space
  have _t25 : T25Space (OnePoint X) := T3Space.t25Space
  T25Space.t2Space

/-- For a pure homotopy K-sheaf `F` whose degree-zero cohomology K-module is isomorphic to `G`,
the global cohomology of `F` is the compact Čech cohomology of `G` (Pardon (A.5.3), A.4.12).
Stated for an abstract `F` so that no particular K-complex is ever unfolded. -/
theorem globalHomology_iso_compactCechH {R X : Type} [CommRing R] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (F : KComplex R X) (G : CompactModule R X)
    (hcomp : CompactCech.comparison F)
    (hQI : CompactCech.QuasiIsoInvarianceStatement R X)
    (e : G.diagram ≅ (homologyModuleK F 0).diagram) (i : ℤ) :
    Nonempty (((F.obj ⟨Set.univ, isCompact_univ⟩).homology i) ≅
      ModuleCat.of R (CompactCech.compactCechH (CompactCech.moduleKComplex G) i)) := by
  have hz : CompactCech.zeroKComplex F =
      CompactCech.moduleKComplex (homologyModuleK F 0) := rfl
  have h3 := (hcomp i).2.2
  obtain ⟨u, hu⟩ : ∃ u : KArrow
      (CompactCech.moduleKComplex (homologyModuleK F 0)) (CompactCech.truncKComplex F),
      Function.Bijective (CompactCech.coefficient u i) := by
    rw [← hz]
    exact ⟨CompactCech.zeroArrow F, h3⟩
  have hiso : objectwiseIso (CompactCech.moduleKArrow e.inv) := by
    intro K q
    have h1 : IsIso (e.inv.app (op K)) := inferInstance
    have h2 : IsIso ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (e.inv.app (op K))) :=
      inferInstance
    have h3 : IsIso (HomologicalComplex.homologyMap
        ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (e.inv.app (op K))) q) :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) q).map_isIso
        ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (e.inv.app (op K)))
    exact (ConcreteCategory.isIso_iff_bijective _).mp h3
  have h4 := hQI _ _ (CompactCech.moduleKArrow e.inv) hiso i
  exact ⟨((LinearEquiv.ofBijective (CompactCech.augment F i) (hcomp i).1) ≪≫ₗ
      (LinearEquiv.ofBijective
        (CompactCech.coefficient (CompactCech.truncArrow F) i) (hcomp i).2.1) ≪≫ₗ
      (LinearEquiv.ofBijective (CompactCech.coefficient u i) hu).symm ≪≫ₗ
      (LinearEquiv.ofBijective
        (CompactCech.coefficient (CompactCech.moduleKArrow e.inv) i) h4)).toModuleIso⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention
