import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict

/-!
Pardon, arXiv:1309.2370v6, Lemma 5.2.2: the shrinking of a subatlas induced by a shrinking of the
atlas, and the comparison of the maps of chart lines of the subatlases with those of the ambient
atlases.
-/
open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem shrinkAssembly_homologyMap_heq {R : Type} [CommRing R]
    {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) {n m : ℕ} (h : n = m)
    (a : K.homology n) (b : K.homology m) (hab : HEq a b) :
    HEq ((HomologicalComplex.homologyMap φ n).hom a)
      ((HomologicalComplex.homologyMap φ m).hom b) := by
  subst h
  rw [eq_of_heq hab]

theorem shrinkAssembly_eqToHom_heq {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N)
    (a : M) : HEq ((eqToHom h).hom a) a := by
  subst h
  rfl

theorem shrinkAssembly_symm_heq {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N)
    (z : N) : HEq ((eqToIso h).toLinearEquiv.symm z) z := by
  subst h
  rfl

section Atlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (R : Type) [CommRing R]

/-- The map of chart lines of two subatlases is the map of chart lines of the ambient
atlases: the two differ only in how the degree of the line is written. -/
theorem shrinkAssembly_chartPush_heq (A' A : GA.Atlas X ι d) (S : Set ι)
    (hv' : GA.RestrictionValid A' S) (hv : GA.RestrictionValid A S) (I : Finset ↥S)
    (g : C((A'.restrict S hv').Regular I, (A.restrict S hv).Regular I))
    (inj : Function.Injective g)
    (hbd : ∀ y, y.val ∈ (A'.restrict S hv').charts.bd I ↔ (g y).val ∈ (A.restrict S hv).charts.bd I)
    (hn : GA.regDim (A'.restrict S hv') I = GA.regDim (A.restrict S hv) I)
    (hn' : GA.regDim A' (GA.upSet S I) = GA.regDim A (GA.upSet S I))
    (y : (A'.restrict S hv').Regular I)
    (a : GA.chartLine (A'.restrict S hv') I y R) (b : GA.chartLine A' (GA.upSet S I) y R)
    (hab : HEq a b) :
    HEq (chartPush (A'.restrict S hv') (A.restrict S hv) R I g inj hbd hn y a)
      (chartPush A' A R (GA.upSet S I) g inj hbd hn' y b) := by
  have e1 : GA.regDim (A'.restrict S hv') I = GA.regDim A' (GA.upSet S I) :=
    regDim_restrict A' S hv' I
  by_cases hy : y.val ∈ A'.charts.bd (GA.upSet S I)
  · have hy0 : y.val ∈ (A'.restrict S hv').charts.bd I := hy
    unfold chartPush
    rw [dif_pos hy0, dif_pos hy]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (shrinkAssembly_eqToHom_heq _ _).trans ((shrinkAssembly_eqToHom_heq _ _).trans
      (HEq.trans ?_ ((shrinkAssembly_eqToHom_heq _ _).trans
        (shrinkAssembly_eqToHom_heq _ _)).symm))
    refine shrinkAssembly_homologyMap_heq _ (congrArg (· - 1) e1) _ _ ?_
    exact (shrinkAssembly_eqToHom_heq _ _).trans
      (hab.trans (shrinkAssembly_eqToHom_heq _ _).symm)
  · have hy0 : ¬ y.val ∈ (A'.restrict S hv').charts.bd I := hy
    unfold chartPush
    rw [dif_neg hy0, dif_neg hy]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (shrinkAssembly_eqToHom_heq _ _).trans ((shrinkAssembly_eqToHom_heq _ _).trans
      (HEq.trans ?_ ((shrinkAssembly_eqToHom_heq _ _).trans
        (shrinkAssembly_eqToHom_heq _ _)).symm))
    refine shrinkAssembly_homologyMap_heq _ e1 _ _ ?_
    exact (shrinkAssembly_eqToHom_heq _ _).trans
      (hab.trans (shrinkAssembly_eqToHom_heq _ _).symm)

/-- The shrinking of the subatlas induced by a shrinking of the atlas. -/
def shrinkAssemblyShrinking (A : GA.Atlas X ι d) (S : Set ι) (hv : GA.RestrictionValid A S)
    (Sh : GA.Shrinking A) : GA.Shrinking (A.restrict S hv) where
  space I := Sh.space (GA.upSet S I)
  space_open I := Sh.space_open _
  space_act I g x hx := Sh.space_act (GA.upSet S I) (GA.gammaUp g) x hx
  space_empty := Sh.space_empty
  foot I J := Sh.foot (GA.upSet S I) (GA.upSet S J)
  foot_open I J h := Sh.foot_open _ _ (GA.upSet_subset h)
  foot_sub I J := Sh.foot_sub _ _
  foot_act I J h g x hx := Sh.foot_act _ _ (GA.upSet_subset h) (GA.gammaUp g) x hx
  reg I := Sh.reg (GA.upSet S I)
  reg_sub I := Sh.reg_sub _
  reg_act I g x hx := Sh.reg_act _ (GA.gammaUp g) x hx
  maps_to I J h y hy := Sh.maps_to (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset h)
    (Homeomorph.setCongr (GA.extraZero_restrict A.charts I J) y) hy
  surj I J h x hx := by
    obtain ⟨y, hy, hpsi⟩ :=
      Sh.surj (GA.upSet S I) (GA.upSet S J) (GA.upSet_subset h) x hx
    exact ⟨(Homeomorph.setCongr (GA.extraZero_restrict A.charts I J)).symm y, hy, hpsi⟩

end Atlas

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
end
