import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SheafFilt
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Orientable
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
/-!
# The stratified virtual cochains are a pure homotopy `K`-sheaf

Pardon, arXiv:1309.2370v6, proof of Proposition 6.2.3: filtering the total complex by the strata
(an up-closed family of strata is a subcomplex) the graded pieces are the relative virtual cochains
of the closed strata, pushed forward to `X`, so `C_vir(-, S; A)` is a pure homotopy `K`-sheaf.
-/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof


variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
variable (hA : CoboundaryAnticommute SA)

/-! ## Purity -/

/-- The last step of the filtration is the whole complex. -/
def stageTop : KArrow (stageK SA hv R h hA (Fintype.card S)) (stratumK SA hv R h hA) where
  app K :=
    { f := fun q => ModuleCat.ofHom (stageSub SA hv R h (Fintype.card S) K q).subtype
      comm' := fun i k hik => by
        rw [ComplexShape.up_Rel] at hik
        subst hik
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (((stratumTotal SA hv R h K hA).d i (i+1)).hom) x.val =
          (((stageC SA hv R h hA (Fintype.card S) K).d i (i+1)).hom x).val
        rw [stratumTotal_d, stageC_d]
        rfl }
  naturality K L hKL := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

theorem stageTop_iso : objectwiseIso (stageTop SA hv R h hA) := by
  intro K q
  have e : ∀ i, IsIso (((stageTop SA hv R h hA).app K).f i) := fun i => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun a b hab => Subtype.ext hab, fun y => ?_⟩
    refine ⟨⟨y, fun s hs => ?_⟩, rfl⟩
    exact absurd hs (by omega)
  haveI : IsIso ((stageTop SA hv R h hA).app K) := by
    haveI : ∀ i, IsIso (((stageTop SA hv R h hA).app K).f i) := e
    exact HomologicalComplex.Hom.isIso_of_components ((stageTop SA hv R h hA).app K)
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap ((stageTop SA hv R h hA).app K) q)).1 inferInstance

theorem acyclicAt_stratumK_of_stage (K : KSet X) (q : ℤ)
    (hq : AcyclicAt ((stageK SA hv R h hA (Fintype.card S)).obj K) q) :
    AcyclicAt ((stratumK SA hv R h hA).obj K) q := by
  haveI := subsingleton_of_ex (C := (stageK SA hv R h hA (Fintype.card S)).obj K) q hq
  have hb := stageTop_iso SA hv R h hA K q
  haveI : Subsingleton (((stratumK SA hv R h hA).obj K).homology q) := hb.2.subsingleton
  exact ex_of_subsingleton (C := (stratumK SA hv R h hA).obj K) q

variable (hlo : GA.LocallyOrientable SA.atlas)

include hlo in
theorem pureK_virtualRel_closed (s : S) : pureK (virtualRel (closedAtlas SA hv s) R h) := by
  have hc := closed_orientable SA hv hlo s
  exact (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
    ↥(closedStratum SA.baseStrata s) ι (SA.baseStrata.dim s) (closedAtlas SA hv s) R h hc).2.1

include hlo in
theorem pureK_virtualAbs_closed (s : S) : pureK (virtualAbs (closedAtlas SA hv s) R h) := by
  have hc := closed_orientable SA hv hlo s
  exact (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
    ↥(closedStratum SA.baseStrata s) ι (SA.baseStrata.dim s) (closedAtlas SA hv s) R h hc).1

include hlo in
theorem pureK_gradedK (s : S) : pureK (gradedK SA hv R h s) :=
  pureK_pushK _ _ (pureK_virtualRel_closed SA hv R h hlo s)

include hlo in
/-- **`C_vir(-, S; A)` is a pure homotopy `K`-sheaf.** -/
theorem pureK_stratumK : pureK (stratumK SA hv R h hA) := by
  have hg := pureK_gradedK SA hv R h hlo
  refine ⟨?_, fun x i hi => ?_, fun x => ?_⟩
  · have h1 : homK (stageK SA hv R h hA (Fintype.card S)) :=
      (ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)).2.2
        (stratumFiltration SA hv R h hA) (fun j => (hg _).1)
    have h2 := (ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)).1 (stageTop SA hv R h hA)
      (stageTop_iso SA hv R h hA)
    exact ⟨h2.1.1 h1.1, h2.2.1.1 h1.2.1, h2.2.2.1 h1.2.2⟩
  · have hs : AcyclicAt ((stageK SA hv R h hA (Fintype.card S)).obj
        ⟨{x}, isCompact_singleton⟩) i := by
      refine acyclicAt_filtration (stratumFiltration SA hv R h hA) _ _ (fun j => ?_)
      have hj : Fintype.card S - 1 - j.val < Fintype.card S := by have := j.isLt; omega
      let s0 : S := atRank ⟨Fintype.card S - 1 - j.val, hj⟩
      haveI : Subsingleton (((gradedK SA hv R h s0).obj ⟨{x}, isCompact_singleton⟩).homology i) :=
        (hg s0).2.1 x i hi
      exact ex_of_subsingleton (C := (gradedK SA hv R h s0).obj ⟨{x}, isCompact_singleton⟩) i
    exact subsingleton_of_ex (C := (stratumK SA hv R h hA).obj ⟨{x}, isCompact_singleton⟩) i
      (acyclicAt_stratumK_of_stage SA hv R h hA _ i hs)
  · have hw : ∀ s : S, ∃ (U : Set X) (N : ℤ), IsOpen U ∧ x ∈ U ∧
        ∀ K : KSet X, K.1 ⊆ U → ∀ i : ℤ, i ≤ N →
          Subsingleton (((gradedK SA hv R h s).obj K).homology i) := fun s => (hg s).2.2 x
    choose U N hU hxU hN using hw
    obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ s, M ≤ N s := by
      obtain ⟨M, hM⟩ := (Set.finite_range N).bddBelow
      exact ⟨M, fun s => hM ⟨s, rfl⟩⟩
    refine ⟨⋂ s, U s, M, isOpen_iInter_of_finite hU, Set.mem_iInter.2 hxU, fun K hK i hi => ?_⟩
    have hs : AcyclicAt ((stageK SA hv R h hA (Fintype.card S)).obj K) i := by
      refine acyclicAt_filtration (stratumFiltration SA hv R h hA) _ _ (fun j => ?_)
      have hj : Fintype.card S - 1 - j.val < Fintype.card S := by have := j.isLt; omega
      let s0 : S := atRank ⟨Fintype.card S - 1 - j.val, hj⟩
      haveI := hN s0 K (hK.trans (Set.iInter_subset _ _)) i (hi.trans (hM _))
      exact ex_of_subsingleton (C := (gradedK SA hv R h s0).obj K) i
    exact subsingleton_of_ex (C := (stratumK SA hv R h hA).obj K) i
      (acyclicAt_stratumK_of_stage SA hv R h hA _ i hs)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
