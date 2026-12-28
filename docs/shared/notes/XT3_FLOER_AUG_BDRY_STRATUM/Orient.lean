import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Transport
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Orientable

/-!
# Local orientability of the closed stratum atlases of the resolution
-/

noncomputable section

open CategoryTheory
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

section Transport

variable {Z S μ κ : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [PartialOrder S]
  [Fintype S] [DecidableEq μ] [Fintype μ] [DecidableEq κ] {d : ℤ}
  (SA : StratifiedAtlas Z S μ d) (pA : GA.Atlas Z κ d) (f : μ → κ)
  (hc : ∀ I : Finset μ, SA.atlas.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hr : IsRestriction SA.atlas.toPre pA.toPre f (fun x y => x = y) hc)

/-- A subatlas is a restriction of the ambient atlas to the image of the index map. -/
theorem isR_whole : IsRestriction SA.atlas.toPre
    (pA.restrict (Set.range f) (hv' SA pA f hc hr)).toPre (ridx SA pA f hc hr)
    (fun x y => y = Homeomorph.refl Z x)
    (fun I => (hc I).trans (castSp pA (upS SA pA f hc hr I).symm)) := by
  have hr' := hr
  obtain ⟨_, hlab, hact, hcoord, hfoot, hreg, hbd, hF, _, _, _⟩ := hr'
  refine ⟨(ridx SA pA f hc hr).injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact hlab a
  · intro I c c' hcc y
    have e := upS SA pA f hc hr I
    let c'' : GA.Gamma pA.lab (I.image f) :=
      fun b => GA.gammaUp c' ⟨b.1, e.symm ▸ b.2⟩
    have h'' : ∀ a : ↥I, HEq (c'' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (c a) :=
      fun a => hcc a
    have h1 := hact I c c'' h'' y
    change castSp pA e.symm (hc I (SA.atlas.charts.act I c y)) =
      pA.charts.act (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
        (GA.gammaUp c') (castSp pA e.symm (hc I y))
    refine (congrArg (castSp pA e.symm) h1).trans ?_
    exact castSp_act pA e.symm c'' (GA.gammaUp c') (fun _ _ _ => rfl) _
  · intro I a y
    have e := upS SA pA f hc hr I
    have hm : f a.1 ∈ I.image f := Finset.mem_image_of_mem f a.2
    exact (castSp_coord pA e.symm (f a.1) hm (e.symm ▸ hm) (hc I y)).trans
      (hcoord I a y)
  · intro I J hIJ y
    change y ∈ SA.atlas.charts.foot I J ↔
      castSp pA (upS SA pA f hc hr I).symm (hc I y) ∈ pA.charts.foot
        (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
        (GA.upSet (Set.range f) (J.image (ridx SA pA f hc hr)))
    rw [castSp_foot pA (upS SA pA f hc hr I).symm (upS SA pA f hc hr J).symm]
    exact hfoot I J hIJ y
  · intro I y
    change y ∈ SA.atlas.charts.reg I ↔
      castSp pA (upS SA pA f hc hr I).symm (hc I y) ∈
        pA.charts.reg (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
    rw [castSp_reg pA (upS SA pA f hc hr I).symm]
    exact hreg I y
  · intro I y
    change y ∈ SA.atlas.charts.bd I ↔
      castSp pA (upS SA pA f hc hr I).symm (hc I y) ∈
        pA.charts.bd (GA.upSet (Set.range f) (I.image (ridx SA pA f hc hr)))
    rw [castSp_bd pA (upS SA pA f hc hr I).symm]
    exact hbd I y
  · intro I J y x
    refine (hF I J y x).trans ?_
    refine Iff.trans ?_ (GA.foot_restrict_iff pA.transitions _ _ _ _).symm
    exact (castSp_Foot pA (upS SA pA f hc hr I).symm (upS SA pA f hc hr J).symm
      (hc J y) (hc I x)).symm
  · exact fun x => ⟨x, rfl⟩
  · exact fun y => ⟨y, rfl⟩
  · intro x y hy
    have e : y = x := hy
    rw [e]
    change HEq (castSp pA (upS SA pA f hc hr ∅).symm (hc ∅ (SA.atlas.base x))) (pA.base x)
    exact (castSp_heq pA _ _).trans (base_heq SA pA f hc hr x)

include hc hr in
theorem locallyOrientable_of_sub (hlo : GA.LocallyOrientable pA) :
    GA.LocallyOrientable SA.atlas :=
  (GA.locallyOrientableOver_int_iff _).1
    (locallyOrientable_pullback (isR_whole SA pA f hc hr) rfl
      ((GA.locallyOrientableOver_int_iff _).2
        (ImplicitAtlas.Full.GA.UniversalIdent.locallyOrientable_restrict
          (hv' SA pA f hc hr) hlo)))

end Transport

/-- The atlas `A_{≥ u}` of the resolution is locally orientable. -/
theorem locallyOrientable_subB (c : GeomContext) (t : FlowTriple c.P) (u : c.F.X.Strata t) :
    GA.LocallyOrientable (c.subB.atlas t u).atlas :=
  locallyOrientable_of_sub (c.subB.atlas t u) (c.Atl.atlas t u).atlas
    (Resolution.incIdx c.e t u) (c.hc t u) (c.restriction t u) (c.ω.locallyOrientable t u)

/-- Every closed stratum atlas of the resolution is locally orientable. -/
theorem locallyOrientable_closedA (c : GeomContext) (t : FlowTriple c.P) {s u : c.F.X.Strata t}
    (h : s ≤ u) : GA.LocallyOrientable (closedA c.data t h) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.closed_orientable
    (c.subB.atlas t u) (c.data.valid t u) (locallyOrientable_subB c t u) ⟨s, h⟩

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
