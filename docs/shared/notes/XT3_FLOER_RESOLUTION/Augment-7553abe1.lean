import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Labels
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Restriction
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset

/-! Pardon §7.3, Definition 7.5.3 (iii). Assembly of augmentation data.
Represent the fundamental class by choosing a cycle once per label. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace ImplicitAtlas.Full.FA.ResolutionExistence
open ResolutionPullback SystemLift
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

open VA VA.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion

section Closed
variable {X Y S ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
  [T2Space Y] [PartialOrder S] [Fintype S] [DecidableEq ι] [DecidableEq κ]
  [Fintype κ] {L : GA.Labels.{0,0} ι} {d : ℤ}
theorem closed_range (SA : StratifiedAtlas Y S κ d) (hv : ClosedStratumValid SA)
    (s : S) {F : GA.PreAtlas X L} {f : ι → κ}
    {r : X → Y → Prop} {h : ∀ I, F.charts.space I ≃ₜ SA.atlas.charts.space (I.image f)}
    (hr : IsRestriction F SA.atlas.toPre f r h)
    (hU : Covers F Set.univ) :
    GA.RestrictionValid (closedAtlas SA hv s) (Set.range f) :=
  (GA.restrictionIffSubatlas _ _).2 (covers_closed SA s
    (covers_image hr hU (fun i _ => Set.mem_range_self i)))
end Closed

section Seeds

variable (R : Type) [CommRing R]

theorem choose_vector (l : IndexLabel) (hu : GA.UnitsAt (Resolution.unitLabels l) R) :
    Nonempty (AugmentedFlow.VectorCycle R (Resolution.unitLabels l) Finset.univ) := by
  let L := Resolution.unitLabels l
  let I : Finset Unit := Finset.univ
  let K := vectorChains R L I
  let d := GA.dimE L I
  obtain ⟨x, hx, _⟩ := (UniversalFunctional.vectorClass R _ L I hu).1
  obtain ⟨z, hz⟩ := UniversalFunctional.VectorClassImpl.exists_rep R K d x
  let e := CycleProduct.topEquiv R K d
  let v := e.symm ((K.iCycles d).hom z)
  have he : e v = (K.iCycles d).hom z := e.apply_symm_apply _
  refine ⟨⟨v, (CycleProduct.topEquiv_closed R K d v).mpr ?_, z, he.symm, ?_⟩⟩
  · intro j
    change (K.d d j).hom (e v) = 0
    rw [he]
    exact UniversalFunctional.VectorClassImpl.iCycles_d_apply R K d z j
  · change IsVectorFundamental R L I ((K.homologyπ d).hom z)
    rw [hz]
    exact hx

def vector (l : IndexLabel) (hu : GA.UnitsAt (Resolution.unitLabels l) R) :=
  Classical.choice (choose_vector R l hu)

theorem vector_eq {l m : IndexLabel} (hl : GA.UnitsAt (Resolution.unitLabels l) R)
    (hm : GA.UnitsAt (Resolution.unitLabels m) R) (e : l = m) :
    HEq (vector R l hl).val (vector R m hm).val := by
  subst e
  rfl
end Seeds

variable (B : ∀ t, Set (A.index t)) (hB : ∀ t, Good A t (B t))
  {R : Type} [CommRing R] (hu : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R)

def lab (hB : ∀ t, Good A t (B t)) (t : FlowTriple P) (a : ↥(B t)) :=
  seedLabel A t ((hB t).1 _ a.2) a.1

include hu in
theorem lab_units (hB : ∀ t, Good A t (B t)) (t : FlowTriple P) (a : ↥(B t)) :
    GA.UnitsAt (Resolution.unitLabels (lab A B hB t a)) R :=
  fun _ => hu t _ (topIdx A t ((hB t).1 _ a.2) a.1)

def aug (hB : ∀ t, Good A t (B t)) (hu : ∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R)
    [∀ t, Finite ↥(B t)] : AugmentedFlow.AugmentationData (smallA A B hB) R where
  ident := smallIdent A B hB
  valid t u := fun s => VirtualCycle.Strata.cl_valid _ s
  units t u := fun i => hu t u (inc A B t u i)
  restrValid t s u v hs h :=
    closed_range _ _ _ ((smallIdent A B hB).restr_isRestriction t v u h)
      (covers_closed _ _ (GA.isSubatlas_univ _))
  faceValid d s u h :=
    closed_range _ _ _ ((smallIdent A B hB).face_isRestriction d u)
      (GA.isSubatlas_univ _)
  baseLabel := lab A B hB
  baseLabel_spec t u c := all_agree A t u (inc A B t u c) ((hB _).1 _ c.2.2)
  seed t a := vector R _ (lab_units A B hu hB t a)

end ImplicitAtlas.Full.FA.ResolutionExistence
end
