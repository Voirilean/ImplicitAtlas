import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Points
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry

/-! The diagonal slices of the closed strata, their maps into each other and into the whole
space, and compatibility of the slice maps with the pushforwards of the stratified complex. -/

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
  (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)

/-- The slice of the closed stratum `s`. -/
abbrev slS (s : S) := SliceSpace (closedAtlas SA hv s) I

/-- Slices of closed strata include into each other. -/
def sliceIncl {s t : S} (hst : s ≤ t) : C(slS SA hv I s, slS SA hv I t) where
  toFun p := (⟨⟨p.1.val.val, le_trans p.1.val.property hst⟩, p.1.property⟩, p.2)
  continuous_toFun := Continuous.prod_mk
    (Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)) _) _)
    continuous_snd

/-- The slice of a closed stratum includes into the slice of the whole space. -/
def sliceInclTop (s : S) : C(slS SA hv I s, SliceSpace SA.atlas I) where
  toFun p := (⟨p.1.val.val, p.1.property⟩, p.2)
  continuous_toFun := Continuous.prod_mk
    (Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst)) _)
    continuous_snd

theorem sliceMap_incl {s t : S} (hst : s ≤ t) (p : slS SA hv I s) :
    sliceMap (closedAtlas SA hv t) I (sliceIncl SA hv I hst p) =
      inclStratum SA hv I I hst (sliceMap (closedAtlas SA hv s) I p) := rfl

theorem sliceMap_inclTop (s : S) (p : slS SA hv I s) :
    sliceMap SA.atlas I (sliceInclTop SA hv I s p) =
      incl SA hv I I s (sliceMap (closedAtlas SA hv s) I p) := rfl

theorem sliceAct_incl {s t : S} (hst : s ≤ t) (g : GA.Gamma SA.atlas.lab Finset.univ)
    (p : slS SA hv I s) :
    sliceAct (closedAtlas SA hv t) I g (sliceIncl SA hv I hst p) =
      sliceIncl SA hv I hst (sliceAct (closedAtlas SA hv s) I g p) := rfl

theorem sliceAct_inclTop (s : S) (g : GA.Gamma SA.atlas.lab Finset.univ) (p : slS SA hv I s) :
    sliceAct SA.atlas I g (sliceInclTop SA hv I s p) =
      sliceInclTop SA hv I s (sliceAct (closedAtlas SA hv s) I g p) := rfl

theorem mem_sliceSupport_incl {s t : S} (hst : s ≤ t) (p : slS SA hv I s) :
    sliceIncl SA hv I hst p ∈ sliceSupport (closedAtlas SA hv t) I (closedK SA K t) ↔
      p ∈ sliceSupport (closedAtlas SA hv s) I (closedK SA K s) :=
  mem_supp_inclStratum SA hv I I hst K (sliceMap (closedAtlas SA hv s) I p)

theorem mem_sliceSupport_inclTop (s : S) (p : slS SA hv I s) :
    p ∈ sliceSupport (closedAtlas SA hv s) I (closedK SA K s) ↔
      sliceInclTop SA hv I s p ∈ sliceSupport SA.atlas I K :=
  mem_supp_incl SA hv I I s K _

/-- Relative slice pushforward between closed strata. -/
def rawSlicePush {s t : S} (hst : s ≤ t) :
    HA.singularPair R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ ⟶
      HA.singularPair R (sliceSupport (closedAtlas SA hv t) I (closedK SA K t))ᶜ :=
  HA.pairMap R _ _ (sliceIncl SA hv I hst)
    (fun p hp hq => hp ((mem_sliceSupport_incl SA hv I K hst p).1 hq))

theorem rawSlicePush_equivariant {s t : S} (hst : s ≤ t)
    (g : GA.Gamma SA.atlas.lab Finset.univ) :
    sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s) g ≫ rawSlicePush SA hv I R K hst =
      rawSlicePush SA hv I R K hst ≫ sliceChainAct (closedAtlas SA hv t) R I (closedK SA K t) g := by
  unfold rawSlicePush sliceChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

/-- Invariant slice pushforward between closed strata. -/
def slPush {s t : S} (hst : s ≤ t) :
    sliceChains (closedAtlas SA hv s) R I (closedK SA K s) ⟶
      sliceChains (closedAtlas SA hv t) R I (closedK SA K t) :=
  fixedMap R SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s))
    _ (sliceChainAct (closedAtlas SA hv t) R I (closedK SA K t))
    (rawSlicePush SA hv I R K hst) (rawSlicePush_equivariant SA hv I R K hst)

theorem slPush_slice {s t : S} (hst : s ≤ t) :
    slPush SA hv I R K hst ≫ sliceChainMap (closedAtlas SA hv t) R I (closedK SA K t) =
      sliceChainMap (closedAtlas SA hv s) R I (closedK SA K s) ≫
        fixStratum SA hv I I R K hst := by
  unfold slPush sliceChainMap fixStratum
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawSlicePush sliceRawMap rawStratum
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => sliceMap_incl SA hv I hst p

/-! ## Top strata -/

variable {s : S} (w : StratumWeight SA s)

/-- The weight of a top stratum, read on its slice. -/
def sliceWeight : slS SA hv I s → R :=
  fun p => onDeform SA hv R w I I (sliceMap (closedAtlas SA hv s) I p)

theorem sliceWeight_lc : IsLocallyConstant (sliceWeight SA hv I R w) :=
  (onDeform_lc SA hv R w I I).comp_continuous (sliceMap (closedAtlas SA hv s) I).continuous

theorem sliceWeight_inv (g : GA.Gamma SA.atlas.lab Finset.univ) (p : slS SA hv I s) :
    sliceWeight SA hv I R w (sliceAct (closedAtlas SA hv s) I g p) =
      sliceWeight SA hv I R w p := by
  unfold sliceWeight
  rw [sliceMap_equivariant]
  exact onDeform_inv SA hv R w I I g _

def rawSliceTop :
    HA.singularPair R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ ⟶
      HA.singularPair R (sliceSupport SA.atlas I K)ᶜ :=
  weightedPush _ _ (sliceInclTop SA hv I s)
    (fun p hp hq => hp ((mem_sliceSupport_inclTop SA hv I K s p).2 hq))
    (sliceWeight SA hv I R w) (sliceWeight_lc SA hv I R w)

theorem rawSliceTop_equivariant (g : GA.Gamma SA.atlas.lab Finset.univ) :
    sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s) g ≫ rawSliceTop SA hv I R K w =
      rawSliceTop SA hv I R K w ≫ sliceChainAct SA.atlas R I K g :=
  weightedPush_equivariant _ _ (sliceInclTop SA hv I s) _ _ (sliceWeight_lc SA hv I R w)
    (sliceAct (closedAtlas SA hv s) I g) _ (sliceAct SA.atlas I g) _
    (fun p => (sliceAct_inclTop SA hv I s g p).symm) (sliceWeight_inv SA hv I R w g)

/-- Invariant weighted slice pushforward to the whole space. -/
def slTop : sliceChains (closedAtlas SA hv s) R I (closedK SA K s) ⟶ sliceChains SA.atlas R I K :=
  fixedMap R SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s))
    _ (sliceChainAct SA.atlas R I K) (rawSliceTop SA hv I R K w)
    (rawSliceTop_equivariant SA hv I R K w)

/-- A weighted pushforward commutes with compatible maps of pairs. -/
theorem weight_square {Y B C D : Type} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (A : Set Y) (Bs : Set B) (Cs : Set C) (Ds : Set D)
    (f : C(Y,B)) (hf : Set.MapsTo f A Bs) (g : C(B,C)) (hg : Set.MapsTo g Bs Cs)
    (φ : C(Y,D)) (hφ : Set.MapsTo φ A Ds) (ψ : C(D,C)) (hψ : Set.MapsTo ψ Ds Cs)
    (c : Y → R) (hc : IsLocallyConstant c) (c' : D → R) (hc' : IsLocallyConstant c')
    (hcc : ∀ y, c' (φ y) = c y) (hsq : ∀ y, g (f y) = ψ (φ y)) :
    weightedPush A Bs f hf c hc ≫ HA.pairMap R Bs Cs g hg =
      HA.pairMap R A Ds φ hφ ≫ weightedPush Ds Cs ψ hψ c' hc' := by
  unfold weightedPush
  rw [Category.assoc, HA.pairMap_comp, ← Category.assoc,
    ← weightPair_natural A Ds φ hφ c hc c' hc' hcc, Category.assoc, HA.pairMap_comp]
  exact congrArg _ (RelativePartial.pairCongr hsq)

theorem rawSliceTop_slice :
    rawSliceTop SA hv I R K w ≫ sliceRawMap SA.atlas R I K =
      sliceRawMap (closedAtlas SA hv s) R I (closedK SA K s) ≫
        rawTop SA hv I I R K s (onDeform SA hv R w I I) (onDeform_lc SA hv R w I I) := by
  unfold rawSliceTop sliceRawMap rawTop
  exact weight_square R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ
    (sliceSupport SA.atlas I K)ᶜ (supp SA.atlas I I K)ᶜ
    (supp (closedAtlas SA hv s) I I (closedK SA K s))ᶜ
    (sliceInclTop SA hv I s) _ (sliceMap SA.atlas I) (fun _ hm h => hm h)
    (sliceMap (closedAtlas SA hv s) I) (fun _ hm h => hm h) (incl SA hv I I s) _
    (sliceWeight SA hv I R w) (sliceWeight_lc SA hv I R w) (onDeform SA hv R w I I)
    (onDeform_lc SA hv R w I I) (fun _ => rfl) (fun p => sliceMap_inclTop SA hv I s p)

theorem slTop_slice :
    slTop SA hv I R K w ≫ sliceChainMap SA.atlas R I K =
      sliceChainMap (closedAtlas SA hv s) R I (closedK SA K s) ≫
        fixTop SA hv I I R K s (onDeform SA hv R w I I) (onDeform_lc SA hv R w I I)
          (fun g p => onDeform_inv SA hv R w I I g p) := by
  unfold slTop sliceChainMap fixTop
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  exact rawSliceTop_slice SA hv I R K w

/-! ## Boundary strata of the whole space -/

def sliceInclBdy (hs : s ∈ SA.baseStrata.boundary) :
    C(slS SA hv I s, BoundarySliceSpace SA.atlas I) where
  toFun p := (⟨⟨p.1.val.val, p.1.property⟩, mem_bd_of_boundary SA I hs _ p.1.val.property⟩, p.2)
  continuous_toFun := Continuous.prod_mk
    (Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst)) _) _)
    continuous_snd

theorem boundarySliceMap_inclBdy (hs : s ∈ SA.baseStrata.boundary) (p : slS SA hv I s) :
    boundarySliceMap SA.atlas I (sliceInclBdy SA hv I hs p) =
      inclBoundary SA hv I I hs (sliceMap (closedAtlas SA hv s) I p) := rfl

def rawSliceBdy (hs : s ∈ SA.baseStrata.boundary) :
    HA.singularPair R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ ⟶
      HA.singularPair R (boundarySliceSupport SA.atlas I K)ᶜ :=
  weightedPush _ _ (sliceInclBdy SA hv I hs)
    (fun p hp hq => hp ((mem_sliceSupport_inclTop SA hv I K s p).2 hq))
    (sliceWeight SA hv I R w) (sliceWeight_lc SA hv I R w)

theorem rawSliceBdy_equivariant (hs : s ∈ SA.baseStrata.boundary)
    (g : GA.Gamma SA.atlas.lab Finset.univ) :
    sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s) g ≫ rawSliceBdy SA hv I R K w hs =
      rawSliceBdy SA hv I R K w hs ≫ boundarySliceChainAct SA.atlas R I K g :=
  weightedPush_equivariant _ _ (sliceInclBdy SA hv I hs) _ _ (sliceWeight_lc SA hv I R w)
    (sliceAct (closedAtlas SA hv s) I g) _ (boundarySliceAct SA.atlas I g) _
    (fun _ => rfl) (sliceWeight_inv SA hv I R w g)

/-- Invariant weighted slice pushforward to the boundary of the whole space. -/
def slBdy (hs : s ∈ SA.baseStrata.boundary) :
    sliceChains (closedAtlas SA hv s) R I (closedK SA K s) ⟶ boundarySliceChains SA.atlas R I K :=
  fixedMap R SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s))
    _ (boundarySliceChainAct SA.atlas R I K) (rawSliceBdy SA hv I R K w hs)
    (rawSliceBdy_equivariant SA hv I R K w hs)

theorem rawSliceBdy_slice (hs : s ∈ SA.baseStrata.boundary) :
    rawSliceBdy SA hv I R K w hs ≫ boundarySliceRawMap SA.atlas R I K =
      sliceRawMap (closedAtlas SA hv s) R I (closedK SA K s) ≫
        rawBdy SA hv I I R K hs (onDeform SA hv R w I I) (onDeform_lc SA hv R w I I) := by
  unfold rawSliceBdy boundarySliceRawMap sliceRawMap rawBdy
  exact weight_square R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ
    (boundarySliceSupport SA.atlas I K)ᶜ (boundarySupport SA.atlas I I K)ᶜ
    (supp (closedAtlas SA hv s) I I (closedK SA K s))ᶜ
    (sliceInclBdy SA hv I hs) _ (boundarySliceMap SA.atlas I) (fun _ hm h => hm h)
    (sliceMap (closedAtlas SA hv s) I) (fun _ hm h => hm h) (inclBoundary SA hv I I hs) _
    (sliceWeight SA hv I R w) (sliceWeight_lc SA hv I R w) (onDeform SA hv R w I I)
    (onDeform_lc SA hv R w I I) (fun _ => rfl) (fun p => boundarySliceMap_inclBdy SA hv I hs p)

theorem slBdy_slice (hs : s ∈ SA.baseStrata.boundary) :
    slBdy SA hv I R K w hs ≫ boundarySliceChainMap SA.atlas R I K =
      sliceChainMap (closedAtlas SA hv s) R I (closedK SA K s) ≫
        fixBdy SA hv I I R K hs (onDeform SA hv R w I I) (onDeform_lc SA hv R w I I)
          (fun g p => onDeform_inv SA hv R w I I g p) := by
  unfold slBdy sliceChainMap boundarySliceChainMap fixBdy
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  exact rawSliceBdy_slice SA hv I R K w hs

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
