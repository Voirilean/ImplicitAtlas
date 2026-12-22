import Mathlib
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Specs.Full.GA.Atlas
import ImplicitAtlas.Specs.Full.GA.Restriction

/-!
# Section implicit atlases (card SA06A)

Pardon, arXiv:1309.2370v6, §5.3, Definition 5.3.1 and (5.3.1)–(5.3.2), pp. 43–44, together with the
inputs used in the proof of Proposition 5.3.4 (p. 45).

* `ThickeningDatum IB r E`: a thickening datum `(V_α, E_α, λ_α)` over a base with model with corners
  `IB`; `E_α = ℝ^dim` (a set of representatives of the finite dimensional spaces) and `λ_α` is
  normalised to vanish off `V_α`, so data agree exactly when the bundle maps over `V_α` agree.
* `sectionGAAtlas`: the `GA.Atlas` of a valid section atlas; `AllDataAtlasValid`, `allDataAtlas`:
  the atlas indexed by *all* thickening data; `SectionDataAtlas` keeps the local data.
* `SectionSmoothStructure`: a `GA.Atlas.SmoothStructure` whose charts make `X_I^reg` immersed in
  `B × E_I`.
* Boundary version: `famSpace`, `famCharts` (with `bd`), `famPre`, `jointLinearization` (5.3.2),
  `famRegular`, `BoundaryAtlasValidClaim`, `boundaryAtlas`.
* Comparisons: reindexing of families (`reindexSpace`) and the embedding of data into `B × [0,1]`
  (`cylinderDatum`, `cylinderSpaceMap`).

Every unproved assertion is a `Prop` definition; nothing is assumed.
-/

open Bundle
open scoped Manifold ContDiff Topology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.SA

/-! ## Thickening data -/

section Datum

variable {B : Type} [TopologicalSpace B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] (r : ℕ)
  (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E]

/-- A thickening datum of Definition 5.3.1. -/
structure ThickeningDatum where
  /-- The rank of the obstruction space `E_α = ℝ^dim`. -/
  dim : ℕ
  /-- The open set `V_α`. -/
  V : Set B
  isOpen_V : IsOpen V
  /-- The bundle map `λ_α`, extended by zero off `V_α`. -/
  L : ∀ x : B, VFC.Rn dim →ₗ[ℝ] E x
  eq_zero_of_not_mem : ∀ x, x ∉ V → L x = 0
  smooth : ContMDiffOn (IB.prod 𝓘(ℝ, VFC.Rn dim)) (IB.prod 𝓘(ℝ, VFC.Rn r)) ∞
    (fun p : B × VFC.Rn dim => TotalSpace.mk' (VFC.Rn r) p.1 (L p.1 p.2)) {p | p.1 ∈ V}

/-- Thickening data form the index set of Definition 5.3.1; only finite subsets are used. -/
instance : DecidableEq (ThickeningDatum IB r E) := Classical.decEq _

end Datum

/-! ## Boundaryless base: the mainline atlas as a `GA.Atlas` -/

section Boundaryless

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] {k : ι → ℕ}

/-- The section atlas of the thickenings of `s` by `D`, in the `GA` interface (trivial covering
groups, empty boundary). -/
def sectionGAAtlas (s : VFC.Sec n r E) (D : Thickening n r E k) [CompactSpace ↥(VFC.zeros s)]
    (h : IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r)) :
    GA.Atlas ↥(VFC.zeros s) ι ((n : ℤ) - r) :=
  GA.ofTrivial (sectionAtlas s D h)

/-- The mainline thickening determined by a family of thickening data. -/
def toThickening {ι : Type} (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E) :
    Thickening n r E (fun a => (φ a).dim) where
  V a := (φ a).V
  isOpen_V a := (φ a).isOpen_V
  L a x := (φ a).L x
  smooth a := (φ a).smooth

/-- The thickening indexed by all thickening data. -/
def allThickening : Thickening n r E (fun a : ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E => a.dim) :=
  toThickening id

/-- **Definition 5.3.1** (statement): the thickenings indexed by all thickening data form an
implicit atlas of dimension `dim B - rank E` on `s⁻¹(0)`. -/
def AllDataAtlasValid (s : VFC.Sec n r E) : Prop :=
  IsAtlas (sectionCharts s (allThickening (n := n) (r := r) (E := E)))
    (sectionFootprints s allThickening) ((n : ℤ) - r)

/-- The atlas indexed by all thickening data, given the statement `AllDataAtlasValid`. -/
def allDataAtlas (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (h : AllDataAtlasValid s) :
    GA.Atlas ↥(VFC.zeros s) (ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E) ((n : ℤ) - r) :=
  sectionGAAtlas s allThickening h

/-- A section atlas together with the local thickening data that define it. -/
structure SectionDataAtlas (s : VFC.Sec n r E) (ι : Type) [DecidableEq ι] where
  datum : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E
  valid : IsAtlas (sectionCharts s (toThickening datum))
    (sectionFootprints s (toThickening datum)) ((n : ℤ) - r)

/-- The `GA` atlas of a section atlas with its data. -/
def SectionDataAtlas.toGA {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι) : GA.Atlas ↥(VFC.zeros s) ι ((n : ℤ) - r) :=
  sectionGAAtlas s (toThickening A.datum) A.valid

/-! ### Smooth structure (Definition 3.1.3) -/

section Smooth

variable (s : VFC.Sec n r E) (D : Thickening n r E k) [CompactSpace ↥(VFC.zeros s)]
  (h : IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r))

/-- The actual inclusion `X_I^reg → B × E_I`. -/
def sectionIncl (I : Finset ι) (y : (sectionGAAtlas s D h).Regular I) : B × Obs k I :=
  Subtype.val (show ↥(thickSpace s D I) from Subtype.val y)

/-- A smooth structure on the section atlas whose charts are those of the zero set of (5.3.1):
the inclusion of each regular locus into `B × E_I` is a smooth immersion. -/
structure SectionSmoothStructure where
  smooth : (sectionGAAtlas s D h).SmoothStructure
  contMDiff_incl : ∀ I : Finset ι, letI := smooth.charted I
    ContMDiff 𝓘(ℝ, (sectionGAAtlas s D h).Model I)
      (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, Obs k I)) ∞ (sectionIncl s D h I)
  injective_mfderiv : ∀ (I : Finset ι) (y : (sectionGAAtlas s D h).Regular I),
    letI := smooth.charted I
    Function.Injective (mfderiv 𝓘(ℝ, (sectionGAAtlas s D h).Model I)
      (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, Obs k I)) (sectionIncl s D h I) y)

/-- **Statement** (Definition 5.3.1, last sentence): the section atlas is a smooth atlas, with the
smooth structure of its zero sets. -/
def SectionSmoothStructureExists : Prop := Nonempty (SectionSmoothStructure s D h)

end Smooth

end Boundaryless

/-! ## Base with boundary -/

section BaseBoundary

variable {B : Type} [TopologicalSpace B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B]

/-- `∂B`: the points which every chart of the atlas sends to the frontier of the model range. -/
def baseBoundary (B : Type) [TopologicalSpace B] [ChartedSpace HB B] : Set B :=
  {x | ∀ e ∈ atlas HB B, x ∈ e.source → IB (e x) ∈ frontier (Set.range IB)}

theorem isClosed_baseBoundary : IsClosed (baseBoundary IB B) := by
  have h : (baseBoundary IB B)ᶜ =
      ⋃ e ∈ atlas HB B, e.source ∩ (fun x => IB (e x)) ⁻¹' interior (Set.range IB) := by
    ext x
    simp only [baseBoundary, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_preimage, exists_prop]
    refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [IB.isClosed_range.frontier_eq]
    simp
  rw [← isOpen_compl_iff, h]
  refine isOpen_biUnion fun e _ => ?_
  exact (IB.continuous.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source
    isOpen_interior

/-- A boundaryless model gives an empty boundary. -/
theorem baseBoundary_eq_empty (h : Set.range IB = Set.univ) : baseBoundary IB B = ∅ := by
  ext x
  refine iff_of_false (fun hx => ?_) (Set.not_mem_empty x)
  have := hx (chartAt HB x) (chart_mem_atlas HB x) (mem_chart_source HB x)
  rw [h, frontier_univ] at this
  exact this

/-- The directions at `u` along which one can move to both sides inside the model range.  At an
interior point these are all directions; on a boundary face of a half space, the tangent
directions of the face. -/
def tangentDirections (u : EB) : Set EB := {v | ∀ᶠ t in 𝓝 (0 : ℝ), u + t • v ∈ Set.range IB}

theorem tangentDirections_eq_univ {u : EB} (hu : u ∈ interior (Set.range IB)) :
    tangentDirections IB u = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  have hc : Continuous fun t : ℝ => u + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (fun t : ℝ => u + t • v) 0 ∈ interior (Set.range IB) := by simpa using hu
  filter_upwards [(isOpen_interior.preimage hc).mem_nhds h0] with t ht
  have ht' : u + t • v ∈ interior (Set.range IB) := ht
  exact interior_subset ht'

/-- The models allowed for an atlas with boundary: no boundary, or a single boundary face (a half
space).  Corners are excluded, as the local models of Definition 3.2.1 do not allow them. -/
def IsBoundaryModel : Prop :=
  Set.range IB = Set.univ ∨ ∃ ℓ : EB →L[ℝ] ℝ, ℓ ≠ 0 ∧ Set.range IB = {v | 0 ≤ ℓ v}

end BaseBoundary

section Family

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] {r : ℕ}
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E]
  {ι : Type}
  (s : ContMDiffSection IB (VFC.Rn r) ∞ E) (φ : ι → ThickeningDatum IB r E)

/-- The ranks of the obstruction spaces of a family of data. -/
abbrev famDim : ι → ℕ := fun a => (φ a).dim

/-- `X = s⁻¹(0)`. -/
def famZeros : Set B := {x | s x = 0}

/-- Left hand side of (5.3.1). -/
def famEq (I : Finset ι) (x : B) (e : Obs (famDim φ) I) : E x :=
  s x + ∑ a : ↥I, (φ a.val).L x (e a)

/-- The thickened space `X_I` of (5.3.1). -/
def famSpace (I : Finset ι) : Set (B × Obs (famDim φ) I) :=
  {p | (∀ a ∈ I, p.1 ∈ (φ a).V) ∧ famEq s φ I p.1 p.2 = 0}

/-- The footprint `U_{IJ} ⊆ X_I`. -/
def famOpen (I J : Finset ι) : Set ↥(famSpace s φ I) := {p | ∀ a ∈ J, p.val.1 ∈ (φ a).V}

theorem isOpen_famOpen (I J : Finset ι) : IsOpen (famOpen s φ I J) := by
  have h : IsOpen (⋂ a ∈ J, (φ a).V) := isOpen_biInter_finset fun a _ => (φ a).isOpen_V
  simpa only [famOpen, Set.preimage, Set.mem_iInter] using
    h.preimage (continuous_fst.comp (continuous_subtype_val (p := famSpace s φ I)))

theorem mem_famSpace_empty (x : B) :
    (x, (0 : Obs (famDim φ) ∅)) ∈ famSpace s φ ∅ ↔ x ∈ famZeros s := by
  simp [famSpace, famEq, famZeros]

/-! ### The joint linearization (5.3.2) -/

/-- The equation (5.3.1) read in the chart of `B` and the trivialization of `E` at `x`. -/
def localEquation (I : Finset ι) (x : B) (u : EB × Obs (famDim φ) I) : VFC.Rn r :=
  (trivializationAt (VFC.Rn r) E x
    (TotalSpace.mk' (VFC.Rn r) ((extChartAt IB x).symm u.1)
      (famEq s φ I ((extChartAt IB x).symm u.1) u.2))).2

/-- The joint linearization (5.3.2) at `p = (x, e)`, including the derivatives `dλ_α(·, e_α)` of
the coefficients; at boundary points the derivative is taken within the model range. -/
def jointLinearization (I : Finset ι) (p : B × Obs (famDim φ) I) :
    EB × Obs (famDim φ) I →L[ℝ] VFC.Rn r :=
  fderivWithin ℝ (localEquation s φ I p.1) (Set.range IB ×ˢ Set.univ)
    (extChartAt IB p.1 p.1, p.2)

/-- Surjectivity of (5.3.2) on the whole of `T_x B ⊕ E_I`, as printed. -/
def famRegularFull (I : Finset ι) : Set ↥(famSpace s φ I) :=
  {p | Function.Surjective (jointLinearization s φ I p.val)}

/-- The regular locus: (5.3.2) is onto already on the directions tangent to the boundary stratum
of the base point.  At interior points this is surjectivity of (5.3.2); at boundary points it is
what the half space local model of Definition 3.2.1 needs. -/
def famRegular (I : Finset ι) : Set ↥(famSpace s φ I) :=
  {p | ∀ w : VFC.Rn r, ∃ v ∈ tangentDirections IB (extChartAt IB p.val.1 p.val.1),
    ∃ e : Obs (famDim φ) I, jointLinearization s φ I p.val (v, e) = w}

theorem famRegular_subset_full (I : Finset ι) : famRegular s φ I ⊆ famRegularFull s φ I := by
  intro p hp w
  obtain ⟨v, _, e, he⟩ := hp w
  exact ⟨(v, e), he⟩

/-- At an interior point the regular locus is exactly the surjectivity locus of (5.3.2). -/
theorem mem_famRegular_iff_of_interior (I : Finset ι) (p : ↥(famSpace s φ I))
    (hp : extChartAt IB p.val.1 p.val.1 ∈ interior (Set.range IB)) :
    p ∈ famRegular s φ I ↔ Function.Surjective (jointLinearization s φ I p.val) := by
  refine ⟨fun h => famRegular_subset_full s φ I h, fun h w => ?_⟩
  obtain ⟨u, hu⟩ := h w
  refine ⟨u.1, ?_, u.2, hu⟩
  rw [tangentDirections_eq_univ IB hp]
  trivial

/-- **Statement** ((5.3.2) spelled out): the joint linearization is
`ds + ∑ dλ_α(·, e_α)` on `T_x B` plus `∑ λ_α(x, ·)` on `E_I`. -/
def LinearizationFormula [IsManifold IB ∞ B] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]
    (I : Finset ι) : Prop :=
  ∀ p ∈ famSpace s φ I, ∀ (v : EB) (e : Obs (famDim φ) I),
    jointLinearization s φ I p (v, e) =
      fderivWithin ℝ (fun u => localEquation s φ I p.1 (u, p.2)) (Set.range IB)
          (extChartAt IB p.1 p.1) v +
        ∑ a : ↥I, (trivializationAt (VFC.Rn r) E p.1
          (TotalSpace.mk' (VFC.Rn r) p.1 ((φ a.val).L p.1 (e a)))).2

/-- The covering condition: every zero of `s` is regular in some thickening at `e = 0`. -/
def FamRegularCover : Prop :=
  ∀ x ∈ famZeros s, ∃ (I : Finset ι) (h : (x, (0 : Obs (famDim φ) I)) ∈ famSpace s φ I),
    (⟨(x, 0), h⟩ : ↥(famSpace s φ I)) ∈ famRegular s φ I

/-! ### Charts, footprint maps and boundary -/

/-- Chart data of the thickenings. -/
def famChartData : ChartData ι where
  dim := famDim φ
  space I := TopCat.of ↥(famSpace s φ I)
  haus I := inferInstanceAs (T2Space ↥(famSpace s φ I))
  coord _ a x := x.val.2 a
  continuous_coord _ a := (continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)
  footprint I J := famOpen s φ I J
  isOpen_footprint I J _ := isOpen_famOpen s φ I J
  reg I := famRegular s φ I

variable [DecidableEq ι]

theorem famEq_obsExtend (I J : Finset ι) (h : I ⊆ J) (x : B) (e : Obs (famDim φ) I) :
    famEq s φ J x (obsExtend I J e) = famEq s φ I x e := by
  have hF : ∀ a : ↥J, a.val ∉ I → (φ a.val).L x (obsExtend (k := famDim φ) I J e a) = 0 :=
    fun a ha => by rw [obsExtend_apply_of_not_mem e a ha, map_zero]
  have hsum : ∑ a : ↥J, (φ a.val).L x (obsExtend (k := famDim φ) I J e a) =
      ∑ a : ↥I, (φ a.val).L x (e a) := by
    refine (sum_subtype_of_zero h
      (fun a : ↥J => (φ a.val).L x (obsExtend (k := famDim φ) I J e a)) hF).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : obsExtend (k := famDim φ) I J e ⟨a.val, h a.property⟩ = e a :=
      congrFun (obsRestrict_obsExtend h e) a
    exact congrArg ((φ a.val).L x) h2
  simp only [famEq, hsum]

theorem famEq_obsRestrict (I J : Finset ι) (h : I ⊆ J) (x : B) (e : Obs (famDim φ) J)
    (he : ∀ a : ↥J, a.val ∉ I → e a = 0) :
    famEq s φ I x (obsRestrict h e) = famEq s φ J x e := by
  have h1 := famEq_obsExtend s φ I J h x (obsRestrict h e)
  rw [obsExtend_obsRestrict h e he] at h1
  exact h1.symm

/-- The footprint maps `(x, e) ↦ (x, e|_I)` with inverse extension by zero. -/
def famPsi (I J : Finset ι) (h : I ⊆ J) :
    {y : ↥(famSpace s φ J) // ∀ a : ↥J, a.val ∉ I → y.val.2 a = 0} ≃ₜ
      {x : ↥(famSpace s φ I) // x ∈ famOpen s φ I J} where
  toFun p :=
    ⟨⟨(p.val.val.1, obsRestrict h p.val.val.2),
      fun a ha => p.val.property.1 a (h ha), by
        show famEq s φ I p.val.val.1 (obsRestrict h p.val.val.2) = 0
        rw [famEq_obsRestrict s φ I J h p.val.val.1 p.val.val.2 p.property]
        exact p.val.property.2⟩,
      fun a ha => p.val.property.1 a ha⟩
  invFun q :=
    ⟨⟨(q.val.val.1, obsExtend I J q.val.val.2), fun a ha => q.property a ha, by
        show famEq s φ J q.val.val.1 (obsExtend I J q.val.val.2) = 0
        rw [famEq_obsExtend s φ I J h q.val.val.1 q.val.val.2]
        exact q.val.property.2⟩,
      fun a ha => obsExtend_apply_of_not_mem q.val.val.2 a ha⟩
  left_inv p :=
    Subtype.ext (Subtype.ext (Prod.ext rfl (obsExtend_obsRestrict h p.val.val.2 p.property)))
  right_inv q :=
    Subtype.ext (Subtype.ext (Prod.ext rfl (obsRestrict_obsExtend h q.val.val.2)))
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_obsRestrict h).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        ((continuous_obsExtend I J).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _) _

/-- The footprint maps of the family. -/
def famFootprints : Footprints (famChartData s φ) where
  psi I J h := famPsi s φ I J h

/-- The thickenings in the `GA` interface, with boundary `∂X_I = {(x, e) ∈ X_I | x ∈ ∂B}`. -/
def famCharts : GA.Charts.{0, 0, 0} (GA.Trivial.labels (famChartData s φ)) :=
  { GA.Trivial.charts (famChartData s φ) with
    bd := fun I => {z : ↥(famSpace s φ I) | z.val.1 ∈ baseBoundary IB B}
    bd_closed := fun _ =>
      (isClosed_baseBoundary IB).preimage (continuous_fst.comp continuous_subtype_val)
    bd_act := fun _ _ _ h => h }

/-- The footprint maps of `famCharts`. -/
def famTransitions : GA.Footprints (famCharts s φ) where
  psi I J h := (famFootprints s φ).psi I J h
  cont I J h := ((famFootprints s φ).psi I J h).continuous
  opn I J h := ((famFootprints s φ).psi I J h).isOpenMap
  surj I J h := ((famFootprints s φ).psi I J h).surjective
  orbit I J h y z := by
    constructor
    · intro he
      have hval := ((famFootprints s φ).psi I J h).injective he
      exact ⟨1, by simp [GA.gammaOne], congrArg Subtype.val hval⟩
    · rintro ⟨_, _, hg⟩
      exact congrArg ((famFootprints s φ).psi I J h) (Subtype.ext hg)
  equivariant _ _ _ _ _ := rfl

/-- `X ≃ X_∅`. -/
def famBase : ↥(famZeros s) ≃ₜ (famChartData s φ).space ∅ where
  toFun x := (⟨(x.val, 0), (mem_famSpace_empty s φ x.val).2 x.property⟩ : ↥(famSpace s φ ∅))
  invFun p :=
    let q : ↥(famSpace s φ ∅) := p
    ⟨q.val.1, (mem_famSpace_empty s φ q.val.1).1 (by
      have h0 : ((q.val.1, (0 : Obs (famDim φ) ∅)) : B × Obs (famDim φ) ∅) = q.val :=
        Prod.ext rfl (obs_empty_eq q.val.2).symm
      rw [h0]
      exact q.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv p :=
    Subtype.ext (Prod.ext rfl (obs_empty_eq (show ↥(famSpace s φ ∅) from p).val.2).symm)
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.prod_mk continuous_subtype_val continuous_const) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val (p := famSpace s φ ∅))) _

/-- The data of the section atlas with boundary. -/
def famPre : GA.PreAtlas ↥(famZeros s) (GA.Trivial.labels (famChartData s φ)) :=
  ⟨famCharts s φ, famTransitions s φ, famBase s φ⟩

/-- **Statement** (Definition 5.3.1 with boundary): for a base without corners, a regular cover
makes the thickenings an implicit atlas with boundary of dimension `dim B - rank E`. -/
def BoundaryAtlasValidClaim [IsManifold IB ∞ B] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB] : Prop :=
  IsBoundaryModel IB → FamRegularCover s φ →
    (famPre s φ).Valid ((Module.finrank ℝ EB : ℤ) - r)

/-- The section atlas with boundary, given its axioms. -/
def boundaryAtlas [CompactSpace ↥(famZeros s)]
    (h : (famPre s φ).Valid ((Module.finrank ℝ EB : ℤ) - r)) :
    GA.Atlas ↥(famZeros s) ι ((Module.finrank ℝ EB : ℤ) - r) :=
  GA.Atlas.ofPre (famPre s φ) h

/-- `∂X` consists of the zeros lying on `∂B`. -/
theorem boundaryAtlas_boundary [CompactSpace ↥(famZeros s)]
    (h : (famPre s φ).Valid ((Module.finrank ℝ EB : ℤ) - r)) :
    (boundaryAtlas s φ h).boundary = {x | x.val ∈ baseBoundary IB B} := rfl

/-- **Statement** (Definition 3.2.3): the boundary restriction of the section atlas is an atlas of
one dimension less. -/
def BoundaryRestrictionClaim [IsManifold IB ∞ B] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]
    [CompactSpace ↥(famZeros s)] : Prop :=
  ∀ h : (famPre s φ).Valid ((Module.finrank ℝ EB : ℤ) - r),
    GA.BoundaryRestrictionValid (boundaryAtlas s φ h)

/-- **Statement** (finite subatlases, 5.1.1): finitely many data already cover `X`. -/
def FiniteSubfamilyClaim [IsManifold IB ∞ B] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]
    [CompactSpace ↥(famZeros s)] : Prop :=
  ∀ h : (famPre s φ).Valid ((Module.finrank ℝ EB : ℤ) - r),
    GA.FiniteSubatlasExists (boundaryAtlas s φ h)

end Family

/-- **Statement** (Definition 5.3.1 with boundary, all data): the family of all thickening data
covers `s⁻¹(0)` regularly. -/
def AllDataRegularCoverClaim {B : Type} [TopologicalSpace B]
    {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    [ChartedSpace HB B] [IsManifold IB ∞ B] {r : ℕ}
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]
    (s : ContMDiffSection IB (VFC.Rn r) ∞ E) : Prop :=
  FamRegularCover s (id : ThickeningDatum IB r E → ThickeningDatum IB r E)

/-! ## Comparison of families: sub-atlases and reindexing -/

section Reindex

variable {κ ι : Type} (f : κ ↪ ι) (I : Finset κ)

/-- `I ≃ f(I)`. -/
def reindexEquiv : ↥I ≃ ↥(I.map f) :=
  Equiv.ofBijective (fun a => ⟨f a.val, Finset.mem_map_of_mem f a.property⟩)
    ⟨fun _ _ hab => Subtype.ext (f.injective (congrArg Subtype.val hab)), fun b => by
      obtain ⟨a, ha, hab⟩ := Finset.mem_map.1 b.property
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] {r : ℕ}
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E]
  (s : ContMDiffSection IB (VFC.Rn r) ∞ E) (φ : ι → ThickeningDatum IB r E)

/-- `E_I` of the subfamily `φ ∘ f` is `E_{f(I)}` of the family `φ`. -/
def reindexObs : Obs (famDim fun a => φ (f a)) I ≃ₜ Obs (famDim φ) (I.map f) :=
  Homeomorph.piCongrLeft (Y := fun b : ↥(I.map f) => VFC.Rn (φ b.val).dim) (reindexEquiv f I)

theorem reindexObs_apply (e : Obs (famDim fun a => φ (f a)) I) (a : ↥I) :
    reindexObs f I φ e (reindexEquiv f I a) = e a :=
  Equiv.piCongrLeft_apply_apply (fun b : ↥(I.map f) => VFC.Rn (φ b.val).dim)
    (reindexEquiv f I) e a

theorem famEq_reindex (x : B) (e : Obs (famDim fun a => φ (f a)) I) :
    famEq s φ (I.map f) x (reindexObs f I φ e) = famEq s (fun a => φ (f a)) I x e := by
  unfold famEq
  congr 1
  refine (Fintype.sum_equiv (reindexEquiv f I) _ _ fun a => ?_).symm
  rw [reindexObs_apply]
  rfl

theorem mem_famSpace_reindex (p : B × Obs (famDim fun a => φ (f a)) I) :
    p ∈ famSpace s (fun a => φ (f a)) I ↔
      (p.1, reindexObs f I φ p.2) ∈ famSpace s φ (I.map f) := by
  show ((∀ a ∈ I, p.1 ∈ (φ (f a)).V) ∧ famEq s (fun a => φ (f a)) I p.1 p.2 = 0) ↔
    ((∀ b ∈ I.map f, p.1 ∈ (φ b).V) ∧ famEq s φ (I.map f) p.1 (reindexObs f I φ p.2) = 0)
  rw [famEq_reindex, Finset.forall_mem_map]

/-- The thickening `X_I` of the subfamily is the thickening `X_{f(I)}` of the family. -/
def reindexSpace : ↥(famSpace s (fun a => φ (f a)) I) ≃ₜ ↥(famSpace s φ (I.map f)) where
  toEquiv := ((Equiv.refl B).prodCongr (reindexObs f I φ).toEquiv).subtypeEquiv
    fun p => mem_famSpace_reindex f I s φ p
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk
      ((reindexObs f I φ).continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  continuous_invFun :=
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prod_mk
      ((reindexObs f I φ).symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _

theorem reindexSpace_base (z : ↥(famSpace s (fun a => φ (f a)) I)) :
    (reindexSpace f I s φ z).val.1 = z.val.1 := rfl

theorem reindexSpace_coord (z : ↥(famSpace s (fun a => φ (f a)) I)) (a : ↥I) :
    (reindexSpace f I s φ z).val.2 (reindexEquiv f I a) = z.val.2 a :=
  reindexObs_apply f I φ z.val.2 a

theorem reindexSpace_mem_famOpen (J : Finset κ) (z : ↥(famSpace s (fun a => φ (f a)) I)) :
    reindexSpace f I s φ z ∈ famOpen s φ (I.map f) (J.map f) ↔
      z ∈ famOpen s (fun a => φ (f a)) I J := by
  show (∀ b ∈ J.map f, z.val.1 ∈ (φ b).V) ↔ ∀ a ∈ J, z.val.1 ∈ (φ (f a)).V
  rw [Finset.forall_mem_map]

/-- **Statement**: the identifications `reindexSpace` match the regular loci, so the atlas of the
subfamily `φ ∘ f` is the restriction of the atlas of `φ` to the indices `f(κ)`. -/
def ReindexRegularClaim [IsManifold IB ∞ B] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB] : Prop :=
  ∀ (I : Finset κ) (z : ↥(famSpace s (fun a => φ (f a)) I)),
    z ∈ famRegular s (fun a => φ (f a)) I ↔ reindexSpace f I s φ z ∈ famRegular s φ (I.map f)

end Reindex

/-! ## The embedding of data into `B × [0,1]` (proof of Proposition 5.3.4) -/

section Cylinder

instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [ChartedSpace HB B] [IsManifold IB ∞ B] {r : ℕ}
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]

/-- The projection `B × [0,1] → B`. -/
def cylProj : C^∞⟮IB.prod (𝓡∂ 1), B × Set.Icc (0 : ℝ) 1; IB, B⟯ :=
  ⟨Prod.fst, contMDiff_fst⟩

/-- The pullback of `E` to `B × [0,1]`. -/
abbrev CylBundle : B × Set.Icc (0 : ℝ) 1 → Type := (cylProj IB : _ → B) *ᵖ E

/-- The fibres of the pullback are groups (`mathlib` only records the monoid structure). -/
instance cylBundleAddCommGroup (x : B × Set.Icc (0 : ℝ) 1) :
    AddCommGroup (CylBundle (E := E) IB x) := inferInstanceAs (AddCommGroup (E x.1))

instance cylBundleModule (x : B × Set.Icc (0 : ℝ) 1) :
    Module ℝ (CylBundle (E := E) IB x) := inferInstanceAs (Module ℝ (E x.1))

/-- The bottom end `0 ∈ [0,1]`. -/
def cylBot : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.2 zero_le_one⟩

/-- The datum `(V_α × [0,1], E_α, λ_α)` on `B × [0,1]`. -/
def cylinderDatum (a : ThickeningDatum IB r E) :
    ThickeningDatum (IB.prod (𝓡∂ 1)) r (CylBundle (E := E) IB) where
  dim := a.dim
  V := Prod.fst ⁻¹' a.V
  isOpen_V := a.isOpen_V.preimage continuous_fst
  L p := a.L p.1
  eq_zero_of_not_mem p hp := a.eq_zero_of_not_mem p.1 hp
  smooth := by
    intro q hq
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_fst, ?_⟩
    have hg : ContMDiff ((IB.prod (𝓡∂ 1)).prod 𝓘(ℝ, VFC.Rn a.dim))
        (IB.prod 𝓘(ℝ, VFC.Rn a.dim)) ∞
        (fun p : (B × Set.Icc (0 : ℝ) 1) × VFC.Rn a.dim => (p.1.1, p.2)) :=
      (contMDiff_fst.comp contMDiff_fst).prod_mk contMDiff_snd
    have h := (a.smooth.comp
      (hg.contMDiffOn (s := {p : (B × Set.Icc (0 : ℝ) 1) × VFC.Rn a.dim |
        p.1 ∈ Prod.fst ⁻¹' a.V})) (fun _ hp => hp)) q hq
    rw [Bundle.contMDiffWithinAt_totalSpace] at h
    exact h.2

/-- Cylinder data determine their data on `B`, so `a ↦ cylinderDatum a` is an inclusion of
index sets. -/
theorem cylinderDatum_injective :
    Function.Injective (cylinderDatum (B := B) (E := E) (r := r) IB) := by
  rintro ⟨da, Va, hVa, La, hLa, sa⟩ ⟨db, Vb, hVb, Lb, hLb, sb⟩ h
  simp only [cylinderDatum, ThickeningDatum.mk.injEq] at h
  obtain ⟨rfl, hV, hL⟩ := h
  have hV' : Va = Vb := by
    ext x
    exact Set.ext_iff.1 hV (x, cylBot)
  have hL' : La = Lb := by
    funext x
    exact congrFun (eq_of_heq hL) (x, cylBot)
  subst hV' hL'
  rfl

/-- `(B × [0,1])` has no corners when `B` has no boundary. -/
theorem isBoundaryModel_cylinder (h : Set.range IB = Set.univ) :
    IsBoundaryModel (IB.prod (𝓡∂ 1)) := by
  refine Or.inr ⟨(EuclideanSpace.proj (0 : Fin 1)).comp
    (ContinuousLinearMap.snd ℝ EB (EuclideanSpace ℝ (Fin 1))), ?_, ?_⟩
  · intro h0
    have := congrArg (fun L : EB × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
      L (0, EuclideanSpace.single 0 1)) h0
    simp at this
  · rw [ModelWithCorners.range_prod, h, range_modelWithCornersEuclideanHalfSpace]
    ext p
    simp

/-- `B × {0}` lies on the boundary of `B × [0,1]`. -/
theorem mk_cylBot_mem_baseBoundary (x : B) :
    ((x, cylBot) : B × Set.Icc (0 : ℝ) 1) ∈
      baseBoundary (IB.prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) := by
  intro e he hx
  obtain ⟨e₁, _, e₂, h₂, rfl⟩ := he
  have h₂' : e₂ = IccLeftChart (0 : ℝ) 1 ∨ e₂ = IccRightChart (0 : ℝ) 1 := h₂
  have hbot : cylBot ∈ e₂.source := hx.2
  rcases h₂' with rfl | rfl
  · rw [ModelWithCorners.range_prod, frontier_prod_eq]
    refine Or.inl ⟨subset_closure (Set.mem_range_self _), ?_⟩
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) = (IccLeftChart (0 : ℝ) 1 cylBot).val 0
    simp [IccLeftChart, cylBot]
  · exact absurd (show (0 : ℝ) < (cylBot : Set.Icc (0 : ℝ) 1).val from hbot) (lt_irrefl 0)

variable (s : ContMDiffSection IB (VFC.Rn r) ∞ E)
  (s' : ContMDiffSection (IB.prod (𝓡∂ 1)) (VFC.Rn r) ∞ (CylBundle (E := E) IB))
  (h0 : ∀ x, s' (x, cylBot) = s x)
  {ι : Type} (φ : ι → ThickeningDatum IB r E)

/-- On `B × {0}` the equation (5.3.1) of the cylinder is that of `s`. -/
theorem famEq_cylinder (h0 : ∀ x, s' (x, cylBot) = s x) (I : Finset ι) (x : B)
    (e : Obs (famDim φ) I) :
    famEq s' (fun a => cylinderDatum IB (φ a)) I (x, cylBot) e = famEq s φ I x e :=
  congrArg (fun t : E x => t + ∑ a : ↥I, (φ a.val).L x (e a)) (h0 x)

/-- `(x, e) ↦ ((x, 0), e)`, from `X_I` for `s` to `X_I` for a homotopy `s'` starting at `s`. -/
def cylinderSpaceMap (I : Finset ι) (z : ↥(famSpace s φ I)) :
    ↥(famSpace s' (fun a => cylinderDatum IB (φ a)) I) :=
  ⟨((z.val.1, cylBot), z.val.2), z.property.1,
    (famEq_cylinder IB s s' φ h0 I z.val.1 z.val.2).trans z.property.2⟩

theorem continuous_cylinderSpaceMap (I : Finset ι) :
    Continuous (cylinderSpaceMap IB s s' h0 φ I) :=
  Continuous.subtype_mk
    (((continuous_fst.comp continuous_subtype_val).prod_mk continuous_const).prod_mk
      (continuous_snd.comp continuous_subtype_val)) _

theorem cylinderSpaceMap_injective (I : Finset ι) :
    Function.Injective (cylinderSpaceMap IB s s' h0 φ I) := fun z w h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h') (congrArg (fun p => p.2) h'))

/-- The image is the whole part of the cylinder thickening lying over `B × {0}`. -/
theorem range_cylinderSpaceMap (I : Finset ι) :
    Set.range (cylinderSpaceMap IB s s' h0 φ I) = {z | z.val.1.2 = cylBot} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hz
    obtain ⟨⟨⟨x, t⟩, e⟩, hV, heq⟩ := z
    obtain rfl : t = cylBot := hz
    exact ⟨⟨(x, e), hV, (famEq_cylinder IB s s' φ h0 I x e).symm.trans heq⟩, rfl⟩

/-- The embedding lands in the boundary of the cylinder thickening. -/
theorem cylinderSpaceMap_mem_bd (I : Finset ι) (z : ↥(famSpace s φ I)) :
    (cylinderSpaceMap IB s s' h0 φ I z).val.1 ∈
      baseBoundary (IB.prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) :=
  mk_cylBot_mem_baseBoundary IB z.val.1

theorem cylinderSpaceMap_coord (I : Finset ι) (z : ↥(famSpace s φ I)) (a : ↥I) :
    (cylinderSpaceMap IB s s' h0 φ I z).val.2 a = z.val.2 a := rfl

theorem cylinderSpaceMap_mem_famOpen (I J : Finset ι) (z : ↥(famSpace s φ I)) :
    cylinderSpaceMap IB s s' h0 φ I z ∈ famOpen s' (fun a => cylinderDatum IB (φ a)) I J ↔
      z ∈ famOpen s φ I J := Iff.rfl

/-- **Statement** (proof of Proposition 5.3.4): the data `V_α × [0,1]` exhibit the atlas of `s`
inside the boundary of the atlas of a homotopy `s'`: the embedding matches the regular loci. -/
def CylinderRegularClaim : Prop :=
  ∀ (I : Finset ι) (z : ↥(famSpace s φ I)),
    z ∈ famRegular s φ I ↔
      cylinderSpaceMap IB s s' h0 φ I z ∈ famRegular s' (fun a => cylinderDatum IB (φ a)) I

end Cylinder

/-! ### Agreement with the boundaryless mainline -/

section Agreement

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} (s : VFC.Sec n r E) (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E)

theorem famSpace_eq_thickSpace (I : Finset ι) :
    famSpace s φ I = thickSpace s (toThickening φ) I := rfl

theorem jointLinearization_eq_thickVertical (I : Finset ι) (p : B × Obs (famDim φ) I) :
    jointLinearization s φ I p = thickVertical s (toThickening φ) I p := by
  have hr : Set.range (𝓘(ℝ, VFC.Rn n)) = Set.univ := by simp
  unfold jointLinearization thickVertical
  rw [hr, Set.univ_prod_univ, fderivWithin_univ]
  have hf : localEquation s φ I p.1 = fun u : VFC.Rn n × Obs (famDim φ) I =>
      (trivializationAt (VFC.Rn r) E p.1
        (TotalSpace.mk' (VFC.Rn r) ((chartAt (VFC.Rn n) p.1).symm u.1)
          (thickEq s (toThickening φ) I ((chartAt (VFC.Rn n) p.1).symm u.1) u.2))).2 := by
    funext u
    simp only [localEquation, extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl]
    rfl
  rw [hf]
  simp [extChartAt, PartialHomeomorph.extend]

/-- **(5.3.2)** for a boundaryless base: the regular locus of the mainline thickening is the
surjectivity locus of the joint linearization. -/
theorem thickRegular_iff_surjective (I : Finset ι) (p : ↥(thickSpace s (toThickening φ) I)) :
    p ∈ thickRegular s (toThickening φ) I ↔
      Function.Surjective (jointLinearization s φ I p.val) := by
  rw [mem_thickRegular, jointLinearization_eq_thickVertical]

theorem famRegular_eq_thickRegular (I : Finset ι) :
    famRegular s φ I = thickRegular s (toThickening φ) I := by
  ext p
  have hp : extChartAt 𝓘(ℝ, VFC.Rn n) p.val.1 p.val.1 ∈
      interior (Set.range (𝓘(ℝ, VFC.Rn n))) := by simp
  rw [mem_famRegular_iff_of_interior s φ I p hp]
  exact (thickRegular_iff_surjective s φ I p).symm

end Agreement

end ImplicitAtlas.Full.SA
end
