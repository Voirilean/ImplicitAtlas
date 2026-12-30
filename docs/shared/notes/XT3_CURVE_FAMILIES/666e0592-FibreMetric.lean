import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bases
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Balls
import ImplicitAtlas.Specs.Full.GW.StableMaps

/-! Each fibre of the coarse universal curve is metrizable with its
intrinsic quotient topology. These metrics alone express continuity
within fibres. They do not supply the topology of a deforming family. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Fibre

variable {g n : ℕ}
abbrev proj (g n : ℕ) := UniversalCurve.coarseProjQuot (markedRelation g n)
abbrev Space (x : StableClasses g n) := {z : PointedClasses g n // proj g n z = x}

def lift (B : StableMarked g n) (y : B.val.curve.C) : Space (DMcoarsePoint _ B) :=
  ⟨intoUniversal B y,rfl⟩

theorem onto (B : StableMarked g n) : Function.Surjective (lift B) :=
  (coarseFibre_orbits (markedRelation g n) B).1

abbrev Aut (B : StableMarked g n) := automorphismGroup (markedRelation g n) B.val

theorem lift_iff (B : StableMarked g n) (x y : B.val.curve.C) :
    lift B x = lift B y ↔ ∃ γ : Aut B, γ.val x = y := by
  constructor
  · intro h
    obtain ⟨e,hi,hm,he⟩ := Quotient.exact (show intoUniversal B x = intoUniversal B y
      from congrArg Subtype.val h)
    exact ⟨⟨e,hi,hm⟩,he⟩
  · rintro ⟨γ,hγ⟩
    exact Subtype.ext (Quotient.sound ⟨γ.val,γ.property.1,γ.property.2,hγ⟩)

theorem auto_cont (B : StableMarked g n) (γ : Aut B) :
    Continuous (show B.val.curve.C → B.val.curve.C from γ.val) := by
  obtain ⟨i,hi⟩ := iso_mem_iff.mp γ.property.1
  change Continuous (⇑(show B.val.curve.C ≃ B.val.curve.C from γ.val))
  rw [← hi]
  exact i.continuous_hom

def intrinsic (B : StableMarked g n) : TopologicalSpace (Space (DMcoarsePoint _ B)) :=
  TopologicalSpace.coinduced (lift B) inferInstance

theorem open_lift (B : StableMarked g n) :
    @IsOpenMap _ _ _ (intrinsic B) (lift B) := by
  letI := intrinsic B
  intro U hu
  apply isOpen_coinduced.mpr
  have he : lift B ⁻¹' (lift B '' U) = ⋃ γ : Aut B, (fun x => γ.val x) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨γ,rfl⟩ := (lift_iff B x y).mp h.symm
      exact ⟨γ,hy⟩
    · rintro ⟨γ,h⟩
      exact ⟨γ.val x,h,((lift_iff B _ _).mpr ⟨γ,rfl⟩).symm⟩
  rw [he]
  exact isOpen_iUnion (fun γ => hu.preimage (auto_cont B γ))

theorem t2 (B : StableMarked g n) : @T2Space _ (intrinsic B) := by
  letI := intrinsic B
  letI := B.val.curve.t2Space_C
  haveI : Finite (Aut B) := B.property
  have hc : IsClosed {p : B.val.curve.C × B.val.curve.C | lift B p.1 = lift B p.2} := by
    have he : {p : B.val.curve.C × B.val.curve.C | lift B p.1 = lift B p.2} =
        ⋃ γ : Aut B, {p : B.val.curve.C × B.val.curve.C | γ.val p.1 = p.2} := by
      ext p
      rw [mem_setOf, lift_iff, mem_iUnion]
      rfl
    rw [he]
    apply isClosed_iUnion_of_finite
    intro γ
    letI : TopologicalSpace ((markedRelation g n).curve B.val) := B.val.curve.instTopC
    letI : T2Space ((markedRelation g n).curve B.val) := B.val.curve.t2Space_C
    have hγ : Continuous (fun z : B.val.curve.C × B.val.curve.C =>
        (γ.val z.1 : B.val.curve.C)) := (auto_cont B γ).comp continuous_fst
    exact isClosed_eq hγ continuous_snd
  refine ⟨fun z w hne => ?_⟩
  obtain ⟨u,rfl⟩ := onto B z
  obtain ⟨v,rfl⟩ := onto B w
  have hn := hc.isOpen_compl.mem_nhds
    (show (u,v) ∈ {p : B.val.curve.C × B.val.curve.C | lift B p.1 = lift B p.2}ᶜ from hne)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨S,hS,hoS,hu⟩ := mem_nhds_iff.mp hU
  obtain ⟨T,hT,hoT,hv⟩ := mem_nhds_iff.mp hV
  refine ⟨lift B '' S, lift B '' T, open_lift B _ hoS, open_lift B _ hoT,
    ⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact hUV (show (x,y) ∈ U ×ˢ V from ⟨hS hx,hT hy⟩) he.symm

theorem second_image {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hsurj : Function.Surjective f) : SecondCountableTopology Y := by
  obtain ⟨B,hB,hb⟩ := exists_countable_basis X
  haveI : Countable B := hB.to_subtype
  let W : Finset B → Set X := fun t => ⋃ i ∈ t, i.val
  let V : Finset B → Set Y := fun t => (f '' (W t)ᶜ)ᶜ
  have hwo : ∀ t, IsOpen (W t) :=
    fun _ => isOpen_biUnion (fun i _ => hb.2.isOpen i.property)
  have hvo : ∀ t, IsOpen (V t) :=
    fun t => (((hwo t).isClosed_compl.isCompact.image hf).isClosed).isOpen_compl
  refine IsTopologicalBasis.secondCountableTopology ?_ (countable_range V)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨t,rfl⟩
    exact hvo t
  intro y U hy hu
  let ι := {i : B // i.val ⊆ f ⁻¹' U}
  have hK := (isClosed_singleton (x := y) |>.preimage hf).isCompact
  have hcov : f ⁻¹' {y} ⊆ ⋃ i : ι, i.val.val := by
    intro x hx
    obtain ⟨A,hA,ha,haU⟩ := hb.2.exists_subset_of_mem_open
      (show x ∈ f ⁻¹' U from show f x ∈ U from (show f x = y from hx).symm ▸ hy) (hu.preimage hf)
    exact mem_iUnion.mpr ⟨⟨⟨A,hA⟩,haU⟩,ha⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun i : ι => i.val.val)
    (fun i => hb.2.isOpen i.val.property) hcov
  classical
  let s := t.image (fun i : ι => i.val)
  refine ⟨V s,⟨s,rfl⟩,?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (ht (show x ∈ f ⁻¹' {y} from hxy))
    exact hx (mem_iUnion₂.mpr ⟨i.val,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hi'⟩)
  · intro z hz
    obtain ⟨x,rfl⟩ := hsurj z
    have hx : x ∈ W s := by
      by_contra h
      exact hz ⟨x,h,rfl⟩
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property hx'

theorem quotient_metric (B : StableMarked g n) :
    ∃ d : MetricSpace (Space (DMcoarsePoint _ B)), letI := d; Continuous (lift B) := by
  letI := intrinsic B
  haveI := t2 B
  have ht : Continuous (lift B) := continuous_coinduced_rng
  haveI : SecondCountableTopology B.val.curve.N := by
    apply second_of_models
    intro x
    let e := chartAt ℂ x
    exact ⟨e.source, inferInstance, e.secondCountableTopology_source,
      Subtype.val, continuous_subtype_val, e.open_source.isOpenMap_subtype_val,
      ⟨x,mem_chart_source ℂ x⟩,rfl⟩
  have hc := ht.comp B.val.curve.isQuotientMap.continuous
  have hsurj := (onto B).comp B.val.curve.ν_surjective
  haveI := second_image _ hc hsurj
  haveI : CompactSpace (Space (DMcoarsePoint _ B)) := by
    have hk := isCompact_range hc
    rw [hsurj.range_eq] at hk
    exact ⟨hk⟩
  exact ⟨metrizableSpaceMetric _, ht⟩

theorem by_class (x : StableClasses g n) :
    ∃ d : MetricSpace (Space x), letI := d
      ∀ (B : StableMarked g n) (h : DMcoarsePoint _ B = x),
        Continuous (fun z => (⟨intoUniversal B z,h⟩ : Space x)) := by
  obtain ⟨A,rfl⟩ := Quotient.exists_rep x
  obtain ⟨d,hd⟩ := quotient_metric A
  letI := d
  refine ⟨d,?_⟩
  intro B h
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ B A).mp h)
  refine (hd.comp e.continuous_hom).congr fun z => ?_
  exact Subtype.ext (Quotient.sound (a := ⟨B,z⟩) (b := ⟨A,e.hom z⟩)
    (s := UniversalCurve.setoid (markedRelation g n)) ⟨e.hom,⟨e,rfl⟩,e.hom_mark,rfl⟩).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Fibre
