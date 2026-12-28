import ImplicitAtlas.Specs.Full.FA.AugCornerStepCornerParts
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.CellLike

/-!
# Excision uniqueness for corner splitting (`StepCornerExciseStatement`, part 2)

For a codimension-one stratum incidence `t < s` (`dim s = dim t + 1`), if two boundary classes
`α0, α0'` satisfy `ProdCornerRel SA hv R t s hts I y0 α1 α0` and `ProdCornerRel ... α1 α0'`,
then `α0 = α0'`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open scoped Classical TensorProduct

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

section UniquenessHelpers

/-- Linearity (subtraction) of `CornerSplitRel` when the first class coincides. -/
private theorem cornerSplitRel_sub {R : Type} [CommRing R]
    {Y M0 A : Type} [TopologicalSpace Y] [TopologicalSpace M0] [TopologicalSpace A]
    {y1 : Y} {y0 : M0} {a0 : A}
    {f0 : C(M0, Y)} {hf0 : Set.MapsTo f0 ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y)}
    {i0 : C(A, M0)} {hi0 : Set.MapsTo i0 ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0)}
    {G : Set Y} {n1 n0 : ℕ}
    {c1 : (singularPair R ({y1}ᶜ : Set Y)).homology n1}
    {c0 c0' : (singularPair R ({a0}ᶜ : Set A)).homology n0}
    (h1 : CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1 n0 c1 c0)
    (h2 : CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1 n0 c1 c0') :
    CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1 n0 0 (c0 - c0') := by
  obtain ⟨z1, a, b, z0, hz1, hz0, hsum, hdiff⟩ := h1
  obtain ⟨z1', a', b', z0', hz1', hz0', hsum', hdiff'⟩ := h2
  refine ⟨z1 - z1', a - a', b - b', z0 - z0', ?_, ?_, ?_, ?_⟩
  · rw [map_sub, hz1, hz1', sub_self]
  · rw [map_sub, hz0, hz0']
  · rw [map_sub, hsum, hsum', map_sub, map_sub]
    abel
  · rw [map_sub, hdiff, hdiff', map_sub, map_sub]

/-- In a Hausdorff space, any chain supported away from `pt` is supported outside an open
neighborhood of `pt`. -/
private theorem exists_open_nhd_supp {R : Type} [CommRing R]
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (pt : Z) (k : ℕ)
    (c : singularChain R Z k) (hc : c ∈ supp R ({pt}ᶜ : Set Z) k) :
    ∃ U : Opens Z, pt ∈ U ∧ c ∈ supp R (U : Set Z)ᶜ k := by
  let s : Finset C(Pt k, Z) := c.support
  let K : Set Z := ⋃ (σ : C(Pt k, Z)) (_ : σ ∈ s), Set.range σ
  have hK_compact : IsCompact K :=
    s.isCompact_biUnion fun (σ : C(Pt k, Z)) _ => isCompact_range σ.continuous
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hptK : pt ∉ K := by
    intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨σ, hσ, x, hx⟩
    have hsub : Set.range σ ⊆ ({pt}ᶜ : Set Z) := (Finsupp.mem_supported R _).mp hc hσ
    exact hsub ⟨x, hx⟩ rfl
  refine ⟨⟨Kᶜ, hK_closed.isOpen_compl⟩, hptK, ?_⟩
  unfold ImplicitAtlas.Full.HA.Impl.LocalExcision.supp
  rw [Finsupp.mem_supported]
  intro (σ : C(Pt k, Z)) hσ y hy
  intro hyK
  exact hyK (Set.mem_biUnion hσ hy)

/-- No stratum `r` lies strictly between `t` and `s` when `dim s = dim t + 1` and `t` is attained
at a regular point of chart `I`. -/
private theorem no_between
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    {t s r : S} (htr : t < r) (hrs : r < s)
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1) (I : Finset ι)
    (z : SA.atlas.charts.space I) (hzreg : z ∈ SA.atlas.charts.reg I)
    (hzt : SA.chartLevel I z = t) : False := by
  have hfoot : GA.Foot SA.atlas.transitions I I z z := (SA.atlas.compatible.1 I z z).mpr rfl
  have hproj := SA.stratified_lifts I I (Finset.Subset.refl I) z z hfoot hzreg
  rcases hproj with ⟨m, _, e, hze, _, τ, _, hτdim, hτcell, hτeq⟩ |
      ⟨m, _, e, hze, _, _, τ, _, hτdim, hτcell, hτeq⟩
  · have hpt : τ.level (e z).1 = t := (hτeq z hze).symm.trans hzt
    have hlt1 : τ.dim t < τ.dim r := dim_lt τ (m : ℤ) hτcell htr ⟨(e z).1, hpt⟩
    obtain ⟨q, _, hqr⟩ := near_level τ (m : ℤ) hτcell htr hpt isOpen_univ trivial
    have hlt2 : τ.dim r < τ.dim s := dim_lt τ (m : ℤ) hτcell hrs ⟨q, hqr⟩
    rw [hτdim t, hτdim r] at hlt1
    rw [hτdim r, hτdim s] at hlt2
    omega
  · have hpt : τ.level (e z).1 = t := (hτeq z hze).symm.trans hzt
    have hlt1 : τ.dim t < τ.dim r := dim_lt τ ((m : ℤ) + 1) hτcell htr ⟨(e z).1, hpt⟩
    obtain ⟨q, _, hqr⟩ := near_level τ ((m : ℤ) + 1) hτcell htr hpt isOpen_univ trivial
    have hlt2 : τ.dim r < τ.dim s := dim_lt τ ((m : ℤ) + 1) hτcell hrs ⟨q, hqr⟩
    rw [hτdim t, hτdim r] at hlt1
    rw [hτdim r, hτdim s] at hlt2
    omega

/-- Around a regular point `z` of level `t`, there is an open neighborhood `V0` in the chart
where every point of level `< s` and `≥ t` has level `= t`. -/
private theorem exists_open_nhd_level_eq
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    {t s : S} (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1) (I : Finset ι)
    (z : SA.atlas.charts.space I) (hzreg : z ∈ SA.atlas.charts.reg I)
    (hzt : SA.chartLevel I z = t) :
    ∃ V0 : Set (SA.atlas.charts.space I), IsOpen V0 ∧ z ∈ V0 ∧
      ∀ w ∈ V0, SA.chartLevel I w < s → SA.chartLevel I w = t := by
  have hfoot : GA.Foot SA.atlas.transitions I I z z := (SA.atlas.compatible.1 I z z).mpr rfl
  have hproj := SA.stratified_lifts I I (Finset.Subset.refl I) z z hfoot hzreg
  rcases hproj with ⟨m, _, e, hze, _, τ, _, hτdim, hτcell, hτeq⟩ |
      ⟨m, _, e, hze, _, _, τ, _, hτdim, hτcell, hτeq⟩
  · refine ⟨e.source ∩ {w | t ≤ SA.chartLevel I w},
      e.open_source.inter (SA.chart_lsc I t), ⟨hze, hzt.ge⟩, ?_⟩
    intro w ⟨hwe, hge⟩ hlt_s
    rcases lt_or_eq_of_le hge with htr | hteq
    · exfalso
      have hpt : τ.level (e z).1 = t := (hτeq z hze).symm.trans hzt
      have hwr : τ.level (e w).1 = SA.chartLevel I w := (hτeq w hwe).symm
      have hlt1 : τ.dim t < τ.dim (SA.chartLevel I w) :=
        dim_lt τ (m : ℤ) hτcell htr ⟨(e z).1, hpt⟩
      have hlt2 : τ.dim (SA.chartLevel I w) < τ.dim s :=
        dim_lt τ (m : ℤ) hτcell hlt_s ⟨(e w).1, hwr⟩
      rw [hτdim t, hτdim (SA.chartLevel I w)] at hlt1
      rw [hτdim (SA.chartLevel I w), hτdim s] at hlt2
      omega
    · exact hteq.symm
  · refine ⟨e.source ∩ {w | t ≤ SA.chartLevel I w},
      e.open_source.inter (SA.chart_lsc I t), ⟨hze, hzt.ge⟩, ?_⟩
    intro w ⟨hwe, hge⟩ hlt_s
    rcases lt_or_eq_of_le hge with htr | hteq
    · exfalso
      have hpt : τ.level (e z).1 = t := (hτeq z hze).symm.trans hzt
      have hwr : τ.level (e w).1 = SA.chartLevel I w := (hτeq w hwe).symm
      have hlt1 : τ.dim t < τ.dim (SA.chartLevel I w) :=
        dim_lt τ ((m : ℤ) + 1) hτcell htr ⟨(e z).1, hpt⟩
      have hlt2 : τ.dim (SA.chartLevel I w) < τ.dim s :=
        dim_lt τ ((m : ℤ) + 1) hτcell hlt_s ⟨(e w).1, hwr⟩
      rw [hτdim t, hτdim (SA.chartLevel I w)] at hlt1
      rw [hτdim (SA.chartLevel I w), hτdim s] at hlt2
      omega
    · exact hteq.symm

/-- Product of a half-space chart with a finite-dimensional real normed space `E` of dimension `q`
gives a half-space chart of dimension `mt + q` preserving the boundary `{x.1.1 = 0}`. -/
private def prodHalfChart {N E : Type} [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (mt q : ℕ) (hq : Module.finrank ℝ E = q)
    (χ0 : PartialHomeomorph N (Half mt)) :
    PartialHomeomorph (N × E) (Half (mt + q)) :=
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin q))
      (by rw [hq, finrank_euclideanSpace_fin])).toContinuousLinearEquiv
  let eProd : (EuclideanSpace ℝ (Fin mt) × EuclideanSpace ℝ (Fin q)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (mt + q)) :=
    (LinearEquiv.ofFinrankEq _ _
      (by rw [Module.finrank_prod, finrank_euclideanSpace_fin,
          finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])).toContinuousLinearEquiv
  let eHalf : (Half mt × EuclideanSpace ℝ (Fin q)) ≃ₜ Half (mt + q) :=
    (Homeomorph.prodAssoc (Set.Ici (0 : ℝ)) (EuclideanSpace ℝ (Fin mt))
      (EuclideanSpace ℝ (Fin q))).trans
      ((Homeomorph.refl (Set.Ici (0 : ℝ))).prodCongr eProd.toHomeomorph)
  (χ0.prod eE.toHomeomorph.toPartialHomeomorph).transHomeomorph eHalf

private theorem prodHalfChart_fst {N E : Type} [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (mt q : ℕ) (hq : Module.finrank ℝ E = q)
    (χ0 : PartialHomeomorph N (Half mt)) (z : N × E) :
    (prodHalfChart mt q hq χ0 z).1 = (χ0 z.1).1 := rfl

private theorem prodHalfChart_source {N E : Type} [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (mt q : ℕ) (hq : Module.finrank ℝ E = q)
    (χ0 : PartialHomeomorph N (Half mt)) (z : N × E) :
    z ∈ (prodHalfChart mt q hq χ0).source ↔ z.1 ∈ χ0.source := by
  simp [prodHalfChart]

/-- `GA.regDim` increases by 1 across a codimension-one stratum step when `regDim At I ≥ 1`. -/
private theorem regDim_closedAtlas_step
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) {t s : S}
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1) (I : Finset ι)
    {mt : ℕ} (hmt : GA.regDim (closedAtlas SA hv t) I = mt + 1) :
    GA.regDim (closedAtlas SA hv s) I = mt + 2 := by
  unfold GA.regDim at hmt ⊢
  change (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab I : ℤ)).toNat = mt + 1 at hmt
  change (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab I : ℤ)).toNat = mt + 2
  rw [hdim]
  omega

/-- Relative homology excision along `faceIncl × id` at an interior point `x ∉ B`. -/
private theorem faceIncl_prod_inj
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (t s : S) (hts : t < s)
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1) (I : Finset ι)
    (x : (closedAtlas SA hv t).Regular I × GA.E SA.atlas.lab (Finset.univ \ I))
    (hxB : x ∉ GA.bdSet (closedAtlas SA hv t) I ×ˢ (Set.univ : Set (GA.E SA.atlas.lab (Finset.univ \ I))))
    (k : ℕ)
    (hf0p : Set.MapsTo
      (ContinuousMap.mk
        (fun z : (closedAtlas SA hv t).Regular I × GA.E SA.atlas.lab (Finset.univ \ I) =>
          (faceIncl SA hv t s hts I z.1, z.2))
        ((faceIncl SA hv t s hts I).continuous.prodMap continuous_id))
      ({x}ᶜ : Set ((closedAtlas SA hv t).Regular I × GA.E SA.atlas.lab (Finset.univ \ I)))
      ({(faceIncl SA hv t s hts I x.1, x.2)}ᶜ :
        Set (GA.BoundaryRegular (closedAtlas SA hv s) I × GA.E SA.atlas.lab (Finset.univ \ I)))) :
    Function.Injective
      (pm (R := R) ({x}ᶜ) ({(faceIncl SA hv t s hts I x.1, x.2)}ᶜ)
        (ContinuousMap.mk
          (fun z : (closedAtlas SA hv t).Regular I × GA.E SA.atlas.lab (Finset.univ \ I) =>
            (faceIncl SA hv t s hts I z.1, z.2))
          ((faceIncl SA hv t s hts I).continuous.prodMap continuous_id)) hf0p k) := by
  let At := closedAtlas SA hv t
  let As := closedAtlas SA hv s
  let E_comp := GA.E SA.atlas.lab (Finset.univ \ I)
  let M := At.Regular I × E_comp
  let Y := GA.BoundaryRegular As I × E_comp
  let B : Set M := GA.bdSet At I ×ˢ (Set.univ : Set E_comp)
  have hB_closed : IsClosed B :=
    ((SA.isClosed_chartClosedBd t I).preimage continuous_subtype_val).prod isClosed_univ
  have hx_level : SA.chartLevel I x.1.val.val = t := by
    have hnotlt : ¬ SA.chartLevel I x.1.val.val < t := fun hlt => hxB ⟨hlt, trivial⟩
    exact (lt_or_eq_of_le x.1.val.property).resolve_left hnotlt
  obtain ⟨V0, hV0_open, hxV0, hV0_eq⟩ :=
    exists_open_nhd_level_eq SA hdim I x.1.val.val x.1.property hx_level
  let f : C(M, Y) := ContinuousMap.mk
    (fun z : M => (faceIncl SA hv t s hts I z.1, z.2))
    ((faceIncl SA hv t s hts I).continuous.prodMap continuous_id)
  let Uset : Set M := Bᶜ ∩ {u : M | u.1.val.val ∈ V0}
  have hUset_open : IsOpen Uset := by
    have hcont : Continuous (fun u : M => u.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    exact hB_closed.isOpen_compl.inter (hV0_open.preimage hcont)
  have hxUset : x ∈ Uset := ⟨hxB, hxV0⟩
  let jU : C(↥Uset, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(↥Uset, Y) := f.comp jU
  have hf_emb : IsEmbedding f := by
    have hface_emb : IsEmbedding (faceIncl SA hv t s hts I) := by
      have hcomp : IsEmbedding (fun y : At.Regular I => y.val.val) :=
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      have hcomp' : IsEmbedding (fun z : GA.BoundaryRegular As I => z.val.val.val) :=
        (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
      refine hcomp'.of_comp_iff.mp ?_
      exact hcomp
    exact hface_emb.prodMap IsEmbedding.id
  have hg_emb : IsEmbedding g := hf_emb.comp IsEmbedding.subtypeVal
  have hg_range_open : IsOpen (Set.range g) := by
    have hrange : Set.range g =
        {z : GA.BoundaryRegular As I | z.val.val.val ∈ V0} ×ˢ (Set.univ : Set E_comp) := by
      ext ⟨z, e⟩
      constructor
      · rintro ⟨⟨⟨w, ew⟩, hwU⟩, hEq⟩
        obtain ⟨hz, _⟩ := Prod.ext_iff.mp hEq
        refine ⟨?_, trivial⟩
        have hzw : z.val.val.val = w.val.val := by
          have := congrArg (fun u : GA.BoundaryRegular As I => u.val.val.val) hz
          exact this.symm
        show z.val.val.val ∈ V0
        rw [hzw]
        exact hwU.2
      · rintro ⟨hzV0, _⟩
        have heq_t : SA.chartLevel I z.val.val.val = t := hV0_eq z.val.val.val hzV0 z.property
        let w : At.Regular I := ⟨⟨z.val.val.val, heq_t.le⟩, z.val.property⟩
        have hwB : (w, e) ∉ B := by
          intro hw
          have hlt : SA.chartLevel I w.val.val < t := hw.1
          exact (ne_of_lt hlt) heq_t
        refine ⟨⟨(w, e), ⟨hwB, hzV0⟩⟩, Prod.ext ?_ rfl⟩
        exact Subtype.ext (Subtype.ext (Subtype.ext rfl))
    rw [hrange]
    have hcont : Continuous (fun z : GA.BoundaryRegular As I => z.val.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (hV0_open.preimage hcont).prod isOpen_univ
  have hg_openEmb : IsOpenEmbedding g := ⟨hg_emb, hg_range_open⟩
  let xU : ↥Uset := ⟨x, hxUset⟩
  have h1 : Function.Bijective
      (pm (R := R) ({xU}ᶜ : Set ↥Uset) ({x}ᶜ : Set M) jU
        (fun _ hw h => hw (Subtype.ext (Set.mem_singleton_iff.mp h))) k) := by
    refine emb_bij jU hUset_open.isOpenEmbedding_subtypeVal {x} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨xU, rfl⟩) ({xU}ᶜ : Set ↥Uset) ?_ _ k
    ext u
    simp [jU, xU, Subtype.ext_iff]
  have h2 : Function.Bijective
      (pm (R := R) ({xU}ᶜ : Set ↥Uset) ({f x}ᶜ : Set Y) g
        (fun _ hw h => hw (hg_emb.injective (Set.mem_singleton_iff.mp h))) k) := by
    refine emb_bij g hg_openEmb {f x} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨xU, rfl⟩) ({xU}ᶜ : Set ↥Uset) ?_ _ k
    ext u
    simp [g, jU, xU, hf_emb.injective.eq_iff, Subtype.ext_iff]
  intro u v huv
  obtain ⟨u', rfl⟩ := h1.2 u
  obtain ⟨v', rfl⟩ := h1.2 v
  congr 1
  apply h2.1
  change pm (R := R) _ _ f hf0p k (pm (R := R) _ _ jU _ k u') =
    pm (R := R) _ _ f hf0p k (pm (R := R) _ _ jU _ k v') at huv
  rw [pm_comp jU _ f hf0p k u', pm_comp jU _ f hf0p k v'] at huv
  exact huv

private theorem rel_of_lift_iCycles
    {R : Type} [CommRing R] {A : Type} [TopologicalSpace A]
    (U : Set A) (m : ℕ) (z0 : (singularPair R U).cycles m)
    (z0_ch : singularChain R A m)
    (hz0_ch : pr R U m z0_ch = ((singularPair R U).iCycles m).hom z0) :
    ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R U m z0_ch := by
  unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
  rw [hz0_ch]
  exact congrArg (fun g : (singularPair R U).cycles m ⟶
      (singularPair R U).X ((ComplexShape.down ℕ).next m) => g.hom z0)
    ((singularPair R U).iCycles_d m ((ComplexShape.down ℕ).next m))

private theorem herr2_supp_aux
    {R : Type} [CommRing R] {M A : Type} [TopologicalSpace M] [TopologicalSpace A]
    (B : Set M) (eB : A ≃ₜ ↥B)
    (y0_p : M) (a0_p : A)
    (i0_p : C(A, M)) (hi0p : Set.MapsTo i0_p ({a0_p}ᶜ) ({y0_p}ᶜ))
    (heB_comp : (jB B).comp (eB : C(A, ↥B)) = i0_p)
    (m : ℕ)
    (a : (singularPair R ({y0_p}ᶜ : Set M)).X (m + 1))
    (z0 : (singularPair R ({a0_p}ᶜ : Set A)).cycles m)
    (hdiff : ((singularPair R ({y0_p}ᶜ : Set M)).d (m + 1) m).hom a =
      ((pairMap R ({a0_p}ᶜ : Set A) ({y0_p}ᶜ : Set M) i0_p hi0p).f m).hom
        (((singularPair R ({a0_p}ᶜ : Set A)).iCycles m).hom z0))
    (a_ch : singularChain R M (m + 1))
    (ha_ch : pr R ({y0_p}ᶜ : Set M) (m + 1) a_ch = a)
    (z0_ch : singularChain R A m)
    (hz0_ch : pr R ({a0_p}ᶜ : Set A) m z0_ch =
      ((singularPair R ({a0_p}ᶜ : Set A)).iCycles m).hom z0) :
    dd (m + 1) a_ch + push R (m + 1 - 1) (jB B) (push R m (eB : C(A, ↥B)) (-z0_ch)) ∈
      supp R ({y0_p}ᶜ : Set M) (m + 1 - 1) := by
  rw [← pr_eq_zero, map_add]
  have e1 : pr R ({y0_p}ᶜ : Set M) (m + 1 - 1) (dd (m + 1) a_ch) =
      ((singularPair R ({y0_p}ᶜ : Set M)).d (m + 1) m).hom a := by
    rw [← ha_ch]
    exact (ConcreteCategory.congr_hom ((singularPairProj R ({y0_p}ᶜ : Set M)).comm (m + 1) m) a_ch).symm
  have e2 : push R (m + 1 - 1) (jB B) (push R m (eB : C(A, ↥B)) (-z0_ch)) =
      -(push R m i0_p z0_ch) := by
    change push R m (jB B) (push R m (eB : C(A, ↥B)) (-z0_ch)) = _
    rw [← push_comp, heB_comp, map_neg]
  rw [e1]
  change ((singularPair R ({y0_p}ᶜ : Set M)).d (m + 1) m).hom a +
      pr R ({y0_p}ᶜ : Set M) m (push R (m + 1 - 1) (jB B) (push R m (eB : C(A, ↥B)) (-z0_ch))) = 0
  rw [e2, map_neg, ← pairMap_pr R ({a0_p}ᶜ : Set A) ({y0_p}ᶜ : Set M) i0_p hi0p m z0_ch,
    hz0_ch, hdiff, add_neg_cancel]

private theorem herr3_supp_aux
    {R : Type} [CommRing R] {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M]
    (y1_p : Y) (y0_p : M)
    (f0_p : C(M, Y)) (hf0p : Set.MapsTo f0_p ({y0_p}ᶜ) ({y1_p}ᶜ))
    (G_p : Set Y) (m : ℕ)
    (z1 : (singularPair R ({y1_p}ᶜ : Set Y)).cycles (m + 1))
    (a : (singularPair R ({y0_p}ᶜ : Set M)).X (m + 1))
    (b : (singularPair R (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p)).X (m + 1))
    (w1 : (singularPair R ({y1_p}ᶜ : Set Y)).X (m + 2))
    (hw1 : ((singularPair R ({y1_p}ᶜ : Set Y)).d (m + 2) (m + 1)).hom w1 =
      ((singularPair R ({y1_p}ᶜ : Set Y)).iCycles (m + 1)).hom z1)
    (hsum : ((singularPair R ({y1_p}ᶜ : Set Y)).iCycles (m + 1)).hom z1 =
      ((pairMap R ({y0_p}ᶜ : Set M) ({y1_p}ᶜ : Set Y) f0_p hf0p).f (m + 1)).hom a +
      ((pairMap R (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p) ({y1_p}ᶜ : Set Y)
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h)).f (m + 1)).hom b)
    (a_ch : singularChain R M (m + 1))
    (ha_ch : pr R ({y0_p}ᶜ : Set M) (m + 1) a_ch = a)
    (b_ch : singularChain R ↥G_p (m + 1))
    (hb_ch : pr R (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p) (m + 1) b_ch = b)
    (w1_ch : singularChain R Y (m + 2))
    (hw1_ch : pr R ({y1_p}ᶜ : Set Y) (m + 2) w1_ch = w1) :
    push R (m + 1) f0_p a_ch +
      push R (m + 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥G_p, Y)) b_ch -
      bd R (m + 1) w1_ch ∈ supp R ({y1_p}ᶜ : Set Y) (m + 1) := by
  let jGp : C(↥G_p, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let hjGp : Set.MapsTo jGp (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p) ({y1_p}ᶜ : Set Y) :=
    fun _ h => h
  rw [← pr_eq_zero, map_sub, map_add]
  have e1 : pr R ({y1_p}ᶜ : Set Y) (m + 1) (push R (m + 1) f0_p a_ch) =
      ((pairMap R ({y0_p}ᶜ : Set M) ({y1_p}ᶜ : Set Y) f0_p hf0p).f (m + 1)).hom a := by
    rw [← ha_ch]
    exact (pairMap_pr R ({y0_p}ᶜ : Set M) ({y1_p}ᶜ : Set Y) f0_p hf0p (m + 1) a_ch).symm
  have e2 : pr R ({y1_p}ᶜ : Set Y) (m + 1) (push R (m + 1) jGp b_ch) =
      ((pairMap R (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p) ({y1_p}ᶜ : Set Y) jGp hjGp).f
        (m + 1)).hom b := by
    rw [← hb_ch]
    exact (pairMap_pr R _ _ jGp hjGp (m + 1) b_ch).symm
  have e3 : pr R ({y1_p}ᶜ : Set Y) (m + 1) (bd R (m + 1) w1_ch) =
      ((singularPair R ({y1_p}ᶜ : Set Y)).d (m + 2) (m + 1)).hom w1 := by
    rw [← hw1_ch]
    exact (proj_d R ({y1_p}ᶜ : Set Y) (m + 1) w1_ch).symm
  rw [e1, e2, e3, ← hsum, hw1, sub_self]

private theorem cl_of_lift_iCycles
    {R : Type} [CommRing R] {A : Type} [TopologicalSpace A]
    (U : Set A) (m : ℕ) (z0 : (singularPair R U).cycles m)
    (δ0 : (singularPair R U).homology m)
    (hz0 : ((singularPair R U).homologyπ m).hom z0 = δ0)
    (z0_ch : singularChain R A m)
    (hz0_ch : pr R U m z0_ch = ((singularPair R U).iCycles m).hom z0)
    (hz0_rel : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R U m z0_ch) :
    cl R U m z0_ch = δ0 := by
  rw [cl_of hz0_rel, ← hz0]
  exact chainClass_eq (singularPair R U) m (pr R U m z0_ch) hz0_rel z0 hz0_ch.symm

set_option maxHeartbeats 200000 in
/-- Step 1 of `cornerSplitRel_zero_data`: lift chains and establish relative support bounds. -/
private theorem cornerSplitRel_zero_chains
    {R : Type} [CommRing R]
    {Y M A : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace A]
    (B : Set M)
    (eB : A ≃ₜ ↥B)
    (y1_p : Y) (y0_p : M) (a0_p : A) (hy0B : y0_p ∈ B) (heBa0 : eB a0_p = ⟨y0_p, hy0B⟩)
    (f0_p : C(M, Y)) (hf0p : Set.MapsTo f0_p ({y0_p}ᶜ) ({y1_p}ᶜ))
    (i0_p : C(A, M)) (hi0p : Set.MapsTo i0_p ({a0_p}ᶜ) ({y0_p}ᶜ))
    (heB_comp : (jB B).comp (eB : C(A, ↥B)) = i0_p)
    (G_p : Set Y)
    (m : ℕ)
    (δ0 : (singularPair R ({a0_p}ᶜ : Set A)).homology m)
    (hrel : CornerSplitRel R y1_p y0_p a0_p f0_p hf0p i0_p hi0p G_p (m + 1) m 0 δ0) :
    ∃ (a_ch : singularChain R M (m + 1)) (b_ch : singularChain R ↥G_p (m + 1))
      (z0_ch : singularChain R A m) (w1_ch : singularChain R Y (m + 2)),
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({a0_p}ᶜ : Set A) m z0_ch ∧
      cl R ({a0_p}ᶜ : Set A) m z0_ch = δ0 ∧
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({⟨y0_p, hy0B⟩}ᶜ : Set ↥B) m
        (push R m (eB : C(A, ↥B)) (-z0_ch)) ∧
      dd (m + 1) a_ch + push R (m + 1 - 1) (jB B) (push R m (eB : C(A, ↥B)) (-z0_ch)) ∈
        supp R ({y0_p}ᶜ : Set M) (m + 1 - 1) ∧
      push R (m + 1) f0_p a_ch +
        push R (m + 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥G_p, Y)) b_ch -
        bd R (m + 1) w1_ch ∈ supp R ({y1_p}ᶜ : Set Y) (m + 1) := by
  obtain ⟨z1, a, b, z0, hz1, hz0, hsum, hdiff⟩ := hrel
  obtain ⟨w1, hw1⟩ := (homologyπ_eq_zero (singularPair R ({y1_p}ᶜ : Set Y)) (m + 1) z1).mp hz1
  obtain ⟨a_ch, ha_ch⟩ := pr_surj (R := R) ({y0_p}ᶜ : Set M) (m + 1) a
  obtain ⟨b_ch, hb_ch⟩ := pr_surj (R := R) (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p) (m + 1) b
  obtain ⟨z0_ch, hz0_ch⟩ := pr_surj (R := R) ({a0_p}ᶜ : Set A) m
    (((singularPair R ({a0_p}ᶜ : Set A)).iCycles m).hom z0)
  obtain ⟨w1_ch, hw1_ch⟩ := pr_surj (R := R) ({y1_p}ᶜ : Set Y) (m + 2) w1
  have hz0_rel : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({a0_p}ᶜ : Set A) m z0_ch :=
    rel_of_lift_iCycles ({a0_p}ᶜ : Set A) m z0 z0_ch hz0_ch
  have hz0_cl : cl R ({a0_p}ᶜ : Set A) m z0_ch = δ0 :=
    cl_of_lift_iCycles ({a0_p}ᶜ : Set A) m z0 δ0 hz0 z0_ch hz0_ch hz0_rel
  have hneg_rel : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({a0_p}ᶜ : Set A) m (-z0_ch) := by
    have h := rel_smul (-1 : R) hz0_rel
    rwa [neg_one_smul] at h
  have heB_maps : Set.MapsTo (eB : C(A, ↥B)) ({a0_p}ᶜ : Set A) ({⟨y0_p, hy0B⟩}ᶜ : Set ↥B) := by
    intro p hp hEq
    exact hp (eB.injective ((Set.mem_singleton_iff.mp hEq).trans heBa0.symm))
  have ha'_rel0 : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({⟨y0_p, hy0B⟩}ᶜ : Set ↥B) m
      (push R m (eB : C(A, ↥B)) (-z0_ch)) :=
    (pm_cl (R := R) (eB : C(A, ↥B)) heB_maps hneg_rel).1
  have herr2_supp : dd (m + 1) a_ch +
      push R (m + 1 - 1) (jB B) (push R m (eB : C(A, ↥B)) (-z0_ch)) ∈
      supp R ({y0_p}ᶜ : Set M) (m + 1 - 1) :=
    herr2_supp_aux B eB y0_p a0_p i0_p hi0p heB_comp m a z0 hdiff a_ch ha_ch z0_ch hz0_ch
  have herr3_supp : push R (m + 1) f0_p a_ch +
      push R (m + 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥G_p, Y)) b_ch -
      bd R (m + 1) w1_ch ∈ supp R ({y1_p}ᶜ : Set Y) (m + 1) :=
    herr3_supp_aux y1_p y0_p f0_p hf0p G_p m z1 a b w1 hw1 hsum a_ch ha_ch b_ch hb_ch w1_ch hw1_ch
  exact ⟨a_ch, b_ch, z0_ch, w1_ch, hz0_rel, hz0_cl, ha'_rel0, herr2_supp, herr3_supp⟩

private theorem rel_to_dd_supp {R Z : Type} [CommRing R] [TopologicalSpace Z] [T2Space Z]
    (U : Set Z) (k : ℕ) (c : singularChain R Z k)
    (h : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R U k c) :
    dd k c ∈ supp R U (k - 1) :=
  (rel_iff_dd k U c).mp h

/-- Build an open neighborhood `N` of `y0_p` (and `W3` of `y1_p`) carrying relief-stalk `Data`. -/
private theorem mk_relief_nbhd
    {R : Type} [CommRing R]
    {Y M : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace M] [T2Space M]
    (B : Set M) (y1_p : Y) (y0_p : M) (hy0B : y0_p ∈ B)
    (f0_p : C(M, Y)) (hf0y0 : f0_p y0_p = y1_p)
    (m : ℕ)
    (a' : singularChain R ↥B m)
    (a_ch : singularChain R M (m + 1))
    (err3 : singularChain R Y (m + 1))
    (ha'_rel0 : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({⟨y0_p, hy0B⟩}ᶜ : Set ↥B) m a')
    (herr2_supp : dd (m + 1) a_ch + push R (m + 1 - 1) (jB B) a' ∈
      supp R ({y0_p}ᶜ : Set M) (m + 1 - 1))
    (herr3_supp : err3 ∈ supp R ({y1_p}ᶜ : Set Y) (m + 1)) :
    ∃ (N : Opens M) (W3 : Opens Y),
      y0_p ∈ N ∧
      (∀ u ∈ (N : Set M), f0_p u ∈ (W3 : Set Y)) ∧
      Data (m + 1) (N : Set M) a' a_ch ∧
      err3 ∈ supp R (W3 : Set Y)ᶜ (m + 1) := by
  have hdd_a'_supp := rel_to_dd_supp _ m a' ha'_rel0
  obtain ⟨U1, hy0U1, hU1_supp⟩ := exists_open_nhd_supp (⟨y0_p, hy0B⟩ : ↥B) (m - 1) (dd m a') hdd_a'_supp
  obtain ⟨V1_set, hV1_open, hV1_pre⟩ := isOpen_induced_iff.mp U1.2
  have hy0V1 : y0_p ∈ V1_set := by
    have : (⟨y0_p, hy0B⟩ : ↥B) ∈ Subtype.val ⁻¹' V1_set := by rw [hV1_pre]; exact hy0U1
    exact this
  let V1 : Opens M := ⟨V1_set, hV1_open⟩
  obtain ⟨V2, hy0V2, hV2_supp⟩ := exists_open_nhd_supp y0_p (m + 1 - 1) _ herr2_supp
  obtain ⟨W3, hy1W3, hW3_supp⟩ := exists_open_nhd_supp y1_p (m + 1) _ herr3_supp
  let V3 : Opens M := ⟨f0_p ⁻¹' (W3 : Set Y), W3.2.preimage f0_p.continuous⟩
  have hy0V3 : y0_p ∈ V3 := by show f0_p y0_p ∈ W3; rw [hf0y0]; exact hy1W3
  let N : Opens M := V1 ⊓ V2 ⊓ V3
  have hy0N : y0_p ∈ N := ⟨⟨hy0V1, hy0V2⟩, hy0V3⟩
  have hdata : Data (m + 1) (N : Set M) a' a_ch := by
    refine ⟨?_, ?_⟩
    · rw [rel_iff_dd]
      refine supp_mono ?_ (m - 1) hU1_supp
      intro u hu
      show u.1 ∉ (N : Set M)
      intro huN
      have huV1 : u ∈ Subtype.val ⁻¹' V1_set := huN.1.1
      rw [hV1_pre] at huV1
      exact hu huV1
    · refine supp_mono ?_ (m + 1 - 1) hV2_supp
      intro u hu huN
      exact hu huN.1.2
  exact ⟨N, W3, hy0N, fun _ hu => hu.2, hdata, hW3_supp⟩

set_option maxHeartbeats 400000 in
/-- Abstract relief-stalk vanishing for `CornerSplitRel` when `α1 = 0`. -/
private theorem cornerSplitRel_zero_of_relief
    {R : Type} [CommRing R]
    {Y M A : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace M] [T2Space M]
    [TopologicalSpace A] [T2Space A]
    (B : Set M) (hB_closed : IsClosed B)
    (eB : A ≃ₜ ↥B)
    (y1_p : Y) (y0_p : M) (a0_p : A) (hy0B : y0_p ∈ B) (heBa0 : eB a0_p = ⟨y0_p, hy0B⟩)
    (f0_p : C(M, Y)) (hf0p : Set.MapsTo f0_p ({y0_p}ᶜ) ({y1_p}ᶜ)) (hf0y0 : f0_p y0_p = y1_p)
    (i0_p : C(A, M)) (hi0p : Set.MapsTo i0_p ({a0_p}ᶜ) ({y0_p}ᶜ))
    (heB_comp : (jB B).comp (eB : C(A, ↥B)) = i0_p)
    (G_p : Set Y)
    (m : ℕ)
    (χ : PartialHomeomorph M (Half m))
    (hy0χ : y0_p ∈ χ.source)
    (hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0)
    (h_notG : ∀ x : M, x ∉ B → f0_p x ∉ G_p)
    (h_inj : ∀ (x : M) (_ : x ∉ B) (hf0x : Set.MapsTo f0_p ({x}ᶜ) ({f0_p x}ᶜ)),
      Function.Injective (pm (R := R) ({x}ᶜ) ({f0_p x}ᶜ) f0_p hf0x (m + 1)))
    (hf0_inj : Function.Injective f0_p)
    (δ0 : (singularPair R ({a0_p}ᶜ : Set A)).homology m)
    (hrel : CornerSplitRel R y1_p y0_p a0_p f0_p hf0p i0_p hi0p G_p (m + 1) m 0 δ0) :
    δ0 = 0 := by
  let jGp : C(↥G_p, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨a_ch, b_ch, z0_ch, w1_ch, hz0_rel, hz0_cl, ha'_rel0, herr2_supp, herr3_supp⟩ :=
    cornerSplitRel_zero_chains B eB y1_p y0_p a0_p hy0B heBa0 f0_p hf0p i0_p hi0p heB_comp G_p m δ0 hrel
  let a' : singularChain R ↥B m := push R m (eB : C(A, ↥B)) (-z0_ch)
  obtain ⟨N, W3, hy0N, hNW3, hdata, hW3_supp⟩ :=
    mk_relief_nbhd B y1_p y0_p hy0B f0_p hf0y0 m a' a_ch _ ha'_rel0 herr2_supp herr3_supp
  obtain ⟨D⟩ := exists_datum R hB_closed m χ hχ ⟨y0_p, hy0B⟩ hy0χ N hy0N
  obtain ⟨r, hI, hBd⟩ := D.main (N : Set M) a' a_ch hdata D.hKN
  obtain ⟨x, hxW, hxB⟩ := D.hne
  have hxK : x ∈ D.K := D.hWK hxW
  have hxN : x ∈ (N : Set M) := D.hKN hxK
  have hfx_notG : f0_p x ∉ G_p := h_notG x hxB
  have hb_supp : push R (m + 1) jGp b_ch ∈ supp R ({f0_p x}ᶜ : Set Y) (m + 1) := by
    have hsub : G_p ⊆ ({f0_p x}ᶜ : Set Y) := by
      intro y hy hEq
      rw [Set.mem_singleton_iff] at hEq
      exact hfx_notG (hEq ▸ hy)
    exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono hsub (m + 1)
      (push_mem_supp R G_p (m + 1) b_ch)
  have herr3_x : push R (m + 1) f0_p a_ch + push R (m + 1) jGp b_ch - bd R (m + 1) w1_ch ∈
      supp R ({f0_p x}ᶜ : Set Y) (m + 1) := by
    refine supp_mono ?_ (m + 1) hW3_supp
    intro y hy hEq
    exact hy (Set.mem_singleton_iff.mp hEq ▸ hNW3 x hxN)
  have hpush_bd : push R (m + 1) f0_p a_ch - bd R (m + 1) w1_ch ∈
      supp R ({f0_p x}ᶜ : Set Y) (m + 1) := by
    have heq : push R (m + 1) f0_p a_ch - bd R (m + 1) w1_ch =
        (push R (m + 1) f0_p a_ch + push R (m + 1) jGp b_ch - bd R (m + 1) w1_ch) -
          push R (m + 1) jGp b_ch := by abel
    rw [heq]
    exact Submodule.sub_mem _ herr3_x hb_supp
  have ha_rel_x : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set M) (m + 1) a_ch :=
    data_relI hdata x hxN hxB
  have hf0_maps_x : Set.MapsTo f0_p ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) :=
    fun _ hu hEq => hu (hf0_inj (Set.mem_singleton_iff.mp hEq))
  have hpm_x := pm_cl (R := R) f0_p hf0_maps_x ha_rel_x
  have hcl_fx_zero : cl R ({f0_p x}ᶜ : Set Y) (m + 1) (push R (m + 1) f0_p a_ch) = 0 :=
    (cl_eq_zero_iff hpm_x.1).mpr ⟨w1_ch, hpush_bd⟩
  have hcl_x_zero : cl R ({x}ᶜ : Set M) (m + 1) a_ch = 0 := by
    apply h_inj x hxB hf0_maps_x
    rw [hpm_x.2, hcl_fx_zero, map_zero]
  have hr0 : r = 0 := by
    have h1 := hI x hxK hxB
    rw [hcl_x_zero] at h1
    exact (D.genI x hxW hxB).1 (by simp only [zero_smul]; exact h1.symm)
  have ha'_zero : cl R ({⟨y0_p, hy0B⟩}ᶜ : Set ↥B) m a' = 0 := by
    change cl R ({⟨y0_p, hy0B⟩}ᶜ : Set ↥B) (m + 1 - 1) a' = 0
    rw [hBd ⟨y0_p, hy0B⟩ (D.hWK D.hzW), hr0, zero_smul]
  have hneg_zero : cl R ({a0_p}ᶜ : Set A) m (-z0_ch) = 0 := by
    have heB_symm_maps : Set.MapsTo (eB.symm : C(↥B, A))
        ({⟨y0_p, hy0B⟩}ᶜ : Set ↥B) ({a0_p}ᶜ : Set A) := by
      intro u hu hEq
      have h1 : u = ⟨y0_p, hy0B⟩ := by
        calc u = eB (eB.symm u) := (eB.apply_symm_apply u).symm
          _ = eB a0_p := congrArg eB (Set.mem_singleton_iff.mp hEq)
          _ = ⟨y0_p, hy0B⟩ := heBa0
      exact hu (Set.mem_singleton_iff.mpr h1)
    have hpm_symm := (pm_cl (R := R) (eB.symm : C(↥B, A)) heB_symm_maps ha'_rel0).2
    have hpush_inv : push R m (eB.symm : C(↥B, A)) a' = -z0_ch := by
      dsimp only [a']
      rw [← push_comp]
      have hcomp_id : (eB.symm : C(↥B, A)).comp (eB : C(A, ↥B)) = ContinuousMap.id A := by
        ext u; exact eB.left_inv u
      rw [hcomp_id, push_id]
    rw [← hpush_inv, ← hpm_symm, ha'_zero, map_zero]
  have hneg_eq : cl R ({a0_p}ᶜ : Set A) m (-z0_ch) = -δ0 := by
    have h1 := cl_smul (-1 : R) hz0_rel
    rw [neg_one_smul, neg_one_smul, hz0_cl] at h1
    exact h1
  rw [hneg_eq, neg_eq_zero] at hneg_zero
  exact hneg_zero

private theorem prodCornerRel_unique_aux
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (t s : S) (hts : t < s)
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1) (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (mt : ℕ) (hmt : GA.regDim (closedAtlas SA hv t) I = mt + 1)
    (χ0 : PartialHomeomorph ((closedAtlas SA hv t).Regular I) (Half mt))
    (hy0χ0 : y0.val ∈ χ0.source)
    (hχ0 : ∀ w ∈ χ0.source, w ∈ GA.bdSet (closedAtlas SA hv t) I ↔ (χ0 w).1.1 = 0)
    (n1 n0 : ℕ)
    (hn1 : n1 = mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1)
    (hn0 : n0 = mt + GA.dimE SA.atlas.lab (Finset.univ \ I))
    (hf0p : Set.MapsTo
      (ContinuousMap.mk
        (fun z : (closedAtlas SA hv t).Regular I × GA.E SA.atlas.lab (Finset.univ \ I) =>
          (faceIncl SA hv t s hts I z.1, z.2))
        ((faceIncl SA hv t s hts I).continuous.prodMap continuous_id))
      ({(y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ)
      ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ))
    (hi0p : Set.MapsTo
      (ContinuousMap.mk
        (fun z : GA.BoundaryRegular (closedAtlas SA hv t) I × GA.E SA.atlas.lab (Finset.univ \ I) =>
          (z.1.val, z.2))
        (continuous_subtype_val.prodMap continuous_id))
      ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ)
      ({(y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ))
    (δ0 : (singularPair R
      ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
        Set (GA.BoundaryRegular (closedAtlas SA hv t) I × GA.E SA.atlas.lab (Finset.univ \ I)))).homology n0)
    (hrel : CornerSplitRel R
      (inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
      (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
      (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
      ⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
        (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩ hf0p
      ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩ hi0p
      (otherFaces SA hv t s hts I ×ˢ (Set.univ : Set (GA.E SA.atlas.lab (Finset.univ \ I))))
      n1 n0 0 δ0) :
    δ0 = 0 := by
  subst hn1 hn0
  let At := closedAtlas SA hv t
  let As := closedAtlas SA hv s
  let E_comp := GA.E SA.atlas.lab (Finset.univ \ I)
  let q : ℕ := GA.dimE SA.atlas.lab (Finset.univ \ I)
  let m : ℕ := mt + q
  let M := At.Regular I × E_comp
  let A := GA.BoundaryRegular At I × E_comp
  let B : Set M := GA.bdSet At I ×ˢ (Set.univ : Set E_comp)
  have hB_closed : IsClosed B :=
    ((SA.isClosed_chartClosedBd t I).preimage continuous_subtype_val).prod isClosed_univ
  let eB : A ≃ₜ ↥B :=
    { toFun := fun p => ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
      invFun := fun u => (⟨u.1.1, u.2.1⟩, u.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prod_mk
          (continuous_snd.comp continuous_subtype_val) }
  have hfq : Module.finrank ℝ E_comp = q :=
    VA.finrank_obstruction SA.atlas.lab (Finset.univ \ I)
  let χ : PartialHomeomorph M (Half m) := prodHalfChart mt q hfq χ0
  refine cornerSplitRel_zero_of_relief B hB_closed eB
    (inclBd SA hv t s hts I y0, (0 : E_comp)) (y0.val, (0 : E_comp)) (y0, (0 : E_comp))
    ⟨y0.property, trivial⟩ rfl
    (ContinuousMap.mk (fun z : M => (faceIncl SA hv t s hts I z.1, z.2))
      ((faceIncl SA hv t s hts I).continuous.prodMap continuous_id)) hf0p rfl
    (ContinuousMap.mk (fun z : A => (z.1.val, z.2))
      (continuous_subtype_val.prodMap continuous_id)) hi0p
    (by ext ⟨⟨_, _⟩, _⟩ <;> rfl)
    (otherFaces SA hv t s hts I ×ˢ (Set.univ : Set E_comp))
    m χ ((prodHalfChart_source mt q hfq χ0 (y0.val, (0 : E_comp))).mpr hy0χ0)
    (fun z hz => by
      rw [prodHalfChart_source] at hz
      rw [prodHalfChart_fst]
      exact ⟨fun hzB => (hχ0 z.1 hz).mp hzB.1, fun h0 => ⟨(hχ0 z.1 hz).mpr h0, trivial⟩⟩)
    (fun x hxB hmem => by
      rcases hmem.1 with ⟨u, hus, hut, hle⟩
      have hx_level : SA.chartLevel I x.1.val.val = t := by
        have hnotlt : ¬ SA.chartLevel I x.1.val.val < t := fun hlt => hxB ⟨hlt, trivial⟩
        exact (lt_or_eq_of_le x.1.val.property).resolve_left hnotlt
      have htu : t < u := lt_of_le_of_ne (hx_level ▸ hle) (Ne.symm hut)
      exact no_between SA htu hus hdim I x.1.val.val x.1.property hx_level)
    (fun x hxB hf0x => faceIncl_prod_inj SA hv R t s hts hdim I x hxB (m + 1) hf0x)
    (fun u v h => Prod.ext
      (kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val (Prod.ext_iff.mp h).1))
      (Prod.ext_iff.mp h).2)
    δ0 hrel

theorem prodCornerRel_unique
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (t s : S) (hts : t < s)
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1) (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (α1 : (boundarySlicePair (closedAtlas SA hv s) R I
      (inclBd SA hv t s hts I y0)).homology
      (GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (α0 α0' : (boundarySlicePair (closedAtlas SA hv t) R I y0).homology
      (GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (h1 : ProdCornerRel SA hv R t s hts I y0 α1 α0)
    (h2 : ProdCornerRel SA hv R t s hts I y0 α1 α0') :
    α0 = α0' := by
  have hsub := cornerSplitRel_sub h1 h2
  obtain ⟨mt, hmt, χ0, hy0χ0, hχ0⟩ := half_chart (closedAtlas SA hv t) I y0.val y0.property
  have hms : GA.regDim (closedAtlas SA hv s) I = mt + 2 :=
    regDim_closedAtlas_step SA hv hdim I hmt
  have hdiff0 : α0 - α0' = 0 :=
    prodCornerRel_unique_aux SA hv R t s hts hdim I y0 mt hmt χ0 hy0χ0 hχ0
      (GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
      (GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
      (by omega) (by omega) _ _ (α0 - α0') hsub
  exact sub_eq_zero.mp hdiff0

end UniquenessHelpers

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise

end
