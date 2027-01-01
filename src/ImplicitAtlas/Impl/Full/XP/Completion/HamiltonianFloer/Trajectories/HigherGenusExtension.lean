import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Formal extension of stable genus-0 metrics/charts to `DM.CurveMetrics` / `DM.CurveCharts`

Constructs a formal extension from stable genus-0 slots `(0, 2 + r)` (`r ≥ 1`) to full
`DM.CurveMetrics` and `DM.CurveCharts`:
1. `emptyCurvePatch g n : DM.CurvePatch g n` (`B = Empty, T = Empty, G = Unit`) is strictly a
   formal empty-patch extension inhabiting the function type `DM.CurveCharts` on unconstrained
   higher-genus (`g > 0`) and unstable (`n < 3`) slots; it is NOT a covering atlas of higher-genus
   curve spaces.
2. `fibreDisjointMetric g k : MetricSpace (DM.PointedClasses g k)` puts a bounded compact-quotient
   metric (diameter `≤ 1`) on each finite-automorphism-group quotient fibre `C / Aut(C)` and
   distance `2` between distinct fibres, satisfying `∀ A : DM.StableMarked g k, Continuous (GW.intoUniversal A)`.
3. `extendCurveMetrics_continuousFibres` proves `GW.ContinuousFibres (extendCurveMetrics curves0 points0)`
   conditionally on the stable genus-0 fibre continuity hypothesis `hFib0`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.HigherGenusExtension

section EmptyPatch

/-- Empty manifold charted on any model space `E`. -/
def emptyChartedSpace (E : Type) [TopologicalSpace E] : ChartedSpace E Empty where
  atlas := ∅
  chartAt x := Empty.elim x
  mem_chart_source x := Empty.elim x
  chart_mem_atlas x := Empty.elim x

theorem empty_isManifold {𝕜 : Type} [NontriviallyNormedField 𝕜] {E H : Type}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) :
    letI := emptyChartedSpace H
    IsManifold I n Empty := by
  letI := emptyChartedSpace H
  apply isManifold_of_contDiffOn
  intro e _ he
  exact False.elim he

/-- The empty `DM.CurvePatch g n` (`B = Empty`, `T = Empty`, `G = Unit`). -/
def emptyCurvePatch (g n : ℕ) : DM.CurvePatch g n := by
  letI cB : ChartedSpace (DM.BaseModel g n) Empty := emptyChartedSpace _
  letI cT : ChartedSpace (DM.TotalModel g n) Empty := emptyChartedSpace _
  haveI aB : IsManifold 𝓘(ℂ, DM.BaseModel g n) ω Empty := empty_isManifold 𝓘(ℂ, DM.BaseModel g n) ω
  haveI aT : IsManifold 𝓘(ℂ, DM.TotalModel g n) ω Empty := empty_isManifold 𝓘(ℂ, DM.TotalModel g n) ω
  haveI sB : IsManifold 𝓘(ℝ, DM.BaseModel g n) ∞ Empty := empty_isManifold 𝓘(ℝ, DM.BaseModel g n) ∞
  haveI sT : IsManifold 𝓘(ℝ, DM.TotalModel g n) ∞ Empty := empty_isManifold 𝓘(ℝ, DM.TotalModel g n) ∞
  let F : AN.NodalCurveFamily Empty Empty n :=
    { proj := Empty.elim
      mark := fun _ => Empty.elim
      mark_section := fun _ s => Empty.elim s
      distinct := fun s => Empty.elim s
      proj_continuous := continuous_of_discreteTopology
      mark_continuous := fun _ => continuous_of_discreteTopology }
  let geom : AN.NodalGeometry F 𝓘(ℝ, DM.BaseModel g n) 𝓘(ℝ, DM.TotalModel g n) :=
    { base := sB
      total := sT
      base_finite := inferInstance
      total_finite := inferInstance
      base_hausdorff := inferInstance
      total_hausdorff := inferInstance
      projection := fun x => Empty.elim x
      sections := fun _ x => Empty.elim x
      marked_smooth := fun _ s => Empty.elim s
      open_smooth := isOpen_discrete _
      nodes := fun c => Empty.elim c
      norm := fun s => Empty.elim s
      j := fun c => Empty.elim c
      sq := fun c => Empty.elim c
      smooth_j := ⟨fun p => Empty.elim p.proj, fun p _ => Empty.elim p.proj, fun c => Empty.elim c⟩
      compatible := fun s => Empty.elim s }
  exact
    { B := Empty
      topB := inferInstance
      chartsB := cB
      analyticB := aB
      T := Empty
      topT := inferInstance
      chartsT := cT
      analyticT := aT
      F := F
      geom := geom
      hol := fun x => Empty.elim x
      proper := fun _ _ => Set.Subsingleton.isCompact (fun x => Empty.elim x)
      sections := fun _ x => Empty.elim x
      obj := Empty.elim
      realise := fun b => Empty.elim b
      mark := fun b => Empty.elim b
      norm := fun b => Empty.elim b
      descent := fun b => Empty.elim b
      G := Unit
      grp := inferInstance
      fin := inferInstance
      baseAction := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
      totalAction := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
      actB := fun _ x => Empty.elim x
      actT := fun _ x => Empty.elim x
      equivariant := fun _ z => Empty.elim z
      lift := fun _ b => Empty.elim b
      transport := fun _ b => Empty.elim b
      full := fun b => Empty.elim b }

end EmptyPatch

section FibreQuotientMetric

/-- A Hausdorff continuous image of a compact second-countable space is second-countable. -/
theorem secondCountable_of_compact_surjective {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y]
    (q : X → Y) (hq : Continuous q) (hsurj : Function.Surjective q) :
    SecondCountableTopology Y := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  haveI : Countable B := hB_count.to_subtype
  have hclosed : IsClosedMap q := hq.isClosedMap
  let Uset : Finset B → Set X := fun F => ⋃ b ∈ F, (b : Set X)
  let Vset : Finset B → Set Y := fun F => (q '' (Uset F)ᶜ)ᶜ
  have hV_open : ∀ F : Finset B, IsOpen (Vset F) := by
    intro F
    have hU_open : IsOpen (Uset F) :=
      isOpen_biUnion fun b _ => hB_basis.isOpen b.2
    exact (hclosed _ hU_open.isClosed_compl).isOpen_compl
  have hbasis : TopologicalSpace.IsTopologicalBasis (Set.range Vset) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨F, rfl⟩
      exact hV_open F
    · intro y W hyW hW
      have hfib_compact : IsCompact (q ⁻¹' {y}) :=
        (isClosed_singleton.preimage hq).isCompact
      have hfib_sub : q ⁻¹' {y} ⊆ q ⁻¹' W := fun x hx => by
        have : q x = y := hx
        rw [Set.mem_preimage, this]
        exact hyW
      have hcover : ∀ x ∈ q ⁻¹' {y}, ∃ b : B, x ∈ (b : Set X) ∧ (b : Set X) ⊆ q ⁻¹' W := by
        intro x hx
        obtain ⟨b, hbB, hxb, hbW⟩ :=
          hB_basis.mem_nhds_iff.mp ((hW.preimage hq).mem_nhds (hfib_sub hx))
        exact ⟨⟨b, hbB⟩, hxb, hbW⟩
      choose b hxb hbW using hcover
      have hopen_cov : q ⁻¹' {y} ⊆ ⋃ x : q ⁻¹' {y}, (b x.1 x.2 : Set X) :=
        fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxb x hx⟩
      obtain ⟨t, ht⟩ := hfib_compact.elim_finite_subcover
        (fun x : q ⁻¹' {y} => (b x.1 x.2 : Set X))
        (fun x => hB_basis.isOpen (b x.1 x.2).2) hopen_cov
      let F : Finset B := t.image fun x => b x.1 x.2
      have hU_sub : Uset F ⊆ q ⁻¹' W := by
        intro x hx
        simp only [Uset, Set.mem_iUnion] at hx
        obtain ⟨b₀, hb₀, hxb₀⟩ := hx
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hb₀
        exact hbW p.1 p.2 hxb₀
      have hfib_U : q ⁻¹' {y} ⊆ Uset F := by
        intro x hx
        have hx' := ht hx
        simp only [Set.mem_iUnion] at hx'
        obtain ⟨p, hp, hxp⟩ := hx'
        simp only [Uset, Set.mem_iUnion]
        exact ⟨b p.1 p.2, Finset.mem_image_of_mem _ hp, hxp⟩
      refine ⟨Vset F, ⟨F, rfl⟩, ?_, ?_⟩
      · intro hmem
        obtain ⟨x, hxUc, hxy⟩ := hmem
        exact hxUc (hfib_U hxy)
      · intro z hz
        obtain ⟨x, rfl⟩ := hsurj z
        by_contra hxW
        apply hz
        exact ⟨x, fun hxU => hxW (hU_sub hxU), rfl⟩
  exact ⟨⟨Set.range Vset, Set.countable_range Vset, hbasis.eq_generateFrom⟩⟩

/-- Bounded metric `min (dist x y) 1` on `Y`. -/
def capMetricOne {Y : Type*} (m : MetricSpace Y) : MetricSpace Y where
  dist x y := min (@dist Y m.toDist x y) 1
  dist_self x := by simp [m.dist_self x]
  dist_comm x y := by
    change min (@dist Y m.toDist x y) 1 = min (@dist Y m.toDist y x) 1
    rw [m.dist_comm x y]
  dist_triangle x y z := by
    change min (@dist Y m.toDist x z) 1 ≤ min (@dist Y m.toDist x y) 1 + min (@dist Y m.toDist y z) 1
    have htri := m.dist_triangle x y z
    have hxy : 0 ≤ @dist Y m.toDist x y := @dist_nonneg Y m.toPseudoMetricSpace x y
    have hyz : 0 ≤ @dist Y m.toDist y z := @dist_nonneg Y m.toPseudoMetricSpace y z
    by_cases h1 : @dist Y m.toDist x y ≤ 1 <;> by_cases h2 : @dist Y m.toDist y z ≤ 1
    · rw [min_eq_left h1, min_eq_left h2]
      exact le_trans (min_le_left _ _) htri
    · rw [min_eq_right (le_of_not_ge h2)]
      exact le_trans (min_le_right _ _) (by linarith [le_min hxy zero_le_one])
    · rw [min_eq_right (le_of_not_ge h1)]
      exact le_trans (min_le_right _ _) (by linarith [le_min hyz zero_le_one])
    · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
      exact le_trans (min_le_right _ _) (by norm_num)
  eq_of_dist_eq_zero {x y} h := by
    change min (@dist Y m.toDist x y) 1 = 0 at h
    have h0 : @dist Y m.toDist x y = 0 := by
      by_contra hne
      have hpos : 0 < @dist Y m.toDist x y :=
        lt_of_le_of_ne (@dist_nonneg Y m.toPseudoMetricSpace x y) (Ne.symm hne)
      have hmin : 0 < min (@dist Y m.toDist x y) 1 := lt_min hpos one_pos
      exact absurd h (ne_of_gt hmin)
    exact m.eq_of_dist_eq_zero h0

theorem capMetricOne_dist_le_one {Y : Type*} (m : MetricSpace Y) (x y : Y) :
    @dist Y (capMetricOne m).toDist x y ≤ 1 := min_le_right _ _

theorem capMetricOne_top {Y : Type*} (m : MetricSpace Y) :
    (capMetricOne m).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  ext U
  rw [@Metric.isOpen_iff Y (capMetricOne m).toPseudoMetricSpace,
    @Metric.isOpen_iff Y m.toPseudoMetricSpace]
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    refine ⟨min ε 1, lt_min hε one_pos, fun y hy => hball ?_⟩
    rw [@Metric.mem_ball Y m.toPseudoMetricSpace] at hy
    rw [@Metric.mem_ball Y (capMetricOne m).toPseudoMetricSpace]
    exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hy (min_le_left _ _))
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    refine ⟨min ε 1, lt_min hε one_pos, fun y hy => hball ?_⟩
    rw [@Metric.mem_ball Y (capMetricOne m).toPseudoMetricSpace] at hy
    rw [@Metric.mem_ball Y m.toPseudoMetricSpace]
    have hy1 : min (@dist Y m.toDist y x) 1 < 1 := lt_of_lt_of_le hy (min_le_right _ _)
    have hlt1 : @dist Y m.toDist y x < 1 := by
      by_contra hge
      rw [min_eq_right (le_of_not_gt hge)] at hy1
      exact lt_irrefl 1 hy1
    change min (@dist Y m.toDist y x) 1 < min ε 1 at hy
    rw [min_eq_left hlt1.le] at hy
    exact lt_of_lt_of_le hy (min_le_left _ _)

/-- Given a coarse class `x : DM.StableClasses g k`, the fibre of `PointedClasses g k` over `x`
admits a metric of diameter `≤ 1` making `GW.intoUniversal A` continuous for EVERY representative
`A : DM.StableMarked g k` of `x`. -/
theorem exists_fibre_metric_on_class {g k : ℕ} (x : DM.StableClasses g k) :
    ∃ d : MetricSpace {y : DM.PointedClasses g k //
        DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) y = x},
      (∀ u v, @dist _ d.toDist u v ≤ 1) ∧
      (∀ (A : DM.StableMarked g k) (hA : DM.DMcoarsePoint (DM.markedRelation g k) A = x),
        @Continuous A.val.curve.C _ _ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (fun z => ⟨GW.intoUniversal A z, hA⟩)) := by
  obtain ⟨A₀, hA₀⟩ := Quotient.exists_rep x
  let F := {y : DM.PointedClasses g k //
    DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) y = x}
  let q : A₀.val.curve.C → F := fun z => ⟨GW.intoUniversal A₀ z, hA₀⟩
  letI tF : TopologicalSpace F := TopologicalSpace.coinduced q inferInstance
  have hq_cont : @Continuous A₀.val.curve.C F _ tF q := continuous_coinduced_rng
  have hq_surj : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨B, z⟩, rfl⟩ := Quotient.exists_rep y
    have hiso : DM.MarkedIso (DM.markedRelation g k) B.val A₀.val :=
      (DM.DMcoarsePoint_eq (DM.markedRelation g k) B A₀).mp (hy.trans hA₀.symm)
    obtain ⟨e⟩ := DM.markedIso_iff_nonemptyIso.mp hiso
    refine ⟨e.hom z, Subtype.ext ?_⟩
    exact Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation g k))
      ⟨e.symm.hom, ⟨e.symm, rfl⟩, e.symm.hom_mark, e.hom.symm_apply_apply z⟩
  haveI hcompC : CompactSpace A₀.val.curve.C := A₀.val.curve.compactSpace_C
  haveI hT2C : T2Space A₀.val.curve.C := A₀.val.curve.t2Space_C
  haveI hcompF : CompactSpace F :=
    ⟨by
      rw [← Set.range_eq_univ.mpr hq_surj]
      exact isCompact_range hq_cont⟩
  haveI hfinG : Finite (DM.automorphismGroup (DM.markedRelation g k) A₀.val) := A₀.property
  have hfib_eq : ∀ z₁ z₂ : A₀.val.curve.C, q z₁ = q z₂ ↔
      ∃ γ : DM.automorphismGroup (DM.markedRelation g k) A₀.val, γ.1 z₁ = z₂ := by
    intro z₁ z₂
    constructor
    · intro h
      have h' : GW.intoUniversal A₀ z₁ = GW.intoUniversal A₀ z₂ := congrArg Subtype.val h
      obtain ⟨e, he, hm, hz⟩ :=
        Quotient.exact (s := DM.UniversalCurve.setoid (DM.markedRelation g k)) h'
      exact ⟨⟨e, he, hm⟩, hz⟩
    · rintro ⟨γ, hγ⟩
      exact Subtype.ext (Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation g k))
        ⟨γ.1, γ.2.1, γ.2.2, hγ⟩)
  have hγ_cont : ∀ γ : DM.automorphismGroup (DM.markedRelation g k) A₀.val,
      @Continuous A₀.val.curve.C A₀.val.curve.C A₀.val.curve.instTopC A₀.val.curve.instTopC
        (fun z => γ.1 z) := by
    intro γ
    obtain ⟨e, he⟩ := γ.2.1
    have hfun : (fun z : A₀.val.curve.C => (γ.1 z : A₀.val.curve.C)) = e.hom := by
      funext z
      exact congrArg (fun f : A₀.val.curve.C ≃ A₀.val.curve.C => f z) he.symm
    change @Continuous A₀.val.curve.C A₀.val.curve.C A₀.val.curve.instTopC A₀.val.curve.instTopC
      (fun z : A₀.val.curve.C => (γ.1 z : A₀.val.curve.C))
    rw [hfun]
    exact e.continuous_hom
  have hq_closed : IsClosedMap q := by
    intro S hS
    refine isClosed_coinduced.mpr ?_
    have hsat : q ⁻¹' (q '' S) =
        ⋃ γ : DM.automorphismGroup (DM.markedRelation g k) A₀.val, γ.1 ⁻¹' S := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨w, hw, hwz⟩
        obtain ⟨γ, hγ⟩ := (hfib_eq z w).mp hwz.symm
        exact ⟨γ, hγ.symm ▸ hw⟩
      · rintro ⟨γ, hγ⟩
        exact ⟨γ.1 z, hγ, ((hfib_eq z (γ.1 z)).mpr ⟨γ, rfl⟩).symm⟩
    rw [hsat]
    exact isClosed_iUnion_of_finite fun γ => hS.preimage (hγ_cont γ)
  have hfib_finite : ∀ y : F, (q ⁻¹' {y}).Finite := by
    intro y
    obtain ⟨z, rfl⟩ := hq_surj y
    have heq : q ⁻¹' {q z} =
        Set.range (fun γ : DM.automorphismGroup (DM.markedRelation g k) A₀.val => γ.1 z) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · intro h
        obtain ⟨γ, hγ⟩ := (hfib_eq z w).mp h.symm
        exact ⟨γ, hγ⟩
      · rintro ⟨γ, rfl⟩
        exact ((hfib_eq z (γ.1 z)).mpr ⟨γ, rfl⟩).symm
    rw [heq]
    exact Set.finite_range _
  haveI hT2F : T2Space F := by
    refine ⟨fun y₁ y₂ hne => ?_⟩
    have hdisj : Disjoint (q ⁻¹' {y₁}) (q ⁻¹' {y₂}) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      exact hne ((show q z = y₁ from h1).symm.trans (show q z = y₂ from h2))
    obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hU⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hfib_finite y₁).isCompact (hfib_finite y₂).isCompact hdisj
    have hopen : ∀ U : Set A₀.val.curve.C, IsOpen U → IsOpen (q '' Uᶜ)ᶜ := fun U hU =>
      (hq_closed _ hU.isClosed_compl).isOpen_compl
    have hmem : ∀ (y : F) (U : Set A₀.val.curve.C), q ⁻¹' {y} ⊆ U → y ∈ (q '' Uᶜ)ᶜ := by
      rintro y U hsub ⟨z, hzU, hzy⟩
      exact hzU (hsub hzy)
    refine ⟨(q '' U₁ᶜ)ᶜ, (q '' U₂ᶜ)ᶜ, hopen U₁ hU₁, hopen U₂ hU₂, hmem y₁ U₁ hs₁,
      hmem y₂ U₂ hs₂, ?_⟩
    rw [Set.disjoint_left]
    intro y h1 h2
    obtain ⟨z, rfl⟩ := hq_surj y
    have hz1 : z ∈ U₁ := by by_contra h; exact h1 ⟨z, h, rfl⟩
    have hz2 : z ∈ U₂ := by by_contra h; exact h2 ⟨z, h, rfl⟩
    exact Set.disjoint_left.mp hU hz1 hz2
  haveI hSCN : SecondCountableTopology A₀.val.curve.N := by
    haveI : ProperSpace ℂ := FiniteDimensional.proper ℝ ℂ
    exact ChartedSpace.secondCountable_of_sigmaCompact ℂ A₀.val.curve.N
  haveI hSCF : SecondCountableTopology F :=
    secondCountable_of_compact_surjective
      (q ∘ A₀.val.curve.ν) (hq_cont.comp A₀.val.curve.isQuotientMap.continuous)
      (hq_surj.comp A₀.val.curve.ν_surjective)
  haveI : TopologicalSpace.MetrizableSpace F := inferInstance
  let d₀ : MetricSpace F := TopologicalSpace.metrizableSpaceMetric F
  have hd₀_top : d₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = tF := rfl
  refine ⟨capMetricOne d₀, capMetricOne_dist_le_one d₀, ?_⟩
  intro A hA
  rw [capMetricOne_top, hd₀_top]
  have hiso : DM.MarkedIso (DM.markedRelation g k) A.val A₀.val :=
    (DM.DMcoarsePoint_eq (DM.markedRelation g k) A A₀).mp (hA.trans hA₀.symm)
  obtain ⟨e⟩ := DM.markedIso_iff_nonemptyIso.mp hiso
  have hfact : (fun z => (⟨GW.intoUniversal A z, hA⟩ : F)) = fun z => q (e.hom z) := by
    funext z
    apply Subtype.ext
    exact Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation g k))
      ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩
  rw [hfact]
  exact hq_cont.comp e.continuous_hom

/-- Helper choosing the fibre metric on `DM.PointedClasses g k` over `x : DM.StableClasses g k`. -/
def chosenFibreMetric {g k : ℕ} (x : DM.StableClasses g k) :
    MetricSpace {y : DM.PointedClasses g k //
      DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) y = x} :=
  Classical.choose (exists_fibre_metric_on_class x)

theorem chosenFibreMetric_le_one {g k : ℕ} (x : DM.StableClasses g k)
    (u v : {y : DM.PointedClasses g k //
      DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) y = x}) :
    @dist _ (chosenFibreMetric x).toDist u v ≤ 1 :=
  (Classical.choose_spec (exists_fibre_metric_on_class x)).1 u v

theorem chosenFibreMetric_cont {g k : ℕ} (x : DM.StableClasses g k)
    (A : DM.StableMarked g k) (hA : DM.DMcoarsePoint (DM.markedRelation g k) A = x) :
    @Continuous A.val.curve.C _ _
      (chosenFibreMetric x).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun z => ⟨GW.intoUniversal A z, hA⟩) :=
  (Classical.choose_spec (exists_fibre_metric_on_class x)).2 A hA

private theorem dist_comm_fib {g k : ℕ} {x y : DM.StableClasses g k} (h : x = y)
    (u : {z : DM.PointedClasses g k // DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) z = x})
    (v : {z : DM.PointedClasses g k // DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) z = y}) :
    @dist _ (chosenFibreMetric x).toDist u ⟨v.1, v.2.trans h.symm⟩ =
      @dist _ (chosenFibreMetric y).toDist v ⟨u.1, u.2.trans h⟩ := by
  subst h
  exact @dist_comm _ (chosenFibreMetric _).toPseudoMetricSpace u v

private theorem dist_triangle_fib {g k : ℕ} {x y z : DM.StableClasses g k} (hxy : x = y) (hyz : y = z)
    (u : {p : DM.PointedClasses g k // DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) p = x})
    (v : {p : DM.PointedClasses g k // DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) p = y})
    (w : {p : DM.PointedClasses g k // DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) p = z}) :
    @dist _ (chosenFibreMetric x).toDist u ⟨w.1, w.2.trans (hxy.trans hyz).symm⟩ ≤
      @dist _ (chosenFibreMetric x).toDist u ⟨v.1, v.2.trans hxy.symm⟩ +
        @dist _ (chosenFibreMetric y).toDist v ⟨w.1, w.2.trans hyz.symm⟩ := by
  subst hxy
  subst hyz
  exact @dist_triangle _ (chosenFibreMetric _).toPseudoMetricSpace u v w

/-- Disjoint-union metric on `DM.PointedClasses g k` (for any `g, k`) with bounded fibre metrics
and distance `2` between distinct fibres, satisfying `Continuous (GW.intoUniversal A)` for every
`A : DM.StableMarked g k`. -/
def fibreDisjointMetric (g k : ℕ) : MetricSpace (DM.PointedClasses g k) where
  dist u v :=
    if h : DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) u =
        DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) v then
      @dist _ (chosenFibreMetric (DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) u)).toDist
        ⟨u, rfl⟩ ⟨v, h.symm⟩
    else 2
  dist_self u := by
    change (if h : _ = _ then _ else 2) = 0
    simp only [dif_pos rfl]
    exact @dist_self _ (chosenFibreMetric _).toPseudoMetricSpace ⟨u, rfl⟩
  dist_comm u v := by
    change (if h : _ = _ then _ else 2) = (if h : _ = _ then _ else 2)
    by_cases h : DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) u =
        DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) v
    · rw [dif_pos h, dif_pos h.symm]
      exact dist_comm_fib h ⟨u, rfl⟩ ⟨v, rfl⟩
    · rw [dif_neg h, dif_neg (Ne.symm h)]
  dist_triangle u v w := by
    change (if h : _ = _ then _ else 2) ≤ (if h : _ = _ then _ else 2) + (if h : _ = _ then _ else 2)
    set proj := DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k)
    by_cases huv : proj u = proj v <;> by_cases hvw : proj v = proj w
    · have huw : proj u = proj w := huv.trans hvw
      rw [dif_pos huw, dif_pos huv, dif_pos hvw]
      exact dist_triangle_fib huv hvw ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩
    · have huw : proj u ≠ proj w := fun h => hvw (huv.symm.trans h)
      rw [dif_neg huw, dif_pos huv, dif_neg hvw]
      have hnn : 0 ≤ @dist _ (chosenFibreMetric (proj u)).toDist ⟨u, rfl⟩ ⟨v, huv.symm⟩ :=
        @dist_nonneg _ (chosenFibreMetric (proj u)).toPseudoMetricSpace _ _
      linarith
    · have huw : proj u ≠ proj w := fun h => huv (h.trans hvw.symm)
      rw [dif_neg huw, dif_neg huv, dif_pos hvw]
      have hnn : 0 ≤ @dist _ (chosenFibreMetric (proj v)).toDist ⟨v, rfl⟩ ⟨w, hvw.symm⟩ :=
        @dist_nonneg _ (chosenFibreMetric (proj v)).toPseudoMetricSpace _ _
      linarith
    · by_cases huw : proj u = proj w
      · rw [dif_pos huw, dif_neg huv, dif_neg hvw]
        have hle := chosenFibreMetric_le_one (proj u) ⟨u, rfl⟩ ⟨w, huw.symm⟩
        linarith
      · rw [dif_neg huw, dif_neg huv, dif_neg hvw]
        norm_num
  eq_of_dist_eq_zero {u v} h := by
    change (if h : _ = _ then _ else 2) = 0 at h
    by_cases huv : DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) u =
        DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) v
    · rw [dif_pos huv] at h
      have heq := @eq_of_dist_eq_zero _ (chosenFibreMetric _) ⟨u, rfl⟩ ⟨v, huv.symm⟩ h
      exact congrArg Subtype.val heq
    · rw [dif_neg huv] at h
      norm_num at h

private theorem fibreDisjointMetric_dist_eq {g k : ℕ} (x : DM.StableClasses g k)
    (u v : {y : DM.PointedClasses g k //
      DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) y = x}) :
    @dist _ (fibreDisjointMetric g k).toDist u.1 v.1 =
      @dist _ (chosenFibreMetric x).toDist u v := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  subst hu
  change (if h : DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) u =
      DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) v then _ else 2) = _
  rw [dif_pos hv.symm]

/-- Every stable curve `A` maps continuously into `(DM.PointedClasses g k, fibreDisjointMetric g k)`. -/
theorem continuous_intoUniversal_fibreDisjoint (g k : ℕ) (A : DM.StableMarked g k) :
    letI := fibreDisjointMetric g k
    Continuous (GW.intoUniversal A) := by
  let x := DM.DMcoarsePoint (DM.markedRelation g k) A
  have hinc : @Continuous
      {y : DM.PointedClasses g k //
        DM.UniversalCurve.coarseProjQuot (DM.markedRelation g k) y = x}
      (DM.PointedClasses g k)
      (chosenFibreMetric x).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fibreDisjointMetric g k).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Subtype.val := by
    rw [@Metric.continuous_iff _ _ (chosenFibreMetric x).toPseudoMetricSpace
      (fibreDisjointMetric g k).toPseudoMetricSpace]
    intro u ε hε
    refine ⟨ε, hε, fun v hv => ?_⟩
    rwa [fibreDisjointMetric_dist_eq x v u]
  let t1 := (chosenFibreMetric x).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let t2 := (fibreDisjointMetric g k).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  exact ⟨fun U hU =>
    @Continuous.isOpen_preimage _ _ A.val.curve.instTopC t1 _
      (chosenFibreMetric_cont x A rfl) _
      (@Continuous.isOpen_preimage _ _ t1 t2 _ hinc U hU)⟩

/-- Discrete metric on any type `Y`. -/
def discreteMetric (Y : Type*) : MetricSpace Y where
  dist x y := if x = y then 0 else 1
  dist_self x := by change (if x = x then (0 : ℝ) else 1) = 0; simp
  dist_comm x y := by
    change (if x = y then (0 : ℝ) else 1) = (if y = x then 0 else 1)
    by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    change (if x = z then (0 : ℝ) else 1) ≤ (if x = y then 0 else 1) + (if y = z then 0 else 1)
    by_cases h1 : x = y <;> by_cases h2 : y = z
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · by_cases h3 : x = z
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]
  eq_of_dist_eq_zero {x y} h := by
    change (if x = y then (0 : ℝ) else 1) = 0 at h
    by_cases hxy : x = y
    · exact hxy
    · simp [hxy] at h

private theorem cast_add_sub {α : ℕ → Sort*} (f : ∀ r, α (2 + r)) (r : ℕ)
    (h : α (2 + (2 + r - 2)) = α (2 + r)) :
    cast h (f (2 + r - 2)) = f r := by
  have hr : 2 + r - 2 = r := Nat.add_sub_cancel_left 2 r
  revert h
  rw [hr]
  intro h
  rfl

/-- Extend pure stable genus-0 (`g = 0, 2 + r ≥ 3`) metrics to full `DM.CurveMetrics`,
using `discreteMetric` on curves and `fibreDisjointMetric` on pointed curves outside the
stable genus-0 range. -/
def extendCurveMetrics
    (curves0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.StableClasses 0 (2 + r)))
    (points0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.PointedClasses 0 (2 + r))) :
    DM.CurveMetrics where
  curves g n :=
    if hg : g = 0 then
      if hn : 2 ≤ n then
        cast (by rw [hg, Nat.add_sub_cancel' hn])
          (if hs : DM.stableRange 0 (2 + (n - 2)) then curves0 (n - 2) hs
           else discreteMetric _)
      else discreteMetric _
    else discreteMetric _
  points g n :=
    if hg : g = 0 then
      if hn : 2 ≤ n then
        cast (by rw [hg, Nat.add_sub_cancel' hn])
          (if hs : DM.stableRange 0 (2 + (n - 2)) then points0 (n - 2) hs
           else fibreDisjointMetric 0 (2 + (n - 2)))
      else fibreDisjointMetric g n
    else fibreDisjointMetric g n

/-- Extend pure stable genus-0 (`g = 0, 2 + r ≥ 3`) charts to full `DM.CurveCharts`, using
`emptyCurvePatch` outside the stable genus-0 range. -/
def extendCurveCharts
    (charts0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) →
      DM.StableClasses 0 (2 + r) → DM.CurvePatch 0 (2 + r)) :
    DM.CurveCharts := fun g n h x =>
  if hg : g = 0 then
    if hn : 2 ≤ n then
      cast (by rw [hg, Nat.add_sub_cancel' hn])
        (charts0 (n - 2) (by rw [Nat.add_sub_cancel' hn]; exact hg ▸ h)
          (cast (by rw [hg, Nat.add_sub_cancel' hn]) x))
    else emptyCurvePatch g n
  else emptyCurvePatch g n

theorem extendCurveMetrics_curves
    (curves0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.StableClasses 0 (2 + r)))
    (points0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.PointedClasses 0 (2 + r)))
    (r : ℕ) (hs : DM.stableRange 0 (2 + r)) :
    (extendCurveMetrics curves0 points0).curves 0 (2 + r) = curves0 r hs := by
  dsimp only [extendCurveMetrics]
  rw [dif_pos rfl, dif_pos (Nat.le_add_right 2 r)]
  let f : ∀ k : ℕ, MetricSpace (DM.StableClasses 0 (2 + k)) :=
    fun k => if h : DM.stableRange 0 (2 + k) then curves0 k h else discreteMetric _
  have hcast := cast_add_sub (α := fun n => MetricSpace (DM.StableClasses 0 n)) f r
    (by rw [Nat.add_sub_cancel' (Nat.le_add_right 2 r)])
  change cast _ (f (2 + r - 2)) = curves0 r hs
  rw [hcast]
  simp only [f, dif_pos hs]

theorem extendCurveMetrics_points
    (curves0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.StableClasses 0 (2 + r)))
    (points0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.PointedClasses 0 (2 + r)))
    (r : ℕ) (hs : DM.stableRange 0 (2 + r)) :
    (extendCurveMetrics curves0 points0).points 0 (2 + r) = points0 r hs := by
  dsimp only [extendCurveMetrics]
  rw [dif_pos rfl, dif_pos (Nat.le_add_right 2 r)]
  let f : ∀ k : ℕ, MetricSpace (DM.PointedClasses 0 (2 + k)) :=
    fun k => if h : DM.stableRange 0 (2 + k) then points0 k h
      else fibreDisjointMetric 0 (2 + k)
  have hcast := cast_add_sub (α := fun n => MetricSpace (DM.PointedClasses 0 n)) f r
    (by rw [Nat.add_sub_cancel' (Nat.le_add_right 2 r)])
  change cast _ (f (2 + r - 2)) = points0 r hs
  rw [hcast]
  simp only [f, dif_pos hs]

theorem extendCurveCharts_eq
    (charts0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) →
      DM.StableClasses 0 (2 + r) → DM.CurvePatch 0 (2 + r))
    (r : ℕ) (hs : DM.stableRange 0 (2 + r)) :
    extendCurveCharts charts0 0 (2 + r) hs = charts0 r hs := by
  funext x
  dsimp only [extendCurveCharts]
  rw [dif_pos rfl, dif_pos (Nat.le_add_right 2 r)]
  have hr : 2 + r - 2 = r := Nat.add_sub_cancel_left 2 r
  generalize_proofs h1 h2 h3
  revert h1 h2 h3
  rw [hr]
  intro h1 h2 h3
  rfl

private theorem extendCurveMetrics_points_unstable
    (curves0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.StableClasses 0 (2 + r)))
    (points0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.PointedClasses 0 (2 + r)))
    (r : ℕ) (hs : ¬ DM.stableRange 0 (2 + r)) :
    (extendCurveMetrics curves0 points0).points 0 (2 + r) = fibreDisjointMetric 0 (2 + r) := by
  dsimp only [extendCurveMetrics]
  rw [dif_pos rfl, dif_pos (Nat.le_add_right 2 r)]
  let f : ∀ m : ℕ, MetricSpace (DM.PointedClasses 0 (2 + m)) :=
    fun m => if h : DM.stableRange 0 (2 + m) then points0 m h
      else fibreDisjointMetric 0 (2 + m)
  have hcast := cast_add_sub (α := fun n => MetricSpace (DM.PointedClasses 0 n)) f r
    (by rw [Nat.add_sub_cancel' (Nat.le_add_right 2 r)])
  change cast _ (f (2 + r - 2)) = fibreDisjointMetric 0 (2 + r)
  rw [hcast]
  simp only [f, dif_neg hs]

theorem extendCurveMetrics_continuousFibres
    (curves0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.StableClasses 0 (2 + r)))
    (points0 : ∀ r : ℕ, DM.stableRange 0 (2 + r) → MetricSpace (DM.PointedClasses 0 (2 + r)))
    (hFib0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
      ∀ (M : DM.StableMarked 0 (2 + r)),
        letI := (extendCurveMetrics curves0 points0).points 0 (2 + r)
        Continuous (GW.intoUniversal M)) :
    GW.ContinuousFibres (extendCurveMetrics curves0 points0) := by
  intro g k M
  by_cases hg : g = 0
  · subst hg
    by_cases hn : 2 ≤ k
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      by_cases hs : DM.stableRange 0 (2 + r)
      · exact hFib0 r hs M
      · rw [extendCurveMetrics_points_unstable curves0 points0 r hs]
        exact continuous_intoUniversal_fibreDisjoint 0 (2 + r) M
    · dsimp only [extendCurveMetrics]
      rw [dif_pos rfl, dif_neg hn]
      exact continuous_intoUniversal_fibreDisjoint 0 k M
  · dsimp only [extendCurveMetrics]
    rw [dif_neg hg]
    exact continuous_intoUniversal_fibreDisjoint g k M

end FibreQuotientMetric

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.HigherGenusExtension
end
