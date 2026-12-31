import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages
import ImplicitAtlas.Impl.Full.GW.DMClassify.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart

/-!
# Metrizability of `P.T × X` for a holomorphic curve patch

For any holomorphic `CurvePatch g k` (with `stableRange g k`) and any closed symplectic manifold
`X` with a DM-compatible `GraphMetrics X`, `P.T × X` is second-countable, locally compact, and
Hausdorff, hence admits an `AN.GraphMetric P.T X`.
-/

noncomputable section
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

private theorem base_isOpenMap {g k : ℕ} (hk : stableRange g k)
    (P : CurvePatch g k) (hP : WT.HolomorphicPatch P) :
    @IsOpenMap P.B (StableClasses g k) P.topB (WT.dmTopology g k) P.base := by
  letI : TopologicalSpace (StableClasses g k) := WT.dmTopology g k
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨b, hbU, rfl⟩
  obtain ⟨Q, hQ, c, _, ⟨e⟩⟩ := KSChart.exists_chart g k hk (P.obj b)
  obtain ⟨f, _, hc, hfc, _, _, _, _, _, _, _, hi⟩ := hQ.2 P hP c b e
  let W : Set Q.B := f.source ∩ f ⁻¹' U
  have hW : IsOpen W := f.continuousOn.isOpen_inter_preimage f.open_source hU
  have hcW : c ∈ W := ⟨hc, by change f c ∈ U; rw [hfc]; exact hbU⟩
  have hopen : IsOpen (Q.base '' W) := versalBase_isOpenMap g k Q hQ W hW
  have hsub : Q.base '' W ⊆ P.base '' U := by
    rintro _ ⟨a, ⟨haS, haU⟩, rfl⟩
    obtain ⟨i, _⟩ := hi a haS
    have heq : Q.base a = P.base (f a) :=
      (DMcoarsePoint_eq _ (Q.obj a) (P.obj (f a))).mpr (markedIso_iff_nonemptyIso.mpr ⟨i⟩)
    exact ⟨f a, haU, heq.symm⟩
  have hmem : P.base b ∈ Q.base '' W := by
    refine ⟨c, hcW, ?_⟩
    exact (DMcoarsePoint_eq _ (Q.obj c) (P.obj b)).mpr (markedIso_iff_nonemptyIso.mpr ⟨e⟩)
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) hsub

private theorem base_orbit_of_eq {g k : ℕ} (P : CurvePatch g k) {b c : P.B}
    (h : P.base b = P.base c) : ∃ γ : P.G, γ • b = c := by
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ (P.obj b) (P.obj c)).mp h)
  obtain ⟨γ, ⟨hγ, _⟩, _⟩ := P.full b c e
  exact ⟨γ, hγ⟩

/-- Every holomorphic `CurvePatch g k` (in the stable range) has `σ`-compact total space `P.T`. -/
theorem sigmaCompact_total {X : Type} [TopologicalSpace X]
    (D : GraphMetrics X) (hD : D.DMCompatible) {g k : ℕ} (hk : stableRange g k)
    (P : CurvePatch g k) (hP : WT.HolomorphicPatch P) :
    SigmaCompactSpace P.T := by
  haveI : FiniteDimensional ℝ (BaseModel g k) := P.geom.base_finite
  haveI : ProperSpace (BaseModel g k) := FiniteDimensional.proper ℝ _
  haveI : LocallyCompactSpace P.B := ChartedSpace.locallyCompactSpace (BaseModel g k) P.B
  haveI : T2Space P.B := P.geom.base_hausdorff
  have htop := (DMClassify.Basic.topologies D hD g k hk).1
  obtain ⟨A, hA⟩ := hD.1
  have hcomp_dm : @CompactSpace (StableClasses g k) (WT.dmTopology g k) := by
    rw [← htop]
    exact (hA g k hk).2.1.1
  have hsc_dm : @SecondCountableTopology (StableClasses g k) (WT.dmTopology g k) := by
    rw [← htop]
    letI := D.curves.curves g k
    haveI : CompactSpace (StableClasses g k) := (hA g k hk).2.1.1
    infer_instance
  letI : TopologicalSpace (StableClasses g k) := WT.dmTopology g k
  haveI : SecondCountableTopology (StableClasses g k) := hsc_dm
  have hopen := base_isOpenMap hk P hP
  have hK : ∀ b : P.B, ∃ K : Set P.B, IsCompact K ∧ K ∈ 𝓝 b :=
    fun b => exists_compact_mem_nhds b
  choose K hKcomp hKnhds using hK
  have hO : ∀ b : P.B, IsOpen (P.base '' interior (K b)) :=
    fun b => hopen _ isOpen_interior
  obtain ⟨s, hs_count, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun b : P.B => P.base '' interior (K b)) hO
  have hcoverB : (⋃ p : ↥s × P.G, (fun z : P.B => p.2 • z) '' K p.1.1) = Set.univ := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion]
    have hx : P.base x ∈ ⋃ b : P.B, P.base '' interior (K b) :=
      mem_iUnion.mpr ⟨x, ⟨x, mem_interior_iff_mem_nhds.mpr (hKnhds x), rfl⟩⟩
    rw [← hs_eq] at hx
    rcases mem_iUnion₂.mp hx with ⟨b, hb, y, hy, hby⟩
    obtain ⟨γ, hγ⟩ := base_orbit_of_eq P hby
    exact ⟨(⟨b, hb⟩, γ), y, interior_subset hy, hγ⟩
  have hcoverT : (⋃ p : ↥s × P.G, P.F.proj ⁻¹' ((fun z : P.B => p.2 • z) '' K p.1.1)) = Set.univ := by
    rw [← preimage_iUnion, hcoverB, preimage_univ]
  haveI : Countable (↥s × P.G) := by
    haveI : Countable ↥s := hs_count.to_subtype
    haveI : Countable P.G := Finite.to_countable
    infer_instance
  have hcompT : ∀ p : ↥s × P.G, IsCompact (P.F.proj ⁻¹' ((fun z : P.B => p.2 • z) '' K p.1.1)) := by
    intro p
    exact P.proper _ ((hKcomp p.1.1).image (P.actB p.2).continuous)
  exact isSigmaCompact_univ_iff.mp (hcoverT ▸ isSigmaCompact_iUnion _ fun p => (hcompT p).isSigmaCompact)

/-- Every holomorphic `CurvePatch g k` (in the stable range) admits a compatible `AN.GraphMetric P.T X`. -/
theorem graphMetric_patch {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (M : ClosedSymplectic E X)
    (D : GraphMetrics X) (hD : D.DMCompatible) {g k : ℕ} (hk : stableRange g k)
    (P : CurvePatch g k) (hP : WT.HolomorphicPatch P) :
    Nonempty (AN.GraphMetric P.T X) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI : FiniteDimensional ℝ E := M.symp.finite
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  haveI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  haveI : SigmaCompactSpace P.T := sigmaCompact_total D hD hk P hP
  haveI : FiniteDimensional ℝ (TotalModel g k) := P.geom.total_finite
  haveI : ProperSpace (TotalModel g k) := FiniteDimensional.proper ℝ _
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : SecondCountableTopology P.T := ChartedSpace.secondCountable_of_sigmaCompact (TotalModel g k) P.T
  haveI : LocallyCompactSpace P.T := ChartedSpace.locallyCompactSpace (TotalModel g k) P.T
  letI := TopologicalSpace.metrizableSpaceMetric (P.T × X)
  exact ⟨⟨inferInstance, rfl⟩⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
