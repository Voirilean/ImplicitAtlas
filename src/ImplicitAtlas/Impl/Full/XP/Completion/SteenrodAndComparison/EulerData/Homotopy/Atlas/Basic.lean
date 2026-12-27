import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.GA.Restriction.Boundary
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Open
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.LProj

/-!
# The section atlas of the cylinder `B × [0,1]` (Pardon, Definitions 3.2.3 and 5.3.1 with
boundary, and the embedding used in the proof of Proposition 5.3.4)
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas

section Generic

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] [IsManifold IB ∞ B] {r : ℕ}
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E IB]
  {ι : Type} [DecidableEq ι]
  (s : ContMDiffSection IB (VFC.Rn r) ∞ E) (φ : ι → ThickeningDatum IB r E)

theorem foot_iff (I J : Finset ι) (y : (famCharts s φ).space J) (x : (famCharts s φ).space I) :
    GA.Foot (famTransitions s φ) I J y x ↔ ∃ h : I ⊆ J,
      (∀ a : ↥J, a.val ∉ I → (show ↥(famSpace s φ J) from y).val.2 a = 0) ∧
        (show ↥(famSpace s φ I) from x).val =
          ((show ↥(famSpace s φ J) from y).val.1,
            obsRestrict h (show ↥(famSpace s φ J) from y).val.2) := by
  constructor
  · rintro ⟨h, z, hx⟩
    exact ⟨h, z, (congrArg Subtype.val hx).symm⟩
  · rintro ⟨h, z, hx⟩
    exact ⟨h, z, Subtype.ext hx.symm⟩

/-- Axioms (i)–(v) and the boundary clause for the footprint maps of the family. -/
theorem compatible : GA.Compatible (famTransitions s φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    rw [foot_iff]
    constructor
    · rintro ⟨_, _, hx⟩
      exact Subtype.ext hx
    · rintro rfl
      exact ⟨subset_rfl, fun a ha => absurd a.property ha, rfl⟩
  · intro I J K hIJ hJK z x
    constructor
    · intro hf
      obtain ⟨hIK, hz, hx⟩ := (foot_iff s φ I K z x).1 hf
      have hzJ : ∀ a : ↥K, a.val ∉ J → (show ↥(famSpace s φ K) from z).val.2 a = 0 :=
        fun a ha => hz a fun hI => ha (hIJ hI)
      let w : {y : ↥(famSpace s φ K) // ∀ a : ↥K, a.val ∉ J → y.val.2 a = 0} := ⟨z, hzJ⟩
      let y : ↥(famSpace s φ J) := (famPsi s φ J K hJK w).val
      refine ⟨y, (foot_iff s φ J K z y).2 ⟨hJK, hzJ, rfl⟩,
        (foot_iff s φ I J y x).2 ⟨hIJ, fun a ha => ?_, hx⟩⟩
      exact hz ⟨a.val, hJK a.property⟩ ha
    · rintro ⟨y, h1, h2⟩
      obtain ⟨_, hz, hy⟩ := (foot_iff s φ J K z y).1 h1
      obtain ⟨_, hy0, hx⟩ := (foot_iff s φ I J y x).1 h2
      refine (foot_iff s φ I K z x).2 ⟨hIJ.trans hJK, fun a ha => ?_, ?_⟩
      · by_cases haJ : a.val ∈ J
        · have h0 := hy0 ⟨a.val, haJ⟩ ha
          rw [hy] at h0
          exact h0
        · exact hz a haJ
      · rw [hx, hy]
        rfl
  · intro I J h y x hf a
    obtain ⟨_, _, hx⟩ := (foot_iff s φ I J y x).1 hf
    change (show ↥(famSpace s φ I) from x).val.2 a = _
    rw [hx]
    rfl
  · intro I
    refine Set.eq_univ_of_forall fun p => ?_
    exact (show ↥(famSpace s φ I) from p).property.1
  · intro I J K _ _
    ext p
    change (_ ∧ _) ↔ _
    constructor
    · rintro ⟨hJ, hK⟩ a ha
      rcases Finset.mem_union.1 ha with h | h
      · exact hJ a h
      · exact hK a h
    · intro h
      exact ⟨fun a ha => h a (Finset.mem_union_left _ ha),
        fun a ha => h a (Finset.mem_union_right _ ha)⟩
  · intro I J K _ y x hf
    obtain ⟨_, _, hx⟩ := (foot_iff s φ I J y x).1 hf
    have hb : (show ↥(famSpace s φ I) from x).val.1 = (show ↥(famSpace s φ J) from y).val.1 :=
      congrArg Prod.fst hx
    change (∀ a ∈ K, (show ↥(famSpace s φ I) from x).val.1 ∈ (φ a).V) ↔
      (∀ a ∈ K, (show ↥(famSpace s φ J) from y).val.1 ∈ (φ a).V)
    rw [hb]
  · intro I J y x hf
    obtain ⟨_, _, hx⟩ := (foot_iff s φ I J y x).1 hf
    have hb : (show ↥(famSpace s φ I) from x).val.1 = (show ↥(famSpace s φ J) from y).val.1 :=
      congrArg Prod.fst hx
    change (show ↥(famSpace s φ J) from y).val.1 ∈ baseBoundary IB B ↔
      (show ↥(famSpace s φ I) from x).val.1 ∈ baseBoundary IB B
    rw [hb]

/-- The atlas axioms, from openness of the regular loci, the local projection property and the
regular cover. -/
theorem valid_of {d : ℤ} (hopen : ∀ I, IsOpen (famRegular s φ I))
    (hlift : ∀ (I J : Finset ι) (y : (famCharts s φ).space J) (x : (famCharts s φ).space I),
      GA.Foot (famTransitions s φ) I J y x → x ∈ (famCharts s φ).reg I →
        y ∈ (famCharts s φ).reg J ∧ GA.LocalProjection (famCharts s φ) d I J y)
    (hcov : FamRegularCover s φ) : (famPre s φ).Valid d := by
  refine ⟨compatible s φ, hopen, fun I J _ y x hf hx => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2⟩ := hlift I J y x hf hx
    exact ⟨h1, h2, fun g _ _ => GA.Trivial.gamma_eq (famChartData s φ) J g⟩
  · obtain ⟨I, h, hreg⟩ := hcov x.val x.property
    let y : ↥(famSpace s φ I) := ⟨(x.val, 0), h⟩
    refine ⟨I, y, hreg, (foot_iff s φ ∅ I y _).2 ⟨Finset.empty_subset I, fun _ _ => rfl, ?_⟩⟩
    exact Prod.ext rfl (obs_empty_eq _)

end Generic

theorem proved :
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
      VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
    haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
        (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
      ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (cylProj 𝓘(ℝ, VFC.Rn n))
    (∀ (ι : Type) [DecidableEq ι]
        (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
          (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      BoundaryAtlasValidClaim S φ ∧
      ∀ [CompactSpace ↥(famZeros S)], BoundaryRestrictionClaim S φ) ∧
    AllDataRegularCoverClaim S ∧
    (∀ (κ ι : Type) (f : κ ↪ ι)
        (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
          (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      ReindexRegularClaim f S φ) ∧
    (∀ (s : VFC.Sec n r E) (h0 : ∀ x, S (x, cylBot) = s x) (ι : Type)
        (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E),
      CylinderRegularClaim 𝓘(ℝ, VFC.Rn n) s S h0 φ) ∧
    (∀ (s : VFC.Sec n r E), (∀ x, S (x, (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) = s x) →
      ∀ (ι : Type) (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E) (I : Finset ι)
        (z : ↥(famSpace s φ I))
        (w : ↥(famSpace S (fun a => cylinderDatum 𝓘(ℝ, VFC.Rn n) (φ a)) I)),
      w.val = ((z.val.1, (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)), z.val.2) →
        (z ∈ famRegular s φ I ↔
          w ∈ famRegular S (fun a => cylinderDatum 𝓘(ℝ, VFC.Rn n) (φ a)) I)) ∧
    baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) =
      {q | q.2.val = 0 ∨ q.2.val = 1} := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ S
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  obtain ⟨h1, h2, h3, h4, h5⟩ := Ends.proved B n r E S
  refine ⟨fun ι _ φ => ⟨fun _ hcov => ?_, fun h => GA.boundaryRestrictionValid _⟩,
    h1, h2, h3, h4, h5⟩
  exact valid_of S φ (fun I => Open.proved B n r E S ι φ I)
    (fun I J y x hf hx => LProj.proved B n r E S ι φ I J y x hf hx) hcov

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas
