import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

/-!
Pardon (B.1.6), B.4 and C.1.6. Evaluation of source sections on the compact
normalization descends through the actual a.e. quotient. The two preimages
of an ordinary node represent the same target fibre in possibly different
frames. Nothing here identifies derivatives or values of right hand sides.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal

section Point
variable {Surf A ι : Type*} {S : ChartSystem Surf A} {s t : SectionFamily A ι}
  {a : A} {z : Surf} {v w : ι → ℝ}

/-- Replace the local function by an a.e. equal one, keeping the continuous witness. -/
theorem pointValue_of_sameSectionAE (hst : SameSectionAE S s t)
    (h : IsPointValue S s a z v) : IsPointValue S t a z v := by
  obtain ⟨hz, F, U, ho, hx, hu, hc, he, hv⟩ := h
  exact ⟨hz, F, U, ho, hx, hu, hc,
    ((hst a).symm.filter_mono (ae_mono (Measure.restrict_mono_set volume hu))).trans he, hv⟩

/-- Equality on the open intersection follows from the full support of volume.
No Sobolev assumption enters uniqueness. -/
theorem pointValue_unique (hv : IsPointValue S s a z v)
    (hw : IsPointValue S s a z w) : v = w := by
  obtain ⟨_, F, U, ho, hx, _, hc, he, rfl⟩ := hv
  obtain ⟨_, G, V, hp, hy, _, hd, hf, rfl⟩ := hw
  have hfg : F =ᵐ[volume.restrict (U ∩ V)] G :=
    (he.symm.filter_mono (ae_mono (Measure.restrict_mono_set volume Set.inter_subset_left))).trans
      (hf.filter_mono (ae_mono (Measure.restrict_mono_set volume Set.inter_subset_right)))
  exact Measure.eqOn_of_ae_eq hfg (hc.mono Set.inter_subset_left)
    (hd.mono Set.inter_subset_right) (by rw [(ho.inter hp).interior_eq]; exact subset_closure)
    ⟨hx, hy⟩
end Point

section Matching
variable {Surf A ι I J W : Type*} [Fintype ι] [DecidableEq ι]
  {S : ChartSystem Surf A}

/-- The two frame descriptions are equated *after* applying the given
same-fibre identification. The marked subspaces are in the marked frames. -/
theorem geometric_node_matching [AddCommGroup W] [Module ℝ W] (sec : W → SectionFamily A ι)
    (n : I → NodePair S ι) (q : J → MarkedPoint S)
    (P M : I → W →ₗ[ℝ] (ι → ℝ)) (Q : J → W →ₗ[ℝ] (ι → ℝ))
    (U : J → Submodule ℝ (ι → ℝ)) :
    NodalMatchedSectionsAreGeometric S sec n q P M Q U := by
  intro hP hM hQ x
  change ((∀ i, (n i).glue.mulVec (P i x) = M i x) ∧ (∀ j, Q j x ∈ U j)) ↔ _
  constructor
  · rintro ⟨hm, ht⟩
    exact ⟨fun i => ⟨P i x, hP i x, (hm i).symm ▸ hM i x⟩,
      fun j => ⟨Q j x, hQ j x, ht j⟩⟩
  · rintro ⟨hm, ht⟩
    constructor
    · intro i
      obtain ⟨v, h₁, h₂⟩ := hm i
      rw [pointValue_unique (hP i x) h₁]
      exact pointValue_unique h₂ (hM i x)
    · intro j
      obtain ⟨v, hv, hu⟩ := ht j
      rw [pointValue_unique (hQ j x) hv]
      exact hu

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Intersection of the equalizers and the inverse images of the marked subspaces. -/
theorem closed_node_matching (n : I → NodePair S ι) (P M : I → W →L[ℝ] (ι → ℝ))
    (Q : J → W →L[ℝ] (ι → ℝ)) (U : J → Submodule ℝ (ι → ℝ)) :
    IsClosed (nodalMatchedSections n (fun i => (P i).toLinearMap)
      (fun i => (M i).toLinearMap) (fun j => (Q j).toLinearMap) U : Set W) := by
  have h : (nodalMatchedSections n (fun i => (P i).toLinearMap)
      (fun i => (M i).toLinearMap) (fun j => (Q j).toLinearMap) U : Set W) =
      (⋂ i, {x | (n i).glue.mulVec (P i x) = M i x}) ∩ ⋂ j, {x | Q j x ∈ U j} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_)
  · exact isClosed_eq ((Matrix.mulVecLin (n i).glue).toContinuousLinearMap.continuous.comp
      (P i).continuous) (M i).continuous
  · exact (Submodule.closed_of_finiteDimensional (U j)).preimage (Q j).continuous
end Matching

section QuotientEvaluation
variable {Surf A ι : Type} [Fintype ι] [DecidableEq ι]
  (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞)

/-- Existence on the prescribed a.e. class. Values are read from continuous
representatives in every containing chart, even outside the chosen cores. -/
def SectionValueLaws : Prop :=
  (∀ s ∈ sobolevSections S T k p, ∀ a z, z ∈ (S.chart a).source →
    ∃! v, IsPointValue S s a z v) ∧
  (∀ s t : ↥(sobolevSections S T k p), SameSectionAE S s.val t.val →
    ∀ a z v, IsPointValue S s.val a z v ↔ IsPointValue S t.val a z v) ∧
  ∀ s ∈ sobolevSections S T k p, ∀ a b z v, IsPointValue S s a z v →
    z ∈ (S.chart b).source → IsPointValue S s b z ((T.trans a b z).mulVec v)

/-- A representative may be chosen to express the geometric predicates only. -/
def normalizedRepresentative (x : NormalizedClasses S T k p) : SectionFamily A ι :=
  (Quotient.out (s := sectionAERel S T k p) x).val

variable [Fintype A] [NormedAddCommGroup (NormalizedClasses S T k p)]
  [NormedSpace ℝ (NormalizedClasses S T k p)]

def AllSectionEvaluations : Prop :=
  ∀ a z, z ∈ (S.chart a).source → SectionEvaluationExists S T k p a z

/-- This construction is conditional upon the separate analytic assertion.
The operator is fixed by the continuous representative on every class. -/
def normalizedEvaluation (h : AllSectionEvaluations S T k p)
    (a : A) (z : Surf) (hz : z ∈ (S.chart a).source) :
    NormalizedClasses S T k p →L[ℝ] (ι → ℝ) :=
  Classical.choose (h a z hz).exists

theorem normalizedEvaluation_apply (h : AllSectionEvaluations S T k p)
    (a : A) (z : Surf) (hz : z ∈ (S.chart a).source) (s : ↥(sobolevSections S T k p)) :
    IsPointValue S s.val a z
      (normalizedEvaluation S T k p h a z hz (sectionClass S T k p s)) :=
  Classical.choose_spec (h a z hz).exists s

theorem normalizedEvaluation_geometric (h : AllSectionEvaluations S T k p)
    (a : A) (z : Surf) (hz : z ∈ (S.chart a).source) :
    IsPointEvaluation S (normalizedRepresentative S T k p) a z
      (normalizedEvaluation S T k p h a z hz).toLinearMap := by
  intro x
  have hx := normalizedEvaluation_apply S T k p h a z hz
    (Quotient.out (s := sectionAERel S T k p) x)
  have he : sectionClass S T k p (Quotient.out (s := sectionAERel S T k p) x) = x :=
    Quotient.out_eq x
  rw [he] at hx
  exact hx

/-- The estimate has operator norm constant depending on the chart and point. -/
theorem normalizedEvaluation_bound (h : AllSectionEvaluations S T k p)
    (hR : RealizesSectionNorm S T k p) (a : A) (z : Surf) (hz : z ∈ (S.chart a).source)
    (s : ↥(sobolevSections S T k p)) {v : ι → ℝ} (hv : IsPointValue S s.val a z v) :
    ‖v‖ ≤ ‖normalizedEvaluation S T k p h a z hz‖ * sobolevNorm S k p s.val := by
  rw [pointValue_unique hv (normalizedEvaluation_apply S T k p h a z hz s), ← hR.2.1 s]
  exact (normalizedEvaluation S T k p h a z hz).le_opNorm _

/-- Use the very same quotient evaluation operators at the two lifts of each
node and the marks. No matching of the form component of (B.1.6) is made. -/
def NormalizedMatching (h : AllSectionEvaluations S T k p) : Prop :=
  ∀ (I J : Type) [Finite I] [Finite J] (n : I → NodePair S ι)
    (q : J → MarkedPoint S) (U : J → Submodule ℝ (ι → ℝ)),
    let ev := normalizedEvaluation S T k p h
    let P := fun i => (ev _ _ (n i).mem_plus).toLinearMap
    let M := fun i => (ev _ _ (n i).mem_minus).toLinearMap
    let Q := fun j => (ev _ _ (q j).mem).toLinearMap
    let L := nodalMatchedSections n P M Q U
    let sec := normalizedRepresentative S T k p
    NodalMatchedSectionsAreGeometric S sec n q P M Q U ∧
      (∀ x, x ∈ L ↔ (∀ i, SatisfiesNodeMatching S (sec x) (n i)) ∧
        ∀ j, SatisfiesTangentCondition S (sec x) (q j) (U j)) ∧
      IsClosed (L : Set (NormalizedClasses S T k p)) ∧ CompleteSpace ↥L

theorem normalizedMatching_of_evaluations (hR : RealizesSectionNorm S T k p)
    (h : AllSectionEvaluations S T k p) : NormalizedMatching S T k p h := by
  intro I J _ _ n q U
  let ev := normalizedEvaluation S T k p h
  let P := fun i => ev _ _ (n i).mem_plus
  let M := fun i => ev _ _ (n i).mem_minus
  let Q := fun j => ev _ _ (q j).mem
  have hg := geometric_node_matching (normalizedRepresentative S T k p) n q
    (fun i => (P i).toLinearMap) (fun i => (M i).toLinearMap) (fun j => (Q j).toLinearMap) U
  have hc := closed_node_matching n P M Q U
  haveI : CompleteSpace (NormalizedClasses S T k p) := hR.1
  exact ⟨hg, hg (fun i => normalizedEvaluation_geometric S T k p h _ _ (n i).mem_plus)
    (fun i => normalizedEvaluation_geometric S T k p h _ _ (n i).mem_minus)
    (fun j => normalizedEvaluation_geometric S T k p h _ _ (q j).mem), hc,
    hc.completeSpace_coe⟩

/-- The remaining local frame comparison is an analytic obligation on the
whole overlap, not just at the centre of a preferred core. -/
def PointFrameCompatibility : Prop :=
  ∀ s ∈ sobolevSections S T k p, ∀ a b z v, IsPointValue S s a z v →
    z ∈ (S.chart b).source → IsPointValue S s b z ((T.trans a b z).mulVec v)

theorem sectionValueLaws_of_evaluations (h : AllSectionEvaluations S T k p)
    (hc : PointFrameCompatibility S T k p) : SectionValueLaws S T k p := by
  refine ⟨?_, ?_, hc⟩
  · intro s hs a z hz
    have he := normalizedEvaluation_apply S T k p h a z hz ⟨s, hs⟩
    exact ⟨_, he, fun _ hv => pointValue_unique hv he⟩
  · intro s t hst a z v
    exact ⟨pointValue_of_sameSectionAE hst, pointValue_of_sameSectionAE (fun b => (hst b).symm)⟩

end QuotientEvaluation

/-- Compact normalization only. The conditions on k,p include the order
(k,2) with k ≥ 6 used in B.4. Existence and compatibility are goals. -/
def SectionPointAnalysis : Prop :=
  ∀ {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
    [Fintype A] [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A) (T : BundleCocycle S ι),
    SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p →
    ChartSobolevPointwiseCondition k 0 p →
    SectionValueLaws S T k p ∧ SectionBanachExists S T k p ∧
    ∀ [_n : NormedAddCommGroup (NormalizedClasses S T k p)]
      [_m : NormedSpace ℝ (NormalizedClasses S T k p)], RealizesSectionNorm S T k p →
        AllSectionEvaluations S T k p ∧
        ∀ h : AllSectionEvaluations S T k p, NormalizedMatching S T k p h

section Compact
variable {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι]

theorem sectionPointAnalysis_spec (h : SectionPointAnalysis) :
    ∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι),
    SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p →
    ChartSobolevPointwiseCondition k 0 p →
    ∀ s ∈ sobolevSections S T k p, ∀ a z, z ∈ (S.chart a).source →
      ∃! v, IsPointValue S s a z v := by
  intro S T hs k p hp hk
  exact (h S T hs k p hp hk).1.1
end Compact

/-- Reduction to Banach realization, bounded evaluation and frame compatibility.
The other parts (including closedness and completeness) require no more analysis. -/
theorem sectionPointAnalysis_of_evaluations
    (H : ∀ {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
      [Fintype A] [Fintype ι] [DecidableEq ι] (S : ChartSystem Surf A) (T : BundleCocycle S ι),
      SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ℝ≥0∞), IsSobolevExponent p →
      ChartSobolevPointwiseCondition k 0 p →
      SectionBanachExists S T k p ∧ PointFrameCompatibility S T k p ∧
      ∀ [_n : NormedAddCommGroup (NormalizedClasses S T k p)]
        [_m : NormedSpace ℝ (NormalizedClasses S T k p)], RealizesSectionNorm S T k p →
        AllSectionEvaluations S T k p) :
    SectionPointAnalysis := by
  intro Surf A ι _ _ _ _ _ _ S T hs k p hp hk
  obtain ⟨hb, hc, he⟩ := H S T hs k p hp hk
  refine ⟨?_, hb, ?_⟩
  · obtain ⟨n, m, hr⟩ := hb
    letI := n
    letI := m
    exact sectionValueLaws_of_evaluations S T k p (he hr) hc
  · intro n m hr
    exact ⟨he hr, normalizedMatching_of_evaluations S T k p hr⟩

/-! ### Interface with the main ends of C.1.6

The compact assertion above is not applied to this punctured domain.
AN03 handles the full weighted spaces, collar identifications and necks.
Here we specify which source values are compared, and the two different
tail tests in outward coordinates (reverse the longitudinal coordinate on
a negative end). Work in a fixed trivialization along the orbit.
-/

section MainBreaks
variable {Surf A ι : Type} [Fintype ι] [DecidableEq ι]

/-- Delete all lifts of main breaks before forming bubble pairs. -/
abbrev MainPunctured (breaks : Set Surf) := {x : Surf // x ∉ breaks}

def FloerBubbleMatching {I : Type} {breaks : Set Surf}
    (S : ChartSystem (MainPunctured breaks) A)
    (n : I → NodePair S ι) (s : SectionFamily A ι) : Prop :=
  ∀ i, SatisfiesNodeMatching S s (n i)

/-- (C.1.8) with the domain of the orbit logarithm made explicit.
For a break use this same fixed orbit for each incident end. -/
def MainMapTail (E : ExpTransportData ι) (γ : ℝ → ι → ℝ)
    (k : ℕ) (δ : ℝ) (u : PlaneCoord → ι → ℝ) : Prop :=
  IsStandingOrder k ∧ 0 < δ ∧ δ < 1 ∧
  ∃ N : ℝ, (∀ y ∈ endStrip N, (γ (y 0), u y) ∈ E.logDom) ∧
    (∀ y ∈ endStrip N, u (y + planeDir 0) = u y) ∧ IsAsymptoticToOrbit E γ δ k N u

/-- (C.1.9) in the fixed frame. The input is the coefficient of a form
on the cylinder over u, transported to the orbit before differentiation.
The order is one lower and no constant mode is removed. -/
def MainFormTail (E : ExpTransportData ι) (γ : ℝ → ι → ℝ)
    (k : ℕ) (δ : ℝ) (u η : PlaneCoord → ι → ℝ) : Prop :=
  ∃ N : ℝ, (∀ y ∈ endStrip N, (u y, γ (y 0)) ∈ E.logDom) ∧
    (∀ᵐ y ∂(volume.restrict (endStrip N)), η (y + planeDir 0) = η y) ∧
    ∀ i : ι, ∃ G : ℕ × ℕ → PlaneCoord → ℝ,
      (∀ ab ∈ chartMultiIndices (k - 1), chartWeakDerivMulti (endStrip N) ab
        (fun y => (E.pt (u y) (γ (y 0))).mulVec (η y) i) (G ab)) ∧
      ∫⁻ y in endPeriod N, (∑ ab ∈ chartMultiIndices (k - 1), (‖G ab y‖₊ : ℝ≥0∞) ^ 2) *
        ENNReal.ofReal (Real.exp (2 * δ * y 1)) < ⊤

/-- Source and target tests on each actual main end, indexed by EIdx.
Ends over one break share its orbit, without identifying any free values. -/
def MainTailConditions {EIdx Break : Type} (over : EIdx → Break)
    (E : ExpTransportData ι) (γ : Break → ℝ → ι → ℝ)
    (k : ℕ) (δ : ℝ) (u η : EIdx → PlaneCoord → ι → ℝ) : Prop :=
  ∀ e, MainMapTail E (γ (over e)) k δ (u e) ∧
    MainFormTail E (γ (over e)) k δ (u e) (η e)

end MainBreaks
end ImplicitAtlas.Full.EL
end
