import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

/-! Pardon (B.1.6), (B.5.1), (C.1.8–9), §C.3. Compact normalization,
one target coordinate patch as in SobolevBundle. -/
noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal

variable {Surf A ι : Type} [Fintype ι] [DecidableEq ι]

/-- Finite dimensional hypotheses, on the full two mutually corresponding open sets.
The identity on the vertical derivative at zero is part of ExpTransportData. -/
def SmoothExpTransport (E : ExpTransportData ι) : Prop :=
  (∀ x v, (x, v) ∈ E.expDom → (x, E.exp x v) ∈ E.logDom) ∧
  (∀ x y, (x, y) ∈ E.logDom → (y, x) ∈ E.logDom ∧
    E.pt x y * E.pt y x = 1 ∧ E.pt y x * E.pt x y = 1) ∧
  ∀ r : ℕ,
    ContDiffOn ℝ r (fun q => E.exp q.1 q.2) E.expDom ∧
    ContDiffOn ℝ r (fun q => E.log q.1 q.2) E.logDom ∧
    ContDiffOn ℝ r (fun q => fun i j => E.pt q.1 q.2 i j) E.logDom

def logChart (E : ExpTransportData ι) (u v : SectionFamily A ι) : SectionFamily A ι :=
  fun a y => E.log (u a y) (v a y)

def ptFromBase (E : ExpTransportData ι) (u ξ η : SectionFamily A ι) : SectionFamily A ι :=
  fun a y => (E.pt (u a y) (E.exp (u a y) (ξ a y))).mulVec (η a y)

theorem logChart_expChart (E : ExpTransportData ι) (u ξ : SectionFamily A ι)
    (a : A) (y : PlaneCoord) (h : (u a y, ξ a y) ∈ E.expDom) :
    logChart E u (expChart E u ξ) a y = ξ a y :=
  E.log_exp _ _ h

theorem expChart_logChart (E : ExpTransportData ι) (u v : SectionFamily A ι)
    (a : A) (y : PlaneCoord) (h : (u a y, v a y) ∈ E.logDom) :
    expChart E u (logChart E u v) a y = v a y :=
  (E.exp_log _ _ h).2

theorem ptToBase_fromBase (E : ExpTransportData ι) (hE : SmoothExpTransport E)
    (u ξ η : SectionFamily A ι) (a : A) (y : PlaneCoord)
    (h : (u a y, ξ a y) ∈ E.expDom) :
    ptToBase E u ξ (ptFromBase E u ξ η) a y = η a y := by
  unfold ptToBase ptFromBase
  rw [Matrix.mulVec_mulVec, (hE.2.1 _ _ (hE.1 _ _ h)).2.2, Matrix.one_mulVec]

theorem ptFromBase_toBase (E : ExpTransportData ι) (hE : SmoothExpTransport E)
    (u ξ η : SectionFamily A ι) (a : A) (y : PlaneCoord)
    (h : (u a y, ξ a y) ∈ E.expDom) :
    ptFromBase E u ξ (ptToBase E u ξ η) a y = η a y := by
  unfold ptToBase ptFromBase
  rw [Matrix.mulVec_mulVec, (hE.2.1 _ _ (hE.1 _ _ h)).2.1, Matrix.one_mulVec]

namespace ExpSections

variable (S : ChartSystem Surf A) (T : BundleCocycle S ι)

/-- Values of maps into the coordinate patch are in a fixed coordinate system. -/
def coordBundle (ι : Type) [Fintype ι] [DecidableEq ι] : BundleCocycle S ι where
  trans := fun _ _ _ => 1
  trans_self := by intros; rfl
  trans_comp := by intros; simp
  contDiffOn_trans := by intros; exact contDiffOn_const

/-- Trivialize the source bundle in target coordinates. In particular the
frame used for the norm need not itself be the coordinate frame. -/
structure Frame where
  outMat : A → PlaneCoord → Matrix ι ι ℝ
  inMat : A → PlaneCoord → Matrix ι ι ℝ
  inv : ∀ a y, y ∈ (S.chart a).target →
    outMat a y * inMat a y = 1 ∧ inMat a y * outMat a y = 1
  smooth : ∀ a (r : ℕ),
    ContDiffOn ℝ r (fun y => fun i j => outMat a y i j) (S.chart a).target ∧
    ContDiffOn ℝ r (fun y => fun i j => inMat a y i j) (S.chart a).target
  overlap : ∀ a b x, x ∈ (S.chart a).source → x ∈ (S.chart b).source →
    outMat b (S.chart b x) * T.trans a b x = outMat a (S.chart a x)

variable {S T}

def toCoord (F : Frame S T) (s : SectionFamily A ι) : SectionFamily A ι :=
  fun a y => (F.outMat a y).mulVec (s a y)

def fromCoord (F : Frame S T) (s : SectionFamily A ι) : SectionFamily A ι :=
  fun a y => (F.inMat a y).mulVec (s a y)

theorem fromCoord_toCoord (F : Frame S T) (s : SectionFamily A ι)
    (a : A) (y : PlaneCoord) (h : y ∈ (S.chart a).target) :
    fromCoord F (toCoord F s) a y = s a y := by
  unfold fromCoord toCoord
  rw [Matrix.mulVec_mulVec, (F.inv _ _ h).2, Matrix.one_mulVec]

/-- Source is a map on the normalization. Chart changes here act only on
the domain. Hence the smooth coordinate operations agree on overlaps. -/
def SmoothCenter (S : ChartSystem Surf A) (u : SectionFamily A ι) : Prop :=
  (∀ a (r : ℕ), ContDiffOn ℝ r (u a) (S.chart a).target) ∧
  ∀ a b x, x ∈ (S.chart a).source → x ∈ (S.chart b).source →
    u a (S.chart a x) = u b (S.chart b x)

/-- No frame hypothesis at a pair of nodes on the right-hand side.
In adapted frames of forms, transport acts on the target factor only.
The displayed identity says it commutes with changes of form frame. -/
def AdaptedForms (E : ExpTransportData ι) (R : BundleCocycle S ι) : Prop :=
  ∀ a b z, z ∈ (S.chart a).source → z ∈ (S.chart b).source →
    ∀ x y, (x, y) ∈ E.logDom →
      E.pt x y * R.trans a b z = R.trans a b z * E.pt x y

/-- The subset supplied at a mark is the interior stratum. Only require
the forward geodesic implication on a small ball. -/
def InteriorGeodesic (E : ExpTransportData ι) (D : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  x ∈ D ∧ (∃ d : ℕ, ∀ r : ℕ, 1 ≤ r → IsEmbeddedSubmanifoldAt r (Fin d) D x) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ Metric.ball (0 : ι → ℝ) ε,
    (x, v) ∈ E.expDom ∧ (v ∈ trueTangentSpace D x → E.exp x v ∈ D)

/-- The converse, which needs locality of the embedded submanifold, is
an obligation. It is not part of the forward geodesic assumption. -/
def LocalGeodesicConverse (E : ExpTransportData ι) : Prop :=
  ∀ D x, InteriorGeodesic E D x →
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ Metric.ball (0 : ι → ℝ) ε,
      (x, v) ∈ E.expDom ∧ (E.exp x v ∈ D ↔ v ∈ trueTangentSpace D x)

variable {I J : Type} (E : ExpTransportData ι) (F : Frame S T)
  (u : SectionFamily A ι) (n : I → NodePair S ι)
  (q : J → MarkedPoint S) (D : J → Set (ι → ℝ))

def atMark (v : SectionFamily A ι) (m : MarkedPoint S) := v m.chart (S.chart m.chart m.pt)

def MatchedMap (v : SectionFamily A ι) : Prop :=
  (∀ i, v (n i).plusChart (S.chart (n i).plusChart (n i).plus) =
        v (n i).minusChart (S.chart (n i).minusChart (n i).minus)) ∧
  ∀ j, atMark v (q j) ∈ D j

def CompatibleCenter : Prop :=
  SmoothCenter S u ∧ MatchedMap n q D u ∧
  (∀ i, F.outMat (n i).minusChart (S.chart (n i).minusChart (n i).minus) *
    (n i).glue = F.outMat (n i).plusChart (S.chart (n i).plusChart (n i).plus)) ∧
  ∀ j, InteriorGeodesic E (D j) (atMark u (q j))

def MatchedTangent (s : SectionFamily A ι) : Prop :=
  (∀ i, SatisfiesNodeMatching S s (n i)) ∧
  ∀ j, SatisfiesTangentCondition S s (q j)
    (tangentSubspaceAt (D j) (atMark u (q j))
      (F.inMat (q j).chart (S.chart (q j).chart (q j).pt)))

/-- In target coordinates the two local formulas coincide on overlaps. -/
theorem frame_overlap (a b : A) (x : Surf) (ha : x ∈ (S.chart a).source)
    (hb : x ∈ (S.chart b).source) (v : ι → ℝ) :
    (F.outMat b (S.chart b x)).mulVec ((T.trans a b x).mulVec v) =
      (F.outMat a (S.chart a x)).mulVec v := by
  rw [Matrix.mulVec_mulVec, F.overlap a b x ha hb]

/-- No restriction on derivatives at a node. The same value after identification
by the frame is enough to obtain the same exponential. -/
theorem exp_at_node (h : CompatibleCenter E F u n q D) (i : I) (v : ι → ℝ) :
    E.exp (u (n i).minusChart (S.chart (n i).minusChart (n i).minus))
      ((F.outMat (n i).minusChart (S.chart (n i).minusChart (n i).minus)).mulVec
        ((n i).glue.mulVec v)) =
    E.exp (u (n i).plusChart (S.chart (n i).plusChart (n i).plus))
      ((F.outMat (n i).plusChart (S.chart (n i).plusChart (n i).plus)).mulVec v) := by
  rw [Matrix.mulVec_mulVec, h.2.2.1 i, h.2.1.1 i]

/-- The inverse operation uses the same geometric fiber at the two branches. -/
theorem log_at_node (h : CompatibleCenter E F u n q D) (i : I) (v : ι → ℝ) :
    (F.inMat (n i).minusChart (S.chart (n i).minusChart (n i).minus)).mulVec
      (E.log (u (n i).minusChart (S.chart (n i).minusChart (n i).minus)) v) =
    (n i).glue.mulVec
      ((F.inMat (n i).plusChart (S.chart (n i).plusChart (n i).plus)).mulVec
        (E.log (u (n i).plusChart (S.chart (n i).plusChart (n i).plus)) v)) := by
  have hm := (F.inv _ _ ((S.chart (n i).minusChart).map_source (n i).mem_minus)).2
  have hp := (F.inv _ _ ((S.chart (n i).plusChart).map_source (n i).mem_plus)).1
  have he := congrArg (fun B : Matrix ι ι ℝ =>
    F.inMat (n i).minusChart (S.chart (n i).minusChart (n i).minus) * B *
      F.inMat (n i).plusChart (S.chart (n i).plusChart (n i).plus)) (h.2.2.1 i)
  dsimp only at he
  rw [← Matrix.mul_assoc, hm, Matrix.one_mul, Matrix.mul_assoc
    (F.inMat (n i).minusChart (S.chart (n i).minusChart (n i).minus)), hp,
    Matrix.mul_one] at he
  rw [Matrix.mulVec_mulVec, he, h.2.1.1 i]

/-- A graph lies compactly in the specified domain, uniformly over all chart
targets. The *same* compact subsets work throughout the chosen neighborhood. -/
def InGraph (S : ChartSystem Surf A) (K : Set ((ι → ℝ) × (ι → ℝ)))
    (u v : SectionFamily A ι) : Prop :=
  ∀ a y, y ∈ (S.chart a).target → (u a y, v a y) ∈ K

def Represents {k : ℕ} {p : ℝ≥0∞} (x : NormalizedClasses S T k p)
    (s : SectionFamily A ι) : Prop :=
  ∃ h : s ∈ sobolevSections S T k p, sectionClass S T k p ⟨s, h⟩ = x

def ContinuousRep {k : ℕ} {p : ℝ≥0∞} (x : NormalizedClasses S T k p)
    (s : SectionFamily A ι) : Prop :=
  Represents x s ∧ ∀ a, ContinuousOn (s a) (S.chart a).target

theorem continuousRep_value {k : ℕ} {p : ℝ≥0∞} {x : NormalizedClasses S T k p}
    {s : SectionFamily A ι} (h : ContinuousRep x s) (m : MarkedPoint S) :
    IsPointValue S s m.chart m.pt (atMark s m) :=
  ⟨m.mem, s m.chart, (S.chart m.chart).target, S.isOpen_target _,
    (S.chart m.chart).map_source m.mem, Set.Subset.rfl, h.2 _,
    Filter.EventuallyEq.refl _ _, rfl⟩

/-- An open change of Banach coordinates. All smoothness requirements
are conclusions about the maps on the actual quotients below. -/
def SmoothPair {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (g : Y → X)
    (U : Set X) (V : Set Y) : Prop :=
  IsOpen U ∧ IsOpen V ∧ Set.MapsTo f U V ∧ Set.MapsTo g V U ∧
  Set.LeftInvOn g f U ∧ Set.LeftInvOn f g V ∧
  ∀ r : ℕ, ContDiffOn ℝ r f U ∧ ContDiffOn ℝ r g V

/-- On the overlap the change of charts is exactly log₂ after exp₁.
The two source spaces may have different frames or even different atlases,
provided the range is in the same coordinate space of maps. -/
theorem smooth_transition {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : Y → X} {f' : Z → Y} {g' : Y → Z}
    {U : Set X} {V V' : Set Y} {U' : Set Z}
    (h : SmoothPair f g U V) (h' : SmoothPair f' g' U' V') :
    SmoothPair (g' ∘ f) (g ∘ f') (U ∩ f ⁻¹' V') (U' ∩ f' ⁻¹' V) := by
  obtain ⟨ho, hv, hf, hg, hl, hr, hs⟩ := h
  obtain ⟨ho', hv', hf', hg', hl', hr', hs'⟩ := h'
  refine ⟨(hs 0).1.continuousOn.isOpen_inter_preimage ho hv',
    (hs' 0).1.continuousOn.isOpen_inter_preimage ho' hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hg' hx.2, show f' (g' (f x)) ∈ V from (hr' hx.2).symm ▸ hf hx.1⟩
  · intro x hx
    exact ⟨hg hx.2, show f (g (f' x)) ∈ V' from (hr hx.2).symm ▸ hf' hx.1⟩
  · intro x hx
    simp only [Function.comp_apply, hr' (show f x ∈ V' from hx.2), hl hx.1]
  · intro x hx
    simp only [Function.comp_apply, hr (show f' x ∈ V from hx.2), hl' hx.1]
  · intro r
    exact ⟨(hs' r).2.comp ((hs r).1.mono Set.inter_subset_left) (fun _ hx => hx.2),
      (hs r).2.comp ((hs' r).1.mono Set.inter_subset_left) (fun _ hx => hx.2)⟩

abbrev MapSpace (S : ChartSystem Surf A) (ι : Type) [Fintype ι] [DecidableEq ι]
    (k : ℕ) (p : ℝ≥0∞) := NormalizedClasses S (coordBundle S ι) k p

variable (k : ℕ) (p : ℝ≥0∞)

/-- Joint smoothness and fibrewise bounded linear inverse isomorphisms.
The right-hand input may be *any* representative. There is no nodal
evaluation and no matching condition on this space. -/
def TransportOn [Fintype A] [NormedAddCommGroup (NormalizedClasses S T k p)]
    [NormedSpace ℝ (NormalizedClasses S T k p)]
    (U : Set (NormalizedClasses S T k p)) (R : BundleCocycle S ι)
    [NormedAddCommGroup (NormalizedClasses S R (k-1) p)]
    [NormedSpace ℝ (NormalizedClasses S R (k-1) p)] : Prop :=
  let X := NormalizedClasses S T k p
  let Y := NormalizedClasses S R (k-1) p
  ∃ P : X → Y ≃L[ℝ] Y,
    (∀ x ∈ U, ∀ s, ContinuousRep x s → ∀ y : Y, ∀ t, Represents y t →
      Represents (P x y) (ptToBase E u (toCoord F s) t) ∧
      Represents ((P x).symm y) (ptFromBase E u (toCoord F s) t)) ∧
    ∀ r : ℕ, ContDiffOn ℝ r (fun z : X × Y => P z.1 z.2) (U ×ˢ Set.univ) ∧
      ContDiffOn ℝ r (fun z : X × Y => (P z.1).symm z.2) (U ×ˢ Set.univ)

/-- Neighborhoods may be shrunk inside any prescribed open neighborhoods
of the zero and diagonal graphs. The finite marks refer to D° or H°.
Membership of the constrained locus is tested in *both* directions. -/
def ChartConclusion [TopologicalSpace Surf] [Fintype A]
    [NormedAddCommGroup (NormalizedClasses S T k p)] [NormedSpace ℝ (NormalizedClasses S T k p)]
    [NormedAddCommGroup (MapSpace S ι k p)] [NormedSpace ℝ (MapSpace S ι k p)] : Prop :=
  ∀ O W, IsOpen O → IsOpen W → O ⊆ E.expDom → W ⊆ E.logDom →
    InGraph S O u 0 → InGraph S W u u →
    ∃ (U : Set (NormalizedClasses S T k p)) (V : Set (MapSpace S ι k p))
      (f : NormalizedClasses S T k p → MapSpace S ι k p)
      (g : MapSpace S ι k p → NormalizedClasses S T k p), ∃ K L,
      IsCompact K ∧ K ⊆ O ∧ IsCompact L ∧ L ⊆ W ∧
      (0 : NormalizedClasses S T k p) ∈ U ∧ ContinuousRep (f 0) u ∧
      SmoothPair f g U V ∧
      (∀ x ∈ U, (∃ s, ContinuousRep x s) ∧
        ∀ s, ContinuousRep x s → InGraph S K u (toCoord F s) ∧
          ContinuousRep (f x) (expChart E u (toCoord F s)) ∧
          (MatchedTangent F u n q D s ↔ MatchedMap n q D (expChart E u (toCoord F s)))) ∧
      (∀ y ∈ V, (∃ v, ContinuousRep y v) ∧
        ∀ v, ContinuousRep y v → InGraph S L u v ∧
          ContinuousRep (g y) (fromCoord F (logChart E u v)) ∧
          (MatchedMap n q D v ↔ MatchedTangent F u n q D (fromCoord F (logChart E u v)))) ∧
      (IsStandingOrder k → ∀ R : BundleCocycle S ι,
        SmoothNormalizedAtlas S R → AdaptedForms E R →
          SectionBanachExists S R (k-1) p ∧
          ∀ [_nR : NormedAddCommGroup (NormalizedClasses S R (k-1) p)]
            [_mR : NormedSpace ℝ (NormalizedClasses S R (k-1) p)],
            RealizesSectionNorm S R (k-1) p → TransportOn E F u k p U R)

def CompactChartAnalysis [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf]
    [Fintype A] [Fintype I] [Fintype J] : Prop :=
  SmoothNormalizedAtlas S T → CompatibleCenter E F u n q D →
  IsSobolevExponent p → ChartSobolevPointwiseCondition k 0 p →
    SectionBanachExists S T k p ∧ SectionBanachExists S (coordBundle S ι) k p ∧
    ∀ [_nT : NormedAddCommGroup (NormalizedClasses S T k p)]
      [_mT : NormedSpace ℝ (NormalizedClasses S T k p)]
      [_nM : NormedAddCommGroup (MapSpace S ι k p)]
      [_mM : NormedSpace ℝ (MapSpace S ι k p)],
      RealizesSectionNorm S T k p → RealizesSectionNorm S (coordBundle S ι) k p →
      ChartConclusion E F u n q D k p

end ExpSections

open ExpSections

/-- Compact normalization only. Main cylindrical weights are handled separately. -/
def SectionExpAnalysis : Prop :=
  (∀ (ι : Type) [Fintype ι] (r : ℕ) (κ : Type) [Fintype κ] (D : Set (ι → ℝ)) (x : ι → ℝ),
    TrueTangentSpaceIsKernel r κ D x) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : ExpTransportData ι), SmoothExpTransport E →
    LocalGeodesicConverse E ∧
    ∀ (Surf : Type) [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf]
      (A I J : Type) [Fintype A] [Fintype I] [Fintype J]
      (S : ChartSystem Surf A) (T : BundleCocycle S ι)
      (F : Frame S T) (u : SectionFamily A ι) (n : I → NodePair S ι)
      (q : J → MarkedPoint S) (D : J → Set (ι → ℝ)) (k : ℕ) (p : ℝ≥0∞),
        CompactChartAnalysis E F u n q D k p

theorem sectionExpAnalysis_spec (h : SectionExpAnalysis) {ι : Type} [Fintype ι] :
    ∀ (r : ℕ) (κ : Type) [Fintype κ] (D : Set (ι → ℝ)) (x : ι → ℝ),
      TrueTangentSpaceIsKernel r κ D x :=
  h.1 ι

end ImplicitAtlas.Full.EL
end
