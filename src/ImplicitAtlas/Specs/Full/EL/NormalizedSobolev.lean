import ImplicitAtlas.Specs.Full.EL.SobolevBundle

/-! Local Sobolev analysis and the geometric quotient on the compact normalization.
Pardon, (B.1.6–7), B.4 pp. 142–143, C.1.6. The statements below about the
plane are obligations, not assumptions in the definition of a section. -/
noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal

/-- One distributional derivative, allowing a change of the input representative. -/
def WeakFirstUnique : Prop :=
  ∀ U : Set PlaneCoord, IsOpen U → ∀ v f f' g g',
    f =ᵐ[volume.restrict U] f' → chartWeakDeriv U v f g →
    chartWeakDeriv U v f' g' → g =ᵐ[volume.restrict U] g'

def WeakWordUnique : Prop :=
  ∀ U : Set PlaneCoord, IsOpen U → ∀ w f f' g g',
    f =ᵐ[volume.restrict U] f' → chartWeakDerivWord U w f g →
    chartWeakDerivWord U w f' g' → g =ᵐ[volume.restrict U] g'

theorem weakWordUnique_of_first (H : WeakFirstUnique) : WeakWordUnique := by
  intro U hU w
  induction w with
  | nil =>
    intro f f' g g' hf h h'
    change f =ᵐ[volume.restrict U] g at h
    change f' =ᵐ[volume.restrict U] g' at h'
    exact h.symm.trans (hf.trans h')
  | cons v w ih =>
    intro f f' g g' hf h h'
    obtain ⟨a, ha, da⟩ := h
    obtain ⟨b, hb, db⟩ := h'
    exact H U hU v a b g g' (ih f f' a b hf ha hb) da db

/-- The infimum norm agrees with every admissible jet, including order zero. -/
def WeakJetNormAgreement : Prop :=
  ∀ U : Set PlaneCoord, IsOpen U → ∀ k p f G, HasChartWeakJet U k p f G →
    chartSobolevNormPow U k p f = chartJetNormPow U k p G

theorem weakJetNormAgreement_of_word (H : WeakWordUnique) : WeakJetNormAgreement := by
  intro U hU k p f G hG
  unfold chartSobolevNormPow
  apply le_antisymm
  · exact iInf₂_le G hG
  · refine le_iInf₂ fun J hJ => ?_
    apply le_of_eq
    refine Finset.sum_congr rfl fun ab hab => ?_
    apply lintegral_congr_ae
    filter_upwards [H U hU (chartDirectionWord ab) f f (G ab) (J ab)
      (Filter.EventuallyEq.refl _ _) (hG ab hab).1 (hJ ab hab).1] with x hx
    simp only [hx]

/-- Linear norm and completeness on actual a.e. classes, not all pointwise functions. -/
def ChartClassBanach (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) : Prop :=
  let W := ChartSobolevClasses U k p
  let N := chartSobolevClassNorm U k p
  0 ∈ W ∧
  (∀ f ∈ W, ∀ g ∈ W, f + g ∈ W ∧ N (f + g) ≤ N f + N g) ∧
  (∀ c : ℝ, ∀ f ∈ W, c • f ∈ W ∧ N (c • f) = |c| * N f) ∧
  (∀ f ∈ W, 0 ≤ N f ∧ (N f = 0 ↔ f = 0)) ∧
  (∀ u : ℕ → PlaneCoord →ₘ[volume.restrict U] ℝ, (∀ n, u n ∈ W) →
    (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i j, m ≤ i → m ≤ j → N (u i - u j) < ε) →
      ∃ v ∈ W, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i, m ≤ i → N (u i - v) < ε)

/-- Each interior estimate is uniform over the functions and the compact core only. -/
def InteriorChartEstimate (U : Set PlaneCoord) (k l : ℕ) (p : ℝ≥0∞) : Prop :=
  ∀ V : Set PlaneCoord, IsOpen V → IsChartRelCompact V U →
    ∃ C : ℝ, 0 < C ∧ ∀ F : PlaneCoord → ℝ, IsChartSobolev U k p F →
      ContDiffOn ℝ l F U → ∀ x ∈ closure V,
        ‖F x‖ ≤ C * chartSobolevNorm U k p F ∧
        ∀ j : ℕ, j ≤ l → ‖iteratedFDeriv ℝ j F x‖ ≤ C * chartSobolevNorm U k p F

def ChartRepresentativeEmbedding : Prop :=
  ∀ U : Set PlaneCoord, IsOpen U → ∀ k l p, IsSobolevExponent p →
    ChartSobolevPointwiseCondition k l p → ∀ f : PlaneCoord → ℝ,
    IsChartSobolev U k p f → HasChartCkRepresentative U l f

def LocalChartAnalysis : Prop :=
  WeakFirstUnique ∧ WeakWordUnique ∧ WeakJetNormAgreement ∧
  (∀ U : Set PlaneCoord, IsOpen U → ∀ k p, IsSobolevExponent p →
    ChartClassBanach U k p ∧
    (∀ f g : PlaneCoord → ℝ, f =ᵐ[volume.restrict U] g → IsChartSobolev U k p f →
       IsChartSobolev U k p g ∧ chartSobolevENorm U k p f ≠ ⊤ ∧
       chartSobolevNorm U k p f = chartSobolevNorm U k p g) ∧
    (∀ l, ChartSobolevPointwiseCondition k l p → InteriorChartEstimate U k l p)) ∧
  ChartRepresentativeEmbedding

theorem chartEmbedding_of_local (h : LocalChartAnalysis) : ChartRepresentativeEmbedding :=
  h.2.2.2.2

section
variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : ChartSystem Surf A) (T : BundleCocycle S ι)

/-- Topological charts and smooth coordinate/frame changes. The chart system
already requires relatively compact open cores covering the surface. -/
def SmoothNormalizedAtlas [TopologicalSpace Surf] : Prop :=
  (∀ a, IsOpen (S.chart a).source ∧ ContinuousOn (S.chart a) (S.chart a).source ∧
    ContinuousOn (S.chart a).symm (S.chart a).target) ∧
  ∀ a b, (∀ r : ℕ, ContDiffOn ℝ r (fun y => S.chart b ((S.chart a).symm y))
    ((S.chart a).symm.trans (S.chart b)).source) ∧
    ∀ r : ℕ, ContDiffOn ℝ r
      (fun y => fun i j => T.trans a b ((S.chart a).symm y) i j)
      ((S.chart a).symm.trans (S.chart b)).source

/-- All full chart targets are used for the equivalence, unlike the norm on cores. -/
def SameSectionAE (s t : SectionFamily A ι) : Prop :=
  ∀ a, s a =ᵐ[volume.restrict (S.chart a).target] t a

def sectionAERel (k : ℕ) (p : ℝ≥0∞) : Setoid ↥(sobolevSections S T k p) where
  r s t := SameSectionAE S s.val t.val
  iseqv := ⟨fun _ _ => Filter.EventuallyEq.refl _ _,
    fun h a => (h a).symm, fun h g a => (h a).trans (g a)⟩

def NormalizedClasses (k : ℕ) (p : ℝ≥0∞) := Quotient (sectionAERel S T k p)

def sectionClass (k : ℕ) (p : ℝ≥0∞) (s : ↥(sobolevSections S T k p)) :
    NormalizedClasses S T k p := Quotient.mk (sectionAERel S T k p) s

theorem sectionClass_eq_iff (k : ℕ) (p : ℝ≥0∞) (s t : ↥(sobolevSections S T k p)) :
    sectionClass S T k p s = sectionClass S T k p t ↔ SameSectionAE S s.val t.val :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- A Banach structure on the actual quotient must implement the indicated
operations on all representatives. This specification is used under an existential. -/
def RealizesSectionNorm [Fintype A] (k : ℕ) (p : ℝ≥0∞)
    [NormedAddCommGroup (NormalizedClasses S T k p)]
    [NormedSpace ℝ (NormalizedClasses S T k p)] : Prop :=
  CompleteSpace (NormalizedClasses S T k p) ∧
  (∀ s, ‖sectionClass S T k p s‖ = sobolevNorm S k p s.val) ∧
  (∀ s t u : ↥(sobolevSections S T k p), s.val + t.val = u.val →
    sectionClass S T k p s + sectionClass S T k p t = sectionClass S T k p u) ∧
  (∀ (c : ℝ) (s t : ↥(sobolevSections S T k p)), c • s.val = t.val →
    c • sectionClass S T k p s = sectionClass S T k p t)

/-- Quantify over the normed structure rather than assuming its existence. -/
def SectionBanachExists [Fintype A] (k : ℕ) (p : ℝ≥0∞) : Prop :=
  ∃ n : NormedAddCommGroup (NormalizedClasses S T k p),
    letI := n
    ∃ m : NormedSpace ℝ (NormalizedClasses S T k p),
      letI := m
      RealizesSectionNorm S T k p

/-- A bounded evaluation is pinned down on every representative. -/
def SectionEvaluationExists [Fintype A] (k : ℕ) (p : ℝ≥0∞)
    [NormedAddCommGroup (NormalizedClasses S T k p)]
    [NormedSpace ℝ (NormalizedClasses S T k p)] (a : A) (z : Surf) : Prop :=
  ∃! ev : NormalizedClasses S T k p →L[ℝ] (ι → ℝ),
    ∀ s : ↥(sobolevSections S T k p), IsPointValue S s.val a z (ev (sectionClass S T k p s))

/-- Use the true tangent of a regular codimension-two zero set. The point
lies in the interior stratum. The chart must avoid the two node preimages. -/
def TransverseInterior (u : PlaneCoord → ι → ℝ) (D : Set (ι → ℝ))
    (x : PlaneCoord) (r : ℕ) : Prop :=
  u x ∈ D ∧ IsEmbeddedSubmanifoldAt r (Fin 2) D (u x) ∧ DifferentiableAt ℝ u x ∧
  LinearMap.range ((fderiv ℝ u x : PlaneCoord →L[ℝ] (ι → ℝ)) :
    PlaneCoord →ₗ[ℝ] (ι → ℝ)) ⊔ trueTangentSpace D (u x) = ⊤

def MovingIntersectionGerm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u : W → PlaneCoord → ι → ℝ) (D : Set (ι → ℝ)) (w : W) (z : PlaneCoord)
    (V : Set PlaneCoord) (l : ℕ) : Prop :=
  ∃ x Ω, IsMovingIntersection u D x w z Ω ∧ IsMovingIntersectionUnique u D x w ∧
    Set.MapsTo x Ω V ∧ ContDiffOn ℝ l x Ω ∧
    ∃ V' : Set PlaneCoord, IsOpen V' ∧ z ∈ V' ∧ V' ⊆ V ∧
      ∀ b ∈ Ω, x b ∈ V' ∧ ∀ y ∈ V', u b y ∈ D → y = x b

end
end ImplicitAtlas.Full.EL
end
