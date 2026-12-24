import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry.Basic
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison

/-!
# Direct consequences of joint smootheness

Pardon, arXiv:1309.2370v6, §B.4 (p. 142) and Remark C.4.2 (p. 172): the ordinary Sobolev norms
are considered up to commensurability, and "the particular choice of trivializations and
connections … is not crucial: any other (fixed) choice would lead to a uniformly commensurable
norm".  A change of frames between two smooth normalized atlases is encoded by the datum
`JointlySmooth T U M N` of `ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison`: the union atlas
is smooth, the mixed matrices are smooth in the source chart, inverse on double overlaps and
cocyclic on triple overlaps.  From this datum we extract, without any new input,

* smoothness of every change of charts of the union atlas (`jointlySmooth_change`) and of
  every mixed matrix in the source chart (`jointlySmooth_matrix`);
* the `IsSmoothChange` datum of `ChartGeometry` for every mixed pair
  (`isSmoothChange_of_jointlySmooth`);
* symmetry of the notion under swapping the two summands (`jointlySmooth_swap`);
* the cocycle identities (`cocycle_left`, `cocycle_right`) and the inverse identities
  (`inverse_left`, `inverse_right`) for the mixed matrices.

Every proof is a projection of one of the three components of `JointlySmooth`, specialised to
the relevant `Sum` constructors (`unionChart S R = Sum.elim S.chart R.chart` and the four
branches of `unionMatrix`).  No norm estimate is made here.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open MeasureTheory
open scoped ENNReal

variable {Surf A B ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype B] [Fintype ι]
  [DecidableEq ι]

/-- **PR_ANALYSIS_EL2-SA-JSQ (1)** · Every change of charts inside the union atlas is smooth:
the first component of `JointlySmooth`. -/
theorem jointlySmooth_change (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (r : ℕ) :
    ∀ a b : A ⊕ B, ContDiffOn ℝ r (fun y => unionChart S R b ((unionChart S R a).symm y))
      ((unionChart S R a).symm.trans (unionChart S R b)).source := by
  simp only [JointlySmooth] at h
  obtain ⟨hsmooth, -, -⟩ := h
  exact fun a b => (hsmooth a b r).1

/-- **PR_ANALYSIS_EL2-SA-JSQ (2)** · Each mixed matrix is smooth in the source chart:
the second component of `JointlySmooth` on the mixed pair `(.inl a, .inr b)`. -/
theorem jointlySmooth_matrix (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (r : ℕ) (a : A) (b : B) :
    ContDiffOn ℝ r (fun y i j => M a b ((S.chart a).symm y) i j)
      ((S.chart a).symm.trans (R.chart b)).source := by
  simp only [JointlySmooth] at h
  obtain ⟨hsmooth, -, -⟩ := h
  exact (hsmooth (.inl a) (.inr b) r).2

/-- **PR_ANALYSIS_EL2-SA-JSQ (3)** · The change from the chart `a` of `S` to the chart `b`
of `R`, and its inverse, are smooth. -/
theorem isSmoothChange_of_jointlySmooth (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b : B) :
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ChartGeometry.IsSmoothChange S R a b := by
  simp only [JointlySmooth] at h
  obtain ⟨hsmooth, -, -⟩ := h
  exact ⟨fun r => (hsmooth (.inl a) (.inr b) r).1, fun r => (hsmooth (.inr b) (.inl a) r).1⟩

/-- **PR_ANALYSIS_EL2-SA-JSQ (4)** · Swapping the two summands exchanges the roles of
`T, U` and of `M, N`: joint smoothness is a symmetric datum. -/
theorem jointlySmooth_swap (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) : JointlySmooth U T N M := by
  simp only [JointlySmooth] at h
  obtain ⟨hsmooth, hinv, hcoc⟩ := h
  have chart : ∀ a' : B ⊕ A, unionChart R S a' = unionChart S R (Sum.swap a') := by
    rintro (a | a) <;> rfl
  have mat : ∀ (a' b' : B ⊕ A) (x : Surf),
      unionMatrix U T N M a' b' x = unionMatrix T U M N (Sum.swap a') (Sum.swap b') x := by
    rintro (a | a) (b | b) x <;> rfl
  simp only [JointlySmooth, chart, mat]
  exact ⟨fun a' b' r => ⟨(hsmooth (Sum.swap a') (Sum.swap b') r).1,
      (hsmooth (Sum.swap a') (Sum.swap b') r).2⟩,
    fun a' b' x => hinv (Sum.swap a') (Sum.swap b') x,
    fun a' b' d' x => hcoc (Sum.swap a') (Sum.swap b') (Sum.swap d') x⟩

/-- **PR_ANALYSIS_EL2-SA-JSQ (5)** · Left cocycle identity: changing first the chart within
`S` and then the frame towards `R` is the direct change of frame. -/
theorem cocycle_left (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a a' : A) (b : B) {x : Surf}
    (ha : x ∈ (S.chart a).source) (ha' : x ∈ (S.chart a').source) (hb : x ∈ (R.chart b).source) :
    M a' b x * T.trans a a' x = M a b x := by
  simp only [JointlySmooth] at h
  obtain ⟨-, -, hcoc⟩ := h
  exact hcoc (.inl a) (.inl a') (.inr b) x ha ha' hb

/-- **PR_ANALYSIS_EL2-SA-JSQ (6)** · Right cocycle identity: changing first the frame towards
`R` and then the chart within `R` is the direct change of frame. -/
theorem cocycle_right (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b b' : B) {x : Surf}
    (ha : x ∈ (S.chart a).source) (hb : x ∈ (R.chart b).source) (hb' : x ∈ (R.chart b').source) :
    U.trans b b' x * M a b x = M a b' x := by
  simp only [JointlySmooth] at h
  obtain ⟨-, -, hcoc⟩ := h
  exact hcoc (.inl a) (.inr b) (.inr b') x ha hb hb'

/-- **PR_ANALYSIS_EL2-SA-JSQ (7)** · The reverse mixed matrix is a left inverse of the mixed
matrix on double overlaps. -/
theorem inverse_left (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b : B) {x : Surf}
    (ha : x ∈ (S.chart a).source) (hb : x ∈ (R.chart b).source) :
    N b a x * M a b x = 1 := by
  simp only [JointlySmooth] at h
  obtain ⟨-, hinv, -⟩ := h
  exact hinv (.inl a) (.inr b) x ha hb

/-- **PR_ANALYSIS_EL2-SA-JSQ (8)** · The reverse mixed matrix is a right inverse of the mixed
matrix on double overlaps. -/
theorem inverse_right (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (T : BundleCocycle S ι) (U : BundleCocycle R ι) (M : ChangeMatrix Surf A B ι)
    (N : ChangeMatrix Surf B A ι) (h : JointlySmooth T U M N) (a : A) (b : B) {x : Surf}
    (ha : x ∈ (S.chart a).source) (hb : x ∈ (R.chart b).source) :
    M a b x * N b a x = 1 := by
  simp only [JointlySmooth] at h
  obtain ⟨-, hinv, -⟩ := h
  exact hinv (.inr b) (.inl a) x hb ha

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.JointlySmoothFacts
