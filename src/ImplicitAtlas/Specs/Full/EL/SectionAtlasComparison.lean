import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

/-!
# Changing finite atlases on a compact normalization

Pardon B.1 (pp. 137–138), B.4 (p. 142). The ordinary norms on the
normalization are considered up to commensurability. This concerns a fixed
surface, before introducing the weighted norms on degenerating cylinders.
-/
noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal

namespace SectionAtlas

variable {Surf A B ι : Type} [Fintype ι] [DecidableEq ι]
  {S : ChartSystem Surf A} {R : ChartSystem Surf B}
  {T : BundleCocycle S ι} {U : BundleCocycle R ι}

abbrev ChangeMatrix (X I J F : Type) := I → J → X → Matrix F F ℝ

/-- The original charts on both summands, irrespective of the cores. -/
def unionChart (S : ChartSystem Surf A) (R : ChartSystem Surf B) :
    A ⊕ B → PartialEquiv Surf PlaneCoord :=
  Sum.elim S.chart R.chart

/-- A column in the first frame is multiplied on the left to obtain the
coordinates in the second. The two diagonal blocks are fixed. -/
def unionMatrix (T : BundleCocycle S ι) (U : BundleCocycle R ι)
    (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) :
    ChangeMatrix Surf (A ⊕ B) (A ⊕ B) ι
  | .inl a, .inl b => T.trans a b
  | .inl a, .inr b => M a b
  | .inr a, .inl b => N a b
  | .inr a, .inr b => U.trans a b

/-- The charts are mutually smoothly compatible. In both directions the
matrices are smooth in source coordinates, inverse on double overlaps
and satisfy all mixed identities on triple overlaps. -/
def JointlySmooth (T : BundleCocycle S ι) (U : BundleCocycle R ι)
    (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι) : Prop :=
  let c := unionChart S R
  let g := unionMatrix T U M N
  (∀ a b (r : ℕ),
    ContDiffOn ℝ r (fun y => c b ((c a).symm y)) ((c a).symm.trans (c b)).source ∧
    ContDiffOn ℝ r (fun y i j => g a b ((c a).symm y) i j)
      ((c a).symm.trans (c b)).source) ∧
  (∀ a b x, x ∈ (c a).source → x ∈ (c b).source → g b a x * g a b x = 1) ∧
  ∀ a b d x, x ∈ (c a).source → x ∈ (c b).source → x ∈ (c d).source →
    g b d x * g a b x = g a d x

/-- Selector made on the underlying surface, with no requirement off a
chart target. No regularity of the selection itself is required. -/
abbrev Selector (S : ChartSystem Surf A) := ∀ x : Surf, {a // x ∈ (S.chart a).source}

def chooseChart (S : ChartSystem Surf A) : Selector S :=
  fun x => ⟨Classical.choose (S.cover x), Classical.choose_spec (S.cover x)⟩

/-- Agreement on every overlap, using the full coordinate domains. -/
def Represents (S : ChartSystem Surf A) (R : ChartSystem Surf B)
    (M : ChangeMatrix Surf A B ι) (s : SectionFamily A ι) (t : SectionFamily B ι) : Prop :=
  ∀ a b, ∀ᵐ y ∂(volume.restrict ((S.chart a).symm.trans (R.chart b)).source),
    t b (R.chart b ((S.chart a).symm y)) =
      (M a b ((S.chart a).symm y)).mulVec (s a y)

/-- Re-express a section in the target frames. The values outside a target
are immaterial. The partial equivalences are total functions there. -/
def reframe (R : ChartSystem Surf B) (M : ChangeMatrix Surf A B ι) (q : Selector S) :
    SectionFamily A ι →ₗ[ℝ] SectionFamily B ι where
  toFun s b z :=
    let x := (R.chart b).symm z
    let a := (q x).val
    (M a b x).mulVec (s a (S.chart a x))
  map_add' s t := by
    funext b z
    simp only [Pi.add_apply, Matrix.mulVec_add]
  map_smul' c s := by
    funext b z
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mulVec_smul]

variable {k : ℕ} {p : ℝ≥0∞}

abbrev Reps (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞) :=
  ↥(sobolevSections S T k p)

/-- Only the conditions needed for a concrete linear formula to descend. -/
def Descends (T : BundleCocycle S ι) (U : BundleCocycle R ι) (k : ℕ) (p : ℝ≥0∞)
    (f : SectionFamily A ι →ₗ[ℝ] SectionFamily B ι) : Prop :=
  (∀ s : Reps T k p, f s.val ∈ sobolevSections R U k p) ∧
  ∀ s t : Reps T k p, SameSectionAE S s.val t.val → SameSectionAE R (f s.val) (f t.val)

variable {f : SectionFamily A ι →ₗ[ℝ] SectionFamily B ι}

def onReps (h : Descends T U k p f) (s : Reps T k p) : Reps U k p :=
  ⟨f s.val, h.1 s⟩

def onClasses (h : Descends T U k p f) :
    NormalizedClasses S T k p → NormalizedClasses R U k p :=
  Quotient.map (onReps h) (fun s t hst => h.2 s t hst)

theorem onClasses_mk (h : Descends T U k p f) (s : Reps T k p) :
    onClasses h (sectionClass S T k p s) = sectionClass R U k p (onReps h s) := rfl

/-- Operations induced by pointwise operations on the actual quotient. -/
def addClasses (l : SobolevSectionsLinear S T k p) :
    NormalizedClasses S T k p → NormalizedClasses S T k p → NormalizedClasses S T k p :=
  Quotient.map₂ (fun s t : Reps T k p => (⟨s.val + t.val, l.2.1 s.val s.property t.val t.property⟩ :
    Reps T k p)) (by
      intro s s' hs t t' ht a
      filter_upwards [hs a, ht a] with x hx hy
      exact congrArg₂ (· + ·) hx hy)

def smulClasses (l : SobolevSectionsLinear S T k p) (c : ℝ) :
    NormalizedClasses S T k p → NormalizedClasses S T k p :=
  Quotient.map (fun s : Reps T k p => (⟨c • s.val, l.2.2 c s.val s.property⟩ : Reps T k p))
    (by
      intro s t hs a
      filter_upwards [hs a] with x hx
      exact congrArg (c • ·) hx)

theorem map_addClasses (h : Descends T U k p f) (l : SobolevSectionsLinear S T k p)
    (m : SobolevSectionsLinear R U k p) (x y : NormalizedClasses S T k p) :
    onClasses h (addClasses l x y) = addClasses m (onClasses h x) (onClasses h y) := by
  refine Quotient.inductionOn₂ x y ?_
  intro s t
  apply congrArg (sectionClass R U k p)
  exact Subtype.ext (f.map_add s.val t.val)

theorem map_smulClasses (h : Descends T U k p f) (l : SobolevSectionsLinear S T k p)
    (m : SobolevSectionsLinear R U k p) (c : ℝ) (x : NormalizedClasses S T k p) :
    onClasses h (smulClasses l c x) = smulClasses m c (onClasses h x) := by
  refine Quotient.inductionOn x ?_
  intro s
  apply congrArg (sectionClass R U k p)
  exact Subtype.ext (f.map_smul c s.val)


variable [Fintype A] [Fintype B]

def NormDescends (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞) : Prop :=
  ∀ s t : Reps T k p, SameSectionAE S s.val t.val →
    sobolevNorm S k p s.val = sobolevNorm S k p t.val

def classNorm (h : NormDescends T k p) : NormalizedClasses S T k p → ℝ :=
  Quotient.lift (fun s : Reps T k p => sobolevNorm S k p s.val) h

/-- A single bound works for all selectors on the fixed pair of atlases.
The reverse overlap condition permits the actual inverse to be computed. -/
def Transport (T : BundleCocycle S ι) (U : BundleCocycle R ι)
    (M : ChangeMatrix Surf A B ι) (N : ChangeMatrix Surf B A ι)
    (k : ℕ) (p : ℝ≥0∞) : Prop :=
  SobolevSectionsLinear S T k p ∧ NormDescends T k p ∧
  (∀ q : Selector S, Descends T U k p (reframe R M q)) ∧
  (∀ (q : Selector S) (s : Reps T k p),
    Represents S R M s.val (reframe R M q s.val) ∧
    Represents R S N (reframe R M q s.val) s.val ∧
    ∀ t : Reps U k p, Represents S R M s.val t.val ↔
      SameSectionAE R (reframe R M q s.val) t.val) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ (q : Selector S) (s : Reps T k p),
    sobolevNorm R k p (reframe R M q s.val) ≤ C * sobolevNorm S k p s.val

variable {M : ChangeMatrix Surf A B ι} {N : ChangeMatrix Surf B A ι}

namespace Transport

def push (h : Transport T U M N k p) (q : Selector S) :
    NormalizedClasses S T k p → NormalizedClasses R U k p :=
  onClasses (h.2.2.1 q)

theorem choice_independent (h : Transport T U M N k p) (q q' : Selector S) :
    h.push q = h.push q' := by
  funext x
  refine Quotient.inductionOn x ?_
  intro s
  apply (sectionClass_eq_iff R U k p (onReps (h.2.2.1 q) s)
    (onReps (h.2.2.1 q') s)).2
  exact (h.2.2.2.1 q s).2.2 _ |>.mp (h.2.2.2.1 q' s).1

theorem left_inverse (h : Transport T U M N k p) (g : Transport U T N M k p)
    (q : Selector S) (r : Selector R) : Function.LeftInverse (g.push r) (h.push q) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro s
  let t := onReps (h.2.2.1 q) s
  apply (sectionClass_eq_iff S T k p (onReps (g.2.2.1 r) t) s).2
  exact ((g.2.2.2.1 r t).2.2 s).mp (h.2.2.2.1 q s).2.1

/-- The equivalence is computed using the prescribed changes of coordinates. -/
def equivalence (h : Transport T U M N k p) (g : Transport U T N M k p) :
    NormalizedClasses S T k p ≃ NormalizedClasses R U k p where
  toFun := h.push (chooseChart S)
  invFun := g.push (chooseChart R)
  left_inv := h.left_inverse g _ _
  right_inv := g.left_inverse h _ _

theorem additive (h : Transport T U M N k p) (g : Transport U T N M k p)
    (x y : NormalizedClasses S T k p) :
    h.equivalence g (addClasses h.1 x y) =
      addClasses g.1 (h.equivalence g x) (h.equivalence g y) :=
  map_addClasses (h.2.2.1 (chooseChart S)) h.1 g.1 x y

theorem homogeneous (h : Transport T U M N k p) (g : Transport U T N M k p)
    (c : ℝ) (x : NormalizedClasses S T k p) :
    h.equivalence g (smulClasses h.1 c x) = smulClasses g.1 c (h.equivalence g x) :=
  map_smulClasses (h.2.2.1 (chooseChart S)) h.1 g.1 c x

theorem bounded (h : Transport T U M N k p) (g : Transport U T N M k p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : NormalizedClasses S T k p,
      classNorm g.2.1 (h.equivalence g x) ≤ C * classNorm h.2.1 x := by
  obtain ⟨C, hC, hbound⟩ := h.2.2.2.2
  refine ⟨C, hC, fun x => Quotient.inductionOn x ?_⟩
  exact hbound (chooseChart S)

theorem bounded_inverse (h : Transport T U M N k p) (g : Transport U T N M k p) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : NormalizedClasses R U k p,
      classNorm h.2.1 ((h.equivalence g).symm y) ≤ C * classNorm g.2.1 y :=
  g.bounded h

end Transport

/-- The analysis on one atlas must give local membership on the entire
target, including points outside the designated core. -/
def FullTargets : Prop :=
  ∀ {X I F : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Fintype I] [Fintype F] [DecidableEq F],
    ∀ (P : ChartSystem X I) (V : BundleCocycle P F), SmoothNormalizedAtlas P V →
    ∀ (n : ℕ) (r : ℝ≥0∞), IsSobolevExponent r →
    ∀ s ∈ sobolevSections P V n r, ∀ a i,
      IsChartSobolevLoc (P.chart a).target n r (fun y => s a y i)

/-- Analytic obligations for a pair of smooth finite presentations. -/
def Comparison : Prop :=
  ∀ {X I J F : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Fintype I] [Fintype J] [Fintype F] [DecidableEq F],
    ∀ (P : ChartSystem X I) (Q : ChartSystem X J)
      (V : BundleCocycle P F) (W : BundleCocycle Q F),
    SmoothNormalizedAtlas P V → SmoothNormalizedAtlas Q W →
    ∀ D E, JointlySmooth V W D E → ∀ n r, IsSobolevExponent r →
    Transport V W D E n r ∧ Transport W V E D n r

end SectionAtlas

def SectionAtlasAnalysis : Prop := SectionAtlas.FullTargets ∧ SectionAtlas.Comparison

variable {Surf A ι : Type} [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf]
  [Fintype A] [Fintype ι] [DecidableEq ι]

theorem sectionAtlasAnalysis_spec (h : SectionAtlasAnalysis) :
    ∀ (S : ChartSystem Surf A) (T : BundleCocycle S ι),
    SmoothNormalizedAtlas S T → ∀ (k : ℕ) (p : ENNReal), IsSobolevExponent p →
    ∀ s ∈ sobolevSections S T k p, ∀ a i,
      IsChartSobolevLoc (S.chart a).target k p (fun y => s a y i) := h.1

namespace SectionAtlas

variable {S R : ChartSystem Surf A} {T : BundleCocycle S ι} {U : BundleCocycle R ι}

omit [CompactSpace Surf] [T2Space Surf] [Fintype A] in
/-- Changing cores alone introduces no extra compatibility hypothesis. -/
theorem joint_of_same_charts (hs : SmoothNormalizedAtlas S T)
    (hc : R.chart = S.chart) (ht : U.trans = T.trans) :
    JointlySmooth T U T.trans T.trans := by
  let fold : A ⊕ A → A := Sum.elim id id
  have chart : ∀ a, unionChart S R a = S.chart (fold a) := by
    rintro (a | a)
    · rfl
    · exact congrFun hc a
  have mat : ∀ a b, unionMatrix T U T.trans T.trans a b = T.trans (fold a) (fold b) := by
    rintro (a | a) (b | b)
    · rfl
    · rfl
    · rfl
    · exact congrFun (congrFun ht a) b
  simp only [JointlySmooth, chart, mat]
  refine ⟨fun a b r => ⟨(hs.2 _ _).1 r, (hs.2 _ _).2 r⟩, ?_, ?_⟩
  · intro a b x ha hb
    exact (T.trans_comp _ _ _ x ha hb ha).trans (T.trans_self _ x ha)
  · intro a b c x ha hb hd
    exact T.trans_comp _ _ _ x ha hb hd

/-- One-sided comparison on the *unchanged representatives*. The other
direction is the same assertion with the data interchanged. -/
theorem core_bound (h : SectionAtlasAnalysis) (hs : SmoothNormalizedAtlas S T)
    (hr : SmoothNormalizedAtlas R U) (hc : R.chart = S.chart) (ht : U.trans = T.trans)
    (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ sobolevSections S T k p,
      s ∈ sobolevSections R U k p ∧ sobolevNorm R k p s ≤ C * sobolevNorm S k p s := by
  obtain ⟨f, g⟩ := h.2 S R T U hs hr _ _ (joint_of_same_charts hs hc ht) k p hp
  obtain ⟨C, hC, bound⟩ := f.2.2.2.2
  refine ⟨C, hC, ?_⟩
  intro s hmem
  have hmem' : s ∈ sobolevSections R U k p := by
    constructor
    · simp only [IsCompatibleFamily, hc, ht]
      exact hmem.1
    · intro a i
      have loc := sectionAtlasAnalysis_spec h S T hs k p hp s hmem a i
      apply loc (R.core a) (R.isOpen_core a)
      rw [← hc]
      exact R.relCompact_core a
  refine ⟨hmem', ?_⟩
  let q := chooseChart S
  let v : Reps T k p := ⟨s, hmem⟩
  let w : Reps U k p := ⟨s, hmem'⟩
  have same : Represents S R T.trans s s := by
    simp only [Represents, hc]
    exact hmem.1
  have heq := g.2.1 (onReps (f.2.2.1 q) v) w (((f.2.2.2.1 q v).2.2 w).mp same)
  exact le_trans (le_of_eq heq.symm) (bound q v)

theorem core_membership_iff (h : SectionAtlasAnalysis) (hs : SmoothNormalizedAtlas S T)
    (hr : SmoothNormalizedAtlas R U) (hc : R.chart = S.chart) (ht : U.trans = T.trans)
    (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p) (s : SectionFamily A ι) :
    s ∈ sobolevSections S T k p ↔ s ∈ sobolevSections R U k p := by
  obtain ⟨_, _, f⟩ := core_bound h hs hr hc ht k p hp
  obtain ⟨_, _, g⟩ := core_bound h hr hs hc.symm ht.symm k p hp
  exact ⟨fun x => (f s x).1, fun x => (g s x).1⟩

end SectionAtlas
end ImplicitAtlas.Full.EL
end
