import ImplicitAtlas.Specs.Full.AN.Floer.EndGluing

/-! Pardon, Appendix C.1.3, pp. 166–167. Local families on the normalization,
the three groups of deformation coordinates, and the quotient source. -/
noncomputable section
open scoped Classical Manifold ContDiff
open Set
namespace ImplicitAtlas.Full.AN

namespace CylinderVariation

variable {n k : ℕ} (T : FloerCylinderTree k) (p : FloerMorsePath n k)

/-- Circles in the fixed Riemann sphere, including lines through infinity. -/
def IsRound (s : Set RiemannSphere) : Prop :=
  (∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ s = OnePoint.some '' Metric.sphere z r) ∨
  (∃ z v : ℂ, v ≠ 0 ∧ s = insert OnePoint.infty
    (Set.range fun t : ℝ => OnePoint.some (z + t • v)))

/-- The image of a cross section must be round in a conformal sphere coordinate
for the varying structure, not just in some smooth coordinate. -/
def CircularFor (j : RiemannSphere → ℂ →L[ℝ] ℂ) (s : Set RiemannSphere) : Prop :=
  ∃ φ : RiemannSphere ≃ RiemannSphere,
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm ∧
    (∀ x v, realSphereDifferential φ x (j x v) =
      Complex.I * realSphereDifferential φ x v) ∧ IsRound (φ '' s)

/-- The punctured cylindrical end extends over the missing node by a holomorphic
disk embedding. The chart includes the closed disk to control the outer circle. -/
def IsNodeEnd (x : RiemannSphere) (E : Cylinder → RiemannSphere) : Prop :=
  ∃ f : PartialHomeomorph ℂ RiemannSphere, Metric.closedBall 0 1 ⊆ f.source ∧
    f 0 = x ∧ MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f f.source ∧
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f.symm f.target ∧
    ∀ q : Cylinder, 0 ≤ q.2 → E q = f q.coord⁻¹

abbrev Side (c : T.Branch) := ↥(T.bubbleEndsOn c)
abbrev StableBubble := {c : T.Branch // T.IsBubbleBranch c ∧ 3 ≤ Fintype.card (Side T c)}
abbrev ConstantMarked := {i : Fin k // (∀ s t, p.line i s = p.line i t) ∧
    Nonempty (Side T (T.main i))}

def extra (b : StableBubble T) : ℕ := Fintype.card (Side T b.val) - 3
def node {c : T.Branch} (e : Side T c) : RiemannSphere :=
  (T.bubbleNode e.val.1 e.val.2).2

/-- Choose an order of *all* node preimages on each stable bubble and one reference
node on each marked constant main component, independently of y. -/
structure Labels where
  order : ∀ b : StableBubble T, Fin (extra T b + 3) ≃ Side T b.val
  anchor : ∀ i : ConstantMarked T p, Side T (T.main i.val)

abbrev BubbleSlot := Σ b : StableBubble T, Fin (extra T b)
abbrev MovingSlot := Σ i : p.Nonconstant, Side T (T.main i.val)
abbrev AngleSlot := Σ i : ConstantMarked T p, Side T (T.main i.val)
abbrev HeightSlot (l : Labels T p) :=
  Σ i : ConstantMarked T p, {e : Side T (T.main i.val) // e ≠ l.anchor i}

/-- Flat coordinates on the three factors. The last factor uses angles in a
local arc and height differences relative to one node, removing one real dimension. -/
abbrev Model (l : Labels T p) := (BubbleSlot T → ℂ) × (MovingSlot T p → ℂ) ×
    (AngleSlot T p → ℝ) × (HeightSlot T p l → ℝ)

abbrev FamilyJ (m : ℕ) :=
  (Fin m → ℝ) → T.Branch → RiemannSphere → ℂ →L[ℝ] ℂ
abbrev FamilyA (m : ℕ) :=
  (Fin m → ℝ) → Fin k → T.Branch → RiemannSphere → Cylinder
abbrev Ends := Fin T.nBubble → Fin 2 → Cylinder → RiemannSphere

variable {m : ℕ} (J : FamilyJ T m) (A : FamilyA T m)

/-- Smoothness of the endomorphism on the total tangent bundle, avoiding
the false requirement of smooth preferred-chart matrix coefficients at infinity. -/
def SmoothJ (U : Set (Fin m → ℝ)) (c : T.Branch) : Prop :=
  ContMDiffOn (𝓘(ℝ, Fin m → ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)))
    (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
    (fun q : (Fin m → ℝ) × TangentBundle 𝓘(ℝ, ℂ) RiemannSphere =>
      (⟨q.2.1, J q.1 c q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, ℂ) RiemannSphere))
    (U ×ˢ Set.univ)

def value (y : Fin m → ℝ) (i : Fin k) (e : Side T (T.main i)) : Cylinder :=
  A y i (T.main i) (node T e)

def relativeAngle (a b : Cylinder) : ℝ :=
  Complex.arg (AddCircle.toCircle (a.1 - b.1) : ℂ)

variable (l : Labels T p)
abbrev Normalizations := (Fin m → ℝ) → (b : StableBubble T) → NormalizedMarkedSphere (extra T b)

def coordinates (F : Normalizations (m := m) T) (y : Fin m → ℝ) : Model T p l :=
  (fun s => (F y s.1).toM0.val s.2,
   fun s => (value T A y s.1.val s.2).coord,
   fun s => relativeAngle (value T A y s.1.val s.2) (value T A 0 s.1.val s.2),
   fun s => (value T A y s.1.val s.2.val).2 - (value T A y s.1.val (l.anchor s.1)).2)

/-- Local diffeomorphism onto the open image, as on p. 167. Its forward map is
fixed by the three factors, and no comparison between abstract spaces is assumed. -/
def Parameters (U : Set (Fin m → ℝ)) : Prop :=
  ∃ F : Normalizations (m := m) T,
    (∀ y ∈ U, ∀ b, (F y b).j = J y b.val ∧
      (F y b).marks = fun i => node T (l.order b i)) ∧
    (∀ y ∈ U, ∀ s : AngleSlot T p,
      |relativeAngle (value T A y s.1.val s.2) (value T A 0 s.1.val s.2)| < Real.pi) ∧
    let f := coordinates T p A l F
    IsOpen (f '' U) ∧ ContDiffOn ℝ ∞ f U ∧
    ∃ g : Model T p l → (Fin m → ℝ), ContDiffOn ℝ ∞ g (f '' U) ∧
      Set.LeftInvOn g f U ∧ Set.RightInvOn g f (f '' U)

/-- A height gauge loses exactly the common translation, even for a singleton. -/
theorem same_gauge_iff {ι : Type} (a : ι) (u v : ι → Cylinder) :
    ((∀ i, (u i).1 = (v i).1) ∧
      ∀ i, i ≠ a → (u i).2 - (u a).2 = (v i).2 - (v a).2) ↔
    ∃ r : ℝ, ∀ i, u i = ((v i).1, (v i).2 + r) := by
  constructor
  · rintro ⟨ht, hs⟩
    refine ⟨(u a).2 - (v a).2, fun i => Prod.ext (ht i) ?_⟩
    change (u i).2 = (v i).2 + ((u a).2 - (v a).2)
    by_cases h : i = a
    · subst i; ring
    · linarith [hs i h]
  · rintro ⟨r, hr⟩
    exact ⟨fun i => by rw [hr i], fun i _ => by rw [hr i, hr a]; dsimp; ring⟩

def mainEnd (N : ℝ) (i : Fin k) : Set RiemannSphere :=
  {x | x = T.negEnd i ∨ x = T.posEnd i ∨ N ≤ |(T.cylinder i (T.main i) x).2|}

def bubbleDisk (E : Ends T) (e : Fin T.nBubble × Fin 2) : Set T.Preimage :=
  insert (T.bubbleNode e.1 e.2)
    ((fun q => ((T.bubbleNode e.1 e.2).1, E e.1 e.2 q)) '' {q : Cylinder | 0 ≤ q.2})

def CR (j : RiemannSphere → ℂ →L[ℝ] ℂ) (f : RiemannSphere → Cylinder)
    (x : RiemannSphere) : Prop :=
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (f z).coord) x
  ∀ v, D (j x v) = Complex.I * D v

end CylinderVariation

open CylinderVariation
variable {n k : ℕ}

/-- Local choices on the normalization in (C.1.2)–(C.1.3). No family on glued
curves, or existence result for such a family, is included in these data. -/
structure FloerCylinderDeformation (T : FloerCylinderTree k) (p : FloerMorsePath n k) where
  N : ℝ
  positive : 0 < N
  bubbleEnd : Ends T
  disk : ∀ r b, IsNodeEnd (T.bubbleNode r b).2 (bubbleEnd r b)
  disjoint : Pairwise (fun e f => Disjoint (bubbleDisk T bubbleEnd e) (bubbleDisk T bubbleEnd f))
  away : ∀ e i, ∀ x ∈ mainEnd T N i, (T.main i, x) ∉ bubbleDisk T bubbleEnd e
  dim : ℕ
  U : Set (Fin dim → ℝ)
  open_U : IsOpen U
  zero_mem : 0 ∈ U
  complexFamily : FamilyJ T dim
  cylinderFamily : FamilyA T dim
  square : ∀ y ∈ U, ∀ c x v, complexFamily y c x (complexFamily y c x v) = -v
  smooth_complex : ∀ c, SmoothJ T complexFamily U c
  standard : ∀ c x v, complexFamily 0 c x v = Complex.I * v
  fixed_bubble : ∀ y ∈ U, ∀ e, ∀ q ∈ bubbleDisk T bubbleEnd e,
    complexFamily y q.1 q.2 = complexFamily 0 q.1 q.2
  circular : ∀ y ∈ U, ∀ r b, ∀ s : ℝ, 0 ≤ s →
    CircularFor (complexFamily y (T.bubbleNode r b).1)
      (Set.range fun t : AngleCircle => bubbleEnd r b (t, s))
  initial : cylinderFamily 0 = T.cylinder
  smooth_map : ∀ i c, T.pieceOf c = i →
    ContMDiffOn (𝓘(ℝ, Fin dim → ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Fin dim → ℝ) × RiemannSphere => (cylinderFamily q.1 i c q.2).coord)
      (U ×ˢ cylinderDomain T.main T.negEnd T.posEnd i c)
  holomorphic : ∀ y ∈ U, ∀ i c, T.pieceOf c = i →
    ∀ x ∈ cylinderDomain T.main T.negEnd T.posEnd i c,
      CR (complexFamily y c) (cylinderFamily y i c) x
  nodal : ∀ y ∈ U, ∀ r,
    let a := T.bubbleNode r 0
    let b := T.bubbleNode r 1
    cylinderFamily y (T.pieceOf a.1) a.1 a.2 = cylinderFamily y (T.pieceOf a.1) b.1 b.2
  fixed_main : ∀ y ∈ U, ∀ i, ∀ x ∈ mainEnd T N i,
    complexFamily y (T.main i) x = complexFamily 0 (T.main i) x ∧
    (x ≠ T.negEnd i → x ≠ T.posEnd i →
      cylinderFamily y i (T.main i) x = T.cylinder i (T.main i) x)
  labels : Labels T p
  parametrizes : Parameters T p complexFamily cylinderFamily labels U

namespace FloerCylinderDeformation
open FloerMorse GluingParams
variable {T : FloerCylinderTree k} {p : FloerMorsePath n k}
    (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)

/-- Only long necks are used. Zero parameters are always allowed. -/
def Small : Prop :=
  (∀ r, α.bubble r ≠ 0 → 0 < glueLength ‖α.bubble r‖) ∧
  (∀ i, 0 < α.main i → 2 * D.N < glueLength (α.main i))

/-- External marks and the branches of an unglued main node are added back to
the retained punctured source. -/
def Kept (q : T.Preimage) : Prop :=
  q.2 ∈ T.retainedDomain D.bubbleEnd D.N α q.1 ∨
    (∃ i, q = T.negPoint i ∧ ∀ h : Fin (k - 1), rightCopy h = i → α.main h = 0) ∨
    (∃ i, q = T.posPoint i ∧ ∀ h : Fin (k - 1), leftCopy h = i → α.main h = 0)

/-- Generating pairs on the normalization. At zero, only the original two
preimages of the corresponding node are identified. -/
def Identification (x z : T.Preimage) : Prop :=
  (∃ r, α.bubble r = 0 ∧ x = T.bubbleNode r 0 ∧ z = T.bubbleNode r 1) ∨
  (∃ i, α.main i = 0 ∧ x = T.posPoint (leftCopy i) ∧ z = T.negPoint (rightCopy i)) ∨
  (∃ r, ∃ q ∈ bubbleTruncated (α.bubble r),
    x = ((T.bubbleNode r 0).1, D.bubbleEnd r 0 q) ∧
    z = ((T.bubbleNode r 1).1, D.bubbleEnd r 1 (bubbleGlue (α.bubble r) q))) ∨
  (∃ i, x.1 = T.main (leftCopy i) ∧ z.1 = T.main (rightCopy i) ∧
    x.2 ∈ T.retainedDomain D.bubbleEnd D.N α x.1 ∧
    z.2 ∈ T.retainedDomain D.bubbleEnd D.N α z.1 ∧
    T.cylinder (leftCopy i) x.1 x.2 ∈ mainTruncated (α.main i) D.N ∧
    mainGlue (α.main i) (T.cylinder (leftCopy i) x.1 x.2) = T.cylinder (rightCopy i) z.1 z.2)

def sourceSetoid : Setoid {q // D.Kept α q} :=
  Relation.EqvGen.setoid (fun x z => D.Identification α x.val z.val)

abbrev GluedCurve := Quotient (D.sourceSetoid α)

/-- (C.1.4), as a condition on a proposed map in piece coordinates. Require
agreement on the *entire* retained part of each punctured main component. -/
def Compatible (y : Fin D.dim → ℝ) (B : T.Preimage → Cylinder) : Prop :=
  D.Small α ∧ y ∈ D.U ∧ IsVaryingGluedCylinderMap T D.bubbleEnd
    (D.cylinderFamily y) (D.complexFamily y) D.N α B ∧
    ∀ i, ∀ x ∈ T.retainedDomain D.bubbleEnd D.N α (T.main i),
      B (T.main i, x) = D.cylinderFamily y i (T.main i) x


/-- The fixed cylinder chart can be used at either cut. -/
theorem value_at_end {y : Fin D.dim → ℝ} (hy : y ∈ D.U) (i : Fin k)
    (x : RiemannSphere) (hx : x ∈ T.retainedDomain D.bubbleEnd D.N α (T.main i))
    (he : D.N ≤ |(T.cylinder i (T.main i) x).2|) :
    D.cylinderFamily y i (T.main i) x = T.cylinder i (T.main i) x := by
  have h := hx.1.2
  rw [T.main_piece i] at h
  simp only [cylinderDomain, if_true, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at h
  exact (D.fixed_main y hy i x (Or.inr (Or.inr he))).2 h.1 h.2

/-- On the punctured source the equivalence generators respect the map to the
glued target. This is conditional descent, independent of analytic existence. -/
theorem compatible_pair {y : Fin D.dim → ℝ} {B : T.Preimage → Cylinder}
    (h : D.Compatible α y B) (x z : T.Preimage)
    (hx : x.2 ∈ T.retainedDomain D.bubbleEnd D.N α x.1)
    (hz : z.2 ∈ T.retainedDomain D.bubbleEnd D.N α z.1)
    (hpair : D.Identification α x z) :
    α.axisClass (T.pieceOf x.1) (B x) = α.axisClass (T.pieceOf z.1) (B z) := by
  obtain ⟨_, hy, ⟨ho, _⟩, _⟩ := h
  rcases hpair with ⟨r, ha, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ |
    ⟨r, q, hq, rfl, rfl⟩ | ⟨i, h₁, h₂, _, _, hp, hg⟩
  · rw [T.bubbleNode_piece r, ho.unglued_bubble r ha]
  · have hbad := hx.1.2
    simp [FloerCylinderTree.posPoint, T.main_piece, cylinderDomain] at hbad
  · exact ho.bubble_eq_in_target T D.bubbleEnd (D.cylinderFamily y) D.N α B r q hq
  · obtain ⟨xc, u⟩ := x
    obtain ⟨zc, v⟩ := z
    dsimp only at h₁ h₂
    subst xc
    subst zc
    dsimp only at hx hz hp hg ⊢
    rw [T.main_piece, T.main_piece]
    have hu := D.value_at_end α hy (leftCopy i) u hx (hp.2.1.trans (le_abs_self _))
    have hv := D.value_at_end α hy (rightCopy i) v hz (by
      rw [← hg]
      have hh := (mainGlue_mem_right hp).2
      exact le_trans (by linarith only [hh]) (neg_le_abs _))
    apply ho.main_eq_in_target T D.bubbleEnd (D.cylinderFamily y) D.N α B i u v hx.1 hz.1
    · rwa [hu]
    · rwa [hu, hv]

end FloerCylinderDeformation
end ImplicitAtlas.Full.AN
