import ImplicitAtlas.Specs.Full.AN.Floer.MarkedSphereModuli
import ImplicitAtlas.Specs.Full.AN.Floer.MorseDeformation

/-! Pardon, Appendix C.1.3, pp. 166–167, (C.1.2)–(C.1.4).
Local coordinates on the normalization, before taking the source quotient.
No existence or uniqueness of a glued map is asserted. -/

open scoped Manifold
noncomputable section
namespace ImplicitAtlas.Full.AN

/-- Ambient parameter space. The small neighbourhood in footnote 52 and the
stratum prescribing which breaks persist are imposed when using the parameters. -/
structure GluingParams (d k : ℕ) where
  bubble : Fin d → ℂ
  main : Fin (k - 1) → ℝ
  main_nonneg : ∀ i, 0 ≤ main i

namespace GluingParams

/-- The two circular coordinates on opposite sides of a bubble neck. -/
def bubbleGlue (a : ℂ) (p : Cylinder) : Cylinder :=
  ((Complex.arg a : AngleCircle) - p.1, FloerMorse.glueLength ‖a‖ - p.2)

/-- Change coordinates from the left copy to the right copy. -/
def mainGlue (a : ℝ) (p : Cylinder) : Cylinder :=
  (p.1, p.2 - FloerMorse.glueLength a)

def bubbleTruncated (a : ℂ) : Set Cylinder :=
  {p | a ≠ 0 ∧ p.2 ∈ Set.Icc 0 (FloerMorse.glueLength ‖a‖)}

def mainTruncated (a N : ℝ) : Set Cylinder :=
  {p | 0 < a ∧ p.2 ∈ Set.Icc N (FloerMorse.glueLength a - N)}

@[simp] theorem bubbleTruncated_zero : bubbleTruncated 0 = ∅ := by
  ext p
  simp [bubbleTruncated]

@[simp] theorem mainTruncated_zero (N : ℝ) : mainTruncated 0 N = ∅ := by
  ext p
  simp [mainTruncated]

theorem bubbleGlue_involutive (a : ℂ) : Function.Involutive (bubbleGlue a) := by
  intro p
  simp [bubbleGlue]

theorem bubbleGlue_mem_bubbleTruncated {a : ℂ} {p : Cylinder}
    (hp : p ∈ bubbleTruncated a) : bubbleGlue a p ∈ bubbleTruncated a := by
  obtain ⟨ha, h₀, h₁⟩ := hp
  exact ⟨ha, sub_nonneg.mpr h₁, sub_le_self _ h₀⟩

theorem mainGlue_mem_right {a N : ℝ} {p : Cylinder} (hp : p ∈ mainTruncated a N) :
    (mainGlue a p).2 ∈ Set.Icc (-FloerMorse.glueLength a + N) (-N) := by
  obtain ⟨_, h₀, h₁⟩ := hp
  change -FloerMorse.glueLength a + N ≤ p.2 - FloerMorse.glueLength a ∧
    p.2 - FloerMorse.glueLength a ≤ -N
  constructor <;> linarith

variable {d k : ℕ} (α : GluingParams d k)

/-- The target overlap in (C.1.4) is the whole [0,6S], unlike the source neck. -/
def axisRel (u v : Fin k × Cylinder) : Prop :=
  ∃ i : Fin (k - 1), 0 < α.main i ∧ u.1 = FloerMorse.leftCopy i ∧
    v.1 = FloerMorse.rightCopy i ∧ u.2.2 ∈ Set.Icc 0 (FloerMorse.glueLength (α.main i)) ∧
    mainGlue (α.main i) u.2 = v.2

/-- Common target coordinates. Only representatives on the retained axes are used. -/
def axisClass (i : Fin k) (p : Cylinder) : Quotient (Relation.EqvGen.setoid α.axisRel) :=
  Quotient.mk _ (i, p)

end GluingParams

namespace FloerCylinderTree

variable {k : ℕ} (T : FloerCylinderTree k)

def bubbleEndsOn (c : T.Branch) : Set (Fin T.nBubble × Fin 2) :=
  {e | (T.bubbleNode e.1 e.2).1 = c}

variable (E : Fin T.nBubble → Fin 2 → Cylinder → RiemannSphere)

/-- The discarded tail including its limiting point. At zero the node survives. -/
def removedBubbleEnd (α : GluingParams T.nBubble k) (n : Fin T.nBubble)
    (b : Fin 2) : Set RiemannSphere :=
  {x | α.bubble n ≠ 0 ∧ (x = (T.bubbleNode n b).2 ∨
    ∃ p : Cylinder, 0 ≤ p.2 ∧ FloerMorse.glueLength ‖α.bubble n‖ < p.2 ∧ E n b p = x)}

theorem removedBubbleEnd_zero (α : GluingParams T.nBubble k) (n : Fin T.nBubble)
    (b : Fin 2) (hz : α.bubble n = 0) : T.removedBubbleEnd E α n b = ∅ := by
  ext x
  simp [removedBubbleEnd, hz]

def awayFromRemovedEnds (α : GluingParams T.nBubble k) (c : T.Branch) :
    Set RiemannSphere :=
  {x | ∀ e ∈ T.bubbleEndsOn c, x ∉ T.removedBubbleEnd E α e.1 e.2}

/-- The main ends use the fixed cylinder since (C.1.3) is constant there.
The N-dependent cuts are recorded separately in retainedDomain. -/
def gluedDomain (α : GluingParams T.nBubble k) (c : T.Branch) : Set RiemannSphere :=
  T.awayFromRemovedEnds E α c ∩ cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf c) c

/-- The compact central strip where (C.1.3) fixes the new map. -/
def truncatedMain (A : Fin k → T.Branch → RiemannSphere → Cylinder) (N : ℝ)
    (α : GluingParams T.nBubble k) (i : Fin k) : Set RiemannSphere :=
  {x | x ∈ T.gluedDomain E α (T.main i) ∧ (A i (T.main i) x).2 ∈ Set.Icc (-N) N}

/-- On a main branch also remove the portions beyond the two cutoffs.
Bubble branches have no main ends. -/
def retainedDomain (N : ℝ) (α : GluingParams T.nBubble k) (c : T.Branch) :
    Set RiemannSphere :=
  {x | x ∈ T.gluedDomain E α c ∧ ∀ i : Fin (k - 1), 0 < α.main i →
    (c = T.main (FloerMorse.leftCopy i) →
      (T.cylinder (FloerMorse.leftCopy i) c x).2 ≤ FloerMorse.glueLength (α.main i) - N) ∧
    (c = T.main (FloerMorse.rightCopy i) →
      -FloerMorse.glueLength (α.main i) + N ≤ (T.cylinder (FloerMorse.rightCopy i) c x).2)}

end FloerCylinderTree

open GluingParams FloerMorse
variable {k : ℕ} (T : FloerCylinderTree k)
  (E : Fin T.nBubble → Fin 2 → Cylinder → RiemannSphere)
  (A : Fin k → T.Branch → RiemannSphere → Cylinder)
  (j : T.Branch → RiemannSphere → ℂ →L[ℝ] ℂ)
  (N : ℝ) (α : GluingParams T.nBubble k) (B : T.Preimage → Cylinder)

/-- Pointwise compatibility independent of differentiability. B on each piece is expressed
in that piece's target cylinder. Equality across a main neck is therefore tested
after translating into the right coordinate. The two representatives are equal
in the glued target, as proved below. -/
structure GluedCylinderOverlap : Prop where
  main_agree : ∀ i, ∀ x ∈ T.truncatedMain E A N α i, B (T.main i, x) = A i (T.main i) x
  glue_bubble : ∀ n, ∀ p ∈ bubbleTruncated (α.bubble n),
    B ((T.bubbleNode n 0).1, E n 0 p) =
      B ((T.bubbleNode n 1).1, E n 1 (bubbleGlue (α.bubble n) p))
  unglued_bubble : ∀ n, α.bubble n = 0 → B (T.bubbleNode n 0) = B (T.bubbleNode n 1)
  glue_main : ∀ i : Fin (k - 1), ∀ x ∈ T.gluedDomain E α (T.main (leftCopy i)),
    ∀ y ∈ T.gluedDomain E α (T.main (rightCopy i)),
    A (leftCopy i) (T.main (leftCopy i)) x ∈ mainTruncated (α.main i) N →
    mainGlue (α.main i) (A (leftCopy i) (T.main (leftCopy i)) x) =
      A (rightCopy i) (T.main (rightCopy i)) y →
    (B (T.main (leftCopy i), x)).2 ∈ Set.Icc 0 (glueLength (α.main i)) ∧
    mainGlue (α.main i) (B (T.main (leftCopy i), x)) = B (T.main (rightCopy i), y)
  into_axis : ∀ c, ∀ x ∈ T.retainedDomain E N α c,
    (B (c,x)).2 ∈ gluedAxis α.main (T.pieceOf c)

/-- Compatibility in fixed complex charts as requested in the specification.
For a varying source in fixed smooth charts see IsVaryingGluedCylinderMap. -/
structure IsGluedCylinderMap (T : FloerCylinderTree k)
    (E : Fin T.nBubble → Fin 2 → Cylinder → RiemannSphere)
    (A : Fin k → T.Branch → RiemannSphere → Cylinder)
    (j : T.Branch → RiemannSphere → ℂ →L[ℝ] ℂ)
    (N : ℝ) (α : GluingParams T.nBubble k) (B : T.Preimage → Cylinder)
    : Prop where
  toGluedCylinderOverlap : GluedCylinderOverlap T E A N α B
  holomorphic : ∀ c, ∀ x ∈ T.gluedDomain E α c,
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => (B (c,y)).coord) x ∧
    ∀ v, cderiv (fun y => (B (c,y)).coord) x (j c x v) =
      Complex.I * cderiv (fun y => (B (c,y)).coord) x v

/-- The values on paired points are equal as points of the target of (C.1.4). -/
theorem GluedCylinderOverlap.main_eq_in_target
    (h : GluedCylinderOverlap T E A N α B)
    (i : Fin (k - 1)) (x y : RiemannSphere)
    (hx : x ∈ T.gluedDomain E α (T.main (leftCopy i)))
    (hy : y ∈ T.gluedDomain E α (T.main (rightCopy i)))
    (hp : A (leftCopy i) (T.main (leftCopy i)) x ∈ mainTruncated (α.main i) N)
    (he : mainGlue (α.main i) (A (leftCopy i) (T.main (leftCopy i)) x) =
      A (rightCopy i) (T.main (rightCopy i)) y) :
    α.axisClass (leftCopy i) (B (T.main (leftCopy i), x)) =
      α.axisClass (rightCopy i) (B (T.main (rightCopy i), y)) := by
  obtain ⟨hr, hg⟩ := h.glue_main i x hx y hy hp he
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ ⟨i, hp.1, rfl, rfl, hr, hg⟩

/-- The target class is independent of the choice of side of a bubble neck. -/
theorem GluedCylinderOverlap.bubble_eq_in_target
    (h : GluedCylinderOverlap T E A N α B)
    (n : Fin T.nBubble) (p : Cylinder) (hp : p ∈ bubbleTruncated (α.bubble n)) :
    α.axisClass (T.pieceOf (T.bubbleNode n 0).1) (B ((T.bubbleNode n 0).1, E n 0 p)) =
      α.axisClass (T.pieceOf (T.bubbleNode n 1).1)
        (B ((T.bubbleNode n 1).1, E n 1 (bubbleGlue (α.bubble n) p))) := by
  rw [T.bubbleNode_piece n, h.glue_bubble n p hp]

/-- The fixed-chart condition forces the standard source structure wherever
the coordinate differential is injective. This distinguishes it from the
varying-source condition used before choosing holomorphic coordinates. -/
theorem IsGluedCylinderMap.standard_of_injective
    (h : IsGluedCylinderMap T E A j N α B)
    (c : T.Branch) (x : RiemannSphere) (hx : x ∈ T.gluedDomain E α c)
    (hinj : Function.Injective (cderiv (fun y => (B (c,y)).coord) x)) (v : ℂ) :
    j c x v = Complex.I * v := by
  apply hinj
  rw [(h.holomorphic c x hx).2 v]
  exact (map_smul (cderiv (fun y => (B (c,y)).coord) x) Complex.I v).symm

/-- Intrinsic Cauchy–Riemann condition in fixed smooth coordinates, when the
source structure varies. It only concerns points that survive the cuts. -/
def VaryingCylinderHolomorphic : Prop :=
  ∀ c, ∀ x ∈ T.retainedDomain E N α c,
    let f : RiemannSphere → ℂ := fun y => (B (c,y)).coord
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x ∧ ∀ v, D (j c x v) = Complex.I * D v

/-- Coordinate overlaps and intrinsic holomorphicity for (C.1.4). -/
def IsVaryingGluedCylinderMap : Prop :=
  GluedCylinderOverlap T E A N α B ∧ VaryingCylinderHolomorphic T E j N α B

namespace IsGluedCylinderMap
variable {T E A j N α B} (h : IsGluedCylinderMap T E A j N α B)

/-- Public projections for the shared overlap laws. -/
abbrev main_agree := h.toGluedCylinderOverlap.main_agree
abbrev glue_bubble := h.toGluedCylinderOverlap.glue_bubble
abbrev glue_main := h.toGluedCylinderOverlap.glue_main

end IsGluedCylinderMap
end ImplicitAtlas.Full.AN
