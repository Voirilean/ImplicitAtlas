import ImplicitAtlas.Specs.SectionThickening

/-!
# Regularity of the thickened section equation

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, arXiv:1309.2370, Definition 5.3.1, equations (5.3.1)–(5.3.2)
(p. 44), together with the transversality and covering conditions of Definition 3.1.1 (x)
(p. 32), in the boundaryless model with trivial covering groups.

For a finite index set `I`, the thickened equation (5.3.1) is the map
`(y, e) ↦ s y + ∑ a ∈ I, L a y (e a)` of `thickEq` (card D02).  Its zero set is `thickSpace`.

## What is defined

* `thickVertical s D I p`: the total Fréchet derivative, at `p = (x, e)`, of the whole thickened
  equation in the base chart centred at `x` and the trivialization of `E` at `x`, as a continuous
  linear map `ℝⁿ × Obs k I → ℝʳ`.  The coordinates are exactly those of `VFC.vertical`: only
  the base direction is chart dependent, the obstruction parameters `e` are linear coordinates.
  The derivative is taken jointly in the base point and in `e`: since `L a y` depends on `y`,
  the base-direction part is the derivative of `y ↦ s y + ∑ a, L a y (e a)` and *not* merely
  that of `s`.  It is meaningful only on zeros of the thickened equation.
* `thickRegular s D I`: the subset of `thickSpace s D I` where `thickVertical` is onto; this is
  the regular locus of the thickening (the surjectivity of (5.3.2)).
* `regularCover s D`: Def. 3.1.1 (x) for the thickening: every zero `x` of `s` lies, at the
  zero obstruction parameter, in the regular locus of `thickSpace s D I` for *some* finite
  `I` (with the point `(x, 0)` required to belong to `thickSpace s D I`; it does automatically, see
  `mem_thickSpace_zero`).

No claim is made that all points of any thickening are regular, nor that `n ≥ r`: the zero set
of `s` may be empty (then `regularCover` holds vacuously, `regularCover_of_zeros_eq_empty`).
Existence of such covers for compact `VFC.zeros s` is a later task and requires finiteness of `I`
and a compactness argument; it is not part of the definition.  A virtual dimension is not
stored here: it is `n + ∑ a ∈ I, k a - r` and will be recorded when atlases are built.

Proved here: unfolding lemmas, vacuity for empty zero set, and a non-vacuity check
`regularCover_linSec` (a surjective linear section of the trivial bundle, with the empty family of
obstruction spaces, has a regular cover).
-/

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ}

variable (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- The joint derivative of the thickened equation (5.3.1) at `p = (x, e)`, in the chart of `B`
centred at `x` and the local trivialization of `E` at `x`.  The base-point dependence of the
maps `L a` is kept.  It is only meaningful at zeros of the equation. -/
def thickVertical (I : Finset ι) (p : B × Obs k I) : VFC.Rn n × Obs k I →L[ℝ] VFC.Rn r :=
  fderiv ℝ (fun u : VFC.Rn n × Obs k I =>
    let y := (chartAt (VFC.Rn n) p.1).symm u.1
    (trivializationAt (VFC.Rn r) E p.1
      (TotalSpace.mk' (VFC.Rn r) y (thickEq s D I y u.2))).2)
    (chartAt (VFC.Rn n) p.1 p.1, p.2)

/-- The regular locus of the thickening: zeros of (5.3.1) at which the joint derivative is onto,
Pardon (5.3.2). -/
def thickRegular (I : Finset ι) : Set ↥(thickSpace s D I) :=
  {p | Function.Surjective (thickVertical s D I p.val)}

/-- The covering condition (x) of Def. 3.1.1 for the thickenings of `s`: each zero of `s` is, at
the zero obstruction parameter, a regular point of the thickening for some finite `I`.  The
zero set is not assumed nonempty or compact. -/
def regularCover : Prop :=
  ∀ x ∈ VFC.zeros s, ∃ (I : Finset ι) (h : (x, (0 : Obs k I)) ∈ thickSpace s D I),
    (⟨(x, 0), h⟩ : ↥(thickSpace s D I)) ∈ thickRegular s D I

theorem mem_thickRegular (I : Finset ι) (p : ↥(thickSpace s D I)) :
    p ∈ thickRegular s D I ↔ Function.Surjective (thickVertical s D I p.val) :=
  Iff.rfl

/-- A zero of `s` with zero obstruction parameter lies in the thickening exactly when it
lies in all the opens `D.V a`, `a ∈ I`. -/
theorem mem_thickSpace_zero (I : Finset ι) (x : B) (hx : x ∈ VFC.zeros s) :
    (x, (0 : Obs k I)) ∈ thickSpace s D I ↔ ∀ a ∈ I, x ∈ D.V a := by
  simp [thickSpace, thickEq, VFC.zeros] at hx ⊢
  simp [hx]

/-- The covering condition holds vacuously for a section without zeros. -/
theorem regularCover_of_zeros_eq_empty (h : VFC.zeros s = ∅) : regularCover s D := by
  intro x hx
  rw [h] at hx
  exact absurd hx (Set.not_mem_empty x)

section Sanity

/-- Thickening of the trivial bundle with the empty family of obstruction spaces. -/
def emptyThickening (n r : ℕ) :
    ImplicitAtlas.Thickening n r (Bundle.Trivial (VFC.Rn n) (VFC.Rn r)) (fun _ : Empty => 0) where
  V := fun e => nomatch e
  isOpen_V := fun e => nomatch e
  L := fun e => nomatch e
  smooth := fun e => nomatch e

/-- Sanity check (non-vacuity): a surjective linear section of the trivial bundle over `ℝⁿ`
has a regular cover by the thickening with no obstruction spaces (`I = ∅`).  Here the thickened
equation is `(y, e) ↦ L y` and its joint derivative is `L ∘ fst`, which is onto. -/
theorem regularCover_linSec (n r : ℕ) (L : VFC.Rn n →L[ℝ] VFC.Rn r) (hL : Function.Surjective L) :
    ImplicitAtlas.regularCover (VFC.linSec n r L) (emptyThickening n r) := by
  intro x hx
  have hmem : (x, (0 : ImplicitAtlas.Obs (fun _ : Empty => 0) ∅)) ∈
      ImplicitAtlas.thickSpace (VFC.linSec n r L) (emptyThickening n r) ∅ :=
    (ImplicitAtlas.thick_empty _ _ x).2 hx
  refine ⟨∅, hmem, ?_⟩
  show Function.Surjective
    (ImplicitAtlas.thickVertical (VFC.linSec n r L) (emptyThickening n r) ∅ (x, 0))
  have hD : ImplicitAtlas.thickVertical (VFC.linSec n r L) (emptyThickening n r) ∅ (x, 0) =
      L.comp (ContinuousLinearMap.fst ℝ (VFC.Rn n) (ImplicitAtlas.Obs (fun _ : Empty => 0) ∅)) := by
    unfold ImplicitAtlas.thickVertical
    refine Eq.trans ?_ (ContinuousLinearMap.fderiv (L.comp (ContinuousLinearMap.fst ℝ (VFC.Rn n)
      (ImplicitAtlas.Obs (fun _ : Empty => 0) ∅)))
      (x := (chartAt (VFC.Rn n) x x, (0 : ImplicitAtlas.Obs (fun _ : Empty => 0) ∅))))
    congr 1
    funext u
    simp [ImplicitAtlas.thickEq]
    rfl
  rw [hD]
  exact hL.comp (fun v => ⟨(v, 0), rfl⟩)

end Sanity

end ImplicitAtlas
end
