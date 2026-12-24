import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.PrismOnePoint

/-! Pardon A.4.1: the prism homotopy operator between two arbitrary refinement maps of a cover
with linearly ordered index set.  Indices are replaced one at a time, in increasing order; the
operator collects, at position `k` of a tuple `s`, the one-point prism of the step replacing
`s k`.  The result preserves alternating cochains. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismAlternating

open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- The refinement map in which all indices below `β` have already been switched from `f`
to `g`. -/
def stepF {V W : OpenCechCover X} [LinearOrder W.ι] (f g : CoverRefinement V W) (β : W.ι) :
    CoverRefinement V W where
  toFun β' := if f.toFun β' ≠ g.toFun β' ∧ β' < β then g.toFun β' else f.toFun β'
  le β' := by
    dsimp only
    split_ifs
    · exact g.le β'
    · exact f.le β'

/-- The refinement map obtained from `stepF f g β` by switching the index `β` to `g`. -/
def stepG {V W : OpenCechCover X} [LinearOrder W.ι] (f g : CoverRefinement V W) (β : W.ι) :
    CoverRefinement V W where
  toFun β' := if β' = β then g.toFun β' else (stepF f g β).toFun β'
  le β' := by
    dsimp only
    split_ifs
    · exact g.le β'
    · exact (stepF f g β).le β'

theorem stepG_toFun_off {V W : OpenCechCover X} [LinearOrder W.ι] (f g : CoverRefinement V W)
    (β β' : W.ι) (h : β' ≠ β) : (stepG f g β).toFun β' = (stepF f g β).toFun β' :=
  if_neg h

theorem stepG_toFun_self {V W : OpenCechCover X} [LinearOrder W.ι] (f g : CoverRefinement V W)
    (β : W.ι) : (stepG f g β).toFun β = g.toFun β :=
  if_pos rfl

theorem stepF_mem {V W : OpenCechCover X} [LinearOrder W.ι] (f g : CoverRefinement V W)
    (β β' : W.ι) :
    (stepF f g β).toFun β' = f.toFun β' ∨ (stepF f g β).toFun β' = g.toFun β' := by
  show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The prism homotopy operator between `f` and `g`. -/
noncomputable def prismGeneral (F : OpenModule R X) {V W : OpenCechCover X} [LinearOrder W.ι]
    (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V (p + 1)) : CechCochains F W p :=
  fun s => ∑ k : Fin (p + 1), if f.toFun (s k) ≠ g.toFun (s k)
    then prismOnePoint F (stepF f g (s k)) (stepG f g (s k)) (s k) p z s else 0

theorem prismGeneral_apply (F : OpenModule R X) {V W : OpenCechCover X} [LinearOrder W.ι]
    (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V (p + 1)) (s : Fin (p + 1) → W.ι) :
    prismGeneral F f g p z s = ∑ k : Fin (p + 1), if f.toFun (s k) ≠ g.toFun (s k)
      then prismOnePoint F (stepF f g (s k)) (stepG f g (s k)) (s k) p z s else 0 :=
  rfl

/-- The prism operator preserves alternating cochains. -/
theorem prismGeneral_alt (F : OpenModule R X) {V W : OpenCechCover X} [LinearOrder W.ι]
    (f g : CoverRefinement V W) (p : ℕ) (z : CechCochains F V (p + 1))
    (hz : z ∈ cechAlt F V (p + 1)) : prismGeneral F f g p z ∈ cechAlt F W p := by
  have h : ∀ b : W.ι,
      prismOnePoint F (stepF f g b) (stepG f g b) b p z ∈ cechAlt F W p := fun b =>
    (onePoint_prism F (stepF f g b) (stepG f g b) b
      (fun β hβ => (stepG_toFun_off f g b β hβ).symm) p z hz).1
  refine ⟨fun s hs => ?_, fun σ s => ?_⟩
  · refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs
    · exact (h (s k)).1 s hs
    · rfl
  · simp only [prismGeneral, map_sum, Finset.smul_sum]
    rw [← Equiv.sum_comp σ (fun k => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
      if f.toFun (s k) ≠ g.toFun (s k)
        then prismOnePoint F (stepF f g (s k)) (stepG f g (s k)) (s k) p z s else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : f.toFun (s (σ j)) ≠ g.toFun (s (σ j))
    · rw [if_pos (show f.toFun ((s ∘ σ) j) ≠ g.toFun ((s ∘ σ) j) from hj), if_pos hj]
      exact (h (s (σ j))).2 σ s
    · rw [if_neg (show ¬ f.toFun ((s ∘ σ) j) ≠ g.toFun ((s ∘ σ) j) from hj), if_neg hj,
        map_zero, smul_zero]

end ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismAlternating
