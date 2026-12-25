import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Basic

/-!
# Frames on refinements

Comparison of sections for refined partitions and uniqueness of the coarse piece map.
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace ImplicitAtlas.Full.DR

variable {R X : Type} [CommRing R] [TopologicalSpace X]
variable {F : HA.OnCompacts R X}

/-- A nonempty piece of a finer partition determines uniquely its coarse piece. -/
theorem _root_.ImplicitAtlas.Full.SA.Pieces.coarseOf_eq_of_subset {P Q : SA.Pieces X}
    (h : P ≤ Q) (v : ↥Q.parts) (E : ↥P.parts) (hv : (v : Set X) ⊆ E.val)
    (hne : (v : Set X).Nonempty) : SA.Pieces.coarseOf h v = E := by
  apply Subtype.ext
  set E' : ↥P.parts := SA.Pieces.coarseOf h v
  have hsub : (v : Set X) ⊆ E'.val := SA.Pieces.subset_coarseOf h v
  obtain ⟨x, hx⟩ := hne
  by_contra hne'
  exact Set.disjoint_left.mp (P.pairwiseDisjoint E'.2 E.2 hne') (hsub hx) (hv hx)

namespace Frame

/-- Change of restricted frames with possibly different restricted domains. -/
theorem change_restrict' {S T S' T' : Set X} (a : Frame F S) (b : Frame F T)
    (hS : S' ⊆ S) (hT : T' ⊆ T) (x : X) (hxS : x ∈ S') (hxT : x ∈ T') :
    ((a.restrict hS).change (b.restrict hT) x hxS hxT) =
      a.change b x (hS hxS) (hT hxT) := by
  unfold Frame.change
  rw [fiber_restrict, fiber_restrict]

end Frame

namespace Frames

theorem mem_sections_iff {P : SA.Pieces X} (a : Frames F P) (K : KSet X) (z : F.obj K) :
    z ∈ a.sections K ↔
      ∀ (v : ↥P.parts) (x y : X) (hx : x ∈ K.1) (hy : y ∈ K.1)
        (u : x ∈ closure v.val) (w : y ∈ closure v.val),
        (a v).fiber x u (sectionValue F K x hx z) =
          (a v).fiber y w (sectionValue F K y hy z) := Iff.rfl

theorem mem_sections_refine_iff {P D : SA.Pieces X} (a : Frames F P) (h : P ≤ D)
    (K : KSet X) (z : F.obj K) :
    z ∈ (a.refine h).sections K ↔
      ∀ (v : ↥D.parts) (x y : X) (hx : x ∈ K.1) (hy : y ∈ K.1)
        (u : x ∈ closure v.val) (w : y ∈ closure v.val),
        (a (SA.Pieces.coarseOf h v)).fiber x (closure_mono (SA.Pieces.subset_coarseOf h v) u)
            (sectionValue F K x hx z) =
          (a (SA.Pieces.coarseOf h v)).fiber y (closure_mono (SA.Pieces.subset_coarseOf h v) w)
            (sectionValue F K y hy z) := by
  rw [mem_sections_iff]
  constructor
  · intro hz v x y hx hy u w
    have h := hz v x y hx hy u w
    simpa [Frames.refine, Frame.fiber_restrict] using h
  · intro hz v x y hx hy u w
    have h := hz v x y hx hy u w
    simpa [Frames.refine, Frame.fiber_restrict] using h

/-- If the change of frame between two refined frames is constant on each piece closure, then
the two subpresheaves of sections coincide on every compact set. -/
theorem sections_eq_of_change_const {P Q D : SA.Pieces X} (a : Frames F P) (b : Frames F Q)
    (h : P ≤ D) (k : Q ≤ D)
    (hconst : ∀ (v : ↥D.parts) (x y : X) (hx : x ∈ closure v.val)
      (hy : y ∈ closure v.val),
      ((a.refine h) v).change ((b.refine k) v) x hx hx =
        ((a.refine h) v).change ((b.refine k) v) y hy hy) :
    ∀ K : KSet X, (a.refine h).sections K = (b.refine k).sections K := by
  intro K
  apply Submodule.ext
  intro z
  rw [mem_sections_iff, mem_sections_iff]
  constructor
  · intro hz v x y hx hy ux wy
    have h := Frame.fibers_eq_iff_of_change_eq_point ((a.refine h) v) ((b.refine k) v) K
      x y hx hy ux wy ux wy (hconst v x y ux wy) z
    exact h.mp (hz v x y hx hy ux wy)
  · intro hz v x y hx hy ux wy
    have h := Frame.fibers_eq_iff_of_change_eq_point ((a.refine h) v) ((b.refine k) v) K
      x y hx hy ux wy ux wy (hconst v x y ux wy) z
    exact h.mpr (hz v x y hx hy ux wy)

end Frames



theorem nonempty_of_mem_closure {X : Type} [TopologicalSpace X] {s : Set X} {x : X}
    (h : x ∈ closure s) : s.Nonempty := by
  by_contra hs
  have hsub : s ⊆ (∅ : Set X) := fun y hy => absurd ⟨y, hy⟩ hs
  exact (closure_minimal hsub isClosed_empty) h

namespace Frame

theorem fiber_proof_irrel (a : Frame F S) (x : X) (h1 h2 : x ∈ S) :
    a.fiber x h1 = a.fiber x h2 := by
  unfold Frame.fiber
  congr 1

theorem change_proof_irrel (a : Frame F S) (b : Frame F T) (x : X)
    (h1 h2 : x ∈ S) (k1 k2 : x ∈ T) :
    a.change b x h1 k1 = a.change b x h2 k2 := by
  unfold Frame.change
  rw [fiber_proof_irrel a x h1 h2, fiber_proof_irrel b x k1 k2]

theorem restrict_proof_irrel (c : Frame F S) {h1 h2 : T ⊆ S} :
    c.restrict h1 = c.restrict h2 := by
  exact congrArg c.restrict (Subsingleton.elim h1 h2)

theorem restrict_restrict_eq (c : Frame F S) (hT : T ⊆ S) (hU : U ⊆ T) :
    (c.restrict hT).restrict hU = c.restrict (hU.trans hT) := by
  unfold Frame.restrict
  congr 1

end Frame

namespace Frames

theorem refine_apply_eq_restrict_of_coarse {P D : SA.Pieces X} (a : Frames F P)
    (h : P ≤ D) (v : ↥D.parts) (E : ↥P.parts)
    (hE : SA.Pieces.coarseOf h v = E)
    (hsub : closure v.val ⊆ closure E.val) :
    (a.refine h) v = (a E).restrict hsub := by
  subst E
  simp only [Frames.refine]

end Frames

end ImplicitAtlas.Full.DR
end
