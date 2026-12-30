import ImplicitAtlas.Impl.Full.EQ.FlowLocalization.DiagonalRegular
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Basic
import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Push

/-!
# Diagonal regularity forces an even grading

Pardon, *Implicit atlases and integral virtual fundamental classes*, arXiv:1309.2370v6,
Definition 7.5.3 (v), Proposition 7.5.5 and §8.7.

If some `g : H` has odd degree, a coherent equivariant orientation vanishes on every inner face
(`AugmentedCoherence.odd_omega`).  The diagonal triple over a degenerate edge is an inner face of
the diagonal triple over the degenerate 2-simplex, while diagonal regularity makes its orientation
nonzero.  Hence `DegenerateDiagonalRegular` implies that either every degree is even or there are no
generators at all.  In the second case there are no flow triples over any pullback.
-/

noncomputable section

open CategoryTheory
open scoped Classical

set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.EQ.MFDiagonalParity

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA

variable {H : Type} [Group H] {X : SimpBase.{0}} {G : Generators.{0, 0} X.toSemiBase}
  (E : EquivariantFlowCategoryDiagram X.toSemiBase G H) (A : EquivariantCornerAtlas E)
  (ω : CornerAtlas.EquivariantCoherentOrientation E A)

/-- Transporting a generator along an equality of vertices does not change its total generator. -/
theorem total_cast {z w : X.cell 0} (e : z = w) (p : G.gen z) :
    (⟨w, cast (congrArg G.gen e) p⟩ : (v : X.cell 0) × G.gen v) = ⟨z, p⟩ := by
  subst e
  rfl

/-- With an element of odd degree in `H`, diagonal regularity leaves no generator. -/
theorem isEmpty_gen_of_odd (h : DegenerateDiagonalRegular E A ω)
    (hodd : ∃ g : H, Odd (E.gen.gr g)) (v : X.cell 0) : IsEmpty (G.gen v) := by
  refine ⟨fun p => ?_⟩
  have hs : E.X.Supp (diagTriple v p) := by
    refine FModule.Supp.nonzero _ (fun ⟨hi⟩ => ?_)
    obtain ⟨y⟩ := (h.2 v p).1
    exact ((hi.to (TopCat.of PEmpty.{1})) y).elim
  let T : FlowTriple G := ⟨2, degenerateSimplex X v 2,
    cast (congrArg G.gen (degenerateSimplex_vertex X v 2).symm) p,
    cast (congrArg G.gen (degenerateSimplex_lastVertex X v 2).symm) p, Or.inl Nat.two_pos⟩
  let k : Fin (T.n + 1) := ⟨1, show 1 < 2 + 1 by omega⟩
  have h0 : 0 < k.val := Nat.one_pos
  have hn : k.val < T.n := show 1 < 2 by omega
  have e : T.omit k h0 hn = diagTriple v p := by
    apply FlowTriple.ext_total
    · exact congrArg (fun s => (⟨1, s⟩ : Σ n, X.toSemiBase.cell n))
        (FA.DiagonalUnit.face_const (X := X) v (m := 1) (n := 2)
          (omitPos k h0 hn).emb (omitPos k h0 hn).strict)
    · exact (FlowTriple.omit_p_total T k h0 hn).trans
        ((total_cast (degenerateSimplex_vertex X v 2).symm p).trans
          (total_cast (degenerateSimplex_vertex X v 1).symm p).symm)
    · exact (FlowTriple.omit_q_total T k h0 hn).trans
        ((total_cast (degenerateSimplex_lastVertex X v 2).symm p).trans
          (total_cast (degenerateSimplex_lastVertex X v 1).symm p).symm)
  have hT : E.X.Supp T := FModule.Supp.face T k h0 hn (by rw [e]; exact hs)
  have vanish : ∀ t : FlowTriple G, T.omit k h0 hn = t → ∀ (ht : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t ht)),
      ω.ω t ht x = 0 := by
    intro t et
    subst et
    exact (AugmentedCoherence.odd_omega E A ω hodd).2 T hT k h0 hn
  obtain ⟨y⟩ := (h.2 v p).1
  have x : CornerSpace E.toFlowCategoryDiagram (diagTriple v p)
      (FModule.Strata.top E.X (diagTriple v p) hs) :=
    ⟨y, FModule.Strata.le_top E.X (diagTriple v p) hs _⟩
  exact FlowLocalization.omega_ne_zero_of_diagonalRegular h v p hs x
    (vanish _ e hs x)

/-- Diagonal regularity forces all degrees to be even unless there are no generators. -/
theorem even_or_isEmpty (h : DegenerateDiagonalRegular E A ω) :
    (∀ g : H, Even (E.gen.gr g)) ∨ (∀ v, IsEmpty (G.gen v)) := by
  by_cases he : ∀ g : H, Even (E.gen.gr g)
  · exact Or.inl he
  · obtain ⟨g, hg⟩ := not_forall.1 he
    exact Or.inr (isEmpty_gen_of_odd E A ω h ⟨g, Int.not_even_iff_odd.1 hg⟩)

/-- **Diagonal parity**: the absolute statement and its consequence for the chains of an arbitrary
system over a pullback to a standard simplex. -/
theorem proved :
  (∀ {H : Type} [Group H]
      {X : SimpBase.{0}} {G : Generators.{0,0} X.toSemiBase}
      (E : EquivariantFlowCategoryDiagram X.toSemiBase G H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A),
    DegenerateDiagonalRegular E A ω →
      (∀ g : H, Even (E.gen.gr g)) ∨ (∀ v, IsEmpty (G.gen v))) ∧
  (∀ {H : Type} [Group H] {R : Type} [CommRing R]
      {X : SimpBase.{0}} {G : Generators.{0,0} X.toSemiBase}
      (E : EquivariantFlowCategoryDiagram X.toSemiBase G H)
      (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
      {n : ℕ} (f : SemiMap (SemiBase.stdSimplex n) X.toSemiBase)
      {W : FModule (SuperComplex R) (Generators.pullback f.toHom G)}
      (c : Resolution.ChainSystemData W FreeResolution.cochainDegree),
    DegenerateDiagonalRegular E A ω →
      (
      (∀ g : H, Even ((ResolutionPullback.diagram E f.toHom).gen.gr g)) ∨
        ((∀ (T U V : FlowTriple (Generators.pullback f.toHom G)), ProdDatum T U V →
            c.chain U = 0 ∨ c.chain V = 0) ∧
          (∀ (T X : FlowTriple (Generators.pullback f.toHom G)), FaceDatum T X →
            c.chain X = 0)))) := by
  refine ⟨fun E A ω h => even_or_isEmpty E A ω h, ?_⟩
  intro H _ R _ X G E A ω n f W c h
  rcases even_or_isEmpty E A ω h with he | he
  · exact Or.inl he
  · refine Or.inr ⟨fun _ U _ _ => ?_, fun _ U _ => ?_⟩
    · exact (he _).elim U.p
    · exact (he _).elim U.p

end ImplicitAtlas.Full.EQ.MFDiagonalParity

end
