/-
FA04 support: reindexing of homotopy colimits along an order embedding of the indexing posets.

For a strictly monotone `φ : S → T` and a homotopy diagram `G` over `T`, the intervals of `S` give
a diagram `comap φ G` over `S`, and sending the summand of a strict flag `σ` of `S` to the summand
of the flag `φ ∘ σ` is a chain map of the total complexes (Pardon, Definition A.7.2).
-/
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
  [Fintype T]

/-- The restriction of a homotopy diagram along a strictly monotone map. -/
def comapDiagram (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) : HA.Diagram R S where
  obj a b h := G.obj (φ a) (φ b) (hφ.monotone h)
  map h i l r := G.map (hφ.monotone h) (hφ.monotone i) (hφ.monotone l) (hφ.monotone r)
  map_id h := G.map_id (hφ.monotone h)
  map_comp h i j l r l' r' := G.map_comp (hφ.monotone h) (hφ.monotone i) (hφ.monotone j)
    (hφ.monotone l) (hφ.monotone r) (hφ.monotone l') (hφ.monotone r')

/-- The image `φ ∘ σ` of a strict flag. -/
def pushFlag (φ : S → T) (hφ : StrictMono φ) {p : ℕ} (σ : HA.BarFlag S p) : HA.BarFlag T p :=
  OrderEmbedding.ofStrictMono (fun i => φ (σ i)) (hφ.comp σ.strictMono)

/-- The columnwise map `flag σ ↦ flag (φ ∘ σ)`. -/
def reindexColumn (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (p : ℕ) (a : ℤ) :
    HA.flagColumn (comapDiagram φ hφ G) p a →ₗ[R] HA.flagColumn G p a :=
  DirectSum.toModule R (HA.BarFlag S p) (HA.flagColumn G p a) fun σ =>
    HA.flagIn G p a (pushFlag φ hφ σ)

theorem reindexColumn_in (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (p : ℕ) (a : ℤ) (σ : HA.BarFlag S p)
    (x : (HA.flagValue (comapDiagram φ hφ G) σ).X a) :
    reindexColumn φ hφ G p a (HA.flagIn (comapDiagram φ hφ G) p a σ x) =
      HA.flagIn G p a (pushFlag φ hφ σ) x := by
  unfold reindexColumn HA.flagIn
  rw [DirectSum.toModule_lof]
  rfl

theorem reindexColumn_internal (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (p : ℕ) (a b : ℤ)
    (x : HA.flagColumn (comapDiagram φ hφ G) p a) :
    HA.flagInternal G p a b (reindexColumn φ hφ G p a x) =
      reindexColumn φ hφ G p b (HA.flagInternal (comapDiagram φ hφ G) p a b x) := by
  have key : (HA.flagInternal G p a b).comp (reindexColumn φ hφ G p a) =
      (reindexColumn φ hφ G p b).comp (HA.flagInternal (comapDiagram φ hφ G) p a b) := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    show HA.flagInternal G p a b (reindexColumn φ hφ G p a (HA.flagIn (comapDiagram φ hφ G) p a σ y)) =
      reindexColumn φ hφ G p b
        (HA.flagInternal (comapDiagram φ hφ G) p a b (HA.flagIn (comapDiagram φ hφ G) p a σ y))
    rw [reindexColumn_in, HA.flagInternal_in, HA.flagInternal_in, reindexColumn_in]
    rfl
  exact LinearMap.congr_fun key x

theorem reindexColumn_horizontal (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (p : ℕ) (a : ℤ)
    (x : HA.flagColumn (comapDiagram φ hφ G) (p + 1) a) :
    HA.flagHorizontal G p a (reindexColumn φ hφ G (p + 1) a x) =
      reindexColumn φ hφ G p a (HA.flagHorizontal (comapDiagram φ hφ G) p a x) := by
  have key : (HA.flagHorizontal G p a).comp (reindexColumn φ hφ G (p + 1) a) =
      (reindexColumn φ hφ G p a).comp (HA.flagHorizontal (comapDiagram φ hφ G) p a) := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    show HA.flagHorizontal G p a
        (reindexColumn φ hφ G (p + 1) a (HA.flagIn (comapDiagram φ hφ G) (p + 1) a σ y)) =
      reindexColumn φ hφ G p a
        (HA.flagHorizontal (comapDiagram φ hφ G) p a (HA.flagIn (comapDiagram φ hφ G) (p + 1) a σ y))
    rw [reindexColumn_in, HA.flagHorizontal_in, HA.flagHorizontal_in, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, reindexColumn_in]
    rfl
  exact LinearMap.congr_fun key x

/-- The map of the degree `q` terms of the total complexes. -/
def reindexSum (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (q : ℤ) :
    HA.flagSum (comapDiagram φ hφ G) q →ₗ[R] HA.flagSum G q :=
  DirectSum.toModule R ℕ (HA.flagSum G q) fun p =>
    (HA.flagSumIn G p q).comp (reindexColumn φ hφ G p (q + (p : ℤ)))

theorem reindexSum_in (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (q : ℤ) (p : ℕ)
    (y : HA.flagColumn (comapDiagram φ hφ G) p (q + (p : ℤ))) :
    reindexSum φ hφ G q (HA.flagSumIn (comapDiagram φ hφ G) p q y) =
      HA.flagSumIn G p q (reindexColumn φ hφ G p (q + (p : ℤ)) y) := by
  unfold reindexSum HA.flagSumIn
  rw [DirectSum.toModule_lof]
  rfl

theorem reindexColumn_hstep (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (p : ℕ) {a b : ℤ} (e : a = b)
    (x : HA.flagColumn (comapDiagram φ hφ G) (p + 1) a) :
    HA.flagHStep G p e (reindexColumn φ hφ G (p + 1) a x) =
      reindexColumn φ hφ G p b (HA.flagHStep (comapDiagram φ hφ G) p e x) := by
  subst e
  exact reindexColumn_horizontal φ hφ G p a x

theorem reindexSum_comm (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) (q : ℤ)
    (x : HA.flagSum (comapDiagram φ hφ G) q) :
    HA.flagD G q (reindexSum φ hφ G q x) =
      reindexSum φ hφ G (q + 1) (HA.flagD (comapDiagram φ hφ G) q x) := by
  have key : (HA.flagD G q).comp (reindexSum φ hφ G q) =
      (reindexSum φ hφ G (q + 1)).comp (HA.flagD (comapDiagram φ hφ G) q) := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    show HA.flagD G q (reindexSum φ hφ G q (HA.flagSumIn (comapDiagram φ hφ G) p q y)) =
      reindexSum φ hφ G (q + 1)
        (HA.flagD (comapDiagram φ hφ G) q (HA.flagSumIn (comapDiagram φ hφ G) p q y))
    cases p with
    | zero =>
      rw [reindexSum_in, HA.flagD_zero_in, HA.flagD_zero_in, reindexSum_in,
        reindexColumn_internal]
    | succ p =>
      rw [reindexSum_in, HA.flagD_succ_in, HA.flagD_succ_in, map_add, map_smul, reindexSum_in,
        reindexSum_in, reindexColumn_hstep φ hφ G p (HA.flag_succ_eq q p), reindexColumn_internal]
  exact LinearMap.congr_fun key x

/-- Reindexing the total complex along a strictly monotone map of the posets. -/
def reindexTotal (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T) :
    HA.totalDiagram (comapDiagram φ hφ G) ⟶ HA.totalDiagram G where
  f q := ModuleCat.ofHom (reindexSum φ hφ G q)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [HA.totalDiagram_d, HA.totalDiagram_d]
    exact reindexSum_comm φ hφ G i x

end ImplicitAtlas.Full.FA.AugmentedFlow
end
