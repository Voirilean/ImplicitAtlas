import ImplicitAtlas.Impl.Full.VA.ExteriorDualLine.Basic
import ImplicitAtlas.Specs.Full.VA.InvariantComplex
import ImplicitAtlas.Specs.Full.VA.VectorFundamental
import ImplicitAtlas.Specs.Full.VA.AdjoinObstructions

/-!
Pardon, arXiv:1309.2370v6, Definition 4.1.1, (4.2.3) and (4.2.13).

The canonical product of the dual orientation lines of the old and the new obstruction
coordinates.  The coordinates are joined by `Adjoin.vec`, old coordinates first, and the
chain product is the lattice-path product with the sign `(-1)^(pq)`.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

variable {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S]

/-- Joining the old and the new coordinates is a continuous linear equivalence. -/
def adjoinEquiv :
    (GA.E (L.restrict S) Finset.univ × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
      ≃L[ℝ] GA.E L Finset.univ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => Adjoin.vec S L z.1 z.2
      map_add' := fun z z' => by
        funext a
        change Adjoin.vec S L (z.1 + z'.1) (z.2 + z'.2) a =
          Adjoin.vec S L z.1 z.2 a + Adjoin.vec S L z'.1 z'.2 a
        by_cases h : a.val ∈ S
        · rw [Adjoin.vec_in S L _ _ a h, Adjoin.vec_in S L _ _ a h,
            Adjoin.vec_in S L _ _ a h]
          rfl
        · rw [Adjoin.vec_out S L _ _ a h, Adjoin.vec_out S L _ _ a h,
            Adjoin.vec_out S L _ _ a h]
          rfl
      map_smul' := fun r z => by
        funext a
        change Adjoin.vec S L (r • z.1) (r • z.2) a = r • Adjoin.vec S L z.1 z.2 a
        by_cases h : a.val ∈ S
        · rw [Adjoin.vec_in S L _ _ a h, Adjoin.vec_in S L _ _ a h]
          rfl
        · rw [Adjoin.vec_out S L _ _ a h, Adjoin.vec_out S L _ _ a h]
          rfl
      invFun := fun w =>
        (fun a => w ⟨a.val.val, Finset.mem_univ _⟩, fun a => w ⟨a.val, Finset.mem_univ _⟩)
      left_inv := fun z => by
        apply Prod.ext
        · funext a
          exact Adjoin.vec_in S L z.1 z.2 ⟨a.val.val, Finset.mem_univ _⟩ a.val.property
        · funext a
          exact Adjoin.vec_out S L z.1 z.2 ⟨a.val, Finset.mem_univ _⟩ (Adjoin.not_old S a)
      right_inv := fun w => by
        funext a
        by_cases h : a.val ∈ S
        · exact Adjoin.vec_in S L _ _ a h
        · exact Adjoin.vec_out S L _ _ a h }

/-- The dimension of an obstruction space is its total label dimension. -/
theorem finrank_obstruction {κ : Type} (K : GA.Labels.{0,0} κ) (I : Finset κ) :
    Module.finrank ℝ (GA.E K I) = GA.dimE K I := by
  rw [Module.finrank_pi_fintype ℝ]
  exact Finset.sum_coe_sort I (fun a => K.dim a)

theorem adjoin_dimE :
    GA.dimE (L.restrict S) Finset.univ +
        GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) =
      GA.dimE L Finset.univ := by
  rw [← finrank_obstruction (L.restrict S), ← finrank_obstruction L, ← finrank_obstruction L,
    ← Module.finrank_prod]
  exact (adjoinEquiv L S).toLinearEquiv.finrank_eq

/-- The canonical product of the dual orientation lines. -/
def adjoinDual :
    (Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R)) →ₗ[R]
      (Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) →ₗ[R]
        (Module.Dual R (GA.ObsLine L Finset.univ R)) :=
  ExteriorDual.prodDual R (adjoinEquiv L S) (GA.dimE (L.restrict S) Finset.univ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (GA.dimE L Finset.univ)
    (adjoin_dimE L S) (finrank_obstruction _ _) (finrank_obstruction _ _)

/-- The product is equivariant for the contragredient actions of the covering group. -/
theorem adjoinDual_action :
    ∀ (γ : GA.Gamma L Finset.univ)
      (u : Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
      (v : Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)),
      dualObs R L Finset.univ γ (adjoinDual L R S u v) =
        adjoinDual L R S (dualObs R (L.restrict S) Finset.univ (Adjoin.oldGroup S L γ) u)
          (dualObs R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
            (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) := by
  intro γ u v
  apply ExteriorDual.prodDual_unique
  intro x y
  have hΦ : ∀ z : GA.E (L.restrict S) Finset.univ ×
        GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι),
      GA.rhoMap L Finset.univ γ⁻¹ (adjoinEquiv L S z) =
        adjoinEquiv L S
          (GA.rhoMap (L.restrict S) Finset.univ (Adjoin.oldGroup S L γ)⁻¹ z.1,
            GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
              (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)⁻¹ z.2) := by
    intro z
    rw [← map_inv]
    exact (Adjoin.vec_action S L z.1 z.2 γ⁻¹).symm
  have hn := ExteriorDual.prodClass_natural R (adjoinEquiv L S)
    (GA.dimE (L.restrict S) Finset.univ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (GA.dimE L Finset.univ)
    (adjoin_dimE L S) _ (GA.rhoMap_mapsTo _ _ _) _ (GA.rhoMap_mapsTo _ _ _)
    _ (GA.rhoMap_mapsTo _ _ _) hΦ x y
  have hu := CategoryTheory.congr_fun (HomologicalComplex.homologyπ_naturality
    (HA.pairMap R _ _ _ (GA.rhoMap_mapsTo (L.restrict S) Finset.univ
      (Adjoin.oldGroup S L γ)⁻¹)) (GA.dimE (L.restrict S) Finset.univ)) x
  have hv := CategoryTheory.congr_fun (HomologicalComplex.homologyπ_naturality
    (HA.pairMap R _ _ _ (GA.rhoMap_mapsTo L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
      (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ)⁻¹))
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) y
  refine (congrArg (adjoinDual L R S u v) hn).trans ?_
  refine (ExteriorDual.prodDual_apply R _ _ _ _ _ _ _ u v _ _).trans ?_
  exact congr (congrArg (fun a b => u a * b) hu.symm) (congrArg v hv.symm)

/-- The product of chains represents a cycle, and the dual product evaluates on its class
as the product of the two values. -/
theorem adjoinDual_eval :
    ∃ (h : (GA.dimE (L.restrict S) Finset.univ) +
          (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) =
          (GA.dimE L Finset.univ))
      (hf : Set.MapsTo (fun z : (GA.E (L.restrict S) Finset.univ) ×
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) => Adjoin.vec S L z.1 z.2)
        (HA.relativeShuffleSet ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
          ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        ({0}ᶜ : Set (GA.E L Finset.univ))),
      ∀ (x : (vectorPair R (L.restrict S) Finset.univ).cycles
            (GA.dimE (L.restrict S) Finset.univ))
        (y : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).cycles
            (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))),
        ∃ z : (vectorPair R L Finset.univ).cycles (GA.dimE L Finset.univ),
          (vectorPair R L Finset.univ).iCycles (GA.dimE L Finset.univ) z =
            HA.relCast R (congrArg (vectorPair R L Finset.univ).X h)
              ((HA.pairMap R _ _ ⟨_, Adjoin.vec_continuous S L⟩ hf).f
                ((GA.dimE (L.restrict S) Finset.univ) +
                  (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
                (((-1:R)^((GA.dimE (L.restrict S) Finset.univ) *
                    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) •
                  HA.relativeShuffle R _ _ (GA.dimE (L.restrict S) Finset.univ)
                    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
                    ((vectorPair R (L.restrict S) Finset.univ).iCycles
                      (GA.dimE (L.restrict S) Finset.univ) x)
                    ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).iCycles
                      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y))) ∧
          ∀ (u : Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
            (v : Module.Dual R
              (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)),
            adjoinDual L R S u v ((vectorPair R L Finset.univ).homologyπ
                (GA.dimE L Finset.univ) z) =
              u ((vectorPair R (L.restrict S) Finset.univ).homologyπ
                  (GA.dimE (L.restrict S) Finset.univ) x) *
                v ((vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).homologyπ
                  (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) y) := by
  refine ⟨adjoin_dimE L S, ExteriorDual.prod_mapsTo (adjoinEquiv L S), fun x y => ?_⟩
  refine ⟨ExteriorDual.prodCycle R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) x y, ?_,
    fun u v => ?_⟩
  · exact ExteriorDual.prodCycle_rep R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) x y
  · exact ExteriorDual.prodDual_apply R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S)
      (finrank_obstruction _ _) (finrank_obstruction _ _) u v x y

end ImplicitAtlas.Full.VA
end
