import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Psi.Basic
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue.Basic

/-!
# The augmentation of the sum over maximal chains, for an arbitrary diagram
-/

noncomputable section

open CategoryTheory
open scoped DirectSum Classical

set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] (D : Diagram R S) (t : S)
  (ht : ∀ a : S, a ≤ t)

theorem augTop_flagSumIn_ne (n : ℤ) (p : ℕ) (hp : p ≠ 0)
    (w : flagColumn (firstDiagram (topFunctor D t ht)) p (n + (p : ℤ))) :
    augTop D t ht n (flagSumIn (firstDiagram (topFunctor D t ht)) p n w) = 0 := by
  unfold augTop flagSumIn
  rw [DirectSum.toModule_lof]
  cases p with
  | zero => exact absurd rfl hp
  | succ k => rfl

theorem xIsoOfEq_hom_castX (C : ComplexOf R) {a b : ℤ} (e : a = b) (x : C.X a) :
    (C.XIsoOfEq e).hom x = castX C e x := by
  subst e
  rw [HomologicalComplex.XIsoOfEq_rfl]
  rfl

theorem augTop_flagSumIn_zero (n : ℤ) (σ : BarFlag {a : S // a ≠ t} 0)
    (x : ((topFunctor D t ht).obj (σ 0)).X (n + ((0 : ℕ) : ℤ))) :
    augTop D t ht n
        (flagSumIn (firstDiagram (topFunctor D t ht)) 0 n
          (flagIn (firstDiagram (topFunctor D t ht)) 0 (n + ((0 : ℕ) : ℤ)) σ x)) =
      castX (D.obj t t le_rfl) (show n + ((0 : ℕ) : ℤ) = n by simp)
        ((D.map (ht (σ 0).1) le_rfl (ht (σ 0).1) le_rfl).f (n + ((0 : ℕ) : ℤ)) x) := by
  rw [← xIsoOfEq_hom_castX]
  unfold augTop flagSumIn flagIn
  erw [DirectSum.toModule_lof]
  dsimp only
  erw [DirectSum.toModule_lof]
  rfl

local instance (priority := high) decEqBelowGen : DecidableEq {a : S // a ≠ t} :=
  fun a b => Classical.propDecidable (a = b)

theorem augTop_sum_zero (n : ℤ) (a : {a : S // a ≠ t}) (p : ℕ) (hp : p = 0)
    (F : Finset (BarFlag {a : S // a ≠ t} p)) (hF : ∀ σ, σ ∈ F)
    (s : BarFlag {a : S // a ≠ t} p → ℤˣ)
    (hs : ∀ σ, s σ = 1) (z : ((topFunctor D t ht).obj a).X (n + (p : ℤ))) :
    augTop D t ht n
        (∑ σ ∈ F, if e : σ 0 = a then
          ((s σ : ℤˣ) : ℤ) • flagSumIn (firstDiagram (topFunctor D t ht)) p n
            (flagIn (firstDiagram (topFunctor D t ht)) p (n + (p : ℤ)) σ
              ((eqToHom (congrArg (topFunctor D t ht).obj e.symm)).f (n + (p : ℤ)) z))
          else 0) =
      castX (D.obj t t le_rfl) (show n + (p : ℤ) = n by omega)
        ((D.map (ht a.1) le_rfl (ht a.1) le_rfl).f (n + (p : ℤ)) z) := by
  subst hp
  let σ0 : BarFlag {a : S // a ≠ t} 0 :=
    OrderEmbedding.ofStrictMono (fun _ => a) (fun i j hij => absurd hij (by omega))
  rw [map_sum, Finset.sum_eq_single σ0]
  · have e0 : σ0 0 = a := rfl
    rw [dif_pos e0, hs σ0, Units.val_one, one_smul]
    exact augTop_flagSumIn_zero D t ht n σ0 z
  · intro σ _ hσ
    rw [dif_neg (fun e => hσ (DFunLike.ext _ _ fun i => by
      rw [Fin.eq_zero i]; exact e)), map_zero]
  · intro hn
    exact absurd (hF _) hn

theorem augTop_psiValue_zero (B : BoolStrata {a : S // a ≠ t}) (hε : ∀ a, B.εTop a = 1) (n : ℤ)
    (a : {a : S // a ≠ t}) (h0 : B.rank a = 0)
    (y : ((topFunctor D t ht).obj a).X (n + (B.rank a : ℤ))) :
    augTop D t ht n (psiValue B (topFunctor D t ht) n a y) =
      castX (D.obj t t le_rfl) (show n + (B.rank a : ℤ) = n by omega)
        ((D.map (ht a.1) le_rfl (ht a.1) le_rfl).f (n + (B.rank a : ℤ)) y) := by
  have hs : ∀ σ : BarFlag {a : S // a ≠ t} (B.rank a), chainSign B σ = 1 := by
    intro σ
    haveI : IsEmpty (Fin (B.rank a)) := by
      rw [h0]
      infer_instance
    unfold chainSign
    rw [Finset.prod_of_isEmpty, one_mul, hε]
  unfold psiValue
  refine augTop_sum_zero D t ht n a _ h0 _ ?_ (chainSign B) hs y
  intro σ
  simp only [Finset.mem_univ]

theorem augTop_psiValue_pos (B : BoolStrata {a : S // a ≠ t}) (n : ℤ) (a : {a : S // a ≠ t})
    (h0 : B.rank a ≠ 0) (y : ((topFunctor D t ht).obj a).X (n + (B.rank a : ℤ))) :
    augTop D t ht n (psiValue B (topFunctor D t ht) n a y) = 0 := by
  unfold psiValue
  rw [map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with e
  · rw [map_zsmul, augTop_flagSumIn_ne D t ht n _ h0, smul_zero]
  · exact map_zero _

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
