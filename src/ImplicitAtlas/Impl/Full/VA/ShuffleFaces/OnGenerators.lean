import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.AffineFaces
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.InnerFaces
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.HorizontalFaces
import ImplicitAtlas.Impl.Full.VA.ShuffleFaces.VerticalFaces

/-!
# Pardon, Remark 4.2.2: the Leibniz identity on projected simplices

Pardon, arXiv:1309.2370v6, Remark 4.2.2 (p. 35), the standard subdivision of
`Δ^{p+1} × Δ^{q+1}`, used in (4.2.13).  With `Sh'_{p,q} = (-1)^{pq} ShReverse_{p,q}` (the standard relative product) we have
`∂ Sh'(a, b) = Sh'(∂a, b) + (-1)^{p+1} Sh'(a, ∂b)` for `a`, `b` projected singular simplices.
The boundary of each lattice-path simplex splits into the faces on which both projections are
surjective (they cancel), those missing a level of the first coordinate (the first term) and those
missing a level of the second coordinate (the second term).
-/

open CategoryTheory AlgebraicTopology
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

namespace OnGenerators

variable (R : Type) [CommRing R]

theorem sign_smul {M : Type} [AddCommGroup M] [Module R M] (n : ℕ) (x : M) :
    ((-1 : R) ^ n) • x = ((-1 : ℤ) ^ n) • x := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_smul, neg_smul, one_smul, one_smul]

theorem single_sign {S : Type} (s : S) (c : R) (n : ℕ) :
    Finsupp.single s (c * (-1) ^ n) = ((-1 : ℤ) ^ n) • Finsupp.single s c := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, mul_one]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_smul, one_smul, mul_neg, mul_one, Finsupp.single_neg]

variable {X : Type} [TopologicalSpace X]

/-- The boundary of a singular simplex is the alternating sum of its faces. -/
theorem singular_d_single (n : ℕ) (σ : C(HA.stdSimplex (n+1), X)) (a : R) :
    (((singularFunctor R).obj (TopCat.of X)).d (n+1) n).hom' (Finsupp.single σ a) =
      ∑ i : Fin (n+2), ((-1 : ℤ) ^ i.val) •
        Finsupp.single (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ i))) a := by
  let S : SimplicialObject (ModuleCat.{0} R) :=
    ((SimplicialObject.whiskering _ _).obj (ModuleCat.free R)).obj (TopCat.toSSet.obj (TopCat.of X))
  have h := AlternatingFaceMapComplex.obj_d_eq S n
  let ev : (S.obj (Opposite.op (SimplexCategory.mk (n+1))) ⟶
        S.obj (Opposite.op (SimplexCategory.mk n))) →+
      (S.obj (Opposite.op (SimplexCategory.mk n)) : Type) :=
    AddMonoidHom.mk' (fun f => f.hom' (Finsupp.single σ a)) (fun _ _ => rfl)
  refine (congrArg ev h).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  show Finsupp.lmapDomain R R _ (Finsupp.single σ a) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- The same formula after projecting to relative chains. -/
theorem pair_d_single (A : Set X) (n : ℕ) (σ : C(HA.stdSimplex (n+1), X)) (a : R) :
    ((singularPair R A).d (n+1) n).hom'
        (((singularPairProj R A).f (n+1)).hom' (Finsupp.single σ a)) =
      ∑ i : Fin (n+2), ((-1 : ℤ) ^ i.val) •
        ((singularPairProj R A).f n).hom'
          (Finsupp.single (σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ i))) a) := by
  have h : ((singularPair R A).d (n+1) n).hom'
      (((singularPairProj R A).f (n+1)).hom' (Finsupp.single σ a)) =
      ((singularPairProj R A).f n).hom'
        ((((singularFunctor R).obj (TopCat.of X)).d (n+1) n).hom' (Finsupp.single σ a)) :=
    CategoryTheory.congr_fun ((singularPairProj R A).comm (n+1) n) (Finsupp.single σ a)
  rw [h, singular_d_single, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _

theorem relCast_proj_single (A : Set X) {m n : ℕ} (h : m = n) (s : C(HA.stdSimplex m, X)) (c : R) :
    relCast R (congrArg (singularPair R A).X h)
        (((singularPairProj R A).f m).hom' (Finsupp.single s c)) =
      ((singularPairProj R A).f n).hom'
        (Finsupp.single (cast (congrArg (fun n => C(HA.stdSimplex n, X)) h) s) c) := by
  subst h
  rfl

end OnGenerators
open OnGenerators

/-- Pardon, Remark 4.2.2: the Leibniz identity of the signed subdivision on projected simplices
of positive degrees. -/
theorem shuffle_positive_generators_reverse_normalized (R : Type) [CommRing R] :
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
    ∀ (p q : ℕ) (σ : C(HA.stdSimplex (p+1), X)) (τ : C(HA.stdSimplex (q+1), Y)) (u v : R),
    let a : ↑((HA.singularPair R A).X (p+1)) :=
      ((HA.singularPairProj R A).f (p+1)).hom' (Finsupp.single σ u);
    let b : ↑((HA.singularPair R B).X (q+1)) :=
      ((HA.singularPairProj R B).f (q+1)).hom' (Finsupp.single τ v);
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
          ((((-1 : R) ^ (((p + 1) : ℕ) * (q + 1))) • HA.relativeShuffleReverse R A B (p + 1) (q + 1)) a b)
        = (HA.relCast R (congrArg (HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X
              ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm))
            ((((-1 : R) ^ ((p : ℕ) * (q + 1))) • HA.relativeShuffleReverse R A B p (q + 1)) (((HA.singularPair R A).d (p + 1) p).hom' a) b) :
            ↑((HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + 1 + q)))
          + (-1 : R) ^ (p + 1) •
            (((-1 : R) ^ (((p + 1) : ℕ) * q)) • HA.relativeShuffleReverse R A B (p + 1) q) a (((HA.singularPair R B).d (q + 1) q).hom' b) := by
  intro X Y _ _ A B p q σ τ u v
  dsimp only
  obtain ⟨F, hF1, hF2, hF3⟩ := shuffle_affine_faces p q σ τ
  let G : (Fin (p + 1 + q + 1) → Fin (p+2) × Fin (q+2)) →
      ↑((singularPair R (relativeShuffleSet A B)).X (p + 1 + q)) := fun w =>
    ((singularPairProj R (relativeShuffleSet A B)).f (p + 1 + q)).hom'
      (Finsupp.single (F w) (u * v))
  -- the boundary of the subdivision, path by path and face by face
  have hL : ((singularPair R (relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
        ((((-1 : R) ^ (((p + 1) : ℕ) * (q + 1))) • relativeShuffleReverse R A B (p + 1) (q + 1))
          (((singularPairProj R A).f (p+1)).hom' (Finsupp.single σ u))
          (((singularPairProj R B).f (q+1)).hom' (Finsupp.single τ v))) =
      ∑ π : LatticePath (p+1) (q+1), ∑ i : Fin (p+1+q+2),
        ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • G (fun k => π.pos (i.succAbove k)) := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, relativeShuffleReverse_apply_single, sign_smul R,
      map_zsmul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h1 : ((singularPair R (relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
          (((singularPairProj R (relativeShuffleSet A B)).f (p + 1 + (q + 1))).hom'
            (Finsupp.single (shuffleSimplex (p := p+1) (q := q+1) π σ τ) (u * v * (-1) ^ π.invCount))) =
        ((-1 : ℤ) ^ π.invCount) • ∑ i : Fin (p+1+q+2), ((-1 : ℤ) ^ i.val) •
          G (fun k => π.pos (i.succAbove k)) := by
      rw [single_sign R, map_zsmul, map_zsmul]
      refine congrArg (fun z => ((-1 : ℤ) ^ π.invCount) • z) ?_
      refine (pair_d_single R (relativeShuffleSet A B) (p+1+q)
        (shuffleSimplex (p := p+1) (q := q+1) π σ τ) (u*v)).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (fun s => ((-1 : ℤ) ^ i.val) •
        ((singularPairProj R (relativeShuffleSet A B)).f (p + 1 + q)).hom'
          (Finsupp.single s (u * v))) (hF1 π i).symm
    refine (congrArg (fun z => ((-1 : ℤ) ^ ((p+1)*(q+1))) • z) h1).trans ?_
    rw [smul_smul, Finset.smul_sum, ← pow_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← pow_add]
  -- the first factor
  have hH : relCast R (congrArg (singularPair R (relativeShuffleSet A B)).X
          ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm))
        ((((-1 : R) ^ ((p : ℕ) * (q + 1))) • relativeShuffleReverse R A B p (q + 1))
          (((singularPair R A).d (p + 1) p).hom'
            (((singularPairProj R A).f (p+1)).hom' (Finsupp.single σ u)))
          (((singularPairProj R B).f (q+1)).hom' (Finsupp.single τ v))) =
      ∑ j : Fin (p+2), ∑ ρ : LatticePath p (q+1),
        ((-1 : ℤ) ^ (p*(q+1) + ρ.invCount + j.val)) • G (fun k =>
          let z := ρ.pos (Fin.cast (show p+1+q+1 = p+(q+1)+1 by omega) k)
          (j.succAbove z.1, z.2)) := by
    rw [pair_d_single, LinearMap.smul_apply, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
      sign_smul R, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul (relativeShuffleReverse R A B p (q+1)), LinearMap.smul_apply,
      relativeShuffleReverse_apply_single, smul_smul, map_zsmul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [single_sign R, map_zsmul, map_zsmul, smul_smul,
      relCast_proj_single R (relativeShuffleSet A B) (show p+(q+1) = p+1+q by omega)]
    have e : ((-1 : ℤ) ^ (p*(q+1)) * (-1) ^ j.val) * (-1) ^ ρ.invCount =
        (-1) ^ (p*(q+1) + ρ.invCount + j.val) := by
      rw [pow_add, pow_add]
      ring
    rw [e]
    exact congrArg (fun s => ((-1 : ℤ) ^ (p*(q+1) + ρ.invCount + j.val)) •
      ((singularPairProj R (relativeShuffleSet A B)).f (p + 1 + q)).hom'
        (Finsupp.single s (u * v))) (hF2 j ρ).symm
  -- the second factor, with the Koszul sign
  have hV : (-1 : R) ^ (p + 1) •
        (((-1 : R) ^ (((p + 1) : ℕ) * q)) • relativeShuffleReverse R A B (p + 1) q)
          (((singularPairProj R A).f (p+1)).hom' (Finsupp.single σ u))
          (((singularPair R B).d (q + 1) q).hom'
            (((singularPairProj R B).f (q+1)).hom' (Finsupp.single τ v))) =
      ∑ j : Fin (q+2), ∑ ρ : LatticePath (p+1) q,
        ((-1 : ℤ) ^ ((p+1)*q + ρ.invCount + j.val + (p+1))) •
          G (fun k => ((ρ.pos k).1, j.succAbove (ρ.pos k).2)) := by
    rw [pair_d_single, LinearMap.smul_apply, LinearMap.smul_apply, map_sum, sign_smul R,
      sign_smul R, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul ((relativeShuffleReverse R A B (p+1) q) _), relativeShuffleReverse_apply_single, smul_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [single_sign R, map_zsmul, smul_smul]
    have e : ((-1 : ℤ) ^ (p+1) * (-1) ^ ((p+1)*q) * (-1) ^ j.val) * (-1) ^ ρ.invCount =
        (-1) ^ ((p+1)*q + ρ.invCount + j.val + (p+1)) := by
      rw [pow_add, pow_add, pow_add]
      ring
    rw [e]
    exact congrArg (fun s => ((-1 : ℤ) ^ ((p+1)*q + ρ.invCount + j.val + (p+1))) •
      ((singularPairProj R (relativeShuffleSet A B)).f (p + 1 + q)).hom'
        (Finsupp.single s (u * v))) (hF3 j ρ).symm
  refine hL.trans (Eq.trans ?_ (congrArg₂
    (fun x y : ↑((singularPair R (relativeShuffleSet A B)).X (p + 1 + q)) => x + y) hH hV).symm)
  have hsplit : ∀ (π : LatticePath (p+1) (q+1)) (i : Fin (p+1+q+2)),
      ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • G (fun k => π.pos (i.succAbove k)) =
        (if Function.Surjective (fun k => (π.pos (i.succAbove k)).1) ∧
            Function.Surjective (fun k => (π.pos (i.succAbove k)).2) then
          ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • G (fun k => π.pos (i.succAbove k))
        else 0) +
        (if ¬ Function.Surjective (fun k => (π.pos (i.succAbove k)).1) then
          ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • G (fun k => π.pos (i.succAbove k))
        else 0) +
        (if Function.Surjective (fun k => (π.pos (i.succAbove k)).1) ∧
            ¬ Function.Surjective (fun k => (π.pos (i.succAbove k)).2) then
          ((-1 : ℤ) ^ ((p+1)*(q+1) + π.invCount + i.val)) • G (fun k => π.pos (i.succAbove k))
        else 0) := by
    intro π i
    by_cases h1 : Function.Surjective (fun k => (π.pos (i.succAbove k)).1) <;>
      by_cases h2 : Function.Surjective (fun k => (π.pos (i.succAbove k)).2) <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun i _ => hsplit π i]
  simp only [Finset.sum_add_distrib]
  rw [shuffle_inner_faces p q _ G, shuffle_horizontal_faces p q _ G,
    shuffle_vertical_faces p q _ G, zero_add]

/-- Standard public product: the previously explicit normalizing factor is now part of its definition. -/
theorem shuffle_positive_generators (R : Type) [CommRing R] :
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
    ∀ (p q : ℕ) (σ : C(HA.stdSimplex (p+1), X)) (τ : C(HA.stdSimplex (q+1), Y)) (u v : R),
    let a : ↑((HA.singularPair R A).X (p+1)) :=
      ((HA.singularPairProj R A).f (p+1)).hom' (Finsupp.single σ u);
    let b : ↑((HA.singularPair R B).X (q+1)) :=
      ((HA.singularPairProj R B).f (q+1)).hom' (Finsupp.single τ v);
        ((HA.singularPair R (HA.relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
          ((HA.relativeShuffle R A B (p + 1) (q + 1)) a b)
        = (HA.relCast R (congrArg (HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X
              ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm))
            ((HA.relativeShuffle R A B p (q + 1)) (((HA.singularPair R A).d (p + 1) p).hom' a) b) :
            ↑((HA.singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + 1 + q)))
          + (-1 : R) ^ (p + 1) •
            (HA.relativeShuffle R A B (p + 1) q) a (((HA.singularPair R B).d (q + 1) q).hom' b) :=
  shuffle_positive_generators_reverse_normalized R

end ImplicitAtlas.Full.VA
end
