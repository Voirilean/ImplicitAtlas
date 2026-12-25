import Mathlib
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo

/-!
Additivity of rational homology ranks over a finite disjoint open cover, and invariance of
finite dimensionality under homeomorphisms (Hatcher, Algebraic Topology, Proposition 2.6).
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.DisjointUnion

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo

/-- Finite dimensionality of rational homology is invariant under homeomorphisms. -/
theorem homeo_finiteDimensional {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : Homeomorph A B) (n : ℕ) (hA : FiniteDimensional ℚ (VFC.HQ n A)) :
    FiniteDimensional ℚ (VFC.HQ n B) := by
  haveI := hA
  exact (homeoHQ h n).finiteDimensional

/-- The piece of a union, as a subset of the union. -/
def pieceHomeo {X : Type} [TopologicalSpace X] {ι : Type} (V : ι → Set X) (i : ι) :
    (Subtype.val ⁻¹' (V i) : Set ↥(⋃ j, V j)) ≃ₜ V i where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, Set.mem_iUnion_of_mem i y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Rational homology of a finite disjoint union of open sets. -/
theorem disjoint_union_finrank {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hd : Pairwise (fun i j => Disjoint (V i) (V j)))
    (n : ℕ) (h : ∀ i, FiniteDimensional ℚ (VFC.HQ n (V i))) :
    FiniteDimensional ℚ (VFC.HQ n ↥(⋃ i, V i)) ∧
      Module.finrank ℚ (VFC.HQ n ↥(⋃ i, V i)) = ∑ i, Module.finrank ℚ (VFC.HQ n (V i)) := by
  let W : ι → Set ↥(⋃ i, V i) := fun i => Subtype.val ⁻¹' (V i)
  have hW : ∀ i, IsOpen (W i) := fun i => (hV i).preimage continuous_subtype_val
  have hWd : Pairwise (fun i j => Disjoint (W i) (W j)) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => Set.disjoint_left.1 (hd hij) hi hj
  have hWc : (⋃ i, W i) = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun x => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 x.2
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hb := ImplicitAtlas.Impl.Homology.MayerVietoris.disjoint_bijective W hW hWd hWc n
  have hfin : ∀ i, FiniteDimensional ℚ (VFC.HQ n (W i)) := fun i =>
    homeo_finiteDimensional (pieceHomeo V i).symm n (h i)
  have hrank : ∀ i, Module.finrank ℚ (VFC.HQ n (W i)) = Module.finrank ℚ (VFC.HQ n (V i)) :=
    fun i => (homeoHQ (pieceHomeo V i) n).finrank_eq
  let L : (∀ i, VFC.HQ n (W i)) →ₗ[ℚ] VFC.HQ n ↥(⋃ i, V i) :=
    ∑ i, (((VFC.rationalH n).map (X := TopCat.of (W i)) (Y := TopCat.of ↥(⋃ i, V i))
      (ImplicitAtlas.Impl.Homology.MayerVietoris.incl (W i))).hom).comp (LinearMap.proj i)
  have hL : ⇑L = fun a => ∑ i, VFC.push n
      (ImplicitAtlas.Impl.Homology.MayerVietoris.incl (W i)) (a i) := by
    funext a
    simp only [L, LinearMap.sum_apply]
    rfl
  let e := LinearEquiv.ofBijective L (by rw [hL]; exact hb)
  haveI := hfin
  refine ⟨e.finiteDimensional, ?_⟩
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => hrank i

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.DisjointUnion

end
