import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology

/-!
# Relative and absolute virtual cochains at interior points

At a point off the boundary the boundary virtual cochains vanish on the nose, so the cone
sequence shows that `H⁰_vir({x} rel ∂) → H⁰_vir({x})` is surjective.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct DirectSum Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PureGluingProof

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

theorem subsingleton_of_isZero' {R : Type} [Ring R] {M : ModuleCat.{0} R} (h : IsZero M) :
    Subsingleton M := by
  have e : 𝟙 M = 0 := (IsZero.iff_id_eq_zero M).1 h
  have key : ∀ x : M, x = 0 := fun x => ConcreteCategory.congr_hom e x
  exact ⟨fun a b => (key a).trans (key b).symm⟩

theorem isZero_singularPair_univ (R : Type) [CommRing R] (Y : Type) [TopologicalSpace Y] :
    IsZero (HA.singularPair R (Set.univ : Set Y)) := by
  have s : (HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of ↥(Set.univ : Set Y))
      (⟨fun y => ⟨y, Set.mem_univ y⟩, continuous_id.subtype_mk _⟩ :
        C(Y, ↥(Set.univ : Set Y))) ≫
      HA.subspaceChain R (Set.univ : Set Y) = 𝟙 _ := by
    unfold HA.subspaceChain
    refine ((HA.singularFunctor R).map_comp _ _).symm.trans ?_
    refine (congrArg (fun φ => (HA.singularFunctor R).map φ)
      (?_ : _ = 𝟙 (TopCat.of Y))).trans ((HA.singularFunctor R).map_id _)
    rfl
  have e : HA.singularPairProj R (Set.univ : Set Y) = 0 := by
    have c : HA.subspaceChain R (Set.univ : Set Y) ≫
        HA.singularPairProj R (Set.univ : Set Y) = 0 := cokernel.condition _
    rw [← Category.id_comp (HA.singularPairProj R (Set.univ : Set Y)), ← s, Category.assoc, c,
      comp_zero]
  rw [IsZero.iff_id_eq_zero,
    ← cancel_epi (HA.singularPairProj R (Set.univ : Set Y)), Category.comp_id, comp_zero]
  exact e

theorem tensor_subsingleton_left {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Subsingleton M] : Subsingleton (M ⊗[R] N) := by
  have key : ∀ z : M ⊗[R] N, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

section Atlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)

theorem boundaryK_point_subsingleton (I J : Finset ι) (x : X) (hx : x ∉ B.boundary) (q : ℤ) :
    Subsingleton (((boundaryK B R I J).obj ⟨{x}, isCompact_singleton⟩).X q) := by
  have hs : (boundarySupport B I J ⟨{x}, isCompact_singleton⟩)ᶜ = Set.univ := by
    rw [Set.compl_univ_iff]
    refine Set.eq_empty_of_forall_not_mem fun p hp => ?_
    obtain ⟨-, y, ⟨hy, hyb⟩, -⟩ := (mem_boundarySupport B I J _ p).1 hp
    have e : y = x := hy
    exact hx (e ▸ hyb)
  have hz : IsZero (HA.singularPair R (boundarySupport B I J ⟨{x}, isCompact_singleton⟩)ᶜ) := by
    rw [hs]
    exact isZero_singularPair_univ R _
  have hC : ∀ n, IsZero ((boundaryChains B R I J ⟨{x}, isCompact_singleton⟩).X n) := by
    intro n
    haveI : Subsingleton ((HA.singularPair R
        (boundarySupport B I J ⟨{x}, isCompact_singleton⟩)ᶜ).X n) :=
      subsingleton_of_isZero'
        ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map_isZero hz)
    haveI : Subsingleton ((boundaryChains B R I J ⟨{x}, isCompact_singleton⟩).X n) := by
      haveI := tensor_subsingleton_left (R := R)
        (M := (HA.singularPair R (boundarySupport B I J ⟨{x}, isCompact_singleton⟩)ᶜ).X n)
        (N := Module.Dual R (GA.ObsLine B.lab Finset.univ R))
      refine ⟨fun a b => ?_⟩
      exact Subtype.ext (Subsingleton.elim
        (α := (HA.singularPair R (boundarySupport B I J ⟨{x}, isCompact_singleton⟩)ᶜ).X n
          ⊗[R] Module.Dual R (GA.ObsLine B.lab Finset.univ R)) a.val b.val)
    exact ModuleCat.isZero_of_subsingleton _
  have hK : IsZero (((boundaryK B R I J).obj ⟨{x}, isCompact_singleton⟩).X q) := by
    change IsZero (((boundaryChains B R I J ⟨{x}, isCompact_singleton⟩).extend
      (chainIndex (d + (GA.dimE B.lab Finset.univ : ℤ)))).X q)
    rcases Classical.em (∃ n, (chainIndex (d + (GA.dimE B.lab Finset.univ : ℤ))).f n = q)
      with ⟨n, hn⟩ | hn
    · exact (hC n).of_iso
        ((boundaryChains B R I J ⟨{x}, isCompact_singleton⟩).extendXIso _ hn)
    · exact HomologicalComplex.isZero_extend_X _ _ _ (fun n hn' => hn ⟨n, hn'⟩)
  exact subsingleton_of_isZero' hK

theorem virtualBd_point_subsingleton (x : X) (hx : x ∉ B.boundary) (q : ℤ) :
    Subsingleton (((virtualBd B R h).obj ⟨{x}, isCompact_singleton⟩).X q) := by
  have key : ∀ z : HA.flagSum (bdDiagram B R h ⟨{x}, isCompact_singleton⟩) q, z = 0 := by
    intro z
    induction z using DirectSum.induction_on with
    | H_zero => rfl
    | H_basic p y =>
      have e : y = 0 := by
        induction y using DirectSum.induction_on with
        | H_zero => rfl
        | H_basic σ w =>
          haveI := boundaryK_point_subsingleton B R (σ 0) (σ (Fin.last p)) x hx (q + (p : ℤ))
          have w0 : w = 0 := Subsingleton.elim (α :=
            ((boundaryK B R (σ 0) (σ (Fin.last p))).obj
              ⟨{x}, isCompact_singleton⟩).X (q + (p : ℤ))) _ _
          rw [w0, map_zero]
        | H_plus a b ha hb => rw [ha, hb, add_zero]
      rw [e, map_zero]
    | H_plus a b ha hb => rw [ha, hb, add_zero]
  change Subsingleton (HA.flagSum (bdDiagram B R h ⟨{x}, isCompact_singleton⟩) q)
  exact ⟨fun a b => (key a).trans (key b).symm⟩

theorem virtualIncl_point_surjective (x : X) (hx : x ∉ B.boundary) :
    Function.Surjective (HomologicalComplex.homologyMap
      ((virtualIncl B R h).app ⟨{x}, isCompact_singleton⟩) 0).hom := by
  obtain ⟨φ⟩ := (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.proved
    B R h).1
  have ex := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.cone_exact_mid
    ((virtualBoundaryArrow B R h).app ⟨{x}, isCompact_singleton⟩)
    (φ.iso ⟨{x}, isCompact_singleton⟩)
    ((virtualIncl B R h).app ⟨{x}, isCompact_singleton⟩)
    (φ.incl ⟨{x}, isCompact_singleton⟩) 0
  have hs : Subsingleton ((HA.shiftComplex
      ((virtualBd B R h).obj ⟨{x}, isCompact_singleton⟩) 1).homology 0) := by
    refine subsingleton_of_ex (C := HA.shiftComplex
      ((virtualBd B R h).obj ⟨{x}, isCompact_singleton⟩) 1) 0 (fun z _ => ⟨0, ?_⟩)
    haveI := virtualBd_point_subsingleton B R h x hx (0 + 1)
    exact Subsingleton.elim (α := ((virtualBd B R h).obj ⟨{x}, isCompact_singleton⟩).X (0 + 1)) _ _
  intro y
  exact (ex y).1 (Subsingleton.elim (α := (HA.shiftComplex
    ((virtualBd B R h).obj ⟨{x}, isCompact_singleton⟩) 1).homology 0) _ _)

end Atlas

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end
