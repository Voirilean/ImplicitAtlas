import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue.Flag
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue.Support
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology

open CategoryTheory
open scoped Classical DirectSum

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure

set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000

private theorem map_d {R : Type} [CommRing R] {A B : ComplexOf R}
    (f : A ⟶ B) (i j : ℤ) (w : A.X i) :
    (B.d i j).hom ((f.f i).hom w) = (f.f j).hom ((A.d i j).hom w) :=
  ConcreteCategory.congr_hom (f.comm i j) w

private theorem cast_cycle {R : Type} [CommRing R] {B C : ComplexOf R}
    (g : B ⟶ C) {i j : ℤ} (e0 : i = 0) (e1 : j = 1) (v : B.X i)
    (hv : (C.d i j).hom ((g.f i).hom v) = 0) :
    (C.d 0 1).hom ((g.f 0).hom ((B.XIsoOfEq e0).hom.hom v)) = 0 := by
  subst i
  subst j
  exact hv

private theorem cycle_at_zero {R : Type} [CommRing R] {A B C : ComplexOf R}
    (k i j : ℤ) (e0 : i - k = 0) (e1 : j - k = 1)
    (f : A ⟶ shiftCx k B) (g : B ⟶ C) (w : A.X i)
    (h : (g.f (j - k)).hom ((f.f j).hom ((A.d i j).hom w)) = 0) :
    ∃ z : C.cycles 0, (C.iCycles 0).hom z =
      (g.f 0).hom ((B.XIsoOfEq e0).hom.hom ((f.f i).hom w)) := by
  have hf := map_d f i j w
  change (B.d (i - k) (j - k)).hom ((f.f i).hom w) =
    (f.f j).hom ((A.d i j).hom w) at hf
  let v : B.X (i - k) := (f.f i).hom w
  have hv : (C.d (i - k) (j - k)).hom ((g.f (i - k)).hom v) = 0 := by
    rw [map_d]
    exact (congrArg (fun b => (g.f (j - k)).hom b) hf).trans h
  apply ImplicitAtlas.Full.HA.PureGluingProof.exists_cycle
  exact cast_cycle g e0 e1 v hv

theorem proved : ClosureStatement := by
  intro c t h u W _ β κ hβ p hp σ ht hc x hx
  let i := σ.monotone (Fin.zero_le (Fin.last p))
  have hn : ¬ IsTopPair (σ 0) (σ (Fin.last p)) := fun H => by
    have := H.1
    omega
  let f : flagValue (bdDiag (c.coh t)) σ ⟶
      shiftCx ((σ 0).codim : ℤ) (relV c.data t i) :=
    eqToHom (bdTerm_of_not c.data t i hn)
  let g := pointMap c t i x
  let Ψ := ((f ≫ AugmentedFlow.shiftMap g ((σ 0).codim : ℤ)).f (1 + (p : ℤ))).hom
  let a := ((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
    ⟨c.codim_top t h, c.codim_top t h⟩).symm).f 1).hom
      (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1
  have hz := flag_proved (bdDiag (c.coh t)) (c.top t h) p hp σ ht _ Ψ
    (fun τ j e l r y => support_proved c t h p σ ht hc hn x hx τ j e l r _ y)
    a β κ hβ
  exact cycle_at_zero ((σ 0).codim : ℤ) (0 + (p : ℤ)) (1 + (p : ℤ))
    (by omega) (by omega) f g (component (bdDiag (c.coh t)) 0 p σ β) hz

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue
