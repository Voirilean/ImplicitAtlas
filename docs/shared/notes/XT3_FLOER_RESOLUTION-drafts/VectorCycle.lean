import ImplicitAtlas.Specs.Full.FA.ResolutionChainData
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass

/-!
The fundamental cycles `[E_α]` of Definition 7.5.3 (iii) (Pardon, arXiv:1309.2370v6).  A cycle
representing the class of Definition 4.2.4 exists, and choosing it as a function of the label
`(Γ_α, E_α, ρ_α)` alone makes the collection invariant under any action preserving labels.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionExistence

open CategoryTheory ImplicitAtlas.Full ImplicitAtlas.Full.VA

/-- A degree zero cycle of `C_•(E;A)_I` representing the fundamental class exists. -/
theorem exists_vectorCycle (R : Type) [CommRing R] {ι : Type} [DecidableEq ι]
    (L : GA.Labels.{0, 0} ι) (I : Finset ι) (hu : GA.UnitsAt L R) :
    Nonempty (AugmentedFlow.VectorCycle R L I) := by
  obtain ⟨x, hx, -⟩ :=
    ((ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass R ι L I) hu).1
  obtain ⟨c, hc⟩ :=
    (ModuleCat.epi_iff_surjective ((vectorChains R L I).homologyπ (GA.dimE L I))).mp
      inferInstance x
  have hcast : ∀ {a b : ℤ} (h : a = b) (h' : b = a) (w : (vectorMinus R L I).X a),
      HA.castX (vectorMinus R L I) h' (HA.castX (vectorMinus R L I) h w) = w := by
    intro a b h h' w
    subst h
    simp [HA.castX]
  set y : (vectorChains R L I).X (GA.dimE L I) :=
    ((vectorChains R L I).iCycles (GA.dimE L I)).hom c with hy
  set z : (vectorMinus R L I).X ((GA.dimE L I : ℤ) - (GA.dimE L I : ℤ)) :=
    (vectorMinusIso R L I (GA.dimE L I)).inv.hom y with hz
  have hback : (vectorMinusIso R L I (GA.dimE L I)).hom.hom z = y := by
    rw [hz]
    exact (vectorMinusIso R L I (GA.dimE L I)).inv_hom_id_apply y
  have h0 : (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) = 0 := by omega
  refine ⟨⟨HA.castX (vectorMinus R L I) h0 z, ?_, ⟨c, ?_, ?_⟩⟩⟩
  · have h1 : (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) + 1 = 1 := by omega
    rw [HA.castX_d (vectorMinus R L I) h0 h1 z]
    have hdz : ((vectorMinus R L I).d ((GA.dimE L I : ℤ) - (GA.dimE L I : ℤ))
        ((GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) + 1)).hom z = 0 := by
      by_cases hd : GA.dimE L I = 0
      · have hzero := vectorMinus_zero R L I
          ((GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) + 1) (by omega)
        rw [hzero.eq_of_tgt ((vectorMinus R L I).d ((GA.dimE L I : ℤ) - (GA.dimE L I : ℤ))
          ((GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) + 1)) 0]
        rfl
      · have hj : (ImplicitAtlas.chainIndex (GA.dimE L I : ℤ)).f (GA.dimE L I - 1) =
            (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ) + 1 := by
          change (GA.dimE L I : ℤ) - ((GA.dimE L I - 1 : ℕ) : ℤ) = _
          omega
        have e1 := HomologicalComplex.extend_d_eq (vectorChains R L I)
          (ImplicitAtlas.chainIndex (GA.dimE L I : ℤ)) (i := GA.dimE L I)
          (j := GA.dimE L I - 1) (i' := (GA.dimE L I : ℤ) - (GA.dimE L I : ℤ)) rfl hj
        change ((((vectorChains R L I).extend
          (ImplicitAtlas.chainIndex (GA.dimE L I : ℤ))).d _ _).hom z) = 0
        rw [e1]
        have e3 : ((vectorChains R L I).d (GA.dimE L I) (GA.dimE L I - 1)).hom y = 0 := by
          exact congrArg (fun f => f.hom c)
            ((vectorChains R L I).iCycles_d (GA.dimE L I) (GA.dimE L I - 1))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        erw [hback, e3, map_zero]
    rw [hdz, map_zero]
  · rw [hcast h0]
    exact hback.symm
  · rw [hc]
    exact hx

/-- The chosen fundamental cycle of the obstruction space of one label. -/
def chosenVectorCycle (R : Type) [CommRing R] (l : IndexLabel)
    (hu : GA.UnitsAt (Resolution.unitLabels l) R) :
    AugmentedFlow.VectorCycle R (Resolution.unitLabels l) Finset.univ :=
  Classical.choice (exists_vectorCycle R (Resolution.unitLabels l) Finset.univ hu)

/-- The choice depends on the label only. -/
theorem chosenVectorCycle_heq (R : Type) [CommRing R] {l l' : IndexLabel} (h : l = l')
    (hu : GA.UnitsAt (Resolution.unitLabels l) R)
    (hu' : GA.UnitsAt (Resolution.unitLabels l') R) :
    HEq (chosenVectorCycle R l hu).val (chosenVectorCycle R l' hu').val := by
  subst h
  rfl

end ImplicitAtlas.Full.FA.ResolutionExistence
