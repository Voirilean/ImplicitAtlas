import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Support

/-! Pardon A.6.6, `N = ∅`: `H^i F•(X⁺) ≅ H_{n-i}(M, M ∖ X)`. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary

variable {R : Type} [CommRing R]

/-! ## The global cohomology -/

private theorem relIff (m : ℤ) : (ImplicitAtlas.chainIndex m).IsRelIff :=
  ⟨fun i j h => by
    have h' : m - (i : ℤ) + 1 = m - (j : ℤ) := h
    show j + 1 = i
    omega⟩

/-- Raising the top cochain degree by one shifts the homology degree by one. -/
theorem regradeShift (K : ChainComplex (ModuleCat.{0} R) ℕ) (m m' q q' : ℤ)
    (hm : m' = m + 1) (hq : q' = q + 1) :
    Nonempty (((regradeFunctor R m).obj K).homology q ≅
      ((regradeFunctor R m').obj K).homology q') := by
  subst hm hq
  haveI := relIff m
  haveI := relIff (m + 1)
  by_cases h : q ≤ m
  · have e1 : (ImplicitAtlas.chainIndex m).f (m - q).toNat = q := by
      change m - ((m - q).toNat : ℤ) = q
      omega
    have e2 : (ImplicitAtlas.chainIndex (m + 1)).f (m - q).toNat = q + 1 := by
      change m + 1 - ((m - q).toNat : ℤ) = q + 1
      omega
    exact ⟨K.extendHomologyIso (ImplicitAtlas.chainIndex m) e1 ≪≫
      (K.extendHomologyIso (ImplicitAtlas.chainIndex (m + 1)) e2).symm⟩
  · have h1 : IsZero (((regradeFunctor R m).obj K).homology q) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (regrade_isZero_of_lt R m q K (by omega))
    have h2 : IsZero (((regradeFunctor R (m + 1)).obj K).homology (q + 1)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _
        (regrade_isZero_of_lt R (m + 1) (q + 1) K (by omega))
    exact ⟨h1.iso h2⟩

/-- The inclusion of the target into the cone of a map from the zero complex is invertible. -/
theorem coneIncl_isIso {A B : ComplexOf R} (u : A ⟶ B) (hA : IsZero A) : IsIso (coneIncl u) := by
  haveI : ∀ m, IsIso ((coneIncl u).f m) := fun m => by
    have hz : IsZero (A.X (m + 1)) :=
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) (m + 1)).map_isZero hA
    have hs : Subsingleton ↥(A.X (m + 1)) := ⟨fun a b => by
      have t : (𝟙 (A.X (m + 1)) : A.X (m + 1) ⟶ A.X (m + 1)) = 0 := hz.eq_of_src _ _
      have ta : a = 0 := ConcreteCategory.congr_hom t a
      have tb : b = 0 := ConcreteCategory.congr_hom t b
      rw [ta, tb]⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · change ((0 : ↥(A.X (m + 1))), x) = ((0 : ↥(A.X (m + 1))), y) at h
      exact (Prod.ext_iff.mp h).2
    · obtain ⟨a, b⟩ := (z : ↥(A.X (m + 1)) × ↥(B.X m))
      refine ⟨b, ?_⟩
      change ((0 : ↥(A.X (m + 1))), b) = (a, b)
      rw [Subsingleton.elim a 0]
  exact HomologicalComplex.Hom.isIso_of_components _

variable {M : Type} [TopologicalSpace M]

theorem source_isZero (X : Set M) (m : ℤ) (K : KSet (OnePoint ↥X)) :
    IsZero ((supportPairK R m (reliefSourceFamily X (∅ : Set M))).obj K) := by
  have h : ((reliefSourceFamily X (∅ : Set M)).set K)ᶜ = (∅ᶜ : Set ↥(∅ : Set M)) := by
    ext x
    exact absurd x.2 (Set.not_mem_empty _)
  have hz : IsZero (singularPair R ((reliefSourceFamily X (∅ : Set M)).set K)ᶜ) := by
    rw [h]
    exact isZero_singularPair_compl_empty R _
  haveI : (regradeFunctor R m).PreservesZeroMorphisms := by
    unfold regradeFunctor
    infer_instance
  exact (regradeFunctor R m).map_isZero hz

theorem global_iso (n : ℕ) (X : Set M) (i : ℤ) :
    Nonempty (reliefGlobal R n X (∅ : Set M) i ≅
      ((regradeFunctor R (n : ℤ)).obj (singularPair R Xᶜ)).homology i) := by
  let u := (reliefArrow R n X (∅ : Set M)).app ⟨Set.univ, isCompact_univ⟩
  haveI : IsIso (coneIncl u) := coneIncl_isIso u (source_isZero X ((n : ℤ) - 1) _)
  have hX : onePointClosure X (⟨Set.univ, isCompact_univ⟩ : KSet (OnePoint ↥X)) = X := by
    simp [onePointClosure]
  obtain ⟨e3⟩ := regradeShift (singularPair R (onePointClosure X
    (⟨Set.univ, isCompact_univ⟩ : KSet (OnePoint ↥X)))ᶜ) ((n : ℤ) - 1) (n : ℤ) (i + -1) i
    (by omega) (by omega)
  have e4 : ((regradeFunctor R (n : ℤ)).obj (singularPair R (onePointClosure X
        (⟨Set.univ, isCompact_univ⟩ : KSet (OnePoint ↥X)))ᶜ)).homology i ≅
      ((regradeFunctor R (n : ℤ)).obj (singularPair R Xᶜ)).homology i := eqToIso (by rw [hX])
  exact ⟨ImplicitAtlas.Full.XP.ReliefStalks.shiftHomologyIso (cone u) (-1) (shiftSign_neg_one R) i ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) (i + -1)).mapIso
      (asIso (coneIncl u))).symm ≪≫ e3 ≪≫ e4⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.NoBoundary
