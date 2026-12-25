import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# Lemma A.6.3(i): the support system vanishes on the empty set

`(supportSet R m X).obj ∅` is the regraded complex of the pair `(X, X)`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace ImplicitAtlas.Full.HA

theorem isZero_singularPair_compl_empty (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :
    IsZero (singularPair R (∅ᶜ : Set X)) := by
  haveI : Epi (subspaceChain R (∅ᶜ : Set X)) := by
    have hiso : IsIso (show TopCat.of ↥(∅ᶜ : Set X) ⟶ TopCat.of X from
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(∅ᶜ : Set X), X))) :=
      ⟨⟨(⟨fun x => ⟨x, fun h => h⟩, continuous_id.subtype_mk (fun _ h => h)⟩ :
        C(X, ↥(∅ᶜ : Set X))), rfl, rfl⟩⟩
    have : IsIso (subspaceChain R (∅ᶜ : Set X)) :=
      Functor.map_isIso (singularFunctor R) _
    infer_instance
  exact IsZero.of_epi_eq_zero (cokernel.π (subspaceChain R (∅ᶜ : Set X)))
    (cokernel.π_of_epi (subspaceChain R (∅ᶜ : Set X)))

/-- **Lemma A.6.3(i).** -/
theorem chain_empty_acyclic (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    SupportEmptyAcyclic R m X := by
  haveI : (regradeFunctor R m).PreservesZeroMorphisms := by
    unfold regradeFunctor
    infer_instance
  have h : IsZero ((regradeFunctor R m).obj (singularPair R (∅ᶜ : Set X))) :=
    (regradeFunctor R m).map_isZero (isZero_singularPair_compl_empty R X)
  intro q z _
  have hq : IsZero (((regradeFunctor R m).obj (singularPair R (∅ᶜ : Set X))).X q) :=
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q).map_isZero h
  have h1 : 𝟙 (((regradeFunctor R m).obj (singularPair R (∅ᶜ : Set X))).X q) = 0 := hq.eq_of_src _ _
  have hz : z = 0 := by
    have h2 := congrArg (fun f => f.hom z) h1
    simpa using h2
  exact ⟨0, by rw [hz]; exact map_zero _⟩

end ImplicitAtlas.Full.HA
