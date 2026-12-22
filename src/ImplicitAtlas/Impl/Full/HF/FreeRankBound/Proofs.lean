import ImplicitAtlas.Specs.Full.HF.FreeRankBound

/-! Pardon, Lemmas 10.8.2 and 10.8.1, finite versions. -/
noncomputable section
namespace ImplicitAtlas.Full.HF

theorem injectionRankBound_holds (R : Type*) [CommRing R] [Nontrivial R] :
    injectionRankBound R :=
  fun _ _ f hf => le_of_fin_injective R f hf

variable {R M N : Type*} [CommRing R] [Nontrivial R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Convert any finite basis to the coordinates of the locked statements. -/
def finiteRankCoordinates (b : Basis ι R M) : M ≃ₗ[R] (Fin (Fintype.card ι) → R) :=
  (b.reindex (Fintype.equivFin ι)).equivFun

/-- Lemma 10.8.2 with arbitrary finite basis labels. -/
theorem injectionRankBound_basis (b : Basis ι R M) (c : Basis κ R N)
    (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Fintype.card ι ≤ Fintype.card κ := by
  let e := finiteRankCoordinates b
  let g := finiteRankCoordinates c
  exact injectionRankBound_holds R _ _
    (g.toLinearMap.comp (f.comp e.symm.toLinearMap))
    (g.injective.comp (hf.comp e.symm.injective))

omit [Nontrivial R] in
/-- A free target admits a lift to cycles, hence an injection into chains.
This splits only the given surjection from cycles, never the differential. -/
theorem cyclesSection {h : ℕ} (d : M →ₗ[R] M)
    (q : LinearMap.ker d →ₗ[R] (Fin h → R)) (hq : Function.Surjective q) :
    ∃ s : (Fin h → R) →ₗ[R] M, Function.Injective s ∧ ∀ x, d (s x) = 0 := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property q LinearMap.id hq
  have hleft : Function.LeftInverse q t := fun x => DFunLike.congr_fun ht x
  exact ⟨(LinearMap.ker d).subtype.comp t,
    Subtype.val_injective.comp hleft.injective, fun x => (t x).property⟩

/-- Lemma 10.8.1 in the prescribed presentation. -/
theorem homologyRankBound_holds (R : Type*) [CommRing R] [Nontrivial R] :
    homologyRankBound R := by
  intro m h d _hd q hq _hker
  obtain ⟨s, hs, _⟩ := cyclesSection d q hq
  exact injectionRankBound_holds R h m s hs

/-- Lemma 10.8.1 for the quotient itself and any two finite bases. -/
theorem homologyRankBound_basis (d : M →ₗ[R] M) (hd : ∀ x, d (d x) = 0)
    (b : Basis ι R M) (c : Basis κ R (differentialHomology d hd)) :
    Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨q, hq, _⟩ := (differentialHomology_equiv_iff d hd).mp
    ⟨finiteRankCoordinates c⟩
  obtain ⟨s, hs, _⟩ := cyclesSection d q hq
  let e := finiteRankCoordinates b
  exact injectionRankBound_holds R _ _ (e.toLinearMap.comp s) (e.injective.comp hs)

/-- Inequality (10.7.6) for total finite free modules. -/
theorem differentialHomology_finrank_le (d : M →ₗ[R] M) (hd : ∀ x, d (d x) = 0)
    (b : Basis ι R M) (c : Basis κ R (differentialHomology d hd)) :
    Module.finrank R (differentialHomology d hd) ≤ Module.finrank R M := by
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c]
  exact homologyRankBound_basis d hd b c

end ImplicitAtlas.Full.HF
end
