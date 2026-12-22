import Mathlib

/-! Pardon, §10.8. Finite free ranks for the application (10.7.4)–(10.7.6). -/
noncomputable section
namespace ImplicitAtlas.Full.HF

/-- Lemma 10.8.2 in finite coordinates. -/
def injectionRankBound (R : Type*) [CommRing R] [Nontrivial R] : Prop :=
  ∀ (a b : ℕ) (f : (Fin a → R) →ₗ[R] (Fin b → R)), Function.Injective f → a ≤ b

/-- Lemma 10.8.1 with a presentation of free homology by the cycle projection. -/
def homologyRankBound (R : Type*) [CommRing R] [Nontrivial R] : Prop :=
  ∀ (m h : ℕ) (d : (Fin m → R) →ₗ[R] (Fin m → R)),
    (∀ x, d (d x) = 0) →
    ∀ q : LinearMap.ker d →ₗ[R] (Fin h → R), Function.Surjective q →
    (∀ x : LinearMap.ker d, q x = 0 ↔ ∃ y, d y = x.val) → h ≤ m

variable {R M H : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup H] [Module R H]

/-- Image of the differential with codomain restricted to cycles. -/
def cycleBoundaries (d : M →ₗ[R] M) (hd : ∀ x, d (d x) = 0) :
    Submodule R (LinearMap.ker d) :=
  LinearMap.range (d.codRestrict (LinearMap.ker d) hd)

/-- Homology of the total square-zero operator of Lemma 10.8.1. -/
abbrev differentialHomology (d : M →ₗ[R] M) (hd : ∀ x, d (d x) = 0) :=
  (LinearMap.ker d) ⧸ cycleBoundaries d hd

theorem mem_cycleBoundaries_iff (d : M →ₗ[R] M) (hd : ∀ x, d (d x) = 0)
    (x : LinearMap.ker d) : x ∈ cycleBoundaries d hd ↔ ∃ y, d y = x.val := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- The presentation used by the coordinate statement is equivalent to an
isomorphism from the actual quotient, for any target module. -/
theorem differentialHomology_equiv_iff (d : M →ₗ[R] M) (hd : ∀ x, d (d x) = 0) :
    Nonempty (differentialHomology d hd ≃ₗ[R] H) ↔
      ∃ q : LinearMap.ker d →ₗ[R] H, Function.Surjective q ∧
        ∀ x : LinearMap.ker d, q x = 0 ↔ ∃ y, d y = x.val := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toLinearMap.comp (cycleBoundaries d hd).mkQ,
      e.surjective.comp (cycleBoundaries d hd).mkQ_surjective, ?_⟩
    intro x
    change e ((cycleBoundaries d hd).mkQ x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, ← mem_cycleBoundaries_iff d hd x]
    exact Submodule.Quotient.mk_eq_zero _
  · rintro ⟨q, hq, hx⟩
    have he : cycleBoundaries d hd = LinearMap.ker q := by
      ext x
      exact (mem_cycleBoundaries_iff d hd x).trans (hx x).symm
    exact ⟨(Submodule.quotEquivOfEq _ _ he).trans (q.quotKerEquivOfSurjective hq)⟩

end ImplicitAtlas.Full.HF
end
