import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.ConeLift
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.ConeReflect
import ImplicitAtlas.Impl.Full.DR.ProjectiveModels.Basic

/-!
# K-projective models compute derived morphisms (Pardon, Lemma A.9.12)

Source: Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), Appendix A.9, proof of Lemma A.9.12 (pp. 133–135),
following Spaltenstein [Spa88]; and §5.4, (5.4.1)–(5.4.2) (p. 46).

Pardon computes `R Hom_{D(R)}(C, D) := Hom_{K(R)}(P, D)` using a K-projective resolution `P` of
the first argument, and shows that the result is independent of the resolution, and that
composition and functoriality in `D(R)` are well defined.  The two halves of the cone comparison
(lifting along a quasi-isomorphism out of a K-projective complex, and reflection of null-homotopy)
are proved in `ConeLift.lean` (`lift_chain_map`) and `ConeReflect.lean` (`reflect_null_chain`).
This file assembles them into the four statements of
`ImplicitAtlas.Specs.Full.DR.ProjectiveModels`:

* `kProjectiveQuasiIsoStatement` : post-composition with a quasi-isomorphism `s : Q → C` is a
  bijection `Hom_{K(R)}(P, Q) ≅ Hom_{K(R)}(P, C)` for K-projective `P`;
* `modelComparisonStatement` : two K-projective models of `C` are related by a unique morphism of
  `K(R)` over `C`, which is an isomorphism in `K(R)`;
* `derivedCompositionStatement` : derived morphisms have a unique composite;
* `derivedFunctorialityStatement` : chain maps give derived morphisms compatibly with composition,
  and quasi-isomorphisms become invertible.

The invertibility of the change-of-model morphism and the invertibility of quasi-isomorphisms are
both obtained from the injectivity half of the bijection, so no separate homotopy-equivalence
lemma is needed.
-/

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

noncomputable section

namespace ImplicitAtlas.Full.DR.KProjective

variable {R : Type} [CommRing R]

/-! ### The cone comparison on homotopy classes -/

/-- **Lifting along a quasi-isomorphism** (Pardon A.9.12, Spaltenstein): for K-projective `P` and a
quasi-isomorphism `s : Q → C`, every homotopy class `P → C` is the composite of a homotopy class
`φ : P → Q` with `s`.  This is the surjectivity in `KProjectiveQuasiIsoStatement`; it is
`lift_chain_map` passed to homotopy classes. -/
theorem comp_quasiIso_surjective {P Q C : Cochains R} (hP : isKProjective P) (s : Q ⟶ C)
    (hs : HA.isQuasiIso s) (f : KHom P C) : ∃ φ : KHom P Q, KHom.comp φ (KHom.mk s) = f := by
  obtain ⟨f₀, rfl⟩ := KHom.exists_rep f
  obtain ⟨g, hg⟩ := lift_chain_map hP s hs f₀
  refine ⟨KHom.mk g, ?_⟩
  rw [KHom.comp_mk, KHom.mk_eq_mk.2 hg]

/-- **Post-composition with a quasi-isomorphism reflects equality of homotopy classes** (Pardon
A.9.12): for K-projective `P` and a quasi-isomorphism `s : Q → C`, if `φ ≫ s = ψ ≫ s` in
`Hom_{K(R)}` then `φ = ψ`.  This is the injectivity in `KProjectiveQuasiIsoStatement`; it is
`reflect_null_chain` applied to the difference of representatives. -/
theorem comp_quasiIso_injective {P Q C : Cochains R} (hP : isKProjective P) (s : Q ⟶ C)
    (hs : HA.isQuasiIso s) {φ ψ : KHom P Q}
    (h : KHom.comp φ (KHom.mk s) = KHom.comp ψ (KHom.mk s)) : φ = ψ := by
  obtain ⟨g, rfl⟩ := KHom.exists_rep φ
  obtain ⟨g', rfl⟩ := KHom.exists_rep ψ
  rw [KHom.comp_mk, KHom.comp_mk, KHom.mk_eq_mk] at h
  have h' : nullChain ((g - g') ≫ s) := by
    rw [Preadditive.sub_comp]
    exact h
  exact KHom.mk_eq_mk.2 (reflect_null_chain hP s hs (g - g') h')

/-- The lift of a homotopy class along a quasi-isomorphism is unique. -/
theorem comp_quasiIso_unique {P Q C : Cochains R} (hP : isKProjective P) (s : Q ⟶ C)
    (hs : HA.isQuasiIso s) {f : KHom P C} {φ ψ : KHom P Q} (hφ : KHom.comp φ (KHom.mk s) = f)
    (hψ : KHom.comp ψ (KHom.mk s) = f) : φ = ψ :=
  comp_quasiIso_injective hP s hs (hφ.trans hψ.symm)

/-- **Pardon A.9.12**: for K-projective `P` and a quasi-isomorphism `s : Q → C`, post-composition
with `s` is a bijection `Hom_{K(R)}(P, Q) ≅ Hom_{K(R)}(P, C)`. -/
theorem kProjectiveQuasiIsoStatement (R : Type) [CommRing R] : KProjectiveQuasiIsoStatement R := by
  intro P hP Q C s hs
  exact ⟨fun _ _ h => comp_quasiIso_injective hP s hs h, fun f => comp_quasiIso_surjective hP s hs f⟩

/-! ### Change of model -/

/-- **Change of model** (Pardon A.9.12): two K-projective models `P, P'` of `C` are related by a
unique morphism `φ : P → P'` of `K(R)` over `C`, and `φ` is an isomorphism in `K(R)`: the
transport `ψ : P' → P` in the other direction is its two-sided inverse, since both composites are
morphisms `P → P` (resp. `P' → P'`) over `C`, hence equal to the identity by injectivity of
post-composition with the replacement map. -/
theorem modelComparisonStatement (R : Type) [CommRing R] : ModelComparisonStatement R := by
  intro C P P'
  have hs : HA.isQuasiIso P.toComplex := P.quasi
  have hs' : HA.isQuasiIso P'.toComplex := P'.quasi
  obtain ⟨φ, hφ⟩ := comp_quasiIso_surjective P.kProjective P'.toComplex hs' (KHom.mk P.toComplex)
  refine ⟨⟨φ, hφ, fun b hb => comp_quasiIso_unique P.kProjective P'.toComplex hs' hb hφ⟩, ?_⟩
  intro a ha
  have ha' : KHom.comp a (KHom.mk P'.toComplex) = KHom.mk P.toComplex := ha
  obtain ⟨ψ, hψ⟩ := comp_quasiIso_surjective P'.kProjective P.toComplex hs (KHom.mk P'.toComplex)
  refine ⟨ψ, ?_, ?_⟩
  · have e1 : KHom.comp (KHom.comp a ψ) (KHom.mk P.toComplex) = KHom.mk P.toComplex := by
      rw [KHom.comp_assoc, hψ, ha']
    exact comp_quasiIso_injective P.kProjective P.toComplex hs
      (e1.trans (KHom.id_comp (KHom.mk P.toComplex)).symm)
  · have e2 : KHom.comp (KHom.comp ψ a) (KHom.mk P'.toComplex) = KHom.mk P'.toComplex := by
      rw [KHom.comp_assoc, ha', hψ]
    exact comp_quasiIso_injective P'.kProjective P'.toComplex hs'
      (e2.trans (KHom.id_comp (KHom.mk P'.toComplex)).symm)

/-! ### Composition and functoriality in `D(R)` -/

/-- **Composition in `D(R)`** (Pardon A.9.12): derived morphisms `f : C → C'` and `g : C' → C''`
have a unique composite `h : C → C''`, namely `φ ≫ g` for the unique lift `φ` of `f` along the
replacement `P' → C'`. -/
theorem derivedCompositionStatement (R : Type) [CommRing R] : DerivedCompositionStatement R := by
  intro C C' C'' P P' f g
  obtain ⟨φ, hφ⟩ := comp_quasiIso_surjective P.kProjective P'.toComplex P'.quasi f
  refine ⟨KHom.comp φ g, ⟨φ, hφ, rfl⟩, ?_⟩
  intro h hh
  obtain ⟨ψ, hψ, hψg⟩ := (hh : ∃ ψ : KHom P.source P'.source,
    KHom.comp ψ (KHom.mk P'.toComplex) = f ∧ KHom.comp ψ g = h)
  have : ψ = φ := comp_quasiIso_unique P.kProjective P'.toComplex P'.quasi hψ hφ
  subst this
  exact hψg.symm

/-- **Functoriality** (Pardon A.9.12): chain maps give derived morphisms compatibly with
composition, and quasi-isomorphisms become invertible in `D(R)`.  For a quasi-isomorphism
`u : C → C'`, the inverse of `derivedOfMap P u` is the lift `w` of the replacement `P' → C'`
along `u`. -/
theorem derivedFunctorialityStatement (R : Type) [CommRing R] : DerivedFunctorialityStatement R := by
  constructor
  · intro C C' C'' P P' u v
    obtain ⟨φ, hφ⟩ :=
      comp_quasiIso_surjective P.kProjective P'.toComplex P'.quasi (KHom.mk (P.toComplex ≫ u))
    refine ⟨φ, hφ, ?_⟩
    show KHom.comp φ (KHom.mk (P'.toComplex ≫ v)) = KHom.mk (P.toComplex ≫ (u ≫ v))
    rw [← KHom.comp_mk P'.toComplex v, ← KHom.comp_assoc φ (KHom.mk P'.toComplex) (KHom.mk v),
      hφ, KHom.comp_mk (P.toComplex ≫ u) v, Category.assoc]
  · intro C C' P P' u hu
    obtain ⟨w, hw⟩ := comp_quasiIso_surjective P'.kProjective u hu (KHom.mk P'.toComplex)
    obtain ⟨φ₁, hφ₁⟩ :=
      comp_quasiIso_surjective P.kProjective P'.toComplex P'.quasi (KHom.mk (P.toComplex ≫ u))
    obtain ⟨φ₂, hφ₂⟩ := comp_quasiIso_surjective P'.kProjective P.toComplex P.quasi w
    refine ⟨w, ⟨φ₁, hφ₁, ?_⟩, ⟨φ₂, hφ₂, ?_⟩⟩
    · show KHom.comp φ₁ w = KHom.mk (P.toComplex ≫ (𝟙 C))
      rw [← KHom.comp_mk P.toComplex (𝟙 C), KHom.comp_id]
      apply comp_quasiIso_injective P.kProjective u hu
      rw [KHom.comp_assoc, hw, hφ₁, KHom.comp_mk]
    · show KHom.comp φ₂ (KHom.mk (P.toComplex ≫ u)) = KHom.mk (P'.toComplex ≫ (𝟙 C'))
      rw [← KHom.comp_mk P'.toComplex (𝟙 C'), KHom.comp_id, ← KHom.comp_mk P.toComplex u,
        ← KHom.comp_assoc φ₂ (KHom.mk P.toComplex) (KHom.mk u), hφ₂, hw]

/-- The main theorem of the K-projective model card: the four statements of
`ImplicitAtlas.Specs.Full.DR.ProjectiveModels` on K-projective models (Pardon A.9.12). -/
theorem kproj_main (R : Type) [CommRing R] :
    KProjectiveQuasiIsoStatement R ∧ ModelComparisonStatement R ∧ DerivedCompositionStatement R ∧
      DerivedFunctorialityStatement R :=
  ⟨kProjectiveQuasiIsoStatement R, modelComparisonStatement R, derivedCompositionStatement R,
    derivedFunctorialityStatement R⟩

end ImplicitAtlas.Full.DR.KProjective
end
