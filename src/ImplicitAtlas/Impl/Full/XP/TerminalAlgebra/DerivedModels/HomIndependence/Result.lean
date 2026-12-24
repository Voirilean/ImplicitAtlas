import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.Result

/-!
# Independence of the derived Hom from the K-projective model (Pardon, Lemma A.9.12, (A.9.11))

Source: Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), Appendix A.9.

The derived Hom is the complex `Hom•(P, D)` for a K-projective model `P` of the first argument.
Its cohomology in degree `q` is identified with `Hom_{K(R)}(P, D[q])` by
`HomProduct.shiftEquiv`.  We prove:

* `naturality`: under this identification, the map induced by `derivedHomMap u v` is
  precomposition with `u` and postcomposition with `v[q]`;
* `independence`: two models of `C` are related by a chain map over `C`; any such map induces a
  quasi-isomorphism of Hom complexes (it is a homotopy equivalence), and the induced maps on
  cohomology do not depend on the chosen lift (all lifts are homotopic).

The main theorem is `homotopy_main`.
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR ImplicitAtlas.Full.DR.HomProduct

noncomputable section

namespace ImplicitAtlas.Full.DR.HomIndependence

variable {R : Type} [CommRing R]

/-- On representatives, `derivedHomMap u v` sends the cycle of `f : P → D[q]` to the cycle of
`u ≫ f ≫ v[q]`. -/
theorem cyclesMap_cycle {P P' D D' : Cochains R} (u : P' ⟶ P) (v : D ⟶ D') (q : ℤ)
    (f : P ⟶ HA.shiftComplex D q) :
    HomologicalComplex.cyclesMap (derivedHomMap u v) q (cycle f) =
      cycle ((u ≫ f) ≫ HA.shiftMap v q) := by
  apply (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((derivedHomComplex P' D').iCycles q))
  rw [cycle_spec]
  have h := congrArg (fun g : (derivedHomComplex P D).cycles q ⟶ (derivedHomComplex P' D').X q =>
    g (cycle f)) (HomologicalComplex.cyclesMap_i (derivedHomMap u v) q)
  change (derivedHomComplex P' D').iCycles q
      (HomologicalComplex.cyclesMap (derivedHomMap u v) q (cycle f)) =
    (derivedHomMap u v).f q ((derivedHomComplex P D).iCycles q (cycle f)) at h
  rw [h, cycle_spec]
  rfl

/-- Naturality of `shiftEquiv`: pre- and postcomposition on the Hom complex correspond to the
composition of homotopy classes. -/
theorem naturality (R : Type) [CommRing R] : HomShiftNaturalityStatement R := by
  intro P P' D D' u v q x
  obtain ⟨f, rfl⟩ := KHom.exists_rep x
  change HomologicalComplex.homologyMap (derivedHomMap u v) q
      ((derivedHomComplex P D).homologyπ q (cycle f)) =
    (derivedHomComplex P' D').homologyπ q (cycle ((u ≫ f) ≫ HA.shiftMap v q))
  rw [← cyclesMap_cycle]
  exact congrArg
    (fun g : (derivedHomComplex P D).cycles q ⟶ (derivedHomComplex P' D').homology q => g (cycle f))
    (HomologicalComplex.homologyπ_naturality (derivedHomMap u v) q)

/-- Precomposition with a chain map `u` on the Hom complex is precomposition with its homotopy
class. -/
theorem precomp_apply {P Q : Cochains R} (D : Cochains R) (u : P ⟶ Q) (q : ℤ)
    (x : KHom Q (HA.shiftComplex D q)) :
    HomologicalComplex.homologyMap (derivedHomMap u (𝟙 D)) q (shiftEquiv Q D q x) =
      shiftEquiv P D q (KHom.comp (KHom.mk u) x) := by
  rw [naturality R u (𝟙 D) q x, HA.shiftMap_id, KHom.comp_id]

/-- **Independence of the model** (Pardon A.9.12): models of `C` are comparable over `C`, every
comparison induces a quasi-isomorphism of Hom complexes, and the induced identification on
cohomology does not depend on the choice of the lift. -/
theorem independence (R : Type) [CommRing R] : HomModelIndependenceStatement R := by
  intro C D P Q
  have hcomp := KProjective.modelComparisonStatement R C P Q
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hcomp.1
    obtain ⟨u, rfl⟩ := KHom.exists_rep φ
    exact ⟨u, hφ⟩
  · intro u hu q
    obtain ⟨ψ, h₁, h₂⟩ := hcomp.2 _ hu
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := (shiftEquiv Q.source D q).surjective a
      obtain ⟨y, rfl⟩ := (shiftEquiv Q.source D q).surjective b
      rw [precomp_apply, precomp_apply] at hab
      have h := congrArg (KHom.comp ψ) ((shiftEquiv P.source D q).injective hab)
      rw [← KHom.comp_assoc, ← KHom.comp_assoc, h₂, KHom.id_comp, KHom.id_comp] at h
      rw [h]
    · intro b
      obtain ⟨y, rfl⟩ := (shiftEquiv P.source D q).surjective b
      refine ⟨shiftEquiv Q.source D q (KHom.comp ψ y), ?_⟩
      rw [precomp_apply, ← KHom.comp_assoc, h₁, KHom.id_comp]
  · intro u v hu hv q
    have huv : KHom.mk u = KHom.mk v := by
      obtain ⟨φ, -, huniq⟩ := hcomp.1
      exact (huniq _ hu).trans (huniq _ hv).symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := (shiftEquiv Q.source D q).surjective a
    change HomologicalComplex.homologyMap (derivedHomMap u (𝟙 D)) q (shiftEquiv Q.source D q x) =
      HomologicalComplex.homologyMap (derivedHomMap v (𝟙 D)) q (shiftEquiv Q.source D q x)
    rw [precomp_apply, precomp_apply, huv]

/-- The main theorem of the card: independence of the derived Hom from the K-projective model and
naturality of the identification with homotopy classes. -/
theorem homotopy_main (R : Type) [CommRing R] :
    HomModelIndependenceStatement R ∧ HomShiftNaturalityStatement R :=
  ⟨independence R, naturality R⟩

end ImplicitAtlas.Full.DR.HomIndependence
end
