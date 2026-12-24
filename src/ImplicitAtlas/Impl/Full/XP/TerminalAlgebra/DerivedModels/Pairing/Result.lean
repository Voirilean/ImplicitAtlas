import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Bounded.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Shifts.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.HomIndependence.Result

/-!
# Naturality of the dual projection and the free comparison for `RHom` (Pardon §5.4)

Source: Pardon, arXiv:1309.2370v6, §5.4, (5.4.1)–(5.4.2) and Lemma A.9.12.

* `dualProjection_natural`: the projection from the derived dual to the dual of cohomology is
  natural for a map of complexes, any lift of it to the models up to homotopy, and a coefficient
  homomorphism.
* `freeHom_comparison`: a bounded above complex of free modules is its own K-projective model, a
  comparison `E → M[0]` induces a quasi-isomorphism on the Hom complexes, and the projected class
  of a chain map is its evaluation on cycles.
-/

noncomputable section

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR
open ImplicitAtlas.Full.DR.HomProduct

namespace ImplicitAtlas.Full.DR.Pairing

variable {R : Type} [CommRing R]

/-- Homotopic chain maps induce the same map on cohomology. -/
theorem homologyMap_eq_of_homotopic {P D : Cochains R} {f g : P ⟶ D} (h : Homotopic f g)
    (q : ℤ) : HomologicalComplex.homologyMap f q = HomologicalComplex.homologyMap g q := by
  obtain ⟨s, hs⟩ := h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (P.homologyπ q)) a
  have hf : ∀ k : P ⟶ D, HomologicalComplex.homologyMap k q (P.homologyπ q z) =
      D.homologyπ q (HomologicalComplex.cyclesMap k q z) := fun k =>
    congrArg (fun φ : P.cycles q ⟶ D.homology q => φ z)
      (HomologicalComplex.homologyπ_naturality k q)
  have hi : ∀ k : P ⟶ D, D.iCycles q (HomologicalComplex.cyclesMap k q z) =
      k.f q (P.iCycles q z) := fun k =>
    congrArg (fun φ : P.cycles q ⟶ D.X q => φ z) (HomologicalComplex.cyclesMap_i k q)
  change HomologicalComplex.homologyMap f q (P.homologyπ q z) =
    HomologicalComplex.homologyMap g q (P.homologyπ q z)
  rw [hf, hf, ← sub_eq_zero, ← map_sub, kernel_iff]
  refine ⟨s q (q - 1) (P.iCycles q z), ?_⟩
  have hz : P.d q (q + 1) (P.iCycles q z) = 0 :=
    congrArg (fun φ : P.cycles q ⟶ P.X (q + 1) => φ z) (P.iCycles_d q (q + 1))
  have t := hs q (P.iCycles q z)
  rw [hz, map_zero, add_zero] at t
  change f.f q (P.iCycles q z) - g.f q (P.iCycles q z) = _ at t
  rw [map_sub, hi, hi, t]

/-- Reading a coefficient in degree `d` is natural in the coefficient module. -/
theorem degreeRead_arrow {M N : ModuleCat.{0} R} (v : M ⟶ N) (d : ℤ)
    (t : (coefficientZero M).X (d + -d)) :
    degreeRead N d ((coefficientArrow v).f (d + -d) t) = v (degreeRead M d t) := by
  have h0 : d + -d = 0 := by omega
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom.hom
      (move (coefficientZero N) h0 ((coefficientArrow v).f (d + -d) t)) =
    v ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.hom
      (move (coefficientZero M) h0 t))
  rw [move_map]
  have h : (coefficientArrow v).f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ v := by
    unfold coefficientArrow
    rw [HomologicalComplex.single_map_f_self]
    simp
  exact congrArg (fun φ : (coefficientZero M).X 0 ⟶ N => φ (move (coefficientZero M) h0 t)) h

/-- **Pardon (5.4.1)**: naturality of the projection of the derived dual. -/
theorem dualProjection_natural (R : Type) [CommRing R] : DualProjectionNaturalStatement R := by
  intro C C' P Q a u hu M N v d x y
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((derivedDual P.source M).homologyπ (-d))) x
  obtain ⟨y', rfl⟩ := (modelCohomology Q d).surjective y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (Q.source.homologyπ d)) y'
  have hx : HomologicalComplex.homologyMap (derivedHomMap u (coefficientArrow v)) (-d)
        ((derivedDual P.source M).homologyπ (-d) w) =
      (derivedDual Q.source N).homologyπ (-d)
        (HomologicalComplex.cyclesMap (derivedHomMap u (coefficientArrow v)) (-d) w) :=
    congrArg (fun φ : (derivedDual P.source M).cycles (-d) ⟶
        (derivedDual Q.source N).homology (-d) => φ w)
      (HomologicalComplex.homologyπ_naturality (derivedHomMap u (coefficientArrow v)) (-d))
  have ha : HomologicalComplex.homologyMap a d (modelCohomology Q d (Q.source.homologyπ d z)) =
      modelCohomology P d (P.source.homologyπ d (HomologicalComplex.cyclesMap u d z)) := by
    change HomologicalComplex.homologyMap a d
        (HomologicalComplex.homologyMap Q.toComplex d (Q.source.homologyπ d z)) =
      HomologicalComplex.homologyMap P.toComplex d
        (P.source.homologyπ d (HomologicalComplex.cyclesMap u d z))
    have h1 : P.source.homologyπ d (HomologicalComplex.cyclesMap u d z) =
        HomologicalComplex.homologyMap u d (Q.source.homologyπ d z) :=
      (congrArg (fun φ : Q.source.cycles d ⟶ P.source.homology d => φ z)
        (HomologicalComplex.homologyπ_naturality u d)).symm
    rw [h1]
    have h2 := congrArg
      (fun φ : Q.source.homology d ⟶ C.homology d => φ (Q.source.homologyπ d z))
      (homologyMap_eq_of_homotopic hu d)
    simp only [HomologicalComplex.homologyMap_comp] at h2
    exact h2.symm
  rw [hx, ha]
  change cohomologyProjection Q N d ((derivedDual Q.source N).homologyπ (-d)
        (HomologicalComplex.cyclesMap (derivedHomMap u (coefficientArrow v)) (-d) w))
      (modelCohomology Q d (Q.source.homologyπ d z)) =
    v (cohomologyProjection P M d ((derivedDual P.source M).homologyπ (-d) w)
      (modelCohomology P d (P.source.homologyπ d (HomologicalComplex.cyclesMap u d z))))
  rw [projection_formula, projection_formula]
  have hc : (derivedDual Q.source N).iCycles (-d)
        (HomologicalComplex.cyclesMap (derivedHomMap u (coefficientArrow v)) (-d) w) =
      action u (coefficientArrow v) (-d) ((derivedDual P.source M).iCycles (-d) w) :=
    congrArg (fun φ : (derivedDual P.source M).cycles (-d) ⟶ (derivedDual Q.source N).X (-d) =>
      φ w) (HomologicalComplex.cyclesMap_i (derivedHomMap u (coefficientArrow v)) (-d))
  have hz : P.source.iCycles d (HomologicalComplex.cyclesMap u d z) =
      u.f d (Q.source.iCycles d z) :=
    congrArg (fun φ : Q.source.cycles d ⟶ P.source.X d => φ z)
      (HomologicalComplex.cyclesMap_i u d)
  rw [hc, hz]
  exact degreeRead_arrow v d _

/-- **Pardon (5.4.1)–(5.4.2)**: a bounded above free first argument computes `RHom`. -/
theorem freeHom_comparison (R : Type) [CommRing R] : FreeHomComparisonStatement R := by
  intro V C E M p e hV hp he
  have hk : isKProjective V := by
    refine Bounded.bounded_main R V hV.1 fun i => ?_
    haveI := hV.2 i
    exact Module.Projective.of_free
  refine ⟨hk, ?_⟩
  intro P
  refine ⟨fun q => ?_, fun d s => ?_⟩
  · have hb := KProjective.kProjectiveQuasiIsoStatement R V hk (HA.shiftMap e q)
      ((Shifts.shifts_main R).2.1 e q he)
    have hcomp : ∀ x : KHom V (HA.shiftComplex E q),
        HomologicalComplex.homologyMap (derivedHomMap (𝟙 V) e) q (shiftEquiv V E q x) =
          shiftEquiv V (coefficientZero M) q (KHom.comp x (KHom.mk (HA.shiftMap e q))) := by
      intro x
      rw [HomIndependence.naturality R (𝟙 V) e q x]
      obtain ⟨f, rfl⟩ := KHom.exists_rep x
      simp only [KHom.comp_mk, Category.id_comp]
    have hfun : (fun y => HomologicalComplex.homologyMap (derivedHomMap (𝟙 V) e) q y) =
        (shiftEquiv V (coefficientZero M) q) ∘
          (fun x => KHom.comp x (KHom.mk (HA.shiftMap e q))) ∘ (shiftEquiv V E q).symm := by
      funext y
      obtain ⟨x, rfl⟩ := (shiftEquiv V E q).surjective y
      simp only [Function.comp_apply, Equiv.symm_apply_apply, hcomp]
    change Function.Bijective
      (fun y => HomologicalComplex.homologyMap (derivedHomMap (𝟙 V) e) q y)
    rw [hfun]
    exact (shiftEquiv V (coefficientZero M) q).bijective.comp
      (hb.comp (shiftEquiv V E q).symm.bijective)
  · intro x
    have hx : x = shiftEquiv V (coefficientZero M) (-d)
        (KHom.mk (s ≫ HA.shiftMap e (-d))) := by
      change HomologicalComplex.homologyMap (derivedHomMap (𝟙 V) e) (-d)
        (shiftEquiv V E (-d) (KHom.mk s)) = _
      rw [HomIndependence.naturality R (𝟙 V) e (-d) (KHom.mk s), KHom.comp_mk, KHom.comp_mk,
        Category.id_comp]
    have h1 : (derivedClassEquiv P M d).symm x = KHom.mk (s ≫ HA.shiftMap e (-d)) := by
      rw [hx]
      exact (shiftEquiv V (coefficientZero M) (-d)).symm_apply_apply _
    refine ⟨h1, fun z => ?_⟩
    change cohomologyProjection P M d x (modelCohomology P d (V.homologyπ d z)) = _
    unfold cohomologyProjection dualProjection
    rw [h1, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact onCohomology_π (readForm (s ≫ HA.shiftMap e (-d))) (read_closed _) z

/-- The statements of Pardon §5.4 (5.4.1)–(5.4.2) proved in this card. -/
theorem pairing_main (R : Type) [CommRing R] :
    DualProjectionNaturalStatement R ∧ FreeHomComparisonStatement R :=
  ⟨dualProjection_natural R, freeHom_comparison R⟩

end ImplicitAtlas.Full.DR.Pairing

end
