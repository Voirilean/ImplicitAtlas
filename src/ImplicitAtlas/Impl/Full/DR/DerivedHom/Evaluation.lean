import ImplicitAtlas.Impl.Full.DR.DerivedHom.Classes
/-! Def. 5.4.2. Restriction of a derived class to ordinary cohomology. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.DR
open HomProduct
variable {R : Type} [CommRing R] {C P : Cochains R} {d : ℤ} {M : ModuleCat.{0} R}

def coefficientZero (M : ModuleCat.{0} R) : Cochains R :=
  (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M

abbrev placed (M : ModuleCat.{0} R) (d : ℤ) := HA.shiftComplex (coefficientZero M) (-d)

def derivedClassEquiv (P : Model C) (M : ModuleCat.{0} R) (d : ℤ) :
    derivedHom P (placed M d) ≃ ↥((derivedHomComplex P.source (coefficientZero M)).homology (-d)) :=
  shiftEquiv P.source (coefficientZero M) (-d)

def degreeRead (M : ModuleCat.{0} R) (d : ℤ) : (placed M d).X d →ₗ[R] M :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.hom.comp
    (move (coefficientZero M) (show d + -d = 0 by omega))

theorem placed_d (M : ModuleCat.{0} R) (d a b : ℤ) (e : a+1 = b) : (placed M d).d a b = 0 := by
  subst b
  unfold placed coefficientZero
  rw [HA.shiftComplex_d, HomologicalComplex.single_obj_d, Limits.zero_comp]

def readForm (f : P ⟶ placed M d) : P.X d →ₗ[R] M := (degreeRead M d).comp (f.f d).hom

theorem read_closed (f : P ⟶ placed M d) : dualCycle P M d (readForm f) := by
  intro x
  change degreeRead M d (f.f d (P.d (d-1) d x)) = 0
  rw [← d_map f, placed_d _ _ _ _ (sub_add_cancel d 1)]
  exact map_zero _

theorem read_homotopic {f g : P ⟶ placed M d} (h : Homotopic f g) :
    dualBoundary P M d (readForm f - readForm g) := by
  obtain ⟨s,hs⟩ := h
  refine ⟨(degreeRead M d).comp (s (d+1) d), fun x => ?_⟩
  have t := hs d x
  rw [placed_d _ _ _ _ (sub_add_cancel d 1)] at t
  change f.f d x - g.f d x = 0 + s (d+1) d (P.d d (d+1) x) at t
  rw [zero_add] at t
  have u := congrArg (degreeRead M d) t
  rw [map_sub] at u
  exact u

theorem dualCycle_arrow {u : P.X d →ₗ[R] M} (hu : dualCycle P M d u) :
    P.d (d-1) d ≫ ModuleCat.ofHom u = 0 := ModuleCat.hom_ext (LinearMap.ext hu)

def onCohomology (u : P.X d →ₗ[R] M) (hu : dualCycle P M d u) : P.homology d →ₗ[R] M :=
  (P.homologyι d ≫ P.descOpcycles (ModuleCat.ofHom u) (d-1) (by simp)
    (dualCycle_arrow hu)).hom

theorem onCohomology_π (u : P.X d →ₗ[R] M) (hu : dualCycle P M d u) (z : P.cycles d) :
    onCohomology u hu (P.homologyπ d z) = u (P.iCycles d z) := by
  have h : P.homologyπ d ≫ P.homologyι d ≫ P.descOpcycles (ModuleCat.ofHom u) (d-1)
      (by simp) (dualCycle_arrow hu) = P.iCycles d ≫ ModuleCat.ofHom u := by
    rw [← Category.assoc, HomologicalComplex.homology_π_ι, Category.assoc,
      HomologicalComplex.p_descOpcycles]
  exact congrArg (fun f : P.cycles d ⟶ M => f z) h

theorem onCohomology_congr {u v : P.X d →ₗ[R] M} (hu : dualCycle P M d u)
    (hv : dualCycle P M d v) (h : dualBoundary P M d (u-v)) :
    onCohomology u hu = onCohomology v hv := by
  obtain ⟨w,hw⟩ := h
  apply LinearMap.ext; intro x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (P.homologyπ d)) x
  rw [onCohomology_π, onCohomology_π]
  apply sub_eq_zero.mp
  have hz : P.d d (d+1) (P.iCycles d z) = 0 :=
    congrArg (fun f : P.cycles d ⟶ P.X (d+1) => f z) (P.iCycles_d d (d+1))
  change (u-v) (P.iCycles d z) = 0
  rw [hw, hz, map_zero]

def classFunctional (P : Cochains R) (M : ModuleCat.{0} R) (d : ℤ) :
    KHom P (placed M d) → (P.homology d →ₗ[R] M) :=
  Quotient.lift (s := homotopySetoid P (placed M d))
    (fun f => onCohomology (readForm f) (read_closed f))
    (fun f g h => onCohomology_congr (read_closed f) (read_closed g) (read_homotopic h))

def modelCohomology (P : Model C) (d : ℤ) : P.source.homology d ≃ₗ[R] C.homology d :=
  LinearEquiv.ofBijective (HomologicalComplex.homologyMap P.toComplex d).hom (P.quasi d)

def dualProjection (P : Model C) (M : ModuleCat.{0} R) (d : ℤ)
    (f : derivedHom P (placed M d)) : C.homology d →ₗ[R] M :=
  (classFunctional P.source M d f).comp (modelCohomology P d).symm.toLinearMap

def cohomologyProjection (P : Model C) (M : ModuleCat.{0} R) (d : ℤ)
    (x : (derivedHomComplex P.source (coefficientZero M)).homology (-d)) :
    C.homology d →ₗ[R] M :=
  dualProjection P M d ((derivedClassEquiv P M d).symm x)


abbrev derivedDual (P : Cochains R) (M : ModuleCat.{0} R) := derivedHomComplex P (coefficientZero M)

theorem projection_formula (P : Model C) (d : ℤ) (M : ModuleCat.{0} R)
    (w : (derivedDual P.source M).cycles (-d)) (z : P.source.cycles d) :
    cohomologyProjection P M d ((derivedDual P.source M).homologyπ (-d) w)
      (modelCohomology P d (P.source.homologyπ d z)) =
    degreeRead M d (((derivedDual P.source M).iCycles (-d) w : HomFamily P.source
      (coefficientZero M) (-d)) d (P.source.iCycles d z)) := by
  let A := derivedDual P.source M
  let f : P.source ⟶ placed M d := ofCycle (P := P.source) (D := coefficientZero M) (q := -d) w
  have hf : cycle f = w := by
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (A.iCycles (-d)))
    rw [cycle_spec]; rfl
  have he : (derivedClassEquiv P M d).symm (A.homologyπ (-d) w) = KHom.mk f :=
    (derivedClassEquiv P M d).symm_apply_eq.mpr (congrArg (A.homologyπ (-d)) hf.symm)
  unfold cohomologyProjection dualProjection
  rw [he, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact onCohomology_π (readForm f) (read_closed f) z

theorem dual_ext (P : Model C) (d : ℤ) {f g : C.homology d →ₗ[R] M}
    (h : ∀ z, f (modelCohomology P d (P.source.homologyπ d z)) =
        g (modelCohomology P d (P.source.homologyπ d z))) : f = g := by
  apply LinearMap.ext; intro x
  obtain ⟨y,rfl⟩ := (modelCohomology P d).surjective x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (P.source.homologyπ d)) y
  exact h z

/-- Over a general ring only a linear projection to the ordinary dual is asserted. -/
def projectDerivedDual (P : Model C) (M : ModuleCat.{0} R) (d : ℤ) :
    (derivedDual P.source M).homology (-d) →ₗ[R] (C.homology d →ₗ[R] M) where
  toFun := cohomologyProjection P M d
  map_add' := by
    intro x y
    let A := derivedDual P.source M
    have s := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (A.homologyπ (-d)))
    obtain ⟨a,rfl⟩ := s x
    obtain ⟨b,rfl⟩ := s y
    apply dual_ext P d; intro z
    rw [← map_add, LinearMap.add_apply, projection_formula, projection_formula,
      projection_formula, map_add]
    exact map_add (degreeRead M d) _ _
  map_smul' := by
    intro r x
    let A := derivedDual P.source M
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (A.homologyπ (-d))) x
    apply dual_ext P d; intro z
    rw [← map_smul, RingHom.id_apply, LinearMap.smul_apply, projection_formula,
      projection_formula, map_smul]
    exact map_smul (degreeRead M d) _ _

end ImplicitAtlas.Full.DR
end
