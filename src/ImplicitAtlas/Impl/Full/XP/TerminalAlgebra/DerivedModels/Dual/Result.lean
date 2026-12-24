import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Specs.Full.DR.RelativePairing

/-!
# Representatives of the derived dual, and duality over a field (Pardon §5.4, Remark 5.4.1)

A degree `d` chain map to `M` placed in degree `d` is the same as a closed linear form on `P^d`,
and homotopy of such maps is equality modulo boundaries.  Over a field every subspace has a
complement, so the projection from the derived dual to the dual of cohomology is bijective for
every model.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.DR.Dual
open ImplicitAtlas.Full.DR.HomProduct

variable {R : Type} [CommRing R] {P : Cochains R} {M : ModuleCat.{0} R} {d : ℤ}

/-- The inverse of `degreeRead`, in any degree equal to `d`. -/
def degreeWrite (M : ModuleCat.{0} R) (d i : ℤ) (h : i = d) : M →ₗ[R] (placed M d).X i :=
  (move (coefficientZero M) (show 0 = i + -d by omega)).comp
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom

theorem read_write (m : M) : degreeRead M d (degreeWrite M d d rfl m) = m := by
  show (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.hom
    (move (coefficientZero M) (show d + -d = 0 by omega)
      (move (coefficientZero M) (show 0 = d + -d by omega)
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom m))) = m
  rw [move_move, move_same]
  exact congrArg (fun f : M ⟶ M => f m)
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv_hom_id

theorem write_read (y : (placed M d).X d) : degreeWrite M d d rfl (degreeRead M d y) = y := by
  show move (coefficientZero M) (show 0 = d + -d by omega)
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.hom
        (move (coefficientZero M) (show d + -d = 0 by omega) y))) = y
  have h : ∀ w : (coefficientZero M).X 0,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.hom w) = w := fun w =>
    congrArg (fun f : (coefficientZero M).X 0 ⟶ (coefficientZero M).X 0 => f w)
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom_inv_id
  rw [h, move_move, move_same]

theorem placed_subsingleton (M : ModuleCat.{0} R) (d i : ℤ) (hi : i ≠ d) :
    Subsingleton ((placed M d).X i) := by
  have h : Limits.IsZero ((placed M d).X i) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M (i + -d) (by omega)
  have h0 : ∀ a : (placed M d).X i, a = 0 := fun a =>
    congrArg (fun f : (placed M d).X i ⟶ (placed M d).X i => f a) (h.eq_of_src (𝟙 _) 0)
  exact ⟨fun a b => by rw [h0 a, h0 b]⟩

/-- The components of the chain map determined by a form in degree `d`. -/
def component (u : P.X d →ₗ[R] M) (i : ℤ) : P.X i →ₗ[R] (placed M d).X i :=
  if h : i = d then (degreeWrite M d i h).comp (u.comp (move P h)) else 0

theorem component_self (u : P.X d →ₗ[R] M) (x : P.X d) :
    component u d x = degreeWrite M d d rfl (u x) := by
  unfold component
  rw [dif_pos rfl]
  rfl

theorem component_d (u : P.X d →ₗ[R] M) (hu : dualCycle P M d u) (i : ℤ) (x : P.X i) :
    component u (i+1) (P.d i (i+1) x) = 0 := by
  by_cases h : i+1 = d
  · subst h
    rw [component_self]
    have key : u (P.d i (i+1) x) = 0 := by
      have := hu (move P (show i = i+1-1 by omega) x)
      rwa [d_move] at this
    rw [key, map_zero]
  · unfold component
    rw [dif_neg h]
    rfl

def chainMap (u : P.X d →ₗ[R] M) (hu : dualCycle P M d u) : P ⟶ placed M d where
  f i := ModuleCat.ofHom (component u i)
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show (placed M d).d i (i+1) (component u i x) = component u (i+1) (P.d i (i+1) x)
    rw [placed_d M d i (i+1) rfl, component_d u hu]
    rfl

theorem read_chainMap (u : P.X d →ₗ[R] M) (hu : dualCycle P M d u) :
    readForm (chainMap u hu) = u := by
  apply LinearMap.ext
  intro x
  show degreeRead M d (component u d x) = u x
  rw [component_self, read_write]

theorem homotopic_of_boundary (f g : P ⟶ placed M d)
    (h : dualBoundary P M d (readForm f - readForm g)) : Homotopic f g := by
  obtain ⟨v, hv⟩ := h
  let s : ∀ i j : ℤ, P.X i →ₗ[R] (placed M d).X j := fun i j =>
    if h : j = d ∧ i = d+1 then
      (degreeWrite M d j h.1).comp (v.comp (move P h.2)) else 0
  refine ⟨s, fun i x => ?_⟩
  rw [placed_d M d (i-1) i (sub_add_cancel i 1)]
  show (f - g).f i x = 0 + s (i+1) i (P.d i (i+1) x)
  rw [zero_add]
  by_cases hi : i = d
  · subst hi
    have e : s (i+1) i (P.d i (i+1) x) = degreeWrite M i i rfl (v (P.d i (i+1) x)) := by
      simp only [s]
      rw [dif_pos ⟨trivial, trivial⟩]
      rfl
    have e2 : v (P.d i (i+1) x) = degreeRead M i (f.f i x - g.f i x) := by
      rw [← hv x, map_sub]
      rfl
    rw [e, e2, write_read]
    rfl
  · have := placed_subsingleton M d i hi
    exact Subsingleton.elim _ _

theorem representative (R : Type) [CommRing R] : DualRepresentativeStatement R := by
  intro P M d
  exact ⟨fun u hu => ⟨chainMap u hu, read_chainMap u hu⟩, fun f g =>
    ⟨read_homotopic, homotopic_of_boundary f g⟩⟩

theorem field_duality : fieldDuality := by
  intro K _ C P M d
  let A := derivedDual P.source M
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero (projectDerivedDual P M d)).2 fun x hx => ?_
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (A.homologyπ (-d))) x
    let f : P.source ⟶ placed M d := ofCycle (P := P.source) (D := coefficientZero M) (q := -d) w
    have hf : cycle f = w := by
      apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (A.iCycles (-d)))
      rw [cycle_spec]; rfl
    let δ : P.source.X d →ₗ[K] P.source.X (d+1) := (P.source.d d (d+1)).hom
    have hker : LinearMap.ker δ ≤ LinearMap.ker (readForm f) := by
      intro y hy
      obtain ⟨z, hz⟩ := lift_exists P.source d y hy
      have h := projection_formula P d M w z
      have h0 : cohomologyProjection P M d (A.homologyπ (-d) w) = 0 := hx
      rw [h0, hz] at h
      exact h.symm
    let g : LinearMap.range δ →ₗ[K] M :=
      ((LinearMap.ker δ).liftQ (readForm f) hker).comp δ.quotKerEquivRange.symm.toLinearMap
    obtain ⟨v, hv⟩ := LinearMap.exists_extend g
    have hb : dualBoundary P.source M d (readForm f - readForm (0 : P.source ⟶ placed M d)) := by
      refine ⟨v, fun y => ?_⟩
      have h0 : readForm (0 : P.source ⟶ placed M d) = 0 := by
        apply LinearMap.ext
        intro y
        exact map_zero (degreeRead M d)
      rw [h0, sub_zero]
      have h1 := LinearMap.congr_fun hv ⟨δ y, y, rfl⟩
      have h2 : δ.quotKerEquivRange.symm ⟨δ y, y, rfl⟩ = Submodule.Quotient.mk y := by
        rw [LinearEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      change v (δ y) = (LinearMap.ker δ).liftQ (readForm f) hker
        (δ.quotKerEquivRange.symm ⟨δ y, y, rfl⟩) at h1
      rw [h2] at h1
      exact h1.symm
    have hc : classOf (D := coefficientZero M) (q := -d) f =
        classOf (0 : P.source ⟶ placed M d) :=
      (class_eq_iff _ _).2 (homotopic_of_boundary _ _ hb)
    have hzero : cycle (D := coefficientZero M) (q := -d) (0 : P.source ⟶ placed M d) = 0 := by
      apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (A.iCycles (-d)))
      rw [cycle_spec, map_zero]
      rfl
    unfold classOf at hc
    rw [hf, hzero, map_zero] at hc
    exact hc
  · intro φ
    let ψ : P.source.homology d →ₗ[K] M := φ.comp (modelCohomology P d).toLinearMap
    let ι : P.source.cycles d →ₗ[K] P.source.X d := (P.source.iCycles d).hom
    have hι : LinearMap.ker ι = ⊥ := LinearMap.ker_eq_bot.2
      ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (P.source.iCycles d)))
    obtain ⟨r, hr⟩ := ι.exists_leftInverse_of_injective hι
    have hr' : ∀ z, r (ι z) = z := fun z => LinearMap.congr_fun hr z
    let u : P.source.X d →ₗ[K] M := ψ.comp ((P.source.homologyπ d).hom.comp r)
    have hu : dualCycle P.source M d u := by
      intro x
      have hd : ι (P.source.toCycles (d-1) d x) = P.source.d (d-1) d x :=
        congrArg (fun f : P.source.X (d-1) ⟶ P.source.X d => f x) (P.source.toCycles_i (d-1) d)
      have h0 : P.source.homologyπ d (P.source.toCycles (d-1) d x) = 0 :=
        congrArg (fun f : P.source.X (d-1) ⟶ P.source.homology d => f x)
          (P.source.toCycles_comp_homologyπ (d-1) d)
      show ψ (P.source.homologyπ d (r (P.source.d (d-1) d x))) = 0
      rw [← hd, hr', h0, map_zero]
    let f : P.source ⟶ placed M d := chainMap u hu
    refine ⟨classOf (D := coefficientZero M) (q := -d) f, ?_⟩
    apply dual_ext P d
    intro z
    have h := projection_formula P d M (cycle (D := coefficientZero M) (q := -d) f) z
    refine h.trans ?_
    rw [cycle_spec]
    show readForm f (ι z) = φ (modelCohomology P d (P.source.homologyπ d z))
    rw [read_chainMap]
    show ψ (P.source.homologyπ d (r (ι z))) = _
    rw [hr']
    rfl

/-- Representatives of the derived dual, and its duality with cohomology over a field. -/
theorem dual_main (R : Type) [CommRing R] : DualRepresentativeStatement R ∧ fieldDuality :=
  ⟨representative R, field_duality⟩

end ImplicitAtlas.Full.DR.Dual
end
