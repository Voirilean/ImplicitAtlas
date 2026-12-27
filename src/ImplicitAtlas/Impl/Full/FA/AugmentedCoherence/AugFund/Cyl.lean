import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Closure
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Extend
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main
import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm

/-! Maps to the unit, contraction of a mapping cylinder, and latching at the top stratum. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CofibrantExists
open ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression

variable {R : Type} [CommRing R]

/-! ### Maps to the unit -/

/-- A functional on degree zero vanishing on boundaries is a map to the unit. -/
def toUnit (C : SuperComplex R) (p : C.X 0 →ₗ[R] R)
    (hp : ∀ y : C.X (-1), p ((C.d (-1) 0).hom y) = 0) : C ⟶ 𝟙_ (SuperComplex R) where
  f i := if h : i = 0 then
      eqToHom (congrArg C.X h) ≫ ModuleCat.ofHom ((constEquiv R).toLinearMap ∘ₗ p) ≫
        eqToHom (congrArg (𝟙_ (SuperComplex R)).X h.symm)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hj : j = 0
    · subst hj
      obtain rfl : i = -1 := by omega
      dsimp only
      rw [dif_neg (show (-1 : ℤ) ≠ 0 by omega), dif_pos rfl, zero_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      show 0 = constEquiv R (p ((C.d (-1) 0).hom y))
      rw [hp, map_zero]
    · haveI := constModule_vanish (R := R) j hj
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)

theorem toUnit_zero (C : SuperComplex R) (p : C.X 0 →ₗ[R] R)
    (hp : ∀ y : C.X (-1), p ((C.d (-1) 0).hom y) = 0) (x : C.X 0) :
    ((toUnit C p hp).f 0).hom x = constEquiv R (p x) := by
  simp only [toUnit, dif_pos]
  rfl

theorem unit_hom_ext {C : SuperComplex R} (a b : C ⟶ 𝟙_ (SuperComplex R))
    (h : ∀ x : C.X 0, (a.f 0).hom x = (b.f 0).hom x) : a = b := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  by_cases hi : i = 0
  · subst hi
    exact h x
  · haveI := constModule_vanish (R := R) i hi
    exact Subsingleton.elim _ _

/-! ### Mapping cylinders -/

/-- The contracting homotopy of the mapping cylinder, between adjacent degrees. -/
def cylK (K L : SuperComplex R) (j i : ℤ) : cylTerm K L j →ₗ[R] cylTerm K L i :=
  if h : i + 1 = j then by
    subst h
    exact CofibrantExists.cylH K L i
  else 0

theorem cylK_succ (K L : SuperComplex R) (i : ℤ) :
    cylK K L (i + 1) i = CofibrantExists.cylH K L i := by
  unfold cylK
  rw [dif_pos rfl]

/-- A contraction of `W` lifts to every mapping cylinder over `W`. -/
theorem retr_cyl {Q W K : SuperComplex R} (π : Q ⟶ W) (g : K ⟶ W) (e : Q ≅ mappingCylinder g)
    (he : e.hom ≫ cylProj g = π) (ρ : Retr W) :
    ∃ ρQ : Retr Q, ρQ.f = ρ.f ∘ₗ (π.f 0).hom ∧ (π.f 0).hom ρQ.e = ρ.e := by
  have hsr : (cylBase g ≫ e.inv) ≫ π = 𝟙 W := by
    rw [← he, Category.assoc, e.inv_hom_id_assoc, cylProj_cylBase]
  refine ⟨ρ.ofRetract π (cylBase g ≫ e.inv)
    (fun j i => (e.inv.f i).hom ∘ₗ cylK K W j i ∘ₗ (e.hom.f j).hom) hsr ?_, rfl, ?_⟩
  · intro i j k hij hjk x
    subst hij hjk
    simp only [cylK_succ, LinearMap.comp_apply]
    have hd1 : ∀ z : cylTerm K W i, (Q.d i (i + 1)).hom ((e.inv.f i).hom z) =
        (e.inv.f (i + 1)).hom (cylD g i z) := fun z => by
      have := congrArg (fun φ => φ.hom z) (e.inv.comm i (i + 1))
      rw [mappingCylinder_d] at this
      exact this
    have hd2 : (e.hom.f (i + 1 + 1)).hom ((Q.d (i + 1) (i + 1 + 1)).hom x) =
        cylD g (i + 1) ((e.hom.f (i + 1)).hom x) := by
      have := congrArg (fun φ => φ.hom x) (e.hom.comm (i + 1) (i + 1 + 1))
      rw [mappingCylinder_d] at this
      exact this.symm
    have hx : (e.inv.f (i + 1)).hom ((e.hom.f (i + 1)).hom x) = x := by
      have := congrArg (fun φ : Q ⟶ Q => (φ.f (i + 1)).hom x) e.hom_inv_id
      exact this
    have hπ : (π.f (i + 1)).hom x =
        ((cylProj g).f (i + 1)).hom ((e.hom.f (i + 1)).hom x) := by
      rw [← he]
      rfl
    have key := congrArg (e.inv.f (i + 1)).hom
      (CofibrantExists.cylH_identity g i ((e.hom.f (i + 1)).hom x))
    rw [map_add, map_add, hx] at key
    rw [hd1]
    erw [hd2]
    have lhs : ((cylBase g ≫ e.inv).f (i + 1)).hom ((π.f (i + 1)).hom x) =
        (e.inv.f (i + 1)).hom ((0, 0, ((e.hom.f (i + 1)).hom x).2.2 +
          lmap (g.f (i + 1)) ((e.hom.f (i + 1)).hom x).2.1) : cylTerm K W (i + 1)) := by
      rw [hπ]
      rfl
    refine lhs.trans (key.trans ?_)
    exact (add_comm _ _).trans
      ((congrArg (x + ·) (add_comm _ _)).trans (add_assoc _ _ _).symm)
  · exact congrArg (fun φ : W ⟶ W => (φ.f 0).hom ρ.e) hsr

/-! ### Latching at the top stratum -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

theorem latch_top (Q : FModule (SuperComplex R) P) (hQ : Q.IsCofibrant) (u : FlowTriple P)
    (hu : Q.Supp u) [Finite (FModule.Strata Q u)] (n : ℤ) :
    Latch (qFunctor Q Q u ⋙ HomologicalComplex.eval _ _ n) (FModule.Strata.top Q u hu) := by
  classical
  haveI : HasColimit (Q.boundaryDiagram u hu) :=
    FModule.hasColimit_boundaryDiagram_of_finite Q u hu inferInstance
  have hcof := hQ.boundary u hu n
  set D := Q.boundaryDiagram u hu with hD
  set E := HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n with hE
  have hcol := isColimitOfPreserves E (colimit.isColimit D)
  set β := (Q.boundaryMap u hu).f n with hβ
  have hinj : Function.Injective β.hom := hcof.1
  haveI hproj : Module.Projective R ((Q.obj u).X n ⧸ LinearMap.range β.hom) := hcof.2
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (LinearMap.range β.hom).mkQ
    LinearMap.id (Submodule.mkQ_surjective _)
  let ρ' : (Q.obj u).X n →ₗ[R] LinearMap.range β.hom :=
    (LinearMap.id - σ ∘ₗ (LinearMap.range β.hom).mkQ).codRestrict (LinearMap.range β.hom)
      (fun b => by
        have h1 := LinearMap.congr_fun hσ ((LinearMap.range β.hom).mkQ b)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
        have h2 : (LinearMap.range β.hom).mkQ (b - σ ((LinearMap.range β.hom).mkQ b)) = 0 := by
          rw [map_sub, h1, sub_self]
        exact (Submodule.Quotient.mk_eq_zero _).1 h2)
  obtain ⟨s, hs'⟩ : ∃ s : (Q.obj u).X n →ₗ[R] (E.obj (colimit D)), ∀ a, s (β.hom a) = a := by
    refine ⟨(LinearEquiv.ofInjective β.hom hinj).symm.toLinearMap ∘ₗ ρ', fun a => ?_⟩
    show (LinearEquiv.ofInjective β.hom hinj).symm (ρ' (β.hom a)) = a
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    show β.hom a - σ ((LinearMap.range β.hom).mkQ (β.hom a)) = β.hom a
    have h0 : (LinearMap.range β.hom).mkQ (β.hom a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
    rw [h0, map_zero, sub_zero]
  intro M N p hp g f hg hgf
  have hne : ∀ y : FModule.Strata Q u, y < FModule.Strata.top Q u hu →
      y ≠ FModule.Strata.top Q u hu := fun y h => ne_of_lt h
  have hlt : ∀ y : FModule.Strata.Boundary Q u hu, y.1 < FModule.Strata.top Q u hu := fun y =>
    lt_of_le_of_ne (FModule.Strata.le_top Q u hu y.1) y.2
  let k0 : (E.obj (colimit D)) ⟶ M := hcol.desc
    { pt := M
      ι :=
        { app := fun y => g y.1
          naturality := fun a b φ => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            have h := hg a.1 b.1 (leOfHom φ) (hlt b)
            refine Eq.trans ?_ h
            congr 1 } }
  have hk0 : ∀ y : FModule.Strata.Boundary Q u hu, E.map (colimit.ι D y) ≫ k0 = g y.1 :=
    fun y => hcol.fac _ y
  have htop : ∀ y : FModule.Strata Q u, ∀ h : y < FModule.Strata.top Q u hu,
      (qFunctor Q Q u).map (homOfLE h.le) ≫ (topIso Q u).hom =
        colimit.ι D ⟨y, hne y h⟩ ≫ Q.boundaryMap u hu := fun y h => by
    obtain ⟨d⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top y.1)
    rw [qFunctor_map Q Q u h.le d, FModule.ι_boundaryMap, topIso_hom]
    exact (Q.blockArrow_laws d).1
  -- the lift on the top value
  set f' : (Q.obj u).X n →ₗ[R] N := f.hom ∘ₗ ((topIso Q u).inv.f n).hom with hf'
  have hker : ∀ a, (f' - p.hom ∘ₗ k0.hom ∘ₗ s) (β.hom a) = 0 := by
    intro a
    have key : f' ∘ₗ β.hom = p.hom ∘ₗ k0.hom := by
      have : β ≫ (topIso Q u).inv.f n ≫ f = k0 ≫ p := by
        refine hcol.hom_ext fun y => ?_
        show E.map (colimit.ι D y) ≫ β ≫ (topIso Q u).inv.f n ≫ f =
          E.map (colimit.ι D y) ≫ k0 ≫ p
        rw [← Category.assoc (E.map _) k0, hk0 y, hgf y.1 (hlt y)]
        show _ = E.map ((qFunctor Q Q u).map (homOfLE (hlt y).le)) ≫ f
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        have h2 := congrArg (fun φ => φ ≫ (topIso Q u).inv) (htop y.1 (hlt y))
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
        rw [h2]
        rfl
      exact congrArg ModuleCat.Hom.hom this
    have := LinearMap.congr_fun key a
    simp only [LinearMap.comp_apply] at this
    rw [LinearMap.sub_apply, this, LinearMap.comp_apply, LinearMap.comp_apply, hs']
    exact sub_self _
  let ψ0 : (↥((Q.obj u).X n) ⧸ LinearMap.range β.hom) →ₗ[R] N :=
    (LinearMap.range β.hom).liftQ (f' - p.hom ∘ₗ k0.hom ∘ₗ s) (by
      rintro _ ⟨a, rfl⟩
      exact hker a)
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property p.hom ψ0 hp
  let k' : (Q.obj u).X n →ₗ[R] M := k0.hom ∘ₗ s + ψ ∘ₗ (LinearMap.range β.hom).mkQ
  have hk'β : ∀ a, k' (β.hom a) = k0.hom a := fun a => by
    have h0 : (LinearMap.range β.hom).mkQ (β.hom a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
    show k0.hom (s (β.hom a)) + ψ ((LinearMap.range β.hom).mkQ (β.hom a)) = k0.hom a
    rw [hs', h0, map_zero, add_zero]
  have hk'p : p.hom ∘ₗ k' = f' := by
    refine LinearMap.ext fun w => ?_
    have h1 : p.hom (ψ ((LinearMap.range β.hom).mkQ w)) =
        f' w - p.hom (k0.hom (s w)) := LinearMap.congr_fun hψ ((LinearMap.range β.hom).mkQ w)
    show p.hom (k0.hom (s w) + ψ ((LinearMap.range β.hom).mkQ w)) = f' w
    rw [map_add, h1]
    abel
  refine ⟨(topIso Q u).hom.f n ≫ ModuleCat.ofHom k', fun y h => ?_, ?_⟩
  · have h1 := congrArg (fun φ => φ.f n) (htop y h)
    simp only [HomologicalComplex.comp_f] at h1
    show ((qFunctor Q Q u).map (homOfLE h.le)).f n ≫ (topIso Q u).hom.f n ≫
      ModuleCat.ofHom k' = g y
    rw [← Category.assoc, h1, Category.assoc, ← hk0 ⟨y, hne y h⟩]
    show (colimit.ι D ⟨y, hne y h⟩).f n ≫ β ≫ ModuleCat.ofHom k' =
      (colimit.ι D ⟨y, hne y h⟩).f n ≫ k0
    congr 1
    exact ModuleCat.hom_ext (LinearMap.ext fun a => hk'β a)
  · have h1 : ModuleCat.ofHom k' ≫ p = (topIso Q u).inv.f n ≫ f :=
      ModuleCat.hom_ext hk'p
    rw [Category.assoc, h1, ← Category.assoc]
    have h2 := congrArg (fun φ => φ.f n) (topIso Q u).hom_inv_id
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h2
    rw [h2]
    exact Category.id_comp _

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
end
