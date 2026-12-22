import ImplicitAtlas.Impl.Full.DR.RelativePairing.Fiber
import ImplicitAtlas.Specs.Full.SA.RelativeSteenrodCone

/-! Pardon Lemma A.9.12, pp.133–135. Algebraic dual of the exact triangle. -/
open CategoryTheory HomologicalComplex
noncomputable section
namespace ImplicitAtlas.Full.DR
open HomProduct

variable {R : Type} [CommRing R] {C D E G : Cochains R}

abbrev dualArrow (u : C ⟶ D) (M : ModuleCat.{0} R) :
    derivedDual D M ⟶ derivedDual C M :=
  derivedHomMap u (𝟙 (coefficientZero M))

/-- Dual of the relative cochains, computed on a projectively resolved arrow. -/
abbrev dualCone (u : C ⟶ D) (M : ModuleCat.{0} R) := HA.cone (dualArrow u M)

def intoDualCone (u : C ⟶ D) (M : ModuleCat.{0} R) :
    derivedDual C M ⟶ dualCone u M := HA.coneIncl (dualArrow u M)

/-- HA uses positive projection. SA04 takes negative projection for its distinguished triangle. -/
def outOfDualCone (u : C ⟶ D) (M : ModuleCat.{0} R) :
    dualCone u M ⟶ HA.shiftComplex (derivedDual D M) 1 :=
  HA.coneProj (dualArrow u M)

def signedBoundary (u : C ⟶ D) (M : ModuleCat.{0} R) :
    dualCone u M ⟶ HA.shiftComplex (derivedDual D M) 1 := -outOfDualCone u M

theorem signedBoundary_apply (u : C ⟶ D) (M : ModuleCat.{0} R) (q : ℤ)
    (b : (derivedDual D M).X (q+1)) (a : (derivedDual C M).X q) :
    (signedBoundary u M).f q (b,a) = -b := rfl

/-- On the cone, (b,a) in degree q acts as a(x) - (-1)^q b(y).
The second family has Hom degree q+1 and accepts arguments of degree i-1. -/
def coneEvaluation (u : C ⟶ D) (M : ModuleCat.{0} R) (q : ℤ)
    (b : HomFamily D (coefficientZero M) (q+1)) (a : HomFamily C (coefficientZero M) q) :
    HomFamily (relativeFiber u) (coefficientZero M) q :=
  fun i => LinearMap.coprod (a i)
    ((-HA.shiftSign R q) • ((move (coefficientZero M)
      (by omega : i-1+(q+1) = i+q)).comp (b (i-1))))

def coneComparison (u : C ⟶ D) (M : ModuleCat.{0} R) :
    (dualCone u M ≅ derivedDual (relativeFiber u) M) → Prop :=
  fun e => (∀ (q : ℤ) (b : HomFamily D (coefficientZero M) (q+1))
    (a : HomFamily C (coefficientZero M) q),
      e.hom.f q (b,a) = coneEvaluation u M q b a) ∧
    intoDualCone u M ≫ e.hom = dualArrow (fiberProj u) M

/-- Strict projective replacement of the restriction arrow. Existence below is a conclusion. -/
structure ArrowResolution (u : C ⟶ D) where
  ambient : Model C
  subspace : Model D
  lift : ambient.source ⟶ subspace.source
  commute : lift ≫ subspace.toComplex = ambient.toComplex ≫ u
  projective : isKProjective (relativeFiber lift)
  quasi : HA.isQuasiIso (fiberMap lift u ambient.toComplex subspace.toComplex commute)

variable {u : C ⟶ D}

def ArrowResolution.fiberModel (A : ArrowResolution u) : Model (relativeFiber u) where
  source := relativeFiber A.lift
  kProjective := A.projective
  toComplex := fiberMap A.lift u A.ambient.toComplex A.subspace.toComplex A.commute
  quasi := A.quasi

abbrev relativeRHom (A : ArrowResolution u) (M : ModuleCat.{0} R) :=
  modelRHom A.fiberModel (coefficientZero M)

def relativePairing (A : ArrowResolution u) (M : ModuleCat.{0} R) (d : ℤ) :
    (relativeRHom A M).homology (-d) →ₗ[R] ((relativeFiber u).homology d →ₗ[R] M) :=
  projectDerivedDual A.fiberModel M d

theorem relativePairing_on_classes (A : ArrowResolution u) (M : ModuleCat.{0} R) (d : ℤ)
    (f : (relativeFiber A.lift) ⟶ placed M d) (z : (relativeFiber A.lift).cycles d) :
    relativePairing A M d (derivedClassEquiv A.fiberModel M d (KHom.mk f))
      (modelCohomology A.fiberModel d ((relativeFiber A.lift).homologyπ d z)) =
      readForm f ((relativeFiber A.lift).iCycles d z) := by
  change dualProjection A.fiberModel M d
    ((derivedClassEquiv A.fiberModel M d).symm ((derivedClassEquiv A.fiberModel M d) (KHom.mk f))) _ = _
  rw [Equiv.symm_apply_apply]
  unfold dualProjection
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact onCohomology_π _ (read_closed f) z

/-- The map determined by a square and an arbitrary coefficient morphism. -/
theorem dualSquare {v : E ⟶ G} (f : E ⟶ C) (g : G ⟶ D) (h : v ≫ g = f ≫ u)
    {M N : ModuleCat.{0} R} (m : M ⟶ N) :
    dualArrow u M ≫ derivedHomMap f (coefficientArrow m) =
    derivedHomMap g (coefficientArrow m) ≫ dualArrow v N := by
  unfold dualArrow
  rw [derivedHomMap_comp, derivedHomMap_comp, h, Category.id_comp, Category.comp_id]

/-- Naturality of evaluation in a square of pairs, including a change of target module. -/
def pairNaturality (R : Type) [CommRing R] : Prop :=
  ∀ {C D E G : Cochains R} {u : C ⟶ D} {v : E ⟶ G}
    (A : ArrowResolution u) (B : ArrowResolution v)
    (f : E ⟶ C) (g : G ⟶ D) (h : v ≫ g = f ≫ u)
    (l : B.fiberModel.source ⟶ A.fiberModel.source),
    Homotopic (l ≫ A.fiberModel.toComplex) (B.fiberModel.toComplex ≫ fiberMap v u f g h) →
    ∀ {M N : ModuleCat.{0} R} (m : M ⟶ N) (d : ℤ)
      (x : (relativeRHom A M).homology (-d)) (z : (relativeFiber v).homology d),
      relativePairing B N d (homologyMap (derivedHomMap l (coefficientArrow m)) (-d) x) z =
        m (relativePairing A M d x (homologyMap (fiberMap v u f g h) d z))

open CochainComplex

/-- Identification with the cone used in SA04, fixed on both summands.
The last triangle arrow on this cone corresponds to signedBoundary. -/
def identifiesCone (u : C ⟶ D) (M : ModuleCat.{0} R)
    (t : mappingCone (dualArrow u M) ≅ dualCone u M) : Prop :=
  mappingCone.inr (dualArrow u M) ≫ t.hom = intoDualCone u M ∧
  ∀ (q : ℤ) (b : (derivedDual D M).X (q+1)),
    t.hom.f q ((mappingCone.inl (dualArrow u M)).v (q+1) q (by omega) b) = (b,0)

def dualTriangleStatement (R : Type) [CommRing R] : Prop :=
  ∀ {C D : Cochains R} (u : C ⟶ D) (M : ModuleCat.{0} R),
    Nonempty (ArrowResolution u) ∧
    ∃ (t : mappingCone (dualArrow u M) ≅ dualCone u M)
      (e : dualCone u M ≅ derivedDual (relativeFiber u) M),
      identifiesCone u M t ∧ coneComparison u M e ∧
      ∀ d : ℤ, (∃ z : homologyMap (dualArrow u M) (-d) ≫ SA.steenrodToRelative R (dualArrow u M) d = 0,
          (ShortComplex.mk _ _ z).Exact) ∧
        (∃ z : SA.steenrodToRelative R (dualArrow u M) d ≫ SA.steenrodConnecting R (dualArrow u M) d = 0,
          (ShortComplex.mk _ _ z).Exact) ∧
        (∃ z : SA.steenrodConnecting R (dualArrow u M) d ≫ homologyMap (dualArrow u M) (-(d-1)) = 0,
          (ShortComplex.mk _ _ z).Exact)

theorem signedBoundary_natural {v : E ⟶ G}
    (f : E ⟶ C) (g : G ⟶ D) (h : v ≫ g = f ≫ u)
    {M N : ModuleCat.{0} R} (m : M ⟶ N) (d : ℤ) :
    SA.relativeSteenrodMap R (dualArrow u M) (dualArrow v N)
      (derivedHomMap g (coefficientArrow m)) (derivedHomMap f (coefficientArrow m))
      (dualSquare f g h m) d ≫ SA.steenrodConnecting R (dualArrow v N) d =
    SA.steenrodConnecting R (dualArrow u M) d ≫
      homologyMap (derivedHomMap g (coefficientArrow m)) (-(d-1)) :=
  SA.relativeSteenrodMap_connecting _ _ _ _ _ _ _

/-- The comparison with the Hom of the fibre commutes with the cone map, not merely
with the projection to the ordinary dual. -/
def triangleNaturality (R : Type) [CommRing R] : Prop :=
  ∀ {C D E G : Cochains R} {u : C ⟶ D} {v : E ⟶ G}
    (f : E ⟶ C) (g : G ⟶ D) (h : v ≫ g = f ≫ u)
    {M N : ModuleCat.{0} R} (m : M ⟶ N)
    (t : mappingCone (dualArrow u M) ≅ dualCone u M)
    (s : mappingCone (dualArrow v N) ≅ dualCone v N)
    (e : dualCone u M ≅ derivedDual (relativeFiber u) M)
    (a : dualCone v N ≅ derivedDual (relativeFiber v) N),
    identifiesCone u M t → identifiesCone v N s → coneComparison u M e → coneComparison v N a →
    SA.relativeConeMap R (dualArrow u M) (dualArrow v N) (derivedHomMap g (coefficientArrow m))
      (derivedHomMap f (coefficientArrow m)) (dualSquare f g h m) ≫ s.hom ≫ a.hom =
      t.hom ≫ e.hom ≫ derivedHomMap (fiberMap v u f g h) (coefficientArrow m)

end ImplicitAtlas.Full.DR
end
