import ImplicitAtlas.Impl.Full.DR.DerivedHom.Evaluation
import ImplicitAtlas.Specs.Full.DR.ExtensionOfScalars

/-!
# Derived Hom and the ordinary pairing
Pardon A.0.3, Lemma A.9.12, (A.9.11), (5.4.1) and Definition 5.4.2.
Theorems on the representatives are imported from Basic, Classes and Evaluation.
The statements below are further obligations, not premises on an atlas.
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.DR
open HomProduct

abbrev modelRHom {R : Type} [CommRing R] {C : Cochains R} (P : Model C) (D : Cochains R) :=
  derivedHomComplex P.source D

/-- A.9.12: comparison of two resolutions is a quasi-isomorphism on Hom.
The two identifications on cohomology are independent of the chosen lift. -/
def HomModelIndependenceStatement (R : Type) [CommRing R] : Prop :=
  ∀ (C D : Cochains R) (P Q : Model C),
    (∃ u : P.source ⟶ Q.source, ModelTransport P Q (KHom.mk u)) ∧
    (∀ u : P.source ⟶ Q.source, ModelTransport P Q (KHom.mk u) →
      HA.isQuasiIso (derivedHomMap u (𝟙 D))) ∧
    (∀ u v : P.source ⟶ Q.source, ModelTransport P Q (KHom.mk u) →
      ModelTransport P Q (KHom.mk v) → ∀ q : ℤ,
        HomologicalComplex.homologyMap (derivedHomMap u (𝟙 D)) q =
        HomologicalComplex.homologyMap (derivedHomMap v (𝟙 D)) q)

/-- The comparison sends pre- and postcomposition to their action on the Hom complex. -/
def HomShiftNaturalityStatement (R : Type) [CommRing R] : Prop :=
  ∀ {P P' D D' : Cochains R} (u : P' ⟶ P) (v : D ⟶ D') (q : ℤ)
    (x : KHom P (HA.shiftComplex D q)),
      HomologicalComplex.homologyMap (derivedHomMap u v) q (shiftEquiv P D q x) =
      shiftEquiv P' D' q (KHom.comp (KHom.comp (KHom.mk u) x) (KHom.mk (HA.shiftMap v q)))

/-- The converse to read_closed and read_homotopic, keeping both the representative
and the equivalence relation. A form at degree d has Hom degree -d. -/
def DualRepresentativeStatement (R : Type) [CommRing R] : Prop :=
  ∀ (P : Cochains R) (M : ModuleCat.{0} R) (d : ℤ),
    (∀ u : P.X d →ₗ[R] M, dualCycle P M d u → ∃ f : P ⟶ placed M d, readForm f = u) ∧
    (∀ f g : P ⟶ placed M d, Homotopic f g ↔ dualBoundary P M d (readForm f - readForm g))

def coefficientArrow {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (v : M ⟶ N) :
    coefficientZero M ⟶ coefficientZero N :=
  (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map v

/-- Naturality with respect to a map of complexes, any lift over it up to homotopy,
and a coefficient homomorphism. No injectivity or surjectivity of the projection. -/
def DualProjectionNaturalStatement (R : Type) [CommRing R] : Prop :=
  ∀ {C C' : Cochains R} (P : Model C) (Q : Model C') (a : C' ⟶ C) (u : Q.source ⟶ P.source),
    Homotopic (u ≫ P.toComplex) (Q.toComplex ≫ a) →
    ∀ {M N : ModuleCat.{0} R} (v : M ⟶ N) (d : ℤ)
      (x : (derivedDual P.source M).homology (-d)) (y : C'.homology d),
        projectDerivedDual Q N d
          (HomologicalComplex.homologyMap (derivedHomMap u (coefficientArrow v)) (-d) x) y =
        v (projectDerivedDual P M d x (HomologicalComplex.homologyMap a d y))

/-- (5.4.1): the free bounded-above first argument V already computes RHom.
A comparison E → M[0] on the target gives the displayed quasi-isomorphism.
For a chain representative in degree -d, the projected class acts by ordinary
evaluation on cycles transported along V → C. Use M = R for (5.4.2). -/
def FreeHomComparisonStatement (R : Type) [CommRing R] : Prop :=
  ∀ (V C E : Cochains R) (M : ModuleCat.{0} R) (p : V ⟶ C) (e : E ⟶ coefficientZero M),
    BoundedAboveFree V → ∀ hp : HA.isQuasiIso p, HA.isQuasiIso e →
    ∃ hk : isKProjective V,
      let P : Model C := ⟨V, hk, p, hp⟩
      HA.isQuasiIso (derivedHomMap (𝟙 V) e) ∧
      ∀ (d : ℤ) (s : V ⟶ HA.shiftComplex E (-d)),
        let x := HomologicalComplex.homologyMap (derivedHomMap (𝟙 V) e) (-d)
          (shiftEquiv V E (-d) (KHom.mk s))
        (derivedClassEquiv P M d).symm x = KHom.mk (s ≫ HA.shiftMap e (-d)) ∧
        ∀ z : V.cycles d,
          projectDerivedDual P M d x (HomologicalComplex.homologyMap p d (V.homologyπ d z)) =
            readForm (s ≫ HA.shiftMap e (-d)) (V.iCycles d z)

def DerivedHomStatements (R : Type) [CommRing R] : Prop :=
  HomModelIndependenceStatement R ∧ HomShiftNaturalityStatement R ∧
  DualRepresentativeStatement R ∧ DualProjectionNaturalStatement R ∧ FreeHomComparisonStatement R

section IndependentParity
variable {R : Type} [CommRing R] (P D : HA.BigradedComplex R)

/-- All source strands at a fixed parity offset b. -/
def superHomStrands (b : ZMod 2) : Cochains R :=
  CochainComplex.of (fun q => ModuleCat.of R (∀ a, ↥((superHomBlock P D a b).X q)))
    (fun q => ModuleCat.ofHom {
      toFun := fun x a => (superHomBlock P D a b).d q (q+1) (x a)
      map_add' := by intro x y; funext a; exact map_add ((superHomBlock P D a b).d q (q+1)).hom (x a) (y a)
      map_smul' := by intro r x; funext a; exact map_smul ((superHomBlock P D a b).d q (q+1)).hom r (x a) })
    (fun q => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext a
      exact d2 (superHomBlock P D a b) q (q+1) (q+1+1) (x a))

/-- Pardon A.0.3: reindex the offset b as genuine parity ε = q mod 2 + b. -/
def superHom (P D : HA.BigradedComplex R) : HA.BigradedComplex R where
  X q ε := (superHomStrands P D (ε - HA.parityOf q)).X q
  d q ε := (superHomStrands P D (ε - HA.parityOf q)).d q (q+1) ≫
    eqToHom (congrArg (fun b => (superHomStrands P D b).X (q+1))
      (show ε - HA.parityOf q = ε+1 - HA.parityOf (q+1) by rw [HA.parityOf_succ]; abel))
  d_squared := by
    intro q ε
    have aux (b c : ZMod 2) (h : b = c) :
        (superHomStrands P D b).d q (q+1) ≫
        eqToHom (congrArg (fun a => (superHomStrands P D a).X (q+1)) h) ≫
        (superHomStrands P D c).d (q+1) (q+1+1) = 0 := by
      subst c; simp
    rw [Category.assoc, ← Category.assoc (eqToHom _), ← Category.assoc, aux,
      Limits.zero_comp]
    rw [HA.parityOf_succ]; abel

end IndependentParity
end ImplicitAtlas.Full.DR
end
