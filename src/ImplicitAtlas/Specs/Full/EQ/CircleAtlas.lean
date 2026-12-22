import ImplicitAtlas.Impl.Full.EQ.CircleAtlas.Rotation
import ImplicitAtlas.Specs.Full.GA.RelativeVirtualOrientation

/-! Pardon §§8.2–3: line transport for the actual local homology models,
stabilizer condition and direct images on the topological orbit space. -/
noncomputable section
open CategoryTheory TopologicalSpace
namespace ImplicitAtlas.Full.EQ

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

variable {X R : Type} [TopologicalSpace X] [CommRing R]

/-- Orbit relation in the direction used by the support convention in §8.4. -/
abbrev Orbits (a : Rotation X) := Quot (fun x y : X => ∃ t : Circle, a.act t x = y)

def orbitProjection (a : Rotation X) : C(X, Orbits a) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem orbitProjection_eq (a : Rotation X) (x y : X) :
    orbitProjection a x = orbitProjection a y ↔ ∃ t : Circle, a.act t x = y := by
  let S : Setoid X := {
    r := fun x y => ∃ t : Circle, a.act t x = y
    iseqv := {
      refl := fun x => ⟨1,a.act_one x⟩
      symm := by
        rintro x _ ⟨t,rfl⟩
        exact ⟨t⁻¹,(a.homeo t).left_inv x⟩
      trans := by
        rintro x _ _ ⟨t,rfl⟩ ⟨s,rfl⟩
        exact ⟨s*t,a.act_mul s t x⟩ } }
  exact ⟨fun h => @Quotient.exact _ S x y h, fun h => Quot.sound h⟩

theorem orbitProjection_surjective (a : Rotation X) :
    Function.Surjective (orbitProjection a) :=
  fun q => Quot.inductionOn q fun x => ⟨x,rfl⟩

theorem orbit_preimage_invariant (a : Rotation X) (K : Set (Orbits a)) :
    a.IsInvariant (orbitProjection a ⁻¹' K) := by
  intro t x hx
  change orbitProjection a (a.act t x) ∈ K
  rw [← (orbitProjection_eq a x _).mpr ⟨t,rfl⟩]
  exact hx

/-- Direct image preserves the gluing condition, including the empty cover. -/
theorem direct_sheaf {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (F : HA.OpenModule R X)
    (hF : HA.OpenSheafCondition F) : HA.OpenSheafCondition (HA.directOpen f F) := by
  intro D U s hs
  let V : D → Opens X := fun i => Opens.comap f (U i)
  have glue := hF D V s hs
  have aux : ∀ W : Opens X, W = iSup V → ∀ h : ∀ i, V i ≤ W,
      ∃! t : F.obj W, ∀ i, F.res W (V i) (h i) t = s i := by
    intro W hW
    subst W
    intro _
    exact glue
  refine aux (Opens.comap f (iSup U)) ?_ (fun i ⦃x⦄ hx => (le_iSup U i : U i ≤ iSup U) hx)
  ext x
  change f x ∈ iSup U ↔ x ∈ iSup V
  simp only [Opens.mem_iSup]
  rfl

def orbitOrientation (a : Rotation X) (O : GA.OrientationSystem X R) :
    HA.OpenModule R (Orbits a) := HA.directOpen (orbitProjection a) O.openModule

theorem orbitOrientation_sheaf (a : Rotation X) (O : GA.OrientationSystem X R) :
    HA.OpenSheafCondition (orbitOrientation a O) :=
  direct_sheaf _ _ O.sheaf

variable [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ}
  {A : GA.Atlas X ι d}

namespace CircleAtlas
variable (C : CircleAtlas A)

/-- Push forward the extension by zero, keeping its support condition upstairs. -/
def relativeOrbitOrientation (O : GA.OrientationSystem X R) : HA.OpenModule R (Orbits C.base) :=
  HA.directOpen (orbitProjection C.base) (GA.relativeOpen A O)

theorem relativeOrbitOrientation_sheaf (O : GA.OrientationSystem X R) :
    HA.OpenSheafCondition (C.relativeOrbitOrientation O) :=
  direct_sheaf _ _ (GA.relativeOpen_sheaf A O)

def orbitInclusion (O : GA.OrientationSystem X R) :
    (C.relativeOrbitOrientation O).Hom (orbitOrientation C.base O) :=
  HA.ModuleDiagram.alongMap
    (⟨Opens.comap (orbitProjection C.base), fun _ _ h ⦃_⦄ hx => h hx⟩ :
      Opens (Orbits C.base) →o Opens X) (GA.relativeInclusion A O)

def regular (I : Finset ι) : Rotation (A.Regular I) :=
  (C.chart I).restrict _ (fun t y hy => (C.reg I t y).mpr hy)

def edge (I : Finset ι) : Rotation (GA.BoundaryRegular A I) :=
  (C.regular I).restrict _ (fun t y hy => (C.bd I t y.val).mpr hy)

def lineCast {M N : ModuleCat.{0} R} (h : M = N) : M ≃ₗ[R] N := by
  subst N
  exact LinearEquiv.refl _ _

/-- In the interior use the regular manifold and at the boundary use its
boundary manifold, with one lower degree, just as in A.6.2. -/
def rotateLine (R : Type) [CommRing R] (I : Finset ι) (t : Circle) (y : A.Regular I) :
    GA.chartLine A I y R ≃ₗ[R] GA.chartLine A I ((C.regular I).act t y) R := by
  by_cases h : y.val ∈ A.charts.bd I
  · exact (lineCast (GA.chartLine_of_bd A I y h R)).trans
      ((HA.pointHomeomorph R ((C.edge I).homeo t) ⟨y,h⟩ (GA.regDim A I - 1)).trans
       (lineCast (GA.chartLine_of_bd A I _ ((C.bd I t y.val).mpr h) R).symm))
  · exact (lineCast (GA.chartLine_of_not_bd A I y h R)).trans
      ((HA.pointHomeomorph R ((C.regular I).homeo t) y (GA.regDim A I)).trans
       (lineCast (GA.chartLine_of_not_bd A I _ ((C.bd I t y.val).not.mpr h) R).symm))

variable {O : GA.OrientationSystem X R} (e : GA.OrientationIdentification A R O)

/-- Local formula for the canonical lift. On the input obstruction line
the circle acts as the identity, without an extra sign. -/
def chartLift (t : Circle) (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) :
    O.fiber x ≃ₗ[R] O.fiber (C.base.act t x) :=
  (e I x y p).trans
    (((LinearEquiv.refl R (GA.ObsLine A.lab I R)).arrowCongr (C.rotateLine R I t y)).trans
      (e I _ ((C.regular I).act t y) (C.baseFoot t I _ x p)).symm)

theorem chartLift_formula (t : Circle) (x : X) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (v : O.fiber x)
    (w : GA.ObsLine A.lab I R) :
    e I _ ((C.regular I).act t y) (C.baseFoot t I _ x p) (C.chartLift e t x I y p v) w =
      C.rotateLine R I t y (e I x y p v w) := by
  unfold chartLift
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Choose a lift via the covering axiom. Independence of this choice is
a conclusion of descent below, never a field of an equivariant atlas. -/
def lift (t : Circle) (x : X) : O.fiber x ≃ₗ[R] O.fiber (C.base.act t x) :=
  C.chartLift e t x _ ⟨_,(A.covering x).choose_spec.choose_spec.1⟩
    (A.covering x).choose_spec.choose_spec.2

def fiberCast {x y : X} (h : x = y) : O.fiber x ≃ₗ[R] O.fiber y :=
  lineCast (congrArg O.fiber h)

omit [CompactSpace X] [T2Space X] in
theorem fiberCast_cancel {x y : X} (h : x = y) (v : O.fiber y) :
    fiberCast (O := O) h (fiberCast (O := O) h.symm v) = v := by
  subst y
  rfl

def stabLift (x : X) (u : ↥(rotationStab C.base x)) : O.fiber x ≃ₗ[R] O.fiber x :=
  (C.lift e u.val x).trans (fiberCast (O := O) (show C.base.act u.val x = x from u.property))

/-- 8.3.1 for an equipped orientation system. -/
def LocallyCircleOrientable : Prop :=
  GA.LocallyOrientable A ∧ GA.CompatibleIdentification A R O e ∧
    trivialStabOnLine C.base (fun x => ↥(O.fiber x)) (fun x u => C.stabLift e x u)

theorem free_stab (h : C.base.IsFree) (x : X) (t : ↥(rotationStab C.base x)) :
    t.val = 1 := h t.val x t.property

/-- Concrete equivariance and sheaf descent to be proved in §8.3.
The last clause is local representation on the product, so the family
of sheaf maps must also vary continuously in the group parameter. -/
def LiftLaws : Prop :=
  (∀ t x I y p, C.lift e t x = C.chartLift e t x I y p) ∧
  (∀ x, C.lift e 1 x = fiberCast (O := O) (C.base.act_one x).symm) ∧
  (∀ s t x, C.lift e (s*t) x = (C.lift e t x).trans
    ((C.lift e s (C.base.act t x)).trans (fiberCast (O := O) (C.base.act_mul s t x).symm))) ∧
  ∀ (U : Opens X) (b : O.openModule.obj U) (t : Circle) (x : ↥U),
    ∃ (W : Opens (Circle × ↥U)) (_ : (t,x) ∈ W)
      (V : Opens X) (a : O.openModule.obj V),
      ∀ p ∈ W, ∃ hp : C.base.act p.1 p.2.val ∈ V,
        C.lift e p.1 p.2.val (HA.openGerm O.openModule U p.2.val p.2.property b) =
          HA.openGerm O.openModule V _ hp a

/-- Once descent is proved, no other family inducing the same chart
comparison can act differently at any point. -/
theorem lift_unique (T : ∀ t x, O.fiber x ≃ₗ[R] O.fiber (C.base.act t x))
    (h : ∀ t x I y p, T t x = C.chartLift e t x I y p) : T = C.lift e := by
  funext t x
  exact h t x _ ⟨_,(A.covering x).choose_spec.choose_spec.1⟩
    (A.covering x).choose_spec.choose_spec.2

omit [CompactSpace X] [T2Space X] in
private theorem cast_comp {x y z : X} (h : x = y) (k : y = z) (v : O.fiber x) :
    fiberCast (O := O) k (fiberCast (O := O) h v) = fiberCast (O := O) (h.trans k) v := by
  subst y
  subst z
  rfl

private theorem lift_congr (t : Circle) {x y : X} (h : x = y) (v : O.fiber x) :
    fiberCast (O := O) (congrArg (C.base.act t) h) (C.lift e t x v) =
      C.lift e t y (fiberCast (O := O) h v) := by
  subst y
  rfl

theorem stab_one (hl : C.LiftLaws e) (x : X) (v : O.fiber x) :
    C.stabLift e x 1 v = v := by
  change fiberCast (O := O) (C.base.act_one x) (C.lift e 1 x v) = v
  rw [hl.2.1]
  exact fiberCast_cancel (O := O) (C.base.act_one x) v

theorem stab_mul (hl : C.LiftLaws e) (x : X) (s t : ↥(rotationStab C.base x))
    (v : O.fiber x) :
    C.stabLift e x (s*t) v = C.stabLift e x s (C.stabLift e x t v) := by
  have hs : C.base.act s.val x = x := s.property
  have ht : C.base.act t.val x = x := t.property
  have hst : C.base.act (s.val*t.val) x = x := (s*t).property
  change fiberCast (O := O) hst (C.lift e (s.val*t.val) x v) =
    fiberCast (O := O) hs (C.lift e s.val x
      (fiberCast (O := O) ht (C.lift e t.val x v)))
  rw [hl.2.2.1, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← C.lift_congr e s.val ht,
    cast_comp, cast_comp]

/-- The actual representation of a stabilizer, conditional only on
descent of the geometric transport constructed above. -/
def stabilizerRepresentation (hl : C.LiftLaws e) (x : X) :
    rotationStab C.base x →* (O.fiber x ≃ₗ[R] O.fiber x) where
  toFun := C.stabLift e x
  map_one' := LinearEquiv.ext (C.stab_one e hl x)
  map_mul' s t := LinearEquiv.ext (C.stab_mul e hl x s t)

/-- The moving-branch hypothesis in (8.7.36). No assertion that the
other closed branch consists entirely of fixed points. -/
def partitionCoefficients (R : Type) [CommRing R] (F U : Set X) : Prop :=
  IsClosed F ∧ IsClosed U ∧ Disjoint F U ∧ F ∪ U = Set.univ ∧
    C.base.IsInvariant F ∧ C.base.IsInvariant U ∧ C.coefficients R U

theorem fixed_partition {F U : Set X} (h : C.fixedAndMoving R F U) :
    C.partitionCoefficients R F U := by
  obtain ⟨hf,hu,hd,hall,hfix,hrot,hunit⟩ := h
  refine ⟨hf,hu,hd,hall,?_,hrot,hunit⟩
  intro t x hx
  rw [hfix x hx t]
  exact hx

theorem free_orientable (h : C.base.IsFree) (hA : GA.LocallyOrientable A)
    (he : GA.CompatibleIdentification A R O e) (hl : C.LiftLaws e) :
    C.LocallyCircleOrientable e := by
  refine ⟨hA, he, ?_⟩
  intro x u v
  have hu := C.free_stab h x u
  rcases u with ⟨u,hu'⟩
  change u = 1 at hu
  subst u
  change fiberCast (O := O) (C.base.act_one x) (C.lift e 1 x v) = v
  rw [hl.2.1]
  exact fiberCast_cancel (O := O) (C.base.act_one x) v

/-- Pending conclusions of §8.3. -/
def NaturalLift (R : Type) [CommRing R] : Prop :=
  ∀ (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O),
    GA.LocallyOrientable A → GA.CompatibleIdentification A R O e →
      C.LiftLaws e ∧ ∀ x u, C.stabLift e x u = LinearEquiv.refl _ _ ∨
        ∀ v, C.stabLift e x u v = -v

def OrbitRankOne (R : Type) [CommRing R] : Prop :=
  ∀ (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O),
    C.coefficients R Set.univ → C.LocallyCircleOrientable e →
      ∀ q : Orbits C.base, ∃ (U : Opens (Orbits C.base)) (_ : q ∈ U),
        Nonempty ((HA.restrictOpen (orbitOrientation C.base O) U).diagram ≅
          (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram)

end CircleAtlas
end ImplicitAtlas.Full.EQ
end
