import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Cochains
import ImplicitAtlas.Impl.Full.DR.CompactDual.Alpha
import ImplicitAtlas.Impl.Full.SA.DerivedVirtualClass.Partition

/-!
# Cochains of one rigid cover inside the rigid Čech complex

For coefficients in degree zero, the total complex of one cover is in degree `q = p`
exactly the module of `p`-cochains, and it vanishes in negative degrees.  Every element
of the colimit over covers comes from such a cochain, and it vanishes exactly when a
refinement of the cochain vanishes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.SA.RigidCech

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

variable {R : Type} [CommRing R]

section Single

/-- The only nonzero term of a complex concentrated in degree zero. -/
def sx (A : ModuleCat.{0} R) (i : ℤ) (h : i = 0) :
    A ≃ₗ[R] ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj A).X i :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).symm.toLinearEquiv

theorem sx_map {A B : ModuleCat.{0} R} (f : A ⟶ B) (i : ℤ) (h : i = 0) (a : A) :
    (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map f).f i)
      (sx A i h a) = sx B i h (f a) := by
  subst h
  rw [HomologicalComplex.single_map_f_self]
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv
      (f ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv a))) =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv (f a)
  exact congrArg (fun w => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv (f w))
    (ConcreteCategory.congr_hom
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv_hom_id a)

theorem single_eq_zero (A : ModuleCat.{0} R) (i : ℤ) (h : i ≠ 0)
    (x : ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj A).X i) :
    x = 0 := by
  have e := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i h).eq_of_src
    (𝟙 _) 0
  simpa using ConcreteCategory.congr_hom e x

end Single

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
variable (F : HA.CompactModule R Z) (V : RigidCover Z)

/-- The face system of one cover with coefficients in degree zero. -/
abbrev faces : FaceSystem R (RigidIndex Z) := RigidCech.kSystem (singleK F) V

/-- A `p`-cochain as a total cochain of degree `p`. -/
def ee {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) : Coch F V p →ₗ[R] (faces F V).total.X q :=
  (DirectSum.lof R ℕ (fun p : ℕ => (faces F V).Column p (q - (p : ℤ))) p).comp
    (LinearMap.pi fun T =>
      (sx (F.obj (rigidFace V T.val)) (q - (p : ℤ)) (by omega)).toLinearMap.comp
        (LinearMap.proj T))

theorem ee_apply {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (c : Coch F V p) :
    ee F V hp c = DirectSum.lof R ℕ (fun p : ℕ => (faces F V).Column p (q - (p : ℤ))) p
      (fun T => sx (F.obj (rigidFace V T.val)) (q - (p : ℤ)) (by omega) (c T)) := rfl

theorem column_eq_zero (p : ℕ) (i : ℤ) (hi : i ≠ 0) (x : (faces F V).Column p i) : x = 0 :=
  funext fun _ => single_eq_zero _ i hi _

theorem total_eq_ee {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (x : (faces F V).total.X q) :
    ∃ c : Coch F V p, x = ee F V hp c := by
  let y : (faces F V).Cochains q := x
  refine ⟨fun T => (sx (F.obj (rigidFace V T.val)) (q - (p : ℤ)) (by omega)).symm (y p T), ?_⟩
  have hy : y = DirectSum.lof R ℕ (fun p : ℕ => (faces F V).Column p (q - (p : ℤ))) p (y p) := by
    refine DirectSum.ext_component R (fun p' => ?_)
    by_cases h : p' = p
    · subst h
      rw [DirectSum.component.lof_self]
      rfl
    · have zero : ∀ w : (faces F V).Column p' (q - (p' : ℤ)), w = 0 := fun w =>
        column_eq_zero F V p' _ (by omega) w
      exact (zero _).trans (zero _).symm
  rw [ee_apply]
  change y = _
  conv_lhs => rw [hy]
  refine congrArg _ (funext fun T => ?_)
  exact ((sx _ _ _).apply_symm_apply _).symm

theorem total_eq_zero {q : ℤ} (hq : q < 0) (x : (faces F V).total.X q) : x = 0 := by
  let y : (faces F V).Cochains q := x
  change y = 0
  refine DirectSum.ext_component R (fun p => ?_)
  have zero : ∀ w : (faces F V).Column p (q - (p : ℤ)), w = 0 := fun w =>
    column_eq_zero F V p _ (by omega) w
  exact (zero _).trans (zero _).symm

theorem ee_d {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (c : Coch F V p) :
    (faces F V).total.d q (q + 1) (ee F V hp c) =
      ee F V (show ((p + 1 : ℕ) : ℤ) = q + 1 by omega) (cbd c) := by
  have horizontal : ∀ (i j : ℤ) (e : i = j) (hi : i = 0),
      (faces F V).hStep p e (fun T => sx (F.obj (rigidFace V T.val)) i hi (c T)) =
        fun T => sx (F.obj (rigidFace V T.val)) j (e.symm.trans hi) (cbd c T) := by
    intro i j e hi
    subst e
    rw [FaceSystem.hStep_rfl]
    funext T
    rw [FaceSystem.horizontal_apply]
    unfold cbd
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact congrArg (_ • ·) (sx_map (F.res _ _ _) i hi _)
  rw [FaceSystem.total_d]
  change (faces F V).cechD q (ee F V hp c) = _
  rw [ee_apply, FaceSystem.cechD_lof]
  have vertical : (faces F V).vertical p (q - (p : ℤ)) (q + 1 - (p : ℤ))
      (fun T => sx (F.obj (rigidFace V T.val)) (q - (p : ℤ)) (by omega) (c T)) = 0 :=
    column_eq_zero F V p _ (by omega) _
  rw [vertical, map_zero, add_zero]
  exact congrArg
    (DirectSum.lof R ℕ (fun p : ℕ => (faces F V).Column p (q + 1 - (p : ℤ))) (p + 1))
    (horizontal (q - (p : ℤ)) (q + 1 - ((p + 1 : ℕ) : ℤ)) (by omega) (by omega))

theorem ee_refine {V W : RigidCover Z} (h : V ≤ W) {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q)
    (c : Coch F V p) :
    (RigidCech.kRefine (singleK F) h).total.f q (ee F V hp c) = ee F W hp (rst h c) := by
  rw [ee_apply]
  refine (FaceSystem.Hom.total_lof _ q p _).trans ?_
  rw [ee_apply]
  refine congrArg _ (funext fun T => ?_)
  exact sx_map (F.res _ _ _) _ _ _

theorem ee_push {F' : HA.CompactModule R Z} (u : F.Hom F') {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q)
    (c : Coch F V p) :
    (faceMap (singleMap u) (rigidFaces V) (rigidFaces_antitone V)).total.f q (ee F V hp c) =
      ee F' V hp (push u c) := by
  rw [ee_apply]
  refine (FaceSystem.Hom.total_lof _ q p _).trans ?_
  rw [ee_apply]
  refine congrArg _ (funext fun T => ?_)
  exact sx_map (u.app (op (rigidFace V T.val))) _ _ _

/-- The class of a cochain of one cover in the rigid Čech complex. -/
def kc {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) :
    Coch F V p →ₗ[R] (kCech (singleK F)).X q :=
  ((kCechIn (singleK F) V).f q).hom.comp (ee F V hp)

theorem kc_apply {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (c : Coch F V p) :
    kc F V hp c = (kCechIn (singleK F) V).f q (ee F V hp c) := rfl

theorem kc_d {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (c : Coch F V p) :
    (kCech (singleK F)).d q (q + 1) (kc F V hp c) =
      kc F V (show ((p + 1 : ℕ) : ℤ) = q + 1 by omega) (cbd c) := by
  rw [kc_apply, kc_apply, ← ee_d F V hp c]
  exact ConcreteCategory.congr_hom ((kCechIn (singleK F) V).comm q (q + 1)) (ee F V hp c)

theorem kc_refine {V W : RigidCover Z} (h : V ≤ W) {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q)
    (c : Coch F V p) : kc F W hp (rst h c) = kc F V hp c := by
  rw [kc_apply, kc_apply, ← ee_refine F h hp c, ← kCechIn_refine (singleK F) h]
  rfl

theorem kc_rep {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (z : (kCech (singleK F)).X q) :
    ∃ (V : RigidCover Z) (c : Coch F V p), z = kc F V hp c := by
  obtain ⟨V, y, hy⟩ := DR.CompactDual.Alpha.colim_rep
    (RigidCech.kCechFunctor (singleK F)) q z
  obtain ⟨c, hc⟩ := total_eq_ee F V hp y
  refine ⟨V, c, ?_⟩
  rw [kc_apply, ← hc]
  exact hy.symm

theorem kc_neg {q : ℤ} (hq : q < 0) (z : (kCech (singleK F)).X q) : z = 0 := by
  obtain ⟨V, y, hy⟩ := DR.CompactDual.Alpha.colim_rep
    (RigidCech.kCechFunctor (singleK F)) q z
  rw [← hy, total_eq_zero F V hq y, map_zero]

theorem kc_eq_zero {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (c : Coch F V p) (h : kc F V hp c = 0) :
    ∃ (W : RigidCover Z) (hW : V ≤ W), rst hW c = 0 := by
  obtain ⟨W, f, e⟩ := DR.CompactDual.Alpha.colim_zero
    (RigidCech.kCechFunctor (singleK F)) q V (ee F V hp c) h
  refine ⟨W, leOfHom f, ?_⟩
  change (RigidCech.kRefine (singleK F) (leOfHom f)).total.f q (ee F V hp c) = 0 at e
  rw [ee_refine] at e
  have inj : Function.Injective (ee F W hp) := by
    intro a b hab
    rw [ee_apply, ee_apply] at hab
    have h' := congrArg (DirectSum.component R ℕ
      (fun p : ℕ => (faces F W).Column p (q - (p : ℤ))) p) hab
    rw [DirectSum.component.lof_self, DirectSum.component.lof_self] at h'
    funext T
    exact (sx _ _ _).injective (congrFun h' T)
  exact inj (e.trans (map_zero _).symm)

theorem kc_push {F' : HA.CompactModule R Z} (u : F.Hom F') {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q)
    (c : Coch F V p) :
    (kMap (singleMap u)).f q (kc F V hp c) = kc F' V hp (push u c) := by
  rw [kc_apply, kc_apply, ← ee_push F V u hp c]
  exact ConcreteCategory.congr_hom
    (congrArg (fun m => m.f q) (kCechIn_kMap (singleMap u) V)) (ee F V hp c)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech
