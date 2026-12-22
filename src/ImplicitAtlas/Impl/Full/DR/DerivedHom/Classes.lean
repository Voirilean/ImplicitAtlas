import ImplicitAtlas.Impl.Full.DR.DerivedHom.Basic
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.DR.HomProduct
variable {R : Type} [CommRing R] {P D : Cochains R} {q : ℤ}

/-- Cohomology as actual mathlib homology, with a representative in ker d. -/
theorem lift_exists (A : Cochains R) (n : ℤ) (x : A.X n) (hx : A.d n (n+1) x = 0) :
    ∃ z, A.iCycles n z = x := by
  let S := ShortComplex.mk (A.iCycles n) (A.d n (n+1)) (A.iCycles_d n (n+1))
  exact (ShortComplex.moduleCat_exact_iff S).mp
    (S.exact_of_f_is_kernel (A.cyclesIsKernel n (n+1) (by simp))) x hx

theorem kernel_iff (A : Cochains R) (n : ℤ) (z : A.cycles n) :
    A.homologyπ n z = 0 ↔ ∃ x, A.d (n-1) n x = A.iCycles n z := by
  let S := ShortComplex.mk (A.toCycles (n-1) n) (A.homologyπ n)
    (A.toCycles_comp_homologyπ (n-1) n)
  have hi (x : A.X (n-1)) : A.iCycles n (A.toCycles (n-1) n x) = A.d (n-1) n x :=
    congrArg (fun f : A.X (n-1) ⟶ A.X n => f x) (A.toCycles_i (n-1) n)
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).mp
      (S.exact_of_g_is_cokernel (A.homologyIsCokernel (n-1) n (by simp))) z h
    change A.toCycles (n-1) n x = z at hx
    exact ⟨x, by rw [← hx, hi]⟩
  · rintro ⟨x, hx⟩
    have hz : A.toCycles (n-1) n x = z :=
      (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (A.iCycles n)) ((hi x).trans hx)
    rw [← hz]
    exact congrArg (fun f : A.X (n-1) ⟶ A.homology n => f x)
      (A.toCycles_comp_homologyπ (n-1) n)

theorem move_move (D : Cochains R) {a b c : ℤ} (h : a = b) (k : b = c) (x : D.X a) :
    move D k (move D h x) = move D (h.trans k) x := by subst b; subst c; rfl

theorem delta_at {r : ℤ} (h : r+1=q) (φ : HomFamily P D r) (i : ℤ) (x : P.X i) :
    ((derivedHomComplex P D).d r q φ : HomFamily P D q) i x =
    D.d (i+r) (i+q) (φ i x) - HA.shiftSign R r •
      move D (show i+1+r = i+q by omega) (φ (i+1) (P.d i (i+1) x)) := by
  subst q
  rw [derivedHom_d]; rfl

def family (f : P ⟶ HA.shiftComplex D q) : HomFamily P D q := fun i => (f.f i).hom

theorem cycle_iff (φ : HomFamily P D q) :
    (derivedHomComplex P D).d q (q+1) φ = 0 ↔
      ∀ (i : ℤ) (x : P.X i), (HA.shiftComplex D q).d i (i+1) (φ i x) =
        φ (i+1) (P.d i (i+1) x) := by
  have aux (i : ℤ) (x : P.X i) :
      ((derivedHomComplex P D).d q (q+1) φ : HomFamily P D (q+1)) i x = 0 ↔
        (HA.shiftComplex D q).d i (i+1) (φ i x) = φ (i+1) (P.d i (i+1) x) := by
    rw [delta_at rfl, sub_eq_zero, HA.shiftComplex_d]
    change _ ↔ HA.shiftSign R q • D.d (i+q) (i+1+q) (φ i x) = _
    let e : i+(q+1) = i+1+q := by omega
    constructor
    · intro h
      have t := congrArg (move D e) h
      rw [move_d, map_smul, move_move, move_same] at t
      rw [t, sign_twice]
    · intro h
      rw [← h, map_smul, move_d, sign_twice]
  constructor
  · intro h i x
    apply (aux i x).mp
    rw [h]; rfl
  · intro h; funext i; apply LinearMap.ext; intro x
    exact (aux i x).mpr (h i x)

theorem closed (f : P ⟶ HA.shiftComplex D q) :
    (derivedHomComplex P D).d q (q+1) (family f) = 0 :=
  (cycle_iff (family f)).mpr fun i x => d_map f i (i+1) x

def cycle (f : P ⟶ HA.shiftComplex D q) : (derivedHomComplex P D).cycles q :=
  (lift_exists _ q _ (closed f)).choose

theorem cycle_spec (f : P ⟶ HA.shiftComplex D q) :
    (derivedHomComplex P D).iCycles q (cycle f) = family f :=
  (lift_exists _ q _ (closed f)).choose_spec

def ofCycle (z : (derivedHomComplex P D).cycles q) : P ⟶ HA.shiftComplex D q where
  f i := ModuleCat.ofHom (((derivedHomComplex P D).iCycles q z : HomFamily P D q) i)
  comm' := by
    intro i j h; rw [ComplexShape.up_Rel] at h; subst h
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact ((cycle_iff ((derivedHomComplex P D).iCycles q z)).mp
      (congrArg (fun g : (derivedHomComplex P D).cycles q ⟶ (derivedHomComplex P D).X (q+1) => g z)
        ((derivedHomComplex P D).iCycles_d q (q+1))) i x)

theorem shift_d_apply {a b : ℤ} (h : a+1=b) (x : D.X (a+q)) :
    (HA.shiftComplex D q).d a b x = HA.shiftSign R q • D.d (a+q) (b+q) x := by
  subst b; rw [HA.shiftComplex_d]; rfl

theorem prev_sign (R : Type) [CommRing R] (q : ℤ) :
    HA.shiftSign R (q-1) = -HA.shiftSign R q := by
  have h := sign_next R (q-1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

theorem bd_at (φ : HomFamily P D (q-1)) (i : ℤ) (x : P.X i) :
    ((derivedHomComplex P D).d (q-1) q φ : HomFamily P D q) i x =
      D.d (i+(q-1)) (i+q) (φ i x) + HA.shiftSign R q •
      move D (show i+1+(q-1) = i+q by omega) (φ (i+1) (P.d i (i+1) x)) := by
  rw [delta_at (sub_add_cancel q 1), prev_sign, neg_smul, sub_neg_eq_add]

theorem boundary_iff (f : P ⟶ HA.shiftComplex D q) :
    (∃ φ, (derivedHomComplex P D).d (q-1) q φ = family f) ↔ nullChain f := by
  constructor
  · rintro ⟨φ, e⟩
    let w : HomFamily P D (q-1) := φ
    refine ⟨fun i j => if h : i-1=j then HA.shiftSign R q •
      (move D (show i+(q-1) = j+q by omega)).comp (w i) else 0, ?_⟩
    intro i x
    have h := (bd_at w i x).symm.trans (congrArg (fun a : HomFamily P D q => a i x) e)
    change _ = f.f i x at h
    rw [← h, shift_d_apply (q := q) (D := D) (sub_add_cancel i 1)]
    simp only [dif_pos rfl, dif_pos (show i+1-1=i by omega)]
    change _ = HA.shiftSign R q • D.d (i-1+q) (i+q)
      (HA.shiftSign R q • move D (show i+(q-1)=i-1+q by omega) (w i x)) +
      HA.shiftSign R q • move D (show i+1+(q-1)=i+q by omega) (w (i+1) (P.d i (i+1) x))
    rw [map_smul, d_move, sign_twice]
  · rintro ⟨h, e⟩
    refine ⟨(fun i => HA.shiftSign R q •
      (move D (show i-1+q = i+(q-1) by omega)).comp (h i (i-1)) : HomFamily P D (q-1)), ?_⟩
    funext i; apply LinearMap.ext; intro x
    rw [bd_at]
    change _ = f.f i x
    rw [e, shift_d_apply (sub_add_cancel i 1)]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, d_move, move_move, sign_twice]
    have aux (j : ℤ) (hj : j = i) (y : P.X (i+1)) :
        move D (congrArg (· + q) hj) (h (i+1) j y) = h (i+1) i y := by subst j; rfl
    exact congrArg (_ + ·) (aux _ (show i+1-1=i by omega) (P.d i (i+1) x))

def classOf (f : P ⟶ HA.shiftComplex D q) : (derivedHomComplex P D).homology q :=
  (derivedHomComplex P D).homologyπ q (cycle f)

theorem class_eq_iff (f g : P ⟶ HA.shiftComplex D q) :
    classOf f = classOf g ↔ Homotopic f g := by
  change (derivedHomComplex P D).homologyπ q (cycle f) =
    (derivedHomComplex P D).homologyπ q (cycle g) ↔ nullChain (f-g)
  rw [← sub_eq_zero, ← map_sub, kernel_iff, map_sub, cycle_spec, cycle_spec, ← boundary_iff]
  rfl

def classMap (P D : Cochains R) (q : ℤ) :
    KHom P (HA.shiftComplex D q) → ↥((derivedHomComplex P D).homology q) :=
  Quotient.lift (s := homotopySetoid P (HA.shiftComplex D q)) classOf
    (fun f g h => (class_eq_iff f g).mpr h)

theorem class_bijective (P D : Cochains R) (q : ℤ) : Function.Bijective (classMap P D q) := by
  constructor
  · intro x y
    obtain ⟨f, rfl⟩ := KHom.exists_rep x
    obtain ⟨g, rfl⟩ := KHom.exists_rep y
    exact fun h => KHom.mk_eq_mk.mpr ((class_eq_iff f g).mp h)
  · intro x
    let A := derivedHomComplex P D
    obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (A.homologyπ q)) x
    let f := ofCycle (P := P) (D := D) (q := q) z
    have hf : cycle f = z := by
      apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (A.iCycles q))
      rw [cycle_spec]; rfl
    exact ⟨KHom.mk f, (congrArg (A.homologyπ q) hf).trans hz⟩

def shiftEquiv (P D : Cochains R) (q : ℤ) :
    KHom P (HA.shiftComplex D q) ≃ ↥((derivedHomComplex P D).homology q) :=
  Equiv.ofBijective _ (class_bijective P D q)

def zeroShift (D : Cochains R) : D ≅ HA.shiftComplex D 0 where
  hom := {
    f := fun i => ModuleCat.ofHom (move D (add_zero i).symm)
    comm' := by
      intro i j h; rw [ComplexShape.up_Rel] at h; subst h
      rw [HA.shiftComplex_d]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change HA.shiftSign R 0 • D.d (i+0) (i+1+0) (move D (by omega) x) =
        move D (by omega) (D.d i (i+1) x)
      rw [d_move, move_d, show HA.shiftSign R 0 = 1 by simp [HA.shiftSign, HA.parityOf], one_smul] }
  inv := {
    f := fun i => ModuleCat.ofHom (move D (add_zero i))
    comm' := by
      intro i j h; rw [ComplexShape.up_Rel] at h; subst h
      rw [HA.shiftComplex_d]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change D.d i (i+1) (move D (by omega) x) =
        move D (by omega) (HA.shiftSign R 0 • D.d (i+0) (i+1+0) x)
      rw [d_move, show HA.shiftSign R 0 = 1 by simp [HA.shiftSign, HA.parityOf], one_smul, move_d] }
  hom_inv_id := by
    apply HomologicalComplex.hom_ext; intro i
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact move_move D (add_zero i).symm (add_zero i) x
  inv_hom_id := by
    apply HomologicalComplex.hom_ext; intro i
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact move_move D (add_zero i) (add_zero i).symm x

def postIso {D' : Cochains R} (P : Cochains R) (e : D ≅ D') : KHom P D ≃ KHom P D' where
  toFun x := KHom.comp x (KHom.mk e.hom)
  invFun x := KHom.comp x (KHom.mk e.inv)
  left_inv := by
    intro x; obtain ⟨f,rfl⟩ := KHom.exists_rep x
    simp only [KHom.comp_mk, Category.assoc, e.hom_inv_id, Category.comp_id]
  right_inv := by
    intro x; obtain ⟨f,rfl⟩ := KHom.exists_rep x
    simp only [KHom.comp_mk, Category.assoc, e.inv_hom_id, Category.comp_id]

def homotopyHZero (P D : Cochains R) : KHom P D ≃ ↥((derivedHomComplex P D).homology 0) :=
  (postIso P (zeroShift D)).trans (shiftEquiv P D 0)
end ImplicitAtlas.Full.DR.HomProduct
end
