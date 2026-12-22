import ImplicitAtlas.Specs.Full.DR.ProjectiveModels

/-! Pardon (A.9.11), (5.4.1). The unbounded product Hom, not the group of maps
in the derived category. We implement the usual degree convention first. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.DR
variable {R : Type} [CommRing R]

abbrev HomFamily (P D : Cochains R) (q : ℤ) := ∀ i : ℤ, P.X i →ₗ[R] D.X (i+q)

namespace HomProduct

def move (D : Cochains R) {a b : ℤ} (h : a = b) : D.X a →ₗ[R] D.X b :=
  (eqToHom (congrArg D.X h)).hom

@[simp] theorem move_same (D : Cochains R) (i : ℤ) (x : D.X i) : move D (rfl : i = i) x = x := rfl

theorem move_d (D : Cochains R) {a b : ℤ} (h : a = b) (i : ℤ) (x : D.X i) :
    move D h (D.d i a x) = D.d i b x := by subst b; rfl

theorem d_move (D : Cochains R) {a b : ℤ} (h : a = b) (j : ℤ) (x : D.X a) :
    D.d b j (move D h x) = D.d a j x := by subst b; rfl

theorem d2 (D : Cochains R) (i j k : ℤ) (x : D.X i) : D.d j k (D.d i j x) = 0 :=
  congrArg (fun f : D.X i ⟶ D.X k => f x) (D.d_comp_d i j k)

theorem sign_next (R : Type) [CommRing R] (q : ℤ) :
    HA.shiftSign R (q+1) = -HA.shiftSign R q := by
  unfold HA.shiftSign
  rw [HA.parityOf_succ]
  generalize HA.parityOf q = a
  fin_cases a <;> norm_num
  exact fun h => False.elim (h (by decide))

theorem sign_twice (q : ℤ) {M : Type} [AddCommGroup M] [Module R M] (x : M) :
    HA.shiftSign R q • HA.shiftSign R q • x = x := by
  unfold HA.shiftSign
  split <;> simp

def delta (P D : Cochains R) (q : ℤ) :
    HomFamily P D q →ₗ[R] HomFamily P D (q+1) where
  toFun φ i := (D.d (i+q) (i+(q+1))).hom.comp (φ i) -
    HA.shiftSign R q • ((move D (show i+1+q = i+(q+1) by omega)).comp
      ((φ (i+1)).comp (P.d i (i+1)).hom))
  map_add' φ ψ := by
    funext i; apply LinearMap.ext; intro x
    simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, smul_add]
    abel
  map_smul' a φ := by
    funext i; apply LinearMap.ext; intro x
    simp only [RingHom.id_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, smul_sub]
    rw [smul_comm a (HA.shiftSign R q)]

theorem delta_apply {P D : Cochains R} {q : ℤ} (φ : HomFamily P D q) (i : ℤ) (x : P.X i) :
    delta P D q φ i x = D.d (i+q) (i+(q+1)) (φ i x) -
      HA.shiftSign R q • move D (show i+1+q = i+(q+1) by omega) (φ (i+1) (P.d i (i+1) x)) := rfl

theorem delta_sq (P D : Cochains R) (q : ℤ) (φ : HomFamily P D q) :
    delta P D (q+1) (delta P D q φ) = 0 := by
  funext i; apply LinearMap.ext; intro x
  rw [delta_apply, delta_apply, delta_apply]
  simp only [map_sub, map_smul, d2, d_move, move_d, map_zero, smul_zero,
    sub_zero, zero_sub, sign_next, neg_smul, sub_self]
  rfl
end HomProduct

open HomProduct

def derivedHomComplex (P D : Cochains R) : Cochains R :=
  CochainComplex.of (fun q => ModuleCat.of R (HomFamily P D q))
    (fun q => ModuleCat.ofHom (delta P D q)) (fun q =>
      ModuleCat.hom_ext (LinearMap.ext (delta_sq P D q)))

theorem derivedHom_term {C : Cochains R} (P : Model C) (D : Cochains R) (q : ℤ) :
    (derivedHomComplex P.source D).X q =
    ModuleCat.of R (∀ i : ℤ, P.source.X i →ₗ[R] D.X (i+q)) := rfl

theorem derivedHom_d (P D : Cochains R) (q : ℤ) :
    (derivedHomComplex P D).d q (q+1) = ModuleCat.ofHom (delta P D q) :=
  CochainComplex.of_d _ _ _ q

def dualCycle (P : Cochains R) (M : ModuleCat.{0} R) (d : ℤ) (u : P.X d →ₗ[R] M) : Prop :=
  ∀ x : P.X (d-1), u (P.d (d-1) d x) = 0

def dualBoundary (P : Cochains R) (M : ModuleCat.{0} R) (d : ℤ) (u : P.X d →ₗ[R] M) : Prop :=
  ∃ v : P.X (d+1) →ₗ[R] M, ∀ x : P.X d, u x = v (P.d d (d+1) x)

namespace HomProduct

variable {P P' D D' : Cochains R}

theorem move_map (u : D ⟶ D') {a b : ℤ} (h : a = b) (x : D.X a) :
    move D' h (u.f a x) = u.f b (move D h x) := by subst b; rfl

theorem d_map (u : D ⟶ D') (a b : ℤ) (x : D.X a) :
    D'.d a b (u.f a x) = u.f b (D.d a b x) :=
  congrArg (fun f : D.X a ⟶ D'.X b => f x) (u.comm a b)

def action (u : P' ⟶ P) (v : D ⟶ D') (q : ℤ) :
    HomFamily P D q →ₗ[R] HomFamily P' D' q where
  toFun φ i := (v.f (i+q)).hom.comp ((φ i).comp (u.f i).hom)
  map_add' φ ψ := by
    funext i; apply LinearMap.ext; intro x
    simp only [Pi.add_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' r φ := by
    funext i; apply LinearMap.ext; intro x
    simp only [RingHom.id_apply, Pi.smul_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]

theorem action_apply (u : P' ⟶ P) (v : D ⟶ D') (q : ℤ) (φ : HomFamily P D q) i x :
    action u v q φ i x = v.f (i+q) (φ i (u.f i x)) := rfl

theorem action_delta (u : P' ⟶ P) (v : D ⟶ D') (q : ℤ) (φ : HomFamily P D q) :
    action u v (q+1) (delta P D q φ) = delta P' D' q (action u v q φ) := by
  funext i; apply LinearMap.ext; intro x
  simp only [action_apply, delta_apply, d_map, map_sub, map_smul, move_map]

end HomProduct

def derivedHomMap {P P' D D' : Cochains R} (u : P' ⟶ P) (v : D ⟶ D') :
    derivedHomComplex P D ⟶ derivedHomComplex P' D' where
  f i := ModuleCat.ofHom (action u v i)
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst h
    rw [derivedHom_d, derivedHom_d]
    exact ModuleCat.hom_ext (LinearMap.ext (fun x => (action_delta u v i x).symm))

theorem derivedHomMap_id (P D : Cochains R) :
    derivedHomMap (𝟙 P) (𝟙 D) = 𝟙 (derivedHomComplex P D) :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

theorem derivedHomMap_comp {P P' P'' D D' D'' : Cochains R} (u : P' ⟶ P) (v : D ⟶ D')
    (u' : P'' ⟶ P') (v' : D' ⟶ D'') :
    derivedHomMap u v ≫ derivedHomMap u' v' = derivedHomMap (u' ≫ u) (v ≫ v') :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- In independent parity, the sign depends on the parity ε of the map, not q.
The fibre at charge a is the ordinary complex on components of parity i+a.
Its differential is odd and shifts the total degree by one. -/
def parityStrand (P : HA.BigradedComplex R) (a : ZMod 2) : Cochains R :=
  CochainComplex.of (fun i => P.X i (HA.parityOf i + a))
    (fun i => P.d i (HA.parityOf i + a) ≫
      eqToHom (congrArg (P.X (i+1)) (show HA.parityOf i + a + 1 = HA.parityOf (i+1) + a by
        rw [HA.parityOf_succ]; abel))) (fun i => by
          have aux : ∀ (b c : ZMod 2) (h : b + 1 = c),
              P.d i b ≫ eqToHom (congrArg (P.X (i+1)) h) ≫ P.d (i+1) c = 0 := by
            intro b c h; subst c; simpa using P.d_squared i b
          rw [Category.assoc, ← Category.assoc (eqToHom _), ← Category.assoc, aux,
            Limits.zero_comp]
          rw [HA.parityOf_succ]; abel)

/-- Twist the differential, without moving the terms. -/
def parityTwist (P : Cochains R) (b : ZMod 2) : Cochains R :=
  CochainComplex.of P.X
    (fun i => P.d i (i+1) ≫ HA.scalarHom (HA.exchangeSign R b 1) _)
    (fun i => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change HA.exchangeSign R b 1 • P.d (i+1) (i+1+1)
        (HA.exchangeSign R b 1 • P.d i (i+1) x) = 0
      rw [map_smul, d2, smul_zero, smul_zero])

/-- Product over source charges a. The block b consists of maps of bidegree
(q, q mod 2 + b). Thus an odd map of even degree also gets the odd sign. -/
def superHomBlock (P D : HA.BigradedComplex R) (a b : ZMod 2) : Cochains R :=
  derivedHomComplex (parityTwist (parityStrand P a) b) (parityStrand D (a+b))

theorem superHomSign (R : Type) [CommRing R] (q : ℤ) (b : ZMod 2) :
    HA.shiftSign R q * HA.exchangeSign R b 1 = HA.exchangeSign R (HA.parityOf q + b) 1 := by
  unfold HA.shiftSign HA.exchangeSign
  generalize HA.parityOf q = a
  fin_cases a <;> fin_cases b <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

end ImplicitAtlas.Full.DR
end
