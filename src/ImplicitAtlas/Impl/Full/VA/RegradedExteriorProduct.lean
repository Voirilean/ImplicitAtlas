import ImplicitAtlas.Specs.Full.HA.RelativeShuffle

/-! Pardon (4.2.3–5), (4.2.13). Reverse a chain pairing with the tensor sign
for the shifted first factor. This is independent of signs internal to the pairing. -/

open CategoryTheory
open scoped TensorProduct DirectSum
noncomputable section
namespace ImplicitAtlas.Full.VA
namespace RegradedPairing
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 800000
open HA

variable {R : Type} [CommRing R]
abbrev Chain (S : Type) [CommRing S] := ChainComplex (ModuleCat.{0} S) ℕ

variable {B C D : Chain R} {m n k i j t : ℤ}

abbrev rg (m : ℤ) (A : Chain R) := (regradeFunctor R m).obj A

def atDegree (A : Chain R) {a : ℤ} (p : ℕ) (h : a - (p : ℤ) = i) :
    (rg a A).X i ≅ A.X p :=
  A.extendXIso (ImplicitAtlas.chainIndex a) (i := p) h

theorem unpack (A : Chain R) {a : ℤ} (p : ℕ) (h : a - (p : ℤ) = i) (x : A.X p) :
    (atDegree A p h).hom ((atDegree A p h).inv x) = x := by
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
  rfl

theorem repack (A : Chain R) {a : ℤ} (p : ℕ) (h : a - (p : ℤ) = i) (x : (rg a A).X i) :
    (atDegree A p h).inv ((atDegree A p h).hom x) = x := by
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
  rfl

theorem high (A : Chain R) {a : ℤ} (hi : a < i) (x : (rg a A).X i) : x = 0 :=
  congrArg (fun f : (rg a A).X i ⟶ (rg a A).X i => f x)
    ((regrade_isZero_of_lt R a i A hi).eq_of_src (𝟙 _) 0)

theorem diff (A : Chain R) {a : ℤ} (p r : ℕ) (hi : a - (p : ℤ) = i)
    (hj : a - (r : ℤ) = j) (x : A.X p) :
    (rg a A).d i j ((atDegree A p hi).inv x) =
      (atDegree A r hj).inv (A.d p r x) := by
  have e : (rg a A).d i j = (atDegree A p hi).hom ≫ A.d p r ≫ (atDegree A r hj).inv :=
    A.extend_d_eq (ImplicitAtlas.chainIndex a) (i := p) (j := r) hi hj
  rw [e, ModuleCat.comp_apply, unpack, ModuleCat.comp_apply]

theorem recast (A : Chain R) {a : ℤ} {p r : ℕ} (hp : a - (p : ℤ) = i)
    (hr : a - (r : ℤ) = i) (e : p = r) (x : A.X p) :
    (atDegree A r hr).inv (relCast R (congrArg A.X e) x) = (atDegree A p hp).inv x := by
  subst r
  rfl

theorem sign_add (a b : ℤ) : shiftSign R (a + b) = shiftSign R a * shiftSign R b := by
  induction b using Int.induction_on with
  | hz =>
    have h : shiftSign R 0 = 1 := by
      unfold shiftSign
      rw [if_pos (show parityOf 0 = 0 by decide)]
    rw [add_zero, h, mul_one]
  | hp b ih => rw [← add_assoc, shiftSign_succ, ih, shiftSign_succ, mul_neg]
  | hn b ih =>
    have f (c : ℤ) : shiftSign R (c - 1) = -shiftSign R c := by
      have z := shiftSign_succ (R := R) (c - 1)
      rw [sub_add_cancel] at z
      exact (neg_eq_iff_eq_neg.mp z.symm)
    rw [← add_sub_assoc, f, ih, f, mul_neg]

theorem sign_change (m j : ℤ) (p : ℕ) :
    shiftSign R (m - (p : ℤ)) * shiftSign R (m * (j+1)) =
      shiftSign R (m * j) * (-1:R)^p := by
  have hnat : shiftSign R (p:ℤ) = (-1:R)^p := by
    induction p with
    | zero => simp only [Nat.cast_zero, pow_zero]; exact if_pos (show parityOf 0 = 0 by decide)
    | succ p ih => rw [Nat.cast_succ, shiftSign_succ, ih, pow_succ, mul_neg_one]
  have htwo (a : ℤ) : shiftSign R (a+a) = 1 := by
    rw [sign_add]
    unfold shiftSign
    split <;> simp
  rw [← sign_add, ← hnat, ← sign_add,
    show m - (p:ℤ) + m * (j+1) = (m*j + p) + ((m-p) + (m-p)) by ring, sign_add, htwo, mul_one]

abbrev Pairing (B C D : Chain R) := ∀ p q : ℕ, B.X p →ₗ[R] C.X q →ₗ[R] D.X (p+q)

def pieceAt (P : Pairing B C D) (_ht : i + j = t) (p q : ℕ) (hi : m - (p:ℤ) = i) (hj : n - (q:ℤ) = j)
    (ho : k - ((p+q : ℕ):ℤ) = t) :
    TensorProduct R ((rg m B).X i) ((rg n C).X j) →ₗ[R] (rg k D).X t :=
  shiftSign R (m*j) • (atDegree D (p+q) ho).inv.hom.comp
    ((TensorProduct.lift (P p q)).comp
      (TensorProduct.map (atDegree B p hi).hom.hom (atDegree C q hj).hom.hom))

def piece (hk : k = m+n) (P : Pairing (R := R) B C D) (ht : i+j=t) :
    TensorProduct R ((rg m B).X i) ((rg n C).X j) →ₗ[R] (rg k D).X t :=
  if ha : i ≤ m then
    if hb : j ≤ n then
      pieceAt P ht (m-i).toNat (n-j).toNat (by omega) (by omega) (by omega)
    else 0
  else 0

def total (hk : k = m+n) (P : Pairing (R := R) B C D) (t : ℤ) :
    tensorTerm (rg m B) (rg n C) t →ₗ[R] (rg k D).X t :=
  DirectSum.toModule R (TensorIdx t) ((rg k D).X t) fun ij =>
    piece hk P (i := ij.1.1) (j := ij.1.2) ij.2

theorem total_in (hk : k = m+n) (P : Pairing (R := R) B C D) (ht : i+j=t) (p q : ℕ)
    (hi : m - (p:ℤ) = i) (hj : n - (q:ℤ) = j) (x : B.X p) (y : C.X q) :
    total hk P t (tensorIn (rg m B) (rg n C) t i j ht
      ((atDegree B p hi).inv x ⊗ₜ[R] (atDegree C q hj).inv y)) =
    shiftSign R (m*j) • (atDegree D (p+q) (a := k) (i := t) (by omega)).inv (P p q x y) := by
  have good : piece hk P ht = pieceAt P ht p q hi hj (k := k) (by omega) := by
    unfold piece
    rw [dif_pos (show i ≤ m by omega), dif_pos (show j ≤ n by omega)]
    have hp : (m-i).toNat = p := by omega
    have hq : (n-j).toNat = q := by omega
    subst p
    subst q
    rfl
  unfold total tensorIn
  rw [DirectSum.toModule_lof, good]
  simp only [pieceAt, LinearMap.smul_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, unpack]

/-- Extensionality on actual nonnegative chain generators suffices even for
integer tensor degrees, since all other homogeneous summands vanish. -/
theorem onGenerators {N : Type} [AddCommGroup N] [Module R N]
    (u v : tensorTerm (rg m B) (rg n C) t →ₗ[R] N)
    (eq : ∀ (i j : ℤ) (ht : i+j=t) (p q : ℕ) (hi : m - (p:ℤ) = i) (hj : n - (q:ℤ) = j)
      (x : B.X p) (y : C.X q),
      u (tensorIn (rg m B) (rg n C) t i j ht
        ((atDegree B p hi).inv x ⊗ₜ[R] (atDegree C q hj).inv y)) =
      v (tensorIn (rg m B) (rg n C) t i j ht
        ((atDegree B p hi).inv x ⊗ₜ[R] (atDegree C q hj).inv y))) : u = v := by
  refine DirectSum.linearMap_ext R fun ⟨⟨i,j⟩,ht⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  change u (tensorIn (rg m B) (rg n C) t i j ht (x ⊗ₜ[R] y)) =
    v (tensorIn (rg m B) (rg n C) t i j ht (x ⊗ₜ[R] y))
  by_cases hi : m < i
  · rw [high B hi x, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  by_cases hj : n < j
  · rw [high C hj y, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  have hp : m - ((m-i).toNat:ℤ) = i := by omega
  have hq : n - ((n-j).toNat:ℤ) = j := by omega
  have h := eq i j ht _ _ hp hq ((atDegree B _ hp).hom x) ((atDegree C _ hq).hom y)
  rw [repack, repack] at h
  exact h

/-- Totalization of the chain pairing, including both axes of the first quadrant. -/
def build (hk : k = m+n) (P : Pairing B C D)
    (hp : ∀ (p q : ℕ) (x : B.X (p+1)) (y : C.X (q+1)),
      D.d (p+1+(q+1)) (p+1+q) (P (p+1) (q+1) x y) =
      HA.relCast R (congrArg D.X (show p+(q+1) = p+1+q by omega))
        (P p (q+1) (B.d (p+1) p x) y) + (-1:R)^(p+1) • P (p+1) q x (C.d (q+1) q y))
    (hl : ∀ (q : ℕ) (x : B.X 0) (y : C.X (q+1)),
      D.d (0+(q+1)) (0+q) (P 0 (q+1) x y) = P 0 q x (C.d (q+1) q y))
    (hr : ∀ (p : ℕ) (x : B.X (p+1)) (y : C.X 0),
      D.d (p+1+0) (p+0) (P (p+1) 0 x y) = P p 0 (B.d (p+1) p x) y) :
    tensorCx (rg m B) (rg n C) ⟶ rg k D where
  f r := ModuleCat.ofHom (total hk P r)
  comm' := by
    intro t u hu
    rw [ComplexShape.up_Rel] at hu
    subst u
    rw [tensorCx_d]
    apply ModuleCat.hom_ext
    change ((rg k D).d t (t + 1)).hom.comp (total hk P t) =
      (total hk P (t+1)).comp (tensorD (rg m B) (rg n C) t)
    apply onGenerators
    intro i j ht p q hi hj x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorD_in, map_add, map_smul, total_in, map_smul]
    cases p with
    | zero =>
      rw [high B (a := m) (i := i+1) (by omega) ((rg m B).d i (i+1) _),
        TensorProduct.zero_tmul, map_zero, map_zero, @zero_add ↥((rg k D).X (t+1)) _ _]
      cases q with
      | zero =>
        rw [high C (a := n) (i := j+1) (by omega) ((rg n C).d j (j+1) _),
          TensorProduct.tmul_zero, map_zero, map_zero, smul_zero]
        exact high D (by omega) _
      | succ q =>
        rw [diff C (q+1) q hj (j := j+1) (by omega), total_in,
          diff D (0+(q+1)) (0+q) (i := t) (j := t+1) (a := k) (by omega) (by omega),
          hl, smul_smul, show shiftSign R i * shiftSign R (m*(j+1)) =
            shiftSign R (m*j) by rw [← hi, sign_change, pow_zero, mul_one]]
    | succ p =>
      rw [diff B (p+1) p hi (j := i+1) (by omega), total_in]
      cases q with
      | zero =>
        rw [high C (a := n) (i := j+1) (by omega) ((rg n C).d j (j+1) _),
          TensorProduct.tmul_zero, map_zero, map_zero, smul_zero, @add_zero ↥((rg k D).X (t+1)) _ _,
          diff D (p+1+0) (p+0) (i := t) (j := t+1) (a := k) (by omega) (by omega), hr]
      | succ q =>
        rw [diff C (q+1) q hj (j := j+1) (by omega), total_in,
          diff D (p+1+(q+1)) (p+1+q) (i := t) (j := t+1) (a := k) (by omega) (by omega),
          hp, map_add, map_smul,
          recast D (a := k) (i := t+1) (p := p+(q+1)) (r := p+1+q) (by omega) (by omega) (by omega),
          smul_add, smul_smul, smul_smul,
          show shiftSign R i * shiftSign R (m*(j+1)) =
            shiftSign R (m*j) * (-1:R)^(p+1) by rw [← hi, sign_change]]

theorem map_degree {B' : Chain R} (f : B ⟶ B') (p : ℕ) (hi : m - (p:ℤ) = i) (x : B.X p) :
    ((regradeFunctor R m).map f).f i ((atDegree B p hi).inv x) =
      (atDegree B' p hi).inv (f.f p x) := by
  have e : ((regradeFunctor R m).map f).f i =
      (atDegree B p hi).hom ≫ f.f p ≫ (atDegree B' p hi).inv :=
    HomologicalComplex.extendMap_f f (ImplicitAtlas.chainIndex m) (i := p) hi
  rw [e, ModuleCat.comp_apply, unpack, ModuleCat.comp_apply]

/-- The component formula in the statement already fixes the morphism in every
degree. This lets any witness of the existence assertion be used in `natural`. -/
theorem components (hk : k = m+n) (P : Pairing B C D)
    (F : tensorCx (rg m B) (rg n C) ⟶ rg k D)
    (h : ∀ (p q : ℕ) (x : B.X p) (y : C.X q),
      F.f (k - ((p+q:ℕ):ℤ))
        (tensorIn (rg m B) (rg n C) (k - ((p+q:ℕ):ℤ)) (m - p) (n - q) (by omega)
          ((regradeIso R m B p).inv x ⊗ₜ[R] (regradeIso R n C q).inv y)) =
      shiftSign R (m * (n - q)) • (regradeIso R k D (p+q)).inv (P p q x y))
    (t : ℤ) : F.f t = ModuleCat.ofHom (total hk P t) := by
  apply ModuleCat.hom_ext
  change (F.f t).hom = total hk P t
  apply onGenerators
  intro i j ht p q hi hj x y
  rw [total_in]
  have hsum : k - ((p+q:ℕ):ℤ) = t := by omega
  subst i
  subst j
  subst hsum
  exact h p q x y

/-- A commutative square on chain pairings induces a commutative square of complexes.
The factors on the two sides carry the same shifts. -/
theorem natural {B' C' D' : Chain R} (hk : k = m + n)
    (P : Pairing B C D) (Q : Pairing B' C' D')
    (f : B ⟶ B') (g : C ⟶ C') (h : D ⟶ D')
    (square : ∀ (p q : ℕ) (x : B.X p) (y : C.X q),
      h.f (p+q) (P p q x y) = Q p q (f.f p x) (g.f q y))
    (F : tensorCx (rg m B) (rg n C) ⟶ rg k D)
    (G : tensorCx (rg m B') (rg n C') ⟶ rg k D')
    (hF : ∀ t, F.f t = ModuleCat.ofHom (total hk P t))
    (hG : ∀ t, G.f t = ModuleCat.ofHom (total hk Q t)) :
    F ≫ (regradeFunctor R k).map h =
      tensorMap ((regradeFunctor R m).map f) ((regradeFunctor R n).map g) ≫ G := by
  apply HomologicalComplex.hom_ext
  intro t
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hF, hG]
  apply ModuleCat.hom_ext
  change (((regradeFunctor R k).map h).f t).hom.comp (total hk P t) =
    (total hk Q t).comp (tensorMapAux ((regradeFunctor R m).map f) ((regradeFunctor R n).map g) t)
  apply onGenerators
  intro i j ht p q hi hj x y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorMapAux_in, map_degree, map_degree,
    total_in, total_in, map_smul, map_degree, square]

end RegradedPairing

open RegradedPairing
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

/-- The reverse-graded exterior product in Pardon (4.2.13). -/
theorem adjoin_regraded_product (R : Type) [CommRing R] (B C D : ChainComplex (ModuleCat.{0} R) ℕ) (m n k : ℤ) (hk : k = m + n)
    (P : ∀ p q : ℕ, B.X p →ₗ[R] C.X q →ₗ[R] D.X (p+q))
    (hp : ∀ (p q : ℕ) (x : B.X (p+1)) (y : C.X (q+1)),
      D.d (p+1+(q+1)) (p+1+q) (P (p+1) (q+1) x y) =
      HA.relCast R (congrArg D.X (show p+(q+1) = p+1+q by omega))
        (P p (q+1) (B.d (p+1) p x) y) + (-1:R)^(p+1) • P (p+1) q x (C.d (q+1) q y))
    (hl : ∀ (q : ℕ) (x : B.X 0) (y : C.X (q+1)),
      D.d (0+(q+1)) (0+q) (P 0 (q+1) x y) = P 0 q x (C.d (q+1) q y))
    (hr : ∀ (p : ℕ) (x : B.X (p+1)) (y : C.X 0),
      D.d (p+1+0) (p+0) (P (p+1) 0 x y) = P p 0 (B.d (p+1) p x) y) :
    ∃ F : HA.tensorCx ((HA.regradeFunctor R m).obj B) ((HA.regradeFunctor R n).obj C) ⟶
        (HA.regradeFunctor R k).obj D,
      ∀ (p q : ℕ) (x : (B).X p) (y : (C).X q),
      (F).f (k - ((p+q : ℕ) : ℤ))
        (HA.tensorIn ((HA.regradeFunctor R m).obj (B)) ((HA.regradeFunctor R n).obj (C))
          (k - ((p+q : ℕ) : ℤ)) (m - (p:ℤ)) (n - (q:ℤ)) (by omega)
          (((HA.regradeIso R m (B) p).inv x) ⊗ₜ[R] ((HA.regradeIso R n (C) q).inv y))) =
      HA.shiftSign R (m * (n - (q:ℤ))) • (HA.regradeIso R k (D) (p+q)).inv (P p q x y) := by
  refine ⟨build hk P hp hl hr, ?_⟩
  intro p q x y
  exact total_in hk P (i := m - p) (j := n - q) (t := k - ((p+q:ℕ):ℤ))
    (by omega) p q rfl rfl x y

end ImplicitAtlas.Full.VA
end
