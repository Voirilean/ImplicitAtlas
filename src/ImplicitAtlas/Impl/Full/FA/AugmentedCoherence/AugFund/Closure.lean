import Mathlib
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Retr
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Algebra
import ImplicitAtlas.Impl.Full.FA.SystemLift.Tensor
import ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.Main
import ImplicitAtlas.Specs.Full.FA.TensorFamily

/-!
# Closure properties of contractions onto the coefficient ring

Contractions are transported along homotopy retractions, and are stable under the unit and under
tensor products of supercomplexes.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund

open CategoryTheory MonoidalCategory ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CofibrantExists
open ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression
open scoped TensorProduct

variable {R : Type} [CommRing R]

namespace Retr

variable {C D : SuperComplex R}

/-- The coefficient of a cochain of any degree. -/
def kap (ρ : Retr C) (j : ℤ) : C.X j →ₗ[R] R :=
  if h : j = 0 then ρ.f ∘ₗ (eqToHom (congrArg C.X h)).hom else 0

/-- The unit cycle, extended by zero to all degrees. -/
def eps (ρ : Retr C) (j : ℤ) : C.X j :=
  if h : j = 0 then (eqToHom (congrArg C.X h.symm)).hom ρ.e else 0

theorem kap_zero (ρ : Retr C) : ρ.kap 0 = ρ.f := by
  refine LinearMap.ext fun x => ?_
  simp [kap]

theorem eps_zero (ρ : Retr C) : ρ.eps 0 = ρ.e := by
  simp [eps]

theorem kap_ne (ρ : Retr C) (j : ℤ) (hj : j ≠ 0) : ρ.kap j = 0 := dif_neg hj

theorem d_eps (ρ : Retr C) (j k : ℤ) (h : j + 1 = k) : (C.d j k).hom (ρ.eps j) = 0 := by
  by_cases hj : j = 0
  · subst hj
    obtain rfl : k = 1 := by omega
    rw [eps_zero]
    exact ρ.de
  · rw [eps, dif_neg hj, map_zero]

theorem kap_d (ρ : Retr C) (i j : ℤ) (h : i + 1 = j) (x : C.X i) :
    ρ.kap j ((C.d i j).hom x) = 0 := by
  by_cases hj : j = 0
  · subst hj
    obtain rfl : i = -1 := by omega
    rw [kap_zero]
    exact ρ.fd x
  · rw [kap_ne _ _ hj, LinearMap.zero_apply]

theorem htpy_all (ρ : Retr C) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (x : C.X j) :
    x = ρ.kap j x • ρ.eps j + (C.d i j).hom (ρ.h j i x) + ρ.h k j ((C.d j k).hom x) := by
  by_cases hj : j = 0
  · subst hj
    obtain rfl : i = -1 := by omega
    obtain rfl : k = 1 := by omega
    rw [kap_zero, eps_zero]
    exact ρ.htpy0 x
  · rw [kap_ne _ _ hj, LinearMap.zero_apply, zero_smul, zero_add]
    exact ρ.htpy i j k hj hij hjk x

/-- Transport along a homotopy retraction `s r = 1 + d K + K d` with `r s = 1`. -/
def ofRetract (ρ : Retr D) (r : C ⟶ D) (s : D ⟶ C) (K : ∀ j i : ℤ, C.X j →ₗ[R] C.X i)
    (hsr : s ≫ r = 𝟙 D)
    (hK : ∀ i j k : ℤ, i + 1 = j → j + 1 = k → ∀ x : C.X j,
      (s.f j).hom ((r.f j).hom x) = x + (C.d i j).hom (K j i x) + K k j ((C.d j k).hom x)) :
    Retr C where
  e := (s.f 0).hom ρ.e
  f := ρ.f ∘ₗ (r.f 0).hom
  h j i := (s.f i).hom ∘ₗ ρ.h j i ∘ₗ (r.f j).hom - K j i
  de := by
    have := congrArg (fun φ => φ.hom ρ.e) (s.comm 0 1)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [this, ρ.de, map_zero]
  fd y := by
    have := congrArg (fun φ => φ.hom y) (r.comm (-1) 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [LinearMap.comp_apply, ← this, ρ.fd]
  fe := by
    have := congrArg (fun φ : D ⟶ D => (φ.f 0).hom ρ.e) hsr
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at this
    rw [LinearMap.comp_apply, this, ρ.fe]
  htpy0 x := by
    have hs : ∀ (a b : ℤ) (y : D.X a),
        (C.d a b).hom ((s.f a).hom y) = (s.f b).hom ((D.d a b).hom y) := fun a b y => by
      have := congrArg (fun φ => φ.hom y) (s.comm a b)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    have hr : ∀ (a b : ℤ) (y : C.X a),
        (D.d a b).hom ((r.f a).hom y) = (r.f b).hom ((C.d a b).hom y) := fun a b y => by
      have := congrArg (fun φ => φ.hom y) (r.comm a b)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    have h1 := hK (-1) 0 1 (by omega) (by omega) x
    have h2 := congrArg (s.f 0).hom (ρ.htpy0 ((r.f 0).hom x))
    simp only [map_add, map_smul] at h2
    rw [h1, hr 0 1, ← hs (-1) 0] at h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    linear_combination (norm := abel) h2
  htpy i j k hj hij hjk x := by
    have hs : ∀ (a b : ℤ) (y : D.X a),
        (C.d a b).hom ((s.f a).hom y) = (s.f b).hom ((D.d a b).hom y) := fun a b y => by
      have := congrArg (fun φ => φ.hom y) (s.comm a b)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    have hr : ∀ (a b : ℤ) (y : C.X a),
        (D.d a b).hom ((r.f a).hom y) = (r.f b).hom ((C.d a b).hom y) := fun a b y => by
      have := congrArg (fun φ => φ.hom y) (r.comm a b)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
    have h1 := hK i j k hij hjk x
    have h2 := congrArg (s.f j).hom (ρ.htpy i j k hj hij hjk ((r.f j).hom x))
    simp only [map_add] at h2
    rw [h1, hr j k, ← hs i j] at h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    linear_combination (norm := abel) h2

/-- Transport along an isomorphism. -/
def ofIso (ρ : Retr D) (α : C ≅ D) : Retr C :=
  ρ.ofRetract α.hom α.inv (fun _ _ => 0) α.inv_hom_id (fun i j k _ _ x => by
    have := congrArg (fun φ : C ⟶ C => (φ.f j).hom x) α.hom_inv_id
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at this
    simp [this])

/-- The contraction of the unit. -/
def unit : Retr (𝟙_ (SuperComplex R)) where
  e := constEquiv R 1
  f := (constEquiv R).symm.toLinearMap
  h _ _ := 0
  de := @Subsingleton.elim _ (constModule_vanish 1 one_ne_zero) _ _
  fd y := by
    have : y = 0 := @Subsingleton.elim _ (constModule_vanish (-1) (by omega)) _ _
    rw [this, map_zero, map_zero]
  fe := (constEquiv R).symm_apply_apply 1
  htpy0 x := by
    simp only [LinearEquiv.coe_coe, LinearMap.zero_apply, map_zero, add_zero]
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  htpy _ j _ hj _ _ x := @Subsingleton.elim _ (constModule_vanish j hj) _ _

section Tensor

/-- The tensor of two cochains as a bilinear map. -/
def tBil (C D : SuperComplex R) (p q n : ℤ) (h : p + q = n) :
    C.X p →ₗ[R] D.X q →ₗ[R] (C ⊗ D).X n :=
  (TensorProduct.mk R (C.X p) (D.X q)).compr₂ (tι C D p q n h).hom

theorem tBil_eq (p q n : ℤ) (h : p + q = n) (x : C.X p) (y : D.X q) :
    tBil C D p q n h x y = FreeResolution.tensorElem C D p q n h x y := rfl

theorem tdesc_tBil {n : ℤ} {A : ModuleCat.{0} R} (φ : ∀ p q, p + q = n → (C.X p ⊗ D.X q ⟶ A))
    (p q : ℤ) (h : p + q = n) (x : C.X p) (y : D.X q) :
    (tdesc φ).hom (tBil C D p q n h x y) = (φ p q h).hom (x ⊗ₜ[R] y) :=
  congrArg (fun k => k.hom (x ⊗ₜ[R] y)) (tι_tdesc φ p q h)

theorem d_tBil (p q n : ℤ) (h : p + q = n) (x : C.X p) (y : D.X q) (m : ℤ) (hm : n + 1 = m)
    (p' q' : ℤ) (hp : p + 1 = p') (hq : q + 1 = q') :
    ((C ⊗ D).d n m).hom (tBil C D p q n h x y) =
      tBil C D p' q m (by omega) ((C.d p p').hom x) y +
        ((Int.negOnePow p : ℤˣ) : ℤ) • tBil C D p q' m (by omega) x ((D.d q q').hom y) := by
  subst hm hp hq
  exact SystemLift.d_tensorElem C D p q n h x y (by omega) (by omega)

theorem hom_ext_tBil {n : ℤ} {A : ModuleCat.{0} R} (a b : (C ⊗ D).X n →ₗ[R] A)
    (h : ∀ p q (hpq : p + q = n) (x : C.X p) (y : D.X q),
      a (tBil C D p q n hpq x y) = b (tBil C D p q n hpq x y)) : a = b := by
  have : ModuleCat.ofHom a = ModuleCat.ofHom b := by
    refine t_ext fun p q hpq => ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact h p q hpq x y
  exact congrArg (fun k => k.hom) this

variable (ρ : Retr C) (σ : Retr D)

/-- The coefficient of a degree zero tensor. -/
def fT : (C ⊗ D).X 0 →ₗ[R] R :=
  (tdesc (X := C) (Y := D) (n := 0) (A := ModuleCat.of R R) fun p q _ =>
    ModuleCat.ofHom (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (ρ.kap p) (σ.kap q)))).hom

theorem fT_tBil (p q : ℤ) (h : p + q = 0) (x : C.X p) (y : D.X q) :
    fT ρ σ (tBil C D p q 0 h x y) = ρ.kap p x * σ.kap q y :=
  (tdesc_tBil (A := ModuleCat.of R R) (fun p q _ => ModuleCat.ofHom
    (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (ρ.kap p) (σ.kap q)))) p q h x y).trans rfl

/-- The components of the tensor contraction. -/
def tH (i p q : ℤ) (h : p + q = i + 1) : C.X p →ₗ[R] D.X q →ₗ[R] (C ⊗ D).X i :=
  (tBil C D (p - 1) q i (by omega)).compl₁₂ (ρ.h p (p - 1)) LinearMap.id +
    (tBil C D p (q - 1) i (by omega)).compl₁₂
      (LinearMap.toSpanSingleton R (C.X p) (ρ.eps p) ∘ₗ ρ.kap p) (σ.h q (q - 1))

def tHm (j i : ℤ) (h : i + 1 = j) : (C ⊗ D).X j ⟶ (C ⊗ D).X i :=
  tdesc fun p q hpq => ModuleCat.ofHom (TensorProduct.lift (tH ρ σ i p q (by omega)))

theorem tHm_tBil (j i : ℤ) (h : i + 1 = j) (p q : ℤ) (hpq : p + q = j) (x : C.X p) (y : D.X q) :
    (tHm ρ σ j i h).hom (tBil C D p q j hpq x y) =
      tBil C D (p - 1) q i (by omega) (ρ.h p (p - 1) x) y +
        tBil C D p (q - 1) i (by omega) (ρ.kap p x • ρ.eps p) (σ.h q (q - 1) y) := by
  rw [tHm, tdesc_tBil]
  rfl

theorem tBil_d_left {c a a' q n : ℤ} (e : a = a') (h : a + q = n) (z : C.X c) (y : D.X q) :
    tBil C D a q n h ((C.d c a).hom z) y = tBil C D a' q n (by omega) ((C.d c a').hom z) y := by
  subst e
  rfl

theorem tBil_d_right {c b b' p n : ℤ} (e : b = b') (h : p + b = n) (x : C.X p) (z : D.X c) :
    tBil C D p b n h x ((D.d c b).hom z) = tBil C D p b' n (by omega) x ((D.d c b').hom z) := by
  subst e
  rfl

theorem tBil_h_left {c b b' q n : ℤ} (e : b = b') (h : b + q = n) (z : C.X c) (y : D.X q) :
    tBil C D b q n h (ρ.h c b z) y = tBil C D b' q n (by omega) (ρ.h c b' z) y := by
  subst e
  rfl

theorem tBil_h_right {c b b' p n : ℤ} (e : b = b') (h : p + b = n) (x : C.X p) (z : D.X c) :
    tBil C D p b n h x (σ.h c b z) = tBil C D p b' n (by omega) x (σ.h c b' z) := by
  subst e
  rfl

set_option maxHeartbeats 4000000 in
theorem tensor_key (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (p q : ℤ) (hpq : p + q = j)
    (x : C.X p) (y : D.X q) :
    tBil C D p q j hpq x y =
      tBil C D p q j hpq (ρ.kap p x • ρ.eps p) (σ.kap q y • σ.eps q) +
        ((C ⊗ D).d i j).hom ((tHm ρ σ j i hij).hom (tBil C D p q j hpq x y)) +
          (tHm ρ σ k j hjk).hom (((C ⊗ D).d j k).hom (tBil C D p q j hpq x y)) := by
  set πx := ρ.kap p x • ρ.eps p with hπx
  set πy := σ.kap q y • σ.eps q with hπy
  have hx := ρ.htpy_all (p - 1) p (p + 1) (by omega) rfl x
  have hy := σ.htpy_all (q - 1) q (q + 1) (by omega) rfl y
  rw [← hπx] at hx
  rw [← hπy] at hy
  have dπx : (C.d p (p + 1)).hom πx = 0 := by
    rw [hπx, map_smul, ρ.d_eps p (p + 1) rfl, smul_zero]
  have κdx : ρ.kap (p + 1) ((C.d p (p + 1)).hom x) = 0 := ρ.kap_d p (p + 1) rfl x
  have sgn : p ≠ 0 → πx = 0 := fun hp => by rw [hπx, ρ.kap_ne p hp]; simp
  rw [tHm_tBil, map_add, d_tBil (p - 1) q i _ _ _ j hij (p - 1 + 1) (q + 1) rfl rfl,
    d_tBil p (q - 1) i _ _ _ j hij (p + 1) (q - 1 + 1) rfl rfl,
    d_tBil p q j hpq x y k hjk (p + 1) (q + 1) rfl rfl, map_add, map_zsmul, tHm_tBil, tHm_tBil,
    ← hπx, dπx, κdx, zero_smul]
  rw [tBil_d_left (show p - 1 + 1 = p by ring), tBil_d_right (show q - 1 + 1 = q by ring),
    tBil_h_left ρ (show p + 1 - 1 = p by ring), tBil_h_right σ (show q + 1 - 1 = q by ring)]
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add]
  have e1 : tBil C D p q j hpq x y =
      tBil C D p q j hpq πx y +
        tBil C D p q j hpq ((C.d (p - 1) p).hom (ρ.h p (p - 1) x)) y +
          tBil C D p q j hpq (ρ.h (p + 1) p ((C.d p (p + 1)).hom x)) y := by
    conv_lhs => rw [hx]
    simp only [map_add, LinearMap.add_apply]
  have e2 : tBil C D p q j hpq πx y =
      tBil C D p q j hpq πx πy +
        tBil C D p q j hpq πx ((D.d (q - 1) q).hom (σ.h q (q - 1) y)) +
          tBil C D p q j hpq πx (σ.h (q + 1) q ((D.d q (q + 1)).hom y)) := by
    conv_lhs => rw [hy]
    simp only [map_add]
  have s1 : Int.negOnePow (p - 1) = -Int.negOnePow p := by
    rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
  have e3 : ((Int.negOnePow p : ℤˣ) : ℤ) • tBil C D p q j hpq πx
        ((D.d (q - 1) q).hom (σ.h q (q - 1) y)) =
      tBil C D p q j hpq πx ((D.d (q - 1) q).hom (σ.h q (q - 1) y)) := by
    by_cases hp : p = 0
    · subst hp
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
    · rw [sgn hp, map_zero, LinearMap.zero_apply, smul_zero]
  have e4 : ((Int.negOnePow p : ℤˣ) : ℤ) • tBil C D p q j hpq πx
        (σ.h (q + 1) q ((D.d q (q + 1)).hom y)) =
      tBil C D p q j hpq πx (σ.h (q + 1) q ((D.d q (q + 1)).hom y)) := by
    by_cases hp : p = 0
    · subst hp
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
    · rw [sgn hp, map_zero, LinearMap.zero_apply, smul_zero]
  rw [s1, Units.val_neg, neg_smul, smul_add, e3, e4]
  conv_lhs => rw [e1, e2]
  abel

set_option maxHeartbeats 4000000 in
/-- The contraction of a tensor product. -/
def tensor : Retr (C ⊗ D) where
  e := tBil C D 0 0 0 (add_zero 0) ρ.e σ.e
  f := fT ρ σ
  h j i := if h : i + 1 = j then (tHm ρ σ j i h).hom else 0
  de := by
    rw [d_tBil 0 0 0 _ _ _ 1 (by omega) 1 1 (by omega) (by omega), ρ.de, σ.de]
    simp
  fd y := by
    have : fT ρ σ ∘ₗ ((C ⊗ D).d (-1) 0).hom = 0 := by
      refine hom_ext_tBil (A := ModuleCat.of R R) _ _ fun p q hpq a b => ?_
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [d_tBil p q (-1) hpq a b 0 (by omega) (p + 1) (q + 1) rfl rfl, map_add, map_zsmul,
        fT_tBil, fT_tBil, ρ.kap_d p (p + 1) rfl, σ.kap_d q (q + 1) rfl]
      simp
    exact LinearMap.congr_fun this y
  fe := by
    rw [fT_tBil]
    simp only [kap_zero, ρ.fe, σ.fe, mul_one]
  htpy0 z := by
    have key : (LinearMap.id : (C ⊗ D).X 0 →ₗ[R] (C ⊗ D).X 0) =
        (LinearMap.toSpanSingleton R _ (tBil C D 0 0 0 (add_zero 0) ρ.e σ.e)) ∘ₗ fT ρ σ +
          ((C ⊗ D).d (-1) 0).hom ∘ₗ (tHm ρ σ 0 (-1) (by omega)).hom +
          (tHm ρ σ 1 0 (by omega)).hom ∘ₗ ((C ⊗ D).d 0 1).hom := by
      refine hom_ext_tBil (A := (C ⊗ D).X 0) _ _ fun p q hpq x y => ?_
      simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.toSpanSingleton_apply]
      rw [fT_tBil]
      have h := tensor_key ρ σ (-1) 0 1 (by omega) (by omega) p q hpq x y
      have e : tBil C D p q 0 hpq (ρ.kap p x • ρ.eps p) (σ.kap q y • σ.eps q) =
          (ρ.kap p x * σ.kap q y) • tBil C D 0 0 0 (add_zero 0) ρ.e σ.e := by
        by_cases hp : p = 0
        · subst hp
          obtain rfl : q = 0 := by omega
          rw [eps_zero, eps_zero]
          simp only [map_smul, LinearMap.smul_apply, smul_smul]
          try rw [mul_comm]
        · rw [ρ.kap_ne p hp]
          simp
      rw [e] at h
      exact h
    have h := LinearMap.congr_fun key z
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply] at h
    simp only [dif_pos (show (-1 : ℤ) + 1 = 0 by omega), dif_pos (show (0 : ℤ) + 1 = 1 by omega)]
    exact h
  htpy i j k hj hij hjk z := by
    have key : (LinearMap.id : (C ⊗ D).X j →ₗ[R] (C ⊗ D).X j) =
        ((C ⊗ D).d i j).hom ∘ₗ (tHm ρ σ j i hij).hom +
          (tHm ρ σ k j hjk).hom ∘ₗ ((C ⊗ D).d j k).hom := by
      refine hom_ext_tBil (A := (C ⊗ D).X j) _ _ fun p q hpq x y => ?_
      simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply]
      have h := tensor_key ρ σ i j k hij hjk p q hpq x y
      have e : tBil C D p q j hpq (ρ.kap p x • ρ.eps p) (σ.kap q y • σ.eps q) = 0 := by
        by_cases hp : p = 0
        · have hq : q ≠ 0 := by omega
          rw [σ.kap_ne q hq]
          simp
        · rw [ρ.kap_ne p hp]
          simp
      rw [e, zero_add] at h
      exact h
    have h := LinearMap.congr_fun key z
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply] at h
    simp only [dif_pos hij, dif_pos hjk]
    exact h

theorem tensor_e : (ρ.tensor σ).e = FreeResolution.tensorElem C D 0 0 0 (add_zero 0) ρ.e σ.e := rfl

end Tensor

end Retr

/-- A contraction of a finite tensor word. -/
def Retr.tensorFam : (n : ℕ) → (X : Fin n → SuperComplex R) → (∀ i, Retr (X i)) →
    Retr (ImplicitAtlas.Full.FA.tensorFam n X)
  | 0, _, _ => Retr.unit
  | n + 1, X, ρ =>
    (Retr.tensorFam n (fun i => X i.castSucc) (fun i => ρ i.castSucc)).tensor (ρ (Fin.last n))

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
end
