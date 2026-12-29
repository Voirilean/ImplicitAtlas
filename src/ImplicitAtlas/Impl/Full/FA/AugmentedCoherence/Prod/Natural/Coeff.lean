import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Assembly
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
theorem shift_add (i j : ℤ) :
    HA.shiftSign R (i+j) = HA.shiftSign R i * HA.shiftSign R j := by
  unfold HA.shiftSign HA.parityOf
  rw [Int.cast_add]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (i : ZMod 2) with h | h <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (j : ZMod 2) with h' | h' <;>
    rw [h, h'] <;> simp [show (1 : ZMod 2) + 1 = 0 from by decide]

theorem shift_double (i j : ℤ) : HA.shiftSign R (i+2*j) = HA.shiftSign R i := by
  unfold HA.shiftSign HA.parityOf
  rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, add_zero]

theorem shift_pow (n : ℕ) : HA.shiftSign R (n : ℤ) = (-1 : R) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, pow_zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ, shift_add, ih, pow_succ]
    rfl

theorem cancel_sign (a a' b e q : ℕ) (d g j : ℤ)
    (ha : a+e=a') (hj : g+(b:ℤ)-q=j) :
    HA.shiftSign R ((d+(a':ℤ))*j+(a':ℤ)*g) * (-1 : R) ^ (q*e+b*e) =
      HA.shiftSign R ((d+(a:ℤ))*j+(a:ℤ)*g) := by
  rw [← shift_pow, ← shift_add, ← ha, ← hj]
  push_cast
  convert shift_double R ((d+(a:ℤ))*(g+b-q)+(a:ℤ)*g) ((e:ℤ)*(g+b)) using 2
  ring

theorem neg_pow (j : ℤ) : ((j.negOnePow : ℤ) : R) = HA.shiftSign R j := by
  induction j using Int.induction_on with
  | hz => simp [HA.shiftSign, HA.parityOf]
  | hp n ih =>
    rw [Int.negOnePow_add,Units.val_mul,Int.cast_mul,ih,shift_add]
    simp [HA.shiftSign, HA.parityOf]
  | hn n ih =>
    rw [sub_eq_add_neg,Int.negOnePow_add,Units.val_mul,Int.cast_mul,ih,shift_add]
    have h : HA.shiftSign R (-1) = -1 := by
      unfold HA.shiftSign HA.parityOf
      rw [show ((-1 : ℤ) : ZMod 2) = 1 by decide]
      simp
    rw [h]
    simp

theorem exch (m n : ℤ) :
    HA.exchangeSign R (HA.parityOf m) (HA.parityOf n) = HA.shiftSign R (m*n) := by
  unfold HA.exchangeSign HA.shiftSign HA.parityOf
  rw [Int.cast_mul]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (m : ZMod 2) with h | h <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (n : ZMod 2) with h' | h' <;>
    rw [h,h'] <;> simp

def coeff (v a b i j : ℤ) (q : ℕ) : R :=
  HA.shiftSign R (a*(j-b)) * ((prodSignValue v b : ℤ) : R) *
    HA.exchangeSign R (HA.parityOf (i-a)) (HA.parityOf (q : ℤ))

theorem normalize (v w a b i j : ℤ) (q E : ℕ) :
    coeff R v a b i j q * HA.shiftSign R ((v-a+(E:ℤ))*(j-b+q)+(E:ℤ)*(w-b)) =
      HA.shiftSign R (v*j+(v+i)*(q:ℤ)+(E:ℤ)*(j+q+w)) := by
  unfold coeff prodSignValue
  rw [neg_pow,exch,← shift_add,← shift_add,← shift_add]
  convert shift_double R (v*j+(v+i)*(q:ℤ)+(E:ℤ)*(j+q+w)) (-(a*q+(E:ℤ)*b)) using 2
  ring

theorem full_sign (v w a b c f i j : ℤ) (q E E' F z p : ℕ)
    (hE : E+z=E') (hp : w-b+(F:ℤ)-p=j-b+q) :
    coeff R v c f i j q * HA.shiftSign R ((v-c+(E':ℤ))*(j-f+q)+(E':ℤ)*(w-f)) *
      (-1 : R) ^ (p*z+F*z) =
    coeff R v a b i j q * HA.shiftSign R ((v-a+(E:ℤ))*(j-b+q)+(E:ℤ)*(w-b)) := by
  rw [normalize,normalize,← shift_pow,← shift_add,← hE]
  have hj : j+(q:ℤ)+w = 2*w+F-p := by omega
  rw [hj]
  push_cast
  convert shift_double R (v*j+(v+i)*(q:ℤ)+(E:ℤ)*(2*w+F-p)) ((z:ℤ)*(w+F)) using 2
  ring
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
