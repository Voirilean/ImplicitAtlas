import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.Basic
import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Trace

noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct
namespace ImplicitAtlas.Impl.Full.EQ.MFCellObs
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedCoherence
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 4000
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
open CellSteps
variable {R : Type} [CommRing R]

/-- All parameters of one obstruction term bundled for transport of the last stratum. -/
structure Term (R : Type) [CommRing R] where
  I : Type
  Y : MFSet I
  A : Type
  J : Type
  [dec : DecidableEq J]
  [fin : Fintype J]
  L : GA.Labels.{0,0} J
  obj : MFObstructionModel Y A R L Finset.univ
  coord : Frame R A (obsSpace L) J

attribute [instance] Term.dec Term.fin

namespace Term
variable (a : Term R)

abbrev F := obsSpace a.L
abbrev T := ({0}ᶜ : Set a.F.V)
abbrev m := GA.dimE a.L Finset.univ
abbrev cx := a.obj.cx
abbrev raw := VA.fixedChains R a.L Finset.univ a.obj.raw.C a.obj.act
abbrev order := a.obj.raw.horiz.indexOrder
abbrev Val (p : ℕ) := PairChain R a.Y a.A a.F.V a.T p ⊗[R] Line R a.F

def read {i : ℤ} {p : ℕ} (h : i = (a.m : ℤ) - p) (x : a.cx.X i) : a.Val p :=
  readFixed a.L a.obj.raw a.obj.act p
    ((HA.regradeIso R a.m a.raw p).hom.hom (HA.castX a.cx h x))

theorem read_injective {i : ℤ} {p : ℕ} (h : i = (a.m : ℤ) - p) :
    Function.Injective (a.read h) := by
  intro x y e
  exact castX_injective a.cx h
    ((HA.regradeIso R a.m a.raw p).toLinearEquiv.injective (readFixed_injective _ _ _ _ e))

theorem read_cast {i : ℤ} {p q : ℕ} (h : i = (a.m : ℤ) - p) (h' : i = (a.m : ℤ) - q)
    (e : p = q) (x : a.cx.X i) :
    TensorProduct.map (pairCast R (Y := a.Y) (A := a.A) (T := a.T) e).toLinearMap
      (LinearMap.id (M := Line R a.F)) (a.read h x) = a.read h' x := by
  subst q
  exact LinearMap.congr_fun TensorProduct.map_id _

theorem splitInput {i : ℤ} (x : a.cx.X i) :
    x = 0 ∨ ∃ p : ℕ, i = (a.m : ℤ) - p := by
  by_cases h : i ≤ (a.m : ℤ)
  · exact .inr ⟨((a.m : ℤ) - i).toNat,by omega⟩
  · left
    simpa using congrArg (fun f => ModuleCat.Hom.hom f x)
      ((HA.regrade_isZero_of_lt R a.m i a.raw (by omega)).eq_of_src (𝟙 _) 0)

end Term

structure Face (a b : Term R) where
  N : Type
  [fin : Fintype N]
  step : StepData R a.Y b.Y a.A b.A a.F.V b.F.V a.T b.T a.F b.F N
  pin : FixedStepFormula 0 a.L b.L step a.obj.raw b.obj.raw a.obj.act b.obj.act a.m b.m
  r : a.J → b.J
  coord : Tracks a.coord b.coord r step

structure ProdStep (a b t : Term R) where
  N : Type
  [fin : Fintype N]
  μ : (a.Y.toFaceIndex.prod b.Y.toFaceIndex).Hom t.Y.toFaceIndex
  valid : μ.Valid
  step : StepData R t.Y t.Y (a.A ⊕ₗ b.A) t.A (a.F.V × b.F.V) t.F.V (prodSub a.T b.T) t.T
    (a.F.prod b.F) t.F N
  triv : step.φ = FaceIndex.Hom.id t.Y.toFaceIndex
  pin : ProdStepFormula μ valid a.L b.L t.L step a.obj.raw b.obj.raw t.obj.raw
    a.obj.act b.obj.act t.obj.act a.m b.m t.m (obsProdSign R a.m b.m)
  r : a.J ⊕ b.J → t.J
  coord : Tracks (a.coord.pair b.coord) t.coord r step

attribute [instance] Face.fin ProdStep.fin

variable {a b t : Term R}
namespace Face
variable (f : Face a b)

abbrev hom : a.cx ⟶ b.cx := f.pin.comp ≫ (shiftCxZeroIso b.cx).hom
abbrev en := (Fintype.equivFin f.N).symm

theorem dim : b.m = a.m + f.step.degree := by
  have h : (b.m : ℤ) = a.m + 0 + (f.step.degree : ℤ) := f.pin.deg_eq
  omega

private theorem cast2 (C : HA.ComplexOf R) {a b c : ℤ} (u : a = b) (v : b = c) (x : C.X a) :
    HA.castX C v (HA.castX C u x) = HA.castX C (u.trans v) x := by
  subst b c
  rfl

theorem eval {i : ℤ} {p : ℕ} (h : i = (a.m : ℤ) - p)
    (h' : i = (b.m : ℤ) - (p + f.step.degree : ℕ)) (x : a.cx.X i) :
    b.read h' ((f.hom.f i).hom x) =
      stepCanonical f.step a.order b.order f.en p (a.read h x) := by
  subst i
  let e := HA.regradeIso R a.m a.raw p
  obtain ⟨y,rfl⟩ : ∃ y, x = e.inv.hom y :=
    ⟨e.hom.hom x, (e.toLinearEquiv.symm_apply_apply x).symm⟩
  have h₀ : a.read (p := p) rfl (e.inv.hom y) = readFixed a.L a.obj.raw a.obj.act p y :=
    congrArg (readFixed a.L a.obj.raw a.obj.act p) (e.toLinearEquiv.apply_symm_apply y)
  rw [h₀, ← f.pin.pinned f.en p y]
  unfold Term.read
  change readFixed _ _ _ _ ((HA.regradeIso R b.m b.raw _).hom.hom
    (HA.castX b.cx h' (HA.castX b.cx (by omega : (a.m : ℤ) - p - 0 = a.m - (p : ℤ))
      ((f.pin.comp.f _).hom (e.inv.hom y))))) = _
  rw [cast2]
  rfl
end Face

namespace ProdStep
variable (f : ProdStep a b t)
abbrev hom : HA.tensorCx a.cx b.cx ⟶ t.cx := f.pin.comp
abbrev en := (Fintype.equivFin f.N).symm

theorem dim : t.m = a.m + b.m + f.step.degree := by
  have h : (t.m : ℤ) = (a.m : ℤ) + b.m + (f.step.degree : ℤ) := f.pin.deg_eq
  omega

theorem eval {i j k : ℤ} {p q : ℕ} (h : i = (a.m : ℤ) - p) (h' : j = (b.m : ℤ) - q)
    (e : i + j = k) (h'' : k = (t.m : ℤ) - (p + q + f.step.degree : ℕ))
    (x : a.cx.X i) (y : b.cx.X j) :
    t.read h'' ((f.hom.f k).hom (HA.tensorIn a.cx b.cx k i j e (x ⊗ₜ[R] y))) =
      obsProdSign R a.m b.m q • stepCanonicalProd f.μ f.valid f.step a.order b.order t.order
        f.en p q (a.read h x ⊗ₜ[R] b.read h' y) := by
  subst e
  subst i j
  let e₁ := HA.regradeIso R a.m a.raw p
  let e₂ := HA.regradeIso R b.m b.raw q
  obtain ⟨u,rfl⟩ : ∃ u, x = e₁.inv.hom u :=
    ⟨e₁.hom.hom x, (e₁.toLinearEquiv.symm_apply_apply x).symm⟩
  obtain ⟨v,rfl⟩ : ∃ v, y = e₂.inv.hom v :=
    ⟨e₂.hom.hom y, (e₂.toLinearEquiv.symm_apply_apply y).symm⟩
  have hu : a.read (p := p) rfl (e₁.inv.hom u) = readFixed a.L a.obj.raw a.obj.act p u :=
    congrArg (readFixed a.L a.obj.raw a.obj.act p) (e₁.toLinearEquiv.apply_symm_apply u)
  have hv : b.read (p := q) rfl (e₂.inv.hom v) = readFixed b.L b.obj.raw b.obj.act q v :=
    congrArg (readFixed b.L b.obj.raw b.obj.act q) (e₂.toLinearEquiv.apply_symm_apply v)
  rw [hu,hv]
  exact f.pin.pinned f.en p q u v
end ProdStep


theorem sign_eq (m n q : ℕ) :
    obsProdSign R m n q = HA.shiftSign R ((m : ℤ) * ((n : ℤ) - q)) := by
  unfold obsProdSign FA.AugmentedFlow.obsProdSignValue
  rw [Units.val_one, Int.cast_one, mul_one]

theorem sign_pow (k : ℕ) : (-1 : R) ^ k = HA.shiftSign R (k : ℤ) := by
  induction k with
  | zero =>
    simp [HA.shiftSign, HA.parityOf]
  | succ k ih =>
    rw [pow_succ,ih,Nat.cast_succ,shiftSign_add]
    simp [HA.shiftSign,HA.parityOf]

theorem sign_even (i j : ℤ) : HA.shiftSign R (i + 2*j) = HA.shiftSign R i := by
  unfold HA.shiftSign HA.parityOf
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide,zero_mul,add_zero]

theorem sign_left (m n q h : ℕ) :
    obsProdSign R (m+h) n q * (-1 : R) ^ (h * (q+n)) = obsProdSign R m n q := by
  rw [sign_eq,sign_pow,← shiftSign_add,sign_eq]
  push_cast
  convert sign_even (R := R) ((m : ℤ)*(n-q)) (h*n) using 2
  ring

theorem sign_right (m n q h : ℕ) :
    obsProdSign R m (n+h) (q+h) = obsProdSign R m n q := by
  rw [sign_eq,sign_eq]
  push_cast
  ring_nf

theorem sign_assoc (m n o q r h k : ℕ) :
    obsProdSign R (m+n+h) o r * obsProdSign R m n q * (-1 : R) ^ (h * (r+o)) =
      obsProdSign R m (n+o+k) (q+r+k) * obsProdSign R n o r := by
  rw [mul_right_comm,sign_left,sign_right,sign_eq,sign_eq,sign_eq,sign_eq,
    ← shiftSign_add,← shiftSign_add]
  push_cast
  congr 1
  ring
end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end

