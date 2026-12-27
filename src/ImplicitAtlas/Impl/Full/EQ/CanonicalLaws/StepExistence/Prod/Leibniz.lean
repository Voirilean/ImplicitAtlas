import ImplicitAtlas.Specs.Full.EQ.StepExistenceSpec
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.Basic
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Product.Basic
import ImplicitAtlas.Impl.Full.EQ.MFProductOrient.Proof

/-! # Casts and the Leibniz rules of the external product on arbitrary tensors -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.StepExistenceSpec
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-! ## The canonical formula and the external product on arbitrary tensors -/

section Canonical

variable {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
  {A A' X V : Type} [TopologicalSpace X] [TopologicalSpace V] [LinearOrder A] [LinearOrder A']
  {T : Set X} {U : Set V} {F F' : ObsSpace} {New : Type} [Fintype New]

theorem canonical_cast (κ : StepData R Y Y' A A' X V T U F F' New) {k : ℕ} (en : Fin k ≃ New)
    (n n' : ℕ) (h : n = n') (h' : n + κ.degree = n' + κ.degree)
    (w : PairChain R Y A X T n ⊗[R] Line R F) :
    TensorProduct.map (pairCast R h').toLinearMap LinearMap.id (κ.canonical en n w) =
      κ.canonical en n' (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id w) := by
  subst h
  simp only [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_apply]

end Canonical

section Leibniz

variable {R : Type} [CommRing R] {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K}
  {A1 A2 X1 X2 : Type} [TopologicalSpace X1] [TopologicalSpace X2] [LinearOrder A1]
  [LinearOrder A2] (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
  (T1 : Set X1) (T2 : Set X2) (F1 F2 : ObsSpace)

theorem leib_pp (p q : ℕ)
    (c : PairChain R Y1 A1 X1 T1 (p + 1) ⊗[R] Line R F1)
    (c' : PairChain R Y2 A2 X2 T2 (q + 1) ⊗[R] Line R F2)
    (h : p + 1 + (q + 1) = p + q + 1 + 1) (h1 : p + (q + 1) = p + q + 1)
    (h2 : p + 1 + q = p + q + 1) :
    TensorProduct.map (pairDiff R (prodSub T1 T2) (p + q + 1)) LinearMap.id
        (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
          (prodPre R μ hμ T1 T2 (p + 1) (q + 1) F1 F2 (c ⊗ₜ c'))) =
      TensorProduct.map (pairCast R h1).toLinearMap LinearMap.id
          (prodPre R μ hμ T1 T2 p (q + 1) F1 F2
            (TensorProduct.map (pairDiff R T1 p) LinearMap.id c ⊗ₜ c')) +
        (-1 : R) ^ (p + 1) • TensorProduct.map (pairCast R h2).toLinearMap LinearMap.id
          (prodPre R μ hμ T1 T2 (p + 1) q F1 F2
            (c ⊗ₜ TensorProduct.map (pairDiff R T2 q) LinearMap.id c')) := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero, add_zero]
  | add x y hx hy =>
    simp only [TensorProduct.add_tmul, map_add, smul_add, hx, hy]
    abel
  | tmul a l =>
    induction c' using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, smul_zero, add_zero]
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
      abel
    | tmul b l' =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      exact ((ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.proved.2
        ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved
        ImplicitAtlas.Full.EQ.MFWellPosed.Product.proved
        ImplicitAtlas.Full.EQ.MFProductOrient.proved R Y1 Y2 Z A1 A2 X1 X2 μ hμ T1 T2 F1
        F2).1 p q a l b l' h h1 h2)

theorem leib_zp (q : ℕ)
    (c : PairChain R Y1 A1 X1 T1 0 ⊗[R] Line R F1)
    (c' : PairChain R Y2 A2 X2 T2 (q + 1) ⊗[R] Line R F2) (h : 0 + (q + 1) = 0 + q + 1) :
    TensorProduct.map (pairDiff R (prodSub T1 T2) (0 + q)) LinearMap.id
        (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
          (prodPre R μ hμ T1 T2 0 (q + 1) F1 F2 (c ⊗ₜ c'))) =
      prodPre R μ hμ T1 T2 0 q F1 F2
        (c ⊗ₜ TensorProduct.map (pairDiff R T2 q) LinearMap.id c') := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a l =>
    induction c' using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b l' =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      exact ((ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.proved.2
        ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved
        ImplicitAtlas.Full.EQ.MFWellPosed.Product.proved
        ImplicitAtlas.Full.EQ.MFProductOrient.proved R Y1 Y2 Z A1 A2 X1 X2 μ hμ T1 T2 F1
        F2).2.1 q a l b l' h)

theorem leib_pz (p : ℕ)
    (c : PairChain R Y1 A1 X1 T1 (p + 1) ⊗[R] Line R F1)
    (c' : PairChain R Y2 A2 X2 T2 0 ⊗[R] Line R F2) (h : p + 1 + 0 = p + 0 + 1) :
    TensorProduct.map (pairDiff R (prodSub T1 T2) (p + 0)) LinearMap.id
        (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
          (prodPre R μ hμ T1 T2 (p + 1) 0 F1 F2 (c ⊗ₜ c'))) =
      prodPre R μ hμ T1 T2 p 0 F1 F2
        (TensorProduct.map (pairDiff R T1 p) LinearMap.id c ⊗ₜ c') := by
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a l =>
    induction c' using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul b l' =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      exact ((ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct.proved.2
        ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved
        ImplicitAtlas.Full.EQ.MFWellPosed.Product.proved
        ImplicitAtlas.Full.EQ.MFProductOrient.proved R Y1 Y2 Z A1 A2 X1 X2 μ hμ T1 T2 F1
        F2).2.2 p a l b l' h)

end Leibniz

/-! ## Casts of pair chains -/

section Cast

variable {R : Type} [CommRing R] {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X]
  {T : Set X} {W : Type} [AddCommGroup W] [Module R W]

theorem pairCast_trans_apply (a b k : ℕ) (u : a = b) (v : b = k) (w' : a = k)
    (z : PairChain R Y A X T a ⊗[R] W) :
    TensorProduct.map (pairCast R v).toLinearMap LinearMap.id
        (TensorProduct.map (pairCast R u).toLinearMap LinearMap.id z) =
      TensorProduct.map (pairCast R w').toLinearMap LinearMap.id z := by
  subst u
  subst v
  simp only [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]

end Cast

/-! ## The canonical formula against casts, and the signs -/

section More

variable {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
  {A A' X V : Type} [TopologicalSpace X] [TopologicalSpace V] [LinearOrder A] [LinearOrder A']
  {T : Set X} {U : Set V} {F F' : ObsSpace} {New : Type} [Fintype New]

theorem canonical_cast_comm (κ : StepData R Y Y' A A' X V T U F F' New) {k : ℕ} (en : Fin k ≃ New)
    (a s m : ℕ) (h : a = s) (h' : a + κ.degree = m) (hm' : s + κ.degree = m)
    (w : PairChain R Y A X T a ⊗[R] Line R F) :
    TensorProduct.map (pairCast R hm').toLinearMap LinearMap.id
        (κ.canonical en s (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id w)) =
      TensorProduct.map (pairCast R h').toLinearMap LinearMap.id (κ.canonical en a w) := by
  subst h
  simp only [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]

theorem shiftSign_add_nat (i : ℤ) (k : ℕ) :
    HA.shiftSign R (i + k) = (-1 : R) ^ k * HA.shiftSign R i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, HA.shiftSign_succ, ih, pow_succ]
    ring

theorem prod_sign (col1 : ℤ) (ε : ℕ → R) (hε : ∀ n, ε (n + 1) = HA.shiftSign R col1 * ε n)
    (n1 q : ℕ) :
    (-1 : R) ^ n1 * ε (q + 1) = HA.shiftSign R (col1 - (n1 : ℤ)) * ε q := by
  have h := shiftSign_add_nat (R := R) (col1 - (n1 : ℤ)) n1
  rw [show col1 - (n1 : ℤ) + (n1 : ℤ) = col1 by omega] at h
  rw [hε q, h, ← mul_assoc, ← mul_assoc, ← pow_add,
    Even.neg_one_pow (show Even (n1 + n1) from ⟨n1, rfl⟩), one_mul]

end More

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

end
