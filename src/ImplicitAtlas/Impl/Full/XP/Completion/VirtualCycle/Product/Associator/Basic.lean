import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced.Basic
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Signs

/-!
# Associativity for the exterior product

The associator of the tensor product of cochain complexes, the elementary properties of the
reindexing operations on homotopy colimits, and the compatibility of the Eilenberg–Zilber arrow
(Pardon, Appendix A.7) with reindexing and with the two associators.

The associator carries no sign.  Associativity of the Eilenberg–Zilber arrow is the bijection
between the two kinds of iterated shuffles (lattice paths) from
`ImplicitAtlas.Impl.Full.HA.CrossAssoc`, which preserves the number of inversions.
-/

open CategoryTheory
open scoped TensorProduct DirectSum

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal pushFlag reindexSum
  reindexSum_in reindexColumn reindexColumn_in)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (leftVertex rightVertex pathEquiv_exists
  invCount_assoc)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

theorem shiftSign_add (i j : ℤ) :
    HA.shiftSign R (i + j) = HA.shiftSign R i * HA.shiftSign R j := by
  unfold HA.shiftSign HA.parityOf
  rw [Int.cast_add]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (i : ZMod 2) with h | h <;>
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (j : ZMod 2) with h' | h' <;>
    rw [h, h'] <;> simp [show (1 : ZMod 2) + 1 = 0 from by decide]

/-! ## Induction on tensor terms -/

theorem tensor_induction {A B : CochainComplex (ModuleCat R) ℤ} {n : ℤ}
    {P : HA.tensorTerm A B n → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (i j : ℤ) (h : i + j = n) (a : A.X i) (b : B.X j),
      P (HA.tensorIn A B n i j h (a ⊗ₜ[R] b)))
    (z : HA.tensorTerm A B n) : P z := by
  refine DirectSum.induction_on z h0 (fun ij t => ?_) hadd
  refine TensorProduct.induction_on (motive := fun t => P (DirectSum.of _ ij t)) t ?_ ?_ ?_
  · simp only [map_zero]
    exact h0
  · intro a b
    exact hgen ij.1.1 ij.1.2 ij.2 a b
  · intro x y hx hy
    simp only [map_add]
    exact hadd _ _ hx hy

theorem left_induction {A B C : CochainComplex (ModuleCat R) ℤ} {n : ℤ}
    {P : HA.tensorTerm (HA.tensorCx A B) C n → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (i j k : ℤ) (h : i + j + k = n) (x : A.X i) (y : B.X j) (z : C.X k),
      P (HA.tensorIn (HA.tensorCx A B) C n (i + j) k h
        (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z)))
    (w : HA.tensorTerm (HA.tensorCx A B) C n) : P w := by
  refine tensor_induction h0 hadd (fun m k h u z => ?_) w
  have key : ∀ u : HA.tensorTerm A B m,
      P (HA.tensorIn (HA.tensorCx A B) C n m k h (u ⊗ₜ[R] z)) := by
    intro u
    refine tensor_induction
      (P := fun u : HA.tensorTerm A B m =>
        P (HA.tensorIn (HA.tensorCx A B) C n m k h (u ⊗ₜ[R] z))) ?_ ?_ ?_ u
    · show P (HA.tensorIn (HA.tensorCx A B) C n m k h
        ((0 : (HA.tensorCx A B).X m) ⊗ₜ[R] z))
      rw [TensorProduct.zero_tmul, map_zero]
      exact h0
    · intro u u' hu hu'
      show P (HA.tensorIn (HA.tensorCx A B) C n m k h
        (((u : (HA.tensorCx A B).X m) + (u' : (HA.tensorCx A B).X m)) ⊗ₜ[R] z))
      rw [TensorProduct.add_tmul, map_add]
      exact hadd _ _ hu hu'
    · intro i j hij x y
      exact (fun (m' : ℤ) (hij' : i + j = m') (h' : m' + k = n) =>
        show P (HA.tensorIn (HA.tensorCx A B) C n m' k h'
            (HA.tensorIn A B m' i j hij' (x ⊗ₜ[R] y) ⊗ₜ[R] z)) by
          subst hij'
          exact hgen i j k h' x y z) m hij h
  exact key u

theorem right_induction {A B C : CochainComplex (ModuleCat R) ℤ} {n : ℤ}
    {P : HA.tensorTerm A (HA.tensorCx B C) n → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (i j k : ℤ) (h : i + (j + k) = n) (x : A.X i) (y : B.X j) (z : C.X k),
      P (HA.tensorIn A (HA.tensorCx B C) n i (j + k) h
        (x ⊗ₜ[R] HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z))))
    (w : HA.tensorTerm A (HA.tensorCx B C) n) : P w := by
  refine tensor_induction h0 hadd (fun i l h x u => ?_) w
  have key : ∀ u : HA.tensorTerm B C l,
      P (HA.tensorIn A (HA.tensorCx B C) n i l h (x ⊗ₜ[R] u)) := by
    intro u
    refine tensor_induction
      (P := fun u : HA.tensorTerm B C l =>
        P (HA.tensorIn A (HA.tensorCx B C) n i l h (x ⊗ₜ[R] u))) ?_ ?_ ?_ u
    · show P (HA.tensorIn A (HA.tensorCx B C) n i l h
        (x ⊗ₜ[R] (0 : (HA.tensorCx B C).X l)))
      rw [TensorProduct.tmul_zero, map_zero]
      exact h0
    · intro u u' hu hu'
      show P (HA.tensorIn A (HA.tensorCx B C) n i l h
        (x ⊗ₜ[R] ((u : (HA.tensorCx B C).X l) + (u' : (HA.tensorCx B C).X l))))
      rw [TensorProduct.tmul_add, map_add]
      exact hadd _ _ hu hu'
    · intro j k hjk y z
      exact (fun (l' : ℤ) (hjk' : j + k = l') (h' : i + l' = n) =>
        show P (HA.tensorIn A (HA.tensorCx B C) n i l' h'
            (x ⊗ₜ[R] HA.tensorIn B C l' j k hjk' (y ⊗ₜ[R] z))) by
          subst hjk'
          exact hgen i j k h' x y z) l hjk h
  exact key u

/-! ## The associator -/

def fwdAux (A B C : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    HA.tensorTerm (HA.tensorCx A B) C n →ₗ[R] HA.tensorTerm A (HA.tensorCx B C) n :=
  DirectSum.toModule R (HA.TensorIdx n) (HA.tensorTerm A (HA.tensorCx B C) n) fun mk =>
    TensorProduct.lift
      (DirectSum.toModule R (HA.TensorIdx mk.1.1)
        (C.X mk.1.2 →ₗ[R] HA.tensorTerm A (HA.tensorCx B C) n) fun ij =>
        TensorProduct.curry
          ((HA.tensorIn A (HA.tensorCx B C) n ij.1.1 (ij.1.2 + mk.1.2)
              (by have := ij.2; have := mk.2; omega)).comp
            ((TensorProduct.map LinearMap.id
                (HA.tensorIn B C (ij.1.2 + mk.1.2) ij.1.2 mk.1.2 rfl)).comp
              (TensorProduct.assoc R (A.X ij.1.1) (B.X ij.1.2) (C.X mk.1.2)).toLinearMap)))

theorem fwdAux_gen (A B C : CochainComplex (ModuleCat R) ℤ) (n m i j k l : ℤ) (hm : i + j = m)
    (h : m + k = n) (hl : j + k = l) (hn : i + l = n) (x : A.X i) (y : B.X j) (z : C.X k) :
    fwdAux A B C n (HA.tensorIn (HA.tensorCx A B) C n m k h
        (HA.tensorIn A B m i j hm (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      HA.tensorIn A (HA.tensorCx B C) n i l hn
        (x ⊗ₜ[R] HA.tensorIn B C l j k hl (y ⊗ₜ[R] z)) := by
  subst hm hl
  unfold fwdAux
  conv_lhs => unfold HA.tensorIn
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul, DirectSum.toModule_lof]
  rfl

def bwdAux (A B C : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    HA.tensorTerm A (HA.tensorCx B C) n →ₗ[R] HA.tensorTerm (HA.tensorCx A B) C n :=
  DirectSum.toModule R (HA.TensorIdx n) (HA.tensorTerm (HA.tensorCx A B) C n) fun il =>
    TensorProduct.lift
      (LinearMap.flip (DirectSum.toModule R (HA.TensorIdx il.1.2)
        (A.X il.1.1 →ₗ[R] HA.tensorTerm (HA.tensorCx A B) C n) fun jk =>
        LinearMap.flip (TensorProduct.curry
          ((HA.tensorIn (HA.tensorCx A B) C n (il.1.1 + jk.1.1) jk.1.2
              (by have := il.2; have := jk.2; omega)).comp
            ((TensorProduct.map (HA.tensorIn A B (il.1.1 + jk.1.1) il.1.1 jk.1.1 rfl)
                LinearMap.id).comp
              (TensorProduct.assoc R (A.X il.1.1) (B.X jk.1.1) (C.X jk.1.2)).symm.toLinearMap)))))

theorem bwdAux_gen (A B C : CochainComplex (ModuleCat R) ℤ) (n m i j k l : ℤ) (hm : i + j = m)
    (h : m + k = n) (hl : j + k = l) (hn : i + l = n) (x : A.X i) (y : B.X j) (z : C.X k) :
    bwdAux A B C n (HA.tensorIn A (HA.tensorCx B C) n i l hn
        (x ⊗ₜ[R] HA.tensorIn B C l j k hl (y ⊗ₜ[R] z))) =
      HA.tensorIn (HA.tensorCx A B) C n m k h
        (HA.tensorIn A B m i j hm (x ⊗ₜ[R] y) ⊗ₜ[R] z) := by
  subst hm hl
  unfold bwdAux
  conv_lhs => unfold HA.tensorIn
  erw [DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.flip_apply,
    DirectSum.toModule_lof]
  rfl

theorem bwd_fwd (A B C : CochainComplex (ModuleCat R) ℤ) (n : ℤ)
    (w : HA.tensorTerm (HA.tensorCx A B) C n) : bwdAux A B C n (fwdAux A B C n w) = w := by
  refine left_induction
    (P := fun w => bwdAux A B C n (fwdAux A B C n w) = w) ?_ ?_ (fun i j k h x y z => ?_) w
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · dsimp only
    rw [fwdAux_gen A B C n (i + j) i j k (j + k) rfl h rfl (by omega),
      bwdAux_gen A B C n (i + j) i j k (j + k) rfl h rfl (by omega)]

theorem fwd_bwd (A B C : CochainComplex (ModuleCat R) ℤ) (n : ℤ)
    (w : HA.tensorTerm A (HA.tensorCx B C) n) : fwdAux A B C n (bwdAux A B C n w) = w := by
  refine right_induction
    (P := fun w => fwdAux A B C n (bwdAux A B C n w) = w) ?_ ?_ (fun i j k h x y z => ?_) w
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · dsimp only
    rw [bwdAux_gen A B C n (i + j) i j k (j + k) rfl (by omega) rfl h,
      fwdAux_gen A B C n (i + j) i j k (j + k) rfl (by omega) rfl h]

theorem tensorD_fwd_gen (A B C : CochainComplex (ModuleCat R) ℤ) (n i j k : ℤ) (h : i + j + k = n)
    (x : A.X i) (y : B.X j) (z : C.X k) :
    HA.tensorD A (HA.tensorCx B C) n
        (HA.tensorIn A (HA.tensorCx B C) n i (j + k) (by omega)
          (x ⊗ₜ[R] HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z))) =
      HA.tensorIn A (HA.tensorCx B C) (n + 1) (i + 1) (j + k) (by omega)
          (A.d i (i + 1) x ⊗ₜ[R] HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z)) +
        HA.shiftSign R i •
          HA.tensorIn A (HA.tensorCx B C) (n + 1) i (j + k + 1) (by omega)
            (x ⊗ₜ[R]
              (HA.tensorIn B C (j + k + 1) (j + 1) k (by omega)
                  (B.d j (j + 1) y ⊗ₜ[R] z) +
                HA.shiftSign R j •
                  HA.tensorIn B C (j + k + 1) j (k + 1) (by omega)
                    (y ⊗ₜ[R] C.d k (k + 1) z))) := by
  refine (HA.tensorD_in A (HA.tensorCx B C) n i (j + k) (by omega) x
    (HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z))).trans ?_
  refine congrArg (fun t => HA.tensorIn A (HA.tensorCx B C) (n + 1) (i + 1) (j + k) (by omega)
      (A.d i (i + 1) x ⊗ₜ[R] HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z)) +
    HA.shiftSign R i •
      HA.tensorIn A (HA.tensorCx B C) (n + 1) i (j + k + 1) (by omega) (x ⊗ₜ[R] t)) ?_
  rw [HA.tensorCx_d]
  exact HA.tensorD_in B C (j + k) j k rfl y z

theorem tensorD_gen_left (A B C : CochainComplex (ModuleCat R) ℤ) (n i j k : ℤ)
    (h : i + j + k = n) (x : A.X i) (y : B.X j) (z : C.X k) :
    HA.tensorD (HA.tensorCx A B) C n
        (HA.tensorIn (HA.tensorCx A B) C n (i + j) k h
          (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z)) =
      HA.tensorIn (HA.tensorCx A B) C (n + 1) (i + j + 1) k (by omega)
          ((HA.tensorIn A B (i + j + 1) (i + 1) j (by omega) (A.d i (i + 1) x ⊗ₜ[R] y) +
              HA.shiftSign R i •
                HA.tensorIn A B (i + j + 1) i (j + 1) (by omega) (x ⊗ₜ[R] B.d j (j + 1) y))
            ⊗ₜ[R] z) +
        HA.shiftSign R (i + j) •
          HA.tensorIn (HA.tensorCx A B) C (n + 1) (i + j) (k + 1) (by omega)
            (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y) ⊗ₜ[R] C.d k (k + 1) z) := by
  refine (HA.tensorD_in (HA.tensorCx A B) C n (i + j) k h
    (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y)) z).trans ?_
  refine congrArg (fun t => HA.tensorIn (HA.tensorCx A B) C (n + 1) (i + j + 1) k (by omega)
      (t ⊗ₜ[R] z) +
    HA.shiftSign R (i + j) •
      HA.tensorIn (HA.tensorCx A B) C (n + 1) (i + j) (k + 1) (by omega)
        (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y) ⊗ₜ[R] C.d k (k + 1) z)) ?_
  rw [HA.tensorCx_d]
  exact HA.tensorD_in A B (i + j) i j rfl x y

theorem fwdAux_split (A B C : CochainComplex (ModuleCat R) ℤ) (n m k : ℤ) (h : m + k = n)
    (a b : HA.tensorTerm A B m) (r : R) (z : C.X k) :
    fwdAux A B C n (HA.tensorIn (HA.tensorCx A B) C n m k h ((a + r • b) ⊗ₜ[R] z)) =
      fwdAux A B C n (HA.tensorIn (HA.tensorCx A B) C n m k h (a ⊗ₜ[R] z)) +
        r • fwdAux A B C n (HA.tensorIn (HA.tensorCx A B) C n m k h (b ⊗ₜ[R] z)) := by
  have e : ((a + r • b : HA.tensorTerm A B m) : (HA.tensorCx A B).X m) ⊗ₜ[R] z =
      ((a : (HA.tensorCx A B).X m) ⊗ₜ[R] z) + r • ((b : (HA.tensorCx A B).X m) ⊗ₜ[R] z) := by
    exact (TensorProduct.add_tmul (R := R) (M := (HA.tensorCx A B).X m) a (r • b) z).trans
      (congrArg _ (TensorProduct.smul_tmul' (R := R) (M := (HA.tensorCx A B).X m) r b z).symm)
  rw [e]
  exact (congrArg (fwdAux A B C n) ((map_add (HA.tensorIn (HA.tensorCx A B) C n m k h) _ _).trans
      (congrArg _ (map_smul (HA.tensorIn (HA.tensorCx A B) C n m k h) r _)))).trans
    ((map_add (fwdAux A B C n) _ _).trans (congrArg _ (map_smul (fwdAux A B C n) r _)))

theorem tensorIn_split (A B : CochainComplex (ModuleCat R) ℤ) (n i j : ℤ) (h : i + j = n)
    (x : A.X i) (a b : B.X j) (r : R) :
    HA.tensorIn A B n i j h (x ⊗ₜ[R] (a + r • b)) =
      HA.tensorIn A B n i j h (x ⊗ₜ[R] a) + r • HA.tensorIn A B n i j h (x ⊗ₜ[R] b) := by
  rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul]

theorem fwdAux_d (A B C : CochainComplex (ModuleCat R) ℤ) (n : ℤ)
    (w : HA.tensorTerm (HA.tensorCx A B) C n) :
    HA.tensorD A (HA.tensorCx B C) n (fwdAux A B C n w) =
      fwdAux A B C (n + 1) (HA.tensorD (HA.tensorCx A B) C n w) := by
  refine left_induction
    (P := fun w => HA.tensorD A (HA.tensorCx B C) n (fwdAux A B C n w) =
      fwdAux A B C (n + 1) (HA.tensorD (HA.tensorCx A B) C n w))
    ?_ ?_ (fun i j k h x y z => ?_) w
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  have h1 := fwdAux_gen A B C (n + 1) (i + j + 1) (i + 1) j k (j + k) (by omega) (by omega) rfl
    (by omega) (A.d i (i + 1) x) y z
  have h2 := fwdAux_gen A B C (n + 1) (i + j + 1) i (j + 1) k (j + k + 1) (by omega) (by omega)
    (by omega) (by omega) x (B.d j (j + 1) y) z
  have h3 := fwdAux_gen A B C (n + 1) (i + j) i j (k + 1) (j + k + 1) rfl (by omega) (by omega)
    (by omega) x y (C.d k (k + 1) z)
  have L : HA.tensorD A (HA.tensorCx B C) n (fwdAux A B C n
        (HA.tensorIn (HA.tensorCx A B) C n (i + j) k h
          (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z))) = _ :=
    (congrArg (HA.tensorD A (HA.tensorCx B C) n)
        (fwdAux_gen A B C n (i + j) i j k (j + k) rfl h rfl (by omega) x y z)).trans
      (tensorD_fwd_gen A B C n i j k h x y z)
  have Rt : fwdAux A B C (n + 1) (HA.tensorD (HA.tensorCx A B) C n
        (HA.tensorIn (HA.tensorCx A B) C n (i + j) k h
          (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y) ⊗ₜ[R] z))) = _ :=
    (congrArg (fwdAux A B C (n + 1)) (tensorD_gen_left A B C n i j k h x y z)).trans
      ((map_add (fwdAux A B C (n + 1)) _ _).trans
        (congrArg₂ (· + ·)
          (fwdAux_split A B C (n + 1) (i + j + 1) k (by omega) _ _ (HA.shiftSign R i) z)
          (map_smul (fwdAux A B C (n + 1)) (HA.shiftSign R (i + j)) _)))
  dsimp only
  refine L.trans (Eq.trans ?_ Rt.symm)
  rw [h1, h2, h3, tensorIn_split A (HA.tensorCx B C), shiftSign_add, smul_add, smul_smul]
  abel

def assocLin (A B C : CochainComplex (ModuleCat R) ℤ) (n : ℤ) :
    HA.tensorTerm (HA.tensorCx A B) C n ≃ₗ[R] HA.tensorTerm A (HA.tensorCx B C) n :=
  LinearEquiv.ofLinear (fwdAux A B C n) (bwdAux A B C n)
    (LinearMap.ext fun w => fwd_bwd A B C n w) (LinearMap.ext fun w => bwd_fwd A B C n w)

/-- The associator of the tensor product of cochain complexes. -/
def assocIso (A B C : CochainComplex (ModuleCat R) ℤ) :
    HA.tensorCx (HA.tensorCx A B) C ≅ HA.tensorCx A (HA.tensorCx B C) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (assocLin A B C n).toModuleIso)
    (fun i j hij => by
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      rw [HA.tensorCx_d, HA.tensorCx_d]
      exact fwdAux_d A B C i w)

theorem assocIso_spec (A B C : CochainComplex (ModuleCat R) ℤ) :
    tensorCxAssociator A B C (assocIso A B C) := by
  intro n i j k h x y z
  exact fwdAux_gen A B C n (i + j) i j k (j + k) rfl h rfl (by omega) x y z

theorem eq_assocIso (A B C : CochainComplex (ModuleCat R) ℤ)
    (α : HA.tensorCx (HA.tensorCx A B) C ≅ HA.tensorCx A (HA.tensorCx B C))
    (hα : tensorCxAssociator A B C α) : α = assocIso A B C := by
  apply Iso.ext
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  refine left_induction (A := A) (B := B) (C := C)
    (P := fun w => (α.hom.f n).hom w = ((assocIso A B C).hom.f n).hom w)
    ?_ ?_ (fun i j k h x y z => ?_) w
  · exact (map_zero (α.hom.f n).hom).trans (map_zero ((assocIso A B C).hom.f n).hom).symm
  · intro a b ha hb
    exact (map_add (α.hom.f n).hom a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (map_add ((assocIso A B C).hom.f n).hom a b).symm)
  · exact (hα n i j k h x y z).trans (assocIso_spec A B C n i j k h x y z).symm

theorem bwdAux_natural {A A' B B' C C' : CochainComplex (ModuleCat R) ℤ} (f : A ⟶ A')
    (g : B ⟶ B') (c : C ⟶ C') (n : ℤ) (w : HA.tensorTerm A (HA.tensorCx B C) n) :
    bwdAux A' B' C' n (HA.tensorMapAux f (HA.tensorMap g c) n w) =
      HA.tensorMapAux (HA.tensorMap f g) c n (bwdAux A B C n w) := by
  refine right_induction
    (P := fun w => bwdAux A' B' C' n (HA.tensorMapAux f (HA.tensorMap g c) n w) =
      HA.tensorMapAux (HA.tensorMap f g) c n (bwdAux A B C n w))
    ?_ ?_ (fun i j k hn x y z => ?_) w
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  have e : (HA.tensorMap g c).f (j + k) (HA.tensorIn B C (j + k) j k rfl (y ⊗ₜ[R] z)) =
      HA.tensorIn B' C' (j + k) j k rfl (g.f j y ⊗ₜ[R] c.f k z) :=
    HA.tensorMapAux_in g c (j + k) j k rfl y z
  have e' : (HA.tensorMap f g).f (i + j) (HA.tensorIn A B (i + j) i j rfl (x ⊗ₜ[R] y)) =
      HA.tensorIn A' B' (i + j) i j rfl (f.f i x ⊗ₜ[R] g.f j y) :=
    HA.tensorMapAux_in f g (i + j) i j rfl x y
  dsimp only
  rw [HA.tensorMapAux_in]
  erw [e]
  rw [bwdAux_gen A' B' C' n (i + j) i j k (j + k) rfl (by omega) rfl hn,
    bwdAux_gen A B C n (i + j) i j k (j + k) rfl (by omega) rfl hn, HA.tensorMapAux_in]
  erw [e']

/-! ## Reindexing -/

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

theorem reindexTotal_id (G : HA.Diagram R S) (h : StrictMono (fun s : S => s)) :
    reindexTotal (fun s => s) h G = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  show reindexSum (fun s => s) h G q w = w
  refine flagSum_induction (comapDiagram (fun s => s) h G) q
    (P := fun w => reindexSum (fun s => s) h G q w = w) ?_ ?_ (fun p σ z => ?_) w
  · exact map_zero (reindexSum (fun s => s) h G q)
  · intro a b ha hb
    exact (map_add (reindexSum (fun s => s) h G q) a b).trans (congrArg₂ (· + ·) ha hb)
  · dsimp only
    rw [reindexSum_in, reindexColumn_in]
    rfl

theorem reindexTotal_comp {U : Type} [PartialOrder U] [Fintype U] (φ : S → T)
    (hφ : StrictMono φ) (ψ : T → U) (hψ : StrictMono ψ) (G : HA.Diagram R U) :
    reindexTotal φ hφ (comapDiagram ψ hψ G) ≫ reindexTotal ψ hψ G =
      reindexTotal (fun s => ψ (φ s)) (hψ.comp hφ) G := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  show reindexSum ψ hψ G q (reindexSum φ hφ (comapDiagram ψ hψ G) q w) =
    reindexSum (fun s => ψ (φ s)) (hψ.comp hφ) G q w
  refine flagSum_induction (comapDiagram φ hφ (comapDiagram ψ hψ G)) q
    (P := fun w => reindexSum ψ hψ G q (reindexSum φ hφ (comapDiagram ψ hψ G) q w) =
      reindexSum (fun s => ψ (φ s)) (hψ.comp hφ) G q w) ?_ ?_ (fun p σ z => ?_) w
  · simp only [map_zero]
  · intro a b ha hb
    dsimp only at ha hb ⊢
    erw [map_add, map_add, map_add, ha, hb]
  · dsimp only
    erw [reindexSum_in, reindexColumn_in, reindexSum_in, reindexColumn_in, reindexSum_in,
      reindexColumn_in]
    rfl

/-! ## The Eilenberg–Zilber arrow -/

theorem ezTerm_tmul (F : HA.Diagram R S) (G : HA.Diagram R T) (n i j : ℤ) (h : i + j = n)
    {p q : ℕ} (σ : HA.BarFlag S p) (τ : HA.BarFlag T q) (x : (HA.flagValue F σ).X (i + (p : ℤ)))
    (y : (HA.flagValue G τ).X (j + (q : ℤ))) :
    HA.ezTerm F G n i j h σ τ (x ⊗ₜ[R] y) =
      ∑ π : HA.LatticePath p q,
        (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
          HA.flagIn (F.tensor G) (p + q) (n + ((p + q : ℕ) : ℤ)) (π.flag σ τ)
            (((π.embed F G σ τ).f (n + ((p + q : ℕ) : ℤ))).hom
              (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ) (n + ((p + q : ℕ) : ℤ))
                (i + (p : ℤ)) (j + (q : ℤ)) (by push_cast; omega) (x ⊗ₜ[R] y))) := by
  unfold HA.ezTerm
  rw [LinearMap.sum_apply]
  rfl

theorem ezArrow_reindex {S' T' : Type} [PartialOrder S'] [Fintype S'] [PartialOrder T']
    [Fintype T'] (φ : S' → S) (hφ : StrictMono φ) (ψ : T' → T) (hψ : StrictMono ψ)
    (F : HA.Diagram R S) (G : HA.Diagram R T) (h : HA.EZCommutes F G)
    (h' : HA.EZCommutes (comapDiagram φ hφ F) (comapDiagram ψ hψ G))
    (hm : StrictMono (Prod.map φ ψ)) :
    HA.tensorMap (reindexTotal φ hφ F) (reindexTotal ψ hψ G) ≫ HA.ezArrow h =
      HA.ezArrow h' ≫ reindexTotal (Prod.map φ ψ) hm (F.tensor G) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  change (HA.ezMap F G n).comp (HA.tensorMapAux (reindexTotal φ hφ F) (reindexTotal ψ hψ G) n) =
    (reindexSum (Prod.map φ ψ) hm (F.tensor G) n).comp
      (HA.ezMap (comapDiagram φ hφ F) (comapDiagram ψ hψ G) n)
  refine DirectSum.linearMap_ext R fun ⟨⟨i, j⟩, hij⟩ => ?_
  refine TensorProduct.ext' fun a b => ?_
  change HA.ezMap F G n (HA.tensorMapAux (reindexTotal φ hφ F) (reindexTotal ψ hψ G) n
      (HA.tensorIn (HA.totalDiagram (comapDiagram φ hφ F))
        (HA.totalDiagram (comapDiagram ψ hψ G)) n i j hij (a ⊗ₜ[R] b))) =
    reindexSum (Prod.map φ ψ) hm (F.tensor G) n
      (HA.ezMap (comapDiagram φ hφ F) (comapDiagram ψ hψ G) n
        (HA.tensorIn (HA.totalDiagram (comapDiagram φ hφ F))
          (HA.totalDiagram (comapDiagram ψ hψ G)) n i j hij (a ⊗ₜ[R] b)))
  rw [HA.tensorMapAux_in]
  change HA.ezMap F G n (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j hij
      (reindexSum φ hφ F i a ⊗ₜ[R] reindexSum ψ hψ G j b)) = _
  rw [ImplicitAtlas.Full.XP.EZ.ez_bil, ImplicitAtlas.Full.XP.EZ.ez_bil]
  let L : HA.flagSum (comapDiagram φ hφ F) i →ₗ[R]
      HA.flagSum (comapDiagram ψ hψ G) j →ₗ[R] HA.flagSum (F.tensor G) n :=
    ((HA.ezBilin F G n i j hij).comp (reindexSum φ hφ F i)).compl₂ (reindexSum ψ hψ G j)
  let M : HA.flagSum (comapDiagram φ hφ F) i →ₗ[R]
      HA.flagSum (comapDiagram ψ hψ G) j →ₗ[R] HA.flagSum (F.tensor G) n :=
    (HA.ezBilin (comapDiagram φ hφ F) (comapDiagram ψ hψ G) n i j hij).compr₂
      (reindexSum (Prod.map φ ψ) hm (F.tensor G) n)
  show L a b = M a b
  refine flagSum_induction (comapDiagram φ hφ F) i (P := fun a => L a b = M a b) ?_ ?_ ?_ a
  · simp only [map_zero, LinearMap.zero_apply]
  · intro a a' ha ha'
    simp only [map_add, LinearMap.add_apply, ha, ha']
  intro p σ x
  refine flagSum_induction (comapDiagram ψ hψ G) j
    (P := fun b => L (HA.flagSumIn (comapDiagram φ hφ F) p i
          (HA.flagIn (comapDiagram φ hφ F) p (i + (p : ℤ)) σ x)) b =
      M (HA.flagSumIn (comapDiagram φ hφ F) p i
          (HA.flagIn (comapDiagram φ hφ F) p (i + (p : ℤ)) σ x)) b) ?_ ?_ ?_ b
  · simp only [map_zero]
  · intro b b' hb hb'
    simp only [map_add, hb, hb']
  intro q τ y
  show HA.ezBilin F G n i j hij
      (reindexSum φ hφ F i (HA.flagSumIn (comapDiagram φ hφ F) p i
        (HA.flagIn (comapDiagram φ hφ F) p (i + (p : ℤ)) σ x)))
      (reindexSum ψ hψ G j (HA.flagSumIn (comapDiagram ψ hψ G) q j
        (HA.flagIn (comapDiagram ψ hψ G) q (j + (q : ℤ)) τ y))) =
    reindexSum (Prod.map φ ψ) hm (F.tensor G) n
      (HA.ezBilin (comapDiagram φ hφ F) (comapDiagram ψ hψ G) n i j hij
        (HA.flagSumIn (comapDiagram φ hφ F) p i
          (HA.flagIn (comapDiagram φ hφ F) p (i + (p : ℤ)) σ x))
        (HA.flagSumIn (comapDiagram ψ hψ G) q j
          (HA.flagIn (comapDiagram ψ hψ G) q (j + (q : ℤ)) τ y)))
  rw [reindexSum_in, reindexColumn_in, reindexSum_in, reindexColumn_in,
    ImplicitAtlas.Full.XP.EZ.ez_gen F G, ImplicitAtlas.Full.XP.EZ.ez_gen
      (comapDiagram φ hφ F) (comapDiagram ψ hψ G)]
  refine Eq.trans ?_ (reindexSum_in (Prod.map φ ψ) hm (F.tensor G) n (p + q) _).symm
  refine congrArg (HA.flagSumIn (F.tensor G) (p + q) n) ?_
  rw [ezTerm_tmul, ezTerm_tmul]
  erw [map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  erw [map_smul]
  refine congrArg _ ?_
  exact (reindexColumn_in (Prod.map φ ψ) hm (F.tensor G) (p + q) _ (π.flag σ τ) _).symm

/-! ### Associativity -/

theorem tensor_map_in (F : HA.Diagram R S) (G : HA.Diagram R T) {a b c d : S × T} (h : a ≤ b)
    (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) (n u v : ℤ) (huv : u + v = n)
    (x : (F.obj a.1 b.1 h.1).X u) (y : (G.obj a.2 b.2 h.2).X v) :
    (((F.tensor G).map h i l r).f n).hom
        (HA.tensorIn (F.obj a.1 b.1 h.1) (G.obj a.2 b.2 h.2) n u v huv (x ⊗ₜ[R] y)) =
      HA.tensorIn (F.obj c.1 d.1 i.1) (G.obj c.2 d.2 i.2) n u v huv
        (((F.map h.1 i.1 l.1 r.1).f u).hom x ⊗ₜ[R] ((G.map h.2 i.2 l.2 r.2).f v).hom y) :=
  HA.tensorMapAux_in _ _ n u v huv x y

theorem map_map_apply {P : Type} [PartialOrder P] [Fintype P] (F : HA.Diagram R P)
    {a b c d e f : P} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f) (l : a ≤ c) (r : d ≤ b) (l' : c ≤ e)
    (r' : f ≤ d) (k : ℤ) (x : (F.obj a b h).X k) :
    ((F.map i j l' r').f k).hom (((F.map h i l r).f k).hom x) =
      ((F.map h j (l.trans l') (r'.trans r)).f k).hom x := by
  rw [← F.map_comp h i j l r l' r']
  rfl

theorem embed_in (F : HA.Diagram R S) (G : HA.Diagram R T) {p q : ℕ} (π : HA.LatticePath p q)
    (σ : HA.BarFlag S p) (τ : HA.BarFlag T q) (d u v : ℤ) (huv : u + v = d)
    (x : (HA.flagValue F σ).X u) (y : (HA.flagValue G τ).X v) :
    ((π.embed F G σ τ).f d).hom (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ) d u v huv
        (x ⊗ₜ[R] y)) =
      HA.tensorIn
        (F.obj (π.flag σ τ 0).1 (π.flag σ τ (Fin.last (p + q))).1
          ((π.flag σ τ).monotone (Fin.zero_le _)).1)
        (G.obj (π.flag σ τ 0).2 (π.flag σ τ (Fin.last (p + q))).2
          ((π.flag σ τ).monotone (Fin.zero_le _)).2) d u v huv
        (((F.map (σ.monotone (Fin.zero_le _)) ((π.flag σ τ).monotone (Fin.zero_le _)).1
            (ImplicitAtlas.Full.XP.EZ.flag_lo π σ τ).1
            (ImplicitAtlas.Full.XP.EZ.flag_hi π σ τ).1).f u).hom x ⊗ₜ[R]
          ((G.map (τ.monotone (Fin.zero_le _)) ((π.flag σ τ).monotone (Fin.zero_le _)).2
            (ImplicitAtlas.Full.XP.EZ.flag_lo π σ τ).2
            (ImplicitAtlas.Full.XP.EZ.flag_hi π σ τ).2).f v).hom y) :=
  HA.tensorMapAux_in _ _ d u v huv x y

variable {U : Type} [PartialOrder U] [Fintype U]

/-- The levelwise inverse associator, as a morphism of homotopy diagrams. -/
def tripleHom (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
    (hβ : StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2))) :
    HA.DiagramHom (F.tensor (G.tensor H))
      (comapDiagram (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H)) where
  app a b h := (assocIso (F.obj a.1 b.1 h.1) (G.obj a.2.1 b.2.1 h.2.1)
    (H.obj a.2.2 b.2.2 h.2.2)).inv
  naturality {a b c d} h i l r := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact bwdAux_natural (F.map h.1 i.1 l.1 r.1) (G.map h.2.1 i.2.1 l.2.1 r.2.1)
      (H.map h.2.2 i.2.2 l.2.2 r.2.2) n w

/-- The common value of the two iterated shuffle summands on a flag of `(S × T) × U`. -/
def canonElem (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U) {l : ℕ}
    (φ : HA.BarFlag ((S × T) × U) l) (a b : (S × T) × U) (hab : a ≤ b) (hlo : a ≤ φ 0)
    (hhi : φ (Fin.last l) ≤ b) (d m i1 j1 k1 : ℤ) (h1 : i1 + j1 = m) (h2 : m + k1 = d)
    (x : (F.obj a.1.1 b.1.1 hab.1.1).X i1) (y : (G.obj a.1.2 b.1.2 hab.1.2).X j1)
    (z : (H.obj a.2 b.2 hab.2).X k1) : (HA.flagValue ((F.tensor G).tensor H) φ).X d :=
  HA.tensorIn
    (HA.tensorCx
      (F.obj (φ 0).1.1 (φ (Fin.last l)).1.1 (φ.monotone (Fin.zero_le _)).1.1)
      (G.obj (φ 0).1.2 (φ (Fin.last l)).1.2 (φ.monotone (Fin.zero_le _)).1.2))
    (H.obj (φ 0).2 (φ (Fin.last l)).2 (φ.monotone (Fin.zero_le _)).2) d m k1 h2
    (HA.tensorIn
        (F.obj (φ 0).1.1 (φ (Fin.last l)).1.1 (φ.monotone (Fin.zero_le _)).1.1)
        (G.obj (φ 0).1.2 (φ (Fin.last l)).1.2 (φ.monotone (Fin.zero_le _)).1.2) m i1 j1 h1
        (((F.map hab.1.1 (φ.monotone (Fin.zero_le _)).1.1 hlo.1.1 hhi.1.1).f i1).hom x ⊗ₜ[R]
          ((G.map hab.1.2 (φ.monotone (Fin.zero_le _)).1.2 hlo.1.2 hhi.1.2).f j1).hom y)
      ⊗ₜ[R] ((H.map hab.2 (φ.monotone (Fin.zero_le _)).2 hlo.2 hhi.2).f k1).hom z)

def canonTerm (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U) (n : ℤ) {l : ℕ}
    (φ : HA.BarFlag ((S × T) × U) l) (a b : (S × T) × U) (hab : a ≤ b) (hlo : a ≤ φ 0)
    (hhi : φ (Fin.last l) ≤ b) (m i1 j1 k1 : ℤ) (h1 : i1 + j1 = m) (h2 : m + k1 = n + (l : ℤ))
    (x : (F.obj a.1.1 b.1.1 hab.1.1).X i1) (y : (G.obj a.1.2 b.1.2 hab.1.2).X j1)
    (z : (H.obj a.2 b.2 hab.2).X k1) : HA.flagSum ((F.tensor G).tensor H) n :=
  HA.flagSumIn ((F.tensor G).tensor H) l n
    (HA.flagIn ((F.tensor G).tensor H) l (n + (l : ℤ)) φ
      (canonElem F G H φ a b hab hlo hhi (n + (l : ℤ)) m i1 j1 k1 h1 h2 x y z))

theorem canonTerm_congr (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U) (n : ℤ)
    {l l' : ℕ} (hl : l = l') (φ : HA.BarFlag ((S × T) × U) l)
    (ψ : HA.BarFlag ((S × T) × U) l') (hφψ : ∀ k, φ k = ψ (Fin.cast (by omega) k))
    (a b : (S × T) × U) (hab : a ≤ b) (hlo : a ≤ φ 0) (hhi : φ (Fin.last l) ≤ b)
    (hlo' : a ≤ ψ 0) (hhi' : ψ (Fin.last l') ≤ b) (m m' i1 j1 k1 : ℤ) (h1 : i1 + j1 = m)
    (h2 : m + k1 = n + (l : ℤ)) (h1' : i1 + j1 = m') (h2' : m' + k1 = n + (l' : ℤ))
    (x : (F.obj a.1.1 b.1.1 hab.1.1).X i1) (y : (G.obj a.1.2 b.1.2 hab.1.2).X j1)
    (z : (H.obj a.2 b.2 hab.2).X k1) :
    canonTerm F G H n φ a b hab hlo hhi m i1 j1 k1 h1 h2 x y z =
      canonTerm F G H n ψ a b hab hlo' hhi' m' i1 j1 k1 h1' h2' x y z := by
  subst hl
  have e : φ = ψ := DFunLike.ext φ ψ fun k => hφψ k
  subst e
  subst h1
  subst h1'
  rfl

theorem ez_sign (i j : ℤ) (q r a b c d : ℕ) (h : a + b = c + d) :
    (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q : ℤ)) * (-1 : R) ^ a) *
        (HA.exchangeSign R (HA.parityOf (i + j)) (HA.parityOf (r : ℤ)) * (-1 : R) ^ b) =
      (HA.exchangeSign R (HA.parityOf j) (HA.parityOf (r : ℤ)) * (-1 : R) ^ c) *
        (HA.exchangeSign R (HA.parityOf i) (HA.parityOf ((q + r : ℕ) : ℤ)) * (-1 : R) ^ d) := by
  rw [ImplicitAtlas.Full.XP.EZ.exch_eq, ImplicitAtlas.Full.XP.EZ.exch_eq,
    ImplicitAtlas.Full.XP.EZ.exch_eq, ImplicitAtlas.Full.XP.EZ.exch_eq, shiftSign_add, mul_pow,
    pow_add (HA.shiftSign R i) q r]
  have hs : (-1 : R) ^ a * (-1) ^ b = (-1) ^ c * (-1) ^ d := by
    rw [← pow_add, ← pow_add, h]
  linear_combination
    (HA.shiftSign R i ^ q * HA.shiftSign R i ^ r * HA.shiftSign R j ^ r) * hs

theorem push_gen (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
    (hβ : StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2))) (n : ℤ) (l : ℕ)
    (Ψ : HA.BarFlag (S × T × U) l)
    (w : (HA.flagValue (F.tensor (G.tensor H)) Ψ).X (n + (l : ℤ))) :
    reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
        (HA.flagSumMap (tripleHom F G H hβ) n
          (HA.flagSumIn (F.tensor (G.tensor H)) l n
            (HA.flagIn (F.tensor (G.tensor H)) l (n + (l : ℤ)) Ψ w))) =
      HA.flagSumIn ((F.tensor G).tensor H) l n
        (HA.flagIn ((F.tensor G).tensor H) l (n + (l : ℤ))
          (pushFlag (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ Ψ)
          (((tripleHom F G H hβ).app (Ψ 0) (Ψ (Fin.last l))
            (Ψ.monotone (Fin.zero_le _))).f (n + (l : ℤ)) w)) := by
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]
  exact (reindexSum_in _ hβ _ n l _).trans
    (congrArg _ (reindexColumn_in _ hβ _ l _ Ψ _))

theorem ez_assoc_gen (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
    (hβ : StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2))) (n i j k : ℤ)
    (h : i + j + k = n) {p q r : ℕ} (σ : HA.BarFlag S p) (τ : HA.BarFlag T q)
    (υ : HA.BarFlag U r) (x : (HA.flagValue F σ).X (i + (p : ℤ)))
    (y : (HA.flagValue G τ).X (j + (q : ℤ))) (z : (HA.flagValue H υ).X (k + (r : ℤ))) :
    HA.ezBilin (F.tensor G) H n (i + j) k h
        (HA.ezBilin F G (i + j) i j rfl (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))
          (HA.flagSumIn G q j (HA.flagIn G q (j + (q : ℤ)) τ y)))
        (HA.flagSumIn H r k (HA.flagIn H r (k + (r : ℤ)) υ z)) =
      reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
        (HA.flagSumMap (tripleHom F G H hβ) n
          (HA.ezBilin F (G.tensor H) n i (j + k) (by omega)
            (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))
            (HA.ezBilin G H (j + k) j k rfl
              (HA.flagSumIn G q j (HA.flagIn G q (j + (q : ℤ)) τ y))
              (HA.flagSumIn H r k (HA.flagIn H r (k + (r : ℤ)) υ z))))) := by
  let a : (S × T) × U := ((σ 0, τ 0), υ 0)
  let b : (S × T) × U := ((σ (Fin.last p), τ (Fin.last q)), υ (Fin.last r))
  have hab : a ≤ b :=
    ⟨⟨σ.monotone (Fin.zero_le _), τ.monotone (Fin.zero_le _)⟩, υ.monotone (Fin.zero_le _)⟩
  have hloL : ∀ (π : HA.LatticePath p q) (π' : HA.LatticePath (p + q) r),
      a ≤ π'.flag (π.flag σ τ) υ 0 := fun π π' =>
    le_trans (show a ≤ (π.flag σ τ 0, υ 0) from
        ⟨ImplicitAtlas.Full.XP.EZ.flag_lo π σ τ, le_refl _⟩)
      (ImplicitAtlas.Full.XP.EZ.flag_lo π' (π.flag σ τ) υ)
  have hhiL : ∀ (π : HA.LatticePath p q) (π' : HA.LatticePath (p + q) r),
      π'.flag (π.flag σ τ) υ (Fin.last (p + q + r)) ≤ b := fun π π' =>
    le_trans (ImplicitAtlas.Full.XP.EZ.flag_hi π' (π.flag σ τ) υ)
      (show (π.flag σ τ (Fin.last (p + q)), υ (Fin.last r)) ≤ b from
        ⟨ImplicitAtlas.Full.XP.EZ.flag_hi π σ τ, le_refl _⟩)
  have hloR : ∀ (ρ : HA.LatticePath q r) (ρ' : HA.LatticePath p (q + r)),
      a ≤ pushFlag (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
        (ρ'.flag σ (ρ.flag τ υ)) 0 := by
    intro ρ ρ'
    have h1 := ImplicitAtlas.Full.XP.EZ.flag_lo ρ' σ (ρ.flag τ υ)
    have h2 := ImplicitAtlas.Full.XP.EZ.flag_lo ρ τ υ
    exact ⟨⟨h1.1, le_trans h2.1 h1.2.1⟩, le_trans h2.2 h1.2.2⟩
  have hhiR : ∀ (ρ : HA.LatticePath q r) (ρ' : HA.LatticePath p (q + r)),
      pushFlag (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
        (ρ'.flag σ (ρ.flag τ υ)) (Fin.last (p + (q + r))) ≤ b := by
    intro ρ ρ'
    have h1 := ImplicitAtlas.Full.XP.EZ.flag_hi ρ' σ (ρ.flag τ υ)
    have h2 := ImplicitAtlas.Full.XP.EZ.flag_hi ρ τ υ
    exact ⟨⟨h1.1, le_trans h1.2.1 h2.1⟩, le_trans h1.2.2 h2.2⟩
  have hmL : (i + (p : ℤ)) + (j + (q : ℤ)) = i + j + ((p + q : ℕ) : ℤ) := by push_cast; omega
  have hdL : i + j + ((p + q : ℕ) : ℤ) + (k + (r : ℤ)) = n + ((p + q + r : ℕ) : ℤ) := by
    push_cast; omega
  have hdR : (i + (p : ℤ)) + (j + (q : ℤ)) + (k + (r : ℤ)) = n + ((p + (q + r) : ℕ) : ℤ) := by
    push_cast; omega
  have hL : ∀ π : HA.LatticePath p q,
      HA.ezBilin (F.tensor G) H n (i + j) k h
          (HA.flagSumIn (F.tensor G) (p + q) (i + j)
            (HA.flagIn (F.tensor G) (p + q) (i + j + ((p + q : ℕ) : ℤ)) (π.flag σ τ)
              (((π.embed F G σ τ).f (i + j + ((p + q : ℕ) : ℤ))).hom
                (HA.tensorIn (HA.flagValue F σ) (HA.flagValue G τ) (i + j + ((p + q : ℕ) : ℤ))
                  (i + (p : ℤ)) (j + (q : ℤ)) hmL (x ⊗ₜ[R] y)))))
          (HA.flagSumIn H r k (HA.flagIn H r (k + (r : ℤ)) υ z)) =
        ∑ π' : HA.LatticePath (p + q) r,
          (HA.exchangeSign R (HA.parityOf (i + j)) (HA.parityOf (r : ℤ)) *
              (-1 : R) ^ π'.invCount) •
            canonTerm F G H n (π'.flag (π.flag σ τ) υ) a b hab (hloL π π') (hhiL π π')
              (i + j + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) (k + (r : ℤ)) hmL hdL
              x y z := by
    intro π
    rw [ImplicitAtlas.Full.XP.EZ.ez_gen (F.tensor G) H n (i + j) k h (π.flag σ τ) υ, ezTerm_tmul,
      map_sum]
    refine Finset.sum_congr rfl fun π' _ => ?_
    rw [map_smul]
    refine congrArg _ ?_
    refine congrArg (HA.flagSumIn ((F.tensor G).tensor H) (p + q + r) n)
      (congrArg (HA.flagIn ((F.tensor G).tensor H) (p + q + r)
        (n + ((p + q + r : ℕ) : ℤ)) (π'.flag (π.flag σ τ) υ)) ?_)
    have e1 := embed_in F G π σ τ (i + j + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) hmL x y
    rw [e1]
    refine (embed_in (F.tensor G) H π' (π.flag σ τ) υ (n + ((p + q + r : ℕ) : ℤ))
      (i + j + ((p + q : ℕ) : ℤ)) (k + (r : ℤ)) hdL _ z).trans ?_
    refine congrArg (fun t => HA.tensorIn _ _ (n + ((p + q + r : ℕ) : ℤ))
      (i + j + ((p + q : ℕ) : ℤ)) (k + (r : ℤ)) hdL (t ⊗ₜ[R] _)) ?_
    refine (tensor_map_in F G _ _ _ _ _ (i + (p : ℤ)) (j + (q : ℤ)) hmL _ _).trans ?_
    refine congrArg (HA.tensorIn _ _ (i + j + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ))
      hmL) ?_
    exact congrArg₂ (fun s t => s ⊗ₜ[R] t)
      (map_map_apply F _ _ _ _ _ _ _ (i + (p : ℤ)) x)
      (map_map_apply G _ _ _ _ _ _ _ (j + (q : ℤ)) y)
  have hmR : j + k + ((q + r : ℕ) : ℤ) = (j + (q : ℤ)) + (k + (r : ℤ)) := by push_cast; omega
  have hR : ∀ ρ : HA.LatticePath q r,
      reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
        (HA.flagSumMap (tripleHom F G H hβ) n
          (HA.ezBilin F (G.tensor H) n i (j + k) (by omega)
            (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))
            (HA.flagSumIn (G.tensor H) (q + r) (j + k)
              (HA.flagIn (G.tensor H) (q + r) (j + k + ((q + r : ℕ) : ℤ)) (ρ.flag τ υ)
                (((ρ.embed G H τ υ).f (j + k + ((q + r : ℕ) : ℤ))).hom
                  (HA.tensorIn (HA.flagValue G τ) (HA.flagValue H υ)
                    (j + k + ((q + r : ℕ) : ℤ)) (j + (q : ℤ)) (k + (r : ℤ)) hmR.symm
                    (y ⊗ₜ[R] z))))))) =
        ∑ ρ' : HA.LatticePath p (q + r),
          (HA.exchangeSign R (HA.parityOf i) (HA.parityOf ((q + r : ℕ) : ℤ)) *
              (-1 : R) ^ ρ'.invCount) •
            canonTerm F G H n
              (pushFlag (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
                (ρ'.flag σ (ρ.flag τ υ))) a b hab (hloR ρ ρ') (hhiR ρ ρ')
              ((i + (p : ℤ)) + (j + (q : ℤ))) (i + (p : ℤ)) (j + (q : ℤ)) (k + (r : ℤ)) rfl hdR
              x y z := by
    intro ρ
    rw [ImplicitAtlas.Full.XP.EZ.ez_gen F (G.tensor H) n i (j + k) (by omega) σ (ρ.flag τ υ),
      ezTerm_tmul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    rw [map_smul, map_smul, map_smul]
    refine congrArg _ ?_
    refine (push_gen F G H hβ n (p + (q + r)) _ _).trans ?_
    refine congrArg (HA.flagSumIn ((F.tensor G).tensor H) (p + (q + r)) n)
      (congrArg (HA.flagIn ((F.tensor G).tensor H) (p + (q + r))
        (n + ((p + (q + r) : ℕ) : ℤ)) (pushFlag (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
          (ρ'.flag σ (ρ.flag τ υ)))) ?_)
    have e1 := embed_in G H ρ τ υ (j + k + ((q + r : ℕ) : ℤ)) (j + (q : ℤ)) (k + (r : ℤ))
      hmR.symm y z
    have hdR' : (i + (p : ℤ)) + (j + k + ((q + r : ℕ) : ℤ)) = n + ((p + (q + r) : ℕ) : ℤ) := by
      push_cast; omega
    have e2 := embed_in F (G.tensor H) ρ' σ (ρ.flag τ υ) (n + ((p + (q + r) : ℕ) : ℤ))
      (i + (p : ℤ)) (j + k + ((q + r : ℕ) : ℤ)) hdR' x
      (((ρ.embed G H τ υ).f (j + k + ((q + r : ℕ) : ℤ))).hom
        (HA.tensorIn (HA.flagValue G τ) (HA.flagValue H υ) (j + k + ((q + r : ℕ) : ℤ))
          (j + (q : ℤ)) (k + (r : ℤ)) hmR.symm (y ⊗ₜ[R] z)))
    refine (congrArg _ e2).trans ?_
    rw [e1]
    have e3 := tensor_map_in G H
      (a := ((ρ.flag τ υ) 0)) (b := (ρ.flag τ υ) (Fin.last (q + r)))
      (c := ((ρ'.flag σ (ρ.flag τ υ)) 0).2)
      (d := ((ρ'.flag σ (ρ.flag τ υ)) (Fin.last (p + (q + r)))).2)
      ((ρ.flag τ υ).monotone (Fin.zero_le _))
      ((ρ'.flag σ (ρ.flag τ υ)).monotone (Fin.zero_le _)).2
      (ImplicitAtlas.Full.XP.EZ.flag_lo ρ' σ (ρ.flag τ υ)).2
      (ImplicitAtlas.Full.XP.EZ.flag_hi ρ' σ (ρ.flag τ υ)).2
      (j + k + ((q + r : ℕ) : ℤ)) (j + (q : ℤ)) (k + (r : ℤ)) hmR.symm
      (((G.map (τ.monotone (Fin.zero_le _)) ((ρ.flag τ υ).monotone (Fin.zero_le _)).1
        (ImplicitAtlas.Full.XP.EZ.flag_lo ρ τ υ).1
        (ImplicitAtlas.Full.XP.EZ.flag_hi ρ τ υ).1).f (j + (q : ℤ))).hom y)
      (((H.map (υ.monotone (Fin.zero_le _)) ((ρ.flag τ υ).monotone (Fin.zero_le _)).2
        (ImplicitAtlas.Full.XP.EZ.flag_lo ρ τ υ).2
        (ImplicitAtlas.Full.XP.EZ.flag_hi ρ τ υ).2).f (k + (r : ℤ))).hom z)
    rw [map_map_apply, map_map_apply] at e3
    erw [e3]
    exact bwdAux_gen _ _ _ (n + ((p + (q + r) : ℕ) : ℤ)) ((i + (p : ℤ)) + (j + (q : ℤ)))
      (i + (p : ℤ)) (j + (q : ℤ)) (k + (r : ℤ)) (j + k + ((q + r : ℕ) : ℤ)) rfl hdR
      hmR.symm hdR' _ _ _
  rw [ImplicitAtlas.Full.XP.EZ.ez_gen F G (i + j) i j rfl σ τ x y,
    ImplicitAtlas.Full.XP.EZ.ez_gen G H (j + k) j k rfl τ υ y z, ezTerm_tmul, ezTerm_tmul]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [hL, hR]
  simp only [Finset.smul_sum, smul_smul]
  obtain ⟨e, he⟩ := pathEquiv_exists p q r
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun l => ?_
  refine congrArg₂ (· • ·) (ez_sign i j q r _ _ _ _ (invCount_assoc p q r l (e l) (he l))) ?_
  refine canonTerm_congr F G H n (add_assoc p q r) _ _ (fun t => ?_) a b hab _ _ _ _ _ _ _ _ _
    _ _ _ _ x y z
  show ((σ (leftVertex l t).1, τ (leftVertex l t).2.1), υ (leftVertex l t).2.2) =
    ((σ (rightVertex (e l) t).1, τ (rightVertex (e l) t).2.1), υ (rightVertex (e l) t).2.2)
  rw [he l t]

theorem ez_assoc (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
    (hFG : HA.EZCommutes F G) (hGH : HA.EZCommutes G H)
    (h₁ : HA.EZCommutes (F.tensor G) H) (h₂ : HA.EZCommutes F (G.tensor H))
    (hβ : StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2))) :
    HA.tensorMap (HA.ezArrow hFG) (𝟙 _) ≫ HA.ezArrow h₁ =
      (assocIso (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H)).hom ≫
        HA.tensorMap (𝟙 _) (HA.ezArrow hGH) ≫ HA.ezArrow h₂ ≫
          HA.totalMap (tripleHom F G H hβ) ≫
            reindexTotal (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
              ((F.tensor G).tensor H) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  change HA.ezMap (F.tensor G) H n
      (HA.tensorMapAux (HA.ezArrow hFG) (𝟙 (HA.totalDiagram H)) n w) =
    reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
      (HA.flagSumMap (tripleHom F G H hβ) n
        (HA.ezMap F (G.tensor H) n
          (HA.tensorMapAux (𝟙 (HA.totalDiagram F)) (HA.ezArrow hGH) n
            (fwdAux (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H) n w))))
  refine left_induction (A := HA.totalDiagram F) (B := HA.totalDiagram G)
    (C := HA.totalDiagram H)
    (P := fun w => HA.ezMap (F.tensor G) H n
        (HA.tensorMapAux (HA.ezArrow hFG) (𝟙 (HA.totalDiagram H)) n w) =
      reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
        (HA.flagSumMap (tripleHom F G H hβ) n
          (HA.ezMap F (G.tensor H) n
            (HA.tensorMapAux (𝟙 (HA.totalDiagram F)) (HA.ezArrow hGH) n
              (fwdAux (HA.totalDiagram F) (HA.totalDiagram G) (HA.totalDiagram H) n w)))))
    ?_ ?_ (fun i j k h x y z => ?_) w
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  have e1 : (HA.ezArrow hFG).f (i + j)
        (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) (i + j) i j rfl (x ⊗ₜ[R] y)) =
      HA.ezBilin F G (i + j) i j rfl x y :=
    ImplicitAtlas.Full.XP.EZ.ez_bil F G (i + j) i j rfl x y
  have e2 : (HA.ezArrow hGH).f (j + k)
        (HA.tensorIn (HA.totalDiagram G) (HA.totalDiagram H) (j + k) j k rfl (y ⊗ₜ[R] z)) =
      HA.ezBilin G H (j + k) j k rfl y z :=
    ImplicitAtlas.Full.XP.EZ.ez_bil G H (j + k) j k rfl y z
  have e3 : (𝟙 (HA.totalDiagram H) : HA.totalDiagram H ⟶ HA.totalDiagram H).f k z = z := rfl
  have e4 : (𝟙 (HA.totalDiagram F) : HA.totalDiagram F ⟶ HA.totalDiagram F).f i x = x := rfl
  dsimp only
  rw [fwdAux_gen _ _ _ n (i + j) i j k (j + k) rfl h rfl (by omega), HA.tensorMapAux_in,
    HA.tensorMapAux_in]
  erw [e1, e2, e3, e4, ImplicitAtlas.Full.XP.EZ.ez_bil, ImplicitAtlas.Full.XP.EZ.ez_bil]
  refine flagSum_induction F i
    (P := fun x => HA.ezBilin (F.tensor G) H n (i + j) k h
        (HA.ezBilin F G (i + j) i j rfl x y) z =
      reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
        (HA.flagSumMap (tripleHom F G H hβ) n
          (HA.ezBilin F (G.tensor H) n i (j + k) (by omega) x
            (HA.ezBilin G H (j + k) j k rfl y z)))) ?_ ?_ (fun p σ x => ?_) x
  · simp only [map_zero, LinearMap.zero_apply]
  · intro a b ha hb
    dsimp only at ha hb ⊢
    simp only [map_add, LinearMap.add_apply, ha, hb]
  refine flagSum_induction G j
    (P := fun y => HA.ezBilin (F.tensor G) H n (i + j) k h
        (HA.ezBilin F G (i + j) i j rfl
          (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x)) y) z =
      reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
        (HA.flagSumMap (tripleHom F G H hβ) n
          (HA.ezBilin F (G.tensor H) n i (j + k) (by omega)
            (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))
            (HA.ezBilin G H (j + k) j k rfl y z)))) ?_ ?_ (fun q τ y => ?_) y
  · simp only [map_zero, LinearMap.zero_apply]
  · intro a b ha hb
    dsimp only at ha hb ⊢
    simp only [map_add, LinearMap.add_apply, ha, hb]
  refine flagSum_induction H k
    (P := fun z => HA.ezBilin (F.tensor G) H n (i + j) k h
        (HA.ezBilin F G (i + j) i j rfl
          (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))
          (HA.flagSumIn G q j (HA.flagIn G q (j + (q : ℤ)) τ y))) z =
      reindexSum (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H) n
        (HA.flagSumMap (tripleHom F G H hβ) n
          (HA.ezBilin F (G.tensor H) n i (j + k) (by omega)
            (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))
            (HA.ezBilin G H (j + k) j k rfl
              (HA.flagSumIn G q j (HA.flagIn G q (j + (q : ℤ)) τ y)) z)))) ?_ ?_
      (fun r υ z => ?_) z
  · simp only [map_zero]
  · intro a b ha hb
    dsimp only at ha hb ⊢
    simp only [map_add, ha, hb]
  exact ez_assoc_gen F G H hβ n i j k h σ τ υ x y z

/-! ## The statement of the card -/

theorem proved (R : Type) [CommRing R] :
    (∀ (A B C : CochainComplex (ModuleCat R) ℤ),
      ∃ α : HA.tensorCx (HA.tensorCx A B) C ≅ HA.tensorCx A (HA.tensorCx B C),
        tensorCxAssociator A B C α) ∧
    (∀ (S : Type) [PartialOrder S] [Fintype S] (G : HA.Diagram R S)
        (h : StrictMono (fun s : S => s)), reindexTotal (fun s => s) h G = 𝟙 _) ∧
    (∀ (S T U : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] [PartialOrder U]
        [Fintype U] (φ : S → T) (hφ : StrictMono φ) (ψ : T → U) (hψ : StrictMono ψ)
        (G : HA.Diagram R U),
      reindexTotal φ hφ (comapDiagram ψ hψ G) ≫ reindexTotal ψ hψ G =
        reindexTotal (fun s => ψ (φ s)) (hψ.comp hφ) G) ∧
    (∀ (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] (e : S ≃o T)
        (G : HA.Diagram R T), IsIso (reindexTotal e e.strictMono G)) ∧
    (∀ (S S' T T' : Type) [PartialOrder S] [Fintype S] [PartialOrder S'] [Fintype S']
        [PartialOrder T] [Fintype T] [PartialOrder T'] [Fintype T']
        (φ : S' → S) (hφ : StrictMono φ) (ψ : T' → T) (hψ : StrictMono ψ)
        (F : HA.Diagram R S) (G : HA.Diagram R T) (h : HA.EZCommutes F G)
        (h' : HA.EZCommutes (comapDiagram φ hφ F) (comapDiagram ψ hψ G))
        (hm : StrictMono (Prod.map φ ψ)),
      HA.tensorMap (reindexTotal φ hφ F) (reindexTotal ψ hψ G) ≫ HA.ezArrow h =
        HA.ezArrow h' ≫ reindexTotal (Prod.map φ ψ) hm (F.tensor G)) ∧
    (∀ (S T U : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] [PartialOrder U]
        [Fintype U] (F : HA.Diagram R S) (G : HA.Diagram R T) (H : HA.Diagram R U)
        (hFG : HA.EZCommutes F G) (hGH : HA.EZCommutes G H)
        (h₁ : HA.EZCommutes (F.tensor G) H) (h₂ : HA.EZCommutes F (G.tensor H))
        (hβ : StrictMono (fun s : S × T × U => ((s.1, s.2.1), s.2.2))),
      ∃ m : HA.DiagramHom (F.tensor (G.tensor H))
          (comapDiagram (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ ((F.tensor G).tensor H)),
        (∀ a b hab α, tensorCxAssociator _ _ _ α → m.app a b hab = α.inv) ∧
        ∀ α : HA.tensorCx (HA.tensorCx (HA.totalDiagram F) (HA.totalDiagram G))
              (HA.totalDiagram H) ≅
            HA.tensorCx (HA.totalDiagram F)
              (HA.tensorCx (HA.totalDiagram G) (HA.totalDiagram H)),
          tensorCxAssociator _ _ _ α →
            HA.tensorMap (HA.ezArrow hFG) (𝟙 _) ≫ HA.ezArrow h₁ =
              α.hom ≫ HA.tensorMap (𝟙 _) (HA.ezArrow hGH) ≫ HA.ezArrow h₂ ≫ HA.totalMap m ≫
                reindexTotal (fun s : S × T × U => ((s.1, s.2.1), s.2.2)) hβ
                  ((F.tensor G).tensor H)) := by
  refine ⟨fun A B C => ⟨assocIso A B C, assocIso_spec A B C⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ _ G h
    exact reindexTotal_id G h
  · intro S T U _ _ _ _ _ _ φ hφ ψ hψ G
    exact reindexTotal_comp φ hφ ψ hψ G
  · intro S T _ _ _ _ e G
    exact ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.reindexTotal_isIso
      e e.strictMono G
  · intro S S' T T' _ _ _ _ _ _ _ _ φ hφ ψ hψ F G h h' hm
    exact ezArrow_reindex φ hφ ψ hψ F G h h' hm
  · intro S T U _ _ _ _ _ _ F G H hFG hGH h₁ h₂ hβ
    refine ⟨tripleHom F G H hβ, fun a b hab α hα => ?_, fun α hα => ?_⟩
    · rw [eq_assocIso _ _ _ α hα]
      rfl
    · rw [eq_assocIso _ _ _ α hα]
      exact ez_assoc F G H hFG hGH h₁ h₂ hβ

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

end
