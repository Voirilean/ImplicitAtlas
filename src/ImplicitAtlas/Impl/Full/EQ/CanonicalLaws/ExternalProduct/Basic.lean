import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Natural

/-!
Naturality and the Leibniz rule for the external product of pair chains with orientation lines,
before the crossings (Pardon §7.3).
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct

open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularChain)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### The orientation lines -/

/-- The product of orientation lines is natural under linear identifications. -/
theorem lineCast_lineMul (F1 F2 F1' F2' : ObsSpace) (ρ1 : F1.V ≃L[ℝ] F1'.V)
    (ρ2 : F2.V ≃L[ℝ] F2'.V) (l1 : Line R F1) (l2 : Line R F2) :
    lineCast R (F1.prod F2) (F1'.prod F2') (ρ1.prod ρ2) (lineMul R F1 F2 l1 l2) =
      lineMul R F1' F2' (lineCast R F1 F1' ρ1 l1) (lineCast R F2 F2' ρ2 l2) := by
  have h1 := obsDim_eq ρ1
  have h2 := obsDim_eq ρ2
  obtain ⟨V1, d1, e1⟩ := F1'
  obtain ⟨V2, d2, e2⟩ := F2'
  dsimp only at h1 h2
  subst h1
  subst h2
  exact (ImplicitAtlas.Full.FA.CycleProduct.prodDual_tr R
    (ContinuousLinearEquiv.refl ℝ (F1.V × F2.V)) (ContinuousLinearEquiv.refl ℝ (V1 × V2))
    ρ1 ρ2 (ρ1.prod ρ2) (fun _ _ => rfl) F1.dim F2.dim (F1.dim + F2.dim) rfl F1.finrank_eq
    F2.finrank_eq e1 e2 l1 l2).symm

/-! ### The external product of pair chains -/

section Product
variable {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K} {A1 A2 X1 X2 : Type}
  [TopologicalSpace X1] [TopologicalSpace X2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

theorem comp_prodHom_id :
    μ.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) (FaceIndex.Hom.id Y2.toFaceIndex)) = μ :=
  rfl

/-- Naturality of the external product of augmented chains in the two spaces. -/
theorem extCross_push {X1' X2' : Type} [TopologicalSpace X1'] [TopologicalSpace X2']
    (f1 : C(X1, X1')) (f2 : C(X2, X2')) (p q n : ℕ) (a : augmentedChain Y1 A1 X1 p)
    (b : augmentedChain Y2 A2 X2 q) :
    extCross μ hμ p q n
        (augmentedPush Y1 Y1 A1 X1 X1' (FaceIndex.Hom.id Y1.toFaceIndex) f1 p a)
        (augmentedPush Y2 Y2 A2 X2 X2' (FaceIndex.Hom.id Y2.toFaceIndex) f2 q b) =
      augmentedPush Z Z (A1 ⊕ₗ A2) (X1 × X2) (X1' × X2') (FaceIndex.Hom.id Z.toFaceIndex)
        (f1.prodMap f2) n (extCross μ hμ p q n a b) :=
  extCross_augmentedPush μ hμ (FaceIndex.Hom.id Y1.toFaceIndex) (valid_id Y1)
    (FaceIndex.Hom.id Y2.toFaceIndex) (valid_id Y2) f1 f2 p q n a b

/-- Naturality of the external product of pair chains in the two pairs. -/
theorem extPair_push {X1' X2' : Type} [TopologicalSpace X1'] [TopologicalSpace X2']
    (T1 : Set X1) (T2 : Set X2) (T1' : Set X1') (T2' : Set X2') (f1 : C(X1, X1'))
    (h1 : MapsTo f1 T1 T1') (f2 : C(X2, X2')) (h2 : MapsTo f2 T2 T2')
    (h : MapsTo (f1.prodMap f2) (prodSub T1 T2) (prodSub T1' T2')) (p q : ℕ)
    (c1 : PairChain R Y1 A1 X1 T1 p) (c2 : PairChain R Y2 A2 X2 T2 q) :
    extPair R μ hμ T1' T2' p q (pushSpace R f1 h1 p c1) (pushSpace R f2 h2 q c2) =
      pushSpace R (f1.prodMap f2) h (p + q) (extPair R μ hμ T1 T2 p q c1 c2) := by
  induction c1 using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul r a =>
    induction c2 using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s b =>
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      unfold pushSpace
      rw [pairLift_tmul, pairLift_tmul, extPair_tmul, extPair_tmul, pairLift_tmul,
        extCross_push μ hμ f1 f2 p q (p + q) a b]

/-! ### The differential -/

theorem pairCast_mk_extCross [LinearOrder A1] [LinearOrder A2] {T : Set (X1 × X2)}
    (p q n n' : ℕ) (h : n = n') (r : R) (a : augmentedChain Y1 A1 X1 p)
    (b : augmentedChain Y2 A2 X2 q) :
    pairCast R (Y := Z) (A := A1 ⊕ₗ A2) (T := T) h
        (r ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross μ hμ p q n a b)) =
      r ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross μ hμ p q n' a b) := by
  subst h
  rfl

theorem pairCast_extPair [LinearOrder A1] [LinearOrder A2] (T1 : Set X1) (T2 : Set X2)
    (p q n : ℕ) (h : p + q = n) (r s : R) (a : augmentedChain Y1 A1 X1 p)
    (b : augmentedChain Y2 A2 X2 q) :
    pairCast R h (extPair R μ hμ T1 T2 p q (r ⊗ₜ[ℤ] Submodule.Quotient.mk a)
        (s ⊗ₜ[ℤ] Submodule.Quotient.mk b)) =
      (r * s) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross μ hμ p q n a b) := by
  rw [extPair_tmul]
  exact pairCast_mk_extCross R μ hμ p q (p + q) n h (r * s) a b

theorem pairDiff_tmul [LinearOrder A1] {T : Set X1} (n : ℕ) (r : R)
    (c : augmentedChain Y1 A1 X1 (n + 1)) :
    pairDiff R T n (r ⊗ₜ[ℤ] Submodule.Quotient.mk c) =
      r ⊗ₜ[ℤ] Submodule.Quotient.mk (augmentedDiff Y1 A1 X1 n c + augmentedHorizDiff Y1 A1 X1 n c) :=
  rfl

theorem tmul_mk_neg_one_pow {M : Type} [AddCommGroup M] (r : R) (k : ℕ) (x : M) :
    r ⊗ₜ[ℤ] ((-1 : ℤ) ^ k • x) = (-1 : R) ^ k • (r ⊗ₜ[ℤ] x) := by
  rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ k)]
  push_cast
  rfl

/-- Leibniz rule for the external product of pair chains, both factors of positive degree. -/
theorem pairDiff_extPair [LinearOrder A1] [LinearOrder A2] (hF : FaceOrientationWellPosed)
    (hP : ProductOrientationWellPosed) (hW : ProductFaceWellPosed) (T1 : Set X1) (T2 : Set X2)
    (p q : ℕ) (c1 : PairChain R Y1 A1 X1 T1 (p + 1)) (c2 : PairChain R Y2 A2 X2 T2 (q + 1))
    (h : p + 1 + (q + 1) = p + q + 1 + 1) (h1 : p + (q + 1) = p + q + 1)
    (h2 : p + 1 + q = p + q + 1) :
    pairDiff R (prodSub T1 T2) (p + q + 1)
        (pairCast R h (extPair R μ hμ T1 T2 (p + 1) (q + 1) c1 c2)) =
      pairCast R h1 (extPair R μ hμ T1 T2 p (q + 1) (pairDiff R T1 p c1) c2) +
        (-1 : R) ^ (p + 1) •
          pairCast R h2 (extPair R μ hμ T1 T2 (p + 1) q c1 (pairDiff R T2 q c2)) := by
  induction c1 using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
    abel
  | tmul r a =>
    induction c2 using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero, add_zero]
    | add x y hx hy =>
      simp only [map_add, smul_add, hx, hy]
      abel
    | tmul s b =>
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [pairCast_extPair R μ hμ T1 T2 (p + 1) (q + 1) _ h, pairDiff_tmul, pairDiff_tmul,
        pairDiff_tmul, pairCast_extPair R μ hμ T1 T2 p (q + 1) _ h1,
        pairCast_extPair R μ hμ T1 T2 (p + 1) q _ h2]
      have e : augmentedDiff Z (A1 ⊕ₗ A2) (X1 × X2) (p + q + 1)
              (extCross μ hμ (p + 1) (q + 1) (p + q + 1 + 1) a b) +
            augmentedHorizDiff Z (A1 ⊕ₗ A2) (X1 × X2) (p + q + 1)
              (extCross μ hμ (p + 1) (q + 1) (p + q + 1 + 1) a b) =
          extCross μ hμ p (q + 1) (p + q + 1)
              (augmentedDiff Y1 A1 X1 p a + augmentedHorizDiff Y1 A1 X1 p a) b +
            (-1 : ℤ) ^ (p + 1) • extCross μ hμ (p + 1) q (p + q + 1) a
              (augmentedDiff Y2 A2 X2 q b + augmentedHorizDiff Y2 A2 X2 q b) := by
        rw [augmentedDiff_extCross μ hμ hF hP hW, augmentedHorizDiff_extCross]
        simp only [map_add, LinearMap.add_apply, smul_add]
        abel
      rw [e, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, TensorProduct.tmul_add,
        tmul_mk_neg_one_pow]

/-- Leibniz rule, first factor of degree zero. -/
theorem pairDiff_extPair_zero_left [LinearOrder A1] [LinearOrder A2]
    (hF : FaceOrientationWellPosed) (hP : ProductOrientationWellPosed) (hW : ProductFaceWellPosed)
    (T1 : Set X1) (T2 : Set X2) (q : ℕ) (c1 : PairChain R Y1 A1 X1 T1 0)
    (c2 : PairChain R Y2 A2 X2 T2 (q + 1)) (h : 0 + (q + 1) = 0 + q + 1) :
    pairDiff R (prodSub T1 T2) (0 + q) (pairCast R h (extPair R μ hμ T1 T2 0 (q + 1) c1 c2)) =
      extPair R μ hμ T1 T2 0 q c1 (pairDiff R T2 q c2) := by
  induction c1 using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul r a =>
    induction c2 using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s b =>
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [pairCast_extPair R μ hμ T1 T2 0 (q + 1) _ h, pairDiff_tmul, pairDiff_tmul, extPair_tmul]
      have e : augmentedDiff Z (A1 ⊕ₗ A2) (X1 × X2) (0 + q)
              (extCross μ hμ 0 (q + 1) (0 + q + 1) a b) +
            augmentedHorizDiff Z (A1 ⊕ₗ A2) (X1 × X2) (0 + q)
              (extCross μ hμ 0 (q + 1) (0 + q + 1) a b) =
          extCross μ hμ 0 q (0 + q) a
            (augmentedDiff Y2 A2 X2 q b + augmentedHorizDiff Y2 A2 X2 q b) := by
        rw [augmentedDiff_extCross_zero_left μ hμ hF hP hW,
          augmentedHorizDiff_extCross_zero_left, map_add]
      rw [e]

/-- Leibniz rule, second factor of degree zero. -/
theorem pairDiff_extPair_zero_right [LinearOrder A1] [LinearOrder A2]
    (hF : FaceOrientationWellPosed) (hP : ProductOrientationWellPosed) (hW : ProductFaceWellPosed)
    (T1 : Set X1) (T2 : Set X2) (p : ℕ) (c1 : PairChain R Y1 A1 X1 T1 (p + 1))
    (c2 : PairChain R Y2 A2 X2 T2 0) (h : p + 1 + 0 = p + 0 + 1) :
    pairDiff R (prodSub T1 T2) (p + 0) (pairCast R h (extPair R μ hμ T1 T2 (p + 1) 0 c1 c2)) =
      extPair R μ hμ T1 T2 p 0 (pairDiff R T1 p c1) c2 := by
  induction c1 using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul r a =>
    induction c2 using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s b =>
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [pairCast_extPair R μ hμ T1 T2 (p + 1) 0 _ h, pairDiff_tmul, pairDiff_tmul, extPair_tmul]
      have e : augmentedDiff Z (A1 ⊕ₗ A2) (X1 × X2) (p + 0)
              (extCross μ hμ (p + 1) 0 (p + 0 + 1) a b) +
            augmentedHorizDiff Z (A1 ⊕ₗ A2) (X1 × X2) (p + 0)
              (extCross μ hμ (p + 1) 0 (p + 0 + 1) a b) =
          extCross μ hμ p 0 (p + 0)
            (augmentedDiff Y1 A1 X1 p a + augmentedHorizDiff Y1 A1 X1 p a) b := by
        rw [augmentedDiff_extCross_zero_right μ hμ hF hP hW,
          augmentedHorizDiff_extCross_zero_right, map_add, LinearMap.add_apply]
      rw [e]

end Product

/-! ### The statement -/

/-- §7.3: the external product before the crossings is natural and satisfies the Leibniz rule. -/
theorem proved :
    (∀ (R : Type) [CommRing R] {I1 I2 K : Type} (Y1 : MFSet I1) (Y2 : MFSet I2) (Z : MFSet K)
    (A1 A2 X1 X2 X1' X2' : Type) [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace X1'] [TopologicalSpace X2'] [LinearOrder A1] [LinearOrder A2]
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (T1 : Set X1) (T2 : Set X2) (T1' : Set X1') (T2' : Set X2') (F1 F2 F1' F2' : ObsSpace)
    (f1 : C(X1, X1')) (h1 : MapsTo f1 T1 T1') (f2 : C(X2, X2')) (h2 : MapsTo f2 T2 T2')
    (h : MapsTo (f1.prodMap f2) (prodSub T1 T2) (prodSub T1' T2'))
    (ρ1 : F1.V ≃L[ℝ] F1'.V) (ρ2 : F2.V ≃L[ℝ] F2'.V) (p q : ℕ),
    (prodPre R μ hμ (A1 := A1) (A2 := A2) T1' T2' p q F1' F2') ∘ₗ
        TensorProduct.map
          (TensorProduct.map (pushSpace R (Y := Y1) (A := A1) f1 h1 p) (lineCast R F1 F1' ρ1))
          (TensorProduct.map (pushSpace R (Y := Y2) (A := A2) f2 h2 q) (lineCast R F2 F2' ρ2)) =
      TensorProduct.map (pushSpace R (Y := Z) (A := A1 ⊕ₗ A2) (f1.prodMap f2) h (p + q))
          (lineCast R (F1.prod F2) (F1'.prod F2') (ρ1.prod ρ2)) ∘ₗ
        prodPre R μ hμ (A1 := A1) (A2 := A2) T1 T2 p q F1 F2) ∧
    (FaceOrientationWellPosed → ProductOrientationWellPosed → ProductFaceWellPosed →
  ∀ (R : Type) [CommRing R] {I1 I2 K : Type} (Y1 : MFSet I1) (Y2 : MFSet I2) (Z : MFSet K)
    (A1 A2 X1 X2 : Type) [TopologicalSpace X1] [TopologicalSpace X2] [LinearOrder A1]
    [LinearOrder A2]
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)
    (T1 : Set X1) (T2 : Set X2) (F1 F2 : ObsSpace),
    -- both factors of positive degree
    (∀ (p q : ℕ) (c1 : PairChain R Y1 A1 X1 T1 (p + 1)) (l1 : Line R F1)
      (c2 : PairChain R Y2 A2 X2 T2 (q + 1)) (l2 : Line R F2)
      (h : p + 1 + (q + 1) = p + q + 1 + 1) (h1 : p + (q + 1) = p + q + 1)
      (h2 : p + 1 + q = p + q + 1),
      TensorProduct.map (pairDiff R (prodSub T1 T2) (p + q + 1)) LinearMap.id
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 (p + 1) (q + 1) F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) =
        TensorProduct.map (pairCast R h1).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 p (q + 1) F1 F2
              ((pairDiff R T1 p c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2))) +
          (-1 : R) ^ (p + 1) • TensorProduct.map (pairCast R h2).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 (p + 1) q F1 F2
              ((c1 ⊗ₜ l1) ⊗ₜ (pairDiff R T2 q c2 ⊗ₜ l2)))) ∧
    -- first factor of degree zero
    (∀ (q : ℕ) (c1 : PairChain R Y1 A1 X1 T1 0) (l1 : Line R F1)
      (c2 : PairChain R Y2 A2 X2 T2 (q + 1)) (l2 : Line R F2) (h : 0 + (q + 1) = 0 + q + 1),
      TensorProduct.map (pairDiff R (prodSub T1 T2) (0 + q)) LinearMap.id
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 0 (q + 1) F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) =
        prodPre R μ hμ T1 T2 0 q F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (pairDiff R T2 q c2 ⊗ₜ l2))) ∧
    -- second factor of degree zero
    (∀ (p : ℕ) (c1 : PairChain R Y1 A1 X1 T1 (p + 1)) (l1 : Line R F1)
      (c2 : PairChain R Y2 A2 X2 T2 0) (l2 : Line R F2) (h : p + 1 + 0 = p + 0 + 1),
      TensorProduct.map (pairDiff R (prodSub T1 T2) (p + 0)) LinearMap.id
          (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id
            (prodPre R μ hμ T1 T2 (p + 1) 0 F1 F2 ((c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) =
        prodPre R μ hμ T1 T2 p 0 F1 F2 ((pairDiff R T1 p c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))) := by
  constructor
  · intro R _ I1 I2 K Y1 Y2 Z A1 A2 X1 X2 X1' X2' _ _ _ _ _ _ μ hμ T1 T2 T1' T2' F1 F2 F1' F2'
      f1 h1 f2 h2 h ρ1 ρ2 p q
    refine TensorProduct.ext_fourfold' fun c1 l1 c2 l2 => ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, prodPre_tmul]
    rw [extPair_push R μ hμ T1 T2 T1' T2' f1 h1 f2 h2 h p q c1 c2,
      lineCast_lineMul R F1 F2 F1' F2' ρ1 ρ2 l1 l2]
  · intro hF hP hW R _ I1 I2 K Y1 Y2 Z A1 A2 X1 X2 _ _ _ _ μ hμ T1 T2 F1 F2
    refine ⟨?_, ?_, ?_⟩
    · intro p q c1 l1 c2 l2 h h1 h2
      simp only [prodPre_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        LinearEquiv.coe_coe]
      rw [pairDiff_extPair R μ hμ hF hP hW T1 T2 p q c1 c2 h h1 h2, TensorProduct.add_tmul,
        TensorProduct.smul_tmul']
    · intro q c1 l1 c2 l2 h
      simp only [prodPre_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        LinearEquiv.coe_coe]
      rw [pairDiff_extPair_zero_left R μ hμ hF hP hW T1 T2 q c1 c2 h]
    · intro p c1 l1 c2 l2 h
      simp only [prodPre_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
        LinearEquiv.coe_coe]
      rw [pairDiff_extPair_zero_right R μ hμ hF hP hW T1 T2 p c1 c2 h]

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ExternalProduct

end
