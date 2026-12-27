import ImplicitAtlas.Specs.Full.EQ.StepExistenceSpec
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.Basic

/-! # Gluing component maps into a map out of a tensor product of regraded chain complexes

Everything here is stated for arbitrary chain complexes `K1`, `K2`, `K3` and an arbitrary family of
component maps, so that elaboration never looks inside the complexes of the product step. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed

/-! ## Maps out of a tensor product of complexes -/

section Desc

variable {R : Type} [CommRing R] {A B C : HA.ComplexOf R}

/-- A family of maps on the bidegree components satisfying the Koszul Leibniz rule is a map of
complexes out of the tensor product. -/
def tensorDesc (β : ∀ i j n : ℤ, i + j = n → TensorProduct R ↥(A.X i) ↥(B.X j) →ₗ[R] ↥(C.X n))
    (hβ : ∀ (i j n : ℤ) (h : i + j = n) (a : ↥(A.X i)) (b : ↥(B.X j)),
      (C.d n (n + 1)).hom (β i j n h (a ⊗ₜ[R] b)) =
        β (i + 1) j (n + 1) (by omega) ((A.d i (i + 1)).hom a ⊗ₜ[R] b) +
          HA.shiftSign R i • β i (j + 1) (n + 1) (by omega) (a ⊗ₜ[R] (B.d j (j + 1)).hom b)) :
    HA.tensorCx A B ⟶ C where
  f n := ModuleCat.ofHom (DirectSum.toModule R (HA.TensorIdx n) (C.X n)
    fun ij => β ij.1.1 ij.1.2 n ij.2)
  comm' n m hnm := by
    rw [ComplexShape.up_Rel] at hnm
    subst hnm
    rw [HA.tensorCx_d]
    apply ModuleCat.hom_ext
    refine DirectSum.linearMap_ext R fun ij => TensorProduct.ext' fun a b => ?_
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    change (C.d n (n + 1)).hom (DirectSum.toModule R (HA.TensorIdx n) (C.X n)
        (fun ij => β ij.1.1 ij.1.2 n ij.2) (HA.tensorIn A B n i j hij (a ⊗ₜ[R] b))) =
      DirectSum.toModule R (HA.TensorIdx (n + 1)) (C.X (n + 1))
        (fun ij => β ij.1.1 ij.1.2 (n + 1) ij.2)
        (HA.tensorD A B n (HA.tensorIn A B n i j hij (a ⊗ₜ[R] b)))
    rw [HA.tensorD_in, map_add, map_smul]
    unfold HA.tensorIn
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
    exact hβ i j n hij a b

theorem tensorDesc_in (β : ∀ i j n : ℤ, i + j = n →
      TensorProduct R ↥(A.X i) ↥(B.X j) →ₗ[R] ↥(C.X n)) (hβ) (n i j : ℤ) (h : i + j = n)
    (z : TensorProduct R ↥(A.X i) ↥(B.X j)) :
    ((tensorDesc β hβ).f n).hom (HA.tensorIn A B n i j h z) = β i j n h z := by
  change DirectSum.toModule R (HA.TensorIdx n) (C.X n) (fun ij => β ij.1.1 ij.1.2 n ij.2)
    (HA.tensorIn A B n i j h z) = _
  unfold HA.tensorIn
  rw [DirectSum.toModule_lof]

end Desc

/-! ## Differentials of a regraded chain complex -/

section Differential

variable {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (col : ℤ)

theorem regrade_d_inv (p : ℕ) {i j : ℤ}
    (a : (ImplicitAtlas.chainIndex col).f (p + 1) = i)
    (b : (ImplicitAtlas.chainIndex col).f p = j) (x : K.X (p + 1)) :
    (((HA.regradeFunctor R col).obj K).d i j).hom
        ((K.extendXIso (ImplicitAtlas.chainIndex col) a).inv.hom x) =
      (K.extendXIso (ImplicitAtlas.chainIndex col) b).inv.hom ((K.d (p + 1) p).hom x) := by
  change ((K.extend (ImplicitAtlas.chainIndex col)).d i j).hom _ = _
  rw [K.extend_d_eq (ImplicitAtlas.chainIndex col) a b]
  exact congrArg (fun v => (K.extendXIso (ImplicitAtlas.chainIndex col) b).inv.hom
      ((K.d (p + 1) p).hom v))
    ((K.extendXIso (ImplicitAtlas.chainIndex col) a).toLinearEquiv.apply_symm_apply x)

theorem regrade_d_eq_zero {i j : ℤ} (h : col < j) (z : ((HA.regradeFunctor R col).obj K).X i) :
    (((HA.regradeFunctor R col).obj K).d i j).hom z = 0 := by
  have hz := HA.regrade_isZero_of_lt R col j K h
  rw [hz.eq_of_tgt (((HA.regradeFunctor R col).obj K).d i j) 0]
  rfl

theorem regrade_eq_zero {i : ℤ} (h : col < i) (z : ((HA.regradeFunctor R col).obj K).X i) :
    z = 0 := by
  simpa using congrArg (fun f => ModuleCat.Hom.hom f z)
    ((HA.regrade_isZero_of_lt R col i K h).eq_of_src (𝟙 _) 0)

end Differential

/-! ## Gluing the components -/

section Glue

variable {R : Type} [CommRing R] (K1 K2 K3 : ChainComplex (ModuleCat.{0} R) ℕ)
  (col1 col2 col3 : ℤ) (e : ℕ)

/-- The component in cochain degrees `(i, j)` of a family given in chain degrees. -/
def regradeBi (hcol : col3 = col1 + col2 + (e : ℤ))
    (f : ∀ p q m : ℕ, p + q + e = m → K1.X p ⊗[R] K2.X q →ₗ[R] K3.X m)
    (i j n : ℤ) (h : i + j = n) :
    ((HA.regradeFunctor R col1).obj K1).X i ⊗[R] ((HA.regradeFunctor R col2).obj K2).X j →ₗ[R]
      ((HA.regradeFunctor R col3).obj K3).X n :=
  if c : i ≤ col1 ∧ j ≤ col2 then
    (K3.extendXIso (ImplicitAtlas.chainIndex col3)
        (i := (col1 - i).toNat + (col2 - j).toNat + e) (i' := n)
        (show col3 - ((((col1 - i).toNat + (col2 - j).toNat + e : ℕ)) : ℤ) = n by
          push_cast; omega)).inv.hom ∘ₗ
      f (col1 - i).toNat (col2 - j).toNat _ rfl ∘ₗ
      TensorProduct.map
        (K1.extendXIso (ImplicitAtlas.chainIndex col1) (i := (col1 - i).toNat) (i' := i)
          (show col1 - (((col1 - i).toNat : ℕ) : ℤ) = i by omega)).hom.hom
        (K2.extendXIso (ImplicitAtlas.chainIndex col2) (i := (col2 - j).toNat) (i' := j)
          (show col2 - (((col2 - j).toNat : ℕ) : ℤ) = j by omega)).hom.hom
  else 0

variable (hcol : col3 = col1 + col2 + (e : ℤ))
  (f : ∀ p q m : ℕ, p + q + e = m → K1.X p ⊗[R] K2.X q →ₗ[R] K3.X m)

theorem regradeBi_at (n1 n2 m : ℕ) (hm : n1 + n2 + e = m) (i j n : ℤ) (h : i + j = n)
    (a1 : (ImplicitAtlas.chainIndex col1).f n1 = i)
    (a2 : (ImplicitAtlas.chainIndex col2).f n2 = j)
    (a3 : (ImplicitAtlas.chainIndex col3).f m = n)
    (z : ((HA.regradeFunctor R col1).obj K1).X i ⊗[R] ((HA.regradeFunctor R col2).obj K2).X j) :
    regradeBi K1 K2 K3 col1 col2 col3 e hcol f i j n h z =
      (K3.extendXIso (ImplicitAtlas.chainIndex col3) a3).inv.hom (f n1 n2 m hm (TensorProduct.map
        (K1.extendXIso (ImplicitAtlas.chainIndex col1) a1).hom.hom
        (K2.extendXIso (ImplicitAtlas.chainIndex col2) a2).hom.hom z)) := by
  have a1' : col1 - (n1 : ℤ) = i := a1
  have a2' : col2 - (n2 : ℤ) = j := a2
  have c : i ≤ col1 ∧ j ≤ col2 := by omega
  have e1 : (col1 - i).toNat = n1 := by omega
  have e2 : (col2 - j).toNat = n2 := by omega
  have key : ∀ (k1 k2 k : ℕ) (_ : k1 = n1) (_ : k2 = n2) (hk : k1 + k2 + e = k)
      (_ : k = m) (b1 : (ImplicitAtlas.chainIndex col1).f k1 = i)
      (b2 : (ImplicitAtlas.chainIndex col2).f k2 = j)
      (b3 : (ImplicitAtlas.chainIndex col3).f k = n),
      (K3.extendXIso (ImplicitAtlas.chainIndex col3) b3).inv.hom (f k1 k2 k hk (TensorProduct.map
          (K1.extendXIso (ImplicitAtlas.chainIndex col1) b1).hom.hom
          (K2.extendXIso (ImplicitAtlas.chainIndex col2) b2).hom.hom z)) =
        (K3.extendXIso (ImplicitAtlas.chainIndex col3) a3).inv.hom (f n1 n2 m hm (TensorProduct.map
          (K1.extendXIso (ImplicitAtlas.chainIndex col1) a1).hom.hom
          (K2.extendXIso (ImplicitAtlas.chainIndex col2) a2).hom.hom z)) := by
    intro k1 k2 k u1 u2 hk u3 b1 b2 b3
    subst u1 u2 u3
    rfl
  unfold regradeBi
  rw [dif_pos c]
  exact key _ _ _ e1 e2 rfl (by omega) _ _ _

theorem regradeBi_inv (n1 n2 m : ℕ) (hm : n1 + n2 + e = m) (i j n : ℤ) (h : i + j = n)
    (a1 : (ImplicitAtlas.chainIndex col1).f n1 = i)
    (a2 : (ImplicitAtlas.chainIndex col2).f n2 = j)
    (a3 : (ImplicitAtlas.chainIndex col3).f m = n) (x : K1.X n1) (y : K2.X n2) :
    regradeBi K1 K2 K3 col1 col2 col3 e hcol f i j n h
        ((K1.extendXIso (ImplicitAtlas.chainIndex col1) a1).inv.hom x ⊗ₜ[R]
          (K2.extendXIso (ImplicitAtlas.chainIndex col2) a2).inv.hom y) =
      (K3.extendXIso (ImplicitAtlas.chainIndex col3) a3).inv.hom (f n1 n2 m hm (x ⊗ₜ[R] y)) := by
  rw [regradeBi_at K1 K2 K3 col1 col2 col3 e hcol f n1 n2 m hm i j n h a1 a2 a3,
    TensorProduct.map_tmul]
  exact congrArg₂ (fun u v => (K3.extendXIso (ImplicitAtlas.chainIndex col3) a3).inv.hom
      (f n1 n2 m hm (u ⊗ₜ[R] v)))
    ((K1.extendXIso (ImplicitAtlas.chainIndex col1) a1).toLinearEquiv.apply_symm_apply x)
    ((K2.extendXIso (ImplicitAtlas.chainIndex col2) a2).toLinearEquiv.apply_symm_apply y)

/-- The value of a component does not depend on the name given to the target degree. -/
theorem extend_inv_congr (n1 n2 : ℕ) {k k' : ℕ} (hk : n1 + n2 + e = k) (hk' : n1 + n2 + e = k')
    {n : ℤ} (c : (ImplicitAtlas.chainIndex col3).f k = n)
    (c' : (ImplicitAtlas.chainIndex col3).f k' = n) (z : K1.X n1 ⊗[R] K2.X n2) :
    (K3.extendXIso (ImplicitAtlas.chainIndex col3) c).inv.hom (f n1 n2 k hk z) =
      (K3.extendXIso (ImplicitAtlas.chainIndex col3) c').inv.hom (f n1 n2 k' hk' z) := by
  subst hk
  subst hk'
  rfl

theorem regradeBi_leibniz
    (hpp : ∀ (p q m : ℕ) (hm : p + 1 + (q + 1) + e = m + 1) (h1 : p + (q + 1) + e = m)
      (h2 : p + 1 + q + e = m) (x : K1.X (p + 1)) (y : K2.X (q + 1)),
      (K3.d (m + 1) m).hom (f (p + 1) (q + 1) (m + 1) hm (x ⊗ₜ[R] y)) =
        f p (q + 1) m h1 ((K1.d (p + 1) p).hom x ⊗ₜ[R] y) +
          HA.shiftSign R (col1 - ((p + 1 : ℕ) : ℤ)) •
            f (p + 1) q m h2 (x ⊗ₜ[R] (K2.d (q + 1) q).hom y))
    (hzp : ∀ (q m : ℕ) (hm : 0 + (q + 1) + e = m + 1) (h2 : 0 + q + e = m)
      (x : K1.X 0) (y : K2.X (q + 1)),
      (K3.d (m + 1) m).hom (f 0 (q + 1) (m + 1) hm (x ⊗ₜ[R] y)) =
        HA.shiftSign R (col1 - ((0 : ℕ) : ℤ)) • f 0 q m h2 (x ⊗ₜ[R] (K2.d (q + 1) q).hom y))
    (hpz : ∀ (p m : ℕ) (hm : p + 1 + 0 + e = m + 1) (h1 : p + 0 + e = m)
      (x : K1.X (p + 1)) (y : K2.X 0),
      (K3.d (m + 1) m).hom (f (p + 1) 0 (m + 1) hm (x ⊗ₜ[R] y)) =
        f p 0 m h1 ((K1.d (p + 1) p).hom x ⊗ₜ[R] y))
    (h00 : ∀ (m : ℕ) (hm : 0 + 0 + e = m + 1) (x : K1.X 0) (y : K2.X 0),
      (K3.d (m + 1) m).hom (f 0 0 (m + 1) hm (x ⊗ₜ[R] y)) = 0)
    (i j n : ℤ) (h : i + j = n) (a : ((HA.regradeFunctor R col1).obj K1).X i)
    (b : ((HA.regradeFunctor R col2).obj K2).X j) :
    (((HA.regradeFunctor R col3).obj K3).d n (n + 1)).hom
        (regradeBi K1 K2 K3 col1 col2 col3 e hcol f i j n h (a ⊗ₜ[R] b)) =
      regradeBi K1 K2 K3 col1 col2 col3 e hcol f (i + 1) j (n + 1) (by omega)
          ((((HA.regradeFunctor R col1).obj K1).d i (i + 1)).hom a ⊗ₜ[R] b) +
        HA.shiftSign R i • regradeBi K1 K2 K3 col1 col2 col3 e hcol f i (j + 1) (n + 1) (by omega)
          (a ⊗ₜ[R] (((HA.regradeFunctor R col2).obj K2).d j (j + 1)).hom b) := by
  by_cases hi : i ≤ col1
  swap
  · have ha : a = 0 := regrade_eq_zero K1 col1 (by omega) a
    subst ha
    simp only [TensorProduct.zero_tmul, map_zero, smul_zero, add_zero]
  by_cases hj : j ≤ col2
  swap
  · have hb : b = 0 := regrade_eq_zero K2 col2 (by omega) b
    subst hb
    simp only [TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
  obtain ⟨n1, rfl⟩ : ∃ n1 : ℕ, i = col1 - (n1 : ℤ) := ⟨(col1 - i).toNat, by omega⟩
  obtain ⟨n2, rfl⟩ : ∃ n2 : ℕ, j = col2 - (n2 : ℤ) := ⟨(col2 - j).toNat, by omega⟩
  have a1 : (ImplicitAtlas.chainIndex col1).f n1 = col1 - (n1 : ℤ) := rfl
  have a2 : (ImplicitAtlas.chainIndex col2).f n2 = col2 - (n2 : ℤ) := rfl
  have a3 : (ImplicitAtlas.chainIndex col3).f (n1 + n2 + e) = n := by
    change col3 - ((n1 + n2 + e : ℕ) : ℤ) = n
    push_cast
    omega
  obtain ⟨x, rfl⟩ : ∃ x, a = (K1.extendXIso (ImplicitAtlas.chainIndex col1) a1).inv.hom x :=
    ⟨_, ((K1.extendXIso (ImplicitAtlas.chainIndex col1) a1).toLinearEquiv.symm_apply_apply
      a).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = (K2.extendXIso (ImplicitAtlas.chainIndex col2) a2).inv.hom y :=
    ⟨_, ((K2.extendXIso (ImplicitAtlas.chainIndex col2) a2).toLinearEquiv.symm_apply_apply
      b).symm⟩
  rw [regradeBi_inv K1 K2 K3 col1 col2 col3 e hcol f n1 n2 _ rfl _ _ _ h a1 a2 a3]
  rcases n1 with _ | p <;> rcases n2 with _ | q
  · rw [regrade_d_eq_zero K1 col1 (by omega), regrade_d_eq_zero K2 col2 (by omega)]
    simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
    obtain hdeg | ⟨m, hm⟩ : 0 + 0 + e = 0 ∨ ∃ m, 0 + 0 + e = m + 1 := by
      rcases h' : 0 + 0 + e with _ | m
      · exact Or.inl rfl
      · exact Or.inr ⟨m, rfl⟩
    · have hn : n = col3 := by
        have a3' : col3 - ((0 + 0 + e : ℕ) : ℤ) = n := a3
        omega
      exact regrade_d_eq_zero K3 col3 (by omega) _
    · have b1 : (ImplicitAtlas.chainIndex col3).f (m + 1) = n := by rw [← hm]; exact a3
      have c0 : (ImplicitAtlas.chainIndex col3).f m = n + 1 := by
        change col3 - (m : ℤ) = n + 1
        have b1' : col3 - ((m + 1 : ℕ) : ℤ) = n := b1
        omega
      rw [extend_inv_congr K1 K2 K3 col3 e f 0 0 rfl hm a3 b1,
        regrade_d_inv K3 col3 m b1 c0, h00 m hm, map_zero]
  · -- only the second factor has positive degree
    rw [regrade_d_eq_zero K1 col1 (by omega)]
    simp only [TensorProduct.zero_tmul, map_zero, zero_add]
    obtain ⟨m, hm⟩ : ∃ m, 0 + (q + 1) + e = m + 1 := ⟨0 + q + e, by omega⟩
    have h2 : 0 + q + e = m := by omega
    have b1 : (ImplicitAtlas.chainIndex col3).f (m + 1) = n := by rw [← hm]; exact a3
    have c0 : (ImplicitAtlas.chainIndex col3).f m = n + 1 := by
      change col3 - (m : ℤ) = n + 1
      have b1' : col3 - ((m + 1 : ℕ) : ℤ) = n := b1
      omega
    have b0 : (ImplicitAtlas.chainIndex col2).f q = col2 - ((q + 1 : ℕ) : ℤ) + 1 := by
      change col2 - (q : ℤ) = _
      omega
    rw [extend_inv_congr K1 K2 K3 col3 e f 0 (q + 1) rfl hm a3 b1,
      regrade_d_inv K3 col3 m b1 c0, hzp q m hm h2, map_smul,
      regrade_d_inv K2 col2 q a2 b0,
      regradeBi_inv K1 K2 K3 col1 col2 col3 e hcol f 0 q m h2 _ _ _ (by omega) a1 b0 c0]
  · -- only the first factor has positive degree
    rw [regrade_d_eq_zero K2 col2 (by omega)]
    simp only [TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
    obtain ⟨m, hm⟩ : ∃ m, p + 1 + 0 + e = m + 1 := ⟨p + 0 + e, by omega⟩
    have h1 : p + 0 + e = m := by omega
    have b1 : (ImplicitAtlas.chainIndex col3).f (m + 1) = n := by rw [← hm]; exact a3
    have c0 : (ImplicitAtlas.chainIndex col3).f m = n + 1 := by
      change col3 - (m : ℤ) = n + 1
      have b1' : col3 - ((m + 1 : ℕ) : ℤ) = n := b1
      omega
    have b0 : (ImplicitAtlas.chainIndex col1).f p = col1 - ((p + 1 : ℕ) : ℤ) + 1 := by
      change col1 - (p : ℤ) = _
      omega
    rw [extend_inv_congr K1 K2 K3 col3 e f (p + 1) 0 rfl hm a3 b1,
      regrade_d_inv K3 col3 m b1 c0, hpz p m hm h1,
      regrade_d_inv K1 col1 p a1 b0,
      regradeBi_inv K1 K2 K3 col1 col2 col3 e hcol f p 0 m h1 _ _ _ (by omega) b0 a2 c0]
  · -- both factors have positive degree
    obtain ⟨m, hm⟩ : ∃ m, p + 1 + (q + 1) + e = m + 1 := ⟨p + q + 1 + e, by omega⟩
    have h1 : p + (q + 1) + e = m := by omega
    have h2 : p + 1 + q + e = m := by omega
    have b1 : (ImplicitAtlas.chainIndex col3).f (m + 1) = n := by rw [← hm]; exact a3
    have c0 : (ImplicitAtlas.chainIndex col3).f m = n + 1 := by
      change col3 - (m : ℤ) = n + 1
      have b1' : col3 - ((m + 1 : ℕ) : ℤ) = n := b1
      omega
    have b0 : (ImplicitAtlas.chainIndex col1).f p = col1 - ((p + 1 : ℕ) : ℤ) + 1 := by
      change col1 - (p : ℤ) = _
      omega
    have d0 : (ImplicitAtlas.chainIndex col2).f q = col2 - ((q + 1 : ℕ) : ℤ) + 1 := by
      change col2 - (q : ℤ) = _
      omega
    rw [extend_inv_congr K1 K2 K3 col3 e f (p + 1) (q + 1) rfl hm a3 b1,
      regrade_d_inv K3 col3 m b1 c0, hpp p q m hm h1 h2, map_add, map_smul,
      regrade_d_inv K1 col1 p a1 b0, regrade_d_inv K2 col2 q a2 d0,
      regradeBi_inv K1 K2 K3 col1 col2 col3 e hcol f p (q + 1) m h1 _ _ _ (by omega) b0 a2 c0,
      regradeBi_inv K1 K2 K3 col1 col2 col3 e hcol f (p + 1) q m h2 _ _ _ (by omega) a1 d0 c0]

/-- The glued map, read on the regraded summands, is the given component. -/
theorem regradeBi_pinned
    (hβ : ∀ (i j n : ℤ) (h : i + j = n) (a : ((HA.regradeFunctor R col1).obj K1).X i)
      (b : ((HA.regradeFunctor R col2).obj K2).X j),
      (((HA.regradeFunctor R col3).obj K3).d n (n + 1)).hom
          (regradeBi K1 K2 K3 col1 col2 col3 e hcol f i j n h (a ⊗ₜ[R] b)) =
        regradeBi K1 K2 K3 col1 col2 col3 e hcol f (i + 1) j (n + 1) (by omega)
            ((((HA.regradeFunctor R col1).obj K1).d i (i + 1)).hom a ⊗ₜ[R] b) +
          HA.shiftSign R i •
            regradeBi K1 K2 K3 col1 col2 col3 e hcol f i (j + 1) (n + 1) (by omega)
              (a ⊗ₜ[R] (((HA.regradeFunctor R col2).obj K2).d j (j + 1)).hom b))
    (n1 n2 : ℕ) (x : K1.X n1) (y : K2.X n2) :
    (HA.regradeIso R col3 K3 (n1 + n2 + e)).hom.hom
        (HA.castX _ (show col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) =
            col3 - ((n1 + n2 + e : ℕ) : ℤ) by push_cast; omega)
          (((tensorDesc (regradeBi K1 K2 K3 col1 col2 col3 e hcol f) hβ).f
              (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom
            (HA.tensorIn _ _ _ (col1 - (n1 : ℤ)) (col2 - (n2 : ℤ)) rfl
              ((HA.regradeIso R col1 K1 n1).inv.hom x ⊗ₜ[R]
                (HA.regradeIso R col2 K2 n2).inv.hom y)))) =
      f n1 n2 _ rfl (x ⊗ₜ[R] y) := by
  have a3 : (ImplicitAtlas.chainIndex col3).f (n1 + n2 + e) =
      col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) := by
    change col3 - ((n1 + n2 + e : ℕ) : ℤ) = _
    push_cast
    omega
  have hin : regradeBi K1 K2 K3 col1 col2 col3 e hcol f (col1 - (n1 : ℤ)) (col2 - (n2 : ℤ)) _ rfl
        ((HA.regradeIso R col1 K1 n1).inv.hom x ⊗ₜ[R] (HA.regradeIso R col2 K2 n2).inv.hom y) =
      (K3.extendXIso (ImplicitAtlas.chainIndex col3) a3).inv.hom (f n1 n2 _ rfl (x ⊗ₜ[R] y)) :=
    regradeBi_inv K1 K2 K3 col1 col2 col3 e hcol f n1 n2 _ rfl _ _ _ rfl rfl rfl a3 x y
  rw [tensorDesc_in, hin, cast_extend_inv K3 col3 (n1 + n2 + e) _ a3
    (show (ImplicitAtlas.chainIndex col3).f (n1 + n2 + e) =
      col3 - ((n1 + n2 + e : ℕ) : ℤ) from rfl)]
  exact (HA.regradeIso R col3 K3 (n1 + n2 + e)).toLinearEquiv.apply_symm_apply _

end Glue

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Prod

end
