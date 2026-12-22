/-
FA04 support: degree shifts of cochain complexes and of homotopy diagrams.

Pardon, arXiv:1309.2370v6, §7.3 writes the augmented complexes with the shifted terms
`C^{• - codim s}`.  The differential of the shifted complex is the one of the original complex
(no sign), which is the convention for which the pushforward maps between strata are chain maps.
The tensor product of two shifted complexes maps to the shift of the tensor product with the
Koszul sign.
-/
import ImplicitAtlas.Specs.Full.GA.NormalComparison
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.VA.StratumTotal (flagShift flagShift_flagD)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

/-! ### Shifted complexes -/

/-- `C^{• - k}`: degree `q` is `C^{q - k}`. -/
def shiftCx (k : ℤ) (C : HA.ComplexOf R) : HA.ComplexOf R where
  X q := C.X (q - k)
  d q r := C.d (q - k) (r - k)
  shape q r h := C.shape _ _ (by
    simp only [ComplexShape.up_Rel] at h ⊢
    omega)
  d_comp_d' _ _ _ _ _ := C.d_comp_d _ _ _

theorem shiftCx_X (k : ℤ) (C : HA.ComplexOf R) (q : ℤ) : (shiftCx k C).X q = C.X (q - k) := rfl

/-- A chain map, shifted. -/
def shiftMap {C D : HA.ComplexOf R} (f : C ⟶ D) (k : ℤ) : shiftCx k C ⟶ shiftCx k D where
  f q := f.f (q - k)
  comm' _ _ _ := f.comm _ _

/-- A family of maps `C^m → D^{m + (a - b)}` commuting with the differentials is a chain map
`C^{• - a} → D^{• - b}`. -/
def shiftHom {C D : HA.ComplexOf R} (a b : ℤ)
    (g : ∀ m m' : ℤ, m' = m + (a - b) → (C.X m →ₗ[R] D.X m'))
    (hg : ∀ (m m' n n' : ℤ) (e : m' = m + (a - b)) (e1 : n' = n + (a - b)), n = m + 1 →
      ∀ x : C.X m, (D.d m' n').hom (g m m' e x) = g n n' e1 ((C.d m n).hom x)) :
    shiftCx a C ⟶ shiftCx b D where
  f q := ModuleCat.ofHom (g (q - a) (q - b) (by omega))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hg (i - a) (i - b) (j - a) (j - b) (by omega) (by omega) (by omega) x

/-- A family of maps `C^m → D^{m + a}` commuting with the differentials is a chain map
`C^{• - a} → D`. -/
def unshiftHom {C D : HA.ComplexOf R} (a : ℤ)
    (g : ∀ m m' : ℤ, m' = m + a → (C.X m →ₗ[R] D.X m'))
    (hg : ∀ (m m' n n' : ℤ) (e : m' = m + a) (e1 : n' = n + a), n = m + 1 →
      ∀ x : C.X m, (D.d m' n').hom (g m m' e x) = g n n' e1 ((C.d m n).hom x)) :
    shiftCx a C ⟶ D where
  f q := ModuleCat.ofHom (g (q - a) q (by omega))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hg (i - a) i (j - a) j (by omega) (by omega) (by omega) x

theorem shiftMap_id (C : HA.ComplexOf R) (k : ℤ) : shiftMap (𝟙 C) k = 𝟙 _ := rfl

theorem shiftMap_comp {C D E : HA.ComplexOf R} (f : C ⟶ D) (g : D ⟶ E) (k : ℤ) :
    shiftMap (f ≫ g) k = shiftMap f k ≫ shiftMap g k := rfl

/-- `C ≅ C^{• - k}` for `k = 0`. -/
def toShift (k : ℤ) (hk : k = 0) (C : HA.ComplexOf R) : C ⟶ shiftCx k C where
  f q := (C.XIsoOfEq (show q = q - k by omega)).hom
  comm' i j _ := by
    change (C.XIsoOfEq _).hom ≫ C.d (i - k) (j - k) = C.d i j ≫ (C.XIsoOfEq _).hom
    rw [HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]

theorem shiftMap_eqToHom {C D : HA.ComplexOf R} (p : C = D) (k : ℤ) :
    shiftMap (eqToHom p) k = eqToHom (congrArg (shiftCx k) p) := by
  cases p
  rfl

/-- `C^{• - c} ≅ (C^{• - b})^{• - a}` for `c = a + b`. -/
def shiftCast (a b c : ℤ) (h : c = a + b) (C : HA.ComplexOf R) :
    shiftCx c C ⟶ shiftCx a (shiftCx b C) where
  f q := (C.XIsoOfEq (show q - c = q - a - b by omega)).hom
  comm' i j _ := by
    change (C.XIsoOfEq _).hom ≫ C.d (i - a - b) (j - a - b) =
      C.d (i - c) (j - c) ≫ (C.XIsoOfEq _).hom
    rw [HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- `(C^{• - b})^{• - a} ≅ C^{• - c}` for `c = a + b`. -/
def unshiftCast (a b c : ℤ) (h : c = a + b) (C : HA.ComplexOf R) :
    shiftCx a (shiftCx b C) ⟶ shiftCx c C where
  f q := (C.XIsoOfEq (show q - a - b = q - c by omega)).hom
  comm' i j _ := by
    change (C.XIsoOfEq _).hom ≫ C.d (i - c) (j - c) =
      C.d (i - a - b) (j - a - b) ≫ (C.XIsoOfEq _).hom
    rw [HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- The diagram of the shifted complexes. -/
def shiftDiagram {S : Type} [PartialOrder S] [Fintype S] (k : ℤ) (G : HA.Diagram R S) :
    HA.Diagram R S where
  obj a b h := shiftCx k (G.obj a b h)
  map h i l r := shiftMap (G.map h i l r) k
  map_id h := by
    ext q : 1
    exact congrArg (fun f => HomologicalComplex.Hom.f f (q - k)) (G.map_id h)
  map_comp h i j l r l' r' := by
    ext q : 1
    exact congrArg (fun f => HomologicalComplex.Hom.f f (q - k)) (G.map_comp h i j l r l' r')

/-- The total complex of the shifted diagram maps to the shift of the total complex. -/
def totalShift {S : Type} [PartialOrder S] [Fintype S] (k : ℤ) (G : HA.Diagram R S) :
    HA.totalDiagram (shiftDiagram k G) ⟶ shiftCx k (HA.totalDiagram G) where
  f q := ModuleCat.ofHom (flagShift (shiftDiagram k G) G (-k)
    (fun a b h m m' e => HA.castX (G.obj a b h) (show m - k = m' by omega)) q (q - k) (by omega))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have key : ∀ (n : ℤ) (hn : n = i - k + 1) (hj : n = j + -k),
        ((HA.totalDiagram G).d (i - k) n).hom
          (flagShift (shiftDiagram k G) G (-k)
            (fun a b h m m' e => HA.castX (G.obj a b h) (show m - k = m' by omega))
            i (i - k) (by omega) x) =
        flagShift (shiftDiagram k G) G (-k)
          (fun a b h m m' e => HA.castX (G.obj a b h) (show m - k = m' by omega))
          j n hj (((HA.totalDiagram (shiftDiagram k G)).d i j).hom x) := by
      intro n hn hj
      subst hn
      subst hij
      rw [HA.totalDiagram_d, HA.totalDiagram_d]
      refine flagShift_flagD (-k) _ (fun a b h m m' m1 m1' e e1 hm y => ?_)
        (fun a b c d h i' l r m m' em y => ?_) i (i - k) (i + 1) (i - k + 1) _ rfl rfl x
      · exact HA.castX_d (G.obj a b h) (show m - k = m' by omega) (show m1 - k = m1' by omega) y
      · have e1 : m - k = m' := by omega
        subst e1
        rfl
    exact key (j - k) (by omega) (by omega)

/-- The shift of the total complex maps back to the total complex of the shifted diagram. -/
def totalUnshift {S : Type} [PartialOrder S] [Fintype S] (k : ℤ) (G : HA.Diagram R S) :
    shiftCx k (HA.totalDiagram G) ⟶ HA.totalDiagram (shiftDiagram k G) where
  f q := ModuleCat.ofHom (flagShift G (shiftDiagram k G) k
    (fun a b h m m' e => HA.castX (G.obj a b h) (show m = m' - k by omega)) (q - k) q (by omega))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    subst hij
    have key : ∀ (n : ℤ) (hn : n = i - k + 1) (hj : i + 1 = n + k),
        ((HA.totalDiagram (shiftDiagram k G)).d i (i + 1)).hom
          (flagShift G (shiftDiagram k G) k
            (fun a b h m m' e => HA.castX (G.obj a b h) (show m = m' - k by omega))
            (i - k) i (by omega) x) =
        flagShift G (shiftDiagram k G) k
          (fun a b h m m' e => HA.castX (G.obj a b h) (show m = m' - k by omega))
          n (i + 1) hj (((HA.totalDiagram G).d (i - k) n).hom x) := by
      intro n hn hj
      subst hn
      rw [HA.totalDiagram_d, HA.totalDiagram_d]
      refine flagShift_flagD k _ (fun a b h m m' m1 m1' e e1 hm y => ?_)
        (fun a b c d h i' l r m m' em y => ?_) (i - k) i (i - k + 1) (i + 1) _ rfl rfl x
      · exact HA.castX_d (G.obj a b h) (show m = m' - k by omega) (show m1 = m1' - k by omega) y
      · have e1 : m = m' - k := by omega
        subst e1
        rfl
    exact key (i + 1 - k) (by omega) (by omega)

/-! ### Tensor products -/

/-- `C^{• - a} ⊗ D^{• - b} → (C ⊗ D)^{• - (a + b)}`, with the Koszul sign `(-1)^{a (j - b)}` on
the summand `C^{i - a} ⊗ D^{j - b}`. -/
def shiftTensorAux (a b : ℤ) (C D : HA.ComplexOf R) (n : ℤ) :
    HA.tensorTerm (shiftCx a C) (shiftCx b D) n →ₗ[R] HA.tensorTerm C D (n - (a + b)) :=
  DirectSum.toModule R (HA.TensorIdx n) (HA.tensorTerm C D (n - (a + b))) fun ij =>
    HA.shiftSign R (a * (ij.1.2 - b)) •
      HA.tensorIn C D (n - (a + b)) (ij.1.1 - a) (ij.1.2 - b) (by have := ij.2; omega)

theorem shiftTensorAux_in (a b : ℤ) (C D : HA.ComplexOf R) (n i j : ℤ) (h : i + j = n)
    (x : C.X (i - a)) (y : D.X (j - b)) :
    shiftTensorAux a b C D n (HA.tensorIn (shiftCx a C) (shiftCx b D) n i j h (x ⊗ₜ[R] y)) =
      HA.shiftSign R (a * (j - b)) •
        HA.tensorIn C D (n - (a + b)) (i - a) (j - b) (by omega) (x ⊗ₜ[R] y) := by
  unfold shiftTensorAux HA.tensorIn
  erw [DirectSum.toModule_lof]
  rfl

theorem tensorD_in' (C D : HA.ComplexOf R) (n i j i' j' : ℤ) (h : i + j = n) (hi : i' = i + 1)
    (hj : j' = j + 1) (x : C.X i) (y : D.X j) :
    HA.tensorD C D n (HA.tensorIn C D n i j h (x ⊗ₜ[R] y)) =
      HA.tensorIn C D (n + 1) i' j (by omega) ((C.d i i').hom x ⊗ₜ[R] y) +
        HA.shiftSign R i • HA.tensorIn C D (n + 1) i j' (by omega) (x ⊗ₜ[R] (D.d j j').hom y) := by
  subst hi hj
  exact HA.tensorD_in C D n i j h x y

theorem shiftTensorAux_d (a b : ℤ) (C D : HA.ComplexOf R) (n m : ℤ) (hm : m = n - (a + b))
    (m' : ℤ) (hm' : m' = m + 1) (hm'' : n + 1 - (a + b) = m')
    (z : HA.tensorTerm (shiftCx a C) (shiftCx b D) n) :
    ((HA.tensorCx C D).d m m').hom
        (HA.castX (HA.tensorCx C D) hm.symm (shiftTensorAux a b C D n z)) =
      HA.castX (HA.tensorCx C D) hm'' (shiftTensorAux a b C D (n + 1)
        (HA.tensorD (shiftCx a C) (shiftCx b D) n z)) := by
  subst hm hm'
  have key : (((HA.tensorCx C D).d (n - (a + b)) (n - (a + b) + 1)).hom).comp
        (shiftTensorAux a b C D n) =
      ((HA.castX (HA.tensorCx C D) hm'').comp (shiftTensorAux a b C D (n + 1))).comp
        (HA.tensorD (shiftCx a C) (shiftCx b D) n) := by
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun x y => ?_
    obtain ⟨⟨i, j⟩, h⟩ := ij
    change ((HA.tensorCx C D).d (n - (a + b)) (n - (a + b) + 1)).hom
        (shiftTensorAux a b C D n
          (HA.tensorIn (shiftCx a C) (shiftCx b D) n i j h (x ⊗ₜ[R] y))) =
      HA.castX (HA.tensorCx C D) hm'' (shiftTensorAux a b C D (n + 1)
        (HA.tensorD (shiftCx a C) (shiftCx b D) n
          (HA.tensorIn (shiftCx a C) (shiftCx b D) n i j h (x ⊗ₜ[R] y))))
    rw [shiftTensorAux_in, map_smul, HA.tensorCx_d, HA.tensorD_in]
    change HA.shiftSign R (a * (j - b)) • HA.tensorD C D (n - (a + b))
        (HA.tensorIn C D (n - (a + b)) (i - a) (j - b) (by omega) (x ⊗ₜ[R] y)) = _
    rw [tensorD_in' C D (n - (a + b)) (i - a) (j - b) (i + 1 - a) (j + 1 - b) (by omega)
      (by omega) (by omega)]
    change _ = HA.castX (HA.tensorCx C D) hm'' (shiftTensorAux a b C D (n + 1)
      (HA.tensorIn (shiftCx a C) (shiftCx b D) (n + 1) (i + 1) j (by omega)
          ((C.d (i - a) (i + 1 - a)).hom x ⊗ₜ[R] y) +
        HA.shiftSign R i • HA.tensorIn (shiftCx a C) (shiftCx b D) (n + 1) i (j + 1) (by omega)
          (x ⊗ₜ[R] (D.d (j - b) (j + 1 - b)).hom y)))
    rw [map_add, map_smul, shiftTensorAux_in, shiftTensorAux_in]
    have cast_in : ∀ (p : ℤ) (e : n + 1 - (a + b) = p) (u v : ℤ) (huv : u + v = n + 1 - (a + b))
        (z : C.X u ⊗[R] D.X v),
        HA.castX (HA.tensorCx C D) e (HA.tensorIn C D (n + 1 - (a + b)) u v huv z) =
          HA.tensorIn C D p u v (huv.trans e) z := by
      intro p e u v huv z
      subst e
      rfl
    rw [map_add, map_smul, map_smul, map_smul, cast_in, cast_in, smul_add, smul_smul, smul_smul]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· • ·) ?_ rfl)
    rw [GA.shiftSign_mul, GA.shiftSign_mul]
    have sq : HA.shiftSign R a * HA.shiftSign R a = 1 := by
      unfold HA.shiftSign
      split_ifs <;> simp
    have two : ∀ u v : ℤ, v = u + (a + a) → HA.shiftSign R u = HA.shiftSign R v := by
      intro u v e
      rw [e, ← GA.shiftSign_mul (R := R) u (a + a), ← GA.shiftSign_mul (R := R) a a, sq,
        mul_one]
    exact two _ _ (by ring)
  exact LinearMap.congr_fun key z

/-- The chain map `C^{• - a} ⊗ D^{• - b} → (C ⊗ D)^{• - (a + b)}`. -/
def shiftTensor (a b : ℤ) (C D : HA.ComplexOf R) :
    HA.tensorCx (shiftCx a C) (shiftCx b D) ⟶ shiftCx (a + b) (HA.tensorCx C D) where
  f n := ModuleCat.ofHom (shiftTensorAux a b C D n)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have h := shiftTensorAux_d a b C D i (i - (a + b)) rfl (i + 1 - (a + b)) (by omega) rfl z
    rw [HA.tensorCx_d (shiftCx a C) (shiftCx b D)]
    exact h

/-- `x ↦ x ⊗ z` for a cycle `z` of degree zero. -/
def tensorCycle (C V : HA.ComplexOf R) (z : V.X 0) (hz : (V.d 0 1).hom z = 0) :
    C ⟶ HA.tensorCx C V where
  f n := ModuleCat.ofHom ((HA.tensorIn C V n n 0 (add_zero n)).comp
    ((TensorProduct.mk R (C.X n) (V.X 0)).flip z))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [HA.tensorCx_d]
    change HA.tensorD C V i (HA.tensorIn C V i i 0 (add_zero i) (x ⊗ₜ[R] z)) =
      HA.tensorIn C V (i + 1) (i + 1) 0 (add_zero _) ((C.d i (i + 1)).hom x ⊗ₜ[R] z)
    rw [tensorD_in' C V i i 0 (i + 1) 1 (add_zero i) rfl rfl, hz, TensorProduct.tmul_zero, map_zero,
      smul_zero, add_zero]

end ImplicitAtlas.Full.FA.AugmentedFlow
end
