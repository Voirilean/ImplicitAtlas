/-
VA03ET · 两个双线性映射的张量积及其搬运引理。

纯代数部分：`tensorPair f g (x ⊗ u) (y ⊗ v) = f x y ⊗ g u v`。所有恒等式先在纯张量上
验证，再由张量积的归纳原理推到整个张量积。
-/
import Mathlib

open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA.TwistedShuffle

variable {R : Type*} [CommRing R]
variable {M N P Q W T : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup W] [Module R W] [AddCommGroup T] [Module R T]
variable {M' N' P' Q' W' T' : Type*}
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q']
  [AddCommGroup W'] [Module R W'] [AddCommGroup T'] [Module R T']

/-- The tensor product of two bilinear maps, as a bilinear map of tensor products. -/
def tensorPair (f : M →ₗ[R] N →ₗ[R] P) (g : Q →ₗ[R] W →ₗ[R] T) :
    M ⊗[R] Q →ₗ[R] N ⊗[R] W →ₗ[R] P ⊗[R] T :=
  (TensorProduct.homTensorHomMap R N W P T).comp (TensorProduct.map f g)

theorem tensorPair_tmul (f : M →ₗ[R] N →ₗ[R] P) (g : Q →ₗ[R] W →ₗ[R] T)
    (x : M) (u : Q) (y : N) (v : W) :
    tensorPair f g (x ⊗ₜ[R] u) (y ⊗ₜ[R] v) = f x y ⊗ₜ[R] g u v := by
  simp [tensorPair, TensorProduct.homTensorHomMap_apply]

/-- Maps applied to both inputs and to the output commute with the product. -/
theorem tensorPair_map (f : M →ₗ[R] N →ₗ[R] P) (g : Q →ₗ[R] W →ₗ[R] T)
    (f' : M' →ₗ[R] N' →ₗ[R] P') (g' : Q' →ₗ[R] W' →ₗ[R] T')
    (A : M →ₗ[R] M') (C : Q →ₗ[R] Q') (B : N →ₗ[R] N') (D : W →ₗ[R] W')
    (E : P →ₗ[R] P') (F : T →ₗ[R] T')
    (h₁ : ∀ x y, E (f x y) = f' (A x) (B y)) (h₂ : ∀ u v, F (g u v) = g' (C u) (D v))
    (a : M ⊗[R] Q) (b : N ⊗[R] W) :
    TensorProduct.map E F (tensorPair f g a b) =
      tensorPair f' g' (TensorProduct.map A C a) (TensorProduct.map B D b) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x u =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul y v => simp [tensorPair_tmul, h₁, h₂]
    | add b c hb hc => simp only [map_add, hb, hc]
  | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]

/-- A two-term boundary formula on the first factor passes to the tensor product. -/
theorem tensorPair_leibniz (f : M →ₗ[R] N →ₗ[R] P) (g : Q →ₗ[R] W →ₗ[R] T)
    (f₁ : M' →ₗ[R] N →ₗ[R] P') (f₂ : M →ₗ[R] N' →ₗ[R] W')
    (A : M →ₗ[R] M') (B : N →ₗ[R] N') (E : P →ₗ[R] T') (K : P' →ₗ[R] T') (J : W' →ₗ[R] T')
    (c : R) (h : ∀ x y, E (f x y) = K (f₁ (A x) y) + c • J (f₂ x (B y)))
    (a : M ⊗[R] Q) (b : N ⊗[R] W) :
    TensorProduct.map E LinearMap.id (tensorPair f g a b) =
      TensorProduct.map K LinearMap.id
          (tensorPair f₁ g (TensorProduct.map A LinearMap.id a) b) +
        c • TensorProduct.map J LinearMap.id
          (tensorPair f₂ g a (TensorProduct.map B LinearMap.id b)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul x u =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul y v =>
      simp only [tensorPair_tmul, TensorProduct.map_tmul, LinearMap.id_coe, id_eq, h,
        TensorProduct.add_tmul, TensorProduct.smul_tmul']
    | add b d hb hd =>
      simp only [map_add, hb, hd, smul_add]
      abel
  | add a d ha hd =>
    simp only [map_add, LinearMap.add_apply, ha, hd, smul_add]
    abel

end ImplicitAtlas.Full.VA.TwistedShuffle

end
