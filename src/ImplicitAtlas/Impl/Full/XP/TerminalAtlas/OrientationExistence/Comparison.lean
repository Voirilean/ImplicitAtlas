import ImplicitAtlas.Specs.Full.GA.OrientationExistenceParts
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonModel
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonComp

/-!
# The comparison laws of Pardon Def. 4.1.3 hold for every atlas

Pardon, arXiv:1309.2370v6, Definition 4.1.3 (p. 35), Remark 4.2.2, Convention A.0.3 (p. 114),
A.6.2 (p. 126).

`NormalComparisonLaws` consists of the product laws `NormalProductLaws` of VO01PD and the
bijectivity of the extension `normalExtension` by the identity on the common normal factor
`o_{E_{J\I}}`.  Given the actual point-local homology computations (`LocalOrientationLineFacts`,
Pardon Def. 4.1.1–2), every observation line `o_E` is free of rank one.  For a free rank-one
module `Q ≅ R` the tensor product `M ⊗[R] Q` is `M` again (`rankOneTriv`), so tensoring with the
identity is a linear equivalence of homomorphism spaces (`tensorIdEquiv`),
`Hom(M, P) ≃ Hom(M ⊗ Q, P ⊗ Q)`, `f ↦ f ⊗ id`.  The extension is this equivalence composed with
the two decompositions `obsDecomposition : o_{E_J} ≃ o_{E_I} ⊗ o_{E_{J\I}}` and
`chartDecomposition : o_{X_J^reg, z} ≃ o_{X_I^reg, y} ⊗ o_{E_{J\I}}` of the product laws
(`comparisonEquiv`), hence bijective (`extension_bijective_of_rankOne`).

The independence of the local model, the equivariance and the identity law are
`comparisonModelFacts` (Pardon Def. 4.1.3 through the naturality of the signed point cross
product, A.0.3, A.6.2) and the composition law is `comparisonComp` (Remark 4.2.2).  Both hold
for every atlas and every commutative ring, so `AllOrientationNormalFacts` follows from the
rank-one observation lines alone. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.GA.Impl.Comparison

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

section Generic

variable {R : Type} [CommRing R]

/-- Trivialization of a tensor product with a free rank-one module: `M ⊗[R] Q ≃ M` through
`Q ≅ R` and the canonical `M ⊗[R] R ≃ M`. -/
def rankOneTriv {Q M : Type} [AddCommMonoid Q] [Module R Q] [AddCommMonoid M] [Module R M]
    (eQ : R ≃ₗ[R] Q) : M ⊗[R] Q ≃ₗ[R] M :=
  (TensorProduct.congr (LinearEquiv.refl R M) eQ.symm).trans (TensorProduct.rid R M)

theorem rankOneTriv_tmul {Q M : Type} [AddCommMonoid Q] [Module R Q] [AddCommMonoid M] [Module R M]
    (eQ : R ≃ₗ[R] Q) (m : M) (r : R) : rankOneTriv eQ (m ⊗ₜ[R] eQ r) = r • m := by
  simp [rankOneTriv, TensorProduct.rid_tmul]

theorem rankOneTriv_symm_apply {Q M : Type} [AddCommMonoid Q] [Module R Q] [AddCommMonoid M]
    [Module R M] (eQ : R ≃ₗ[R] Q) (m : M) : (rankOneTriv eQ).symm m = m ⊗ₜ[R] eQ 1 := by
  have h : rankOneTriv eQ (m ⊗ₜ[R] eQ 1) = m := by rw [rankOneTriv_tmul, one_smul]
  have h2 := congrArg (rankOneTriv eQ).symm h
  rw [LinearEquiv.symm_apply_apply] at h2
  exact h2.symm

/-- Tensoring with the identity on a free rank-one module is a linear equivalence of the
homomorphism spaces, `f ↦ f ⊗ₜ id`. -/
def tensorIdEquiv {M P Q : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module R P]
    [AddCommMonoid Q] [Module R Q] (eQ : R ≃ₗ[R] Q) :
    (M →ₗ[R] P) ≃ₗ[R] (M ⊗[R] Q →ₗ[R] P ⊗[R] Q) where
  toFun f :=
    (rankOneTriv eQ (M := P)).symm.toLinearMap ∘ₗ f ∘ₗ (rankOneTriv eQ (M := M)).toLinearMap
  invFun g :=
    (rankOneTriv eQ (M := P)).toLinearMap ∘ₗ g ∘ₗ (rankOneTriv eQ (M := M)).symm.toLinearMap
  map_add' f g := by ext x; simp
  map_smul' r f := by ext x; simp
  left_inv g := by ext x; simp
  right_inv f := by ext x; simp

theorem tensorIdEquiv_apply {M P Q : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid P]
    [Module R P] [AddCommMonoid Q] [Module R Q] (eQ : R ≃ₗ[R] Q) (f : M →ₗ[R] P) :
    tensorIdEquiv eQ f = TensorProduct.map f (LinearMap.id : Q →ₗ[R] Q) := by
  refine LinearMap.ext (fun x : M ⊗[R] Q => ?_)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m q =>
    obtain ⟨r, hr⟩ : ∃ r : R, q = eQ r := ⟨eQ.symm q, (eQ.apply_symm_apply q).symm⟩
    subst hr
    have heQ : eQ r = r • eQ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    show (rankOneTriv eQ (M := P)).symm (f ((rankOneTriv eQ (M := M)) (m ⊗ₜ[R] eQ r))) =
      TensorProduct.map f (LinearMap.id : Q →ₗ[R] Q) (m ⊗ₜ[R] eQ r)
    rw [rankOneTriv_tmul, map_smul, map_smul, rankOneTriv_symm_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, heQ, TensorProduct.tmul_smul]

/-- Precomposition with `e₁.symm` and postcomposition with `e₂` on homomorphism spaces. -/
def homCongrEquiv {M M' N N' : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') : (M →ₗ[R] N) ≃ₗ[R] (M' →ₗ[R] N') where
  toFun f := e₂.toLinearMap ∘ₗ f ∘ₗ e₁.symm.toLinearMap
  invFun f := e₂.symm.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap
  map_add' f g := by ext x; simp
  map_smul' r f := by ext x; simp
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem homCongrEquiv_apply {M M' N N' : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') (f : M →ₗ[R] N) (x : M') :
    homCongrEquiv e₁ e₂ f x = e₂ (f (e₁.symm x)) := rfl

/-- The equivalence `Hom(M, P) ≃ Hom(M', P')` obtained from the decompositions
`obsD : M' ≃ M ⊗ Q`, `chD : P' ≃ P ⊗ Q` and a trivialization of the free rank-one `Q`:
it sends `f` to `chD.symm ∘ (f ⊗ id) ∘ obsD`. -/
def comparisonEquiv {M M' P P' Q : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P'] [AddCommMonoid Q]
    [Module R Q] (eQ : R ≃ₗ[R] Q) (obsD : M' ≃ₗ[R] M ⊗[R] Q) (chD : P' ≃ₗ[R] P ⊗[R] Q) :
    (M →ₗ[R] P) ≃ₗ[R] (M' →ₗ[R] P') :=
  (tensorIdEquiv eQ).trans (homCongrEquiv obsD.symm chD.symm)

theorem comparisonEquiv_apply {M M' P P' Q : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P'] [AddCommMonoid Q]
    [Module R Q] (eQ : R ≃ₗ[R] Q) (obsD : M' ≃ₗ[R] M ⊗[R] Q) (chD : P' ≃ₗ[R] P ⊗[R] Q)
    (f : M →ₗ[R] P) (x : M') :
    comparisonEquiv eQ obsD chD f x =
      chD.symm (TensorProduct.map f (LinearMap.id : Q →ₗ[R] Q) (obsD x)) := by
  simp only [comparisonEquiv, LinearEquiv.trans_apply, homCongrEquiv_apply,
    LinearEquiv.symm_symm, tensorIdEquiv_apply]

end Generic

theorem normalExtension_apply (A : Atlas X ι d) (R : Type) [CommRing R] (u : NormalProductLaws A R)
    (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z)
    (f : ObsLine A.lab I R →ₗ[R] chartLine A I y R) (x : ObsLine A.lab J R) :
    normalExtension A R u I J h y z p c f x =
      (chartDecomposition A R u I J h y z p c).symm
        (TensorProduct.map f (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)
          ((obsDecomposition A R u I J h) x)) := rfl

/-- The extension `normalExtension` by the identity on the normal factor `o_{E_{J\I}}` is bijective
as soon as `o_{E_{J\I}}` is free of rank one (Pardon Def. 4.1.3, the maps `ψ_{IJ}`): it is the
linear equivalence `comparisonEquiv` made from the decompositions of the product laws and the
trivialization of the normal line. -/
theorem extension_bijective_of_rankOne (A : Atlas X ι d) (R : Type) [CommRing R]
    (u : NormalProductLaws A R) (hN : ∀ I : Finset ι, Nonempty (R ≃ₗ[R] ObsLine A.lab I R))
    (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z) :
    Function.Bijective (normalExtension A R u I J h y z p c) := by
  classical
  obtain ⟨eN : R ≃ₗ[R] ObsLine A.lab (J \ I) R⟩ := hN (J \ I)
  have hExt : normalExtension A R u I J h y z p c =
      (comparisonEquiv eN (obsDecomposition A R u I J h)
        (chartDecomposition A R u I J h y z p c)).toLinearMap := by
    ext f x
    rw [normalExtension_apply, LinearEquiv.coe_toLinearMap, comparisonEquiv_apply]
  rw [hExt, LinearEquiv.coe_toLinearMap]
  exact (comparisonEquiv eN (obsDecomposition A R u I J h)
    (chartDecomposition A R u I J h y z p c)).bijective

end ImplicitAtlas.Full.GA.Impl.Comparison

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

/-- Every atlas carrying the actual point-local homology computations of Pardon Def. 4.1.1–2 /
A.6.2–5 carries comparison laws of Def. 4.1.3: the product laws with the bijective extension, and
the resulting comparison is independent of the local model, `Γ`-equivariant, composes along
`I ⊆ J ⊆ K` and is the identity along `I ⊆ I`. -/
theorem allOrientationNormalFacts : ImplicitAtlas.Full.GA.AllOrientationNormalFacts := by
  intro ι _ X _ _ _ d A R _ _ _ _ hF
  refine ⟨⟨hF.2.2.2.1,
    ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne A R hF.2.2.2.1 hF.1⟩, ?_⟩
  have hM := comparisonModelFacts ι X d A R
  exact ⟨hM.1, hM.2.1, comparisonComp ι X d A R, hM.2.2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

end
