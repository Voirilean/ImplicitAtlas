import ImplicitAtlas.Specs.Full.GA.OrientationProducts
import ImplicitAtlas.Specs.Full.GA.OrientationEquivariance

/-! # Pardon 4.1.3, A.0.3, A.6.2 · The comparison eliminating the common normal factor

Pardon, arXiv:1309.2370v6, Definition 4.1.3 (p. 35), Convention A.0.3 (p. 114), A.6.2 (p. 126).

For `I ⊆ J`, a regular footprint `y ∈ X_I^reg` over `z ∈ X_J^reg` and a local model
`c : NormalModel A I J y z`, both orientation lines split with the *same* normal factor
`o_{E_{J\I}}` on the right (VO01PD): `o_{E_J} ≅ o_{E_I} ⊗ o_{E_{J\I}}` (`obsDecomposition`) and
`o_{X_J^reg, z} ≅ o_{X_I^reg, y} ⊗ o_{E_{J\I}}` (`chartDecomposition`).  A homomorphism
`f : o_{E_I} → o_{X_I^reg, y}` is extended to `o_{E_J} → o_{X_J^reg, z}` by tensoring with the
identity on the normal factor (`normalExtension`).  This is the "compatibility with the maps
`ψ_{IJ}`" of Definition 4.1.3: the identifications `ψ*_{∅I} o_X ≅ o_{X_I^reg} ⊗ o_{E_I}^∨ =
Hom(o_{E_I}, o_{X_I^reg})` at `I` and at `J` differ by exactly this extension.

Order of factors and Koszul signs (A.0.3).  Throughout, the homomorphism is on the left and the
normal factor `N = o_{E_{J\I}}` on the right.  Under the super tensor product of A.0.3,
`(f ⊗ g)(a ⊗ b) = (-1)^{|g||a|} f(a) ⊗ g(b)`, the identity on `N` is even, so the graded tensor
product `f ⊗ id_N` is the plain `TensorProduct.map f id`: no sign appears
(`superTensorMap_zero_hom`).  Written with `N` on the left instead, the graded tensor product
`id_N ⊗ f` carries the Koszul sign `(-1)^{|f|·|N|}` where `|f| = |o_reg| + |o_{E_I}| = d ∈ ℤ/2`
(`homParity_eq`, `normalExchangeSign`), and the two graded symmetries moving the factor carry
`(-1)^{|o_{E_I}||N|}` and `(-1)^{|N||o_reg|}`; their product is `(-1)^{2|o_reg||N|} = 1`
(`exchangeSigns_cancel`, `NormalComparisonKoszul`).  The left-normal extension therefore equals
the right-normal one; no sign may be added or dropped.

The bijectivity of the extension (the normal line is free of rank one), its independence of the
model, its equivariance, and the composition and identity laws are *statements*, to be proved;
nothing is postulated, and no comparison isomorphism, identification `e` or descent datum is
required by `NormalComparisonLaws`. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace ImplicitAtlas.Full.GA
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-! ### The signs of A.0.3 on lines of pure parity -/

section Signs
variable (R : Type) [CommRing R]

/-- The parity of an integer is odd exactly when the integer is odd. -/
theorem parityOf_eq_one_iff (a : ℤ) : HA.parityOf a = 1 ↔ a % 2 = 1 := by
  have h : HA.parityOf a = 1 ↔ ((a : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simp [HA.parityOf]
  rw [h, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
  omega

/-- The parity of an integer is even exactly when the integer is even. -/
theorem parityOf_eq_zero_iff (a : ℤ) : HA.parityOf a = 0 ↔ a % 2 = 0 := by
  simp only [HA.parityOf, ZMod.intCast_zmod_eq_zero_iff_dvd]
  omega

/-- Parity is multiplicative. -/
theorem parityOf_mul (k l : ℤ) : HA.parityOf (k * l) = HA.parityOf k * HA.parityOf l := by
  simp [HA.parityOf]

/-- Parity is additive. -/
theorem parityOf_add (k l : ℤ) : HA.parityOf (k + l) = HA.parityOf k + HA.parityOf l := by
  simp [HA.parityOf]

/-- An even integer has parity `0`. -/
theorem parityOf_of_even (k : ℤ) (hk : k % 2 = 0) : HA.parityOf k = 0 := (parityOf_eq_zero_iff k).mpr hk

/-- An odd integer has parity `1`. -/
theorem parityOf_of_odd (k : ℤ) (hk : k % 2 = 1) : HA.parityOf k = 1 := (parityOf_eq_one_iff k).mpr hk

/-- An odd integer has nonzero parity. -/
theorem parityOf_ne_zero (k : ℤ) (hk : k % 2 = 1) : HA.parityOf k ≠ 0 := fun h => by
  have := (parityOf_eq_zero_iff k).mp h; omega

/-- An even integer has parity different from `1`. -/
theorem parityOf_ne_one (k : ℤ) (hk : k % 2 = 0) : HA.parityOf k ≠ 1 := fun h => by
  have := (parityOf_eq_one_iff k).mp h; omega

/-- `exchangeSign R a b = (-1)^{a·b}` on `ℤ/2` agrees with the shift sign `shiftSign R (a·b)` on
integers: the Koszul sign is `(-1)^{d · dim E_{J\I}}`. -/
theorem exchangeSign_eq_shiftSign (a b : ℤ) :
    HA.exchangeSign R (HA.parityOf a) (HA.parityOf b) = HA.shiftSign R (a * b) := by
  unfold HA.exchangeSign HA.shiftSign
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb
  · rw [if_neg (fun h => parityOf_ne_one a ha h.1),
      if_pos (by rw [parityOf_mul, parityOf_of_even a ha, zero_mul])]
  · rw [if_neg (fun h => parityOf_ne_one a ha h.1),
      if_pos (by rw [parityOf_mul, parityOf_of_even a ha, zero_mul])]
  · rw [if_neg (fun h => parityOf_ne_one b hb h.2),
      if_pos (by rw [parityOf_mul, parityOf_of_even b hb, mul_zero])]
  · rw [if_pos ⟨parityOf_of_odd a ha, parityOf_of_odd b hb⟩,
      if_neg (by rw [parityOf_mul, parityOf_of_odd a ha, parityOf_of_odd b hb, one_mul]; exact one_ne_zero)]

/-- The shift sign of a sum is the product of the shift signs. -/
theorem shiftSign_mul (s t : ℤ) : HA.shiftSign R s * HA.shiftSign R t = HA.shiftSign R (s + t) := by
  unfold HA.shiftSign
  rcases (show s % 2 = 0 ∨ s % 2 = 1 by omega) with hs | hs <;>
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht
  · rw [if_pos (parityOf_of_even s hs), if_pos (parityOf_of_even t ht),
      if_pos (parityOf_of_even (s + t) (by omega))]; ring
  · rw [if_pos (parityOf_of_even s hs), if_neg (parityOf_ne_zero t ht),
      if_neg (parityOf_ne_zero (s + t) (by omega))]; ring
  · rw [if_neg (parityOf_ne_zero s hs), if_pos (parityOf_of_even t ht),
      if_neg (parityOf_ne_zero (s + t) (by omega))]; ring
  · rw [if_neg (parityOf_ne_zero s hs), if_neg (parityOf_ne_zero t ht),
      if_pos (parityOf_of_even (s + t) (by omega))]; ring

/-- The three Koszul signs of `NormalComparisonKoszul` cancel: the sign `(-1)^{|o_{E_I}||N|}` of
the graded symmetry moving `N` to the left of `o_{E_I}`, the sign
`(-1)^{(|o_reg| + |o_{E_I}|)|N|}` of `id_N ⊗ f`, and the sign `(-1)^{|N||o_reg|}` of the graded
symmetry moving `N` back to the right of `o_reg` multiply to `(-1)^{2|o_reg||N|} = 1`. -/
theorem exchangeSigns_cancel (a b c : ℤ) :
    HA.exchangeSign R (HA.parityOf a) (HA.parityOf b) *
      (HA.exchangeSign R (HA.parityOf (c + a)) (HA.parityOf b) *
        HA.exchangeSign R (HA.parityOf b) (HA.parityOf c)) = 1 := by
  rw [exchangeSign_eq_shiftSign, exchangeSign_eq_shiftSign, exchangeSign_eq_shiftSign,
    shiftSign_mul, shiftSign_mul]
  unfold HA.shiftSign
  rw [if_pos (by
    simp only [parityOf_add, parityOf_mul]
    have h2 : (2 : ZMod 2) = 0 := by decide
    ring_nf
    rw [h2]
    simp)]

/-- The graded tensor product of A.0.3 with an *even* map `g` (`εg = 0`, in particular the
identity on the normal factor placed on the right) is the plain tensor product of the maps:
no sign. -/
theorem superTensorMap_zero_hom (εa : ZMod 2) {A B C D : ModuleCat.{0} R} (f : A ⟶ B) (g : C ⟶ D) :
    (HA.superTensorMap (R := R) 0 εa f g).hom = TensorProduct.map f.hom g.hom := by
  unfold HA.superTensorMap HA.exchangeSign
  rw [if_neg (fun hc => absurd hc.1 (by decide)), one_smul]
  rfl

/-- The graded symmetry of A.0.3 on lines of pure parity is the plain symmetry
`a ⊗ b ↦ b ⊗ a` up to the sign `(-1)^{|a||b|}`. -/
theorem superFlip_hom {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (εa εb : ZMod 2) :
    (HA.superFlip (ModuleCat.of R M) (ModuleCat.of R N) εa εb).hom =
      HA.exchangeSign R εa εb • (TensorProduct.comm R M N).toLinearMap := rfl

end Signs

/-! ### The extension by the identity on the common normal factor -/

section Extension
variable (A : Atlas X ι d) (R : Type) [CommRing R]

/-- **Extension by the identity on the common normal factor** (Def 4.1.3, compatibility with the
maps `ψ_{IJ}`): for `I ⊆ J`, a footprint `y` over `z` and a local model `c`, a homomorphism
`f : o_{E_I} → o_{X_I^reg, y}` becomes a homomorphism `o_{E_J} → o_{X_J^reg, z}` through
`o_{E_J} ≅ o_{E_I} ⊗ o_{E_{J\I}}` (`obsDecomposition`), `f ⊗ id_{o_{E_{J\I}}}` and
`o_{X_J^reg, z} ≅ o_{X_I^reg, y} ⊗ o_{E_{J\I}}` (`chartDecomposition`).  The normal factor is
always on the right; by `superTensorMap_zero_hom` this is the graded tensor product of A.0.3
with no sign. -/
def normalExtension (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (p : Foot A.transitions I J z.val y.val)
    (c : NormalModel A I J y z) :
    (ObsLine A.lab I R →ₗ[R] chartLine A I y R) →ₗ[R] (ObsLine A.lab J R →ₗ[R] chartLine A J z R)
    where
  toFun f :=
    (chartDecomposition A R u I J h y z p c).symm.toLinearMap ∘ₗ
      (TensorProduct.map f (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)) ∘ₗ
      (obsDecomposition A R u I J h).toLinearMap
  map_add' f f' := by
    have key : ∀ t : ObsLine A.lab I R ⊗[R] ObsLine A.lab (J \ I) R,
        (chartDecomposition A R u I J h y z p c).symm.toLinearMap
          ((TensorProduct.map (f + f')
            (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)) t) =
        (chartDecomposition A R u I J h y z p c).symm.toLinearMap
          ((TensorProduct.map f
            (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)) t) +
        (chartDecomposition A R u I J h y z p c).symm.toLinearMap
          ((TensorProduct.map f'
            (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]; abel
      | tmul oI n => simp only [TensorProduct.map_tmul, LinearMap.add_apply,
          LinearMap.id_apply, TensorProduct.add_tmul, map_add]
    ext o
    exact key ((obsDecomposition A R u I J h).toLinearMap o)
  map_smul' r f := by
    have key : ∀ t : ObsLine A.lab I R ⊗[R] ObsLine A.lab (J \ I) R,
        (chartDecomposition A R u I J h y z p c).symm.toLinearMap
          ((TensorProduct.map (r • f)
            (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)) t) =
        r • (chartDecomposition A R u I J h y z p c).symm.toLinearMap
          ((TensorProduct.map f
            (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R)) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      | tmul oI n => simp only [TensorProduct.map_tmul, LinearMap.smul_apply,
          LinearMap.id_apply, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
    ext o
    exact key ((obsDecomposition A R u I J h).toLinearMap o)

/-- The obligations for the comparison: the product laws of VO01PD, and the bijectivity of the
extension for every concrete model (the normal line `o_{E_{J\I}}` is free of rank one, so
tensoring with its identity is bijective — a statement to be proved).  No comparison
isomorphism, identification `e` or descent datum is required. -/
structure NormalComparisonLaws extends NormalProductLaws A R : Prop where
  extension_bijective : ∀ (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z),
    Function.Bijective (normalExtension A R toNormalProductLaws I J h y z p c)

/-- **The comparison** `Hom(o_{E_J}, o_{X_J^reg, z}) ≅ Hom(o_{E_I}, o_{X_I^reg, y})` of
Definition 4.1.3 ("compatible with the maps `ψ_{IJ}`"): the inverse of the extension by the
identity on the normal factor, which is bijective by `NormalComparisonLaws.extension_bijective`. -/
def NormalComparison (u : NormalComparisonLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (p : Foot A.transitions I J z.val y.val)
    (c : NormalModel A I J y z) :
    (ObsLine A.lab J R →ₗ[R] chartLine A J z R) ≃ₗ[R] (ObsLine A.lab I R →ₗ[R] chartLine A I y R) :=
  (LinearEquiv.ofBijective _ (u.extension_bijective I J h y z p c)).symm

/-- The Koszul sign of the comparison `I ⊆ J` when the normal factor `N = o_{E_{J\I}}` is written
on the *left* of the homomorphism: `(id_N ⊗ f)(n ⊗ a) = (-1)^{|f|·|N|} n ⊗ f(a)` with
`|f| = |o_reg| + |o_{E_I}| = d ∈ ℤ/2` (`homParity_eq`). -/
def normalExchangeSign (I J : Finset ι) : R :=
  HA.exchangeSign R (regParity A I + obsParity A.lab I) (obsParity A.lab (J \ I))

theorem normalExchangeSign_eq (I J : Finset ι) :
    normalExchangeSign A R I J = HA.exchangeSign R (HA.parityOf d) (obsParity A.lab (J \ I)) := by
  unfold normalExchangeSign
  rw [homParity_eq]

theorem normalExchangeSign_eq_shiftSign (I J : Finset ι) :
    normalExchangeSign A R I J = HA.shiftSign R (d * (dimE A.lab (J \ I) : ℤ)) := by
  rw [normalExchangeSign_eq]
  exact exchangeSign_eq_shiftSign R d (dimE A.lab (J \ I))

/-- The parity of the line `Hom(o_{E_I}, o_{X_I^reg})` is `d`, the same for every `I`: the
comparison of two such lines is an even map and introduces no sign. -/
theorem homParity_congr (I J : Finset ι) :
    regParity A I + obsParity A.lab I = regParity A J + obsParity A.lab J := by
  rw [homParity_eq, homParity_eq]

/-- Statement (to be proved): the extension written with the normal factor on the *left* —
through the graded symmetries `a ⊗ n ↦ (-1)^{|a||n|} n ⊗ a` of A.0.3 on both decompositions and
the graded tensor product `id_N ⊗ f`, which carries the Koszul sign `normalExchangeSign` —
coincides with `normalExtension` applied to `f`: the three signs cancel (`exchangeSigns_cancel`),
since `|o_{E_I}| + |f| + |o_reg| = 2|o_reg| = 0` in `ℤ/2`. -/
def NormalComparisonKoszul : Prop :=
  ∀ (u : NormalComparisonLaws A R) (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z)
    (f : ObsLine A.lab I R →ₗ[R] chartLine A I y R),
    (chartDecomposition A R u.toNormalProductLaws I J h y z p c).symm.toLinearMap ∘ₗ
      (HA.exchangeSign R (obsParity A.lab (J \ I)) (regParity A I) •
        (TensorProduct.comm R (ObsLine A.lab (J \ I) R) (chartLine A I y R)).toLinearMap) ∘ₗ
      (normalExchangeSign A R I J •
        TensorProduct.map
          (LinearMap.id : ObsLine A.lab (J \ I) R →ₗ[R] ObsLine A.lab (J \ I) R) f) ∘ₗ
      (HA.exchangeSign R (obsParity A.lab I) (obsParity A.lab (J \ I)) •
        (TensorProduct.comm R (ObsLine A.lab I R) (ObsLine A.lab (J \ I) R)).toLinearMap) ∘ₗ
      (obsDecomposition A R u.toNormalProductLaws I J h).toLinearMap =
    normalExtension A R u.toNormalProductLaws I J h y z p c f

end Extension

/-! ### Statements: independence, equivariance, composition, identity -/

section Statements
variable (A : Atlas X ι d) (R : Type) [CommRing R]

/-- Statement (to be proved): the comparison depends only on the footprint, not on the local
model `c : NormalModel A I J y z` used to split the chart line. -/
def NormalComparisonIndependent : Prop :=
  ∀ (u : NormalComparisonLaws A R) (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) (c c' : NormalModel A I J y z),
    NormalComparison A R u I J h y z p c = NormalComparison A R u I J h y z p c'

/-- Transport of a homomorphism along `g ∈ Γ I` (A.6.2): precompose with `g⁻¹` on `o_{E_I}`
(`obsLineAction`, induced by `ρ(g)`), postcompose with `g_*` on `o_{X_I^reg}` (`chartTransport`,
induced by `act g`).  At a fixed point of `g` this is `homLineAction` of GA06. -/
def homTransport (I : Finset ι) (y : A.Regular I) (g : Gamma A.lab I)
    (f : ObsLine A.lab I R →ₗ[R] chartLine A I y R) :
    ObsLine A.lab I R →ₗ[R] chartLine A I (A.regularAct I g y) R :=
  (chartTransport A R I y g) ∘ₗ f ∘ₗ (obsLineAction (R := R) A.lab I g⁻¹).hom

/-- Statement (to be proved): the comparison is `Γ`-equivariant: for `g ∈ Γ J` with restriction
`g_I ∈ Γ I`, the transported footprint (which exists by `Foot.act`) and any transported model,
the action `homTransport` of `g` on `Hom(o_{E_J}, o_{X_J^reg, z})` and of `g_I` on
`Hom(o_{E_I}, o_{X_I^reg, y})` commute with the comparison. -/
def NormalComparisonEquivariant : Prop :=
  ∀ (u : NormalComparisonLaws A R) {I J : Finset ι} (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) (c : NormalModel A I J y z) (g : Gamma A.lab J)
    (p' : Foot A.transitions I J (A.regularAct J g z).val (A.regularAct I (gammaRes A.lab h g) y).val)
    (c' : NormalModel A I J (A.regularAct I (gammaRes A.lab h g) y) (A.regularAct J g z))
    (f : ObsLine A.lab J R →ₗ[R] chartLine A J z R),
    NormalComparison A R u I J h (A.regularAct I (gammaRes A.lab h g) y) (A.regularAct J g z) p' c'
        (homTransport A R J z g f) =
      homTransport A R I y (gammaRes A.lab h g) (NormalComparison A R u I J h y z p c f)

/-- Statement (to be proved): composition along `I ⊆ J ⊆ K`: the comparison from `K` to `I` is
the composite of the comparisons from `K` to `J` and from `J` to `I` (associativity of the
products and the regrouping `(J \ I) ⊔ (K \ J) = K \ I` of the normal factors). -/
def NormalComparisonComp : Prop :=
  ∀ (u : NormalComparisonLaws A R) {I J K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (y : A.Regular I) (z : A.Regular J) (w : A.Regular K)
    (pKJ : Foot A.transitions J K w.val z.val) (pJI : Foot A.transitions I J z.val y.val)
    (pKI : Foot A.transitions I K w.val y.val)
    (cKJ : NormalModel A J K z w) (cJI : NormalModel A I J y z) (cKI : NormalModel A I K y w),
    NormalComparison A R u I K (hIJ.trans hJK) y w pKI cKI =
      (NormalComparison A R u J K hJK z w pKJ cKJ).trans (NormalComparison A R u I J hIJ y z pJI cJI)

/-- Statement (to be proved): the comparison along `I ⊆ I` is the identity. -/
def NormalComparisonId : Prop :=
  ∀ (u : NormalComparisonLaws A R) (I : Finset ι) (y : A.Regular I)
    (p : Foot A.transitions I I y.val y.val) (c : NormalModel A I I y y),
    NormalComparison A R u I I (le_refl I) y y p c = LinearEquiv.refl R _

end Statements

/-! ### Compatibility of an identification with the comparison -/

section Compatible
variable (A : Atlas X ι d) (R : Type) [CommRing R]

/-- **Compatibility with the comparison** (Def 4.1.3: the isomorphisms
`ψ*_{∅I} o_X ≅ o_{X_I^reg} ⊗ o_{E_I}^∨` are compatible with the maps `ψ_{IJ}`).  It requires
actual proofs of the comparison laws and of the existence of the local models
(`NormalModelExistence`), and for every `x`, every regular footprint `y` over `x`, every `z`
with footprint `y`, every local model and every `v`, the value of `e` at `I` on `v` is the
comparison of the value of `e` at `J` on `v`; the footprint `Foot ∅ J z (base x)` is produced
from `Foot ∅ I y (base x)` by the composition law of the atlas, so the condition is never
vacuous.  Independence, equivariance, composition and identity are the statements above.
Existence of `u` is *not* proved here. -/
def NormalCompatible (O : OrientationSystem X R) (e : OrientationIdentification A R O) : Prop :=
  ∃ u : NormalComparisonLaws A R,
    NormalModelExistence A ∧
    NormalComparisonIndependent A R ∧ NormalComparisonEquivariant A R ∧
    NormalComparisonComp A R ∧ NormalComparisonId A R ∧
    ∀ (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J) (x : X)
      (pI : Foot A.transitions ∅ I y.val (A.base x))
      (pJI : Foot A.transitions I J z.val y.val)
      (c : NormalModel A I J y z) (v : O.fiber x),
      e I x y pI v =
        NormalComparison A R u I J h y z pJI c
          (e J x z ((A.compatible.2.1 ∅ I J (Finset.empty_subset I) h z.val (A.base x)).mpr
            ⟨y.val, pJI, pI⟩) v)

end Compatible

end ImplicitAtlas.Full.GA
end
