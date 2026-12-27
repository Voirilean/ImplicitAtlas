import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction

/-!
The exterior product of twisted chains of arbitrary degrees along a linear identification
`E × F ≃ G`: its naturality, associativity and unit, and the chain maps of obstruction chains
which are the exterior product with a fixed top twisted chain of further obstruction spaces.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-- Chains of degree `p` twisted by the dual of the orientation line of degree `e`. -/
abbrev Tw (E : Type) [NormedAddCommGroup E] (p e : ℕ) : Type :=
  (singularPair R ({0}ᶜ : Set E)).X p ⊗[R]
    Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology e)

/-! ### The exterior product -/

section Chains

variable {E F G E' F' G' U : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- The exterior product of twisted chains along `Φ : E × F ≃ G`. -/
def tprod (Φ : (E × F) ≃L[ℝ] G) {p q n e f g : ℕ} (h : p + q = n) (hg : e + f = g)
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f) :
    Tw R E p e →ₗ[R] Tw R F q f →ₗ[R] Tw R G n g :=
  TwistedShuffle.tensorPair (prodChain R Φ p q n h) (prodDual R Φ e f g hg he hf)

theorem tprod_tmul (Φ : (E × F) ≃L[ℝ] G) {p q n e f g : ℕ} (h : p + q = n) (hg : e + f = g)
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f)
    (a : (singularPair R ({0}ᶜ : Set E)).X p)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology e))
    (b : (singularPair R ({0}ᶜ : Set F)).X q)
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology f)) :
    tprod R Φ h hg he hf (a ⊗ₜ[R] u) (b ⊗ₜ[R] v) =
      prodChain R Φ p q n h a b ⊗ₜ[R] prodDual R Φ e f g hg he hf u v :=
  TwistedShuffle.tensorPair_tmul _ _ a u b v

/-- The transport of twisted chains along a linear identification. -/
def trw (α : E ≃L[ℝ] E') (p e : ℕ) : Tw R E p e →ₗ[R] Tw R E' p e :=
  TensorProduct.map ((pm R α).f p).hom' (dualTr R α e)

theorem trw_tmul (α : E ≃L[ℝ] E') (p e : ℕ) (a : (singularPair R ({0}ᶜ : Set E)).X p)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology e)) :
    trw R α p e (a ⊗ₜ[R] u) = ((pm R α).f p).hom' a ⊗ₜ[R] dualTr R α e u := rfl

theorem trw_refl (α : E ≃L[ℝ] E) (h : ∀ x, α x = x) (p e : ℕ) (x : Tw R E p e) :
    trw R α p e x = x := by
  have h' : ∀ y, α.symm y = y := fun y => by
    apply α.injective
    rw [α.apply_symm_apply, h]
  have e₁ : ((pm R α).f p).hom' = LinearMap.id := by
    rw [pm_refl R α h]
    rfl
  have e₂ : dualTr R α e = LinearMap.id := by
    unfold dualTr
    rw [pm_refl R α.symm h', HomologicalComplex.homologyMap_id]
    rfl
  unfold trw
  rw [e₁, e₂, TensorProduct.map_id]
  rfl

theorem tprod_trw (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G') (α : E ≃L[ℝ] E')
    (β : F ≃L[ℝ] F') (γ : G ≃L[ℝ] G') (hγ : ∀ e f, γ (Φ (e, f)) = Φ' (α e, β f))
    {p q n e f g : ℕ} (h : p + q = n) (hg : e + f = g) (he : Module.finrank ℝ E = e)
    (hf : Module.finrank ℝ F = f) (he' : Module.finrank ℝ E' = e)
    (hf' : Module.finrank ℝ F' = f) (x : Tw R E p e) (y : Tw R F q f) :
    tprod R Φ' h hg he' hf' (trw R α p e x) (trw R β q f y) =
      trw R γ n g (tprod R Φ h hg he hf x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b v =>
      rw [trw_tmul, trw_tmul, tprod_tmul, tprod_tmul, trw_tmul,
        prodChain_tr R Φ Φ' α β γ hγ p q n h, prodDual_tr R Φ Φ' α β γ hγ e f g hg he hf he' hf']

section Assoc
variable {H G₁ G₂ T : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

theorem tprod_assoc (Φ₁ : (E × F) ≃L[ℝ] G₁) (Φ₂ : (G₁ × H) ≃L[ℝ] T) (Ψ₁ : (F × H) ≃L[ℝ] G₂)
    (Ψ₂ : (E × G₂) ≃L[ℝ] T) (hΦ : ∀ e f h, Φ₂ (Φ₁ (e, f), h) = Ψ₂ (e, Ψ₁ (f, h)))
    {p q r s t n e f k es ft en : ℕ} (h₁ : p + q = s) (h₂ : s + r = n) (h₃ : q + r = t)
    (h₄ : p + t = n) (k₁ : e + f = es) (k₂ : es + k = en) (k₃ : f + k = ft) (k₄ : e + ft = en)
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ F = f) (hk : Module.finrank ℝ H = k)
    (hs : Module.finrank ℝ G₁ = es) (ht : Module.finrank ℝ G₂ = ft)
    (x : Tw R E p e) (y : Tw R F q f) (z : Tw R H r k) :
    tprod R Φ₂ h₂ k₂ hs hk (tprod R Φ₁ h₁ k₁ he hf x y) z =
      tprod R Ψ₂ h₄ k₄ he ht x (tprod R Ψ₁ h₃ k₃ hf hk y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul b v =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul c w =>
        rw [tprod_tmul, tprod_tmul, tprod_tmul, tprod_tmul,
          prodChain_assoc R Φ₁ Φ₂ Ψ₁ Ψ₂ hΦ p q r s t n h₁ h₂ h₃ h₄,
          prodDual_assoc R Φ₁ Φ₂ Ψ₁ Ψ₂ hΦ e f k es ft en k₁ k₂ k₃ k₄ he hf hk hs ht]

end Assoc

/-! ### The unit -/

/-- The product with the class of the point on the left only changes the coordinates. -/
theorem prodDual_point_left (h0 : Module.finrank ℝ U = 0) (Φ : (U × F) ≃L[ℝ] G)
    (ψ : F ≃L[ℝ] G) (hψ : ∀ f, Φ (0, f) = ψ f) {q : ℕ} (hq : Module.finrank ℝ F = q)
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q)) :
    prodDual R Φ 0 q q (Nat.zero_add q) h0 hq (coord R _ (ptZ_bij R h0)) v =
      dualTr R ψ q v := by
  symm
  apply prodDual_unique R Φ 0 q q (Nat.zero_add q) h0 hq
  intro x y
  have hx : prodClass R Φ 0 q q (Nat.zero_add q) x y =
      coord R _ (ptZ_bij R h0) (((singularPair R ({0}ᶜ : Set U)).homologyπ 0).hom x) •
        prodClass R Φ 0 q q (Nat.zero_add q) (ptZ R h0) y := by
    have hz := prodClass_left_zero R Φ 0 q q (Nat.zero_add q)
      (x - coord R _ (ptZ_bij R h0) (((singularPair R ({0}ᶜ : Set U)).homologyπ 0).hom x) •
        ptZ R h0) y (by rw [map_sub, map_smul, coord_smul, sub_self])
    rwa [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hz
  have hc : prodCycle R Φ 0 q q (Nat.zero_add q) (ptZ R h0) y =
      (HomologicalComplex.cyclesMap (pm R ψ) q).hom y := by
    apply iCycles_injective R q
    rw [prodCycle_rep, iCycles_cyclesMap, prodChain_unit R h0 Φ ψ hψ q]
  have hi : pm R ψ ≫ pm R ψ.symm = 𝟙 _ := by
    rw [pm_comp]
    exact pm_refl R _ fun e => ψ.symm_apply_apply e
  have hh : (HomologicalComplex.homologyMap (pm R ψ.symm) q).hom
      (((singularPair R ({0}ᶜ : Set G)).homologyπ q).hom
        ((HomologicalComplex.cyclesMap (pm R ψ) q).hom y)) =
      ((singularPair R ({0}ᶜ : Set F)).homologyπ q).hom y := by
    rw [← homologyMap_class]
    have h' := congrArg (fun k : singularPair R ({0}ᶜ : Set F) ⟶ singularPair R ({0}ᶜ : Set F)
      => HomologicalComplex.homologyMap k q) hi
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h'
    exact ConcreteCategory.congr_hom h'
      (((singularPair R ({0}ᶜ : Set F)).homologyπ q).hom y)
  rw [hx, map_smul, prodClass_apply, hc, smul_eq_mul]
  congr 1
  exact congrArg v hh

/-- The class of the point is a right unit of the exterior product. -/
theorem tprod_unit_right (h0 : Module.finrank ℝ U = 0) (Φ : (E × U) ≃L[ℝ] G) (α : E ≃L[ℝ] G)
    (hα : ∀ e, Φ (e, 0) = α e) {p e : ℕ} (he : Module.finrank ℝ E = e) (x : Tw R E p e) :
    tprod R Φ (Nat.add_zero p) (Nat.add_zero e) he h0 x (unitTop R h0) = trw R α p e x := by
  set Φ' : (U × E) ≃L[ℝ] G :=
    ((LinearEquiv.prodComm ℝ U E).toContinuousLinearEquiv).trans Φ with hΦ'
  have hsw : ∀ (e : E) (f : U), Φ' (f, e) = Φ (e, f) := fun _ _ => rfl
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    unfold unitTop
    rw [tprod_tmul, trw_tmul]
    have hc : prodChain R Φ p 0 p (Nat.add_zero p) a
        (((singularPair R ({0}ᶜ : Set U)).iCycles 0).hom (ptZ R h0)) = ((pm R α).f p).hom' a := by
      have h1 := prodChain_comm R Φ Φ' hsw p 0 p (Nat.add_zero p) (Nat.zero_add p) a
        (((singularPair R ({0}ᶜ : Set U)).iCycles 0).hom (ptZ R h0))
      rw [Nat.mul_zero, pow_zero, one_smul] at h1
      rw [← h1]
      exact prodChain_unit R h0 Φ' α (fun f => hα f) p a
    have hd : prodDual R Φ e 0 e (Nat.add_zero e) he h0 u (coord R _ (ptZ_bij R h0)) =
        dualTr R α e u := by
      have h2 := prodDual_comm R Φ Φ' hsw e 0 e (Nat.add_zero e) (Nat.zero_add e) he h0 u
        (coord R _ (ptZ_bij R h0))
      rw [Nat.mul_zero, pow_zero, one_smul] at h2
      rw [← h2]
      exact prodDual_point_left R h0 Φ' α (fun f => hα f) he u
    rw [hc, hd]

end Chains

/-! ### Obstruction chains -/

section Vector

variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  (L : GA.Labels.{0, 0} ι) (I : Finset ι)

/-- The underlying twisted chain of an element of degree `n`, in chain degree `p`. -/
def cv (n : ℤ) (p : ℕ) (h : (GA.dimE L I : ℤ) - p = n) :
    (vectorMinus R L I).X n →ₗ[R] Tw R (GA.E L I) p (GA.dimE L I) :=
  fixedVal R L I (vectorPair R L I) (vectorAction R L I) p ∘ₗ
    (HA.regradeIso R (GA.dimE L I : ℤ) (vectorChains R L I) p).hom.hom ∘ₗ
    HA.castX (vectorMinus R L I) h.symm

theorem cv_injective (n : ℤ) (p : ℕ) (h : (GA.dimE L I : ℤ) - p = n) :
    Function.Injective (cv R L I n p h) := by
  subst h
  intro x y hxy
  have := fixedVal_injective R L I (vectorPair R L I) (vectorAction R L I) p hxy
  exact (HA.regradeIso R (GA.dimE L I : ℤ) (vectorChains R L I) p).toLinearEquiv.injective this

variable {M : GA.Labels.{0, 0} κ} {K : Finset κ} {N : GA.Labels.{0, 0} μ} {J : Finset μ}
  {L} {I}

theorem hom_ext_cv {f g : vectorMinus R L I ⟶ vectorMinus R M K}
    (H : ∀ (n : ℤ) (p p' : ℕ) (h : (GA.dimE L I : ℤ) - p = n)
      (h' : (GA.dimE M K : ℤ) - p' = n) (x : (vectorMinus R L I).X n),
      cv R M K n p' h' ((f.f n).hom x) = cv R M K n p' h' ((g.f n).hom x)) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hs : (GA.dimE L I : ℤ) - n < 0
  · exact (vectorMinus_zero R L I n hs).eq_of_src _ _
  by_cases ht : (GA.dimE M K : ℤ) - n < 0
  · exact (vectorMinus_zero R M K n ht).eq_of_tgt _ _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h : (GA.dimE L I : ℤ) - (((GA.dimE L I : ℤ) - n).toNat : ℕ) = n := by omega
  have h' : (GA.dimE M K : ℤ) - (((GA.dimE M K : ℤ) - n).toNat : ℕ) = n := by omega
  exact cv_injective R M K n _ h' (H n _ _ h h' x)

/-- `f` is the exterior product with the top twisted chain `w` along `Φ`. -/
def IsExt (f : vectorMinus R L I ⟶ vectorMinus R M K) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Φ : (GA.E L I × F) ≃L[ℝ] GA.E M K) (q : ℕ)
    (hq : Module.finrank ℝ F = q) (w : Top R F q) : Prop :=
  ∀ (n : ℤ) (p p' : ℕ) (h : (GA.dimE L I : ℤ) - p = n) (h' : (GA.dimE M K : ℤ) - p' = n)
    (hp : p + q = p') (hd : GA.dimE L I + q = GA.dimE M K) (x : (vectorMinus R L I).X n),
    cv R M K n p' h' ((f.f n).hom x) =
      tprod R Φ hp hd (finrank_obstruction L I) hq (cv R L I n p h x) w

theorem dim_of_coords {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (Φ : (GA.E L I × F) ≃L[ℝ] GA.E M K) {q : ℕ}
    (hq : Module.finrank ℝ F = q) : GA.dimE L I + q = GA.dimE M K := by
  have h := Φ.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, finrank_obstruction, finrank_obstruction, hq] at h
  exact h

theorem IsExt.unique {f g : vectorMinus R L I ⟶ vectorMinus R M K} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : (GA.E L I × F) ≃L[ℝ] GA.E M K} {q : ℕ} {hq : Module.finrank ℝ F = q} {w : Top R F q}
    (hf : IsExt R f Φ q hq w) (hg : IsExt R g Φ q hq w) : f = g := by
  refine hom_ext_cv R fun n p p' h h' x => ?_
  have hd := dim_of_coords Φ hq
  have hp : p + q = p' := by omega
  rw [hf n p p' h h' hp hd x, hg n p p' h h' hp hd x]

theorem IsExt.comp {f : vectorMinus R L I ⟶ vectorMinus R M K}
    {g : vectorMinus R M K ⟶ vectorMinus R N J} {F₁ F₂ : Type}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {Φ₁ : (GA.E L I × F₁) ≃L[ℝ] GA.E M K} {q₁ : ℕ} {hq₁ : Module.finrank ℝ F₁ = q₁}
    {w₁ : Top R F₁ q₁} (hf : IsExt R f Φ₁ q₁ hq₁ w₁)
    {Φ₂ : (GA.E M K × F₂) ≃L[ℝ] GA.E N J} {q₂ : ℕ} {hq₂ : Module.finrank ℝ F₂ = q₂}
    {w₂ : Top R F₂ q₂} (hg : IsExt R g Φ₂ q₂ hq₂ w₂)
    (Φ₃ : (GA.E L I × (F₁ × F₂)) ≃L[ℝ] GA.E N J)
    (hΦ : ∀ e f₁ f₂, Φ₂ (Φ₁ (e, f₁), f₂) = Φ₃ (e, (f₁, f₂)))
    (hq : Module.finrank ℝ (F₁ × F₂) = q₁ + q₂) :
    IsExt R (f ≫ g) Φ₃ (q₁ + q₂) hq
      (mul R (ContinuousLinearEquiv.refl ℝ (F₁ × F₂)) q₁ q₂ (q₁ + q₂) rfl hq₁ hq₂ w₁ w₂) := by
  intro n p p'' h h'' hp hd x
  have d₁ := dim_of_coords Φ₁ hq₁
  have d₂ := dim_of_coords Φ₂ hq₂
  have h' : (GA.dimE M K : ℤ) - ((p + q₁ : ℕ) : ℤ) = n := by omega
  have e : ((f ≫ g).f n).hom x = (g.f n).hom ((f.f n).hom x) := rfl
  rw [e, hg n (p + q₁) p'' h' h'' (by omega) d₂, hf n p (p + q₁) h h' rfl d₁]
  exact tprod_assoc R Φ₁ Φ₂ (ContinuousLinearEquiv.refl ℝ (F₁ × F₂)) Φ₃ hΦ rfl (by omega) rfl
    (by omega) d₁ d₂ rfl hd (finrank_obstruction L I) hq₁ hq₂ (finrank_obstruction M K) hq _ _ _

theorem IsExt.congr {f : vectorMinus R L I ⟶ vectorMinus R M K} {F F' : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {Φ : (GA.E L I × F) ≃L[ℝ] GA.E M K} {q : ℕ} {hq : Module.finrank ℝ F = q} {w : Top R F q}
    (hf : IsExt R f Φ q hq w) (β : F ≃L[ℝ] F') (Φ' : (GA.E L I × F') ≃L[ℝ] GA.E M K)
    (hΦ : ∀ e x, Φ' (e, β x) = Φ (e, x)) (hq' : Module.finrank ℝ F' = q) :
    IsExt R f Φ' q hq' (tr R β q w) := by
  intro n p p' h h' hp hd x
  rw [hf n p p' h h' hp hd x]
  have key := tprod_trw R Φ Φ' (ContinuousLinearEquiv.refl ℝ (GA.E L I)) β
    (ContinuousLinearEquiv.refl ℝ (GA.E M K)) (fun e x => (hΦ e x).symm) hp hd
    (finrank_obstruction L I) hq (finrank_obstruction L I) hq' (cv R L I n p h x) w
  rw [trw_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L I)) (fun _ => rfl),
    trw_refl R (ContinuousLinearEquiv.refl ℝ (GA.E M K)) (fun _ => rfl)] at key
  exact key.symm

/-- The exterior product with the class of the point, along coordinates which do not move the
old coordinates, is the identity. -/
theorem IsExt.eq_id {f : vectorMinus R L I ⟶ vectorMinus R L I} {U : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (h0 : Module.finrank ℝ U = 0) (Φ : (GA.E L I × U) ≃L[ℝ] GA.E L I)
    (hΦ : ∀ e, Φ (e, 0) = e) (q : ℕ) (hq : Module.finrank ℝ U = q) (hq0 : 0 = q)
    (w : Top R U q) (hw : w = castTop R hq0 (unitTop R h0)) (hf : IsExt R f Φ q hq w) :
    f = 𝟙 _ := by
  subst hq0 hw
  refine hom_ext_cv R fun n p p' h h' x => ?_
  obtain rfl : p = p' := by omega
  rw [hf n p p h h' (Nat.add_zero p) (Nat.add_zero _) x]
  refine (tprod_unit_right R h0 Φ (ContinuousLinearEquiv.refl ℝ (GA.E L I)) hΦ _ _).trans ?_
  rw [trw_refl R (ContinuousLinearEquiv.refl ℝ (GA.E L I)) (fun _ => rfl)]
  rfl

end Vector

/-! ### Identifications of labels -/

section Transport

/-- The transport of the dual line, with the degree of the line rewritten. -/
def dualCast {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] (α : E ≃L[ℝ] E') {d d' : ℕ} (hdd : d = d') :
    Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology d) →ₗ[R]
      Module.Dual R ((singularPair R ({0}ᶜ : Set E')).homology d') :=
  ((HomologicalComplex.homologyMap (pm R α.symm) d).hom ∘ₗ
    (eqToIso (congrArg
      (fun k => (singularPair R ({0}ᶜ : Set E')).homology k) hdd)).inv.hom).dualMap

theorem tprod_dualCast {E E' F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (α : E ≃L[ℝ] E') (Φ : (E' × F) ≃L[ℝ] G) (Ψ : (E × F) ≃L[ℝ] G)
    (hΨ : ∀ e f, Ψ (e, f) = Φ (α e, f)) {p q n d d' f g : ℕ} (hdd : d = d') (h : p + q = n)
    (hg : d' + f = g) (hg0 : d + f = g) (he : Module.finrank ℝ E = d)
    (he' : Module.finrank ℝ E' = d') (hf : Module.finrank ℝ F = f) (x : Tw R E p d)
    (y : Tw R F q f) :
    tprod R Φ h hg he' hf (TensorProduct.map ((pm R α).f p).hom' (dualCast R α hdd) x) y =
      tprod R Ψ h hg0 he hf x y := by
  subst hdd
  have hc : dualCast R α (rfl : d = d) = dualTr R α d := by
    refine LinearMap.ext fun u => LinearMap.ext fun t => ?_
    unfold dualCast dualTr
    simp
  rw [hc]
  have key := tprod_trw R Ψ Φ α (ContinuousLinearEquiv.refl ℝ F)
    (ContinuousLinearEquiv.refl ℝ G) hΨ h hg he hf he' hf x y
  rw [trw_refl R (ContinuousLinearEquiv.refl ℝ F) (fun _ => rfl),
    trw_refl R (ContinuousLinearEquiv.refl ℝ G) (fun _ => rfl)] at key
  exact key

variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {L : GA.Labels.{0, 0} ι} {I : Finset ι} {M : GA.Labels.{0, 0} κ} {K : Finset κ}
  {N : GA.Labels.{0, 0} μ} {J : Finset μ}

theorem cv_vt (ψ : FinIso L I M K) (n : ℤ) (p : ℕ) (h : (GA.dimE L I : ℤ) - p = n)
    (h' : (GA.dimE M K : ℤ) - p = n) (x : (vectorMinus R L I).X n) :
    cv R M K n p h' (((vectorTransport ψ R).f n).hom x) =
      TensorProduct.map ((pm R (obsEq ψ)).f p).hom' (dualCast R (obsEq ψ) (dimE_eq ψ))
        (cv R L I n p h x) := by
  have key : ∀ (C : ChainComplex (ModuleCat.{0} R) ℕ) (d d' : ℕ) (e : d = d')
      (a : (d : ℤ) - p = n) (b : (d' : ℤ) - p = n)
      (z : ((HA.regradeFunctor R (d : ℤ)).obj C).X n),
      (HA.regradeIso R (d' : ℤ) C p).hom (HA.castX _ b.symm
        (((eqToHom (congrArg (fun k : ℕ => (HA.regradeFunctor R (k : ℤ)).obj C) e)).f n).hom z)) =
      (HA.regradeIso R (d : ℤ) C p).hom (HA.castX _ a.symm z) := by
    intro C d d' e a b z
    subst e
    rfl
  have nat : ∀ (C D : ChainComplex (ModuleCat.{0} R) ℕ) (T : C ⟶ D) (d : ℕ)
      (a : (d : ℤ) - p = n) (z : ((HA.regradeFunctor R (d : ℤ)).obj C).X n),
      (HA.regradeIso R (d : ℤ) D p).hom (HA.castX _ a.symm
        ((((HA.regradeFunctor R (d : ℤ)).map T).f n).hom z)) =
      (T.f p).hom ((HA.regradeIso R (d : ℤ) C p).hom (HA.castX _ a.symm z)) := by
    intro C D T d a z
    subst a
    have hm : ((HA.regradeFunctor R (d : ℤ)).map T).f ((d : ℤ) - p) ≫
        (HA.regradeIso R (d : ℤ) D p).hom =
        (HA.regradeIso R (d : ℤ) C p).hom ≫ T.f p := by
      change (HomologicalComplex.extendMap T (ImplicitAtlas.chainIndex (d : ℤ))).f _ ≫ _ = _
      rw [HomologicalComplex.extendMap_f T (ImplicitAtlas.chainIndex (d : ℤ))
        (i := p) (i' := (d : ℤ) - p) rfl, Category.assoc, Category.assoc]
      change _ ≫ T.f p ≫ (D.extendXIso _ _).inv ≫ (D.extendXIso _ _).hom = _
      rw [Iso.inv_hom_id, Category.comp_id]
      rfl
    exact ConcreteCategory.congr_hom hm z
  have e₁ : cv R M K n p h' (((vectorTransport ψ R).f n).hom x) =
      fixedVal R M K (vectorPair R M K) (vectorAction R M K) p
        (((vectorChainsTransport ψ R).f p).hom
          ((HA.regradeIso R (GA.dimE L I : ℤ) (vectorChains R L I) p).hom
            (HA.castX (vectorMinus R L I) h.symm x))) := by
    refine congrArg (fixedVal R M K (vectorPair R M K) (vectorAction R M K) p) ?_
    refine (key (vectorChains R M K) _ _ (dimE_eq ψ) h h' _).trans ?_
    exact nat _ _ (vectorChainsTransport ψ R) _ h x
  rw [e₁]
  refine (fixedTransport_val ψ R _ (vectorAction R L I) _ (vectorAction R M K) _ _ p _).trans ?_
  have hd : dualObsMap ψ R = dualCast R (obsEq ψ) (dimE_eq ψ) := by
    refine LinearMap.ext fun u => LinearMap.ext fun t => ?_
    unfold dualObsMap dualCast obsLineIso originPairIso
    simp
    rfl
  unfold twistMap
  rw [hd]
  rfl

theorem IsExt.precomp_transport (ψ : FinIso L I M K) {g : vectorMinus R M K ⟶ vectorMinus R N J}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : (GA.E M K × F) ≃L[ℝ] GA.E N J} {q : ℕ} {hq : Module.finrank ℝ F = q} {w : Top R F q}
    (hg : IsExt R g Φ q hq w) (Ψ : (GA.E L I × F) ≃L[ℝ] GA.E N J)
    (hΨ : ∀ e f, Ψ (e, f) = Φ (obsEq ψ e, f)) :
    IsExt R (vectorTransport ψ R ≫ g) Ψ q hq w := by
  intro n p p' h h' hp hd x
  have d₀ := dimE_eq ψ
  have h₁ : (GA.dimE M K : ℤ) - p = n := by omega
  have e : ((vectorTransport ψ R ≫ g).f n).hom x =
      (g.f n).hom (((vectorTransport ψ R).f n).hom x) := rfl
  rw [e, hg n p p' h₁ h' hp (by omega), cv_vt R ψ n p h h₁]
  exact tprod_dualCast R (obsEq ψ) Φ Ψ hΨ d₀ hp _ hd (finrank_obstruction L I)
    (finrank_obstruction M K) hq _ _

end Transport

end ImplicitAtlas.Full.FA.AugmentedCoherence
