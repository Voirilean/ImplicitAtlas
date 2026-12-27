import ImplicitAtlas.Impl.Full.FA.CycleProduct.Swap
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Basic
import ImplicitAtlas.Impl.Full.VA.ExteriorTwistedShuffle.Basic

/-!
The product of the top twisted chains `C_p(E, E ∖ 0) ⊗ H_p(E, E ∖ 0)^∨` along a linear
identification `E × F ≃ G`: the pushed-forward shuffle product on chains and the canonical
product of the dual orientation lines.  It is strictly commutative, associative, unital and
natural at chain level (Pardon, arXiv:1309.2370v6, Remark 4.2.2 and Definition 4.1.1).
-/

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.HA.SmallChains (push)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (assocMap castChain push_assoc_shuffle)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (shuffleChain_push)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### Chain level helpers -/

section Helpers
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem sh_proj (A : Set X) (B : Set Y) (p q : ℕ) (a : singularChain R X p)
    (b : singularChain R Y q) :
    relativeShuffle R A B p q (((singularPairProj R A).f p).hom' a)
        (((singularPairProj R B).f q).hom' b) =
      (-1 : R) ^ (p * q) • ((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
        (shuffleChain R p q a b) := by
  change (-1 : R) ^ (p * q) • relativeShuffleReverse R A B p q _ _ = _
  congr 1
  simp only [relativeShuffleReverse, LinearMap.flip_apply, descendBilinearLi_apply,
    postcomp2_apply]
  rfl

theorem pairMap_apply_proj (A : Set X) (C : Set Y) (f : C(X, Y)) (hf : Set.MapsTo f A C)
    (p : ℕ) (c : singularChain R X p) :
    ((pairMap R A C f hf).f p).hom' (((singularPairProj R A).f p).hom' c) =
      ((singularPairProj R C).f p).hom' (push R p f c) :=
  congrArg (fun u : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R C =>
    (u.f p).hom' c) (pairMap_proj R A C f hf)

theorem push_id_apply (p : ℕ) (c : singularChain R X p) :
    push R p (ContinuousMap.id X) c = c := by
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R p
    (P := fun c => push R p (ContinuousMap.id X) c = c) (map_zero _) ?_ ?_ c
  · intro x y hx hy
    rw [map_add, hx, hy]
  · intro σ a
    rw [ImplicitAtlas.Full.HA.SmallChains.push_single, ContinuousMap.id_comp]

theorem push_castChain {m n : ℕ} (h : m = n) (f : C(X, Y)) (c : singularChain R X m) :
    castChain R Y h (push R m f c) = push R n f (castChain R X h c) := by
  subst h
  rfl

theorem relCast_proj (A : Set X) {m n : ℕ} (h : m = n) (c : singularChain R X m) :
    relCast R (congrArg (singularPair R A).X h) (((singularPairProj R A).f m).hom' c) =
      ((singularPairProj R A).f n).hom' (castChain R X h c) := by
  subst h
  rfl

theorem pairMap_congr (A : Set X) (C : Set Y) {f g : C(X, Y)} (h : f = g)
    (hf : Set.MapsTo f A C) (hg : Set.MapsTo g A C) :
    pairMap R A C f hf = pairMap R A C g hg := by
  subst h
  rfl

theorem neg_one_pow_self (n : ℕ) : (-1 : R) ^ n * (-1) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

end Helpers

/-! ### The product -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The top twisted chains of `E` in degree `p`. -/
abbrev Top (E : Type) [NormedAddCommGroup E] (p : ℕ) : Type :=
  (singularPair R ({0}ᶜ : Set E)).X p ⊗[R]
    Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p)

/-- The product along `Φ : E × F ≃ G`. -/
def mul (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n) (hp : Module.finrank ℝ E = p)
    (hq : Module.finrank ℝ F = q) : Top R E p →ₗ[R] Top R F q →ₗ[R] Top R G n :=
  TwistedShuffle.tensorPair (prodChain R Φ p q n h) (prodDual R Φ p q n h hp hq)

theorem mul_tmul (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (a : (singularPair R ({0}ᶜ : Set E)).X p)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (b : (singularPair R ({0}ᶜ : Set F)).X q)
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q)) :
    mul R Φ p q n h hp hq (a ⊗ₜ[R] u) (b ⊗ₜ[R] v) =
      prodChain R Φ p q n h a b ⊗ₜ[R] prodDual R Φ p q n h hp hq u v :=
  TwistedShuffle.tensorPair_tmul _ _ a u b v

theorem prodChain_proj (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
    (a : singularChain R E p) (b : singularChain R F q) :
    prodChain R Φ p q n h (((singularPairProj R ({0}ᶜ : Set E)).f p).hom' a)
        (((singularPairProj R ({0}ᶜ : Set F)).f q).hom' b) =
      (-1 : R) ^ (p * q) • ((singularPairProj R ({0}ᶜ : Set G)).f n).hom'
        (castChain R G h (push R (p + q) (prodMapC Φ) (shuffleChain R p q a b))) := by
  subst h
  change ((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p + q)).hom'
      (relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q _ _) = _
  rw [sh_proj, map_smul, pairMap_apply_proj]
  rfl

theorem prodChain_cast (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
    (a : (singularPair R ({0}ᶜ : Set E)).X p) (b : (singularPair R ({0}ᶜ : Set F)).X q) :
    prodChain R Φ p q n h a b =
      relCast R (congrArg (singularPair R ({0}ᶜ : Set G)).X h)
        (((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p + q)).hom'
          (relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b)) := rfl

/-! ### Commutativity -/

theorem prodChain_comm (Φ : (E × F) ≃L[ℝ] G) (Φ' : (F × E) ≃L[ℝ] G)
    (hΦ : ∀ e f, Φ' (f, e) = Φ (e, f)) (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (a : (singularPair R ({0}ᶜ : Set E)).X p) (b : (singularPair R ({0}ᶜ : Set F)).X q) :
    prodChain R Φ' q p n h' b a = (-1 : R) ^ (p * q) • prodChain R Φ p q n h a b := by
  subst h'
  have hmap : prodMapC Φ' = (prodMapC Φ).comp (swapC F E) :=
    ContinuousMap.ext fun z => hΦ z.2 z.1
  have hpm : pairMap R (relativeShuffleSet ({0}ᶜ : Set F) ({0}ᶜ : Set E)) ({0}ᶜ : Set G)
        (prodMapC Φ') (prod_mapsTo Φ') =
      pairMap R _ (relativeShuffleSet ({0}ᶜ : Set E) ({0}ᶜ : Set F)) (swapC F E)
          (relativeShuffleSet_swap _ _) ≫
        pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ) := by
    rw [pairMap_comp]
    exact pairMap_congr R _ _ hmap _ _
  have hsw := sh_swap R ({0}ᶜ : Set F) ({0}ᶜ : Set E) q p (q + p) rfl h b a
  rw [prodChain_cast, prodChain_cast, hpm, Nat.mul_comm p q]
  change ((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (q + p)).hom'
      (((pairMap R _ _ (swapC F E) (relativeShuffleSet_swap _ _)).f (q + p)).hom'
        (relCast R (congrArg (singularPair R
            (relativeShuffleSet ({0}ᶜ : Set F) ({0}ᶜ : Set E))).X (rfl : q + p = q + p))
          (relativeShuffle R ({0}ᶜ : Set F) ({0}ᶜ : Set E) q p b a))) = _
  rw [hsw, map_smul, chainMap_relCast R _ h]

theorem prodCycle_comm (Φ : (E × F) ≃L[ℝ] G) (Φ' : (F × E) ≃L[ℝ] G)
    (hΦ : ∀ e f, Φ' (f, e) = Φ (e, f)) (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    prodCycle R Φ' q p n h' y x = (-1 : R) ^ (p * q) • prodCycle R Φ p q n h x y := by
  apply (show Function.Injective ((singularPair R ({0}ᶜ : Set G)).iCycles n).hom from
    (ModuleCat.mono_iff_injective _).mp inferInstance)
  rw [prodCycle_rep, map_smul, prodCycle_rep]
  exact prodChain_comm R Φ Φ' hΦ p q n h h' _ _

theorem prodDual_comm (Φ : (E × F) ≃L[ℝ] G) (Φ' : (F × E) ≃L[ℝ] G)
    (hΦ : ∀ e f, Φ' (f, e) = Φ (e, f)) (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q)) :
    prodDual R Φ' q p n h' hq hp v u = (-1 : R) ^ (p * q) • prodDual R Φ p q n h hp hq u v := by
  symm
  apply prodDual_unique R Φ' q p n h' hq hp v u
  intro y x
  rw [prodClass_apply, prodCycle_comm R Φ Φ' hΦ p q n h h', map_smul, map_smul,
    LinearMap.smul_apply, ← prodClass_apply, prodDual_apply, smul_smul, neg_one_pow_self,
    one_smul, mul_comm]

theorem mul_comm_top (Φ : (E × F) ≃L[ℝ] G) (Φ' : (F × E) ≃L[ℝ] G)
    (hΦ : ∀ e f, Φ' (f, e) = Φ (e, f)) (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (x : Top R E p) (y : Top R F q) :
    mul R Φ' q p n h' hq hp y x = mul R Φ p q n h hp hq x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul b v =>
      rw [mul_tmul, mul_tmul, prodChain_comm R Φ Φ' hΦ p q n h h',
        prodDual_comm R Φ Φ' hΦ p q n h h', TensorProduct.smul_tmul_smul, neg_one_pow_self,
        one_smul]

/-! ### Associativity -/

section Assoc
variable {H G₁ G₂ T : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  (Φ₁ : (E × F) ≃L[ℝ] G₁) (Φ₂ : (G₁ × H) ≃L[ℝ] T) (Ψ₁ : (F × H) ≃L[ℝ] G₂)
  (Ψ₂ : (E × G₂) ≃L[ℝ] T) (hΦ : ∀ e f h, Φ₂ (Φ₁ (e, f), h) = Ψ₂ (e, Ψ₁ (f, h)))
  (p q r s t n : ℕ) (h₁ : p + q = s) (h₂ : s + r = n) (h₃ : q + r = t) (h₄ : p + t = n)

include hΦ in
theorem prodChain_assoc (a : (singularPair R ({0}ᶜ : Set E)).X p)
    (b : (singularPair R ({0}ᶜ : Set F)).X q) (c : (singularPair R ({0}ᶜ : Set H)).X r) :
    prodChain R Φ₂ s r n h₂ (prodChain R Φ₁ p q s h₁ a b) c =
      prodChain R Ψ₂ p t n h₄ a (prodChain R Ψ₁ q r t h₃ b c) := by
  subst h₁ h₃ h₂
  obtain ⟨a', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set E) p a
  obtain ⟨b', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set F) q b
  obtain ⟨c', rfl⟩ := singularPairProj_surjective R ({0}ᶜ : Set H) r c
  rw [prodChain_proj R Φ₁, prodChain_proj R Ψ₁]
  simp only [map_smul, LinearMap.smul_apply]
  rw [prodChain_proj R Φ₂, prodChain_proj R Ψ₂]
  change (-1 : R) ^ (p * q) • (-1 : R) ^ ((p + q) * r) •
      ((singularPairProj R ({0}ᶜ : Set T)).f (p + q + r)).hom'
        (push R (p + q + r) (prodMapC Φ₂)
          (shuffleChain R (p + q) r (push R (p + q) (prodMapC Φ₁) (shuffleChain R p q a' b'))
            c')) =
    (-1 : R) ^ (q * r) • (-1 : R) ^ (p * (q + r)) •
      ((singularPairProj R ({0}ᶜ : Set T)).f (p + q + r)).hom'
        (castChain R T h₄ (push R (p + (q + r)) (prodMapC Ψ₂)
          (shuffleChain R p (q + r) a' (push R (q + r) (prodMapC Ψ₁) (shuffleChain R q r b' c')))))
  have hL : shuffleChain R (p + q) r (push R (p + q) (prodMapC Φ₁) (shuffleChain R p q a' b'))
        c' =
      push R (p + q + r) ((prodMapC Φ₁).prodMap (ContinuousMap.id H))
        (shuffleChain R (p + q) r (shuffleChain R p q a' b') c') := by
    rw [shuffleChain_push, push_id_apply]
  have hR : shuffleChain R p (q + r) a' (push R (q + r) (prodMapC Ψ₁) (shuffleChain R q r b' c'))
      = push R (p + (q + r)) ((ContinuousMap.id E).prodMap (prodMapC Ψ₁))
        (shuffleChain R p (q + r) a' (shuffleChain R q r b' c')) := by
    rw [shuffleChain_push, push_id_apply]
  rw [hL, hR, ← ImplicitAtlas.Full.HA.SmallChains.push_comp,
    ← ImplicitAtlas.Full.HA.SmallChains.push_comp, push_castChain]
  have hA : castChain R (E × (F × H)) h₄
        (shuffleChain R p (q + r) a' (shuffleChain R q r b' c')) =
      push R (p + q + r) (assocMap E F H)
        (shuffleChain R (p + q) r (shuffleChain R p q a' b') c') :=
    (push_assoc_shuffle R p q r a' b' c').symm
  rw [hA, ← ImplicitAtlas.Full.HA.SmallChains.push_comp]
  have hmap : ((prodMapC Ψ₂).comp ((ContinuousMap.id E).prodMap (prodMapC Ψ₁))).comp
        (assocMap E F H) =
      (prodMapC Φ₂).comp ((prodMapC Φ₁).prodMap (ContinuousMap.id H)) :=
    ContinuousMap.ext fun w => (hΦ w.1.1 w.1.2 w.2).symm
  rw [hmap, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 2
  ring

end Assoc

/-- Every class of the total space is a product of two classes. -/
theorem exists_prodClass (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (t : (singularPair R ({0}ᶜ : Set G)).homology n) :
    ∃ x y, prodClass R Φ p q n h x y = t := by
  obtain ⟨r, hr⟩ := (gen_bijective R Φ p q n h hp hq).2 t
  exact ⟨r • gen₁ R Φ p q n h hp hq, gen₂ R Φ p q n h hp hq, by
    rw [map_smul, LinearMap.smul_apply]; exact hr⟩

theorem prodClass_congr_right (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
    (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y y' : (singularPair R ({0}ᶜ : Set F)).cycles q)
    (hy : ((singularPair R ({0}ᶜ : Set F)).homologyπ q).hom y =
      ((singularPair R ({0}ᶜ : Set F)).homologyπ q).hom y') :
    prodClass R Φ p q n h x y = prodClass R Φ p q n h x y' := by
  have := prodClass_right_zero R Φ p q n h x (y - y') (by rw [map_sub, hy, sub_self])
  rwa [map_sub, sub_eq_zero] at this

section AssocDual
variable {H G₁ G₂ T : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  (Φ₁ : (E × F) ≃L[ℝ] G₁) (Φ₂ : (G₁ × H) ≃L[ℝ] T) (Ψ₁ : (F × H) ≃L[ℝ] G₂)
  (Ψ₂ : (E × G₂) ≃L[ℝ] T) (hΦ : ∀ e f h, Φ₂ (Φ₁ (e, f), h) = Ψ₂ (e, Ψ₁ (f, h)))
  (p q r s t n : ℕ) (h₁ : p + q = s) (h₂ : s + r = n) (h₃ : q + r = t) (h₄ : p + t = n)
  (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q) (hr : Module.finrank ℝ H = r)
  (hs : Module.finrank ℝ G₁ = s) (ht : Module.finrank ℝ G₂ = t)

include hΦ in
theorem prodDual_assoc (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q))
    (w : Module.Dual R ((singularPair R ({0}ᶜ : Set H)).homology r)) :
    prodDual R Φ₂ s r n h₂ hs hr (prodDual R Φ₁ p q s h₁ hp hq u v) w =
      prodDual R Ψ₂ p t n h₄ hp ht u (prodDual R Ψ₁ q r t h₃ hq hr v w) := by
  apply prodDual_unique R Ψ₂ p t n h₄ hp ht
  intro x z
  obtain ⟨y, y', hy⟩ := exists_prodClass R Ψ₁ q r t h₃ hq hr
    (((singularPair R ({0}ᶜ : Set G₂)).homologyπ t).hom z)
  have hz : prodClass R Ψ₂ p t n h₄ x z =
      prodClass R Ψ₂ p t n h₄ x (prodCycle R Ψ₁ q r t h₃ y y') :=
    prodClass_congr_right R Ψ₂ p t n h₄ x z _ hy.symm
  have hc : prodCycle R Ψ₂ p t n h₄ x (prodCycle R Ψ₁ q r t h₃ y y') =
      prodCycle R Φ₂ s r n h₂ (prodCycle R Φ₁ p q s h₁ x y) y' := by
    apply (show Function.Injective ((singularPair R ({0}ᶜ : Set T)).iCycles n).hom from
      (ModuleCat.mono_iff_injective _).mp inferInstance)
    rw [prodCycle_rep, prodCycle_rep, prodCycle_rep, prodCycle_rep]
    exact (prodChain_assoc R Φ₁ Φ₂ Ψ₁ Ψ₂ hΦ p q r s t n h₁ h₂ h₃ h₄ _ _ _).symm
  rw [hz, prodClass_apply, hc, ← prodClass_apply, prodDual_apply, ← prodClass_apply,
    prodDual_apply, ← hy, prodDual_apply, mul_assoc]

include hΦ in
theorem mul_assoc_top (x : Top R E p) (y : Top R F q) (z : Top R H r) :
    mul R Φ₂ s r n h₂ hs hr (mul R Φ₁ p q s h₁ hp hq x y) z =
      mul R Ψ₂ p t n h₄ hp ht x (mul R Ψ₁ q r t h₃ hq hr y z) := by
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
        rw [mul_tmul, mul_tmul, mul_tmul, mul_tmul,
          prodChain_assoc R Φ₁ Φ₂ Ψ₁ Ψ₂ hΦ p q r s t n h₁ h₂ h₃ h₄,
          prodDual_assoc R Φ₁ Φ₂ Ψ₁ Ψ₂ hΦ p q r s t n h₁ h₂ h₃ h₄]

end AssocDual

end ImplicitAtlas.Full.FA.CycleProduct
end
