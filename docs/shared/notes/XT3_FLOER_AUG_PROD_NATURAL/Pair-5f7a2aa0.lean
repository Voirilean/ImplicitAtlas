import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Obs.Main

/-! Pardon (6.3.2), (4.2.13). Combine the chain shuffle and the dual line
product for arbitrary relative pairs, including the obstruction pair. -/
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
open ImplicitAtlas.Full.HA.SmallChains (push)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (assocMap castChain push_assoc_shuffle)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (shuffleChain_push)

section Raw
variable {Y F H Y' G Y'' : Type} [TopologicalSpace Y] [TopologicalSpace F]
  [TopologicalSpace H] [TopologicalSpace Y'] [TopologicalSpace G] [TopologicalSpace Y'']
  {Z : Set Y} {V : Set F} {W : Set H} {Z' : Set Y'} {U : Set G} {Z'' : Set Y''}
def cross (g : C(Y × F, Y')) (hg : Set.MapsTo g (relativeShuffleSet Z V) Z')
    (p q n : ℕ) (h : p + q = n) :
    (singularPair R Z).X p →ₗ[R] (singularPair R V).X q →ₗ[R]
      (singularPair R Z').X n :=
  (relativeShuffle R Z V p q).compr₂
    ((relCast R (congrArg (singularPair R Z').X h)).comp ((pairMap R _ _ g hg).f (p + q)).hom')

theorem cross_apply (g : C(Y × F, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z V) Z') (p q n : ℕ) (h : p + q = n)
    (a : (singularPair R Z).X p) (b : (singularPair R V).X q) :
    cross R g hg p q n h a b = relCast R (congrArg (singularPair R Z').X h)
      (((pairMap R _ _ g hg).f (p + q)).hom' (relativeShuffle R Z V p q a b)) := rfl

theorem cross_proj (g : C(Y × F, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z V) Z') (p q n : ℕ) (h : p + q = n)
    (a : singularChain R Y p) (b : singularChain R F q) :
    cross R g hg p q n h (((singularPairProj R Z).f p).hom' a)
        (((singularPairProj R V).f q).hom' b) =
      (-1 : R) ^ (p * q) • ((singularPairProj R Z').f n).hom'
        (castChain R Y' h (push R (p + q) g (shuffleChain R p q a b))) := by
  subst h
  change ((pairMap R _ _ g hg).f (p + q)).hom'
    (relativeShuffle R Z V p q _ _) = _
  rw [sh_proj, map_smul, pairMap_apply_proj]
  rfl

/-- **Associativity** at chain level. -/
theorem cross_assoc (g₁ : C(Y × F, Y'))
    (h₁ : Set.MapsTo g₁ (relativeShuffleSet Z V) Z') (g₂ : C(Y' × H, Y''))
    (h₂ : Set.MapsTo g₂ (relativeShuffleSet Z' W) Z'') (g₃ : C(Y × G, Y''))
    (h₃ : Set.MapsTo g₃ (relativeShuffleSet Z U) Z'') (Ψ : C(F × H, G)) (hΨ : Set.MapsTo Ψ (relativeShuffleSet V W) U)
    (hgg : ∀ y f h, g₂ (g₁ (y, f), h) = g₃ (y, Ψ (f, h)))
    (p q r s t n : ℕ) (e₁ : p + q = s) (e₂ : s + r = n) (e₃ : q + r = t) (e₄ : p + t = n)
    (a : (singularPair R Z).X p) (b : (singularPair R V).X q)
    (c : (singularPair R W).X r) :
    cross R g₂ h₂ s r n e₂ (cross R g₁ h₁ p q s e₁ a b) c =
      cross R g₃ h₃ p t n e₄ a (cross R Ψ hΨ q r t e₃ b c) := by
  subst e₁ e₃ e₂
  obtain ⟨a', rfl⟩ := singularPairProj_surjective R Z p a
  obtain ⟨b', rfl⟩ := singularPairProj_surjective R V q b
  obtain ⟨c', rfl⟩ := singularPairProj_surjective R W r c
  rw [cross_proj R g₁, cross_proj R Ψ]
  simp only [map_smul, LinearMap.smul_apply]
  rw [cross_proj R g₂, cross_proj R g₃]
  change (-1 : R) ^ (p * q) • (-1 : R) ^ ((p + q) * r) •
      ((singularPairProj R Z'').f (p + q + r)).hom'
        (push R (p + q + r) g₂
          (shuffleChain R (p + q) r (push R (p + q) g₁ (shuffleChain R p q a' b')) c')) =
    (-1 : R) ^ (q * r) • (-1 : R) ^ (p * (q + r)) •
      ((singularPairProj R Z'').f (p + q + r)).hom'
        (castChain R Y'' e₄ (push R (p + (q + r)) g₃
          (shuffleChain R p (q + r) a' (push R (q + r) Ψ (shuffleChain R q r b' c')))))
  have hL : shuffleChain R (p + q) r (push R (p + q) g₁ (shuffleChain R p q a' b')) c' =
      push R (p + q + r) (g₁.prodMap (ContinuousMap.id H))
        (shuffleChain R (p + q) r (shuffleChain R p q a' b') c') := by
    rw [shuffleChain_push, push_id_apply]
  have hR : shuffleChain R p (q + r) a' (push R (q + r) Ψ (shuffleChain R q r b' c'))
      = push R (p + (q + r)) ((ContinuousMap.id Y).prodMap Ψ)
        (shuffleChain R p (q + r) a' (shuffleChain R q r b' c')) := by
    rw [shuffleChain_push, push_id_apply]
  rw [hL, hR, ← ImplicitAtlas.Full.HA.SmallChains.push_comp,
    ← ImplicitAtlas.Full.HA.SmallChains.push_comp, push_castChain]
  have hA : castChain R (Y × (F × H)) e₄
        (shuffleChain R p (q + r) a' (shuffleChain R q r b' c')) =
      push R (p + q + r) (assocMap Y F H)
        (shuffleChain R (p + q) r (shuffleChain R p q a' b') c') :=
    (push_assoc_shuffle R p q r a' b' c').symm
  rw [hA, ← ImplicitAtlas.Full.HA.SmallChains.push_comp]
  have hmap : (g₃.comp ((ContinuousMap.id Y).prodMap Ψ)).comp (assocMap Y F H) =
      g₂.comp (g₁.prodMap (ContinuousMap.id H)) :=
    ContinuousMap.ext fun w => (hgg w.1.1 w.1.2 w.2).symm
  rw [hmap, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 2
  ring

theorem cross_swap (g : C(Y × F, Y')) (hg : Set.MapsTo g (relativeShuffleSet Z V) Z')
    (g' : C(F × Y, Y')) (hg' : Set.MapsTo g' (relativeShuffleSet V Z) Z')
    (hs : ∀ y v, g' (v,y) = g (y,v))
    (p q n : ℕ) (h : p + q = n) (h' : q + p = n)
    (a : (singularPair R Z).X p) (b : (singularPair R V).X q) :
    cross R g' hg' q p n h' b a = (-1 : R) ^ (p*q) • cross R g hg p q n h a b := by
  have e : pairMap R _ _ g hg =
      pairMap R _ _ (swapC Y F) (relativeShuffleSet_swap Z V) ≫ pairMap R _ _ g' hg' := by
    rw [pairMap_comp]
    exact pairMap_congr R _ _ (ContinuousMap.ext fun w => (hs w.1 w.2).symm) _ _
  rw [cross_apply, cross_apply, ← chainMap_relCast R (pairMap R _ _ g hg) h,
    ← chainMap_relCast R (pairMap R _ _ g' hg') h', e]
  have hs' := sh_swap R Z V p q n h h' a b
  change _ = _ • ((pairMap R _ _ g' hg').f n).hom'
    (((pairMap R _ _ (swapC Y F) (relativeShuffleSet_swap Z V)).f n).hom'
        (relCast R (congrArg (singularPair R (relativeShuffleSet Z V)).X h)
          (relativeShuffle R Z V p q a b)))
  rw [hs', map_smul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

end Raw

/-- A pair together with the vector space twisting its chains. -/
structure Pair where
  X : Type
  [top : TopologicalSpace X]
  Z : Set X
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dim : ℕ
  rank : Module.finrank ℝ E = dim

attribute [instance] Pair.top Pair.norm Pair.space Pair.finite

abbrev Chains (A : Pair) (p : ℕ) := Gw R A.Z A.E p A.dim

structure Pairing (A B C : Pair) where
  f : C(A.X × B.X, C.X)
  hf : Set.MapsTo f (relativeShuffleSet A.Z B.Z) C.Z
  obs : (A.E × B.E) ≃L[ℝ] C.E

namespace Pairing
variable {A B C D G T : Pair}

theorem dim (j : Pairing A B C) : A.dim + B.dim = C.dim := by
  have h := j.obs.toLinearEquiv.finrank_eq
  rwa [Module.finrank_prod, A.rank, B.rank, C.rank] at h

def mul (j : Pairing A B C) {p q n : ℕ} (h : p + q = n) :
    Chains R A p →ₗ[R] Chains R B q →ₗ[R] Chains R C n :=
  TwistedShuffle.tensorPair (cross R j.f j.hf p q n h)
    (prodDual R j.obs A.dim B.dim C.dim j.dim A.rank B.rank)

theorem mul_tmul (j : Pairing A B C) {p q n : ℕ} (h : p + q = n)
    (a : (singularPair R A.Z).X p)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set A.E)).homology A.dim))
    (b : (singularPair R B.Z).X q)
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set B.E)).homology B.dim)) :
    j.mul R h (a ⊗ₜ[R] u) (b ⊗ₜ[R] v) =
      cross R j.f j.hf p q n h a b ⊗ₜ[R]
        prodDual R j.obs A.dim B.dim C.dim j.dim A.rank B.rank u v :=
  TwistedShuffle.tensorPair_tmul _ _ a u b v

theorem assoc (i : Pairing A B D) (j : Pairing D C T)
    (k : Pairing B C G) (l : Pairing A G T)
    (hf : ∀ x y z, j.f (i.f (x,y),z) = l.f (x,k.f (y,z)))
    (ho : ∀ x y z, j.obs (i.obs (x,y),z) = l.obs (x,k.obs (y,z)))
    {p q r s t n : ℕ} (h₁ : p + q = s) (h₂ : s + r = n) (h₃ : q + r = t)
    (h₄ : p + t = n) (x : Chains R A p) (y : Chains R B q) (z : Chains R C r) :
    j.mul R h₂ (i.mul R h₁ x y) z = l.mul R h₄ x (k.mul R h₃ y z) := by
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
          cross_assoc R i.f i.hf j.f j.hf l.f l.hf k.f k.hf hf p q r s t n h₁ h₂ h₃ h₄,
          prodDual_assoc R i.obs j.obs k.obs l.obs ho _ _ _ _ _ _ i.dim j.dim k.dim l.dim
            A.rank B.rank C.rank D.rank G.rank]

theorem swap (i : Pairing A B C) (j : Pairing B A C)
    (hf : ∀ x y, j.f (y,x) = i.f (x,y))
    (ho : ∀ x y, j.obs (y,x) = i.obs (x,y))
    {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (x : Chains R A p) (y : Chains R B q) :
    j.mul R h' y x = (-1 : R) ^ (p*q + A.dim*B.dim) • i.mul R h x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, smul_add, ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, smul_add, ha, hb]
    | tmul b v =>
      rw [mul_tmul, mul_tmul, cross_swap R i.f i.hf j.f j.hf hf p q n h h',
        prodDual_comm R i.obs j.obs ho _ _ _ i.dim j.dim A.rank B.rank,
        ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, smul_smul, pow_add]
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

end Pairing
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
