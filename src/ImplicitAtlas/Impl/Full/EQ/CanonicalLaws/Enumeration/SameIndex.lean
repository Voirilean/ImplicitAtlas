import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Cycle
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Natural
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Basic
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Swap

import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Exchange

/-!
# Exchange of two crossings (Pardon §7.3)

Two crossings with chains of degrees `m` and `r` commute up to `(-1)^(m·r)` after the two factors
are exchanged.  For different chain indices this is `augmentedCross_exchange`.  For the same index
it follows from graded commutativity of the shuffle product.
-/

open Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration

open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.HA.SmallChains (Pt push single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (castChain castChain_single
  castChain_eq_cast push_assoc_shuffle)
open ImplicitAtlas.Full.FA.CycleProduct (swapC transposePath transposeEquiv invCount_transpose
  shuffleSimplex_transpose)
open ImplicitAtlas.Full.HA (shuffleChain shuffleSimplex singularChain stdSimplex LatticePath)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

local notation "assocH" => ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.assocMap

theorem cast_simplex_eq {W : Type} [TopologicalSpace W] {m n : ℕ} (h : m = n)
    (ρ : C(stdSimplex m, W)) (ρ' : C(stdSimplex n, W))
    (hρ : ∀ u, ρ u = ρ' (cast (congrArg stdSimplex h) u)) :
    cast (congrArg (fun n => C(stdSimplex n, W)) h) ρ = ρ' := by
  subst h
  exact ContinuousMap.ext hρ

/-- Graded commutativity of the raw shuffle product. -/
theorem shuffleChain_swap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ)
    (a : singularChain ℤ X p) (b : singularChain ℤ Y q) :
    push ℤ (p + q) (swapC X Y) (shuffleChain ℤ p q a b) =
      (-1 : ℤ) ^ (p * q) • castChain ℤ (Y × X) (Nat.add_comm q p) (shuffleChain ℤ q p b a) := by
  have key : ∀ h : q + p = p + q,
      push ℤ (p + q) (swapC X Y) (shuffleChain ℤ p q a b) =
        (-1 : ℤ) ^ (p * q) • castChain ℤ (Y × X) h (shuffleChain ℤ q p b a) := by
    intro h
    refine ImplicitAtlas.Full.HA.SmallChains.chain_induction ℤ p
      (P := fun a => push ℤ (p + q) (swapC X Y) (shuffleChain ℤ p q a b) =
        (-1 : ℤ) ^ (p * q) • castChain ℤ (Y × X) h (shuffleChain ℤ q p b a)) ?_ ?_ ?_ a
    · simp only [map_zero, LinearMap.zero_apply, smul_zero]
    · intro x y hx hy
      simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
    intro σ r
    refine ImplicitAtlas.Full.HA.SmallChains.chain_induction ℤ q
      (P := fun b => push ℤ (p + q) (swapC X Y)
          (shuffleChain ℤ p q (single ℤ σ r) b) =
        (-1 : ℤ) ^ (p * q) • castChain ℤ (Y × X) h
          (shuffleChain ℤ q p b (single ℤ σ r))) ?_ ?_ ?_ b
    · simp only [map_zero, LinearMap.zero_apply, smul_zero]
    · intro x y hx hy
      simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
    intro τ s
    have h1 := ImplicitAtlas.Full.HA.shuffleChain_apply_single (R := ℤ) p q σ τ r s
    have h2 := ImplicitAtlas.Full.HA.shuffleChain_apply_single (R := ℤ) q p τ σ s r
    unfold single
    rw [h1, h2, map_sum, map_sum, Finset.smul_sum, ← Equiv.sum_comp (transposeEquiv p q)]
    refine Finset.sum_congr rfl fun π _ => ?_
    change push ℤ (p + q) (swapC X Y) (single ℤ (shuffleSimplex π σ τ)
        (r * s * (-1) ^ π.invCount)) =
      (-1 : ℤ) ^ (p * q) • castChain ℤ (Y × X) h (Finsupp.single
        (shuffleSimplex (transposePath π) τ σ) (s * r * (-1) ^ (transposePath π).invCount))
    rw [ImplicitAtlas.Full.HA.SmallChains.push_single, castChain_single,
      cast_simplex_eq h (shuffleSimplex (transposePath π) τ σ)
        ((swapC X Y).comp (shuffleSimplex π σ τ))
        (fun u => shuffleSimplex_transpose π σ τ h u), Finsupp.smul_single, smul_eq_mul]
    unfold single
    refine congrArg _ ?_
    have e : (-1 : ℤ) ^ (p * q) * (-1) ^ (transposePath π).invCount = (-1) ^ π.invCount := by
      have hc := invCount_transpose π
      have hs : ((-1 : ℤ) ^ (transposePath π).invCount) * (-1) ^ (transposePath π).invCount
          = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [← hc, pow_add]
      linear_combination ((-1 : ℤ) ^ π.invCount) * hs
    linear_combination (-(r * s)) * e
  exact key (Nat.add_comm q p)

section
variable {I : Type} {Y : MFSet I} {A X E E₁ E₂ : Type} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace E₁] [TopologicalSpace E₂] [LinearOrder A]

theorem plugK_plugK (k : A →₀ ℕ) (a : A) (N M : ℕ) : plugK (plugK k a N) a M = plugK k a M := by
  ext b
  by_cases h : b = a
  · subst h
    rw [plugK_same, plugK_same]
  · rw [plugK_ne _ _ _ h, plugK_ne _ _ _ h, plugK_ne _ _ _ h]

theorem augmentedCross_castChain (a : A) (n N : ℕ) {m m' : ℕ} (h : m = m')
    (τ : singularChain ℤ E m) (c : augmentedChain Y A X n) :
    augmentedCross a n N (castChain ℤ E h τ) c = augmentedCross a n N τ c := by
  subst h
  rfl

omit [LinearOrder A] in
theorem plug_castChain (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p N N' : ℕ} (hp : g.k a = p)
    (h : N = N') (ρ : singularChain ℤ (Pt p × E) N) :
    plug a n g hp (castChain ℤ (Pt p × E) h ρ) = plug a n g hp ρ := by
  subst h
  rfl

/-- Pushing a double substitution forward along the reassociation is one substitution. -/
theorem push_plug_plug (a : A) (n : ℕ) (g : AugmentedGen Y A X) {p P N : ℕ} (hp : g.k a = p)
    (ρ₁ : C(Pt P, Pt p × E₁)) (hP : (plugGen a g hp ρ₁).k a = P) (ρ₂ : C(Pt N, Pt P × E₂))
    (x : AugmentedOr Y A X g) :
    augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂)) (FaceIndex.Hom.id Y.toFaceIndex)
        (assocH X E₁ E₂) n (augGen n (plugGen a (plugGen a g hp ρ₁) hP ρ₂) x) =
      augGen n (plugGen a g hp
        ((assocH (Pt p) E₁ E₂).comp
          ((ρ₁.prodMap (ContinuousMap.id E₂)).comp ρ₂))) x := by
  have h := augmentedPush_augGen (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
    (assocH X E₁ E₂) n (plugGen a (plugGen a g hp ρ₁) hP ρ₂) x
  refine h.trans ?_
  have ho : pushOr (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
      (plugGen a (plugGen a g hp ρ₁) hP ρ₂).i x = x := by
    show pushOr (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) g.i x = x
    rw [pushOr_id]
    rfl
  rw [ho]
  refine augGen_congr (plugK_plugK g.k a P N) (fun u w w' hw => ?_) x
  have hq : toPt N (mfSimplexCast (plugK_same (plugK g.k a P) a N) (w a)) =
      toPt N (mfSimplexCast (plugK_same g.k a N) (w' a)) := by
    refine congrArg (toPt N) (sval_injective ?_)
    rw [sval_cast, sval_cast, hw a]
  have h1 : toPt P (mfSimplexCast (plugK_same g.k a P)
      (plugOld (plugK g.k a P) a hP (ContinuousMap.fst.comp ρ₂) w a)) =
      (ρ₂ (toPt N (mfSimplexCast (plugK_same g.k a N) (w' a)))).1 := by
    rw [← hq]
    have h2 : mfSimplexCast (plugK_same g.k a P)
        (plugOld (plugK g.k a P) a hP (ContinuousMap.fst.comp ρ₂) w a) =
        ofPt P ((ρ₂ (toPt N (mfSimplexCast (plugK_same (plugK g.k a P) a N) (w a)))).1) := by
      refine sval_injective ?_
      rw [sval_cast, sval_plugOld_same]
      rfl
    rw [h2, toPt_ofPt]
  have h3 : plugOld g.k a hp (ContinuousMap.fst.comp ρ₁)
        (plugOld (plugK g.k a P) a hP (ContinuousMap.fst.comp ρ₂) w) =
      plugOld g.k a hp (ContinuousMap.fst.comp ((assocH (Pt p) E₁ E₂).comp
        ((ρ₁.prodMap (ContinuousMap.id E₂)).comp ρ₂))) w' := by
    funext b
    refine sval_injective ?_
    by_cases hb : b = a
    · subst hb
      rw [sval_plugOld_same, sval_plugOld_same, h1]
      rfl
    · rw [sval_plugOld_ne _ _ _ _ _ hb, sval_plugOld_ne _ _ _ _ _ hb,
        sval_plugOld_ne _ _ _ _ _ hb, hw b]
  show assocH X E₁ E₂ ((g.f (u, plugOld g.k a hp (ContinuousMap.fst.comp ρ₁)
        (plugOld (plugK g.k a P) a hP (ContinuousMap.fst.comp ρ₂) w)),
      (ρ₁ (toPt P (mfSimplexCast (plugK_same g.k a P)
        (plugOld (plugK g.k a P) a hP (ContinuousMap.fst.comp ρ₂) w a)))).2),
      (ρ₂ (toPt N (mfSimplexCast (plugK_same (plugK g.k a P) a N) (w a)))).2) = _
  rw [h3, h1, hq]
  rfl

/-- **Two crossings at the same index are one crossing with the product chain.** -/
theorem cross_cross (a : A) (n N m₁ m₂ : ℕ) (τ₁ : singularChain ℤ E₁ m₁)
    (τ₂ : singularChain ℤ E₂ m₂) (c : augmentedChain Y A X n) :
    augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂)) (FaceIndex.Hom.id Y.toFaceIndex)
        (assocH X E₁ E₂) N
        (augmentedCross a (n + m₁) N τ₂ (augmentedCross a n (n + m₁) τ₁ c)) =
      (-1 : ℤ) ^ (m₁ * m₂) • augmentedCross a n N (shuffleChain ℤ m₁ m₂ τ₁ τ₂) c := by
  have main : (augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂))
        (FaceIndex.Hom.id Y.toFaceIndex) (assocH X E₁ E₂) N).comp
        ((augmentedCross a (n + m₁) N τ₂).comp (augmentedCross a n (n + m₁) τ₁)) =
      (-1 : ℤ) ^ (m₁ * m₂) • augmentedCross a n N (shuffleChain ℤ m₁ m₂ τ₁ τ₂) := by
    refine augChain_hom_ext _ _ fun g x hg => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      augmentedCross_augGen a n (n + m₁) τ₁ g hg,
      augmentedCross_augGen a n N (shuffleChain ℤ m₁ m₂ τ₁ τ₂) g hg,
      crossGen_eq a (n + m₁) g (rfl : g.k a = g.k a) τ₁,
      crossGen_eq a N g (rfl : g.k a = g.k a) (shuffleChain ℤ m₁ m₂ τ₁ τ₂)]
    simp only [LinearMap.smul_apply, map_smul]
    have key : ∀ c₁ : singularChain ℤ (Pt (g.k a) × E₁) (g.k a + m₁),
        augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂)) (FaceIndex.Hom.id Y.toFaceIndex)
            (assocH X E₁ E₂) N
            (augmentedCross a (n + m₁) N τ₂ (plug a (n + m₁) g rfl c₁ x)) =
          crossSign (plugK g.k a (g.k a + m₁)) a m₂ •
            plug a N g rfl (push ℤ (g.k a + m₁ + m₂) (assocH (Pt (g.k a)) E₁ E₂)
              (shuffleChain ℤ (g.k a + m₁) m₂ c₁ τ₂)) x := by
      intro c₁
      have keyMap : (augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂))
            (FaceIndex.Hom.id Y.toFaceIndex) (assocH X E₁ E₂) N).comp
            ((augmentedCross a (n + m₁) N τ₂).comp
              ((plug a (n + m₁) g (rfl : g.k a = g.k a)).flip x)) =
          crossSign (plugK g.k a (g.k a + m₁)) a m₂ •
            (((plug a N g (rfl : g.k a = g.k a)).flip x).comp
              ((push ℤ (g.k a + m₁ + m₂) (assocH (Pt (g.k a)) E₁ E₂)).comp
                ((shuffleChain ℤ (g.k a + m₁) m₂).flip τ₂))) := by
        refine chain_hom_ext _ _ fun ρ₁ => ?_
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply]
        rw [plug_single]
        have hd : AugmentedGen.degree Y A (plugGen a g (rfl : g.k a = g.k a) ρ₁) = n + m₁ := by
          have := degree_plugGen a g (rfl : g.k a = g.k a) ρ₁
          omega
        have hk : (plugGen a g (rfl : g.k a = g.k a) ρ₁).k a = g.k a + m₁ :=
          plugK_same _ _ _
        refine (congrArg _ (augmentedCross_augGen a (n + m₁) N τ₂ _ hd x)).trans ?_
        rw [crossGen_eq a N _ hk τ₂]
        rw [LinearMap.smul_apply, map_smul]
        refine congrArg (fun y => crossSign (plugK g.k a (g.k a + m₁)) a m₂ • y) ?_
        have inner : ∀ ζ : singularChain ℤ (Pt (g.k a + m₁) × E₂) (g.k a + m₁ + m₂),
            augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂))
                (FaceIndex.Hom.id Y.toFaceIndex) (assocH X E₁ E₂) N
                (plug a N (plugGen a g (rfl : g.k a = g.k a) ρ₁) hk ζ x) =
              plug a N g rfl (push ℤ (g.k a + m₁ + m₂) (assocH (Pt (g.k a)) E₁ E₂)
                (push ℤ (g.k a + m₁ + m₂) (ρ₁.prodMap (ContinuousMap.id E₂)) ζ)) x := by
          intro ζ
          have innerMap : (augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂))
                (FaceIndex.Hom.id Y.toFaceIndex) (assocH X E₁ E₂) N).comp
                ((plug a N (plugGen a g (rfl : g.k a = g.k a) ρ₁) hk).flip x) =
              ((plug a N g (rfl : g.k a = g.k a)).flip x).comp
                ((push ℤ (g.k a + m₁ + m₂) (assocH (Pt (g.k a)) E₁ E₂)).comp
                  (push ℤ (g.k a + m₁ + m₂) (ρ₁.prodMap (ContinuousMap.id E₂)))) := by
            refine chain_hom_ext _ _ fun ρ₂ => ?_
            simp only [LinearMap.comp_apply, LinearMap.flip_apply]
            have e1 : push ℤ (g.k a + m₁ + m₂) (ρ₁.prodMap (ContinuousMap.id E₂))
                (single ℤ ρ₂ 1) =
                single ℤ ((ρ₁.prodMap (ContinuousMap.id E₂)).comp ρ₂) 1 :=
              ImplicitAtlas.Full.HA.SmallChains.push_single ℤ _ _ _ _
            have e2 : push ℤ (g.k a + m₁ + m₂) (assocH (Pt (g.k a)) E₁ E₂)
                (single ℤ ((ρ₁.prodMap (ContinuousMap.id E₂)).comp ρ₂) 1) =
                single ℤ ((assocH (Pt (g.k a)) E₁ E₂).comp
                  ((ρ₁.prodMap (ContinuousMap.id E₂)).comp ρ₂)) 1 :=
              ImplicitAtlas.Full.HA.SmallChains.push_single ℤ _ _ _ _
            rw [e1, e2, plug_single, plug_single]
            exact push_plug_plug a N g rfl ρ₁ hk ρ₂ x
          exact LinearMap.congr_fun innerMap ζ
        refine (inner _).trans ?_
        refine congrArg (fun y => plug a N g rfl
          (push ℤ (g.k a + m₁ + m₂) (assocH (Pt (g.k a)) E₁ E₂) y) x) ?_
        unfold ezChain
        rw [ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.shuffleChain_push]
        have p1 : push ℤ (g.k a + m₁) ρ₁ (iotaChain (g.k a + m₁)) = single ℤ ρ₁ 1 := by
          unfold iotaChain
          exact (ImplicitAtlas.Full.HA.SmallChains.push_single ℤ _ ρ₁ _ _).trans
            (congrArg (fun f => single ℤ f 1) (ContinuousMap.comp_id ρ₁))
        have p2 : push ℤ m₂ (ContinuousMap.id E₂) τ₂ = τ₂ := push_id m₂ τ₂
        rw [p2]
        exact congrArg (fun z => shuffleChain ℤ (g.k a + m₁) m₂ z τ₂) p1
      exact LinearMap.congr_fun keyMap c₁
    rw [key]
    have e3 : push ℤ (g.k a + m₁ + m₂) (assocH (Pt (g.k a)) E₁ E₂)
        (shuffleChain ℤ (g.k a + m₁) m₂ (ezChain (g.k a) m₁ τ₁) τ₂) =
        castChain ℤ (Pt (g.k a) × (E₁ × E₂)) (Nat.add_assoc (g.k a) m₁ m₂).symm
          (ezChain (g.k a) (m₁ + m₂) (shuffleChain ℤ m₁ m₂ τ₁ τ₂)) :=
      push_assoc_shuffle ℤ (g.k a) m₁ m₂ (iotaChain (g.k a)) τ₁ τ₂
    rw [e3, plug_castChain, smul_smul, smul_smul]
    refine congrArg (fun z : ℤ => z • (plug a N g rfl
      (ezChain (g.k a) (m₁ + m₂) (shuffleChain ℤ m₁ m₂ τ₁ τ₂))) x) ?_
    have hL : atLeast (plugK g.k a (g.k a + m₁)) a = atLeast g.k a + m₁ := by
      have := atLeast_plugK g.k a (g.k a + m₁) a
      rw [if_pos le_rfl, if_pos le_rfl] at this
      omega
    unfold crossSign
    rw [hL, ← pow_add, ← pow_add]
    refine congrArg _ ?_
    ring
  exact LinearMap.congr_fun main c

/-- **Exchange of two crossings at the same index.** -/
theorem cross_exchange_same (a : A) (n N m₁ m₂ : ℕ) (τ₁ : singularChain ℤ E₁ m₁)
    (τ₂ : singularChain ℤ E₂ m₂) (c : augmentedChain Y A X n) :
    augmentedPush Y Y A (X × (E₁ × E₂)) (X × (E₂ × E₁)) (FaceIndex.Hom.id Y.toFaceIndex)
        ((ContinuousMap.id X).prodMap (swapC E₁ E₂)) N
        (augmentedPush Y Y A ((X × E₁) × E₂) (X × (E₁ × E₂)) (FaceIndex.Hom.id Y.toFaceIndex)
          (assocH X E₁ E₂) N
          (augmentedCross a (n + m₁) N τ₂ (augmentedCross a n (n + m₁) τ₁ c))) =
      (-1 : ℤ) ^ (m₁ * m₂) •
        augmentedPush Y Y A ((X × E₂) × E₁) (X × (E₂ × E₁)) (FaceIndex.Hom.id Y.toFaceIndex)
          (assocH X E₂ E₁) N
          (augmentedCross a (n + m₂) N τ₁ (augmentedCross a n (n + m₂) τ₂ c)) := by
  rw [cross_cross, cross_cross, map_smul,
    augmentedPush_cross (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) (ContinuousMap.id X)
      (swapC E₁ E₂), shuffleChain_swap, map_smul, LinearMap.smul_apply,
    augmentedCross_castChain]
  have hid : augmentedPush Y Y A X X (FaceIndex.Hom.id Y.toFaceIndex) (ContinuousMap.id X) n c
      = c := by
    have h := LinearMap.congr_fun (augmentedPush_id (Y := Y) (A := A) (X := X) n) c
    exact h
  rw [hid, Nat.mul_comm m₂ m₁]

end

section

variable {I : Type} {Y : MFSet I} {A X E₁ E₂ : Type} [TopologicalSpace X] [TopologicalSpace E₁]
  [TopologicalSpace E₂]

/-- Push forward along a map of spaces, keeping the MF-set. -/
def pushC {X' : Type} [TopologicalSpace X'] (f : C(X, X')) (n : ℕ) :
    augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y A X' n :=
  augmentedPush Y Y A X X' (FaceIndex.Hom.id Y.toFaceIndex) f n

theorem pushC_comp {X' X'' : Type} [TopologicalSpace X'] [TopologicalSpace X''] (f : C(X, X'))
    (g : C(X', X'')) (n : ℕ) (c : augmentedChain Y A X n) :
    pushC (g.comp f) n c = pushC g n (pushC f n c) := by
  have h := augmentedPush_comp (Y := Y) (Y' := Y) (Y'' := Y) (A := A)
    (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
    f g n
  exact LinearMap.congr_fun h c

theorem pushC_id (n : ℕ) (c : augmentedChain Y A X n) : pushC (ContinuousMap.id X) n c = c :=
  LinearMap.congr_fun (augmentedPush_id (Y := Y) (A := A) (X := X) n) c

variable [LinearOrder A]

/-- **Exchange of two crossings**, at equal or different chain indices. -/
theorem augmented_exchange (a b : A) (n M : ℕ) {m r : ℕ} (τ₁ : singularChain ℤ E₁ m)
    (τ₂ : singularChain ℤ E₂ r) (c : augmentedChain Y A X n) :
    pushC (exchangeFactors (X := X) (E := E₁) (F := E₂)) M
        (augmentedCross b (n + m) M τ₂ (augmentedCross a n (n + m) τ₁ c)) =
      (-1 : ℤ) ^ (m * r) • augmentedCross a (n + r) M τ₁ (augmentedCross b n (n + r) τ₂ c) := by
  by_cases hab : a = b
  · subst hab
    have h := cross_exchange_same (Y := Y) a n M m r τ₁ τ₂ c
    change pushC ((ContinuousMap.id X).prodMap (swapC E₁ E₂)) M
        (pushC (assocH X E₁ E₂) M (augmentedCross a (n + m) M τ₂
          (augmentedCross a n (n + m) τ₁ c))) =
      (-1 : ℤ) ^ (m * r) • pushC (assocH X E₂ E₁) M (augmentedCross a (n + r) M τ₁
          (augmentedCross a n (n + r) τ₂ c)) at h
    let back : C(X × (E₂ × E₁), (X × E₂) × E₁) :=
      ⟨fun p => ((p.1, p.2.1), p.2.2),
        (continuous_fst.prod_mk continuous_snd.fst).prod_mk continuous_snd.snd⟩
    have hback : back.comp (assocH X E₂ E₁) = ContinuousMap.id _ :=
      ContinuousMap.ext fun _ => rfl
    have hsq : (assocH X E₂ E₁).comp (exchangeFactors (X := X) (E := E₁) (F := E₂)) =
        ((ContinuousMap.id X).prodMap (swapC E₁ E₂)).comp (assocH X E₁ E₂) :=
      ContinuousMap.ext fun _ => rfl
    have h' := congrArg (pushC (Y := Y) (A := A) back M) h
    rw [← pushC_comp (assocH X E₁ E₂), ← hsq, pushC_comp (exchangeFactors (X := X) (E := E₁)
        (F := E₂)), map_zsmul, ← pushC_comp (assocH X E₂ E₁) back,
      ← pushC_comp (assocH X E₂ E₁) back, hback, pushC_id, pushC_id] at h'
    exact h'
  · exact augmentedCross_exchange hab n M τ₁ τ₂ c

end

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration
