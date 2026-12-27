# Follow-up cards of FIX_EQ_MF_CANONICAL_STEP

Prepared with the first step (definitions only) in `Impl/Full/EQ/MFChainOps/CanonicalStep.lean`
and `CanonicalProduct.lean`.  Both blocks below were checked as single scratch files against
those definitions.

## Target statements

Card 1: `L1Statement`.  Card 2: `L2Statement`, `L4Statement`.  Card 3: `L6Statement`,
`L7Statement`.  Card 4: `L8NaturalStatement`, `L8DiffStatement`.

L3 (composition of the deformation-space maps) is not stated here: it is about the concrete
steps built from the geometric data, which do not exist before the statement change.

L6 is stated as naturality between two steps with the same morphism, renaming and new indices.
Taking the two steps equal and the maps to be a group action gives invariance; taking the maps
to be the interval transfers gives naturality in the interval.

```lean
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct

/-! Target statements of the four follow-up PROOF cards, as propositions. -/

open Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Scratch.Cards

open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularChain)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Card 1: L1, independence of the enumeration -/

def L1Statement : Prop :=
  ∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A A' X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (F F' : ObsSpace) (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New) (k : ℕ) (en en' : Fin k ≃ New) (n : ℕ),
    κ.canonical en n = κ.canonical en' n

/-! ### Card 2: L2 (two steps are one step) and L4 (renaming commutes with crossing) -/

def L4Statement : Prop :=
  ∀ {I : Type} (Y : MFSet I) (A C X E : Type) [TopologicalSpace X] [TopologicalSpace E]
    [LinearOrder A] [LinearOrder C] (e : A ↪ C) (a : A) (n N m : ℕ)
    (τ : singularChain ℤ E m),
    (relabel (Y := Y) (X := X × E) e N).comp (augmentedCross a n N τ) =
      (augmentedCross (e a) n N τ).comp (relabel e n)

def L2Statement : Prop :=
  ∀ (R : Type) [CommRing R] {I I' I'' : Type} (Y : MFSet I) (Y' : MFSet I') (Y'' : MFSet I'')
    (A A' A'' X X' X'' : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
    [LinearOrder A] [LinearOrder A'] [LinearOrder A'']
    (T : Set X) (T' : Set X') (T'' : Set X'') (F F' F'' : ObsSpace)
    (New New' : Type) [Fintype New] [Fintype New']
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (κ' : StepData R Y' Y'' A' A'' X' X'' T' T'' F' F'' New')
    (k k' : ℕ) (en : Fin k ≃ New) (en' : Fin k' ≃ New') (n : ℕ)
    (h : n + κ.degree + κ'.degree = n + (κ.comp κ').degree),
    (κ.comp κ').canonical (finSumFinEquiv.symm.trans (Equiv.sumCongr en en')) n =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        κ'.canonical en' (n + κ.degree) ∘ₗ κ.canonical en n

/-! ### Card 3: L6 (naturality, giving invariance) and L7 (chain map) -/

def L6Statement : Prop :=
  ∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I')
    (A A' X X' X₂ X₂' : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X₂]
    [TopologicalSpace X₂'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (T₂ : Set X₂) (T₂' : Set X₂') (F F' F₂ F₂' : ObsSpace)
    (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (κ₂ : StepData R Y Y' A A' X₂ X₂' T₂ T₂' F₂ F₂' New)
    (_ : κ₂.φ = κ.φ) (_ : κ₂.e = κ.e) (_ : ∀ c, (κ₂.seed c).idx = (κ.seed c).idx)
    (ρ : ∀ c, (κ.seed c).obs.V ≃L[ℝ] (κ₂.seed c).obs.V)
    (_ : ∀ c, topCast R _ _ (ρ c) (κ.seed c).val = (κ₂.seed c).val)
    (f : C(X, X₂)) (hf : MapsTo f T T₂) (f' : C(X', X₂')) (hf' : MapsTo f' T' T₂')
    (ρF : F.V ≃L[ℝ] F₂.V) (ρF' : F'.V ≃L[ℝ] F₂'.V)
    (_ : ∀ x v, κ₂.g (f x, fun c => ρ c (v c)) = f' (κ.g (x, v)))
    (_ : ∀ u v, κ₂.obsEquiv (ρF u, fun c => ρ c (v c)) = ρF' (κ.obsEquiv (u, v)))
    (k : ℕ) (en : Fin k ≃ New) (n : ℕ) (h : n + κ.degree = n + κ₂.degree),
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ
        TensorProduct.map (pushSpace R f' hf' (n + κ.degree)) (lineCast R F' F₂' ρF') ∘ₗ
        κ.canonical en n =
      κ₂.canonical en n ∘ₗ TensorProduct.map (pushSpace R f hf n) (lineCast R F F₂ ρF)

def L7Statement : Prop :=
  FaceOrientationWellPosed →
  ∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A A' X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A] [LinearOrder A']
    (T : Set X) (T' : Set X') (F F' : ObsSpace) (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New)
    (_ : ∀ c, TensorProduct.map
      (((singularPair R ({0}ᶜ : Set (κ.seed c).obs.V)).d (κ.seed c).obs.dim
        ((κ.seed c).obs.dim - 1)).hom) LinearMap.id (κ.seed c).val = 0)
    (k : ℕ) (en : Fin k ≃ New),
    (∀ (n : ℕ) (h : n + 1 + κ.degree = n + κ.degree + 1),
      TensorProduct.map (pairDiff R T' (n + κ.degree)) LinearMap.id ∘ₗ
          TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en (n + 1) =
        κ.canonical en n ∘ₗ TensorProduct.map (pairDiff R T n) LinearMap.id) ∧
    (∀ (m : ℕ) (h : 0 + κ.degree = m + 1),
      TensorProduct.map (pairDiff R T' m) LinearMap.id ∘ₗ
          TensorProduct.map (pairCast R h).toLinearMap LinearMap.id ∘ₗ κ.canonical en 0 = 0)

/-! ### Card 4: L8, the same for the external product before the crossings -/

def L8NaturalStatement : Prop :=
  ∀ (R : Type) [CommRing R] {I1 I2 K : Type} (Y1 : MFSet I1) (Y2 : MFSet I2) (Z : MFSet K)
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
        prodPre R μ hμ (A1 := A1) (A2 := A2) T1 T2 p q F1 F2

def L8DiffStatement : Prop :=
  FaceOrientationWellPosed → ProductOrientationWellPosed → ProductFaceWellPosed →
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
        prodPre R μ hμ T1 T2 p 0 F1 F2 ((pairDiff R T1 p c1 ⊗ₜ l1) ⊗ₜ (c2 ⊗ₜ l2)))

end ImplicitAtlas.Scratch.Cards

end
```

## A proof already checked, for Card 1

The case of two new indices with the same chain index.  `shuffleChain_swap` is graded
commutativity of the raw shuffle product, `cross_cross` says that two crossings at one index are
one crossing with the product chain, and `cross_exchange_same` is the exchange with sign
`(-1)^(m1 m2)`.  It cancels the sign of the orientation lines.  For different chain indices the
two crossings commute on the simplex factors and `crossSign` gives the same total sign.

```lean
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Cycle
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Natural
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Basic
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Swap

/-! Scratch check: two crossings at the same chain index. -/

open Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Scratch.L1ab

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
end ImplicitAtlas.Scratch.L1ab
```

## Reusable lemmas from EQ_CANONICAL_LAW_ENUM (L1, completed)

`import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.Basic`, namespace
`ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration`:

* `crossAll_natural`: naturality of the iterated crossing under a map of pairs and a linear
  identification of obstruction spaces (the crossing part of L6), with the coordinates of the new
  factors tracked.
* `step_natural`, `crossRel_natural`, `lineMul_natural`: the one-step versions.
* `xfer`, `xfer_comp`, `pairChain_ext`, `pushSpace_comp`, `pairCast_push`, `lineCast_trans`:
  transport of pair chains with lines; `pairChain_ext` reduces to augmented chains.
* `crossAll_succ`, `crossAll_cons`: unfold `crossAll` by `rw`.  Using `change` on `crossAll`
  runs into a `whnf` timeout.
* `augmented_exchange`, `step_exchange`, `lineMul_exchange`: exchange of two crossings.
