import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Swap

/-!
# Commutativity and middle four interchange of the point cross product
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointCross_natural homologyMap_cast pointMap_comp)

variable (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R)

/-- The point cross product in a prescribed total degree. -/
def crossN {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (x : U) (y : V)
    (p q n : ℕ) (h : p + q = n) (a : pointH R x p) (b : pointH R y q) : pointH R (x, y) n :=
  h ▸ pointCross R l x y p q (a ⊗ₜ[R] b)

theorem degTransport_eq_relCast {U : Type} [TopologicalSpace U] (x : U) {m n : ℕ} (h : m = n)
    (t : pointH R x m) : (h ▸ t : pointH R x n) = relCast R (congrArg (pointH R x) h) t := by
  subst h
  rfl

theorem crossN_self {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (x : U) (y : V)
    (p q : ℕ) (a : pointH R x p) (b : pointH R y q) :
    crossN R l x y p q (p + q) rfl a b = pointCross R l x y p q (a ⊗ₜ[R] b) := rfl

theorem crossN_smul_left {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (x : U) (y : V)
    (p q n : ℕ) (h : p + q = n) (c : R) (a : pointH R x p) (b : pointH R y q) :
    crossN R l x y p q n h (c • a) b = c • crossN R l x y p q n h a b := by
  subst h
  change pointCross R l x y p q ((c • a) ⊗ₜ[R] b) = c • pointCross R l x y p q (a ⊗ₜ[R] b)
  rw [← TensorProduct.smul_tmul', map_smul]

theorem crossN_smul_right {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (x : U) (y : V)
    (p q n : ℕ) (h : p + q = n) (c : R) (a : pointH R x p) (b : pointH R y q) :
    crossN R l x y p q n h a (c • b) = c • crossN R l x y p q n h a b := by
  subst h
  change pointCross R l x y p q (a ⊗ₜ[R] (c • b)) = c • pointCross R l x y p q (a ⊗ₜ[R] b)
  rw [TensorProduct.tmul_smul, map_smul]

theorem crossN_natural {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace U'] [TopologicalSpace V'] (x : U) (y : V) (x' : U') (y' : V')
    (f : C(U, U')) (g : C(V, V')) (hf : Set.MapsTo f {x}ᶜ {x'}ᶜ) (hg : Set.MapsTo g {y}ᶜ {y'}ᶜ)
    (hfg : Set.MapsTo (ContinuousMap.prodMap f g) {(x, y)}ᶜ {(x', y')}ᶜ)
    (p q n : ℕ) (h : p + q = n) (a : pointH R x p) (b : pointH R y q) :
    pointMap R (x, y) (x', y') n (ContinuousMap.prodMap f g) hfg (crossN R l x y p q n h a b) =
      crossN R l x' y' p q n h (pointMap R x x' p f hf a) (pointMap R y y' q g hg b) := by
  subst h
  exact pointCross_natural R l x y x' y' f g hf hg hfg p q a b

theorem crossN_assoc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : X) (y : Y) (z : Z) (p q r m m' n : ℕ) (h0 : p + q = m)
    (h1 : m + r = n) (h0' : q + r = m') (h2 : p + m' = n) (a : pointH R x p) (b : pointH R y q)
    (c : pointH R z r) (α : C((X × Y) × Z, X × (Y × Z)))
    (hαeq : ∀ w, α w = (w.1.1, (w.1.2, w.2)))
    (hα : Set.MapsTo α {((x, y), z)}ᶜ {(x, (y, z))}ᶜ) :
    pointMap R ((x, y), z) (x, (y, z)) n α hα
        (crossN R l (x, y) z m r n h1 (crossN R l x y p q m h0 a b) c) =
      crossN R l x (y, z) p m' n h2 a (crossN R l y z q r m' h0' b c) := by
  subst h0 h0' h1
  refine (ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.pointCross_assoc R l x y z p q r a b c α
    hαeq hα).trans ?_
  exact (degTransport_eq_relCast R (x, (y, z)) h2 _).symm

/-- Graded commutativity of the point cross product. -/
theorem crossN_swap {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (x : U) (y : V)
    (p q n : ℕ) (h : p + q = n) (h' : q + p = n) (a : pointH R x p) (b : pointH R y q)
    (σ : C(U × V, V × U)) (hσ : ∀ w, σ w = (w.2, w.1))
    (hm : Set.MapsTo σ {(x, y)}ᶜ {(y, x)}ᶜ) :
    pointMap R (x, y) (y, x) n σ hm (crossN R l x y p q n h a b) =
      (-1 : R) ^ (p * q) • crossN R l y x q p n h' b a := by
  have hσc : σ = ImplicitAtlas.Full.FA.CycleProduct.swapC U V := ContinuousMap.ext hσ
  subst hσc
  subst h
  obtain ⟨a0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set U)) p a
  obtain ⟨b0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({y}ᶜ : Set V)) q b
  let sab := LocalProduct.shuffleCycle R ({x}ᶜ : Set U) ({y}ᶜ : Set V) p q l a0 b0
  let sba := LocalProduct.shuffleCycle R ({y}ᶜ : Set V) ({x}ᶜ : Set U) q p l b0 a0
  let Φ := pairMap R (relativeShuffleSet ({x}ᶜ : Set U) ({y}ᶜ : Set V))
    (relativeShuffleSet ({y}ᶜ : Set V) ({x}ᶜ : Set U))
    (ImplicitAtlas.Full.FA.CycleProduct.swapC U V) (relativeShuffleSet_swap _ _)
  have hc : (HomologicalComplex.cyclesMap Φ (p + q)).hom sab =
      (-1 : R) ^ (p * q) • relCast R (congrArg (fun k =>
        (singularPair R (relativeShuffleSet ({y}ᶜ : Set V) ({x}ᶜ : Set U))).cycles k) h') sba := by
    apply (ModuleCat.mono_iff_injective
      ((singularPair R (relativeShuffleSet ({y}ᶜ : Set V) ({x}ᶜ : Set U))).iCycles
        (p + q))).mp inferInstance
    rw [ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.cyclesMap_i_apply R Φ (p + q) sab, map_smul,
      ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.relCast_iCycles_deg R _ h' sba]
    simp only [sab, sba, LocalProduct.shuffleCycle_rep]
    exact ImplicitAtlas.Full.FA.CycleProduct.sh_swap R _ _ p q (p + q) rfl h' _ _
  have hL : pointMap R (x, y) (y, x) (p + q) (ImplicitAtlas.Full.FA.CycleProduct.swapC U V) hm
        (pointCross R l x y p q
          (((singularPair R ({x}ᶜ : Set U)).homologyπ p).hom a0 ⊗ₜ[R]
            ((singularPair R ({y}ᶜ : Set V)).homologyπ q).hom b0)) =
      relCast R (congrArg (fun S => (singularPair R S).homology (p + q)) (pointShuffleSet y x))
        (((singularPair R (relativeShuffleSet ({y}ᶜ : Set V) ({x}ᶜ : Set U))).homologyπ
          (p + q)).hom ((HomologicalComplex.cyclesMap Φ (p + q)).hom sab)) := by
    rw [pointCross_rep]
    refine (homologyMap_cast R (pointShuffleSet x y) (pointShuffleSet y x)
      (ImplicitAtlas.Full.FA.CycleProduct.swapC U V) (relativeShuffleSet_swap _ _) hm (p + q)
      _).trans ?_
    exact congrArg _ (ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.homologyMap_homologyπ R Φ
      (p + q) sab)
  change pointMap R (x, y) (y, x) (p + q) (ImplicitAtlas.Full.FA.CycleProduct.swapC U V) hm
      (pointCross R l x y p q
        (((singularPair R ({x}ᶜ : Set U)).homologyπ p).hom a0 ⊗ₜ[R]
          ((singularPair R ({y}ᶜ : Set V)).homologyπ q).hom b0)) =
    (-1 : R) ^ (p * q) • crossN R l y x q p (p + q) h'
      (((singularPair R ({y}ᶜ : Set V)).homologyπ q).hom b0)
      (((singularPair R ({x}ᶜ : Set U)).homologyπ p).hom a0)
  rw [hL, hc, map_smul, map_smul]
  congr 1
  unfold crossN
  rw [degTransport_eq_relCast, pointCross_rep]
  change relCast R _ (((singularPair R _).homologyπ (p + q)).hom (relCast R _ sba)) = _
  rw [← ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.relCast_homologyπ_cast R _ h' sba,
    ← ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.relCast_trans,
    ← ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.relCast_trans]

theorem pointMap_injective_of_leftInverse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (n : ℕ) (f : C(X, Y)) (g : C(Y, X)) (h : ∀ a, g (f a) = a)
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {y}ᶜ {x}ᶜ) :
    Function.Injective (pointMap R x y n f hf) := by
  have hid : ∀ a : pointH R x n, pointMap R y x n g hg (pointMap R x y n f hf a) = a := by
    intro a
    rw [← pointMap_comp R x y x n f g hf hg]
    have h1 : pairMap R ({x}ᶜ : Set X) ({x}ᶜ : Set X) (g.comp f) (hg.comp hf) = 𝟙 _ := by
      have e : g.comp f = ContinuousMap.id X := ContinuousMap.ext h
      rw [← pairMap_id R ({x}ᶜ : Set X) (fun _ hw => hw)]
      congr 1
    change (HomologicalComplex.homologyMap (pairMap R ({x}ᶜ : Set X) ({x}ᶜ : Set X) (g.comp f)
      (hg.comp hf)) n).hom a = a
    rw [h1, HomologicalComplex.homologyMap_id]
    rfl
  intro a b hab
  rw [← hid a, ← hid b, hab]

/-- Middle four interchange of point cross products. -/
theorem crossN_interchange {U V W Z : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace Z] (x1 : U) (x2 : V) (y1 : W) (y2 : Z)
    (p q r s m1 m2 k1 k2 n : ℕ) (h1 : p + q = m1) (h2 : r + s = m2) (h3 : m1 + m2 = n)
    (h4 : p + r = k1) (h5 : q + s = k2) (h6 : k1 + k2 = n) (a : pointH R x1 p)
    (b : pointH R x2 q) (c : pointH R y1 r) (d : pointH R y2 s)
    (γ : C((U × V) × (W × Z), (U × W) × (V × Z)))
    (hγeq : ∀ t, γ t = ((t.1.1, t.2.1), (t.1.2, t.2.2)))
    (hγ : Set.MapsTo γ {((x1, x2), (y1, y2))}ᶜ {((x1, y1), (x2, y2))}ᶜ) :
    pointMap R ((x1, x2), (y1, y2)) ((x1, y1), (x2, y2)) n γ hγ
        (crossN R l (x1, x2) (y1, y2) m1 m2 n h3 (crossN R l x1 x2 p q m1 h1 a b)
          (crossN R l y1 y2 r s m2 h2 c d)) =
      (-1 : R) ^ (q * r) • crossN R l (x1, y1) (x2, y2) k1 k2 n h6
        (crossN R l x1 y1 p r k1 h4 a c) (crossN R l x2 y2 q s k2 h5 b d) := by
  -- the comparison map into the fully right bracketed product
  let g : C((U × W) × (V × Z), U × (V × (W × Z))) :=
    ⟨fun t => (t.1.1, (t.2.1, (t.1.2, t.2.2))), by fun_prop⟩
  let ginv : C(U × (V × (W × Z)), (U × W) × (V × Z)) :=
    ⟨fun t => ((t.1, t.2.2.1), (t.2.1, t.2.2.2)), by fun_prop⟩
  have hg : Set.MapsTo g {((x1, y1), (x2, y2))}ᶜ {(x1, (x2, (y1, y2)))}ᶜ := by
    intro t ht h
    apply ht
    exact congrArg ginv h
  have hginv : Set.MapsTo ginv {(x1, (x2, (y1, y2)))}ᶜ {((x1, y1), (x2, y2))}ᶜ := by
    intro t ht h
    apply ht
    exact congrArg g h
  apply pointMap_injective_of_leftInverse R ((x1, y1), (x2, y2)) (x1, (x2, (y1, y2))) n g ginv
    (fun _ => rfl) hg hginv
  rw [← pointMap_comp R ((x1, x2), (y1, y2)) ((x1, y1), (x2, y2)) (x1, (x2, (y1, y2))) n γ g
    hγ hg, map_smul]
  -- left side: two associativity steps
  let α1 : C((U × V) × (W × Z), U × (V × (W × Z))) :=
    ⟨fun t => (t.1.1, (t.1.2, t.2)), by fun_prop⟩
  have hα1 : Set.MapsTo α1 {((x1, x2), (y1, y2))}ᶜ {(x1, (x2, (y1, y2)))}ᶜ := by
    intro t ht h
    apply ht
    exact congrArg (fun u : U × (V × (W × Z)) => ((u.1, u.2.1), u.2.2)) h
  have hgγ : g.comp γ = α1 := by
    refine ContinuousMap.ext fun t => ?_
    change g (γ t) = α1 t
    rw [hγeq]
    rfl
  have hL : pointMap R ((x1, x2), (y1, y2)) (x1, (x2, (y1, y2))) n (g.comp γ) (hg.comp hγ)
        (crossN R l (x1, x2) (y1, y2) m1 m2 n h3 (crossN R l x1 x2 p q m1 h1 a b)
          (crossN R l y1 y2 r s m2 h2 c d)) =
      crossN R l x1 (x2, (y1, y2)) p (q + m2) n (by omega) a
        (crossN R l x2 (y1, y2) q m2 (q + m2) rfl b (crossN R l y1 y2 r s m2 h2 c d)) := by
    have e : ∀ hm, pointMap R ((x1, x2), (y1, y2)) (x1, (x2, (y1, y2))) n (g.comp γ) hm =
        pointMap R ((x1, x2), (y1, y2)) (x1, (x2, (y1, y2))) n α1 hα1 := by
      rw [hgγ]
      intro _
      rfl
    rw [e]
    exact crossN_assoc R l x1 x2 (y1, y2) p q m2 m1 (q + m2) n h1 h3 rfl (by omega) a b _ α1
      (fun _ => rfl) hα1
  rw [hL]
  -- the inner interchange
  let σ : C(W × V, V × W) := ⟨fun t => (t.2, t.1), by fun_prop⟩
  have hσ : Set.MapsTo σ {(y1, x2)}ᶜ {(x2, y1)}ᶜ := fun t ht h =>
    ht (congrArg (fun u : V × W => (u.2, u.1)) h)
  let α2 : C((V × W) × Z, V × (W × Z)) := ⟨fun t => (t.1.1, (t.1.2, t.2)), by fun_prop⟩
  have hα2 : Set.MapsTo α2 {((x2, y1), y2)}ᶜ {(x2, (y1, y2))}ᶜ := fun t ht h =>
    ht (congrArg (fun u : V × (W × Z) => ((u.1, u.2.1), u.2.2)) h)
  let α3 : C((W × V) × Z, W × (V × Z)) := ⟨fun t => (t.1.1, (t.1.2, t.2)), by fun_prop⟩
  have hα3 : Set.MapsTo α3 {((y1, x2), y2)}ᶜ {(y1, (x2, y2))}ᶜ := fun t ht h =>
    ht (congrArg (fun u : W × (V × Z) => ((u.1, u.2.1), u.2.2)) h)
  let β : C(W × (V × Z), V × (W × Z)) :=
    ⟨fun t => (t.2.1, (t.1, t.2.2)), by fun_prop⟩
  have hβ : Set.MapsTo β {(y1, (x2, y2))}ᶜ {(x2, (y1, y2))}ᶜ := fun t ht h =>
    ht (congrArg (fun u : V × (W × Z) => (u.2.1, (u.1, u.2.2))) h)
  have hσid : Set.MapsTo (ContinuousMap.prodMap σ (ContinuousMap.id Z)) {((y1, x2), y2)}ᶜ
      {((x2, y1), y2)}ᶜ := fun t ht h =>
    ht (congrArg (fun u : (V × W) × Z => ((u.1.2, u.1.1), u.2)) h)
  have hid : ∀ {T : Type} [TopologicalSpace T] (t : T),
      Set.MapsTo (ContinuousMap.id T) {t}ᶜ {t}ᶜ := fun _ _ h => h
  have pid : ∀ {T : Type} [TopologicalSpace T] (t : T) (k : ℕ) (u : pointH R t k),
      pointMap R t t k (ContinuousMap.id T) (hid t) u = u := by
    intro T _ t k u
    change (HomologicalComplex.homologyMap (pairMap R ({t}ᶜ : Set T) ({t}ᶜ : Set T)
      (ContinuousMap.id T) (hid t)) k).hom u = u
    rw [pairMap_id, HomologicalComplex.homologyMap_id]
    rfl
  have inner : crossN R l x2 (y1, y2) q m2 (q + m2) rfl b (crossN R l y1 y2 r s m2 h2 c d) =
      (-1 : R) ^ (q * r) • pointMap R (y1, (x2, y2)) (x2, (y1, y2)) (q + m2) β hβ
        (crossN R l y1 (x2, y2) r k2 (q + m2) (by omega) c
          (crossN R l x2 y2 q s k2 h5 b d)) := by
    have s1 := crossN_assoc R l x2 y1 y2 q r s (r + q) m2 (q + m2) (by omega) (by omega) h2 rfl
      b c d α2 (fun _ => rfl) hα2
    have s2 := crossN_swap R l y1 x2 r q (r + q) rfl (by omega) c b σ (fun _ => rfl) hσ
    have s3 : crossN R l x2 y1 q r (r + q) (by omega) b c =
        (-1 : R) ^ (q * r) • pointMap R (y1, x2) (x2, y1) (r + q) σ hσ
          (crossN R l y1 x2 r q (r + q) rfl c b) := by
      rw [s2, smul_smul, mul_comm r q, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul]
    have s4 := crossN_natural R l (y1, x2) y2 (x2, y1) y2 σ (ContinuousMap.id Z) hσ (hid y2)
      hσid (r + q) s (q + m2) (by omega) (crossN R l y1 x2 r q (r + q) rfl c b) d
    rw [pid] at s4
    have s5 := crossN_assoc R l y1 x2 y2 r q s (r + q) k2 (q + m2) rfl (by omega) h5 (by omega)
      c b d α3 (fun _ => rfl) hα3
    rw [← s1, s3, crossN_smul_left, map_smul, ← s4, ← s5,
      ← pointMap_comp R ((y1, x2), y2) ((x2, y1), y2) (x2, (y1, y2)) (q + m2) _ α2 hσid hα2,
      ← pointMap_comp R ((y1, x2), y2) (y1, (x2, y2)) (x2, (y1, y2)) (q + m2) α3 β hα3 hβ]
    rfl
  rw [inner, crossN_smul_right]
  congr 1
  let α4 : C((U × W) × (V × Z), U × (W × (V × Z))) :=
    ⟨fun t => (t.1.1, (t.1.2, t.2)), by fun_prop⟩
  have hα4 : Set.MapsTo α4 {((x1, y1), (x2, y2))}ᶜ {(x1, (y1, (x2, y2)))}ᶜ := fun t ht h =>
    ht (congrArg (fun u : U × (W × (V × Z)) => ((u.1, u.2.1), u.2.2)) h)
  have s6 := crossN_assoc R l x1 y1 (x2, y2) p r k2 k1 (r + k2) n h4 h6 rfl (by omega) a c
    (crossN R l x2 y2 q s k2 h5 b d) α4 (fun _ => rfl) hα4
  have hidβ : Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id U) β)
      {(x1, (y1, (x2, y2)))}ᶜ {(x1, (x2, (y1, y2)))}ᶜ := fun t ht h =>
    ht (congrArg (fun u : U × (V × (W × Z)) => (u.1, (u.2.2.1, (u.2.1, u.2.2.2)))) h)
  have cast_deg : ∀ {m m' : ℕ} (e : m = m') (h : p + m = n) (h' : p + m' = n)
      (z : pointH R (y1, (x2, y2)) m),
      crossN R l x1 (x2, (y1, y2)) p m n h a
          (pointMap R (y1, (x2, y2)) (x2, (y1, y2)) m β hβ z) =
        crossN R l x1 (x2, (y1, y2)) p m' n h' a
          (pointMap R (y1, (x2, y2)) (x2, (y1, y2)) m' β hβ (e ▸ z)) := by
    intro m m' e h h' z
    subst e
    rfl
  have s7 := crossN_natural R l x1 (y1, (x2, y2)) x1 (x2, (y1, y2)) (ContinuousMap.id U) β
    (hid x1) hβ hidβ p (r + k2) n (by omega) a
    (crossN R l y1 (x2, y2) r k2 (r + k2) rfl c (crossN R l x2 y2 q s k2 h5 b d))
  rw [pid] at s7
  have e : r + k2 = q + m2 := by omega
  have hdeg : (e ▸ crossN R l y1 (x2, y2) r k2 (r + k2) rfl c (crossN R l x2 y2 q s k2 h5 b d) :
        pointH R (y1, (x2, y2)) (q + m2)) =
      crossN R l y1 (x2, y2) r k2 (q + m2) (by omega) c (crossN R l x2 y2 q s k2 h5 b d) := by
    have gen : ∀ (m : ℕ) (e : r + k2 = m),
        (e ▸ crossN R l y1 (x2, y2) r k2 (r + k2) rfl c (crossN R l x2 y2 q s k2 h5 b d) :
          pointH R (y1, (x2, y2)) m) =
        crossN R l y1 (x2, y2) r k2 m e c (crossN R l x2 y2 q s k2 h5 b d) := by
      intro m e
      subst e
      rfl
    exact gen _ e
  rw [← hdeg, ← cast_deg e (by omega) (by omega), ← s7, ← s6,
    ← pointMap_comp R ((x1, y1), (x2, y2)) (x1, (y1, (x2, y2))) (x1, (x2, (y1, y2))) n α4 _
      hα4 hidβ]
  rfl

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
