import ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.Basic

open CategoryTheory
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_supportedOn_single (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] {n : ℕ} {W : Set X} (σ : C(Pt n, X)) (hσ : ∀ u, σ u ∈ W) (a : R) :
    single R σ a ∈ supportedOn R W n :=
  single_mem_supportedOn R σ hσ a

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_supportedOn_eq_InSet (R : Type) [CommRing R] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Set E) (n : ℕ) :
    supportedOn R Y n = ImplicitAtlas.Full.HA.PointHomology.InSet R Y n :=
  supportedOn_eq_InSet R Y n

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_proj_zero (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    {A : Set X} {n : ℕ} {c : singularChain R X n} (hc : c ∈ supportedOn R A n) :
    ((singularPairProj R A).f n).hom' c = 0 :=
  singularPairProj_eq_zero_of_supportedOn R hc

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_push_supportedOn (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} (f : C(X, Y)) {W : Set X} {W' : Set Y}
    (h : Set.MapsTo f W W') {c : singularChain R X n} (hc : c ∈ supportedOn R W n) :
    push R n f c ∈ supportedOn R W' n :=
  push_supportedOn R f h hc

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_push_mem_InSet (R : Type) [CommRing R] {E E' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ}
    (f : C(E, E')) {Y : Set E} {Y' : Set E'} (h : Set.MapsTo f Y Y') {c : singularChain R E n}
    (hc : c ∈ ImplicitAtlas.Full.HA.PointHomology.InSet R Y n) :
    push R n f c ∈ ImplicitAtlas.Full.HA.PointHomology.InSet R Y' n :=
  push_mem_InSet R f h hc

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_bd_supportedOn (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] {W : Set X} {n : ℕ} {c : singularChain R X (n + 1)}
    (hc : c ∈ supportedOn R W (n + 1)) : bd R n c ∈ supportedOn R W n :=
  bd_supportedOn R hc

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_shuffle_supportedOn (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) {S : Set X} {T : Set Y}
    {a : singularChain R X p} {b : singularChain R Y q} (ha : a ∈ supportedOn R S p)
    (hb : b ∈ supportedOn R T q) : shuffleChain R p q a b ∈ supportedOn R (S ×ˢ T) (p + q) :=
  shuffleChain_supportedOn R p q ha hb

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_bd_of_relCycle (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] {A : Set X} {p : ℕ} {a : singularChain R X (p + 1)}
    (ha : a ∈ relCycles R A (p + 1)) : bd R p a ∈ supportedOn R A p :=
  bd_mem_supportedOn_of_relCycle R ha

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_relCycle_lift (R : Type) [CommRing R] {X : Type}
    [TopologicalSpace X] (A : Set X) (p : ℕ) (z : (singularPair R A).cycles p) :
    ∃ a : singularChain R X p, a ∈ relCycles R A p ∧
      ((singularPairProj R A).f p).hom' a = ((singularPair R A).iCycles p).hom' z :=
  relCycle_lift R A p z

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_relativeChainMap_proj (R : Type) [CommRing R] {X X' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] {A : Set X} {A' : Set X'} (f : C(X, X'))
    (h : Set.MapsTo f A A') (n : ℕ) (x : singularChain R X n) :
    relativeChainMap R A A' f h n (((singularPairProj R A).f n).hom' x)
      = ((singularPairProj R A').f n).hom' (push R n f x) :=
  relativeChainMap_proj R f h n x

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_relativeShuffle_proj (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y) (p q : ℕ)
    (x : singularChain R X p) (y : singularChain R Y q) :
    relativeShuffle R A B p q (((singularPairProj R A).f p).hom' x)
        (((singularPairProj R B).f q).hom' y)
      = (-1 : R) ^ (p * q) • (((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
          (shuffleChain R p q x y)) :=
  relativeShuffle_proj R A B p q x y

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_shuffle_push (R : Type) [CommRing R] {X X' Y Y' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] (f : C(X, X'))
    (g : C(Y, Y')) (p q : ℕ) (a : singularChain R X p) (b : singularChain R Y q) :
    push R (p + q) (f.prodMap g) (shuffleChain R p q a b)
      = shuffleChain R p q (push R p f a) (push R q g b) :=
  shuffleChain_push R f g p q a b

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_shuffle_bd (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (p q : ℕ) (a : singularChain R X (p + 1))
    (b : singularChain R Y (q + 1)) :
    bd R ((p + 1) + q) (shuffleChain R (p + 1) (q + 1) a b)
      = (-1 : R) ^ (q + 1) • cast (congrArg (singularChain R (X × Y))
          ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p q 1)))
          (shuffleChain R p (q + 1) (bd R p a) b)
        + shuffleChain R (p + 1) q a (bd R q b) :=
  shuffleChain_bd R p q a b

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_shuffle_bd_zero_left (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (q : ℕ) (a : singularChain R X 0)
    (b : singularChain R Y (q + 1)) :
    bd R (0 + q) (shuffleChain R 0 (q + 1) a b) = shuffleChain R 0 q a (bd R q b) :=
  shuffleChain_bd_zero_left R q a b

theorem verify_PRATLAS_ORI_CMP_ASSOC_EZ_shuffle_bd_zero_right (R : Type) [CommRing R] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (p : ℕ) (a : singularChain R X (p + 1))
    (b : singularChain R Y 0) :
    bd R p (shuffleChain R (p + 1) 0 a b) = shuffleChain R p 0 (bd R p a) b :=
  shuffleChain_bd_zero_right R p a b
